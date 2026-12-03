import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H1.R1.H2`

Closes all non-cubic minimum-degree >= 3 graphs up to `N = 22` (`23 <= |V|`) avoiding `C4, C8, C16`
using pure-Nat chunked 960-bit certificate streams (301 words across 37 leaves).

Credit: @animeinc
-/

/- Fast pure-Nat-code chunked 960-bit kernel certificate verifier for arbitrary
minimum-degree >= 3 graphs avoiding 4-, 8-, and 16-cycles (no upper degree cap). -/

namespace W3NonCubicFast
open SimpleGraph Finset
open scoped Classical

def MASK32 : Nat := 0xffffffff

def hasBit (m i : Nat) : Bool := ((m >>> i) &&& 1) == 1

def row (M u : Nat) : Nat := (M >>> (u * 32)) &&& MASK32

def hasEdge (E u v : Nat) : Bool := hasBit E (u * 32 + v)

def setEdge (M u v : Nat) : Nat :=
  M ||| (1 <<< (u * 32 + v)) ||| (1 <<< (v * 32 + u))

def addNbOne (d1 d2 d3 d4 n0 n1 n2 n3 u v : Nat) : Nat × Nat × Nat × Nat :=
  if !hasBit d1 u then (n0 ||| (v <<< (u * 5)), n1, n2, n3)
  else if !hasBit d2 u then (n0, n1 ||| (v <<< (u * 5)), n2, n3)
  else if !hasBit d3 u then (n0, n1, n2 ||| (v <<< (u * 5)), n3)
  else if !hasBit d4 u then (n0, n1, n2, n3 ||| (v <<< (u * 5)))
  else (n0, n1, n2, n3)

def orNeighborsSkip (E mask skip : Nat) (m : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun i ih acc => ih (if i != skip && hasBit mask i then acc ||| row E i else acc))
    m

def countAvail (ru blocked : Nat) (m : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun i ih acc => ih (if hasBit ru i || !hasBit blocked i then acc + 1 else acc))
    m

def readBits (nbits : Nat) (ws : List Nat) (buf bits : Nat) :
    Option (Nat × List Nat × Nat × Nat) :=
  if nbits ≤ bits then
    let mask := (1 <<< nbits) - 1
    some (buf &&& mask, ws, buf >>> nbits, bits - nbits)
  else
    match ws with
    | [] => none
    | w :: ws' =>
      let buf' := buf ||| (w <<< bits)
      let bits' := bits + 960
      if nbits ≤ bits' then
        let mask := (1 <<< nbits) - 1
        some (buf' &&& mask, ws', buf' >>> nbits, bits' - nbits)
      else none

def followSteps1 (E n0 n1 n2 k : Nat) (s : Nat) : Nat → Nat → Nat → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Option Nat)
    (fun _ cur _ _ => some cur)
    (fun _ ih prev cur seen code =>
      let a0 := (n0 >>> (cur * 5)) &&& 31
      let a1 := (n1 >>> (cur * 5)) &&& 31
      let a2 := (n2 >>> (cur * 5)) &&& 31
      let ch := (code &&& 1) == 1
      let nxt :=
        if a0 == prev then (if ch then a2 else a1)
        else if a1 == prev then (if ch then a2 else a0)
        else (if ch then a1 else a0)
      if nxt < k && !hasBit seen nxt && hasEdge E cur nxt then
        ih cur nxt (seen ||| (1 <<< nxt)) (code >>> 1)
      else none)
    s

def followPath1 (E n0 n1 n2 k u steps code : Nat) : Option Nat :=
  let a0 := (n0 >>> (u * 5)) &&& 31
  let a1 := (n1 >>> (u * 5)) &&& 31
  let nxt := if (code &&& 1) == 1 then a1 else a0
  if nxt < k && nxt != u && hasEdge E u nxt then
    followSteps1 E n0 n1 n2 k steps u nxt ((1 <<< u) ||| (1 <<< nxt)) (code >>> 1)
  else none

def followSteps2 (E n0 n1 n2 n3 k : Nat) (s : Nat) : Nat → Nat → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Option Nat)
    (fun cur _ _ => some cur)
    (fun _ ih cur seen code =>
      let idx := code &&& 3
      let nxt :=
        if idx == 0 then (n0 >>> (cur * 5)) &&& 31
        else if idx == 1 then (n1 >>> (cur * 5)) &&& 31
        else if idx == 2 then (n2 >>> (cur * 5)) &&& 31
        else (n3 >>> (cur * 5)) &&& 31
      if nxt < k && !hasBit seen nxt && hasEdge E cur nxt then
        ih nxt (seen ||| (1 <<< nxt)) (code >>> 2)
      else none)
    s

def followSteps5 (E k : Nat) (s : Nat) : Nat → Nat → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Option Nat)
    (fun cur _ _ => some cur)
    (fun _ ih cur seen code =>
      let nxt := code &&& 31
      if nxt < k && !hasBit seen nxt && hasEdge E cur nxt then
        ih nxt (seen ||| (1 <<< nxt)) (code >>> 5)
      else none)
    s

def readWits (E n0 n1 n2 n3 k u : Nat) (wf : Nat) :
    Nat → List Nat → Nat → Nat → Option (Nat × List Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List Nat → Nat → Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ _ _ _ => none)
    (fun _ ih acc ws buf bits =>
      match readBits 1 ws buf bits with
      | none => none
      | some (more, ws1, buf1, bits1) =>
        if more == 0 then some (acc, ws1, buf1, bits1)
        else
          match readBits 2 ws1 buf1 bits1 with
          | none => none
          | some (hdr, ws2, buf2, bits2) =>
            if hdr == 0 then
              match readBits 7 ws2 buf2 bits2 with
              | none => none
              | some (code, ws3, buf3, bits3) =>
                match followPath1 E n0 n1 n2 k u 6 code with
                | none => none
                | some v => ih (acc ||| (1 <<< v)) ws3 buf3 bits3
            else if hdr == 1 then
              match readBits 14 ws2 buf2 bits2 with
              | none => none
              | some (code, ws3, buf3, bits3) =>
                match followSteps2 E n0 n1 n2 n3 k 7 u (1 <<< u) code with
                | none => none
                | some v => ih (acc ||| (1 <<< v)) ws3 buf3 bits3
            else if hdr == 2 then
              match readBits 15 ws2 buf2 bits2 with
              | none => none
              | some (code, ws3, buf3, bits3) =>
                match followPath1 E n0 n1 n2 k u 14 code with
                | none => none
                | some v => ih (acc ||| (1 <<< v)) ws3 buf3 bits3
            else
              match readBits 2 ws2 buf2 bits2 with
              | none => none
              | some (sub, ws3, buf3, bits3) =>
                if sub == 0 then
                  match readBits 30 ws3 buf3 bits3 with
                  | none => none
                  | some (code, ws4, buf4, bits4) =>
                    match followSteps2 E n0 n1 n2 n3 k 15 u (1 <<< u) code with
                    | none => none
                    | some v => ih (acc ||| (1 <<< v)) ws4 buf4 bits4
                else if sub == 1 then
                  match readBits 35 ws3 buf3 bits3 with
                  | none => none
                  | some (code, ws4, buf4, bits4) =>
                    match followSteps5 E k 7 u (1 <<< u) code with
                    | none => none
                    | some v => ih (acc ||| (1 <<< v)) ws4 buf4 bits4
                else if sub == 2 then
                  match readBits 75 ws3 buf3 bits3 with
                  | none => none
                  | some (code, ws4, buf4, bits4) =>
                    match followSteps5 E k 15 u (1 <<< u) code with
                    | none => none
                    | some v => ih (acc ||| (1 <<< v)) ws4 buf4 bits4
                else none)
    wf

def verifyStream (N : Nat) (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    List Nat → Nat → Nat → Option (List Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
      List Nat → Nat → Nat → Option (List Nat × Nat × Nat))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => none)
    (fun _ ih k E X d1 d2 d3 d4 n0 n1 n2 n3 ws buf bits =>
      match readBits 2 ws buf bits with
      | none => none
      | some (tag, ws1, buf1, bits1) =>
        if tag == 0 then
          match readBits 10 ws1 buf1 bits1 with
          | none => none
          | some (uv, ws2, buf2, bits2) =>
            let u := uv &&& 31
            let v := uv >>> 5
            if u < k && v < k && u != v && !hasEdge E u v then
              let E' := setEdge E u v
              let (n0a, n1a, n2a, n3a) := addNbOne d1 d2 d3 d4 n0 n1 n2 n3 u v
              let (n0b, n1b, n2b, n3b) := addNbOne d1 d2 d3 d4 n0a n1a n2a n3a v u
              let b := (1 <<< u) ||| (1 <<< v)
              let d4' := d4 ||| (d3 &&& b)
              let d3' := d3 ||| (d2 &&& b)
              let d2' := d2 ||| (d1 &&& b)
              let d1' := d1 ||| b
              match ih k E' X d1' d2' d3' d4' n0b n1b n2b n3b ws2 buf2 bits2 with
              | none => none
              | some (ws3, buf3, bits3) =>
                let X' := setEdge X u v
                ih k E X' d1 d2 d3 d4 n0 n1 n2 n3 ws3 buf3 bits3
            else none
        else if tag == 1 then
          match readBits 5 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k && k < 32 then
              match readWits E n0 n1 n2 n3 k u 32 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| rn3 ||| extra
                if countAvail ru blocked k 0 < 3 then
                  let E' := setEdge E u k
                  let (n0a, n1a, n2a, n3a) := addNbOne d1 d2 d3 d4 n0 n1 n2 n3 u k
                  let (n0b, n1b, n2b, n3b) := addNbOne d1 d2 d3 d4 n0a n1a n2a n3a k u
                  let b := (1 <<< u) ||| (1 <<< k)
                  let d4' := d4 ||| (d3 &&& b)
                  let d3' := d3 ||| (d2 &&& b)
                  let d2' := d2 ||| (d1 &&& b)
                  let d1' := d1 ||| b
                  ih (k + 1) E' X d1' d2' d3' d4' n0b n1b n2b n3b ws3 buf3 bits3
                else none
            else none
        else if tag == 2 then
          match readBits 5 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k then
              match readWits E n0 n1 n2 n3 k u 32 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| rn3 ||| extra
                if countAvail ru blocked k 0 + (N - k) < 3 then
                  some (ws3, buf3, bits3)
                else none
            else none
        else none)
    fuel

abbrev AtlasEntry := Nat × List (Nat × Nat) × List (Nat × Nat)

def checkIncludedId (k E X : Nat) (pat : AtlasEntry) : Bool :=
  pat.1 == k &&
  pat.2.1.all (fun e => e.1 < k && e.2 < k && hasEdge E e.1 e.2) &&
  pat.2.2.all (fun e => e.1 < k && e.2 < k && hasEdge X e.1 e.2)

def verifyCover (atlas : List AtlasEntry) (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    List Nat → Nat → Nat → Option (List Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
      List Nat → Nat → Nat → Option (List Nat × Nat × Nat))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => none)
    (fun _ ih k E X d1 d2 d3 d4 n0 n1 n2 n3 ws buf bits =>
      match readBits 2 ws buf bits with
      | none => none
      | some (tag, ws1, buf1, bits1) =>
        if tag == 0 then
          match readBits 10 ws1 buf1 bits1 with
          | none => none
          | some (uv, ws2, buf2, bits2) =>
            let u := uv &&& 31
            let v := uv >>> 5
            if u < k && v < k && u != v && !hasEdge E u v then
              let E' := setEdge E u v
              let (n0a, n1a, n2a, n3a) := addNbOne d1 d2 d3 d4 n0 n1 n2 n3 u v
              let (n0b, n1b, n2b, n3b) := addNbOne d1 d2 d3 d4 n0a n1a n2a n3a v u
              let b := (1 <<< u) ||| (1 <<< v)
              let d4' := d4 ||| (d3 &&& b)
              let d3' := d3 ||| (d2 &&& b)
              let d2' := d2 ||| (d1 &&& b)
              let d1' := d1 ||| b
              match ih k E' X d1' d2' d3' d4' n0b n1b n2b n3b ws2 buf2 bits2 with
              | none => none
              | some (ws3, buf3, bits3) =>
                let X' := setEdge X u v
                ih k E X' d1 d2 d3 d4 n0 n1 n2 n3 ws3 buf3 bits3
            else none
        else if tag == 1 then
          match readBits 5 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k && k < 32 then
              match readWits E n0 n1 n2 n3 k u 32 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| rn3 ||| extra
                if countAvail ru blocked k 0 < 3 then
                  let E' := setEdge E u k
                  let (n0a, n1a, n2a, n3a) := addNbOne d1 d2 d3 d4 n0 n1 n2 n3 u k
                  let (n0b, n1b, n2b, n3b) := addNbOne d1 d2 d3 d4 n0a n1a n2a n3a k u
                  let b := (1 <<< u) ||| (1 <<< k)
                  let d4' := d4 ||| (d3 &&& b)
                  let d3' := d3 ||| (d2 &&& b)
                  let d2' := d2 ||| (d1 &&& b)
                  let d1' := d1 ||| b
                  ih (k + 1) E' X d1' d2' d3' d4' n0b n1b n2b n3b ws3 buf3 bits3
                else none
            else none
        else if tag == 3 then
          match readBits 9 ws1 buf1 bits1 with
          | none => none
          | some (pidx, ws2, buf2, bits2) =>
            match atlas[pidx]? with
            | none => none
            | some pat =>
              if checkIncludedId k E X pat then some (ws2, buf2, bits2) else none
        else none)
    fuel

def buildRootE (edges : List (Nat × Nat)) : Nat :=
  edges.foldl (fun E p => setEdge E p.1 p.2) 0

def buildRootX (nonEdges : List (Nat × Nat)) : Nat :=
  nonEdges.foldl (fun X p => setEdge X p.1 p.2) 0

def buildRootHints (edges : List (Nat × Nat)) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  edges.foldl (fun st p =>
    let (d1, d2, d3, d4, n0, n1, n2, n3) := st
    let (n0a, n1a, n2a, n3a) := addNbOne d1 d2 d3 d4 n0 n1 n2 n3 p.1 p.2
    let (n0b, n1b, n2b, n3b) := addNbOne d1 d2 d3 d4 n0a n1a n2a n3a p.2 p.1
    let b := (1 <<< p.1) ||| (1 <<< p.2)
    (d1 ||| b, d2 ||| (d1 &&& b), d3 ||| (d2 &&& b), d4 ||| (d3 &&& b), n0b, n1b, n2b, n3b))
    (0, 0, 0, 0, 0, 0, 0, 0)

def verifyLeaf (N fuel : Nat) (pat : AtlasEntry) (ws : List Nat) : Bool :=
  let E := buildRootE pat.2.1
  let X := buildRootX pat.2.2
  let (d1, d2, d3, d4, n0, n1, n2, n3) := buildRootHints pat.2.1
  (verifyStream N fuel pat.1 E X d1 d2 d3 d4 n0 n1 n2 n3 ws 0 0).isSome

def verifyCoverRoot (atlas : List AtlasEntry) (fuel : Nat) (root : AtlasEntry) (ws : List Nat) : Bool :=
  let E := buildRootE root.2.1
  let X := buildRootX root.2.2
  let (d1, d2, d3, d4, n0, n1, n2, n3) := buildRootHints root.2.1
  (verifyCover atlas fuel root.1 E X d1 d2 d3 d4 n0 n1 n2 n3 ws 0 0).isSome

/- Bitwise bridge lemmas -/

private theorem hasBit_eq_testBit (m i : Nat) : hasBit m i = m.testBit i := by
  simp only [hasBit, Nat.testBit, Nat.land_comm 1 (m >>> i), Nat.and_one_is_mod]
  cases h : (m >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hk : (m >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have : k = 0 := by omega
    subst this; rfl

private theorem hasBit_zero (i : Nat) : hasBit 0 i = false := by
  simp [hasBit_eq_testBit]

private theorem hasBit_lor (a b i : Nat) : hasBit (a ||| b) i = (hasBit a i || hasBit b i) := by
  simp [hasBit_eq_testBit]

private theorem hasBit_one_shl (a i : Nat) : hasBit (1 <<< a) i = decide (a = i) := by
  rw [hasBit_eq_testBit, Nat.testBit_shiftLeft]
  by_cases h : a ≤ i
  · simp only [decide_eq_true h, Bool.true_and]
    by_cases heq : a = i
    · subst heq; simp
    · have hpos : 1 ≤ i - a := by omega
      have : (1 : Nat).testBit (i - a) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt : 1 < 2 ^ (i - a) := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (i - a) := Nat.pow_le_pow_right (by decide) hpos
        simp [Nat.div_eq_of_lt hlt]
      simp [this, heq]
  · simp [h, show a ≠ i by omega]

private theorem testBit_MASK32 {v : Nat} (hv : v < 32) : MASK32.testBit v = true := by
  have hm : MASK32 = 2 ^ 32 - 1 := by decide
  rw [hm, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hv

private theorem hasBit_row {M u v : Nat} (hv : v < 32) :
    hasBit (row M u) v = hasEdge M u v := by
  simp only [row, hasEdge, hasBit_eq_testBit, Nat.testBit_land, Nat.testBit_shiftRight,
    testBit_MASK32 hv, Bool.and_true]

private theorem hasEdge_setEdge {M u v a b : Nat}
    (hu : u < 32) (hv : v < 32) (_ha : a < 32) (hb : b < 32) :
    hasEdge (setEdge M u v) a b = true ↔
      hasEdge M a b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp only [setEdge, hasEdge, hasBit_lor, hasBit_one_shl, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

/- Graph context and minimal labelling invariant (zero hints needed!) -/

structure Context {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  minDeg : ∀ v, 3 ≤ G.degree v
  forbiddenRing : ∀ l : List V, l.length ∈ [4, 8, 16] → l.Nodup → l.IsChain G.Adj →
    (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False

structure Labelling {V : Type*} (G : SimpleGraph V) (k E X : Nat) (f : Nat → V) : Prop where
  hk : k ≤ 32
  inj : ∀ ⦃i j⦄, i < k → j < k → f i = f j → i = j
  edge : ∀ ⦃i j⦄, i < k → j < k → hasEdge E i j = true → G.Adj (f i) (f j)
  missing : ∀ ⦃i j⦄, i < k → j < k → hasEdge X i j = true → ¬ G.Adj (f i) (f j)

variable {V : Type*} {G : SimpleGraph V}

private theorem Labelling.withEdge {k E X : Nat} {f : Nat → V}
    (r : Labelling G k E X f) {u v : Nat} (hu : u < k) (hv : v < k)
    (adj : G.Adj (f u) (f v)) :
    Labelling G k (setEdge E u v) X f := by
  have hk := r.hk
  refine ⟨hk, r.inj, ?_, r.missing⟩
  intro i j hi hj h
  rcases (hasEdge_setEdge (by omega) (by omega) (by omega) (by omega)).mp h with
    h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact r.edge hi hj h
  · exact adj
  · exact adj.symm

private theorem Labelling.withMissing {k E X : Nat} {f : Nat → V}
    (r : Labelling G k E X f) {u v : Nat} (hu : u < k) (hv : v < k)
    (nadj : ¬ G.Adj (f u) (f v)) :
    Labelling G k E (setEdge X u v) f := by
  have hk := r.hk
  refine ⟨hk, r.inj, r.edge, ?_⟩
  intro i j hi hj h
  rcases (hasEdge_setEdge (by omega) (by omega) (by omega) (by omega)).mp h with
    h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact r.missing hi hj h
  · exact nadj
  · exact fun h' => nadj h'.symm

private theorem Labelling.withNewVertex {k E X : Nat} {f : Nat → V}
    (r : Labelling G k E X f) {u : Nat} {w : V} (hu : u < k) (hk32 : k < 32)
    (hfresh : ∀ i, i < k → f i ≠ w) (hadj : G.Adj (f u) w)
    (hE_bnd : ∀ i j, i < 32 → j < 32 → hasEdge E i j = true → i < k ∧ j < k)
    (hX_bnd : ∀ i j, i < 32 → j < 32 → hasEdge X i j = true → i < k ∧ j < k) :
    Labelling G (k + 1) (setEdge E u k) X (fun i => if i = k then w else f i) := by
  have hk := r.hk
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i j hi hj heq
    by_cases hik : i = k <;> by_cases hjk : j = k
    · omega
    · simp only [hik, ↓reduceIte, hjk] at heq
      exact absurd heq.symm (hfresh j (by omega))
    · simp only [hik, ↓reduceIte, hjk] at heq
      exact absurd heq (hfresh i (by omega))
    · simp only [hik, ↓reduceIte, hjk] at heq
      exact r.inj (by omega) (by omega) heq
  · intro i j hi hj h
    rcases (hasEdge_setEdge (by omega) hk32 (by omega) (by omega)).mp h with
      h | ⟨hiu, hjk⟩ | ⟨hik, hju⟩
    · have ⟨hi', hj'⟩ := hE_bnd i j (by omega) (by omega) h
      simp only [show i ≠ k by omega, show j ≠ k by omega, ↓reduceIte]
      exact r.edge hi' hj' h
    · rw [hiu, hjk]; simp only [show u ≠ k by omega, ↓reduceIte]; exact hadj
    · rw [hik, hju]; simp only [show u ≠ k by omega, ↓reduceIte]; exact hadj.symm
  · intro i j hi hj h
    have ⟨hi', hj'⟩ := hX_bnd i j (by omega) (by omega) h
    simp only [show i ≠ k by omega, show j ≠ k by omega, ↓reduceIte]
    exact r.missing hi' hj' h

/- Soundness of `orNeighborsSkip` (auto C_4 blocking) -/

private theorem orNeighborsSkip_sound {E mask skip : Nat} :
    ∀ (m acc v : Nat), v < 32 →
      hasBit (orNeighborsSkip E mask skip m acc) v = true →
      hasBit acc v = true ∨ ∃ i < m, i ≠ skip ∧ hasBit mask i = true ∧ hasEdge E i v = true
  | 0, acc, v, _, h => Or.inl h
  | m + 1, acc, v, hv, h => by
    change hasBit (orNeighborsSkip E mask skip m
      (if m != skip && hasBit mask m then acc ||| row E m else acc)) v = true at h
    rcases orNeighborsSkip_sound m _ v hv h with h1 | ⟨i, hi, his, hmi, hei⟩
    · by_cases hc : (m != skip && hasBit mask m) = true
      · rw [if_pos hc] at h1
        rw [hasBit_lor, Bool.or_eq_true] at h1
        rcases h1 with ha | hr
        · exact Or.inl ha
        · rw [hasBit_row hv] at hr
          simp only [Bool.and_eq_true, bne_iff_ne] at hc
          exact Or.inr ⟨m, Nat.lt_succ_self m, hc.1, hc.2, hr⟩
      · rw [if_neg hc] at h1; exact Or.inl h1
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, his, hmi, hei⟩

private theorem auto_c4_not_adj [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {k E X : Nat} {f : Nat → V} (r : Labelling G k E X f)
    {u v : Nat} (hu : u < k) (hv : v < k) (huv : u ≠ v) (hnoE : hasEdge E u v = false)
    (hrn3 : hasBit (orNeighborsSkip E (orNeighborsSkip E (row E u) u k 0) u k 0) v = true) :
    ¬ G.Adj (f u) (f v) := by
  have hk := r.hk
  rcases orNeighborsSkip_sound k 0 v (by omega) hrn3 with h0 | ⟨b, hb, hbu, hmb, hbv⟩
  · rw [hasBit_zero] at h0; cases h0
  rcases orNeighborsSkip_sound k 0 b (by omega) hmb with h0 | ⟨a, ha, hau, hma, hab⟩
  · rw [hasBit_zero] at h0; cases h0
  rw [hasBit_row (by omega)] at hma
  have hav : a ≠ v := by
    intro h; subst h; rw [hma] at hnoE; cases hnoE
  intro hadj
  have eua := r.edge hu ha hma
  have eab := r.edge ha hb hab
  have ebv := r.edge hb hv hbv
  have hnd : ([f u, f a, f b, f v] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨eua.ne, fun h => hbu (r.inj hu hb h).symm, fun h => huv (r.inj hu hv h)⟩,
      ⟨eab.ne, fun h => hav (r.inj ha hv h)⟩, ⟨ebv.ne, not_false⟩⟩
  have hch : ([f u, f a, f b, f v] : List V).IsChain G.Adj := by simp [eua, eab, ebv]
  exact ctx.forbiddenRing [f u, f a, f b, f v] (show 4 ∈ [4, 8, 16] by decide) hnd hch
    (fun _ => hadj.symm)

/- Soundness of pure-Nat witness paths (`followSteps1`, `followSteps2`, `followSteps5`) -/

private theorem followSteps1_succ (E n0 n1 n2 k s prev cur seen code : Nat) :
    followSteps1 E n0 n1 n2 k (s + 1) prev cur seen code =
      (let a0 := (n0 >>> (cur * 5)) &&& 31
       let a1 := (n1 >>> (cur * 5)) &&& 31
       let a2 := (n2 >>> (cur * 5)) &&& 31
       let ch := (code &&& 1) == 1
       let nxt :=
         if a0 == prev then (if ch then a2 else a1)
         else if a1 == prev then (if ch then a2 else a0)
         else (if ch then a1 else a0)
       if nxt < k && !hasBit seen nxt && hasEdge E cur nxt then
         followSteps1 E n0 n1 n2 k s cur nxt (seen ||| (1 <<< nxt)) (code >>> 1)
       else none) := rfl

private theorem followSteps2_succ (E n0 n1 n2 n3 k s cur seen code : Nat) :
    followSteps2 E n0 n1 n2 n3 k (s + 1) cur seen code =
      (let idx := code &&& 3
       let nxt :=
         if idx == 0 then (n0 >>> (cur * 5)) &&& 31
         else if idx == 1 then (n1 >>> (cur * 5)) &&& 31
         else if idx == 2 then (n2 >>> (cur * 5)) &&& 31
         else (n3 >>> (cur * 5)) &&& 31
       if nxt < k && !hasBit seen nxt && hasEdge E cur nxt then
         followSteps2 E n0 n1 n2 n3 k s nxt (seen ||| (1 <<< nxt)) (code >>> 2)
       else none) := rfl

private theorem followSteps5_succ (E k s cur seen code : Nat) :
    followSteps5 E k (s + 1) cur seen code =
      (let nxt := code &&& 31
       if nxt < k && !hasBit seen nxt && hasEdge E cur nxt then
         followSteps5 E k s nxt (seen ||| (1 <<< nxt)) (code >>> 5)
       else none) := rfl

private theorem followSteps1_sound {k E X n0 n1 n2 : Nat} {f : Nat → V} (r : Labelling G k E X f) :
    ∀ (s prev cur seen code v : Nat) (pref : List Nat),
      cur < k →
      (∀ x ∈ pref, x < k ∧ hasBit seen x = true) →
      pref.Nodup →
      (pref.map f).IsChain G.Adj →
      (∀ h : pref ≠ [], pref.getLast h = cur) →
      followSteps1 E n0 n1 n2 k s prev cur seen code = some v →
      ∃ L : List Nat,
        L.length = pref.length + s ∧
        L.Nodup ∧
        (∀ x ∈ L, x < k) ∧
        (L.map f).IsChain G.Adj ∧
        (∀ h : pref ≠ [], ∀ hL : L ≠ [], L.head hL = pref.head h) ∧
        (∀ hL : L ≠ [], L.getLast hL = v)
  | 0, prev, cur, seen, code, v, pref, _, _, hnd, hch, hlast, h => by
    change some cur = some v at h
    injection h with hcv; subst hcv
    refine ⟨pref, by simp, hnd, fun x hx => (by
      exact (‹∀ x ∈ pref, x < k ∧ hasBit seen x = true› x hx).1), hch,
      fun _ _ => rfl, hlast⟩
  | s + 1, prev, cur, seen, code, v, pref, hcur, hseen, hnd, hch, hlast, h => by
    rw [followSteps1_succ] at h
    dsimp only at h
    set nxt :=
      if ((n0 >>> (cur * 5)) &&& 31) == prev then
        (if ((code &&& 1) == 1) then (n2 >>> (cur * 5)) &&& 31 else (n1 >>> (cur * 5)) &&& 31)
      else if ((n1 >>> (cur * 5)) &&& 31) == prev then
        (if ((code &&& 1) == 1) then (n2 >>> (cur * 5)) &&& 31 else (n0 >>> (cur * 5)) &&& 31)
      else
        (if ((code &&& 1) == 1) then (n1 >>> (cur * 5)) &&& 31 else (n0 >>> (cur * 5)) &&& 31)
    change (if nxt < k && !hasBit seen nxt && hasEdge E cur nxt then
      followSteps1 E n0 n1 n2 k s cur nxt (seen ||| (1 <<< nxt)) (code >>> 1) else none) = some v at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨hnxt_lt, hnotseen⟩, hedge⟩ := hcond
      have hnxt_not_pref : nxt ∉ pref := fun hm => by
        have hs := (hseen nxt hm).2; rw [hs] at hnotseen; cases hnotseen
      have hnd' : (pref ++ [nxt]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact fun he => hnxt_not_pref (he ▸ ha)⟩
      have hch' : ((pref ++ [nxt]).map f).IsChain G.Adj := by
        rw [List.map_append, List.map_singleton]
        cases hpref : pref with
        | nil => simp
        | cons a as =>
          subst hpref
          have hgl := hlast (by simp)
          have hlast_f : ((a :: as).map f).getLast (by simp) = f cur := by
            rw [List.getLast_map (by simp), hgl]
          exact List.IsChain.append hch (List.isChain_singleton _) (by
            intro x hx y hy
            rw [Option.mem_def] at hx hy
            rw [List.getLast?_eq_some_getLast (by simp)] at hx
            simp only [List.head?_cons] at hy
            injection hx with hx; injection hy with hy
            rw [← hx, ← hy, hlast_f]
            exact r.edge hcur hnxt_lt hedge)
      have hseen' : ∀ x ∈ pref ++ [nxt], x < k ∧ hasBit (seen ||| (1 <<< nxt)) x = true := by
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hp | rfl
        · exact ⟨(hseen x hp).1, by rw [hasBit_lor, (hseen x hp).2]; rfl⟩
        · exact ⟨hnxt_lt, by rw [hasBit_lor, hasBit_one_shl]; simp⟩
      have hlast' : ∀ hne : pref ++ [nxt] ≠ [], (pref ++ [nxt]).getLast hne = nxt := by
        intro _; exact List.getLast_concat
      obtain ⟨L, hlen, hLnd, hLlt, hLch, hLhd, hLgl⟩ :=
        followSteps1_sound r s cur nxt (seen ||| (1 <<< nxt)) (code >>> 1) v (pref ++ [nxt])
          hnxt_lt hseen' hnd' hch' hlast' h
      refine ⟨L, by rw [hlen, List.length_append, List.length_singleton]; omega,
        hLnd, hLlt, hLch, ?_, hLgl⟩
      intro hpne hLne
      have hp'ne : pref ++ [nxt] ≠ [] := by simp
      rw [hLhd hp'ne hLne]
      cases pref with
      | nil => exact absurd rfl hpne
      | cons a as => rfl
    · cases h

private theorem followPath1_sound [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {k E X n0 n1 n2 : Nat} {f : Nat → V} (r : Labelling G k E X f)
    {u steps code v : Nat} (hu : u < k) (hsteps : steps = 6 ∨ steps = 14)
    (hfp : followPath1 E n0 n1 n2 k u steps code = some v) :
    v < k ∧ ¬ G.Adj (f u) (f v) := by
  unfold followPath1 at hfp
  dsimp only at hfp
  set nxt := if ((code &&& 1) == 1) then (n1 >>> (u * 5)) &&& 31 else (n0 >>> (u * 5)) &&& 31
  change (if nxt < k && nxt != u && hasEdge E u nxt then
    followSteps1 E n0 n1 n2 k steps u nxt ((1 <<< u) ||| (1 <<< nxt)) (code >>> 1) else none) = some v at hfp
  split at hfp
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
    obtain ⟨⟨hnxt_lt, hne⟩, hedge⟩ := hcond
    have hnd2 : ([u, nxt] : List Nat).Nodup := by simp [hne.symm]
    have hch2 : (([u, nxt] : List Nat).map f).IsChain G.Adj := by
      simp [r.edge hu hnxt_lt hedge]
    have hseen2 : ∀ x ∈ ([u, nxt] : List Nat), x < k ∧ hasBit ((1 <<< u) ||| (1 <<< nxt)) x = true := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hu, by simp [hasBit_lor, hasBit_one_shl]⟩
      · exact ⟨hnxt_lt, by simp [hasBit_lor, hasBit_one_shl]⟩
    obtain ⟨L, hlen, hLnd, hLlt, hLch, hLhd, hLgl⟩ :=
      followSteps1_sound r steps u nxt ((1 <<< u) ||| (1 <<< nxt)) (code >>> 1) v [u, nxt]
        hnxt_lt hseen2 hnd2 hch2 (fun _ => rfl) hfp
    have hLne : L ≠ [] := by intro h0; subst h0; simp at hlen; omega
    have hv_lt : v < k := hLlt v (by rw [← hLgl hLne]; exact List.getLast_mem hLne)
    refine ⟨hv_lt, fun hadj => ?_⟩
    have hlen' : (L.map f).length ∈ [4, 8, 16] := by
      rw [List.length_map, hlen]; simp only [List.length_cons, List.length_nil]
      rcases hsteps with rfl | rfl <;> decide
    have hndf : (L.map f).Nodup := by
      refine hLnd.map_on ?_
      intro a ha b hb heq
      exact r.inj (hLlt a ha) (hLlt b hb) heq
    refine ctx.forbiddenRing (L.map f) hlen' hndf hLch ?_
    intro hne_m
    rw [List.getLast_map hne_m, List.head_map hne_m, hLgl hLne, hLhd (by simp) hLne]
    exact hadj.symm
  · cases hfp

private theorem followSteps2_sound {k E X n0 n1 n2 n3 : Nat} {f : Nat → V} (r : Labelling G k E X f) :
    ∀ (s cur seen code v : Nat) (pref : List Nat),
      cur < k →
      (∀ x ∈ pref, x < k ∧ hasBit seen x = true) →
      pref.Nodup →
      (pref.map f).IsChain G.Adj →
      (∀ h : pref ≠ [], pref.getLast h = cur) →
      followSteps2 E n0 n1 n2 n3 k s cur seen code = some v →
      ∃ L : List Nat,
        L.length = pref.length + s ∧
        L.Nodup ∧
        (∀ x ∈ L, x < k) ∧
        (L.map f).IsChain G.Adj ∧
        (∀ h : pref ≠ [], ∀ hL : L ≠ [], L.head hL = pref.head h) ∧
        (∀ hL : L ≠ [], L.getLast hL = v)
  | 0, cur, seen, code, v, pref, _, hseen, hnd, hch, hlast, h => by
    change some cur = some v at h
    injection h with hcv; subst hcv
    exact ⟨pref, by simp, hnd, fun x hx => (hseen x hx).1, hch, fun _ _ => rfl, hlast⟩
  | s + 1, cur, seen, code, v, pref, hcur, hseen, hnd, hch, hlast, h => by
    rw [followSteps2_succ] at h
    dsimp only at h
    set idx := code &&& 3
    set nxt :=
      if idx == 0 then (n0 >>> (cur * 5)) &&& 31
      else if idx == 1 then (n1 >>> (cur * 5)) &&& 31
      else if idx == 2 then (n2 >>> (cur * 5)) &&& 31
      else (n3 >>> (cur * 5)) &&& 31
    change (if nxt < k && !hasBit seen nxt && hasEdge E cur nxt then
      followSteps2 E n0 n1 n2 n3 k s nxt (seen ||| (1 <<< nxt)) (code >>> 2) else none) = some v at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨hnxt_lt, hnotseen⟩, hedge⟩ := hcond
      have hnxt_not_pref : nxt ∉ pref := fun hm => by
        have hs := (hseen nxt hm).2; rw [hs] at hnotseen; cases hnotseen
      have hnd' : (pref ++ [nxt]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact fun he => hnxt_not_pref (he ▸ ha)⟩
      have hch' : ((pref ++ [nxt]).map f).IsChain G.Adj := by
        rw [List.map_append, List.map_singleton]
        cases hpref : pref with
        | nil => simp
        | cons a as =>
          subst hpref
          have hgl := hlast (by simp)
          have hlast_f : ((a :: as).map f).getLast (by simp) = f cur := by
            rw [List.getLast_map (by simp), hgl]
          exact List.IsChain.append hch (List.isChain_singleton _) (by
            intro x hx y hy
            rw [Option.mem_def] at hx hy
            rw [List.getLast?_eq_some_getLast (by simp)] at hx
            simp only [List.head?_cons] at hy
            injection hx with hx; injection hy with hy
            rw [← hx, ← hy, hlast_f]
            exact r.edge hcur hnxt_lt hedge)
      have hseen' : ∀ x ∈ pref ++ [nxt], x < k ∧ hasBit (seen ||| (1 <<< nxt)) x = true := by
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hp | rfl
        · exact ⟨(hseen x hp).1, by rw [hasBit_lor, (hseen x hp).2]; rfl⟩
        · exact ⟨hnxt_lt, by rw [hasBit_lor, hasBit_one_shl]; simp⟩
      obtain ⟨L, hlen, hLnd, hLlt, hLch, hLhd, hLgl⟩ :=
        followSteps2_sound r s nxt (seen ||| (1 <<< nxt)) (code >>> 2) v (pref ++ [nxt])
          hnxt_lt hseen' hnd' hch' (fun _ => List.getLast_concat) h
      refine ⟨L, by rw [hlen, List.length_append, List.length_singleton]; omega,
        hLnd, hLlt, hLch, ?_, hLgl⟩
      intro hpne hLne
      rw [hLhd (by simp) hLne]
      cases pref with
      | nil => exact absurd rfl hpne
      | cons a as => rfl
    · cases h

private theorem followPath2_sound [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {k E X n0 n1 n2 n3 : Nat} {f : Nat → V} (r : Labelling G k E X f)
    {u steps code v : Nat} (hu : u < k) (hsteps : steps = 7 ∨ steps = 15)
    (hfp : followSteps2 E n0 n1 n2 n3 k steps u (1 <<< u) code = some v) :
    v < k ∧ ¬ G.Adj (f u) (f v) := by
  have hseen1 : ∀ x ∈ ([u] : List Nat), x < k ∧ hasBit (1 <<< u) x = true := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨hu, by rw [hasBit_one_shl]; simp⟩
  obtain ⟨L, hlen, hLnd, hLlt, hLch, hLhd, hLgl⟩ :=
    followSteps2_sound r steps u (1 <<< u) code v [u] hu hseen1 (List.nodup_singleton _)
      (List.isChain_singleton _) (fun _ => rfl) hfp
  have hLne : L ≠ [] := by intro h0; subst h0; simp at hlen; omega
  have hv_lt : v < k := hLlt v (by rw [← hLgl hLne]; exact List.getLast_mem hLne)
  refine ⟨hv_lt, fun hadj => ?_⟩
  have hlen' : (L.map f).length ∈ [4, 8, 16] := by
    rw [List.length_map, hlen]; simp only [List.length_singleton]
    rcases hsteps with rfl | rfl <;> decide
  have hndf : (L.map f).Nodup := hLnd.map_on (fun a ha b hb heq => r.inj (hLlt a ha) (hLlt b hb) heq)
  refine ctx.forbiddenRing (L.map f) hlen' hndf hLch ?_
  intro hne_m
  rw [List.getLast_map hne_m, List.head_map hne_m, hLgl hLne, hLhd (by simp) hLne]
  exact hadj.symm

private theorem followSteps5_sound {k E X : Nat} {f : Nat → V} (r : Labelling G k E X f) :
    ∀ (s cur seen code v : Nat) (pref : List Nat),
      cur < k →
      (∀ x ∈ pref, x < k ∧ hasBit seen x = true) →
      pref.Nodup →
      (pref.map f).IsChain G.Adj →
      (∀ h : pref ≠ [], pref.getLast h = cur) →
      followSteps5 E k s cur seen code = some v →
      ∃ L : List Nat,
        L.length = pref.length + s ∧
        L.Nodup ∧
        (∀ x ∈ L, x < k) ∧
        (L.map f).IsChain G.Adj ∧
        (∀ h : pref ≠ [], ∀ hL : L ≠ [], L.head hL = pref.head h) ∧
        (∀ hL : L ≠ [], L.getLast hL = v)
  | 0, cur, seen, code, v, pref, _, hseen, hnd, hch, hlast, h => by
    change some cur = some v at h
    injection h with hcv; subst hcv
    exact ⟨pref, by simp, hnd, fun x hx => (hseen x hx).1, hch, fun _ _ => rfl, hlast⟩
  | s + 1, cur, seen, code, v, pref, hcur, hseen, hnd, hch, hlast, h => by
    rw [followSteps5_succ] at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨hnxt_lt, hnotseen⟩, hedge⟩ := hcond
      set nxt := code &&& 31
      have hnxt_not_pref : nxt ∉ pref := fun hm => by
        have hs := (hseen nxt hm).2; rw [hs] at hnotseen; cases hnotseen
      have hnd' : (pref ++ [nxt]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact fun he => hnxt_not_pref (he ▸ ha)⟩
      have hch' : ((pref ++ [nxt]).map f).IsChain G.Adj := by
        rw [List.map_append, List.map_singleton]
        cases hpref : pref with
        | nil => simp
        | cons a as =>
          subst hpref
          have hgl := hlast (by simp)
          have hlast_f : ((a :: as).map f).getLast (by simp) = f cur := by
            rw [List.getLast_map (by simp), hgl]
          exact List.IsChain.append hch (List.isChain_singleton _) (by
            intro x hx y hy
            rw [Option.mem_def] at hx hy
            rw [List.getLast?_eq_some_getLast (by simp)] at hx
            simp only [List.head?_cons] at hy
            injection hx with hx; injection hy with hy
            rw [← hx, ← hy, hlast_f]
            exact r.edge hcur hnxt_lt hedge)
      have hseen' : ∀ x ∈ pref ++ [nxt], x < k ∧ hasBit (seen ||| (1 <<< nxt)) x = true := by
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hp | rfl
        · exact ⟨(hseen x hp).1, by rw [hasBit_lor, (hseen x hp).2]; rfl⟩
        · exact ⟨hnxt_lt, by rw [hasBit_lor, hasBit_one_shl]; simp⟩
      obtain ⟨L, hlen, hLnd, hLlt, hLch, hLhd, hLgl⟩ :=
        followSteps5_sound r s nxt (seen ||| (1 <<< nxt)) (code >>> 5) v (pref ++ [nxt])
          hnxt_lt hseen' hnd' hch' (fun _ => List.getLast_concat) h
      refine ⟨L, by rw [hlen, List.length_append, List.length_singleton]; omega,
        hLnd, hLlt, hLch, ?_, hLgl⟩
      intro hpne hLne
      rw [hLhd (by simp) hLne]
      cases pref with
      | nil => exact absurd rfl hpne
      | cons a as => rfl
    · cases h

private theorem followPath5_sound [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {k E X : Nat} {f : Nat → V} (r : Labelling G k E X f)
    {u steps code v : Nat} (hu : u < k) (hsteps : steps = 7 ∨ steps = 15)
    (hfp : followSteps5 E k steps u (1 <<< u) code = some v) :
    v < k ∧ ¬ G.Adj (f u) (f v) := by
  have hseen1 : ∀ x ∈ ([u] : List Nat), x < k ∧ hasBit (1 <<< u) x = true := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨hu, by rw [hasBit_one_shl]; simp⟩
  obtain ⟨L, hlen, hLnd, hLlt, hLch, hLhd, hLgl⟩ :=
    followSteps5_sound r steps u (1 <<< u) code v [u] hu hseen1 (List.nodup_singleton _)
      (List.isChain_singleton _) (fun _ => rfl) hfp
  have hLne : L ≠ [] := by intro h0; subst h0; simp at hlen; omega
  have hv_lt : v < k := hLlt v (by rw [← hLgl hLne]; exact List.getLast_mem hLne)
  refine ⟨hv_lt, fun hadj => ?_⟩
  have hlen' : (L.map f).length ∈ [4, 8, 16] := by
    rw [List.length_map, hlen]; simp only [List.length_singleton]
    rcases hsteps with rfl | rfl <;> decide
  have hndf : (L.map f).Nodup := hLnd.map_on (fun a ha b hb heq => r.inj (hLlt a ha) (hLlt b hb) heq)
  refine ctx.forbiddenRing (L.map f) hlen' hndf hLch ?_
  intro hne_m
  rw [List.getLast_map hne_m, List.head_map hne_m, hLgl hLne, hLhd (by simp) hLne]
  exact hadj.symm

/- Soundness of `readWits` -/

private theorem readWits_succ (E n0 n1 n2 n3 k u wf acc : Nat) (ws : List Nat) (buf bits : Nat) :
    readWits E n0 n1 n2 n3 k u (wf + 1) acc ws buf bits =
      match readBits 1 ws buf bits with
      | none => none
      | some (more, ws1, buf1, bits1) =>
        if more == 0 then some (acc, ws1, buf1, bits1)
        else
          match readBits 2 ws1 buf1 bits1 with
          | none => none
          | some (hdr, ws2, buf2, bits2) =>
            if hdr == 0 then
              match readBits 7 ws2 buf2 bits2 with
              | none => none
              | some (code, ws3, buf3, bits3) =>
                match followPath1 E n0 n1 n2 k u 6 code with
                | none => none
                | some v => readWits E n0 n1 n2 n3 k u wf (acc ||| (1 <<< v)) ws3 buf3 bits3
            else if hdr == 1 then
              match readBits 14 ws2 buf2 bits2 with
              | none => none
              | some (code, ws3, buf3, bits3) =>
                match followSteps2 E n0 n1 n2 n3 k 7 u (1 <<< u) code with
                | none => none
                | some v => readWits E n0 n1 n2 n3 k u wf (acc ||| (1 <<< v)) ws3 buf3 bits3
            else if hdr == 2 then
              match readBits 15 ws2 buf2 bits2 with
              | none => none
              | some (code, ws3, buf3, bits3) =>
                match followPath1 E n0 n1 n2 k u 14 code with
                | none => none
                | some v => readWits E n0 n1 n2 n3 k u wf (acc ||| (1 <<< v)) ws3 buf3 bits3
            else
              match readBits 2 ws2 buf2 bits2 with
              | none => none
              | some (sub, ws3, buf3, bits3) =>
                if sub == 0 then
                  match readBits 30 ws3 buf3 bits3 with
                  | none => none
                  | some (code, ws4, buf4, bits4) =>
                    match followSteps2 E n0 n1 n2 n3 k 15 u (1 <<< u) code with
                    | none => none
                    | some v => readWits E n0 n1 n2 n3 k u wf (acc ||| (1 <<< v)) ws4 buf4 bits4
                else if sub == 1 then
                  match readBits 35 ws3 buf3 bits3 with
                  | none => none
                  | some (code, ws4, buf4, bits4) =>
                    match followSteps5 E k 7 u (1 <<< u) code with
                    | none => none
                    | some v => readWits E n0 n1 n2 n3 k u wf (acc ||| (1 <<< v)) ws4 buf4 bits4
                else if sub == 2 then
                  match readBits 75 ws3 buf3 bits3 with
                  | none => none
                  | some (code, ws4, buf4, bits4) =>
                    match followSteps5 E k 15 u (1 <<< u) code with
                    | none => none
                    | some v => readWits E n0 n1 n2 n3 k u wf (acc ||| (1 <<< v)) ws4 buf4 bits4
                else none := rfl

private theorem readWits_sound [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {k E X n0 n1 n2 n3 u : Nat} {f : Nat → V} (r : Labelling G k E X f)
    (hu : u < k) :
    ∀ (wf acc : Nat) (ws : List Nat) (buf bits extra : Nat) (ws' : List Nat) (buf' bits' : Nat),
      (∀ v, v < k → hasBit acc v = true → ¬ G.Adj (f u) (f v)) →
      readWits E n0 n1 n2 n3 k u wf acc ws buf bits = some (extra, ws', buf', bits') →
      ∀ v, v < k → hasBit extra v = true → ¬ G.Adj (f u) (f v)
  | 0, _, _, _, _, _, _, _, _, _, h => by change none = some _ at h; cases h
  | wf + 1, acc, ws, buf, bits, extra, ws', buf', bits', hacc, h => by
    rw [readWits_succ] at h
    cases hr1 : readBits 1 ws buf bits with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨more, ws1, buf1, bits1⟩
      rw [hr1] at h; dsimp only at h
      by_cases hm : (more == 0) = true
      · rw [if_pos hm] at h
        injection h with hp; cases hp; exact hacc
      · rw [if_neg hm] at h
        cases hr2 : readBits 2 ws1 buf1 bits1 with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨hdr, ws2, buf2, bits2⟩
          rw [hr2] at h; dsimp only at h
          have step_ih : ∀ (v : Nat) (wsx : List Nat) (bufx bitsx : Nat),
              ¬ G.Adj (f u) (f v) →
              readWits E n0 n1 n2 n3 k u wf (acc ||| (1 <<< v)) wsx bufx bitsx =
                some (extra, ws', buf', bits') →
              ∀ z, z < k → hasBit extra z = true → ¬ G.Adj (f u) (f z) := by
            intro v wsx bufx bitsx hnv hrec
            refine readWits_sound ctx r hu wf (acc ||| (1 <<< v)) wsx bufx bitsx extra ws' buf' bits' ?_ hrec
            intro z hz hbz
            rw [hasBit_lor, Bool.or_eq_true] at hbz
            rcases hbz with ha | hb
            · exact hacc z hz ha
            · rw [hasBit_one_shl, decide_eq_true_eq] at hb; subst hb; exact hnv
          by_cases h0 : (hdr == 0) = true
          · rw [if_pos h0] at h
            cases hr3 : readBits 7 ws2 buf2 bits2 with
            | none => rw [hr3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨code, ws3, buf3, bits3⟩
              rw [hr3] at h; dsimp only at h
              cases hf : followPath1 E n0 n1 n2 k u 6 code with
              | none => rw [hf] at h; cases h
              | some v =>
                rw [hf] at h
                exact step_ih v ws3 buf3 bits3 (followPath1_sound ctx r hu (Or.inl rfl) hf).2 h
          · rw [if_neg h0] at h
            by_cases h1 : (hdr == 1) = true
            · rw [if_pos h1] at h
              cases hr3 : readBits 14 ws2 buf2 bits2 with
              | none => rw [hr3] at h; cases h
              | some p3 =>
                rcases p3 with ⟨code, ws3, buf3, bits3⟩
                rw [hr3] at h; dsimp only at h
                cases hf : followSteps2 E n0 n1 n2 n3 k 7 u (1 <<< u) code with
                | none => rw [hf] at h; cases h
                | some v =>
                  rw [hf] at h
                  exact step_ih v ws3 buf3 bits3 (followPath2_sound ctx r hu (Or.inl rfl) hf).2 h
            · rw [if_neg h1] at h
              by_cases h2 : (hdr == 2) = true
              · rw [if_pos h2] at h
                cases hr3 : readBits 15 ws2 buf2 bits2 with
                | none => rw [hr3] at h; cases h
                | some p3 =>
                  rcases p3 with ⟨code, ws3, buf3, bits3⟩
                  rw [hr3] at h; dsimp only at h
                  cases hf : followPath1 E n0 n1 n2 k u 14 code with
                  | none => rw [hf] at h; cases h
                  | some v =>
                    rw [hf] at h
                    exact step_ih v ws3 buf3 bits3 (followPath1_sound ctx r hu (Or.inr rfl) hf).2 h
              · rw [if_neg h2] at h
                cases hr3 : readBits 2 ws2 buf2 bits2 with
                | none => rw [hr3] at h; cases h
                | some p3 =>
                  rcases p3 with ⟨sub, ws3, buf3, bits3⟩
                  rw [hr3] at h; dsimp only at h
                  by_cases hs0 : (sub == 0) = true
                  · rw [if_pos hs0] at h
                    cases hr4 : readBits 30 ws3 buf3 bits3 with
                    | none => rw [hr4] at h; cases h
                    | some p4 =>
                      rcases p4 with ⟨code, ws4, buf4, bits4⟩
                      rw [hr4] at h; dsimp only at h
                      cases hf : followSteps2 E n0 n1 n2 n3 k 15 u (1 <<< u) code with
                      | none => rw [hf] at h; cases h
                      | some v =>
                        rw [hf] at h
                        exact step_ih v ws4 buf4 bits4 (followPath2_sound ctx r hu (Or.inr rfl) hf).2 h
                  · rw [if_neg hs0] at h
                    by_cases hs1 : (sub == 1) = true
                    · rw [if_pos hs1] at h
                      cases hr4 : readBits 35 ws3 buf3 bits3 with
                      | none => rw [hr4] at h; cases h
                      | some p4 =>
                        rcases p4 with ⟨code, ws4, buf4, bits4⟩
                        rw [hr4] at h; dsimp only at h
                        cases hf : followSteps5 E k 7 u (1 <<< u) code with
                        | none => rw [hf] at h; cases h
                        | some v =>
                          rw [hf] at h
                          exact step_ih v ws4 buf4 bits4 (followPath5_sound ctx r hu (Or.inl rfl) hf).2 h
                    · rw [if_neg hs1] at h
                      by_cases hs2 : (sub == 2) = true
                      · rw [if_pos hs2] at h
                        cases hr4 : readBits 75 ws3 buf3 bits3 with
                        | none => rw [hr4] at h; cases h
                        | some p4 =>
                          rcases p4 with ⟨code, ws4, buf4, bits4⟩
                          rw [hr4] at h; dsimp only at h
                          cases hf : followSteps5 E k 15 u (1 <<< u) code with
                          | none => rw [hf] at h; cases h
                          | some v =>
                            rw [hf] at h
                            exact step_ih v ws4 buf4 bits4 (followPath5_sound ctx r hu (Or.inr rfl) hf).2 h
                      · rw [if_neg hs2] at h; cases h

/- Soundness of `countAvail` and fresh-neighbor / failure steps -/

private theorem countAvail_succ (ru blocked m acc : Nat) :
    countAvail ru blocked (m + 1) acc =
      countAvail ru blocked m (if hasBit ru m || !hasBit blocked m then acc + 1 else acc) := rfl

private theorem countAvail_eq (ru blocked : Nat) :
    ∀ (m acc : Nat),
      countAvail ru blocked m acc =
        acc + ((Finset.range m).filter (fun i => hasBit ru i || !hasBit blocked i)).card
  | 0, acc => by simp [countAvail]
  | m + 1, acc => by
    rw [countAvail_succ, countAvail_eq ru blocked m, Finset.range_add_one, Finset.filter_insert]
    by_cases hc : (hasBit ru m || !hasBit blocked m) = true
    · rw [if_pos hc, if_pos hc, Finset.card_insert_of_notMem (by simp)]; omega
    · rw [if_neg hc, if_neg hc]

private theorem labeled_nbrs_le_countAvail [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {k E X u extra : Nat} {f : Nat → V} (r : Labelling G k E X f)
    (hu : u < k)
    (hextra : ∀ v, v < k → hasBit extra v = true → ¬ G.Adj (f u) (f v)) :
    let ru := row E u
    let rn2 := orNeighborsSkip E ru u k 0
    let rn3 := orNeighborsSkip E rn2 u k 0
    let blocked := (1 <<< u) ||| row X u ||| rn3 ||| extra
    (G.neighborFinset (f u) ∩ (Finset.range k).image f).card ≤ countAvail ru blocked k 0 := by
  intro ru rn2 rn3 blocked
  have hk := r.hk
  rw [countAvail_eq, Nat.zero_add]
  let S := (Finset.range k).filter (fun i => hasBit ru i || !hasBit blocked i)
  have hsub : G.neighborFinset (f u) ∩ (Finset.range k).image f ⊆ S.image f := by
    intro w hw
    rw [mem_inter, mem_neighborFinset, mem_image] at hw
    obtain ⟨hadj, v, hv, rfl⟩ := hw
    rw [mem_range] at hv
    refine mem_image.mpr ⟨v, ?_, rfl⟩
    rw [mem_filter, mem_range]
    refine ⟨hv, ?_⟩
    by_cases hru : hasBit ru v = true
    · simp [hru]
    · simp only [Bool.or_eq_true, Bool.not_eq_true']
      right
      by_contra hbl
      have hbl' : hasBit blocked v = true := by
        cases hb : hasBit blocked v with
        | true => rfl
        | false => exact absurd hb hbl
      have hnoE : hasEdge E u v = false := by
        have := hasBit_row (M := E) (u := u) (v := v) (by omega)
        cases he : hasEdge E u v with
        | false => rfl
        | true => rw [he] at this; exact absurd this hru
      simp only [blocked, hasBit_lor, Bool.or_eq_true] at hbl'
      rcases hbl' with ((hself | hxu) | hrn) | hex
      · rw [hasBit_one_shl, decide_eq_true_eq] at hself
        subst hself; exact G.loopless.irrefl (f u) hadj
      · rw [hasBit_row (by omega)] at hxu
        exact r.missing hu hv hxu hadj
      · have huv : u ≠ v := fun h => by subst h; exact G.loopless.irrefl (f u) hadj
        exact auto_c4_not_adj ctx r hu hv huv hnoE hrn hadj
      · exact hextra v hv hex hadj
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem exists_fresh_of_countAvail_lt3 [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {k E X u extra : Nat} {f : Nat → V} (r : Labelling G k E X f)
    (hu : u < k)
    (hextra : ∀ v, v < k → hasBit extra v = true → ¬ G.Adj (f u) (f v))
    (hlt : countAvail (row E u)
      ((1 <<< u) ||| row X u |||
        orNeighborsSkip E (orNeighborsSkip E (row E u) u k 0) u k 0 ||| extra) k 0 < 3) :
    ∃ w : V, G.Adj (f u) w ∧ ∀ i, i < k → f i ≠ w := by
  have hle := labeled_nbrs_le_countAvail ctx r hu hextra
  have hdeg : 3 ≤ (G.neighborFinset (f u)).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact ctx.minDeg (f u)
  have hne : (G.neighborFinset (f u) \ (Finset.range k).image f).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : G.neighborFinset (f u) ⊆ (Finset.range k).image f := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have heq : G.neighborFinset (f u) ∩ (Finset.range k).image f = G.neighborFinset (f u) :=
      Finset.inter_eq_left.mpr hsub
    rw [heq] at hle; omega
  obtain ⟨w, hw⟩ := hne
  rw [mem_sdiff, mem_neighborFinset, mem_image] at hw
  refine ⟨w, hw.1, fun i hi heq => hw.2 ⟨i, mem_range.mpr hi, heq⟩⟩

private theorem false_of_countAvail_add_lt3 [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {N k E X u extra : Nat} {f : Nat → V} (r : Labelling G k E X f)
    (hcard : Fintype.card V ≤ N) (hu : u < k)
    (hextra : ∀ v, v < k → hasBit extra v = true → ¬ G.Adj (f u) (f v))
    (hlt : countAvail (row E u)
      ((1 <<< u) ||| row X u |||
        orNeighborsSkip E (orNeighborsSkip E (row E u) u k 0) u k 0 ||| extra) k 0 + (N - k) < 3) :
    False := by
  have hle := labeled_nbrs_le_countAvail ctx r hu hextra
  have hdeg : 3 ≤ (G.neighborFinset (f u)).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact ctx.minDeg (f u)
  have himg_card : ((Finset.range k).image f).card = k := by
    rw [Finset.card_image_of_injOn (fun a ha b hb heq =>
      r.inj (mem_range.mp ha) (mem_range.mp hb) heq), Finset.card_range]
  have hpart := Finset.card_inter_add_card_sdiff (G.neighborFinset (f u)) ((Finset.range k).image f)
  have hsdiff_sub : G.neighborFinset (f u) \ (Finset.range k).image f ⊆
      Finset.univ \ (Finset.range k).image f :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
  have hsdiff_le : (G.neighborFinset (f u) \ (Finset.range k).image f).card ≤ N - k := by
    have h1 := Finset.card_le_card hsdiff_sub
    have h2 : (Finset.univ \ (Finset.range k).image f).card = Fintype.card V - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, himg_card]
    omega
  omega

/- Soundness of `verifyStream` and `verifyCover` -/

private theorem verifyStream_succ (N fuel k E X d1 d2 d3 d4 n0 n1 n2 n3 : Nat)
    (ws : List Nat) (buf bits : Nat) :
    verifyStream N (fuel + 1) k E X d1 d2 d3 d4 n0 n1 n2 n3 ws buf bits =
      match readBits 2 ws buf bits with
      | none => none
      | some (tag, ws1, buf1, bits1) =>
        if tag == 0 then
          match readBits 10 ws1 buf1 bits1 with
          | none => none
          | some (uv, ws2, buf2, bits2) =>
            let u := uv &&& 31
            let v := uv >>> 5
            if u < k && v < k && u != v && !hasEdge E u v then
              let E' := setEdge E u v
              let (n0a, n1a, n2a, n3a) := addNbOne d1 d2 d3 d4 n0 n1 n2 n3 u v
              let (n0b, n1b, n2b, n3b) := addNbOne d1 d2 d3 d4 n0a n1a n2a n3a v u
              let b := (1 <<< u) ||| (1 <<< v)
              let d4' := d4 ||| (d3 &&& b)
              let d3' := d3 ||| (d2 &&& b)
              let d2' := d2 ||| (d1 &&& b)
              let d1' := d1 ||| b
              match verifyStream N fuel k E' X d1' d2' d3' d4' n0b n1b n2b n3b ws2 buf2 bits2 with
              | none => none
              | some (ws3, buf3, bits3) =>
                let X' := setEdge X u v
                verifyStream N fuel k E X' d1 d2 d3 d4 n0 n1 n2 n3 ws3 buf3 bits3
            else none
        else if tag == 1 then
          match readBits 5 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k && k < 32 then
              match readWits E n0 n1 n2 n3 k u 32 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| rn3 ||| extra
                if countAvail ru blocked k 0 < 3 then
                  let E' := setEdge E u k
                  let (n0a, n1a, n2a, n3a) := addNbOne d1 d2 d3 d4 n0 n1 n2 n3 u k
                  let (n0b, n1b, n2b, n3b) := addNbOne d1 d2 d3 d4 n0a n1a n2a n3a k u
                  let b := (1 <<< u) ||| (1 <<< k)
                  let d4' := d4 ||| (d3 &&& b)
                  let d3' := d3 ||| (d2 &&& b)
                  let d2' := d2 ||| (d1 &&& b)
                  let d1' := d1 ||| b
                  verifyStream N fuel (k + 1) E' X d1' d2' d3' d4' n0b n1b n2b n3b ws3 buf3 bits3
                else none
            else none
        else if tag == 2 then
          match readBits 5 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k then
              match readWits E n0 n1 n2 n3 k u 32 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| rn3 ||| extra
                if countAvail ru blocked k 0 + (N - k) < 3 then
                  some (ws3, buf3, bits3)
                else none
            else none
        else none := rfl

private theorem bound_setEdge {M u v k : Nat} (hu : u < k) (hv : v < k) (hk : k ≤ 32)
    (hM : ∀ i j, i < 32 → j < 32 → hasEdge M i j = true → i < k ∧ j < k) :
    ∀ i j, i < 32 → j < 32 → hasEdge (setEdge M u v) i j = true → i < k ∧ j < k := by
  intro i j hi hj h
  rcases (hasEdge_setEdge (by omega) (by omega) hi hj).mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hM i j hi hj h
  · exact ⟨hu, hv⟩
  · exact ⟨hv, hu⟩

private theorem verifyStream_sound [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {N : Nat} (hcard : Fintype.card V ≤ N) :
    ∀ (fuel k E X d1 d2 d3 d4 n0 n1 n2 n3 : Nat) (ws : List Nat) (buf bits : Nat) (f : Nat → V),
      Labelling G k E X f →
      (∀ i j, i < 32 → j < 32 → hasEdge E i j = true → i < k ∧ j < k) →
      (∀ i j, i < 32 → j < 32 → hasEdge X i j = true → i < k ∧ j < k) →
      (verifyStream N fuel k E X d1 d2 d3 d4 n0 n1 n2 n3 ws buf bits).isSome = true →
      False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    change Option.isSome none = true at h; cases h
  | fuel + 1, k, E, X, d1, d2, d3, d4, n0, n1, n2, n3, ws, buf, bits, f, r, hEb, hXb, h => by
    rw [verifyStream_succ] at h
    cases hr : readBits 2 ws buf bits with
    | none => rw [hr] at h; simp at h
    | some p =>
      rcases p with ⟨tag, ws1, buf1, bits1⟩
      rw [hr] at h; dsimp only at h
      by_cases ht0 : (tag == 0) = true
      · rw [if_pos ht0] at h
        cases h2 : readBits 10 ws1 buf1 bits1 with
        | none => rw [h2] at h; simp at h
        | some p2 =>
          rcases p2 with ⟨uv, ws2, buf2, bits2⟩
          rw [h2] at h; dsimp only at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
            obtain ⟨⟨⟨hu, hv⟩, _⟩, _⟩ := hcond
            set u := uv &&& 31
            set v := uv >>> 5
            cases hL : verifyStream N fuel k (setEdge E u v) X _ _ _ _ _ _ _ _ ws2 buf2 bits2 with
            | none => rw [hL] at h; simp at h
            | some p3 =>
              rcases p3 with ⟨ws3, buf3, bits3⟩
              rw [hL] at h; dsimp only at h
              by_cases hadj : G.Adj (f u) (f v)
              · exact verifyStream_sound ctx hcard fuel k _ X _ _ _ _ _ _ _ _ ws2 buf2 bits2 f
                  (r.withEdge hu hv hadj) (bound_setEdge hu hv r.hk hEb) hXb (by rw [hL]; rfl)
              · exact verifyStream_sound ctx hcard fuel k E _ d1 d2 d3 d4 n0 n1 n2 n3 ws3 buf3 bits3 f
                  (r.withMissing hu hv hadj) hEb (bound_setEdge hu hv r.hk hXb) h
          · simp at h
      · rw [if_neg ht0] at h
        by_cases ht1 : (tag == 1) = true
        · rw [if_pos ht1] at h
          cases h2 : readBits 5 ws1 buf1 bits1 with
          | none => rw [h2] at h; simp at h
          | some p2 =>
            rcases p2 with ⟨u, ws2, buf2, bits2⟩
            rw [h2] at h; dsimp only at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨hu, hk32⟩ := hcond
              cases h3 : readWits E n0 n1 n2 n3 k u 32 0 ws2 buf2 bits2 with
              | none => rw [h3] at h; simp at h
              | some p3 =>
                rcases p3 with ⟨extra, ws3, buf3, bits3⟩
                rw [h3] at h; dsimp only at h
                split at h
                · rename_i hfew
                  have hextra := readWits_sound ctx r hu 32 0 ws2 buf2 bits2 extra ws3 buf3 bits3
                    (fun _ _ hb => by rw [hasBit_zero] at hb; cases hb) h3
                  obtain ⟨w, hadj, hfresh⟩ := exists_fresh_of_countAvail_lt3 ctx r hu hextra hfew
                  have hEb' : ∀ i j, i < 32 → j < 32 → hasEdge (setEdge E u k) i j = true →
                      i < k + 1 ∧ j < k + 1 :=
                    bound_setEdge (by omega) (by omega) (by omega)
                      (fun i j hi hj he => by have := hEb i j hi hj he; omega)
                  have hXb' : ∀ i j, i < 32 → j < 32 → hasEdge X i j = true →
                      i < k + 1 ∧ j < k + 1 :=
                    fun i j hi hj hx => by have := hXb i j hi hj hx; omega
                  exact verifyStream_sound ctx hcard fuel (k + 1) _ X _ _ _ _ _ _ _ _ ws3 buf3 bits3
                    (fun i => if i = k then w else f i)
                    (r.withNewVertex hu hk32 hfresh hadj hEb hXb) hEb' hXb' h
                · simp at h
            · simp at h
        · rw [if_neg ht1] at h
          by_cases ht2 : (tag == 2) = true
          · rw [if_pos ht2] at h
            cases h2 : readBits 5 ws1 buf1 bits1 with
            | none => rw [h2] at h; simp at h
            | some p2 =>
              rcases p2 with ⟨u, ws2, buf2, bits2⟩
              rw [h2] at h; dsimp only at h
              split at h
              · rename_i hu
                cases h3 : readWits E n0 n1 n2 n3 k u 32 0 ws2 buf2 bits2 with
                | none => rw [h3] at h; simp at h
                | some p3 =>
                  rcases p3 with ⟨extra, ws3, buf3, bits3⟩
                  rw [h3] at h; dsimp only at h
                  split at h
                  · rename_i hfew
                    have hextra := readWits_sound ctx r hu 32 0 ws2 buf2 bits2 extra ws3 buf3 bits3
                      (fun _ _ hb => by rw [hasBit_zero] at hb; cases hb) h3
                    exact false_of_countAvail_add_lt3 ctx r hcard hu hextra hfew
                  · simp at h
              · simp at h
          · rw [if_neg ht2] at h; simp at h

private theorem verifyCover_succ (atlas : List AtlasEntry)
    (fuel k E X d1 d2 d3 d4 n0 n1 n2 n3 : Nat) (ws : List Nat) (buf bits : Nat) :
    verifyCover atlas (fuel + 1) k E X d1 d2 d3 d4 n0 n1 n2 n3 ws buf bits =
      match readBits 2 ws buf bits with
      | none => none
      | some (tag, ws1, buf1, bits1) =>
        if tag == 0 then
          match readBits 10 ws1 buf1 bits1 with
          | none => none
          | some (uv, ws2, buf2, bits2) =>
            let u := uv &&& 31
            let v := uv >>> 5
            if u < k && v < k && u != v && !hasEdge E u v then
              let E' := setEdge E u v
              let (n0a, n1a, n2a, n3a) := addNbOne d1 d2 d3 d4 n0 n1 n2 n3 u v
              let (n0b, n1b, n2b, n3b) := addNbOne d1 d2 d3 d4 n0a n1a n2a n3a v u
              let b := (1 <<< u) ||| (1 <<< v)
              let d4' := d4 ||| (d3 &&& b)
              let d3' := d3 ||| (d2 &&& b)
              let d2' := d2 ||| (d1 &&& b)
              let d1' := d1 ||| b
              match verifyCover atlas fuel k E' X d1' d2' d3' d4' n0b n1b n2b n3b ws2 buf2 bits2 with
              | none => none
              | some (ws3, buf3, bits3) =>
                let X' := setEdge X u v
                verifyCover atlas fuel k E X' d1 d2 d3 d4 n0 n1 n2 n3 ws3 buf3 bits3
            else none
        else if tag == 1 then
          match readBits 5 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k && k < 32 then
              match readWits E n0 n1 n2 n3 k u 32 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| rn3 ||| extra
                if countAvail ru blocked k 0 < 3 then
                  let E' := setEdge E u k
                  let (n0a, n1a, n2a, n3a) := addNbOne d1 d2 d3 d4 n0 n1 n2 n3 u k
                  let (n0b, n1b, n2b, n3b) := addNbOne d1 d2 d3 d4 n0a n1a n2a n3a k u
                  let b := (1 <<< u) ||| (1 <<< k)
                  let d4' := d4 ||| (d3 &&& b)
                  let d3' := d3 ||| (d2 &&& b)
                  let d2' := d2 ||| (d1 &&& b)
                  let d1' := d1 ||| b
                  verifyCover atlas fuel (k + 1) E' X d1' d2' d3' d4' n0b n1b n2b n3b ws3 buf3 bits3
                else none
            else none
        else if tag == 3 then
          match readBits 9 ws1 buf1 bits1 with
          | none => none
          | some (pidx, ws2, buf2, bits2) =>
            match atlas[pidx]? with
            | none => none
            | some pat =>
              if checkIncludedId k E X pat then some (ws2, buf2, bits2) else none
        else none := rfl

private theorem verifyCover_sound [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (atlas : List AtlasEntry) :
    ∀ (fuel k E X d1 d2 d3 d4 n0 n1 n2 n3 : Nat) (ws : List Nat) (buf bits : Nat) (f : Nat → V),
      Labelling G k E X f →
      (∀ i j, i < 32 → j < 32 → hasEdge E i j = true → i < k ∧ j < k) →
      (∀ i j, i < 32 → j < 32 → hasEdge X i j = true → i < k ∧ j < k) →
      (verifyCover atlas fuel k E X d1 d2 d3 d4 n0 n1 n2 n3 ws buf bits).isSome = true →
      ∃ pat ∈ atlas, ∃ g : Nat → V,
        (∀ ⦃i j⦄, i < pat.1 → j < pat.1 → g i = g j → i = j) ∧
        (∀ e ∈ pat.2.1, e.1 < pat.1 ∧ e.2 < pat.1 ∧ G.Adj (g e.1) (g e.2)) ∧
        (∀ e ∈ pat.2.2, e.1 < pat.1 ∧ e.2 < pat.1 ∧ ¬ G.Adj (g e.1) (g e.2))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    change Option.isSome none = true at h; cases h
  | fuel + 1, k, E, X, d1, d2, d3, d4, n0, n1, n2, n3, ws, buf, bits, f, r, hEb, hXb, h => by
    rw [verifyCover_succ] at h
    cases hr : readBits 2 ws buf bits with
    | none => rw [hr] at h; simp at h
    | some p =>
      rcases p with ⟨tag, ws1, buf1, bits1⟩
      rw [hr] at h; dsimp only at h
      by_cases ht0 : (tag == 0) = true
      · rw [if_pos ht0] at h
        cases h2 : readBits 10 ws1 buf1 bits1 with
        | none => rw [h2] at h; simp at h
        | some p2 =>
          rcases p2 with ⟨uv, ws2, buf2, bits2⟩
          rw [h2] at h; dsimp only at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
            obtain ⟨⟨⟨hu, hv⟩, _⟩, _⟩ := hcond
            set u := uv &&& 31
            set v := uv >>> 5
            cases hL : verifyCover atlas fuel k (setEdge E u v) X _ _ _ _ _ _ _ _ ws2 buf2 bits2 with
            | none => rw [hL] at h; simp at h
            | some p3 =>
              rcases p3 with ⟨ws3, buf3, bits3⟩
              rw [hL] at h; dsimp only at h
              by_cases hadj : G.Adj (f u) (f v)
              · exact verifyCover_sound ctx atlas fuel k _ X _ _ _ _ _ _ _ _ ws2 buf2 bits2 f
                  (r.withEdge hu hv hadj) (bound_setEdge hu hv r.hk hEb) hXb (by rw [hL]; rfl)
              · exact verifyCover_sound ctx atlas fuel k E _ d1 d2 d3 d4 n0 n1 n2 n3 ws3 buf3 bits3 f
                  (r.withMissing hu hv hadj) hEb (bound_setEdge hu hv r.hk hXb) h
          · simp at h
      · rw [if_neg ht0] at h
        by_cases ht1 : (tag == 1) = true
        · rw [if_pos ht1] at h
          cases h2 : readBits 5 ws1 buf1 bits1 with
          | none => rw [h2] at h; simp at h
          | some p2 =>
            rcases p2 with ⟨u, ws2, buf2, bits2⟩
            rw [h2] at h; dsimp only at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨hu, hk32⟩ := hcond
              cases h3 : readWits E n0 n1 n2 n3 k u 32 0 ws2 buf2 bits2 with
              | none => rw [h3] at h; simp at h
              | some p3 =>
                rcases p3 with ⟨extra, ws3, buf3, bits3⟩
                rw [h3] at h; dsimp only at h
                split at h
                · rename_i hfew
                  have hextra := readWits_sound ctx r hu 32 0 ws2 buf2 bits2 extra ws3 buf3 bits3
                    (fun _ _ hb => by rw [hasBit_zero] at hb; cases hb) h3
                  obtain ⟨w, hadj, hfresh⟩ := exists_fresh_of_countAvail_lt3 ctx r hu hextra hfew
                  have hEb' : ∀ i j, i < 32 → j < 32 → hasEdge (setEdge E u k) i j = true →
                      i < k + 1 ∧ j < k + 1 :=
                    bound_setEdge (by omega) (by omega) (by omega)
                      (fun i j hi hj he => by have := hEb i j hi hj he; omega)
                  have hXb' : ∀ i j, i < 32 → j < 32 → hasEdge X i j = true →
                      i < k + 1 ∧ j < k + 1 :=
                    fun i j hi hj hx => by have := hXb i j hi hj hx; omega
                  exact verifyCover_sound ctx atlas fuel (k + 1) _ X _ _ _ _ _ _ _ _ ws3 buf3 bits3
                    (fun i => if i = k then w else f i)
                    (r.withNewVertex hu hk32 hfresh hadj hEb hXb) hEb' hXb' h
                · simp at h
            · simp at h
        · rw [if_neg ht1] at h
          by_cases ht3 : (tag == 3) = true
          · rw [if_pos ht3] at h
            cases h2 : readBits 9 ws1 buf1 bits1 with
            | none => rw [h2] at h; simp at h
            | some p2 =>
              rcases p2 with ⟨pidx, ws2, buf2, bits2⟩
              rw [h2] at h; dsimp only at h
              cases h3 : atlas[pidx]? with
              | none => rw [h3] at h; simp at h
              | some pat =>
                rw [h3] at h; dsimp only at h
                split at h
                · rename_i hinc
                  unfold checkIncludedId at hinc
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hinc
                  obtain ⟨⟨hpk, hEall⟩, hXall⟩ := hinc
                  refine ⟨pat, List.mem_of_getElem? h3, f, ?_, ?_, ?_⟩
                  · intro i j hi hj heq; rw [hpk] at hi hj; exact r.inj hi hj heq
                  · intro e he
                    obtain ⟨⟨h1, h2'⟩, hedge⟩ := hEall e he
                    exact ⟨hpk ▸ h1, hpk ▸ h2', r.edge h1 h2' hedge⟩
                  · intro e he
                    obtain ⟨⟨h1, h2'⟩, hmiss⟩ := hXall e he
                    exact ⟨hpk ▸ h1, hpk ▸ h2', r.missing h1 h2' hmiss⟩
                · simp at h
          · rw [if_neg ht3] at h; simp at h

/- Top-level root builders & soundness theorems -/

private theorem foldl_setEdge_sound {k : Nat} (hk : k ≤ 32)
    (P : Nat → Nat → Prop) (hPsym : ∀ a b, P a b → P b a) :
    ∀ (L : List (Nat × Nat)) (M : Nat),
      (∀ i j, i < 32 → j < 32 → hasEdge M i j = true → i < k ∧ j < k ∧ P i j) →
      (∀ p ∈ L, p.1 < k ∧ p.2 < k ∧ P p.1 p.2) →
      ∀ i j, i < 32 → j < 32 →
        hasEdge (L.foldl (fun A p => setEdge A p.1 p.2) M) i j = true →
        i < k ∧ j < k ∧ P i j
  | [], M, hM, _, i, j, hi, hj, h => hM i j hi hj h
  | p :: ps, M, hM, hL, i, j, hi, hj, h => by
    apply foldl_setEdge_sound hk P hPsym ps (setEdge M p.1 p.2) _ (fun q hq => hL q (List.mem_cons_of_mem p hq)) i j hi hj h
    intro a b ha hb hab
    have hp := hL p (List.mem_cons_self ..)
    rcases (hasEdge_setEdge (by omega) (by omega) ha hb).mp hab with h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hM a b ha hb h0
    · exact hp
    · exact ⟨hp.2.1, hp.1, hPsym _ _ hp.2.2⟩

theorem verifyLeaf_sound [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {N fuel : Nat} {pat : AtlasEntry} {ws : List Nat}
    (hcard : Fintype.card V ≤ N) (hk : pat.1 ≤ 32)
    (f : Nat → V)
    (hinj : ∀ ⦃i j⦄, i < pat.1 → j < pat.1 → f i = f j → i = j)
    (hadj : ∀ p ∈ pat.2.1, p.1 < pat.1 ∧ p.2 < pat.1 ∧ G.Adj (f p.1) (f p.2))
    (hnadj : ∀ p ∈ pat.2.2, p.1 < pat.1 ∧ p.2 < pat.1 ∧ ¬ G.Adj (f p.1) (f p.2))
    (hok : verifyLeaf N fuel pat ws = true) : False := by
  have hE := foldl_setEdge_sound hk (fun a b => G.Adj (f a) (f b)) (fun _ _ h => h.symm)
    pat.2.1 0 (fun _ _ _ _ h => by simp [hasEdge, hasBit_zero] at h) hadj
  have hX := foldl_setEdge_sound hk (fun a b => ¬ G.Adj (f a) (f b)) (fun _ _ h h' => h h'.symm)
    pat.2.2 0 (fun _ _ _ _ h => by simp [hasEdge, hasBit_zero] at h) hnadj
  have r : Labelling G pat.1 (buildRootE pat.2.1) (buildRootX pat.2.2) f :=
    ⟨hk, hinj,
      fun i j hi hj he => (hE i j (by omega) (by omega) he).2.2,
      fun i j hi hj hx => (hX i j (by omega) (by omega) hx).2.2⟩
  unfold verifyLeaf at hok
  exact verifyStream_sound ctx hcard fuel pat.1 _ _ _ _ _ _ _ _ _ _ ws 0 0 f r
    (fun i j hi hj he => ⟨(hE i j hi hj he).1, (hE i j hi hj he).2.1⟩)
    (fun i j hi hj hx => ⟨(hX i j hi hj hx).1, (hX i j hi hj hx).2.1⟩) hok

theorem verifyCoverRoot_sound [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {atlas : List AtlasEntry} {fuel : Nat} {root : AtlasEntry} {ws : List Nat}
    (hk : root.1 ≤ 32)
    (f : Nat → V)
    (hinj : ∀ ⦃i j⦄, i < root.1 → j < root.1 → f i = f j → i = j)
    (hadj : ∀ p ∈ root.2.1, p.1 < root.1 ∧ p.2 < root.1 ∧ G.Adj (f p.1) (f p.2))
    (hnadj : ∀ p ∈ root.2.2, p.1 < root.1 ∧ p.2 < root.1 ∧ ¬ G.Adj (f p.1) (f p.2))
    (hok : verifyCoverRoot atlas fuel root ws = true) :
    ∃ pat ∈ atlas, ∃ g : Nat → V,
      (∀ ⦃i j⦄, i < pat.1 → j < pat.1 → g i = g j → i = j) ∧
      (∀ e ∈ pat.2.1, e.1 < pat.1 ∧ e.2 < pat.1 ∧ G.Adj (g e.1) (g e.2)) ∧
      (∀ e ∈ pat.2.2, e.1 < pat.1 ∧ e.2 < pat.1 ∧ ¬ G.Adj (g e.1) (g e.2)) := by
  have hE := foldl_setEdge_sound hk (fun a b => G.Adj (f a) (f b)) (fun _ _ h => h.symm)
    root.2.1 0 (fun _ _ _ _ h => by simp [hasEdge, hasBit_zero] at h) hadj
  have hX := foldl_setEdge_sound hk (fun a b => ¬ G.Adj (f a) (f b)) (fun _ _ h h' => h h'.symm)
    root.2.2 0 (fun _ _ _ _ h => by simp [hasEdge, hasBit_zero] at h) hnadj
  have r : Labelling G root.1 (buildRootE root.2.1) (buildRootX root.2.2) f :=
    ⟨hk, hinj,
      fun i j hi hj he => (hE i j (by omega) (by omega) he).2.2,
      fun i j hi hj hx => (hX i j (by omega) (by omega) hx).2.2⟩
  unfold verifyCoverRoot at hok
  exact verifyCover_sound ctx atlas fuel root.1 _ _ _ _ _ _ _ _ _ _ ws 0 0 f r
    (fun i j hi hj he => ⟨(hE i j hi hj he).1, (hE i j hi hj he).2.1⟩)
    (fun i j hi hj hx => ⟨(hX i j hi hj hx).1, (hX i j hi hj hx).2.1⟩) hok

end W3NonCubicFast

namespace W3NCCert
open W3NonCubicFast
def e0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,6),(3,7),(3,8),(4,9),(4,10),(5,7)]
def x0 : List (Nat × Nat) := [(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10)]
def r0 : AtlasEntry := (11, e0, x0)
def p0_0 : AtlasEntry := (12, e0 ++ [(8,7),(8,11),(11,1)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 22 16 p0_0 [0x6c12043192ac01b600db1069803e0581f0641d0681b04810c64ab506da83a981cb40d0c06a603e85a1d064152a484301fc2f0e4290f43b0c826526160837041e0c8f4150651ac601485a9c1078323d0541946b1805216ab091b848f0307e0b4308a62c4e123c0c1f82d0c2298b15832dc196b56063703195,0x6d01d800ec4066003f05c1c078140481305219cad41b6a0ea6072d034301a980f81e85a1d0641526d41d4c0e5a0686035301f03d0b43a0c82a558036c01a600f81607c190741a06c12064c922b006d803b501d300d3006b4031601f82e0e03c0b03a0d0240ce5380eb006d8036c41a600f81607c190741a0,0xf81607c190741a06c120652b506da83a981cb40d0c06a603e85a1d0641526d41d4c0e5a0686035301f42d0e8320a95600db0076a03a601a600d680788231601d8380f02c0e834090328d256a0db50753039681a180d4c07d0b43a0c82a64a15a836d41d4c0e5a0686035301f42d0e8320a55600db0075a03,0x681b048193250ac01b600ed4074c034c01ad00c5807e0b8380f02c0e8340903395603ac01b600d71069803e0581f0641d0681b04810c64ab006d8035c41a600f81607c190741a06c12043192ad41b6a0ea6072d034301a980fa1687419052a5410c07f0bc390a43d0ec320995185620db10758036c01a600,0xd0240ca3495a836d41d4c0e5a0686035301f42d0e8320a592456a0db50753039681a180d4c07d0b43a0c82a538035c01d680db407600371019800fc170701e0501204c148672b506da83a981cb40d0c06a603e07a16874190529b50753039681a180d4c07c0f42d0e8320a55600db0069803e0581f0641d0,0x42f9612b7095e062f99667d9767c9865c95c10c07f0bc390a43d0ec320997c2f0e4290f43b0c826538835c41d600db0069803e0581f0641d0681b048194ad41b6a0ea6072d034301a980fa16874190529b50753039681a180d4c07d0b43a0c829558036c01da80e980698035a01e208c580760e03c0b03a0,0x340e4210be5880dc407848313018180f01407e1787a1e0681c8421727101e120c4c060603c0501f85e1e8781a0721085cab006d803b001b800f1007c0b03e0e8380a0300d032088260d25880dc407848313018180f01407e1787a1e0681c842172f70b101b880f090626030301e0280fc2f0f43c0d03908,0x2c406e203c2418980c0c0780a03f0bc3d0f] = true := by decide +kernel
def p0_1 : AtlasEntry := (14, e0 ++ [(8,7),(8,11),(11,12),(11,13),(5,9)], x0 ++ [(11,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 22 11 p0_1 [0xbc3c0b0380c0340a8320a4220b64305608db04754036a01d300d680784a3c0501a073120431726c11d500da8074c035a01e128f0140681cc4810c5caa606d3039681f22c8e8320a2308a934c0e5a07c8b23a0c8288c22a4ae23c87a168741b0761904cb21e85a1d06c1d864132a981b4c0ec257a0b530ca5,0x5600db0073803b041fc2f0f02c0e0300d02a0c8290882c958036c01ce00ec107f0bc3c0b0380c0340a8320a4220b65600db0073803b041fc2f0f02c0e0300d02a0c8290882c5ac158036c01ce00ec107f0] = true := by decide +kernel
def p0_2 : AtlasEntry := (14, e0 ++ [(8,7),(8,11),(11,12),(11,13),(5,10)], x0 ++ [(11,1),(5,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 22 11 p0_2 [0xbc3c0b0380c0340a8320a4220b64304e08d704754036a01d300d680784a3c0501a073120431725c11d500da8074c035a01e128f0140681cc4810c5caa606d3039681f22c8e8320a2308a534c0e5a07c8b23a0c8288c2294b623c87a168741d86c1904cb21e85a1d0761b064132a981b4c0dc257a0b530ca9,0x4e00d700758037041fc2f0f02c0e0300d02a0c8290882c938035c01d600dc107f0bc3c0b0380c0340a8320a4220b64e00d700758037041fc2f0f02c0e0300d02a0c8290882c5ac138035c01d600dc107f0] = true := by decide +kernel
def p0_3 : AtlasEntry := (15, e0 ++ [(8,7),(8,11),(11,12),(11,13),(5,14),(14,4)], x0 ++ [(11,1),(5,9),(5,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 22 10 p0_3 [0x52c4852c90c148636431d4c0da606c0639031f82e0e8320a95218d90c753036981b018e40c7e0b83a0c829549154236a11d308d68478483c4511a4721244217a6a11d308d68478483c4511a4721244217a9a01a788f21d87a168741b0641324f11e43b0f42d0e8360c8265530b6985d848dc247a4b4308b9,0x5218d90c72d03a981b4c0d80c72063f05c1d0641546431cb40ea606d3036031c818fc1707419052ab0073803bc01ae00db007f0bc3c0b0380c0340a8320a4220b24b82e6c175e0b6f05cca2c3c1784a13c4e9354e] = true := by decide +kernel
def p0_4 : AtlasEntry := (17, e0 ++ [(8,7),(8,11),(11,12),(11,13),(5,14),(14,15),(14,16),(12,8)], x0 ++ [(11,1),(5,9),(5,10),(14,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 22 13 p0_4 [0xfe17872148761e8741904ca4c2e807cc03b051b828f11468123f45d1e0581907c1d05a1acae81dcc0ec456e22bf85e1c8521e84c9cc2c146e0a3c151ea2a8e2308d2328a6228c59445820dc1078283d0541c0601a0641484416a7041e0a0f41507018068190521105aac156e0abc145f12c4e939485290b1,0x288a6aa85740eaa06d503b981cb40ea607cc03e85a1d064144532542ba077303e601fc2f0e4290ec3d0e8320995185740eaa06d503b981cb40ea607cc03e85a1d06416a532aa06d503b981cb40ea607cc03e85a1d064144555522ba0755036a81dcc0e5a075303e601f42d0e8320a22a94915d03b981f300,0x4ca4c2e807cc03b051b828f11468123f45d1e0581907c1d05a1acae81dcc0ec456e22bf85e1c8521e84c9cc2c146e0a3c151ea2a8e2308d2328a6228c59c45740ee607cc03f85e1c8521d87a1d064134ae81d540daa0773039681d4c0f9807d0b43a0c82d4aa5540daa0773039681d4c0f9807d0b43a0c8,0x3b981cb40ea607cc03e85a1d064144532542ba077303e601fc2f0e4290ec3d0e8320995185740eaa06d503b981cb40ea607cc03e85a1d06416a532aa06d503b981cb40ea607cc03e85a1d064144555522ba0755036a81dcc0e5a075303e601f42d0e8320a22a94915d03b981f300fe17872148761e87419,0x4985740dba077303b115b88afe178721487a134730b051b828f0547a8aa388c2348ca2988a314e0a3c151ea2a8e2308d2328a6228c55740ee607cc03f85e1c8521d87a1d064134ae81d540daa0773039681d4c0f9807d0b43a0c82d4aa5540daa0773039681d4c0f9807d0b43a0c8288a6aa85740eaa06d5,0x5740dba077303e601fc2f0e4290ec3d0e83209a5740dba077303e601fc2f0e4290ec3d0e83209a] = true := by decide +kernel
def p0_5 : AtlasEntry := (17, e0 ++ [(8,7),(8,11),(11,12),(11,13),(5,14),(14,15),(14,16)], x0 ++ [(11,1),(5,9),(5,10),(14,4),(12,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 22 17 p0_5 [0x3e85a1d06414ca984ce2c5b64341ca1100973080129d0b6c8719a497a48719a48f90ce50808fc601cb40ea606d3036451f42d0e8320aa4cc582adc15622cbea5a9a061992390b055b82ac4597d4b5340c331471160837041e0a0f41507018068190521105aac106e083c141e82a0e0300d0320a4220b16b0,0x43cdc8b6323c601b708fe1c8521d87a168741904d2662c40760037001b320f0407e0b8340e0300802809832560037001b320f0407e0b8340e030080280983255523c151f22c8ea2f8e6280a421880338a9c58b6c86839422012e6100253a16d90e33512f490e33511f219ca1011f8c039681d4c0da606c8c,0xe4210922fa130f9c58b6c8e8180412bae50880342d8d91e337baf491e337b9f238c012b9fb003b101b880f090648a3e85a1e0681c842124613e62c456e22b9025ca12f0407c4b1200c93c8588adc457204b9425e080f89624018a788aa91b548f0547f8f22c8ea2f8e6280a4218803394b4a2e21d96945c,0x807f0dc390a43b0f43a0c8269f316803b001b800f04064c83f05c1a070180401404c192b001b800f04064c83f05c1a070180401404c192aa91d828dc14788a34091a848f1174621844819c84e2c5b64740c02095d7284401a16c6c8f19c1d7a48f19c1cf91c60095cfd801d880dc40784832461f42d0f034,0xd653528b88766a51710f3322d8c8f1806dc23b872148761e85a1d0641349a8b055b82ac4597bcaf3d4b5340c332472160037001e080fc170681c06010050130629c0078203f05c1a070180401404c18aaa91b548ec146e0a3c451a048d4247e8e22e8c43089033960802d21dc1005a43fd18af462db00cd,0x607d0b43a0c8288aa3245800dc0078203f05c1a070180401404c193390a691b348ec146e0a3c451a048d424768e2268c43089035960802d21dc1005a43ed18ab462db00cd807f0dc390a43b0b43a0c8269f51622b7115c812e50978203da569e258900649e429a46cd23c151de3c8b23a89e398a02908620,0x800dc0078203f05c1a070180401404c193490972964ca5aa81cd40e5a0753036981f42d0e8320a64b94b2652d540e6a072d03a981b4c0fa16874190532a64599c1c4e0e6c47f0dc390a43b0f42d0e83209a9a45245540e6a0753036981d88afe9da569e85a14c748972964ca54c856aa0735039681d4c0da,0x70180401404c194b72964ca5aa81cd40e5a0753036981f42d0e8320a65b94b2652d540e6a072d03a981b4c0fa16874190532a64599c1cd88d2707f0dc390a43b0f42d0e83209aa245245540e6a0753036981d88afe9da569e85a14c748b7295321593296aa0735039681d4c0da607d0b43a0c8288aa3245,0xa4c2e807cc03b051b828f11468123b44d1e0581905c1d05a1acae81dcc0ec456e22bb84e1c8521684c9cc2c146e0a3c151ea2a8e2308d2328a6228cd8cc582adc157828be2589d27290a5216a868b041b820f0507a0a8380c0340c8290882c4e083c141e82a0e0300d0320a4220b15800dc0078203f05c1a,0xa81cb40f9806d303e85a1d064144532542ba077303e601dc270e4290ec2d0e8320995185740ee60735035a81cb40f9806d303e85a1d06416a532e60735035a81cb40f9806d303e85a1d064144555522ba0773039a81ad40e5a07cc036981f42d0e8320a22a94915d03b981f300ee1387214876168741904c,0x8f11468123b44d1e0581905c1d05a1acae81dcc0ec456e22bb84e1c8521684c9cc2c146e0a3c151ea2a8e2308d2328a6228cd94c5740ee607cc03b84e1c8521d85a1d064134ae81dcc0e6a06b5039681f300da607d0b43a0c82d4aa5cc0e6a06b5039681f300da607d0b43a0c8288a6aa85740ee60735035,0xa1d064144532542ba077303e601dc270e4290ec2d0e8320995185740ee60735035a81cb40f9806d303e85a1d06416a532e60735035a81cb40f9806d303e85a1d064144555522ba0773039a81ad40e5a07cc036981f42d0e8320a22a94915d03b981f300ee1387214876168741904ca4c2e807cc03b051b82,0x8aee138721485a134730b051b828f0547a8aa388c2348ca2988a334e0a3c151ea2a8e2308d2328a6228cd5740ee607cc03b84e1c8521d85a1d064134ae81dcc0e6a06b5039681f300da607d0b43a0c82d4aa5cc0e6a06b5039681f300da607d0b43a0c8288a6aa85740ee60735035a81cb40f9806d303e85,0x828f11468123f45d1b44d1e0581907c170741686b2c456e22bf85e1b84e1c8521e85a132730b041b820f0507a0a8380c0340c8290882d4e083c141e82a0e0300d0320a4220b55740dba077303e601dc270e4290ec2d0e83209a5740dba077303e601dc270e4290ec2d0e83209a4985740dba077303b115b8,0x39a81ad40e5a0753036981f42d0e8320a22992a1f0bc3709c390a43b0f42d0e8320995185540daa0735035a81cb40ea606d303e85a1d06416a531aa0735035a81cb40ea606d303e85a1d064144555522aa06d5039a81ad40e5a0753036981f42d0e8320a22a9491f0bc3709c390a43b0f42d0e8320994983,0x1f0bc3709c390a43b0f42d0e83209a5540daa0735035a81cb40ea606d303e85a1d06416a551aa0735035a81cb40ea606d303e85a1d064144535542aa06d50] = true := by decide +kernel
def p0_6 : AtlasEntry := (13, e0 ++ [(8,11),(8,12),(7,6)], x0 ++ [(8,7)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 22 18 p0_6 [0x1e0581d04c1485618cac05b602ec156e0abc455f1324f52d4cd304d0162037101e0c8f9164751ec5b19c6b1245e9c4078323e4591d47b16c671ac4917ab051b828d300788a3e0641e85a198471727051a600f1147c0c83d0b43308e2e560cb7065eb39ca7324b50b4588adc45798a6265624b7125e629895,0x98290ac3056803c001d800dc0078803d0541c050180681904413069341c5507156c069a839301fc3e0b83c0b03d0e83b0c8340a69505680db4076003b101b880cc0078283c078160741305215862ab406da03b001d880dc4066003c141e03c0b03a098290ac3063015a036d01d800ec406e2033001e0a0f0,0x907e0b8380f02c0e8210ac2f560a37051e228d0347c0f42d0cc2c0b93828f114681a3e07a168661605cac246e123c491f42d0b53b45680db4076003b101b880cc0078283c0781607413052158632b406da03b001d880dc4066003c141e03c0b03a098290ac304da03b001d880dc4066003c141e03c0b03a0,0x85e1f0701e0581d0481305215860ab406da03b001b800f1007e0f03a0a8380a0300d032088260d25880dc4078283f85e1f0701e0581d0481305215860c602c406e203c141fc2f0f8380f02c0e824098290ac31960ab7055e22afe97a789ea5a99a609a02c406e203c241f82e0e03c0b03a0842b0bd3880f0,0x697a578b101b880f0647c8b2328f62d8ce25892314e203c191f22c8ca3d8b633896248c55832dc19794a532ce729cc92e44e161237091e248f41e85a1985a9c2478923d07a1686616ab101b880f0507f0bc3e0e03c0b03a090260a42b0c65880dc4078283f85e1f0701e0581d04813052158609c4078283f,0xb680761016d00f5a036d01a680fc1b0781305c1d0761906a1a0534a82b406da03b401d880dc4066803c241e03c0b03a098210ac3055a036d01da00ec406e2033401e120f01e0581d04c1085617b078ad01b680ed007620371019a00f090780f02c0e8260842b0c25682db417612b7095e24af89d27a96a6,0x2e0e03c0b03a0a42b0c55828dc14788a3e0581e85a172770ad01b680ed007620371019a00f090780f02c0e8260842b0c25680db4076803b101b880cd0078483c07816074130421585e9b4076803b101b880cd0078483c07816074130421585ead007a003b001b800f1007a0a8380a0300d032088260d2508,0xc1c078160741a04c1085617aad01b680ec006e003c401f83c0e82a0e0280c0340c82209834962037101e120fe1787c1c078160741a04c1085617b078b101b880f0907f0bc3e0e03c0b03a0d0260842b0c2584adc257892bfa5e9e27a96a6697a578b101b880f0507e0b8380f02c0e8290ac314e203c141f8,0x160741a04c108561827101e120fc170701e0581d0681304215860ac256e12bc495f12c4e93d4b5334bd2bc5828dc14788a3e0581907a168661727051e228f8160641e85a1985cac406e203c241fc2f0f8380f02c0e834098210ac30962037101e120fe1787c1c078160741a04c1085617a7101e120fe1787,0x6e003c401f82e0f03a0a8380a0300d032088260ce5880dc4078483f05c1c078160741a04c10856182b101b880f0907e0b8380f02c0e834098210ac2f60f17203e001d880dc4078283f85e1f0701e0581d04813052158632e016700bb055b82af1157f4bd3c4b13d4b5334c63445880dc4078483f05c1c078,0x4078483f05c1c078160741a04c10856184b901f000ec406e203c141dc270b8380f02c0e824098290ac319700b3805d82adc15788abba4e9e2589ea5a99a631a22c256e12bc495f12c4e93d4b5334c12c05880dc4078483f05c1c078160741a04c1085617a7101e120fc170701e0581d068130421585eac00,0x5880dc] = true := by decide +kernel
def p0_7 : AtlasEntry := (13, e0 ++ [(8,11),(8,12),(7,9)], x0 ++ [(8,7),(7,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 22 19 p0_7 [0x40b57345620db1071c033841f82e0d82d0dc340f03a0b0240ba51c2d8e171c2bc605b38aed9de579b2659925a89a15c064e03d8561c0501a8681c8581085889c07b0ac380a0350d0390b0210b16b2acf32ccd930cad1ac762d8ee2b8d4320c62a4d8ee2b8d4320c62a598a6360ca3209926360ca32099494,0x360b4370d03c0e82c0902d4d8838e019c20fc1706c1686e1a0781d0581205aaa806d4039a01c700f19074c031601f8360e0280dc3c0ec2408c2f9470b6385d8caf1817c4d1244b13bcc931cbe23c5620db1071c033841f82e0d82d0dc340f03a0b0240b95620db1071c033841f82e0d82d0dc340f03a0b02,0xf81606c1c050180681506417044193390ac01b600f81606c1c05018068150641704418a6c01f02c0d8380a0300d02a0c82e088314ae032701ec2b0e0280d4340e42c0842c4ae032701ec2b0e0280d4340e42c0842b58b158836c41c700ce107e0b8360b4370d03c0e82c0902e958836c41c700ce107e0b8,0x902d9cd0ce2bfa7695a669ba7795e4d9766c9966496c268ac01b600f81606c1c05018068150641704419349096e164b85ac41b620fc1b04c1706e1a0661e0741604816c65867104f2dc2c970b58836c41f8360982e0dc340cc3c0e82c0902d9cd0ce2bfa7695a669ba7795e4d9766c9966496c268ac01b60,0x15fb3bcaf364cb324b51346b2acf32ccd930cb11b02b80c9c07b0ac380a0350d0390b0210ad1380f6158701406a1a0721604215aac01b600f81606c1c050180681506417044194b6e164b85ac41b620fc1b04c1706e1a0661e0741604816c65867104f6dc2c970b58836c41f8360982e0dc340cc3c0e82c0,0x6b403c641a700e98062c03f06c1c0501b8781d8481185f2c657270b5385e302f89a248962579926397c478ac41b620d38067083f06c1307a1b8681e07416048172ac41b620d38067083f06c1307a1b8681e0741604816ae68ac41b620d38067083f06c1307a1b8681e074160481749385a9c2f18169c2b67,0x36c41f82e0d8260f42d0dc340cc3c0e82c0902e84d0ae032701ec2b0e0280d4340e42c0842c44e03d8561c0501a8681c85810858ab106d8834e019c20fc1b04c1e86e1a0781d0581205d2b106d8834e019c20fc1b04c1e86e1a0781d0581205a9b1069c033841f8360983d0dc340f03a0b0240b55500e680,0xb0320f42d0d033090218b95380e8247d0b4330d03a090298b55048fa168661a0741205316a95c1e6298c8264c91504b6825d425558836c41f82e0d8260f42d0dc340cc3c0e82c0902d958836c41f82e0d8260f42d0dc340cc3c0e82c0902e958836c41f82e0d8260f42d0dc340cc3c0e82c0902d5cd1588,0x4158501c84c1244615c57019380f61f05c1e0581c07414a721304891858aa607c0b03d0b43d8d4320ec2a58a0ae032701ec3e0b83c0b0380e82b0a0390982488c2c8ae032701ec3e0b83c0b0380e8394e426091230ad54c0f81607a1687b1a8641d854ad42c146ae03e0581907a168681984810c5c95c07c,0xae032701ec2b0f82e0f02c0e03a0a039098230ae2b80c9c07b0ac3e0b83c0b0380e8280e42608c2c8ae032701ec2b0f82e0f02c0e03a0a039098230ad62c2b80c9c07b0ac3e0b83c0b0380e8280e42608c2c86b15303e0581e85a1ec6a19076152e0581e85a1ec6a1907615257019380f61f05c1e0581c07,0xb98e156036b01b380d5c0782838051f0350e0280e82c0d039084230b25b85300f10462c03c0501d07214871150611206218ac4118b00f0140741c8521c4541844818862ab10741235c41f22c8e83d0b4308a8298b561284f12c4d4320e2308a95344ae0f41cc531a864132d07314c6a1904cac457ccb3294,0xc47c8b23c0b0328f62d8d233892210cd2b88f916478160651ec5b1a4671244219a95c5e5294e729cc92a0c22e44e141235c41f22c8e83d0b4308a8298b52e20f9164741e85a1845414c5aab04788a31601ee2b8f0380a03a0e62a0c2310ba5580dac06ce035701e0a0e0187c0d4380a03a0b0340e42108c2,0x4211858b1c270074023c111e82a0f02c0e0360a0300d0320a2220ce4d00f11462c03e0581c0501d07315061172a805d822d5c07c0b0380a03a0d0390cd2108c2b56e15a036d01da00e7007620334018680e090780a03c0b03a0e42109c3195a0b6d05d382e0d17412b0d05f32cce93d4b530cc62c45820d5,0x1d0561a072124421185929629c06ce035701e0a0f816070140741b4681c842118590d6311462c03e0581c0501d073150611721601f02c0e0280e8398a8308b94e00e80478223d0541e0581c06c140601a0641444419caa01e228c5807c0b0380a03a0e62a0c22e4d00bb045ab80f816070140741a07219a,0xa701b380d5c078283e0581c0501d0681c8421185729c06ce035701e0a0f816070140741b2681c8421185929c06ce035701e0a0f816070140741a0721084615ac58a701b380d5c078283e0581c05] = true := by decide +kernel
def p0_8 : AtlasEntry := (13, e0 ++ [(8,11),(8,12),(7,10)], x0 ++ [(8,7),(7,6),(7,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 22 19 p0_8 [0x40b57344e20d71071c033841f82e0d82d0d0370f03a0b0240ba51c2d8e171c2bc605b58aed9de579966c9925a89a16c065603d8561c0501a06a1c858108588ac07b0ac380a0340d4390b0210b16b2acf32ccd930cad1ac762d8ee2b8d4320c6294d8ee2b8d4320c629598a6328d83209926328d832099514,0xd0d0370f03a0b0240b52e20e38067083f05c1b05a1a06e1e0741604816aaa01b500e68071c03c681d300c5807e0d8380a0370f03b090230be51c2d8e17634ba1a5e302e4297c4d1244b1324be23c4e20d71071c033841f82e0d82d0d0370f03a0b0240b94e20d71071c033841f82e0d82d0d0370f03a0b02,0x581c06c140601a0541905c11064ce427006b803e0581c06c140601a0541905c1106297007c0b0380d8280c0340a8320b8220c52d80cac07b0ac380a0340d4390b0210b12d80cac07b0ac380a0340d4390b0210ad62c4e20d71071c033841f82e0d82d0d0370f03a0b0240ba4e20d71071c033841f82e0d82,0x6734358afe9da5699a6e9de579365d9966c9925b09a27006b803e0581c06c140601a0541905c11064d2425b8592e167106b883f06c1305c1a06e198781d0581205b1961ac413cb70b25c2ce20d7107e0d8260b8340dc330f03a0b0240b6734358afe9da5699a6e9de579365d9966c9925b09a27006b803e0,0xcef2bccb364c92d44d1acab3ccb3364c32c46c0b6032b01ec2b0e0280d0350e42c0842b45603d8561c0501a06a1c85810856a7006b803e0581c06c140601a0541905c110652db8592e167106b883f06c1305c1a06e198781d0581205b1961ac413db70b25c2ce20d7107e0d8260b8340dc330f03a0b0240b,0x81a700e98062c03f06c1c0501b8781d8481185f2c697270b5385e302d8697214be268922589925f11e27106b8834e019c20fc1b04c1e8681b8781d0581205ca7106b8834e019c20fc1b04c1e8681b8781d0581205ab9a27106b8834e019c20fc1b04c1e8681b8781d0581205d24e16a70bc605a70adac57e,0x2e0d8260f42d0d0370cc3c0e82c0902e84d0b6032b01ec2b0e0280d0350e42c0842c45603d8561c0501a06a1c85810858a7106b8834e019c20fc1b04c1e8681b8781d0581205d27106b8834e019c20fc1b04c1e8681b8781d0581205a971069c033841f8360983d0d0370f03a0b0240b55500e6806b403c6,0x42d0d033090218b95580e8247d0b4330d03a090298b55048fa168661a0741205316a96c1e6298c8264ca1504b6825d425538835c41f82e0d8260f42d0d0370cc3c0e82c0902d938835c41f82e0d8260f42d0d0370cc3c0e82c0902e938835c41f82e0d8260f42d0d0370cc3c0e82c0902d5cd138835c41f8,0xc84c1244615c5b019580f61f05c1e0581c07414a721304891858aa607c0b03d0b43d8d4320ec295890b6032b01ec3e0b83c0b0380e82b0a0390982488c2c8b6032b01ec3e0b83c0b0380e8394e426091230ad54c0f81607a1687b1a8641d852ad21c146b603e0581907a168681984810c5c96c07c0b0320f,0x1ec2b0f82e0f02c0e03a0a039098230ae2d80cac07b0ac3e0b83c0b0380e8280e42608c2c8b6032b01ec2b0f82e0f02c0e03a0a039098230ad62c2d80cac07b0ac3e0b83c0b0380e8280e42608c2c86b15303e0581e85a1ec6a1907614ae0581e85a1ec6a1907614a5b019580f61f05c1e0581c074158501,0x36701b580c5c0782838051f0350e0280e8340b039084230b25b85300f10462c03c0501d07214871150611206218ac4118b00f0140741c8521c4541844818862a710741236c41f22c8e83d0b4308a8298b561284f12c4d4320e2308a54b44b60f41cc531a864132d07314c6a1904c9c457ccb32a4b6032b0,0x3c0b0328f62d8d233892210cd2d88f916478160651ec5b1a4671244219a96c5e5294e729cc92a0c22e44e141236c41f22c8e83d0b4308a8298b53620f9164741e85a1845414c5aa704788a31601ee2b8f0380a03a0e62a0c2310ba5380d9c06d6031701e0a0e0187c0d4380a03a0d02c0e42108c2b98e14e,0xb1c2b0074023c111e82a0f02c0e0360a0300d0320a2220ce4d00f11462c03e0581c0501d07315061172a805b822d6c07c0b0380a03a0d0390cd2108c2b56e15a036d01da00eb006680371018680e090780a03c0b03a0e42109c3195a0b6d05d582d0d17412b0d05f32cce93d4b530cc62c43820d6c47c8b2,0xa07212442118592562ac06d6035b01e0a0f816070140741a06d1c842118590d6311462c03e0581c0501d073150611721601f02c0e0280e8398a8308b95600e80478223d0541e0581c06c140601a0641444419caa01e228c5807c0b0380a03a0e62a0c22e4d00b7045ad80f816070140741a07219a4211858,0xab01b580d6c078283e0581c0501d0681c842118572ac06d6035b01e0a0f816070140741a06c9c842118592ac06d6035b01e0a0f816070140741a0721084615ac58ab01b580d6c078283e0581c0501d0561] = true := by decide +kernel
def p0_9 : AtlasEntry := (15, e0 ++ [(8,11),(8,12),(7,13),(6,9),(6,14),(9,10)], x0 ++ [(8,7),(7,6),(7,9),(7,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 22 15 p0_9 [0xe0b4d05ad82f49e2589ea689225395cb28ad05b682ea7172d8b4d05a9a2f8962769a25a8da25c4738a3d0541a47b16c671404b124421929c51e82a0d23d8b6338a025892210c952e2d9716c0cba07394e6497a278a701b620e81e85a198511284810c5c9b10740f42d0cc28894240862e550f32ccc8308a9,0x668035b018b80fc170701e4591404c16cad11b688ed04758233411ae08fd174711e45914475134431acad05b682eac174e0b9705a682d6c17c4b13d4b5344912d4ad155836ac1d4e0e9706cb8396c1a1a0e412cad01b680ed0074e033401ad80c5c07e0b8380e8280983488a2b98515a0b6d05d582e9c172,0x65c1cb60f41905092ab161d580dac074e035b018b80fc170701d06c1404c1a44515cc28b151d580dac074e035b018b80fc170701d06c1404c1a445164b28a9c5b4e2e5b16e0abe2589da689865a8da2a046d0231601f82e0e0340e62a0e4240bd3408c5807e0b8380d0398a8390902f55a036d01da00e9c0,0x6d003a041e82a0f0280c0340cc210c8220cda489c85400da0074083d0541e070140601a06610864110672a056d02b66058b02f89f25c9c2689ce5892242192a90ab05b582e9c172e0b6c45ad82f89627a96a689225a95a2ac06d603a701cb80db10670835b01e83c0b03d0b434090298d654e0da7074b83,0x44194a801b400e8107a0a83c0e0280c0340cc210c8220ce5400da0074083d0541e070180661086411064d242a006d003a041e82a0f0380a0300d03308432088338b823f45d1c479164511d44d10c4c9a5498a801b400e8107a0a83c0e0280c0340cc210c8220c92e08fd174711e4591447513443132692a0,0x6c1404c1a45705830a2ac16d60ba705cb82db116b60bd2549e2589ea689225719a4756036b01d380d6c062e03f05c1c0681d06c1404c1a4590562ca2ac06d603a701ad80c5c07e0b8380f22c8d8280982d4d603a701ad80c5c07e0b8380f22c8d8280982d550036801d020f4150781c0501806819842190,0x1538369c1d2e0d97072d83d0641424b2ac16d60ba705cb82db116b60bd2549e25896a689225919a8756036b01d380d6c062e03f05c1c0681d] = true := by decide +kernel
def p0_10 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,9),(6,14),(9,14),(14,15),(15,0)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 22 14 p0_10 [0x9da5088c973c0452d1783c0452d0faa5c4640ed4b88c81c9c062e03f0701a0501844c1445922a224ce780412b4e345d8819da5088c973c0455c9c06cc0b17018b02fe97a7a9f0701a04c12256b4a25a470da3a46b15067194501805618286d1d2358a8338ca280c02b0c17c350c8308a95a850394a5260bd,0xf83c02094efac11d888c9c062e03f0701e4591404c16c8a889339e0104a768d175a889339e0104a768d171b4e5088c973c0452d1783c0452d0faa5c44c0ed4b88981c9c062e03d07c1c0501844c144590da12673c020be5c470d83fc5f1987c14c6412a8a889339e0104ad38d175a889339e0104ad38d171,0x92e7808a622f07808a621f54b88c81da97119039380c5c07e0e0340a030898288ae4544499cf0082569c68bad033b4a11192e7808ab9380d98162e031605fd2f4f53e0e034098244b16944d48d1b4748d62a0ce328a0300ac3048da3a46b150671945018056182f86a19061152c509c1e0094ef941e0094e,0x29df5823b1119380c5c07e0e03c8b2280982d915112673c02094ed1a2ec5112673c02094ed1a2e369ca11192e7808a622f07808a621f54b88981da97113039380c5c07a0f8380a030898288ae1b424ce780417cb88d1b07f8be370f8298c825515112673c02095a71a2ec5112673c02095a71a2e33b4a111,0x69114572b116d88b2705e93f4f1344b52c49129cb16144944499cf008253b468bc544499cf008253b468bc1e0095687d8a8c9c062e03f0701d05013069114592b116d88b2705e93f4f1344f52c49129cad5945608db047f4d1334b130cb51b47c350c8308a954320c22a5383c0129df283c0129df078041,0x4e529499334131588b6c459382fe9e2689ea5a99a589225a95a2b106d88338419380f41f8781a07a168661604814c6924e478c239a11a748f51d0541a46d19c65180561848a0499cf0082f9711e6298f8320954944499cf008253b468bc544499cf008253b468bc1e0095887d8b0c9c062e03f0701d05013,0x8c2094ed98068bc5444b8c2094ed98068bb20f724c2094ed98068b94ed98068784ad98068785213a30727018b80fa1e07c1c0681404c15cc80928897184129db300d178a8897184129db300d175c1ee4984129db300d1729db300d0f095b300d0f0a427450e4e031701f43c0f8380d0280982c97019ca73a,0x47622327018b80fc1c079164501305abd174751d0541a46b19c6516c6015861282909d139380d99162e031645f42d0f03a4a93e0d028098254ae5c041e0104ad7d608db04762235c11fa388f22c8a23a89a218cd5608db04762235c11fa388f22c8a23a89a218cd7a3a0a8348d6338ca2d8c02b0c249444b,0x1c0ea2a8e82a0d2358ce328a0300ac309580b6c05e13a8aa3c4d6338ca284d1224c25c024ce780417cb88f314c7c1904a96a47a8aa3a0a8348d63c0da338ca300ac309850ad23d4551d0541a46b1b47819c6518056184b2883c02094efac11b608ec4464e031701f8380f22c8a0260b55608db0] = true := by decide +kernel
def p0_11 : AtlasEntry := (18, e0 ++ [(8,11),(8,12),(7,13),(6,9),(6,14),(9,14),(14,15),(15,16),(15,17),(10,11)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(9,10),(15,0)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 22 9 p0_11 [0x253b6601a2e3395b3004467248a5a2e53b6601a1e12b6601a1f5322c0a1da64581439380c5c07c0f8380d0280982c925112e308253b6601a2ec40ce56cc01119c922ae53b6601a1e12b6601a1e4e031701f03d4b53e0e034098244ad04c5622c9c17f4bd3c4d13d4b5264b1244b56947c2f0f0350c8308a9,0x2e031605f42d0f03d4b53e0e034098244ae34c8b02872701c048c5c07d0b43c0f8380d0280c2260a22ca4b04e031701f42d0f03ecbb3e0e0340a0308a22c98b1d1aab46ab5823b111ae08fd1c479164511d44d10c669a355ac11d888d7047e8e23c8b2288ea2688633525112e308253b6601a2eb5112e308,0x601b500f02462c03d07a1687c1c068150711c848104653163a35568d56b047622327018b80fc1c079164501305a9a355ac11d888c9c062e03f0701e4591404c16aac418d80ce1064e03d07e178781a07a1684c1604814c672b047f4bd3c4d1334b130cb51b44b88e1b0730f82e0e8298c8284951380d9816,0x14c0b66059380c5c062c0bd07a96a7c1c0681ca4c122571a6458143e866aa19a9380e02462e03d07c1c06814061130511652586] = true := by decide +kernel
def p0_12 : AtlasEntry := (18, e0 ++ [(8,11),(8,12),(7,13),(6,9),(6,14),(9,14),(14,15),(15,16),(15,17)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(9,10),(15,0),(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 22 14 p0_12 [0xb6601a2e3395b3004467248a622e53b6601a1e12b6601a1f5322c0c1da64581839380c5c07c0f8380d0280982b925112e308253b6601a2eb40ce56cc01119c922ae53b6601a1e12b6601a1e4e031701f03d4b53e0e034098244b104c5622c9c17f4bd3c4d13d4b52e4b1244b56947c2f0f0350c8308a9628,0x31605f42d0f03d4b53e0e034098244b234c8b03072701c050c5c07d0b43c0f8380d0280c2260a22ba4c04e031701f42d0f03ecbb3e0e0340a0308a22b96c1d3aab4eab5823b111ae08fd1c479164511d44d10c669a755ac11d888d7047e8e23c8b2288ea2688633525112e308253b6601a2ec5112e308253,0xad00f02462c03d07a1687c1c068150711c848104652d83a75569d56b047622327018b80fc1c079164501305a9a755ac11d888c9c062e03f0701e4591404c16aac418d80ce1064e03d07e178781a07a1685c1604814c672b047f4bd3c4d1334b130cb51b44b88d1b0770f82e0e8298c8284951380d98162e0,0x63160a311d608db046c6238c01d888c9c06ea031701cc3e0e028098378b65648db2464e031701f8340e828098348b18300ac5947c2f0f0350c8308a93c3c0d4320c22a54c0b66059380c5c062c0bd07a96a7c1c0681ca4c122591a6458183e866aa19a9380e02862e03d07c1c068140611305115d2606601,0x888c9c06ea031701f8380a0260de2d946236311d608db0471803b1119380dd4062e03f0501306f16d068ac91b648c9c062e03f0701a0741404c1a4589b2464e031701f8380d03a0a0260d22c54623ac11b608d8c471803b1119380dd4062e03987c1c0501306f16cac91b648c9c062e03f0681d050130691,0xa19380c5c07e0d03a0a0260d22b60b02c185158236c11d888d7047e8e2348a23a8d026886220d2235213807d0e15438527018b80da1f0701a0741404c1a4451651a086a42700fa1c2a870a4e031701b43e0e0340e8280983488a2ca141588b6c459382fe97a789a27a9624895aa311b188eb046d8238c01d,0x80fc1404c1bc5b41a2b286d94327018b80fc1c0681d0501306915a6ca19380c5c07e0e0340e828098348ad4988eb046d8235311a600ec4464e0375018b80e21f0701404c1bc5b2b286d94327018b80fc1a0741404c1a456c5624c4758236c11a988d300762232701ba80c5c0710f8380a0260de2d959436c,0x409a218883488d484e01f438550e149c062e03687c1c0681d050130691145746821a909c03e870aa1c29380c5c06d0f8380d03a0a0260d2228ae8505622db1164e0bfa5e9e26896a5892258a4c46a623ac11b608d300762232701ba80c5c07e0e028098378b64988d4c4758236c11a600ec4464e0375018b,0xc8220ac31a30158236c11d888d7047e8f22c8a23a89a218d18507e2f8f2348d63b0ac338b2328c42a0d650d2332272745b300c5d162c03e07a1687c1c0709426c9604e920654aa3394e7c972749c47294a4c9a20a0ac45b622c9c17f4bd3c4d13d4b5334b1244b56945608db04762235c11fa388d2288ea3,0x3c401e82a0f0380a0300d0320882b0c2ac45800f1007a0a838ca3380a0300d0320882b0c28445608db04762235c11fa3c8b2288ea268863463416003c401e82a0f53c0ed2b4e0340c8220ac309503488a1da0691143d800f1007a0a83c0e0280c0340c8220ac31ab016003c401e82a0e328ce0280c0340,0x47445608db047622327018b80fc1e4591404c16b068ac41b620ce1064e03d07e178781a07a168661604814c692b046d823fa5e9e26899a589865a8da25c4798a63e0b83a0c8284955608db04762235c11fa388f22c8a23a89a218d25800f1007a0a83d4f03b4ad380d0320882b0c6540d22307681a4460f6,0xb602ec117888bc2729405d9964598d580e80ac11b608ec4464e031701f83c8b2280982d62d16003c401f03a0a8388a2380a0300d0320882b0c65800f1007c0e82a0e2288e0300d0320882b0c68445602db017620b0165e13c4b13a4a124499294c6652ba94aed602db017608bc445e1394a02eccb22cc2ac,0x5608db047622327018b80fc1c079164501305b2c0078803e0741507114470140601a06411056184b001e200f81d0541c4511c0601a06411056185180ac05b602ec416034bc278962749424893252984ca575295dac05] = true := by decide +kernel
def p0_13 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,9),(6,14),(9,15),(13,3)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(9,10),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 22 13 p0_13 [0xa0390983488a2b52e0b5c45e9344b5334b3244a72c5850d8a3b811ce08ec446b823ec5b1c469144751a04d10c4418c1711ec2b0f2368e2358ea288e62688830562a3b0518b80ec1c074140721306911458ac1462e03b0701d0501c84c1a4451629705ae22f49a27a99a599225395ab287055d13cccd30cb5,0x700f91d46d1c46b1447313460ac1062e230e01f23a8da388d6288e6268c14b80d7107a0d03d0b4330b2240a63151112e23b2641424a9b14770239c11d888d70475896388d2288ea3409a218883182e23d8561e46d1c4751ac511cc4d13060ac58760c31701d8380e8280e4260d2228ad5830c5c0760e03a0,0x1e85a1d07b96e641845529c2980668034e01e2c8c5807c0b03a0d03c8b23a8a8240bd1a00d38078b231601f02c0e8340f22c8ea2a0902f44e12e033841ae20f41a07a168661644814c628e106b883d0681e85a198591205318aac41b620ee0073803b101ae00f01a0501d069130421146526547608317118,0xb43a0c8308aa5a81c20d3807c0b0320e8340f42d0cc240b92700f8160641d0681e85a198481729c01d880fc170701a07816074140611204c148451acac419c20d3807c0b0320e8340f42d0cc240b949c0f1807d0b43a0f12c4c8308a9538538ad9c57270bc605b032f294a749ce539925d24e078c03d856,0x49c0f1807c0b03d0b43a0c8308aa49c0f1807c0b03d] = true := by decide +kernel
def p0_14 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,9),(6,14),(9,15),(13,5)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(9,10),(9,14),(13,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 22 14 p0_14 [0xf72dcc8308aa5384e30008c97ca30008c97c600088c979a00d98078b231601f0340f22c8ea2c0902f528c002325f180022325e68036601e2c8c5807c0d03c8b23a8b0240bd1383820e91e86b1d85619c651885418aa47a1ac76158671946215062a704788e52949a3041012e0b5c45d13d4b5334b3244b5,0xcff8781a07a16866160541205ca518004673e300044673e70076203f0701e0581d05018448130521146b2718002233e518002233eb107f0f0340f42d0cc2c0a8240b94e30008ce7ca30008ce7f8350f12c4c8308a95381cad800227d38ad9c57fcbf3e4cb39ca7324ba4e300044e7ca300044e7ec2b0f835,0xcb7320c22a54e04e13823b111ae08f11e4591447513443182b111ae08f11e45914475134431829c6001192f946001192f8c0011192f66018b00fc170781a079164751604817c9c6001192f946001192fe2589f26a9e4591925a9865f11e2718002233e518002233fe1e0681e85a198581504817294600088,0x68036601e2c8c5807c0d03c8b23a8b0240bd770cadc32ca22ba083b041b820f110788ec2b0e4310d43308c2a0c65680cd006cc03c5918b00f81e4591d4581205ec9e3b8656e1965115d041d820dc1078883c476158721886a19846150652b40668036601e2c8c5807c0f22c8ea2c0902f62f1e0b83a0d43d,0xd2836221eb40668036601e2c8c5807c0d03c8b23a8b0240be5a85880fc972749aa7b16c6496a6199a4986065f92e4e932ce729cc92e54ca36651b300f10462c03e06c1c0681ec5b1dc58120673954db041b820fa96a709d8561c8621a8661185418d198ad019a00d98078b231601f0340f22c8ea2c0902f4,0xc170741a8789626418454a9c2b406da03e07c170741a864184552b406da03e07c170741a864184552d4271476203fc5f1e4691ec5b19c591544919ab101fe2f8f2348f62d8ce2c8aa248cd703e0b83a0d4320c22a952836221da506c443d680cd006cc03c5918b00f81a079164751604817cc50a941b110e,0xbc3c0d03d0b4330b02a0902e4f0f0340f42d0cc2c0a8240b94e00ec407e0e03c0b03a0a030890260a4228d2560520307521965295b041b820f110788f43b0ac390c4350cc230a831a541581480a1d486594a56c106e083c441e23d0ec2b0e4310d43308c2a0ca8d05620fe178781a07a16866160541205cb,0xd8380d0280e430898288aeab00b80fc1707a168781b0701a0501c861144572d8381607c170741a86418454b14198162e031605f82e0f42d0f0360e0340e4260912b82e03f05c1e85a1e06c1c068140721844c1445955605c07e0b83d0b43c0d8380d0280e4308a22c98b1c0b03e0b83a0d4320c22a56a1f0,0x702c0f82e0e8350c8308aa3302c5c062c0bf05c1e85a1e06c1c0681c84c1225905c07e0b83d0b43c0] = true := by decide +kernel
def p0_15 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,9),(6,14),(9,15)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(9,10),(9,14),(13,3),(13,5)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 22 15 p0_15 [0x82a0d8320a95500da8074c036601c600d7006ea03c4118b00ec1c0681d058120651a4a301b180e5c078b03a681e82a0d8320a97285348d9a4763231701d8380d03a0a039098348b13348ec6462e03b0701a0741407213069162158b28b111ae08c5c0760e03c8b2280982d4b8231701d8380f22c8a0260b5,0x74c036601ad00f10462c03e06c1c0681ec74160541206729806cc033401ad00f1a462c03e0681e474160541205e89c3a1d0541a86c1e46418454b9425c16b88bd2549a27a99a5992256ab106d8838c01ae00fc17074150681905813048174a301b180e5c078b03a681e82a0d8320a93180e5c078b03a681e,0x340e8280e4260d22b42c185158836c41f03a0a8340f4320b028898240ba5608db0474c0366019a00d68078b231601f0340f23a0b02a0902f84e1d0e82a0d4360f2320c22a5a0a8350d83c8c8308a9730aacc2ace00ec407e0d03c0e03a0a030890260a4228d25620f81d0541a07a190581444c1205c99a4,0x5c01d8260e82a0d0320b02e0902e926035301cb80f16075503d0541b0641525301cb80f16075503d0541b0641529a01ad00e9806cc034c01ae00dd40788231601d8380d03a0b0240ca34926035301cb80f16075503d0541b064152e50a6a1b350ec6862e03b0701a074140721306915a66a1d8d0c5c0760e,0x15598559c01d880fc1a07016074140611204c148451a4ac41f03a0a8340c82d0b0288b8240b93348e9806cc036a01e208c5807c0d8380d03a0b62c0a8240ce5300d980668036a01e348c5807c0d03a0b22c0a8240bd138743a0a8350f2360c8308a97284b82d7117a4a9344b5334b3244b15620db1069803,0x54a9c29806cc033401e2c8c5807a0d03c8b23a8a8248902f4cc033401e2c8c5807a0d03c8b23a8a8248902f44e12e23b2641424aab106d883e074150681905a1605117048174ac11b608e9806cc033401b500f16462c03e0681d059160541205f09c3a1d0541a8791b06418454b41506a1e46c19061152e6,0x88359c4f33a4a9354f22c8c928cc32f48f158839074150681e85a1985112848172e4741506a1e25899061152a70a711b388e714762039475154691ec5b19c5012c491aca715b38ad81972ce92a4d039ca7324b93328e9806cc03c4118b00f41b0701a07b16c77150721206b36158791d0541a87b96e64184,0x541a07a168661444a1205cab0474c0366018b00fc1d0681e4591d4541244817cb901d300d9807c803c4118b00f41c0681c4541c8481946714315b901f200dac06ce0380518b80fc1d0701a05c1404c104592e62b11724e92a4d13d4b5334a3254912f4cf0cc23a801b400c5847e8d63a8e2348e42a8e6248,0xa0d8380d02a0e239090208d65b0702c0f23a0a8350c8308a96285302d98162e031605f82e0e8360e0340e4260912b94c0366018b00fc170741b0701a0541c4721046b55619806d403c0918b00fc170741b0701a0541c472120411acc58e0581e4741506a19061152b509074150681e85a1985112848172d0,0x38160791d0541a8641845529816cc0b17018b02fc170741b0701a07213048964a601b300c5807e0b83a0d8380d02a0e23908235aac0cc035a01e048c5807e0b83] = true := by decide +kernel
def p0_16 : AtlasEntry := (15, e0 ++ [(8,11),(8,12),(7,13),(6,10),(6,14),(10,9)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 22 15 p0_16 [0x60b4d05ab82f49e2589ea689225395cb28ad05b682eab172b8b4d05a9a2f8962769a25a8da26c4758a3d0541a47b16c671404b12442192ac51e82a0d23d8b6338a025892210c95362d9b16c0cba07394e6497a278ab01ae20e81e85a198511284810c5c9710740f42d0cc28894240862e550f32ccc8308a5,0x668035701b380fc170701e4591404c16cad11b688ed04738233411b608fd174711e45914475134431acad05b682e9c17560b9b05a682d5c17c4b13d4b5344912d4ad1538369c1d560e9b06cd8395c1c1a0e412cad01b680ed00756033401ab80d9c07e0b8380e8280983488a2b98515a0b6d05d382eac173,0x66c1cae0f41426412ab161d380d9c07560357018d80fc170701d0501b04c1a44515cc28b151d380d9c07560357018d80fc170701d0501b04c1a445164b28aac5b562e571760abe2589da689865a8da2a046d0231601f82e0e0340e62a0e4240bd3408c5807e0b8380d0398a8390902f55a036d01da00eac0,0x6d003a041e82a0f0280c0340cc210c8220cda489c85400da0074083d0541e070140601a06610864110672a056d02b66058b02f89f25c9c2689ce5892242192990a705b382eac17360b5c45ab82f89627a96a689225a95a29c06ce03ab01cd80d710670835701e83c0b03d0b434090298d65560dab074d83,0x44194a801b400e8107a0a83c0e0280c0340cc210c8220ce5400da0074083d0541e070180661086411064d242a006d003a041e82a0f0380a0300d03308432088338d823f45d1c479164511d44d10c4c9a5498a801b400e8107a0a83c0e0280c0340cc210c8220c93608fd174711e4591447513443132692a0,0x501b04c1a45705830a29c16ce0bab05cd82d7116ae0bd2549e2589ea689225719a474e036701d580d5c063603f05c1c0681d0501b04c1a4590562ca29c06ce03ab01ab80c6c07e0b8380f22c8a0360982d4ce03ab01ab80c6c07e0b8380f22c8a0360982d550036801d020f4150781c0501806819842190,0x155836ac1d360d9b072b83d0509904b29c16ce0bab05cd82d7116ae0bd2549e25896a689225919a874e036701d580d5c063603f05c1c0681d] = true := by decide +kernel
def p0_17 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,10),(6,14),(10,14),(14,15),(15,0)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(10,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 22 14 p0_17 [0x9da5088ca73c044ad1783c044ad0faa6c4640ed4d88c81cac063603f0701a0501844c14459229228ce780412b4e345d8819da5088ca73c044dcac06cc0b1b018b02fe97a7a9f0701a04c12256b4a25a470ba3a46b15067194501805618285d1d2358a8338ca280c02b0c17c350c8308a55a450394a5260bd,0xf83c02094ef9c11b888cac063603f0701e4591404c16c8a48a339e0104a768d175a48a339e0104a768d171b4e5088ca73c044ad1783c044ad0faa6c44c0ed4d88981cac063603d07c1c0501844c144590da14673c020be6c470b83fc5f1987c14c6412a8a48a339e0104ad38d175a48a339e0104ad38d171,0x94e78089622f078089621f54d88c81da9b119039580c6c07e0e0340a030898288ae4524519cf0082569c68bad033b4a11194e78089b9580d981636031605fd2f4f53e0e034098244b16944d48d174748d62a0ce328a0300ac3048ba3a46b150671945018056182f86a1906114ac489c1e0094ef941e0094e,0x29df382371119580c6c07e0e03c8b2280982d914914673c02094ed1a2ec4914673c02094ed1a2e369ca11194e78089622f078089621f54d88981da9b113039580c6c07a0f8380a030898288ae1b428ce780417cd88d1707f8be370f8298c825514914673c02095a71a2ec4914673c02095a71a2e33b4a111,0x691145727116b88b2b05e93f4f1344b52c49129cb16144924519cf008253b468bc524519cf008253b468bc1e0095687d8a8cac063603f0701d050130691145927116b88b2b05e93f4f1344f52c49129cad5944e08d7047f4d12c4cd30cb51b47c350c8308a554320c2295383c0129df283c0129df078041,0x4e529499334131388b5c459582fe9e2689ea5a962669225a95a27106b88338419580f41f8781a07a168581984814c6924e478c239a11a748f51d0541a46d19c65180561848a0519cf0082f9b11e6298f8320954924519cf008253b468bc524519cf008253b468bc1e0095887d8b0cac063603f0701d05013,0x8c2094ed98068bc524538c2094ed98068bb20f728c2094ed98068b94ed98068784ad98068785215a3072b018d80fa1e07c1c0681404c15cc809248a7184129db300d178a48a7184129db300d175c1ee5184129db300d1729db300d0f095b300d0f0a42b450e56031b01f43c0f8380d0280982c97019ca73a,0x46e2232b018d80fc1c079164501305abd174751d0541a46b19c6516c601586128290ad139580d991636031645f42d0f03a4a93e0d028098254ae5c041e0104ad7ce08d7046e2236c11fa388f22c8a23a89a218cd4e08d7046e2236c11fa388f22c8a23a89a218cd7a3a0a8348d6338ca2d8c02b0c2492453,0x1c0ea2a8e82a0d2358ce328a0300ac309380b5c05e13a8aa3c4d6338ca284d1224c25c028ce780417cd88f314c7c1904a96a47a8aa3a0a8348d63c0da338ca300ac309850ad23d4551d0541a46b1b47819c6518056184b2883c02094ef9c11ae08dc44656031b01f8380f22c8a0260b54e08d70] = true := by decide +kernel
def p0_18 : AtlasEntry := (18, e0 ++ [(8,11),(8,12),(7,13),(6,10),(6,14),(10,14),(14,15),(15,16),(15,17),(9,11)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(10,9),(15,0)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 22 9 p0_18 [0x253b6601a2e3395b300446728895a2e53b6601a1e12b6601a1f5322c0a1da64581439580c6c07c0f8380d0280982c924914e308253b6601a2ec40ce56cc01119ca226e53b6601a1e12b6601a1e56031b01f03d4b53e0e034098244ad04c4e22cac17f4bd3c4d13d4b52c499244b56947c2f0f0350c8308a5,0x36031605f42d0f03d4b53e0e034098244ae34c8b02872b01c048c6c07d0b43c0f8380d0280c2260a22ca4b056031b01f42d0f03ecbb3e0e0340a0308a22c98b1d1aab46ab38237111b608fd1c479164511d44d10c669a3559c11b888db047e8e23c8b2288ea2688633524914e308253b6601a2eb4914e308,0x601b500f02462c03d07a1687c1c068150711c848104653163a35568d567046e2232b018d80fc1c079164501305a9a3559c11b888cac063603f0701e4591404c16a9c418b80ce1065603d07e178781a07a168581304814c6727047f4bd3c4d12c4cd30cb51b44d88e170730f82e0e8298a1320951580d9816,0x14c0b66059580c6c062c0bd07a96a7c1c0681ca4c122571a6458143e866aa19a9580e02463603d07c1c06814061130511652586] = true := by decide +kernel
def p0_19 : AtlasEntry := (18, e0 ++ [(8,11),(8,12),(7,13),(6,10),(6,14),(10,14),(14,15),(15,16),(15,17)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(10,9),(15,0),(9,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 22 14 p0_19 [0xb6601a2e3395b30044672889622e53b6601a1e12b6601a1f5322c0c1da64581839580c6c07c0f8380d0280982b924914e308253b6601a2eb40ce56cc01119ca226e53b6601a1e12b6601a1e56031b01f03d4b53e0e034098244b104c4e22cac17f4bd3c4d13d4b52c4b9244b56947c2f0f0350c8308a5624,0x31605f42d0f03d4b53e0e034098244b234c8b03072b01c050c6c07d0b43c0f8380d0280c2260a22ba4c056031b01f42d0f03ecbb3e0e0340a0308a22b96c1d3aab4eab38237111b608fd1c479164511d44d10c669a7559c11b888db047e8e23c8b2288ea2688633524914e308253b6601a2ec4914e308253,0xad00f02462c03d07a1687c1c068150711c848104652d83a75569d567046e2232b018d80fc1c079164501305a9a7559c11b888cac063603f0701e4591404c16a9c418b80ce1065603d07e178781a07a168581704814c6727047f4bd3c4d12c4cd30cb51b44d88d170770f82e0e8298a1320951580d9816360,0x63160a311ce08d7046c6238c01b888cac06ea031b01cc3e0e028098378b64e48d724656031b01f8340e828098348b18300ac5947c2f0f0350c8308a53c3c0d4320c22954c0b66059580c6c062c0bd07a96a7c1c0681ca4c122591a6458183e866aa19a9580e02863603d07c1c068140611305115d2606601,0x888cac06ea031b01f8380a0260de2d946236311ce08d7047180371119580dd4063603f0501306f16d0689c91ae48cac063603f0701a0741404c1a4589724656031b01f8380d03a0a0260d22c546239c11ae08d8c47180371119580dd4063603987c1c0501306f16c9c91ae48cac063603f0681d050130691,0xa19580c6c07e0d03a0a0260d22b60b02c185138235c11b888db047e8e2348a23a8d026886220d2235215807d0e1543852b018d80da1f0701a0741404c1a4451651a086a42b00fa1c2a870a56031b01b43e0e0340e8280983488a2ca141388b5c459582fe97a789a27a9624895aa311b188e7046b8238c01b,0x80fc1404c1bc5b41a27286b9432b018d80fc1c0681d0501306915a5ca19580c6c07e0e0340e828098348ad4988e7046b8235311a600dc446560375018d80e21f0701404c1bc5b27286b9432b018d80fc1a0741404c1a456c5624c4738235c11a988d3006e2232b01ba80c6c0710f8380a0260de2d939435c,0x409a218883488d485601f438550e14ac063603687c1c0681d050130691145746821a90ac03e870aa1c29580c6c06d0f8380d03a0a0260d2228ae8504e22d7116560bfa5e9e26896a5892258a4c46a6239c11ae08d3006e2232b01ba80c6c07e0e028098378b64988d4c4738235c11a600dc446560375018d,0xc8220ac31a30138235c11b888db047e8f22c8a23a89a218d18507e2f8f2348d63b0ac2c8ce328c42a0d648d2332272b45b300c6d162c03e07a1687c1c0709426c9604e920654aa3394e7c972749c47294a4c9a20a09c45ae22cac17f4bd3c4d13d4b52c4cd244b56944e08d7046e2236c11fa388d2288ea3,0x3c401e82a0f0380a0300d0320882b0c2ac43800f1007a0a838ca3380a0300d0320882b0c28444e08d7046e2236c11fa3c8b2288ea26886346340e003c401e82a0f53c0ed2b4e0340c8220ac309503488a1da0691143b800f1007a0a83c0e0280c0340c8220ac31ab00e003c401e82a0e328ce0280c0340,0x47444e08d7046e2232b018d80fc1e4591404c16b0689c41ae20ce1065603d07e178781a07a168581984814c6927046b823fa5e9e268962669865a8da26c4798a63e0b83a0a1320954e08d7046e2236c11fa388f22c8a23a89a218d23800f1007a0a83d4f03b4ad380d0320882b0c6540d22307681a4460ee,0xae02dc117888bc2729405d9964598d580e809c11ae08dc44656031b01f83c8b2280982d62d0e003c401f03a0a8388a2380a0300d0320882b0c63800f1007c0e82a0e2288e0300d0320882b0c68444e02d7016e20b0165e13c4b13a4a124499294c6652ba94aece02d7016e08bc445e1394a02eccb22cc2ac,0x4e08d7046e2232b018d80fc1c079164501305b1c0078803e0741507114470140601a064110561847001e200f81d0541c4511c0601a064110561851809c05ae02dc416034bc278962749424893252984ca575295d9c05] = true := by decide +kernel
def p0_20 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,10),(6,14),(10,15),(13,3)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(10,9),(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 22 13 p0_20 [0xa0390983488a2b5360b6c45e9344b52cccd244a72c5850d8a3b811d608dc446d823ec5b1c469144751a04d10c4418c1b11ec2b0f2368e2358ea288e62688830562a370518d80ec1c0741407213069114589c1463603b0701d0501c84c1a4451629b05b622f49a27a966669225395ab28b055d13cccd30cb5,0x700f91d46d1c46b14473134609c10636230e01f23a8da388d6288e6268c14d80db107a0d03d0b42c8cc240a63151113623b2509904a9b1477023ac11b888db0475896388d2288ea3409a218883183623d8561e46d1c4751ac511cc4d13060ac586e0c31b01d8380e8280e4260d2228ad3830c6c0760e03a0,0x1e85a1d07b96e641845325c2980668034e01e2c8c5807c0b03a0d03c8b23a8a8240bd1a00d38078b231601f02c0e8340f22c8ea2a0902f44e136033841b620f41a07a168591984814c628e106d883d0681e85a164661205318aac41b620ee00758037101b600f01a0501d069130421146526546e0831b118,0xb43a0c8308a65a41c20d3807c0b0320e8340f42d0cc240b92700f8160641d0681e85a19848172ac01b880fc170701a07816074140611204c148451ac9c419c20d3807c0b0320e8340f42d0cc240b949c0f1807d0b43a0f12c4c8308a54b8558adac57270bc605b032f294a749ce539925d24e078c03d856,0x49c0f1807c0b03d0b43a0c8308a649c0f1807c0b03d] = true := by decide +kernel
def p0_21 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,10),(6,14),(10,15),(13,5)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(10,9),(10,14),(13,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 22 14 p0_21 [0xf72dcc8308a64b84e30008ca7ca30008ca7c600088ca79a00d98078b231601f0340f22c8ea2c0902f528c002329f180022329e68036601e2c8c5807c0d03c8b23a8b0240bd1385820e91e86b1d85619c651885418aa47a1ac76158671946215062ab04788e52949a304101360b6c45d13d4b52cccd244b5,0xcff8781a07a16866160541205ca518004673e300044673eb006e203f0701e0581d05018448130521146b2718002233e518002233e7107f0f0340f42d0cc2c0a8240b94e30008ce7ca30008ce7f8350f12c4c8308a54b81cad800227d58adac57fcbf3e4cb39ca7324ba4e300044e7ca300044e7ec2b0f835,0xb9906114a970270ac11b888db04788f22c8a23a89a218c13888db04788f22c8a23a89a218c14e30008ca7ca30008ca7c600088ca7b300c5807e0b83c0d03c8b23a8b0240be4e30008ca7ca30008ca7c032f89627c9aa791646496a5f11e2718002233e518002233fe1e0681e85a198581504817294600088,0x1b300f16462c03e0681e4591d4581205ebb8656e1965115d041d820dc1078883c476158721886a19846150632b40668036601e2c8c5807c0f22c8ea2c0902f64f1dc32b70cb288ae820ec106e083c441e23b0ac390c4350cc230a83295a033401b300f16462c03e079164751604817b178f05c1d06a1ee5,0xb8887ad019a00d98078b231601f0340f22c8ea2c0902f9690e2038065f92e4e9354f62d8c92d4cd24c3032fc972749967394e64972a651b328d980788231601f0360e0340f62d8ee2c090339caa6d820dc107d4b5384ec2b0e4310d43308c2a0c68cc5680cd006cc03c5918b00f81a079164751604817a34,0x1d06a1e2589906114a970ad01b680f81f05c1d06a1906114cad01b680f81f05c1d06a1906114cb48ac51b880ff17c791a47b16c6716455124669c407f8be3c8d23d8b6338b22a892335c0f82e0e8350c8308a654a0b888769417110f5a033401b300f16462c03e0681e4591d4581205f3122a505c443b4a0,0x340f42d0cc2c0a8240b93c3c0d03d0b4330b02a0902e558037101f8380f02c0e8280c2240982908a349381480c1d486594a56c106e083c441e23d0ec2b0e4310d43308c2a0c69504e0520287521965295b041b820f110788f43b0ac390c4350cc230a832a3413883f85e1e0681e85a1985815048172f05c,0x340a0390c2260a22baac03603f05c1e85a1e06c1c068140721845115cb60e0581f05c1d06a1906114ac4866058d80c5817e0b83d0b43c0d8380d039098244ae0d80fc1707a168781b0701a0501c861130511655581b01f82e0f42d0f0360e0340a0390c2288b262c702c0f82e0e8350c8308a55a47c2f0f,0x1c0b03e0b83a0d4320c2298cc0b1b018b02fc1707a168781b0701a072130489641b01f82e0f42d0f0360e] = true := by decide +kernel
def p0_22 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,10),(6,14),(10,15)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(10,9),(10,14),(13,3),(13,5)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 22 15 p0_22 [0x82a0d8320a55500da8074c036601c600d7006ea03c4118b00ec1c0681d058120651a4a301b180e5c078b03a681e82a0d8320a57245348d9a46e3231b01d8380d03a0a039098348b13348dc6463603b0701a0741407213069162158b287111b608c6c0760e03c8b2280982d4d8231b01d8380f22c8a0260b5,0x74c036601ad00f10462c03e06c1c0681ec74160541206729806cc033401ad00f1a462c03e0681e474160541205e89c3a1d0541a86c1e46418452b9226c16d88bd2549a27a9666692256a7106b8838c01ae00fc17074150681905813048174a301b180e5c078b03a681e82a0d8320a53180e5c078b03a681e,0x340e8280e4260d22b42c185138835c41f03a0a8340f4320b028898240ba4e08d70474c0366019a00d68078b231601f0340f23a0b02a0902f84e1d0e82a0d4360f2320c2295a0a8350d83c8c8308a5730aacc2ad600dc407e0d03c0e03a0a030890260a4228d24e20f81d0541a07a190581444c1205c99a4,0x5c01d8260e82a0d0320b02e0902e926035301cb80f16075503d0541b06414a5301cb80f16075503d0541b06414a9a01ad00e9806cc034c01ae00dd40788231601d8380d03a0b0240ca34926035301cb80f16075503d0541b06414ae48a6a1b350dc6863603b0701a074140721306915a66a1b8d0c6c0760e,0x1559855ac01b880fc1a07016074140611204c148451a49c41f03a0a8340c82d0b0288b8240b93348e9806cc036a01e208c5807c0d8380d03a0b62c0a8240ce5300d980668036a01e348c5807c0d03a0b22c0a8240bd138743a0a8350f2360c8308a57244d82db117a4a9344b52cccd244b14e20d71069803,0x52a5c29806cc033401e2c8c5807a0d03c8b23a8a8248902f4cc033401e2c8c5807a0d03c8b23a8a8248902f44e13623b2509904aa7106b883e074150681905a16051170481749c11ae08e9806cc033401b500f16462c03e0681d059160541205f09c3a1d0541a8791b06418452b41506a1e46c1906114ae6,0x65232d8197c4e92a4d53c8b2324e32f48f138839074150681e85a1985112848172e4741506a1e2589906114a970ab11b588eb146e2039475154691ec5b19c5012c491acab15b58ad81972ce92a4d039ca7324b93328e9806cc03c4118b00f41b0701a07b16c77150721206b36158791d0541a87b96e64184,0x168661444a1205ca70474c0366018b00fc1d0681e4591d4541244817cb901d300d9807c803c4118b00f41c0681c4541c8481946714315b901f200d9c062e0380518d80fc1d0701a0501704c104592e62711724e92a4d13d4b5334a3254912f4cf14c236611d400da00723231611fa3a8e2348e42a892220d,0xd02a0e239090208d65b0702c0f23a0a8350c8308a56245302d981636031605f82e0e8360e0340e4260912b94c0366018b00fc170741b0701a0541c4721046b55619806d403c0918b00fc170741b0701a0541c472120411acc58e0581e4741506a1906114ab489074150681e85a1985112848172d0541a07a,0x38160791d0541a8641845329816cc0b1b018b02fc170741b0701a07213048964a601b300c5807e0b83a0d8380d02a0e23908235aac0cc035a01e048c5807e0b83a0d8380] = true := by decide +kernel
def p0_23 : AtlasEntry := (17, e0 ++ [(8,11),(8,12),(7,13),(6,13),(6,14),(14,15),(14,16),(5,11)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 22 9 p0_23 [0x5c1c0501dc741504819c6926606e22bee5b9a0781606a19066152a58aa01b500d980788a31601d83e0b8380a03b8e82a090338d24cc0ec457dcb7340f02c0d4320cc2952b160a37051e0a0ec1f05c1c0501d0721a442198589c1478283b07c17070140741c86910866162b111b888f024780f526491310b5,0x5888dc447d8b6368fa2e8e2288ea398d02188e348d4236611e220c584768fa2e8e2288ec3a8aa248cc359330bb111b888fb16c689e2589aa649526691c689283065744f12c4f33d4a921cad5500da806cc03c4518b00ec1f0] = true := by decide +kernel
def p0_24 : AtlasEntry := (17, e0 ++ [(8,11),(8,12),(7,13),(6,13),(6,14),(14,15),(14,16),(5,12)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(5,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 22 9 p0_24 [0x5c1c0501d0571504819c6926606e22bae4b9a0781606a19066152a609a01ad00d980788a31601d83e0b8380a03a0ae2a090338d24cc0ec4575c97340f02c0d4320cc2952c160c37061e0a0ec1f05c1c0501d0721a442198569c1878283b07c17070140741c8691086615ab111b888f024780b52e491330b5,0x5888dc4475896368fa2e8e2288ea398d02188e348b4236611e220c584768fa2e8e2288ea2b0aa248cc359330bb111b888eb12c689e2589aa649526691c689283065744f12c4f32d4a921cb14d00d6806cc03c4518b00ec1f0] = true := by decide +kernel
def p0_25 : AtlasEntry := (17, e0 ++ [(8,11),(8,12),(7,13),(6,13),(6,14),(14,15),(14,16)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(5,11),(5,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 22 15 p0_25 [0x90260c15880dc4078c8313018180fc170701e0581d0501204c17b078b101b880f190626030301f82e0e03c0b03a0a024098309632b7195e062f8962649ea5a99a4a9225e99e2740765237291c1a0f1a47c0b03d0b4240a8218c55948dca470683c691f02c0f42d0902a0863144d160cb7065f92e4d428495,0x1a86414c9341ce80d3407f0dc3d0b43c0b0350c829969126839d01a680fe1b87a168781606a1905325aa60183cd54c03079b01ba00f050702c3e0581d07c170701404213857312259d16053cd3a2c0a7a815ba00f8160741f05c1c05012242138572d22922c406e203c6418980c0c07e0b8380f02c0e8280,0x897a6789f01d320e8a47c0b03d0b43b0902a0d02b8c55320e8a47c0b03d0b43b0902a0d02b8c52345880dc4078c8313018180fc170701e0581d0501204c184b101b880f190626030301f82e0e03c0b03a0a0240982f4e203c6418980c0c07e0b8380f02c0e828090260bd49a0e74069a03f86e1e85a1e058,0x614ca471ccc0fe1b87a168781606a1906614cb48a471ccc0e8316c18bf86e1e85a1e0581906614ca48b101b880f0107e0b8380f02c0e828090260ac250c15880dc4078083f05c1c0781607414048130561285ec1e2c406e203c041f82e0e03c0b03a0a0240982b094309602b7015a782f8962649ea5a99a4,0x880f010780f02c0e82409821094306501602b7015e08ae49ea5a99a4a9225e99e2c446e223c07a96a4a9225aac406e203c041f82e0e03c0b03a0a0240982b09430962037101e020fc170701e0581d0501204c1584a17a7101e020fc170701e0581d0501204c1584a17aa471ccc0fe1b87a168781606a1906,0x81d0501204c1084a1827101e020f01e0581d0501204c1084a182b111b888f014760e23c8b23a8a22489a2189633960037001e200fc1e07114470140601a061150441a4a4566980f40267201d804ce403d720fa40772033901d03c0b0350c8330a67505888dc44780a3c479164751244d10c4b19b298b101b,0xa0a024098210943064f20f172033901e0c8fe178681e0581e85a1205410c632e4067203b105fc2f0d03c0b0350f12c4c8330a64c45c80ce4078323f85e1a0781607a1685410c630e4073403f85e1a0781606a1b07a1906614ca88b9019c80ec417f0bc340f02c0d4320cc29931111162037101e020f01e05,0x6607b0fc340f02c0d42d0c8330aa4c450cc80987a931d818dc0c782838431d83a0f82e0e0280e4210cc2b943320261ea4c760637031e0a0ec1f05c1c0501c842198592866404c3d498ec0c6e063c141d83e0b8380a039084330ad62c4445888dc4478883c479164751445491264ac406e203c041e03c0b03,0x818f050760f82e0e0280e4210cc2c923320261ea4c760637031e0a0ec1f05c1c0501c84219856b162222c446e223c441e23c8b23a8a22a48932650162037101e020f01e0581d0501204c1084a17ac191ec3f0d03c0b03c8f42d0902a0863198b8aa2e2b3303d87e1a0781606a16864198532a23171545c56,0xa19066154988888b101b880f010780f02c0e82809026084250c160c8f61b8681e0581e47a168481504318cc7c551f159981ec370d03c0b0350b4320cc2995118f8aa3e2b3303d86e1a0781606a16864198552622466404c3d498ec0c6e063c141c218ec1d07c17070140721086615c91990130f5263b031b,0x17f0dc340f02c0d43c4b1320cc2a55113883c191fc370d03c0b03c8f42d0902a0863193303b105fc370d03c0b0350f12c4c8330a54c44cc0e6807d0fc370d03c0b0350d8320cc2998323f86e1a078160791e85a1504318a9981cd00fe1b8681e0581a86c1e864198532a2266073403f86e1a0781606a1b07,0xe00c9c81ee4067203c191ee3b0d03c0b03d0b4240a8218c6580adc057822bd8649ea5a99a4a922609a02c006e003c401f0388a2380c0340c22a08833672162037101e020f01e0581d048130421285ec9e30647f0dc340f02c0f23d0b4240a8218c65620f0647f0dc340f02c0f23d0b4240a8218c64cc0dc4,0x70140601a0611504419cb101b880f010780f02c0e82809026084250c2523334c07a0133900ec0267201ee907d2033901ec340f02c0d4320cc298d01620b7105e022f09e2589d2509224c90a4a99ae98b111b888f110788f22c8ea288a9224c95880dc4078083d8701e0581d0501204c1084a184b0064e40e,0x172033901e0c8ee138681e0581e85a1504318c3901cd00ee138681e0581a86c1e864198532a22e4067203b105dc270d03c0b0350c8330a64c4444580adc057822b927a96a6692a48982680b101b880f010780f02c0e82809026084250bd3880f010780f02c0e82809026084250bd5800dc0078803e071144,0x80dc4078083c078160741404813042128612c006e003c401da268f0388a2380a0300d0308a8220d65882dc417808bc27896274942489324292a6b3aa2c406e203c041e03c0b03a09026084250c19405c80ce4078323b84e1a0781607a168481504318cb9019c80ec417709c340f02c0d43c4b1320cc29931,0x58] = true := by decide +kernel
def p0_26 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,2)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 22 12 p0_26 [0xc6716462ac646e323c591f22c8f42d0c2304f015a236d11d880dc40706a39991e0c8c3447a8e0280d63d8b632960837041a608f1107c8ca3c0b03d8b63388c314e0834c11e220f9194781607b16c6711862a9996cccba0d5b06aec196e0cb8345eb30430162237111e729cb55068d834762cb7165e128495,0x1b880f19061a03c0501e0581d0721085619c590b035b81af294a659ce53992628a22c646e3238341e2c8f41e4591e85a184609c6470683c591e83c8b23d0b4308c15680db4076803b101b880f190780a03c0b03a0e4210ac32960837041e220d0307c8f02c0f62d8ce2c8c53820f11068183e4781607b16,0x3e2589c2509e65998a788a44400960f6c4400960fb401d880dc4078c830d01e0280f02c0e8390842b0ca5222004b07b622004b07da00ec406e203c6418680f014078160741c842158672911002583db11002583ed00762037101e320c340780a03c0b03a0e4210ac3267214888012c1ed888012c1f6803b1,0xad01b680ed00762037101e320c340780a0340f02c0e8390842b0ca5682db417632b7195c1a2f1657a4f32ccf52d4c3328b2160837041e220f9164651e0581ec5b19c629c1078883e459194781607b16c6718ab051b828f1147f0bc388f22c8f42d0e6308a02a0d2588adc457888] = true := by decide +kernel
def p0_27 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,3)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 22 19 p0_27 [0xc657a0f32ccf5320a54945820dc10782a3e25898264982b80b001b800e66478323d8561947a1686b1ec5b18850194ae01d8c8dc64701833841e260f91647a1686114c62ac646e32380c19c20f1307c8b23d0b4308a63154ccb6665d832dc19788a230540636031d898dc4c784a125430160ab7055f32ccb5,0x34e01e328f0140681e4751cc4810c652a6078c036981c9c0f41e4591d46414ac601b4c0e4e07a0f22c8ea320a554c0da606e32bd0799667a99054a8a2b046d823ae01d300db8069c03c651e0280d03c8ea39890218ca54c0f1806d3039381e83c8b23a8c82a58c036981c9c0f41e4591d464152a981b4c0e,0x6e01d8c8dc64636233841e83c8b23d0c2298c949c0ea60748636431e300e84c6d303f05c1d06414cae11d308db8469c23c641e2288d23c0e839092210cd5308db8469c23c641e2288d23c0e839092210cd54c2da617632371919c20f49e4591e8649846492421b17d0e1284b425538235c11d700e9806dc0,0x7c0b03a0e0280e435484284ad60a0fe1e0581d070140721644310849164c32550c95a681c9c0ea6078c036981f42d0e8320aa4b0588adc457802b1305e92a4e13c4b1304d1324893162b160237011e048f6158691e85a1cc581c46110451118633162b806dc03b191b8c8c6c467083d0791647a18453192,0x3039381e83c8b22a8c82a58c036981c9c0f41e45915464152a981b4c0ec657a0f32ccb5320a54945820dc10782a3e25898264982c80b011b808f0407b0ac348f42d0e2308822888c319620b7105e0a0f8160741c0501c85910849164b011b808f0596260be6599d671946739a24398c360c88b005b802f05,0xf49e459168649846492411b17d0e1284b425538235c11d700e9806dc034e01e328f014068164751cc4810c652a6078c036981c9c0f41e4591546414ac601b4c0e4e07a0f22c8aa320a554c0da606e32bd0799665a99054a8a2b046d823ae01d300db8069c03c651e0280d02c8ea39890218ca54c0f1806d,0x6110451118632d82b806dc03b191b8c8c6c467083d0791645a184531926e01d8c8dc64636233841e83c8b22d0c2298c949c0ea60748636431e300da606c263f05c1d06414cae11d308db8469c23c641e2288d22c0e839092210cd5308db8469c23c641e2288d22c0e839092210cd54c2da617632371919c2,0x5cb011b808f0596260be6599d671946739a24398c358b88b005b802f0507c0b03a0e0280e435484284b160a0fe1e0581d07014072164431084915cc32550c95aa81c9c0ea6078c036981f42d0e8320aa4ac588adc457802b1305e92a4e13c4b1304d1324893162c160237011e048f6158691e85a1cc481c4,0x20a95143608eb806dc03a601a700f194780a0340f22c8ea39890218ce34c0f18072703d0791647515464152a981b4c0ec657a0f32ccf52d4c829525160837041e0a8f11447310c609c10782a3c4511cc43182b011b808f0407b0ac348f42d0e2308822888c319620b7105e0a0f8160741c0501c859108491,0x5a98653962c28ac51b628ee04762237111e328db1c4511a4751cc6810c4419c7051e0a0fd17470140741c86910845162ae05b702ec656e32bc141f32ccf530ca72b5650b823ae01b700e98069c03c651e0280d03c8b23a8e624086338d303c601c9c0f41e4591d45519052aa606d3037195e83ccb33d4b53,0x3237191e83c8b23d0b4308a63351315c236e11d308d38478c83c4511a478160741c849108692a616d30bb191b8c8ce107a4f22c8f42d0c9308cd24c742d0e1284955628db1477023b111b888f194658e2288d23a8e634086220ce3830f0507e8ba380a03a0e434884228ad5702db817632b7195e0a0f9966,0xec656e32bc641e93ccb33d4b53a0c3348b4158836c41d82adc157d4f32cce830cd21d05272ec6178c83ea5a9c0501ca52956690282b806dc03b191b8c8ce107a0f22c8f42d0c2298cd3700ec646e3233841e83c8b23d0b4308a633558836c41dc00ec406e203c641e0280d03a0e434884228d25700db8076,0x2b106d883b801d880dc4078c83c0501a078160741c8421a4ae05b702] = true := by decide +kernel
def p0_28 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,4)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2),(13,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 22 16 p0_28 [0xcbc0780a0340f4390f0210ad62c5380d9c072e039b01cca0d3c065e03c0501a07a1c8781085929b16cd8ba655cd02fd9e6599f26195a358a0c1b060e1b072583a601a160c580780a02c090304c18386c1c960e980685831601e0280b0240c15258d92c7436361b1c82a5496364b1d0d8d86c720a5524694,0xc363a86414aa701b380e5c0736039941a780cbc0780a0340f4390f0210b25380d9c072e039b01cca0d3c065e03c0501a07a1c8781085699c072e039b01cca0d3c065e03c0501a07a1c87810856a99994043b33328087ac01ce00d7006d803e0581c050180681d064170441a4a701b380e5c0736039941a78,0xe6407c0b0380d8280c0340e8320b8220d25320d990732834f019780f615870140681e8721e04215ac58a641b320e65069e032f01ec2b0e0280d03d0e43c0842c94cab6655cd02fd976799667c986568d6292c6c963a1b1b0d8ea19054992c7436361b1d4320a95258d92c7436361b1d4320a53258e86c6,0x83c8b23d0b4308a8298c15882e00c784a1350f12c4c829530162237111e0280f22c8b55432da1973303c2509a84aa9906cc839941a780cbc07b0ac380a0340f4390f0210b25320d990732834f019780f615870140681e8721e04215a6641cca0d3c065e03d8561c0501a07a1c87810856ab006d8039c01ae,0x22c8f42d0c22a0a6304e20b8031e1284d43c4b1320a95404e00f11062c23d8561e4751c4511c8551806318ca701b380ea117600b1701f0350e8380a0340b0390c92108c2b97114c03a0c1b060f104681831601e8380a0388a830890325418360c1e208d03062c03d070140711506112064a710743233c41e,0xc8f42d0c22a0a63047883d0791647a1686115053182ac01e220d06462c23d8561e4751c4511c855180632ac06d603a845b802c6c07c0d43a0e0280d02c0e432484230ae5c45300e8306c183c411a060c5807a0e0280e22a0c2240c95060d8307882340c18b00f41c0501c45418448192ac41d0c8cf107a0f,0xd0320aa220d23422ec016e00b4f01f02c0e8380a0340e432484230b16445e00e64074223c011e82a0e03c0b0360a0300d0320aa220d25422ec016e00b4f01f02c0e8380a0340e432484230ad5c45800dc0069e23e4591947a168691ec5b19c491006924f1794a539ca7324aa300c514450c8cf107a0f22,0xb780d3c078283e0581d070140681c842118572a606d3038031f42d0f12c4d4364c82a94b153036981cc82e00c7d0b43c4b1350c82992b15e036f01c9e2ec156e0abea5a9e659986570d6311062c23e4591d471144721546018a1611f22c8ea388a2390aa300c55e00e64074223c011e82a0e03c0b0360a03,0xaf01] = true := by decide +kernel
def p0_29 : AtlasEntry := (16, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,5)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2),(13,3),(13,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 22 18 p0_29 [0x2fea4aba92b60c3c601b1c0fc1a864144532981e6104a76c0035a18925dc6104a76c0035a18925fd49575256c1478c036381f8350c8288aa4b0582adc157ecbb3e4f32ccc32b46b160837041f42d0d63b0ac328c42a0c53820fa1686b1d8561946215062b110788a2394a530410162237111f32ccf52d4b5,0x62c4e3000d0b7ca3000d0b7f83c4b1350c8344a54e3000d0b7ca3000d0b7b600e8247e0e83c0b0380a0300d032098220d214ed80068784ad800687d412fe1787a1e070140681c84215aa4895829db000d0f095b000d0fc141fc2f0f43c0e0280d0390842c8f308253b6001ad0c512ee308253b6001ad0c51,0x24bfa86aea1ad340fc1a86414455271800685be51800685be3000d0b4bd98062c03e070140681607110468d161c6104a76c0034316925fd455751569a07e0d4320a22a853b6001a1e12b6001a1ff0bc3d0f0380a0340e4210b146001a1697fa84aea12b500d980781231601f0380a0340b038890208d2530,0x390842c938c003431f28c003431fe0f12c4d4320a22a853b6001a1e12b6001a1f8283cc7e1787a1e070140681c842165550a607184129db000d885a497f5255d4959381e300fc1a864144550d80a76c00343c256c00343f0507f0bc3d0f0380a0340e4210ad3cc2094ed800685d124bb8c2094ed800685d1,0xea12b500d980781231601f0380a0340b038890208d24b062c4e3000d0b7ca3000d0b7f83c4b1350c8344a94e3000d0b7ca3000d0b7ae00e8247e0e83c0b0380a0300d032098220d214ed80068784ad800687d412fe1787a1e070140681c84215a950a5829db000d0f095b000d0fc141fc2f0f43c0e0280d0,0x40e4210ad3cc2094ed800685d144bb8c2094ed800685d144bfa86aea1ad340fc1a86414453271800685be51800685be3000d0b53d98062c03e070140681607110468d161c6104a76c0034316a25fd455751569a07e0d4320a229853b6001a1e12b6001a1ff0bc3d0f0380a0340e4210b146001a16a7fa84a,0x5ac5829db000d0f095b000d0fc141fc2f0f43c0e0280d0390842c938c003431f28c003431fe0f12c4d4320a229853b6001a1e12b6001a1f8283cc7e1787a1e070140681c8421655489607184129db000d885a897f5255d4959381e300fc1a864144530d80a76c00343c256c00343f0507f0bc3d0f0380a03,0x4ed80068784ad800687fc2f0f43c0e0280d0390842c8e308253b6001a16c512fea2aba8ab35039681f8350c8288a65304e3000d0c7ca3000d0c7d80ad40c7e0f12c4d42992c138c00342df28c00342df60237011f93c0b0354b5300d0220d125014ed80068784ad800687e0a0fe1787a1e070140681c8421,0x501a072108590a76c00343c256c00343f0507f0bc3d0f0380a0340e4210b24b0582adc157ecbb3e4f32ccc32c86c053b6001a1e12b6001a1f8283f85e1e8781c0501a072108568256c00343f0507f0bc3d0f0380a0340e4210ad4e3000d0b7ca3000d0b7d808dc047e0e83c0b0380a0300d032098220d21,0x8fb16c7715c7318c6b19c47154675262c106e083c441f42d0ec2b0e4310d43308c2a0c93820f1107d0b43b0ac390c4350cc230a8325622b7115e222f194679966759ce4395062b622c446e223c441e2288f22c8ea39886304e223c441e2288f22c8ea3988630453b6001a1e12b6001a1f8283f85e1e8781c,0x340e434884268b24b0582adc157ecdb3e4b93a4f32ccc32b46b18c83b151b8a8f050614a3f86e1e85a1e070140681c849108590562c106e083c441f42d0ec2b0e4310d43308c2a0c95820dc1078883e85a1d8561c8621a8661185418b288b051b828f1147d8b63b8ae398c6358ce238aa33960a37051e22,0xa169615c101e0280d83a0c8220802a0ce7c370f42d0f0380a0340e430884288b1212e22087c0b1502c5aea16da85a6857040780a0360e832088200a83394c18b12b1ca03b051b828f0507f0dc3d0b43c0e0280d0390d22108a2c8ab18283f86e1e85a1e070140681c8691084d164c141fc370f42d0f0380a,0x83a0c8220802a0ce7c370f42d0f0380a0340e430884288b120ae22087c0b1502c5b6a16ba85a6857040780a0360e832088200a83392c18b14b18283f86e1e85a1e070140681c86110851164b055fb36cf92e4e93ccb330cb21b060a0fe1b87a168781c0501a07210856a85c44043a12e22087c0b1502c5ae,0x2e22021d05711043f258ac962d350b490ae080f01406c1d064110401506725830507f0dc3d0b43c0e0280d0390842b58b18283f86e1e85a1e070140681c861108511647055fb36cf92e4e93ccb330cb21b060a0fe1b87a168781c0501a07210856a86c44043a13622087c0b1502c5aea169615c101e0280d,0x2bc445e328cf32cceb39c872a0c96c85820dc1078883e85a1d8561c8621a8661185418a7041e220fa16876158721886a1984615062b0507f0dc3d0b43c0e0280d0390842b98283f86e1e85a1e070140681c8689084c96491b11010e82d88821f92c564b169a85a4857040780a0360e832088200a83394c12,0x5820dc1078883e85a1d8561c8621a86611854194b051b828f1147d8b63b8ae398c6358ce238aa35960a37051e228fb16c7715c7318c6b19c471546b4ea2c456e2] = true := by decide +kernel
def p0_30 : AtlasEntry := (18, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,16),(13,17),(5,9)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2),(13,3),(13,4),(13,5)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 22 8 p0_30 [0xd80f4150681e85a1e064198581205f2ac06d603a701ab80d6c07a0a8340f42d0f0320cc2c0902e5ee156036b01d380d5c06b603d0541a07a16878190661604817c270a601b300ea046d0231601e0280d0350a839090210c93300ea046d0231601e0280d0350a839090210c9682a0f22c8d43a8aa320a9524,0x6e19066128581205f2b106d8835701f03a0a8340f42d0dc320cc250b0240b97b85620db106ae03e074150681e85a1b8641984a1604817c270d0541e4591a8751546415250791646a1d45519054b4150799667a96a6414aab01b580e9c06ae035b01e82a0d03d0b43c0c8330b0240ba5580dac074e035701a,0xac41b620d5c07c0e82a0d03d0b4370c8330942c0902e958836c41ab80f81d0541a07a168] = true := by decide +kernel
def p0_31 : AtlasEntry := (18, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,16),(13,17),(5,10)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2),(13,3),(13,4),(13,5),(5,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 22 8 p0_31 [0xb80f4150681e85a19078198581205f29c06ce03ab01ad80d5c07a0a8340f42d0c83c0cc2c0902e5ee14e036701d580d6c06ae03d0541a07a168641e0661604817c270a601b300ea046d0231601e0280d0350a839090210c93300ea046d0231601e0280d0350a839090210c9682a0f22c8d43a8aa320a54a8,0x641b866128581205f27106b8835b01f03a0a8340f42d0c8370cc250b0240b97b84e20d7106b603e074150681e85a1906e1984a1604817c270d0541e4591a8751546414a50791646a1d45519052b4150799667a96a64152a701b380eac06b6035701e82a0d03d0b4320f0330b0240ba5380d9c0756035b01a,0x9c41ae20d6c07c0e82a0d03d0b4320dc330942c0902e938835c41ad80f81d0541a07a168] = true := by decide +kernel
def p0_32 : AtlasEntry := (18, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,16),(13,17),(5,11)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2),(13,3),(13,4),(13,5),(5,9),(5,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_32 : verifyLeaf 22 12 p0_32 [0x60a0fc1707a1687816059140601a06410444194e22558895a981b4c0e6606d503d0541a86c190552642c106e083c441ec2b0f02c0e0390d2300c22208c314e083c441ec2b0f02c0e0390d2300c22208c31560837041e0a2f61ea7896272142609924411260ac146e0a3c141e0280d03a0e434884228b1830,0x60a0ec1307a1687816059140601a06410444194e225588959981acc0ea606d503d0541a86c190552642c106e083c441ec2b0f02c0e0390d2300c22208c304e083c441ec2b0f02c0e0390d2300c22208c30560837041e0a2f616a7896272142609924411262ac146e0a3c141e0280d03a0e434884228b18b0,0x214ca4485820dc1066003c441ec2b0f02c0e0300e8220a8315608370419800f1107b0ac3c0b0380c03a0882a0c18c05820dc1066003c441ec2b0f02c0e0300e8220a8319462b6315d88adc457930bc2509ea4a982780158b051b828f050780a0340e8390d22108a2c4e0a3c141e0280d03a0e434884228b1,0x38d2588afb96e74150719466a19052a562c106e0833001e220f61587816070180741105418cb041b820cc0078883d8561e0581c0601d044150609c1066003c441ec2b0f02c0e0300e8220a83053483b241b920dc0078c83f06c1305c1e05814060190741106529a56cd2bb195b8caf051734dd384a1344e5,0x618d0a06a11d308d984788831611e2288d23b0ea2a8c4248cc35962237111f62d8e92a4e2288d5324e6340883449418283d2549e6599ea6195aaa01b500e9806cc03c4518b00f0140681dc7415063120671a47115f72dce82a0e328cd4320a952c5500da8074c036601e228c580780a0340ee3a0a8318903,0xb111b888fb16c71144691d4731a043110692c106e083c441ec2b0a83c0b0380e4308c034888230c28d05820dc1078883d85615078160701c861180691104] = true := by decide +kernel
def p0_33 : AtlasEntry := (18, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,16),(13,17),(5,12)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2),(13,3),(13,4),(13,5),(5,9),(5,10),(5,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_33 : verifyLeaf 22 12 p0_33 [0x60c0fc1707a1687816059140601a06410444194e62559895a981b4c0e6606cd03d0541a86c190552642c106e083c441ec2b0f02c0e0390d2300c22608c314e083c441ec2b0f02c0e0390d2300c22608c31560837041e0c2f61ea7896272142609924c11260ac186e0c3c141e0280d03a0e434884228ad82c,0x60c0ec1307a1687816059140601a06410444194e625598959981acc0ea606cd03d0541a86c190552642c106e083c441ec2b0f02c0e0390d2300c22608c304e083c441ec2b0f02c0e0390d2300c22608c30560837041e0c2f616a7896272142609924c11262ac186e0c3c141e0280d03a0e434884228ad8ac,0x214ca4485820dc1066003c441ec2b0f02c0e0300f8260b8315608370419800f1107b0ac3c0b0380c03e0982e0c18c05820dc1066003c441ec2b0f02c0e0300f8260b8319262b5315d88adc457950bc2509fa4e982780160b061b830f050780a0340e8390d22108a2b4e0c3c141e0280d03a0e434884228ad,0x38d2588aeb92e74150719466a19052a582c106e0833001e220f615878160701807c1305c18cb041b820cc0078883d8561e0581c0601f04c170609c1066003c441ec2b0f02c0e0300f8260b83053503b281b940dc0078d03f06c1305c1e05814060190741106529a96cd4bb1a5b8d2f051734dd384a1344e5,0x618d0a05a11d308d984788831611e2288d23a8ac2a8c4248cc35962237111d6258e92a4e2288d5324e6340883449418283d2549e65996a619629a01ad00e9806cc03c4518b00f0140681d05715063120671a47115d725ce82a0e328cd4320a95304d00d68074c036601e228c580780a0340e82b8a8318903,0xb111b888eb12c71144691d4731a043110692c106e083c441ec2b0b83c0b0380e4308c034898230c28d05820dc1078883d85617078160701c861180691304] = true := by decide +kernel
def p0_34 : AtlasEntry := (19, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,16),(13,17),(5,18),(9,10)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2),(13,3),(13,4),(13,5),(5,9),(5,10),(5,11),(5,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_34 : verifyLeaf 22 10 p0_34 [0x18680f41c07816050180681904419c9701cd80fc1b0791645c13061114649e4293502843b26a05087b001cc08db00740a33001e03c0b0280c0320a8220ce52e2e9b17138b4ac592e2f595679164669ba6486429816cc0b8151e8380a0340e4210a22c58a14c0b6605d40ac5817a0e0280d039091210ad5a4,0x601d408c5807a0e0280d02a0c234890318d24b80e6c0782838151e8380a0340e4210a22c92e039b01e0a0e0547a0e0280d039084288b28305300d980750238155e9384a1344e530c8528cd1450693a0a8384a1350a94b80e6c064e03f06c1d0541e4591704c18445194a6940a10ecd281421e6046d803a05,0x3c0b0280c0340c8220ce4d80e5c0760f83c8b2260b83088a324f2149a81421d93502843d800e6046d803a0519800f01e058140601905411067297174d8b8ac5a4e2c9717acab3c8b2374cd3243214c0b6605c0b0f41c0501a0721085115ab50a605b302da0562c0bd070140681c84890858b12268074c036,0x1c0501a05418469120631a49701cd80f050702c3d070140681c8421445725c073603c141c0b0f41c0501a0721085115d058a601b300da04700cb8165a832f49c2509a27290a68a28349d0541c2509a854a6c072e032701d83e0e82a0f22c8982e0c2228ca534a0508766940a10f30236c01d028c3407a0e0,0xc036601d408c5807a0e0280d02a0c234890318ce4d80e5c0782838151e8380a0340e4210a22c936039701e0a0e0547a0e0280d039084288b28305300d980750238155e9384a1344e530c8528ccd44c5302d9817502b1605e8380a0340e4244842b56a1a4e82a0e1284d4320a55500e9806cc0368118b00f4,0x308cd14c693a0a8384a1350c82a55403a601b300da0462c03d07014068150611a44818c6726c072e03c141c0b0f41c0501a0721085115c9b01cb80f050702c3d070140681c8421445741629806cc036811c032e0596a0cbd270942689ca4299a898a605b302da0562c0bd070140681c84890858b14268074,0x14c036601d408da0462c03d07014068150611a44819cba01d300d9807502368118b00f41c0501a05418469120631a4a601b300ea046d0231601e9384a1344e5348903351316803a601b300ea046d0231601e8380a0340e62a0c23b0903492ce92a4d039ca7324a8] = true := by decide +kernel
def p0_35 : AtlasEntry := (19, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,16),(13,17),(5,18),(9,11)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2),(13,3),(13,4),(13,5),(5,9),(5,10),(5,11),(5,12),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_35 : verifyLeaf 22 10 p0_35 [0x611044518d060c274150789626a1545451660075003e8701e05815454140601a044188421186955429816cc0b9a058b02f59d2709426895271986489066951429829806cc036a01e048c5807a0e0280d02a0e230890208cd3300da80781231601e8380a0340a8388c2240823358b184e82a0f12c4d4320a5,0x681c842144591c6104a76c1885ce8025fa2a5d04d56607a0a8350c82aa0c130030675e03acab3c0b0394d10505300d98062c03d07014068150711844119b358a701b380f41c0501a072108511645c01d820fd174701d0781606c1c865180441844111461458170076083f45d1c0741e0581b07219460110,0x851162c98498a605b302f05062c0bd070140681c84890856a60075003b011e03c8b23c0b0280c0340c4210d25828f18074d23d0541a864154b051e300e9a4784e82a0d4320aa7a85828f18074d23c2741506a190553942c15780e92a4f32cca030cd11d056802256879133a00687d380eda4734a3d07014,0x146b30a9542a5718074d23cc741506a190550ea29806cc031601e8380a0340a8388c2208cd64c4d08e9846cc23a8018b08f51c4511a45518068124621acd074952701406a9507114666a84c7b8e82a0d4320aa5098f71c2741506a190553d4284c7b8e13a0a8350c82a9ca14c2b6615c328f41c0501a0721,0x14c0366018b00f41c0501a0541c4611204119c9801d400ec046e023c079164781605018068188421] = true := by decide +kernel
def p0_36 : AtlasEntry := (19, e0 ++ [(8,11),(8,12),(7,13),(6,14),(6,15),(13,16),(13,17),(5,18)], x0 ++ [(8,7),(7,6),(7,9),(7,10),(6,9),(6,10),(6,13),(13,2),(13,3),(13,4),(13,5),(5,9),(5,10),(5,11),(5,12),(9,10),(9,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_36 : verifyLeaf 22 16 p0_36 [0x44518d058c274150789626a154545166006d003e8701e05815454140601a044188421186955429816cc0baa058b02f59d2709426895271986489066951429629806cc035a01e048c5807a0e0280d02a0e230890208cd3300d680781231601e8380a0340a8388c2240823356c184e82a0f12c4d4320a5624,0x1c842144571c6104a76c16864e8025fa2a5d04d56607a0a8350c82aa0b130030675e03acab3c0b0294d10505300d98062c03d07014068150711844119b360a701b380f41c0501a0721085115c5c01d820fd174701f078160641c8651804c1844111461456170076083f45d1c07c1e0581907219460130611,0x115ab98498a605b302f05062c0bd070140681c84890858a6006d003b011e03c8b23c0b0280c0340c4210d25828f1806cd23d0541a864154b051e300d9a4784e82a0d4320aa7a85828f1806cd23c2741506a190553942c15780e92a4f32cca030cd11d056802258879133a00687d380eda8734c3d07014068,0xb30a9542a571806cd23cc741506a190550ea29806cc031601e8380a0340a8388c2208cd5cc5508e9846cc2368018b08f51c4511a45518068124621acd074952701406a9507114666a44c7b8e82a0d4320aa4898f71c2741506a190553d4244c7b8e13a0a8350c82a9ca14c2b6615c330f41c0501a0721085,0x54a9e11c29c06ce039c41d8c8e41d0541a07a1686614c4a1205f29806cc03c4118b00f41c0501a07b16c771504b120669980788231601e8380a0340f62d8ee2a096240cd138613a0a8350c8295c914c0366018b00f41c0501a0541c4611204119c9801b400ec046e023c079164781605018068188421146,0xd43c4b1320a953c23c4e20e41d0541c2681e85a1985492848172a601b300ea246d12390c18b00fc170741c0681c4541206727c06b8839074150681e85a19853128481045e9710720e82a0d03d0b4330a625090208bd4c60e9806cc03a891b448e43060d231601e8380d0388a8240ce5218f41506a1e25899,0x52bd227106b8836051c83a0a8340f42d0cc25090208be5620e7106b8836051c83a0a8340f42d0cc25090208be50384e82a0d43c4b1320a953c5218e81d0541a864154a431d03a0a8350c82a96a0c0a390749526a9e85a1927197aa601b300ea146d0a390c18b00ec1d0501a0711504811c6b290c740e82a0,0xa1686614c4a1204117294c1d300d980751236891c860c1a462c03d0501a0711504819ca431e82a0d43c4b1320a953823c5380d9c073883b1a1c83a0a8340f42d0cc29894240ba5300d980788231601e8380a0340f62d8ee2a096240cd3300f10462c03d070140681ec5b1dc5412c4819a278c2741506a190,0xd41818720e92a4d53d0b4324e32e54c036601d428da14721831601f83a0e0340e22a090238d65218f81d0541a87896264152a704709c41c83a0a8284d03d0b4330a9250902f54c036601d448da24721831601d8260e8280d0388a8240ce4f80d710720e82a0d03d0b4330a625090208b92e20e41d0541a07,0x118b00f41c0501a07515471150611206519a6601e208c5807a0e0280d03a8aa388a830890328cd682a0d4320a59244e20d7106c0c39074150681e85a1984a12041174ac41ce20d7106c0c39074150681e85a1984a12041174e0709d0541a87896264152a70a431f03a0a8350c82a94863e0741506a190552,0xa83c8b23d0b42a4c23294e036701d818f050708630131d43a0e0280d0390842b94e036701d818f050708630131d43a0e0280d0390842ba0b14e036701d262d93176063c1418098ea1c0501a07210857316224290c6c863a131b098f41506a19055290c6c863a131b098f41506a1905551412429806cc03c4,0x158839c41ae20c6c07a0a83c8b23d0b42e0c2268ca4e20d71068d8b1b15dd3acab3c8b23d0bb32832184e82a0f12c4d4320a96285620e7106b8831b01e82a0f22c8f42d0983088a32938835c41c362c6c5734eb2acf22c8b426cca0c8613a0a83c4b1350c82a56a1a0a8350c8294a0d4320a54e20c5817a0,0x46b4ea22427c0738835c41a780c6c0720e82a0d03d0b4330f0240ba49e2d1b1764ff2fccb3a4a939ca7324ba138248682a0d4320a99285620e7106b8836c41b030e41d0541a07a16866128481045d309d0541a864152f50ac41ce20d7106d8836051c83a0a8340f42d0cc25090208be613a0a8350c82a5ca,0x1a0a8350c82a958839c41ae20c5817a0a83c8b23d0b42a4c23294c036601e208c5807a0e0280d03a8aa2a0c2240ca3594c0366018b00f41c0501a075154541844819] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31,p0_32,p0_33,p0_34,p0_35,p0_36]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 26 r0 [0x828090260a42f41581e281e85a1985112848172e4809d49144e6298c82652607411a8e01f49c036638b051b828e11427051c22840b8134305848dc247e0b83a0b4308a62e4e123f05c1d05a1845317203c8e1d0b425405a8a0074945828dc1478283c84215a7051e0a0f2108568030ac5828dc14708a13a0,0x4740f42d0cc25090208b966298c8265a602d8572b40a6368a87a96a6412a5484f096b487101d03c0b03a0a024098290bd503c0b03a0a024098290bd08e078a07a168661444a1205cb940434a851398a63209951807e0ecad01b8da2a1ea5a9904a94a0cc17ad42c40740f02c0e828090260a42f540f02c0e,0x12623d69045a92309424a887614106b281fd4503da4a2c446e223c0501e45916a7111e0280f22c8b50ee5681cc8d0378da06b13466298c826498c8264338636140beb28b011b808f044740f42d0cc25090208b93808f04] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j) ∧ (∀ e ∈ e0, e.1 < 11 ∧ e.2 < 11 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x0, e.1 < 11 ∧ e.2 < 11 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_0
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_1
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_2
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_3
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_4
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_5
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_6
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_7
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_8
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_9
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_10
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_11
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_12
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_13
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_14
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_15
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_16
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_17
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_18
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_19
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_20
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_21
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_22
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_23
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_24
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_25
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_26
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_27
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_28
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_29
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_30
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_31
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_32
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_33
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_34
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_35
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_36
end W3NCCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro V G _ _ hmin hcyc hpat
  by_contra hlt
  have hn22 : Fintype.card V ≤ 22 := by omega
  have hno := W3NonCubicGlue.ring_of_walk_no4816 hcyc
  let ctx : W3NonCubicFast.Context G := ⟨fun v => hmin.trans (G.minDegree_le_degree v), hno⟩
  exact W3NCCert.ref0 ctx hn22 hpat
