import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2`

Closes all non-cubic minimum-degree >= 3 graphs up to `N = 22` (`23 <= |V|`) avoiding `C4, C8, C16`
using pure-Nat chunked 960-bit certificate streams (301 words across 33 leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(9,11)]
def x0 : List (Nat × Nat) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,9),(5,10),(5,11),(5,12),(6,9),(6,10),(6,11),(6,12),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12)]
def r0 : AtlasEntry := (13, e0, x0)
def p0_0 : AtlasEntry := (15, e0 ++ [(5,6),(6,8),(7,13),(8,14),(9,10)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 22 15 p0_0 [0x1c0681906c1004417cc505f52d4f92e4e13c4c1364c5334be23c4b88d6c462e23f85e1f4651e4751b4601145418a5b118b88fe1787d194791d46d1804515062ad0472e035b01c260c5c07e0c83a0d8220aa2e52e035b01c260c5c07e0c83a0d8220aa2e50b8b46c5f53b4c5374b5134703a0b1703a0ad628,0x9384f13a4c1314cd2f88f158239c11c848f0a470523f45d1c479124691644d18a9c11c848f0a470523f45d1c479124691644d18ab401cb80d6c062e030d11f8320c03a0d8330882e52e035b018b80c3447e0c8300e8360cc220b95212e5c16b60b1705f9324e9364892d4ad15a036d01d500fc170741e060,0x4e9304d9314cd2f88f12e235b118b88fe1787d194611d46d140451506696c462e23f85e1f465184751b4501145419a85c5a362f09427a9da629ba5c89c25c06b6031701f8320f03a0d8220b52d80c5c07e0c83c0e8360882d5ec12bb04b6803aa019a00fc1707818070190541004417cad05b682cd817e4b,0x807c803d054180701a0641b0401105f2b816dc0bb9059c82f0942789d26c98a6697c478ac11ce08f0547a8aa308f2248d22c8863388a3353823c151ea2a8c23c892348b2218ce228cd4b82d6c162e0bc2509f264986749b244972670ad01b680ea807e0e82a0f0300e0340c836080220be7d2f4f9384a13c,0x4bd23c5302f81d058b16381d054aa807e0b83a0a83c0c0380d0320d8200882f92c030d11f82e0e82a0f0300cc380d0320d8200883092f10983f05c1d0541e0601c0681906c154401106111e25c06b6031701ea2a8f8320c03a0d8220b92d80c5c07a8aa3e0c8300e8360882e55b0a0301db6140603dc00ea,0x1b780eac06d603a701cb80d6c062e03f0741e0641b04416ca9c5b4e2f16170b8b43c5fd2f4f5394c5374b61345600e1647f0bc3c8c2388d2328da2a082228c542c8fe17879184711a4651b4541044518aaa01cc08c4c47c0c0380d0320d82008830530231311f0300e0340c836080220c1713a4c1364c533,0xe039701ad80c5c07e0b83a0f0320d8220b65562dab17538ba5c5a1c2e1716a70bea5a9ca6296c268a801c2c8fe17879184711a4651b4541044519a8591fc2f0f2308e2348ca368a82088a33554036a01f13a4c1364c5334c11c05380e7047c0c0380d0320d8200882f53823e0601c0681906c1004417aaf0,0x5580dac074e039701ad80c5c07e0b83a0f0320d8220b65580dac074e039701ad80c5c061a23f05c1d0601906c19844174568ab01b580e9c072e035b01c260c5c07e0b83a0c8360882a8ba1345500da8074c039811f0300e0340c836080220c13500e98073023e0601c0681906c10044182ae01b700eac074,0x1b380e7c072e034f018b80e41d0781706c1105b29f16cf8bc585c2e2d1b1794a5374ed2d4fd2d84d12c036891fa2e8f0300e0340c8360ae20088314d123f45d1e0601c0681906c15c401106291e2b0474c03e060188701a0641b04d10044182a601f0300c4380d0320d826880220c1703a0b17b0703a0ad,0xc169e0b1705f9324e9364892d4ad16823ac11b608ec1472e034f01c260c5c07e0c83a0d8220aa2e958236c11e2c2e1716878bea7698a6e96a268e2749826c98a6697a478e074162d058a7006e0839811e82a0f0340c838080300a03308c220d25380d9c073823c878180701a0641b0401105eaac06d603a7,0x46d823b051cb80d3c062e03d4551f0641d0601b044174ac11b608f16170b8b43c5e1284f53b4c5374ba1385608db04761239701a780c5c07e0c83a0f0360882d4d823b091cb80d3c062e03f0641d0781b04416ab401d608db04760a39701a780c5c061a23f0641d0601b0661105d2b096d84ba425d852e5,0x2b046d823b091cb80c5c07e0b8320e83c0d82c8882d958236c11d828e5c062e030d11f82e0c83a0c0360b2330882e8ad158236c11d828e5c0709831701f82e0c83a0d82c8882a8ba1344e08f214878180701a0641b0401105eb214878180701a0641b0401105eab] = true := by decide +kernel
def p0_1 : AtlasEntry := (15, e0 ++ [(5,6),(6,8),(7,13),(8,14)], x0 ++ [(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 22 16 p0_1 [0xcc505f52d4f92e4e13c4c1364c5334be1bc4d88e5c46ce236b118b88fe178791946d1804515062a5c46ce236b118b88fe178791946d1804515062ad04736039701b380dac0709831701c8360882a8b94d80e5c06ce036b01c260c5c0720d8220aa2e5338b9ac5c5334e53b4b513462c703a0a9628703a0a5,0x472123c291c148fd174791a4711644913462970472123c291c148fd174791a4711644913462ad00736039701b380dac062e030d11c0320d8330882e536039701b380dac062e030d11c0320d8330882e5360b9705d212d9c16d60b1705c9364892d4ad15a036d01cd80fc170741e0601c0681906c1004417,0x178611946d1404515066a5c46ce236b118b88fe178611946d1404515066a6717358bc25098a669ca769722709b01cb80d9c06d6031701f0320d8220b54b80d9c06d6031701f0320d8220b57b04aec12da00e6c066803f05c1e0601c064150401105f2b416da0b3605f92e4e13c4e9304c5334be1bc3608d7,0xc82f0942789d26c98a6697c3786c11ae08f0547a8aa3c8d2308b2248863388a334b823c151ea2a8f2348c22c892218ce228cd4d82e5c16ce0b6b058b82f0942619926c9125c99c2b406da039b01f83a0a83c0c0380d0320d8200882f9f4bd3e4e1284f13a4c1364c5334be1bc4d88e5c46ce236b118b88fe,0x20d8200882f92e030d11f82e0e82a0f0300cc380d0320d8200883096f10983f05c1d0541e0601c0681906c15440110610de26c072e036701b580c5c07a8aa300c8360882e52e036701b580c5c07a8aa300c8360882e55b0a0301db6140603dc00e6c07c803d054180701a0641b0401105f2b816dc0bb9059,0x20bd4b02e5c07c0c0380d0320d8200883060c1360be07415aaa01b500e98072c035c11f0300cc380d0320d826880220c65380e5c06b023e060198701a0641b04d100441829701ac08f8180661c0681906c1344011060a68173603e0601c0681906c1004417acc781d058bd626c07e0b83a0a83c0c0380d03,0xc46d8035c018b88de1b4651e458120601145419c9b01cb80db046b82384c18b80ec19059124441545ca6c072e0385c5a362ec1906299a5a89a25c17c0e82c54c036601d500e6806d823e060198701a0641b04d1004418cab01cd80da047c0c0380d0320d826880220bd4d80da047c0c0380d0320d8268802,0x5e1284d8320c5334b91384d80e5c06d8235c118b80ec19078164491105aa5c06d8235c118b80ec19078164491105aab04738236c11ae08e424785238291ba3c8d2388b22489a33936039701b608d70462e030d11d8320c02c892330882e5360b9705d212da096b04b6c25ae12c5c1764c9224b52b44d88e5,0x441545ca5c06e0ab85c5f22c8c528cb5134703a0a9682a536039701b608d70462e03d4551b06418059124441749c11b608d704782a3d4551e469184591244319c451ac9b05cb82db056b82b1705e1284d9324c32cc93224b93384b88db006b8031711fc2f0da328c22c0902808a2a0d64d80e5c070b8b46c,0x60a35c118b80c3447c8b230092398cc220b94b80ec146b82317018688f9164601247319844172a825b412e5c17484bb0a5ac12e8296b84b1705892d4ad12e23b041ae00c5c47f0bc3c0b03c890390c0228a832968239701d828d704709831701f22c892398882a8b94b80ec146b82384c18b80f9164491cc,0x24b82ec156b82b1705e1284f32ccc324ce7224b93384b88ec106b8031711fc2f0f02c0c2240e42808a2a0d24b80dc1570b8bc2509e45918a519722709701d848d70462e03e4591e0491cc4416ab091ae08c5c07c8b23c092398882d56123a091ae08e424785238291fa2e8f22c8d238892268ca5a00e5c07,0xb041ae00f0907f0bc3c0b0340f4240e4380c0330a8220ca4b82ec256b82b1705fb2ecf32ccf124ce7224ca3c84b80ec146b8231701ea2a8f22c8c0248e6220b95828d70462e03d4551e459180491cc44172b051ae08f0547a8aa3c8b2348c2248e6218ce228d] = true := by decide +kernel
def p0_2 : AtlasEntry := (14, e0 ++ [(5,6),(6,13),(7,8)], x0 ++ [(6,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 22 15 p0_2 [0x8200882f98a0b4345f92e4f52d4f1384c1364c52f88f12e235b11c2c8c5c47f0bc3e8ca380ea3688a2a0c52d88e16462e23f85e1f4651c0751b44515062a5c06b60317018988f81f0641d06c184441725b018b80c4c47c0f8320e8360c2220b942e2d1b17d4ed314dd2d44d180e42c580e42b58a149184a1,0x17c4305a982fe97a7a9e2589c2729826297c4789711ad88e16462e23f85e1f4651c0751b4451506696c470b231711fc2f0fa328e03a8da228a83350b8b46c5f02c0f53b4c5374b90b84b80d6c062e03f0641c0741b0611105a96c062e03f0641c0741b0611105aab406da03aa01f82e0f03a0e0300d0320d,0x1c854aa807e0b83c0b03a0e0300d0320d8200882f92c030d11f82e0f02c0e8380cc300d0320d8200883092f10983f05c1e0581d070180681906c154401106111e25c06b6031701f02c0f8320e03a0d8308882e4b6031701f02c0f8320e03a0d8308882e558036c01d500fc1e0581d070180681906c10044,0xd01b680e9c073823f05c1e0741c0601a0641b0401105f29c472e235b11c2c8c5c47f0bc3a8e0328da228a83152e235b11c2c8c5c47f0bc3a8e0328da228a83154e039701ad80c5c062623e0741906c184441729701ad80c5c062623e0741906c18444172a5c5b82ae171794c528cb51345302f01c858b163,0x8380c8360c2220b95600db0074e039c11f83c0b03a0e0300d0320d8200882f94e239711ad88e16462e23f85e1d4701946d1145419a9711ad88e16462e23f85e1d4701946d1145419aa5c5b82ae1717c0b0394c528cb90b85380e5c06b6031701e8380c8360c2220b54b80d6c062e03d0701906c1844416aa,0x60ae200883148f15823a601e8380c4300d0320d826880220c15300f41c062180681906c1344011060b01c858bd8301c856a9c073823f05c1e0581d070180681906c1004417c98118988fc17078160741c0601a0641b0401106111e29c072e035b018b80f8160741c0641b0611105ca5c06b6031701f02c0e,0x608db0474b8b7055c2e2f698a5196a268c072162c858a7006e0839811e82a0f0380c834080300a03308c220d25380d9c073823c8741c0601a0641b0401105eaac06d603a701b380e7c072e034f018b80e41d0701706c1844416c9601b448fd174741c0601a0641b0571004418a6891fa2e8e8380c0340c83,0xfc1e0581c8521d070180681906c1004417cac11b608e9716e0ab85c5f02c0ed314a32e42e158236c11d828e5c062e0390741c06c164611105a9b04760a397018b80e41d0701b0591844416aac01b600ec1072e2385918b88de194751c06d16045150671b04760a397018b80c4c47c0c83a0d82c8c2220b95,0x385918b88fe17870160481145418a9711b600d70070b231711fc2f0e02c090228a831536039701b608d70462e031311f02c892308882e52e036c11ae08c5c062623e059124611105ca6c072e0385c5a362e299a5a89a301c854b14301c852ab046d823b051cb80c5c07c0b0320e8380d82c8c2220ba4e08,0x70b8b46c5f02c0c5334b90b84d80e5c06d8235c118b80f0164491844416a9701b608d70462e03c059124611105aa6c178a03f05c1e85a1e07015cc501f82e0f42d0f0398e02c9eb15a036d01cd80fc170781d070180681906c1004417cc505a1a2fc9727a96a789c2609b26297c378c589b11cb88db006b8,0x81c059124611105ca6c17f0bc3d0f02c0e0390ae7c2f0f43c0b0398e0390b27ac5600db0073603f078160741c0601a0641b0401105f10c16a60bfa5e9ea78962709ca6098a5f0de31626c472e236c01ae00e16462e23f85e1c0581204515066a5c46d8035c01c2c8c5c47f0bc380b02408a2a0cd4d80e5c0,0x42b52e035811f82e0f02c0e8380cc300d0320d826880220c27ac4d80fc17078160741c0601a0641b0401105f25c061a23f05c1e0581d070198601a0641b040110612de21307e0b83c0b03a0e0300d0320d82a880220c21bc62c4d80e5c06d8235c118b80f81607016449184441729701b608d70462e03e05,0xf22c8e0248e6308882d52e23b041ae00e16462e23f85e1e0581c0481c8451506525c0760a35c118b80c4c47c0f22c892398c2220b95828d70462e031311f03c8b2248e6308882e52e037055c2e2f9164629465a89a301c854b21529b01b408fc17078160741c0601a0641b0401105f26c17d0b43c0b0380e,0x5c17c4b13ccb33849339cc3224a8328d212e03b051ae08c5c07c0b03c8b238092398c2220b95828d70462e03e0581e4591c0491cc611105ca5c4760835c01c2c8c5c47f0bc3c0b0380903908a2a0d24b80dc1570b8be0581e45918a519721709701d828d70462e03e4591c0491cc611105aac146b8231701,0x2c106b803c141fc2f0f02c0d038090390c0280cc2a0883292e0bb055ae0ac] = true := by decide +kernel
def p0_3 : AtlasEntry := (15, e0 ++ [(5,6),(6,13),(7,14),(9,10)], x0 ++ [(6,8),(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 22 16 p0_3 [0x7074150601c0581a0641004417ca745b3a2f141784a1364e92c4f9314cd2f88f12e035b018b80fd1747c190601d06c14c4415c6296c062e03f45d1f064180741b0531105718a2689701ad80c5c0788f8320e03a0d831088268b92d80c5c0788f8320e03a0d831088268b9743b0a16a068390b168390ad628,0xb82d6c162e0bf2649d26c9125c95c28e100266bcc129dc26be5c46b6231711e0280fa328ea3688a2a0ce42e2d1b17d4ed314dd2e44e10b8b46c5f53b4c5374b5134743b0a16c28558039c01e0a0f4150601e0481a05819042184661106925c06b6031701e0280e43e0c8308e8360882d53a03aa01a680fc1,0x6c1105a96c062e03c8521f064184741b04416aaa01a680f4150781e459180701cc68190401105f31416868bc2509e279164749826c98a5f11e25c06b6031701f0388a23e0c83a0d8220b92d80c5c07c0e2288f8320e8360882e568239711ad88c5c461a03c0501f465184751b467114672d0974d0b6685c,0x288f8320e03a0d8220ba5608e70472123c241f42d0e2288e03c892348b2330d65212d90972e0b5b058b82f81607c992749b244972570aa01a680f41e0581e459180701cc68190401105f3141784f12c4f22c8e5304a3314832f88f10b8b46c5f12c4f53b4e0314dd2e44e12e035b018b80f21487c190611d,0x80fc17074150601c0581a0641004417ca701cb80d6c062e03f45d1d0601906c14c4415c62a5c06b6031701fa2e8e8300c8360a6220ae3144d14e039701ad80c5c0788e8380c8360c42209a2e52e035b018b80f11d0701906c188441345ca970790a16a05302f41c858b16341c854a5c06b6031701f02c0e2,0x1f03c8b2300e0398d032080220bd5500e60469a031311f03c8b2300e0398d032080220c26282d0d17c4f22c8e9304d9314bd23c52e2dc1570b8bca629465a89a2970790a16428558039c01e0a0f415078180481a05819042184661106929c072e035b018b80f0140721d0611906c1105aa74074e039c11a6,0xf816079164601c0731a064144401105f260462623e0581e459180701cc681905110044184478a701cb80d6c062e03c8521d0611906c1105aa5c06b6031701e4290e8308c8360882d554036a01d300e60469a03e079164601c0731a06410044184a701ce08d3407c0f22c8c0380e6340c8200882f538234d0,0x34960a397018b80f014072190741846c1644416aa741b3a0f140780a0360e82c9602397018b80fd174641d0601b05b14c4415c62a5c062e03f45d190741806c16c531105718a268b091cb80c5c0788c83a0e0360b231088268b94b80c5c0788c83a0e0360b231088268b952e0f6142d40d07215aa701ce08,0x462e230d01e0280ca3a8c2368b03388a339684ba685b342ec6972e0b68258b82e49d26c9125c95c28e100266bcc129dc26bec1072e231711e0280ca3a8da2c08a2a0ce52e2dc1570b8bda629465c89c29716e0ab85c5ed314a32d44d14b83d850b61429c01d820f0507a0a83c0c0240d02c0c8210c233088,0xa397018b80f2148641d0611b0591105aa5c062e03c852190741846c1644416a9c11a680f4150781e459180701cc68190401105f31416868bc2509e279164749826c98a5f3140780a03c0f12c4e82c98f08f1612397018b80f81c451190741b0591105ca5c062e03e071144641d06c16444172b411d820e5c,0x41d0701b0591105d2704761239091e120fa16871144791c0491a4591986b29096c84bb091cb82da0962e0be058192749b2449725709c11a680f41e0581e459180701cc68190401105f3141784f12c4f22c8e5304a3314832f98a03c0781607896272164c78478a5c5b82ae1717c4b13b4e0314a32e44e160,0x1612397018b80f8160711446] = true := by decide +kernel
def p0_4 : AtlasEntry := (16, e0 ++ [(5,6),(6,13),(7,14),(9,15),(10,12)], x0 ++ [(6,8),(7,8),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 22 15 p0_4 [0x16068190401105f29d16ce8bc505e1284d93a4b13e4c5334be1bc4d80e5c06ce036b018b80fd174601906c14c4415c62a5c06ce036b018b80fd174601906c14c4415c6289a26c072e036701b580c5c0788e0320d831088268b94b80d9c06d6031701e2380c8360c42209a2e533839ac1a16a062c68390a9,0x92e4ae1470801335e6094ee135f36239711b388dac462e23c0501946d1145419c99c5cd62e299a729da5c89c26717358b8a669ca7696a26899c1cd60d0a6b0684d8035c01e0a0f4150781a0601604819042184661106926c072e036701b580c5c0780a0390c2320d8220b54e80e6c069a03f05c1d0541807,0xb54d80d3407a0a83c0f22c8c0380e6340c8200882f98a0b4345e1284f13c8b23a4c1364c52f86f136039701b380dac062e03e071144641b0441729701b380dac062e03e071144641b044172b411cd88e5c46ce236b118b88c340780a0308ca368ce228ce5a12e9a16cd0b9b05cb82d9c16d60b1705c93648,0xe4691c059124661aca425b212e6c172e0b6705b582c5c17c0b0324d9224b92b84d80d3407a0f02c0f22c8c0380e6340c8200882f98a0bc27896279164729825198a4197c37899c5cd62f89627018a669ca769722709b01cb80d9c06d6031701e4290c2320d8220b54b80d9c06d6031701e4290c2320d8220,0xb9b01c0380d0320a2200882f554036a01cb00e9807d0c0380cc260d0320a226880220c64b80e9c07d0c0380cc360d0320a226880220c15380fa180701986c1a0641444d10044182ac05d5384a143c663a0e42c5eb136039701b380dac062e03e0581c4511c0641b0441746c11ae08e42478483e85a1c4511,0x26880220c60cc138487434966c06d82327018b80fc170741b0641c05915044174888a701cb80d604700e0330d0320a226880220c14b80d604700e0330d0320a226880220c121a4a529acd80db0464e031701f8388e8360c8380b22a0882e82e0be474992609c266152641444011060ab01790e1285101340,0x9827097264144401105ea7017b0e12850f12c0b9701c0380d0320a2200883054c036601cd00ea807d0c038098330d0320a226880220c64d80eac07d0c0380d8340c82889a200882f55603e8601c06c1a0641444d1004417a9c05d5384a14408304d82f41c856aa806d403a601cb00d704700e0330d0320a2,0xe0bd072162a601b300ea80734036c11c0380cc340c82889a2008831832856121d0d2597019580d70462e03d0541f0641b070170491105d2222ac0736036811c0380d0320a226880220bd4d80da04700e0340c82889a200882f4869294e6b2e032b01ae08c5c07a0e23e0c8360e02e092220ba0b82f91f26c,0x764c9224b92b851c2004cd798253b84d7cd88e5c46d8035c018b88ed19458120451506726c072e0385c5a362ec1906299a5c89c26c072e0385c5a362ec1906299a5aa6c072e036c51ae28c5c06e8d8320c02d896298882b8ce4b80db046b8231701e2360c82c892310882e8b94d8ae5c576ccb2850d04d12,0x428689b11cb88db006b8031711e82a0da328c22c090228ce4d88e5c470b8b46c5e1284da328c5334ce14c4d80e5c06d8235c118b80f81b064164491105ca5c06d8235c118b80f81b064164491105cad04736239711b600d70062e230d01da328c22c0903388a339684b9b05cb82da096b04b6c25ae12c5c1,0x1f22c8da328e22c0903008a35936039701c2e2d1b17c4b1360c8380c5334b91384d80e5c06d8235c118b80ec19061164491105aa5c06d8235c118b80ec19061164491105aa6c072e036c11ae08c5c07c0e2360c8380b2248c42209a2e936039701b608d70462e03c86c19061164491105aab017380be2689,0x9b01cb80db046b8231701f02c0d8320e02c892220ba5608e7046d8235c11c848f0907d0b43c8d2380b2248cc359360b9705b412d6096d84b5c258b82f81606c992449725709b11cb88db006b803171] = true := by decide +kernel
def p0_5 : AtlasEntry := (16, e0 ++ [(5,6),(6,13),(7,14),(9,15)], x0 ++ [(6,8),(7,8),(9,10),(10,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 22 14 p0_5 [0x53b84d7cb88ec106b8031711f02c0903908a2a0c94b80dc1570b8be45918a519722709701b82ae1717c8b2314a32d52e03b011ae28c5c07e8ba3d8b630096388a6220ae3292e03b091ae08c5c0788f22c892398c4220ba2e561235c118b80f11e45912473188441745ca5c57c4b12850d04d1a0e42a590a9,0x1ae08c5c07c0f22c892398882e561235c118b80f81e459124731105cad047a123b091d048d70473423c691c348dd1e4591a4491346725c4760835c018b88c3407c0b030890390ce228c95a12ea096d04b9705d8d2d6097434b5c258b82c49725709711d820d70062e231301bc3c8f02c090390c0228ce182,0x8c5c0790f22c8c2248e6220b5712c4d12850d12e23b041ae00c5c47a0a83c0b0308903908a328b823c151ea2a8f22c8d230892398ca218ce228d64b82ec156b82b1705e1284f32ccc324ce7224c93485800d71062e23f05c1e85a1844a1c052114561ac9711b82ae171784a13c0b0314a33245212e03b09,0x84a1c0451586b25c46e0ab85c5f22c8f02c0c528cd10d04b80dc1570b8be2589e4591c0629465c89c25c0760a35c118b80f916461124731105aac146b8231701f22c8c2248e6220b55820d70078283507816068180481c864108611984419cb091ae08c5c07c0e23c8b238092398c42209a2e52e03b051ae,0x3c1418680f41e0581a0601207219066110650477500133e5c1760ab5c15c1a2c5c17d4e13ccb324ce7224ca34850bad85d78483e6599a471998688282a096d04b9705d848d6096b84b1705f02c0e6224b92b84b88ec106b8031711f22c8f02c0e2240e43008a3498b23b001ae20e65462e23f05c1e85a1c,0x8980a03c0b028a08180a03c0b028933035a81d832f0140781606e1d07215d1409981ab40ec19780a03c0b0370e8390ae8207a04b80ec246b8231701f02c0f22c8e0248e6220b95848d70462e03e0581e4591c0491cc44172b091d048d70472123c241f42d0f22c8d238092330d21dd4004cd7d680ec106b8,0x180a03c0b02] = true := by decide +kernel
def p0_6 : AtlasEntry := (14, e0 ++ [(5,13),(9,10),(10,12)], x0 ++ [(5,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 22 17 p0_6 [0x1d07c10044174c545f12c4ed2b4e53d4c1324e13a4ba2384b88d6c462e23f85e1a47d194751b4601145418a5b118b88fe178691f4651d46d1804515062ac0472e035b01c260c5c07e0c83a0d8220aa3052e035b01c260c5c07e0c83a0d8220aa3050b8b46c5f53b4c5374b50b441c743b099418492c524ad,0x589da569ea60992709d25d11c2b0073803c241fc2f0d43c090340b0280cc220c54e00f0907f0bc350f0240d02c0a0330883156a039701ad80c5c061a23f064180741b06611060a5c06b60317018688fc190601d06c198441829701ad80c5c0740f8320e8360882d4ed158036c01d500f8160701b06418068,0x4a1364c9304d13a4f9204892e52e154239801bc388a2368ca308d23a8fa2a082228ce4260f01406c190601a0741f0551004417aca529ea7e982649c2749724709701ad80c5c0740f8320e8360882d4b6031701d03e0c83a0d8220b57484ad212d500f50066a03e0581c06c180501d0401105d2d417cc0be2,0x689d27c9024497aa786801fc2f0e2288da328c2348ea3e8a82088a3594b0b6585e5294f53f4c1324e13a4bd23c5500f01406c190601a0741f0401105cb01406c190601a0741f0401105cb48d552356b047612342918148dd1c461144411644913467258061a23c0501b064198601a0741f0401105eab0978,0x41b066104441346325c06b6031701e03e0c8300e8360cc20888268c12d80c5c0780f8320c03a0d8330822209a3052e035b018b80e89a07c190741b04416acc7a1d850b4e25807a8aa380a0360c8300d03a0f8200882f8a42ace08dc147a8aa388c2288822c8923388e228d65382d9c17382bc2509b264982,0x60a5c06b60317018988e01f0641d06c11064c9a05a3a1d8609429701ad80c5c0780a03c0d03e0c83a0d8288cc2209a3192e035b018b80f81a07c190741b0511104d16a5b018b80f81a07c190741b0511104d16a9701ad80c5c0704f8320c03a0d8220c1820513d0ec2752e035b018b80f8160701f0641807,0x8288882d64d160239701ad80c5c07c0b03e0c83a0d8208882a8c24b80d6c07328317018988f01807c190741b0411106496c07328317018988f01807c190741b04111064a17168d8bea7698a6e96aac01cb80d6c072d0331818b80c2c46c0e03b8f8320e836088318b60342c18b80f81cc7c190741b044154,0x190741b0511105a96c062e03a07c190741b0511105aa5c06b6031701e0300f8320e8360a120888328ce239d01cb80d6c062e030711e63e0c8300e8360ec220c21485600e70078223c0601a8781206816050104651144419a9c01e088f01806a1e0481a058140411944511066a5c06b6031701d03e0c83a0d,0x470983c4511907310463124551004417a84c1e2288c839882318922a880220bd62288c8304a3314832e48e1d0ec265b0995500f0140681806c1905110459124401105d258061a23c0501a0601b0641985110459124401105f25c2130780a0340c0360c8288822c8922a880220be2384b80d6c062e03a07c,0x4401105cb1144641cc4118c4910044172ac11d848e4247012342918148fd174711446110449134652d8072c030d11e2288c8330e6208c624880220bd4b00c344788a2320cc3988231892200882f5404b6025d612e4296a04b80a5aa12e490244972970aa11cc00fe17870140651c8401884815041114652f,0xa5c84b00f515471144641cc4118c491004417ad4551c4511907310463124401105ea7046e0a3d4551c45118473104631246711c451a4a705b382e70578ca3324e720cc724c81224bd53c4b08da007f0bc380a0328e4200c4240a82088a3494b0b6585e2288c8304a3314832f48f15403c451190731046312,0xa801cc00fe178701407a18072100621205419846110652a817ecbb38ca3324e720cc724c81224c] = true := by decide +kernel
def p0_7 : AtlasEntry := (15, e0 ++ [(5,13),(9,10),(10,14),(11,12)], x0 ++ [(5,6),(10,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 22 13 p0_7 [0xfc1a0741906c1105b2a716d38bc585c2e2d0f17f4bd3d4e5314dd2d82d107158038591fc2f0da328a0200b0240a82088a3150b23f85e1b46514040160481504111462aa80730231311d8320a2208b224880220bd4c08c4c4760c8288822c892200882f560c8304c9314cd2e48e14b83c84ca0c2981724b1,0x8fe1786d1945010058120541044519a8591fc2f0da328a0200b0240a82088a33554036a01d8320c1324c5334bd1bc5380e704760c8288822c892200882e53823b064144411644910044172a9c1b4e0f1607f0bc3d0d13909e54e0da7078b03f85e1e8731c85134e2bc06de03ab01b580e9c072e035b018b8,0xc5500da8074c039811d8320a2208b224880220bd3500e98073023b06414441164491004417aaac1b560ea7074b83e85a1a27213caac1b560ea7074b83e85a1cc72144d38ae01b700eac074e039701ad80c5c07e0b8340e8320d8220b65562dab17538ba5c5a1c2e1716a70bea5a9ca6296c168838a801c2c,0x44416ca9c1b4e0e9707d0b4344e427556036b01d380e5c06b6031701f82e0e8300c8360cc20888268c269c5580dac074e039701ad80c5c07e0b8340e8320d8220b65580dac074e039701ad80c5c061a23f05c1d0601906c19844184768ab01b580e9c072e035b01c260c5c07e0b83a0c8360882a8c20b441,0x8a2320e6208c624880220b94e08f1144641cc4118c4910044172ac01c2c8fe17870140651c8401884815041114652a80730231311e2288c83988231892200882f530231311e2288c83988231892200882f588a2320c128cc520cb923852e0f2132c84caac06d603a701cb80d6c062e03f05c1a0741906c14,0x17870140601c840188481506611844194ab05b582e9c17382bc65199273906639265410244994a90aa01b500e98073023c4511907310463124401105e9a8074c039811e2288c83988231892200882f550038591fc2f0e0280ca39080310902a082228d25500da80788a2320c128cc520cbd1bc5380e70478,0x158039c01b600fe] = true := by decide +kernel
def p0_8 : AtlasEntry := (16, e0 ++ [(5,13),(9,10),(10,14),(11,15),(6,8)], x0 ++ [(5,6),(10,12),(11,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 22 15 p0_8 [0x73e039701a780c5c0740c83a0b8360882d94f8b67c5e2c2e17168d8bca529ba7696a7e96c1689601b448fd1746c190601a0741f0571004418a6891fa2e8d8320c0340e83e0ae200883148e15823a601d8320c4300d03a0f826880220bd5300ec19062180681d07c134401105eba1f858b9820e29707b099,0x2e03f068190741b04416a768b011d608db04761239701a780e13062e03f0641d06c11055184ac11b608f16170b8b43c5f53b4c5374b50b4753f4c1324e13a4b9238743f0b17c2c538037041cc08f415070180641404016048198461106929c06ce039c11e4360c8300d03a0f8200882e556036b01d380d9c,0x90601a0741f0401105caa80758236c11e0280d8320c0340e83e080220be65294f53f4c1324e13a4be23c5608db04761239701a780c5c07e0d0320e8360882d4d823b091cb80d3c062e03f068190741b04416ab501d608db04761239701a780c5c061a23f0641d0601b066110612b046d823b091cb80d3c06,0x7d0c83a0c0380d82c8cc2209a30584d53c4b163452e0f31d850b4e2b046d823b091cb80c5c07e0b8340c83a0d82c8882d958236c11d848e5c062e030d11f82e0c83a0c0360b233088308ed158236c11d848e5c0709831701f82e0c83a0d82c8882a8c20b44e08f21486c190601a0741f0401105cb21486c1,0x1d0601b059198411104d18263494a435ac11d300f81c0681b06014450164541004417cac11cb80c5c0780c83a0c02c8cc20888268c160384f12c59012e031701d1340c83a0d82c8882d52e031b018b80f81607a19074180701b059198441346325c06b6031701f4320e8300e0360b233088268c12d80c5c0,0x198441346325c06b6031701f4340c83a0f0360b22209a2d4b6031701f4340c83a0f0360b22209a2d504f1354b164082052e0e89d84ea5c062e03e0581c0641d0601b059198411104d18c63494a535a601f02c0e0340d8300a2280b22a080220be6444b80c5c0780c83a0c0360b2330822209a3042e03c064,0x82c0822e092200882f99112e031701f0340c83a0d82c8a22209a2d42e03e068190741b059144441345a98d25298d6b0474c03c07818068190581045c124401105f2b0472e031701f0340c83a0b228888268b568304f12c58d12e031701c1320e8300d82c8883052e031b018b80f01407a1a0641d0781b059,0x68ca280802c0902a082228ce50300d8320c1324c5334bd23c50300d8320c1324c5334b94b00da146e8d0300d8320a6218b6258ae2008833940c0360c8310a2208b2248ba200882f54cc336ccb2c58e08e14b83d86094297018b80f0140781a0641d06c16451198441346318d2529cd6980780a03c0c0340c,0x6384b08f4150691846d1945010058120411146729616cb0ba4611b4651826498a6699c498aa01d0300d8320a2208b224880220bd50300d8320a2208b224880220bd5b08e58461a03a4611b46519c501005812041114672f096c04b5025b212d509744c1364c9204892f52f1479003539ea1a56f239f48c23,0x4892f52f154236a11d308e600748c2368ca280802c0902088a359530b6985d300e81806c190609926299a5e91e2704740c0360c8288822c892200882e540c0360c8288822c892200882e55403ac11d300e81806c190621444116449134401105f2704790d0300d8320a2208b224880220b971344e1304b1,0xaa01b500e980740c0360c8288822c892200882f95003b091f42d0f2348e2308a2208b2248cc230d65500da806c04b5025b212d509744c1364c92] = true := by decide +kernel
def p0_9 : AtlasEntry := (16, e0 ++ [(5,13),(9,10),(10,14),(11,15)], x0 ++ [(5,6),(10,12),(11,12),(6,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 22 14 p0_9 [0x6f0e0280ca39080310902088a338a1a56f239f80a0328e4200c4240a82088a32588a2320c128cc520cbd23c62288c8304a3314832e52c036851fa2e8e6298c838886308962b880220ca5608f11446418873104631245d1004417ac451190621cc4118c49174401105eb094265962c70470a5c1ec265b099,0x210c0250ac2088a3594b0b6585e0280ca304a3314833249215403c4511907310463124401105eb1144641cc4118c491004417abc11f848e684721238091a348c1a46e8e2288c220892268ce4b08c340780a0328ce39080310902088a325784ba025b012e4696a04b81a5aa12e49024497a978aa11cc00c4c,0x40601907210062120661184419cac11d300f11446418873104631244d1004417a9c11e4388a2320e6208c624880220b961284c12c58e12c23d0541c050194721006212041114651c147a8aa388a2308ca39882318923388e228d65382d9c17382bc65199273906639264091264aa41a107e0b8390a4328e0,0x425c9398c6204892f52f154236a11d308e600780a0328e4200c424082228d25420e6547e0b8390a4328e0210c0250ac2088a35954236a11e0280ca304a331483344741530b6985d300f1144641825198a4197a4789c11e2288c83988231892200882e588a2320e6208c624880220b94e00dc107302350701,0x92200882f4d403a601e2288c83988231892200882f55003b091c848e0247d0b4388a230882248cc230d22df400d4e7d680e70061a03d070140601907210062120661184419422df400d4fa705c1a2fa9c651992739066392640912652a42a5d6d2eba175e328cc23308c34414154036a01d012d8096a04b5,0x29606cb03a981b4c0d929606cb03a981b4c0d941829606cb03a981b4c0d912b074b83c8521e85a1a0761b07193d1608ac1d2e0f21487a168681d8641c64f4183582a806d403a601e2288c839882318] = true := by decide +kernel
def p0_10 : AtlasEntry := (15, e0 ++ [(5,13),(9,14),(7,8),(8,6)], x0 ++ [(5,6),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 22 16 p0_10 [0xe98a8be2589fa5e9ca7a982649c2749743709b11cb88d9c46d6231711fc2f0f2328da3008a2a0c54b88d9c46d6231711fc2f0f2328da3008a2a0c55808e6c072e036701b580e13062e03906c1105517a9b01cb80d9c06d60384c18b80e41b0441545ea6717358b8a669ca7696a168c58e876152c50970599,0x86e0d8035c01e120fe178781e868160481c06611062970078483f85e1e07a1a058120701984418ab501cd80e5c06ce036b018b80c344700c8360cc220bd4d80e5c06ce036b018b80c344700c8360cc220bd4d80e5c06ce036b018b80f81906c1105a9da2b006d8039b01f02c0e03e0c8300d03a0d8200882,0x9b11ce00de1c4511f465184691d46d15041114672130780a03e0c8300d03a0d82a880220c165294f53b4c1324e13a4b91b84d80e5c06ce036b018b80f81906c1105aa5c06ce036b018b80f81906c1105aba425690966c07a8033501f02c0e03e0c0280e8200882e96a0bd605f12c4fd2f4f5304c9384e92e,0xc47a8aa3f0bc308ca368a0228a83594b8b65c5cce2e6b1784a1314cd394ed2f42f13603c0501f064180681d06c10044172c0501f064180681d06c10044172d211548456c01bc350e0300a0200f0240cc230883392e030d11e0280f8320cc300d03a0d8200883053603c0501f064180681d06c10044172b70,0x6c1344011060a5c06b023f064198601a0741b04d100441829a05cd80fc190601a0741b0401105cb31e876162e589b01cb80d9c06d6031701e82a0ea2a8c0320d8220be2988ad8035c01e0a0fe178781a06a16048100661106b26c072e036701b580c5c07a0a83a8aa300c8360882f50f12e236711b588c5,0xb15300d980754039a01b608fc19066180681d06c13440110632ac0736036811f8320c0340e83609a200882e536036811f8320c0340e83609a200882e52c0b9701f8320c0340e836080220c18304d82fa1d856aa806d403a601cb00d7047e0c8330c0340e83609a200883194e039701ac08fc19066180681d,0x78781e868160481c0661106726c072e036c11ae08c5c061a23b06418059124661105ea6c072e036c11ae08c5c0760c83c0b2248882d4ed136239711b600d70062e23786d1947916048180451506726c072e036c11ae08e13062e03b064164491105517a9b01cb80e17168d8bb06418a6696a1689705f43b0,0x8830936036811e0280f8320c0340e836080220b99385c08d604780a03e0c8300d03a0d82a880220c265294f53b4c1324e13a4b92160f0140731f064180681d06c154401106149c0dc26c072e036c11ae08c5c0760c83c0b2248882d52e036c11ae08c5c0760c83c0b2248882d558039c01b600d70078483,0x2d4ed12e23b041ae00c5c47f0bc3c0b03c890390c0228a832960239701d828d704709831701f22c892398882a8bd4b80ec146b82384c18b80f9164491cc441545ea5c06e0ab85c5f22c8c528cb50b4743b0a96c2a536036811e0280f8320c0340e836080220ba4b80d6047a8e0280e63e0c8300d03a0d820,0x9e45918a5197a1789701d848d70462e03e4591e0491cc4416ab091ae08c5c07c8b23c092398882d560835c01e120fe178781607a1a0481c87019844194b501cb80ec146b82317018688f916460124731984417a9701d828d70462e030d11f22c8c0248e6330882f52e03b091ae08c5c07c8b23c09239888,0xecf32ccf124ce7224ca2c84b80ec146b8231701ea2a8f22c8c0248e6220bd5828d70462e03d4551e459180491cc4417ab041ae00f0507f0bc3c0b0340d4240e4200cc220d24b80ec146b8231701ea2a8f22c8c0248e6220bd43c4b88ec106b8031711fc2f0f02c0c2240e42808a2a0d24b80dc1570b8bc25,0xb041ae00f0907f0bc3c0b03d0d0240e4300e0330a8220ca4b82ec256b82b1705fb2] = true := by decide +kernel
def p0_11 : AtlasEntry := (16, e0 ++ [(5,13),(9,14),(7,8),(8,15),(10,12)], x0 ++ [(5,6),(9,10),(8,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 22 15 p0_11 [0x41805c1b0401105d29c16ce0b5305e5294dd384ed304c9314ba1b84d80e5c06ce036b018b80fd174601906c14c4415c62a5c06ce036b018b80fd174601906c14c4415c6285e26c072e036701b580c5c0788e0320d831088268b54b80d9c06d6031701e2380c8360c42209a2d533839ac19979862c603b0a9,0x82d4ed146840243de811cad0bdf36239711b388dac462e23c0501946d1145419c99c5cd62e299a729da5a85a26717358b8a669ca7697a17899c1cd60cca6b0664d8235c11e0a0f4150791a4601644918464104661146926c172e0b6705b582c5c1780a0390c1324d9224bd4e00e6c069803e0581c0501d06,0x6c1105ea6c069803c0501f071144741906018c6c100441744305a982f294a7a9c4511c276982629743709b01cb80d9c06d6031701f0388a2320d8220b54b80d9c06d6031701f0388a2320d8220b55a88e6c472e236711b588c5c461a03c050184651b4671146726c072e036701b580c5c07c0e2288c83608,0xe2288f0380d02c090310cc35936039701b380dac062e03e0581c4511906c1105a9da26c069803c07c17071144741906018c6c10044174c545e53d4b5388a2384c128cc520cba1b84ce2e6b17c4b1380c5334e53b4b50b44d80e5c06ce036b018b80f2148611906c1105ea5c06ce036b018b80f214861190,0xc4993404d02e6c07a0c83008236080220b95500da8072c03a601f43a0c833090300823609a200883192e03a701f43a0c8330d0300823609a200883054e03e874190661a0601046c1344011060ab01754f1264ce198e03b0b172c4d80e5c06ce036b018b80f816071144701906c1105b1b006b803c241f42d,0xcc300823609a200883183304e121d8d259b01b608c9c062e03f05c1d06c1c064164541105b1a229c072e035811e8320cc300823609a200883052e035811e8320cc300823609a20088304c69294a6b36036c119380c5c07e0e23a0d8380c82c8a8220b60b82f11d27099260998549804110044182ac05e43,0x2e0bc47c9b2709825c98041100441729c05ec3c4993384b02e5c07a0c83008236080220c15300d98073403aa01f43a0c8240cc300823609a200883193603ab01f43a0c8340c0208d826880220b95580fa1d0641a0601046c134401105ca7017c4d5264d020c1360bc07615aaa01b500e98072c035c11e832,0x5334b50b44b82f01d858a9806cc03aa01cd00db047a0c8330c0208d826880220c60ca158487634965c0656035c118b80f41507c1906c1c05c1244416c688ab01cd80da047a0c8300823609a200882e536036811e8320c0208d826880220b931a4a539acb80cac06b8231701e8388f8320d8380b8248882d8,0xe5c46d8035c018b88f91646d19471160481804519c9b01cb80db046b82399418b80f01b064184591244417a9701b608d704732831701e0360c8308b2248882f423a1e12b5f36239711b600d70062e23e46d19458120601146726c072e0385c5a362e650760c8314cd2f42f136039701c2e2d1b1760c8380c,0x78483e85a1e0701a058120621986726c072e036c11ae08e0d062e03c06c190591244417a9701b608d704706831701e0360c82c892220bd5600e7006d8035c01e120c0c07d0f0380d02c090310cc33936039701c2e2d1b170683c26c1906299a5e85e26c072e036c11ae08c5c0760c82c892220b53b44d88,0x10cc339360b9705b60ad70562e0be26c992599264499c5989b01cb80e17168d8bc2509b06418a6697a9701b628d71462e03f45d1b0641805b12c53110571ac9b15cb8af01406d9964c99e05e26c072e036c11ae08c5c0760c8380b2248882d52e036c11ae08c5c0760c8380b2248882d558039c01b600d70,0x9b01cb80db046b8231701e0280d8320c22c892220be4d82e5c16d8235c118b82f21c0501b264982591244497cac05ce02f0140789a24c99e2b00738036c01ae00f090626030301f43c0e0340b0240c03] = true := by decide +kernel
def p0_12 : AtlasEntry := (16, e0 ++ [(5,13),(9,14),(7,8),(8,15)], x0 ++ [(5,6),(9,10),(8,6),(10,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 22 14 p0_12 [0xa33245212e03b051ae08e65062e03c07916461124731105eac146b82399418b80f01e459184491cc4417ab001cb88ec106b80384d18b88de1e058120721145419c9711d820d70062e23e478160481c86011464a5c06e0ab85c5cca0f9164629465e85e25c06e0ab85c5f22c8e0314a32d42d180ec2a5b0a9,0x3e058184481c867114671700784830301f43c0b0380d0240e4310cc3252e037055c2e2e0d0784f22c8c528cbd0bc4b80ec246b8231701f22c892398882d4ed12e23b041ae00c5c47c8b23c0b038890390c0228ca62c8ec006b88399518b88fc1707a1687212870114561ac9711b82ae1717c8b23c0b0314,0xc80243df5a03b041ae00f05061a03d07816068180481c8641984419c095b20090f9705d82ad7057068b1705f5384f32cc9339c8933913142eb6175e120f8962709a0661920909701d828d704706831701e03c8b2248e6220bd5828d704706831701e03c8b2248e6220bd36a8ed4472e23b041ae00c5c461a,0x26030301f43c0b0380d0240e4300c4330ce2c84b80dc1570b8bc2509e45918a5197a9701d808d71462e03f45d1ec5b1804b1c453110571a49715e0280f12c49933c0bc4b80ec246b8231701f22c8e0248e6220b55848d70462e03e4591c0491cc4416ab041ae00f0907d0b43c0b0380d0240e4310cc32856,0x248e4308c8208cc228d64b82ec146b8231705e4380a03c8b230492398892f580a03c4b13449933c5820d7007848313018180fa1e0581c0681207218062198652c106b803c2418980c0c07d0f02c0e034090390c0310cc33960835c01e120c4c060603e878160701a0481c86018866193390b041ae00f0906,0xe0581c050134e0581c050135030e0581c0501349981ad40ec197d0b4390a4360e03b0ae8984cc0d5a0760cbe85a1c8521b0701d85740c38c25c0760a35c118b80f01407916461124731105eac146b8231701e0280f22c8c2248e6220bd2e08f0507a0a83c8b2348c0] = true := by decide +kernel
def p0_13 : AtlasEntry := (15, e0 ++ [(5,13),(9,14),(7,13),(11,12)], x0 ++ [(5,6),(9,10),(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 22 13 p0_13 [0xc050a5b0798a6380a154e0e5b0780994b60f0132ab01cb80e9c06b6031701f02c0e0300c8360cc20888268ca5580e5c074e035b018b80f0180641b0661044413462a5c074e035b018b80f0180641b0661044413462aa7072d83cc70142a9c1cb60f0132830ab01cb80e9c06b6031701c8360882d504a9530,0xfd174781c84ca0c29c072e03b011b808f044700c2318ca200883052e03b011b808f044700c2318ca20088305580b52a688258aac07c8b2388a2380c0398a0318a8200882e92e030d11f22c8e2288e0300cc398a0318a8200882f96e10983e4591c4511c0601cc5018c54154401105f0dc2a7072d83cc531,0x114059150401105d29c072e031701f2380c032092330822209a315580bc270152a8896c1e6380e42852d83c072132830a701cb80d6c062e0390491105aa5b0798a63e8ba3c0e42892d83f45d1e072132f45d1e072132a701cb80d6c062e03f05c1e860190491c0661b0441346725b0798fa2e8f0390a14b6,0xe428598a6380e42852d83c072132c072132a701cb80d6c062e03e0581c06019049198411104d1946c191180e529ad380f8160681b0701805114059150401105d2a429c072e035b018b80f018064124661044413462a5c06b6031701e0300c8248cc20888268c5360488c07290d6a0474e03e0681b0701805,0x14e03e4591c4511c0601cc5018c5410044174a601c1a0f916471144701807314063150401105f3916471144701807314063150401105cadc2980730239941f22c8e2288e0300e6280c62a080220be5380f9164711447098060946629065c8dc25b0798a6380] = true := by decide +kernel
def p0_14 : AtlasEntry := (15, e0 ++ [(5,13),(9,14),(7,13),(11,14)], x0 ++ [(5,6),(9,10),(7,8),(11,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 22 21 p0_14 [0x1b848130421184419c5a5d000d4f22dd000d4fa705cb82fa9ca5299a6198e40912672a628596c2cb617588d2c5697e4b93c4c10405380e5c06e023c111e4290c0330c2318ca200882f52e037011e088f2148601986118c651004417aa581f0298e02c5c0a6380b15408e01a8501885410044172b045a9534,0xad85d6c2cb11b58adafc97278982080a601cb00f044790a4300cc288c2318ca200882f52c03c111e4290c0330a2308c632880220bd52e0f81c054b81c054ab05700d5280c52a080220b9652c58d158036c01d408ec1474083ec5b1807210062120541106116e8006a7beb006d8039c01ae00fc1d0641a840,0xa1c0531c850a6c158243f4380a6390a15602ea9c072932670cc70162c054b1409c062e0390541105aaa046d023ac01d828e8107d0b4300e4200c4240aa228c225d00118f7d400da00730035801f83a0c83508037090260842308833895ba00231e34ba00231f4c0b9605f5394a5334c331c81224ce64c50b,0x4cc2a4cd28080220c15602f21c0729326809a05cd80f018050150401105ca09296043cb80e9c0788a23d0e0300cc360a02a09a200883093408c321e6c158643f4380e4265360ac321fa1c072132ac05d5380c52850e10c94b021e5c074e03e4591e870180661a0501504d100441849a046090f360ac121f,0x3c8531c05144c2a806d403a601cb00d704780c0330a2280b22a09a200883190614e039701ac08f018066140541344011060a5c06b023c060198501504d10044182cc4d69b06cd83b8721c04d05c17c8e9384c9304cc2a4a820088305580bc87018a50a2033135a6c1b360ee1c8531c05105c1788e9384c93,0x58a72e88280de01e2b056d82ba811b408f018050150401105cac04740a31701ea2a8ee2b8e0320c033082220ca228d25602db017502b6815e0314a14385808e81462e03d4551dc571c0641806614444194451a4ac05b602ea056d02bc072932670cc531c058931c058b015252a6c1b360f21c04d29b06cd8,0x11f828e8106b8831c41c03908031090348d78069751f0b2385d1a1e8d4f46e203d0541d856184631aca165b0b2e85d6c2eb10f58a7ae882811e2b006d803a811b408f81076e03a041cb80e1c0626030301c020090348d78069751f0b2385d1a1c8d4e46e283d0541d856184631aca165b0b2e85d6c2eb10e,0x8256bc02b98256bc027a6320a299845434ac8c918256bc02bc1434ac8c918256bc02b98256bc027c8298a29184d845a46a898256bc02bc9845a46a898256bc02b98256bc027a6320a28984d845a46a818256bc02bc9845a46a818256bc02b98256bc027c8298a2818050a3c308f00d2e7d600db007502368,0x263a031b018f81c84d06828596c2cba175b0bae9284c6c263a031b018f81442a0a131b098e80c6c063e04d06802828596c2cba175b0bae817a9651d800e810782838101e82a0ec2b0e0280c0200c8220d65600db00750236811d828e810700e4310d120476bc0179a45434ac8c998256bc02bc1434ac8c99,0x4318c42f68f17803ac01b600ea046d023f051d828e810626230311c039080310903494b0bb041e729c90390c1314bd23c5c08eb006d803a811b408f810760a3a0418980c0c0700e4200c4240d252e2ec106b803ce539c86098a5e8de2af0116973eb006d803a811b408ec147408380721006212069284c6c,0x5600db00760835c01f02c0d0240e4318c42f958036c01d408da04760a3a041c0390c423489349a382a8e0bb382ace0bc0b03809aad05800dc0078203d4551c45118c701406018864118441ac0a0ac01b600ec107c0b0340e] = true := by decide +kernel
def p0_15 : AtlasEntry := (16, e0 ++ [(5,13),(9,14),(7,13),(11,15),(13,10)], x0 ++ [(5,6),(9,10),(7,8),(11,12),(11,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 22 11 p0_15 [0x11e088e0184631944011060a670798a6390f02e8ee2893383c87817477132c8781747713217061110f50039801d820dc047c0e0300a0200b0240aa2e88a3193383cc721e05d1dc50a670790f02e8ee2650614e039701d808dc04700c2318ca20088304b80bc045e0354a0374a8200882f5f01380bb045a9,0x3299c1e43e8ba3c0a63b8a2623e4b9304e1374cd36489200882f5e8ba3c0ee265e612e031701f82e0f4320c0248e0370cc36088268ce55288d8076a511b00ec12ad408c6c0740d8300b0350a02a080220ba64c663e8ba3c0c93b8a17a2e8f0324ee2650612e03b011b808f044700c2318ca2008830560237,0x3314c7d174781dc51391ca529f25c982709ba4c912401105f3314c7d174781dc50bd03d174781dc4c9d1e0771] = true := by decide +kernel
def p0_16 : AtlasEntry := (16, e0 ++ [(5,13),(9,14),(7,13),(11,15),(13,12)], x0 ++ [(5,6),(9,10),(7,8),(11,12),(11,14),(13,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 22 12 p0_16 [0x4320c03809833088268d24ce0f16072783f45d1e04ca0c11e258078223c8601c466184631944011060b044790c0388cc308c632880220c15cccb4b8399c1a6350f03b8ba2894b8399c1d43c0ee2e8995300e58078223c8601c4661846310044182a811e0354a0374a826480220b974070380a97a851394b1,0x9882318922a088228d21c45582dac1794c1350a1310a9204892f59d82ec3e8ba390f03b89a5720b58035c01f22c8c0320a0200b02409631084220d24185580dac072e03c8601c071140611504011062c5e267078b0393c1a63e8ba3c0a262c0e4f07e8ba3c0995580dac073e039701b380d3c06b6031701f,0x8830550036801cc00ec046b003906a1006e12062108461106934f0553c16a2a5a5c1b560d21e05d134fa0a601cb00f044790a4300e2288c231880220c15408da04780d5280dd2a0c5200882e5d01c0e02a580a95580dac072e03c111e4300e0388a0308a820088319e05ab816b58239801b8c8ce00708ca3,0x715aac56ab2e0fd174781dc4d21c38ad562b559707e8ba3c0ee298a233852e0e4e078b83f45d1e04d297072703c5c1fa2e8f026a2614ca52809d994a5013d2e0e4e078b83f45d1e04d20c11b16ad8be65998070982629723709601e088f2148601c451184631944011060b044790a4300e2288c2318ca200,0x5580dac0750236811c0380a02a080220ba] = true := by decide +kernel
def p0_17 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,13),(11,15),(13,16),(10,12)], x0 ++ [(5,6),(9,10),(7,8),(11,12),(11,14),(13,10),(13,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 22 17 p0_17 [0x4418a824a6810f3603ab01e2288f4380c0360a02a09a200882e92c08c321e5c158643fc380ec2652e0ac321fe1c0761329c05e0354c52851110c94d021e6c075603e4591e8701806814054134401105d258118243cb82b0487f8531c07614297056090ff0a6380ec285380bc06a9ca4c9a24582581780a9,0x2c8a826880220be4185580e6c06d023c06014054134401105ca6c06d023c06014054134401105cb3135a5c1b2e0ea1d8701341705f23e4d9384c12e4a8200882e5380bd87018a50a1c33135a5c1b2e0ea1d87014c5105c1788f9364e1304b9334a0200882e5380bd8701ca4c99c258172e03c0601405410,0x8002faa91fe264e4ac90005e811db0005f5523fc4c92024c50e0013deb48e0013cc12b60013eaa4798a63f8a2498a1c0017bd691c0017a0476c0017d548ff1327ad238002f408ed8002faa91fe2647001012e0bc058a9706cb83d870134a5c1b2e0f61c053144f30a601b300ea80734036c11e0300cc288a,0x845bcc12b60015e6c118243cce0f814c52144408ed8002fa805f035499798454c22d2e304a76c002bbd6462869718256c002bcd023048765c1d43c0a6288811db0005f580b9c05f03549971850b2e85d7234b91b5c1454c240027b92b24002798256c0027d548f314c7f1448a9848002f725648002f408ed,0x95b0009f580b9c05e6298f0354a272020476c0017f0265c09945434ac8c918256c002bbd691a992304a76c002bcb82304879ac1f0298ac288811db0005fc09991849845a46a898256c002bb92b23151304a76c002bcb023048766c1dc3c0a6288811db0005f580be04cc4c24c50d2b798253b60015dc91a9,0xa47e8ba3c0d5380ee269e614d23f45d1e06c9c0649dc4d20c26c4723239711d800dc0078203cc61180621904111466a46472e23b001b800f040798c2300c432082228cd5600e7006d8035c01c1314c11c018256c0027e6298f02886095b0009f580bcc531e0514500c12b60013ea01798a63c0d5289e8060,0x3e0681604818c621829c01b600d7007c0d02c090318c43054d23f45d1e0701dc4d29a47e8ba3c0d5380ee269c614d239b05cb82fd174781c0771348309a11cb08e46478203cc611c050180621904111466a58472323c101e6308e0280c0310c82088a335c0d02c090304c53049014d23f45d1e0701dc4d29,0x99a501004418cac05f02c0e0266261528cb021da5196043c3232c0879701b380ea1c05118048140541004418ca805f02c0d5380997984d82da0462e0bc47a96a6c9c26099a5010044174ac05ce02f81606a9c04cb8c26c172e0bcc781606c9c0649449b05cb82f81606c9c064932830ac01ce00db006b80,0x702c0e0269528cd021da519a043c323340879b01d4288e030090280a8200882e9c0b0380999184b82d60462e0bc47a96a709926] = true := by decide +kernel
def p0_18 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,13),(11,15),(13,16),(10,15)], x0 ++ [(5,6),(9,10),(7,8),(11,12),(11,14),(13,10),(13,12),(10,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 22 13 p0_18 [0x65b032f09806094662906628e2301cc58b31629605cb80f044790e0300e2280c22a080220c648d360c87a781b3c0f17068d83c86e1c04d0e2268072c03c8701d4601987114061150491544011064a580790e03a8c0330e2280c22a0922a880220c965294e1304e3284c32a49a204892f580e62c62c180a9,0x31e2e0e44c790e02885516263a031b018f17072263c8701341a8ca529c260942549024497aac0924c0ed8124981e0924e043dc08e9c0780c0310a02a0ce200882e90f158324981db0649303c3249c087b811d380f0180621405419c401105d19e2e04753036981b388f0180621dc5019c5410044174478a,0xc83988031890258c421088349300834a1f230548c168d2560721c0671350a0ac01b600e70074083d060194691c8401884811061104461aca701e5294e0300c4384a0304a82a480220b97504b80f21487018071140611504011062be22e00758236c11cc00dc646700384651cc4118c491146b2c4c740636,0xca529c260942549024497cac15b60ae6017d4b5380c52890f1582b6c15cc02fa96a701ca4d19e29c46ce23a981b4c0e7c0780c0310ee280ce2a080220ba23c4b80f044790a4380c0388a0308a8200883158223c8521c0601c450184541004418aac01b600d70070] = true := by decide +kernel
def p0_19 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,13),(11,15),(13,16)], x0 ++ [(5,6),(9,10),(7,8),(11,12),(11,14),(13,10),(13,12),(10,12),(10,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 22 18 p0_19 [0x50236811e0300e3280c32a09a200882e64c12c0b9701c08af29c0601c650186541004418c91a68190f478363c1d2e0e2b078b03c0661344889b01cb80f21c075180661c4501845415449100441929701e4380ea300cc388a0308a82a8922008832550236811e0300e3280c32a09a200882e62c1cc180a929,0x46e0900f5a470009e6095b0009f55236a91a6350fe288811db0005f55236a91d43f8991c0040602c52c0b9701c08ad29c0601c650186541004419491aa8190f278353c1d2e0f16069583c06e1344909b01cb80f21c075180661c45018454154491004418a9701e4380ea300cc388a0308a82a89220088315,0xbad85d7236b6165c112001a5cc7cb00e6707098380c1c088f214860140541004419c408ed8002fa5c1cd60d6b069d03a87f134a989b09000d2fa811b408e5c470e238050150401105c89000d2e63e58073383a941c260e0306b8e4290c0280a8200883393c03a981b4c0ce707098380c1c0280a8200882f,0xe2c0f8135470928695918e408ed800378a8695918e408ed8003796196190f4b83e074134870408ed8002fbc05d40ada057380be04d19c2f04753036981b260d9c4780c03b8a0338a8200882f86e0d80069591f40cb6065f1304a331483334811db0005f233d34a1f160755836ac1a740f8134a98498a165d,0x6729000d2e9be001a5cc9bea006d0035801c088e0190711006112062108441aca40034b98f9601e4290e0300e2280c22a080220cd74c20476c0017d2e0e6b06b5834e81f03509a52001aa6c7f408ea046d023c0601c65018654134401105caa62a046d023c060140541004417496196a50fd382e570a95c2,0x6691f43c0d4380ee26962839601d022f21487018071140611504011066cdc1eb4b8600bdc34ac800be9a46cd23e06a1c04d1eb231c383d845a5c383ea9706003b52e0c007c101e6308ce300a832082228d24181b85600d9716b803ce7218262982380a40034b98f9601c088f214870180711406115040110,0xe4318c43053803b041ae00f8160681207218c621829611c0c8f040758e6298c2280c0310c82088a34995c2a570b4512f0350e03b8ba269d4140cb6065d820c81c86098a60920297074d236691f0350e03b89a52e0e9a46cd23e06a1c0649dc4d20c2e04750236811c260e030700a02a080220b96760b4d23,0x6cc03c4701804814054114401105f21b06d80b9c05cc380e5264ce180b18b0702c0d43809a702c0d43809a8985402da017c0b0350e0269e61502b6815ce02f816070134e309705f02c0d4380c92692e0be0581a8731b0701925148c25c17c0b0350d8398e0324a28984185600e700760835c01f02c0d0240,0x700740836011c039080310902208a3494c039601e4290e0300e2280c22a09220088335209aca26b4c0384d1b608f01806214054114401105f2662a04780c0280a822880220b99b8436048c8799896b046d8236601f2380c0260a02a08a200882f90d836c05ce02e61c06294287086c19190f3312d608db04,0x4382360c8c8799896b046d8236601e2380c0240a02a09a200882f8d80b46c1ce02ee1c072932670c058c9829806cc039601e4290e0300e2280c22a092200883394b8b65c5c8b2d459784c0304a33148333873150236811e0300a02a08a200882e4d023c06014054114401105cb025520954a255ac01b600e,0xe5812a904aa512ad600db0073803a041b008e01c84018848130451a4a601cb00f2148701807114061150491004419a904d65135a601b608d134780c0310a02a09a200882f9330d023c06014054114401105ccdc11b024643ccc4b58236c11b300f91c060130501504d1004417c6c05a360e701770e0314a1,0xd02384c1c060e01405410044174928700116f8a8700116f4b8700116fac11b608e5c470e23dd91e0300a02a080220be1b81c0040602c4c54c036601cb00f2148701807114061150491004419ca5c5b2e2e4696a34bc2601825198a4199c398a811b408f01805015045100441726811e0300a02a08a200882,0x60015d9707c0d4360dc28a4614611691aa26095b000af3611691aa26095b000aecb83e06c1a866145130e30a165b0b2e85d6c2eb9c01d03054612001a5f3612001a5f50236811cb88e1c4780c0280a8200882e848006e4adf58236c11d4e0da706738384c1c060e0140541004417c370480adc1b6e0ea046,0xa91820476c0017d602db017c09a89820476c0017d402da017c09a49434ac8ca18256c002bc5434ac8ca18256c002bcce0d6b07c0d8290a2a1849434ac8c998256c002bc5434ac8c998256c002bcce0d5b07c0d8290a299879820476c0017d602db017380be04d28c22d23548c12b60015e6c22d23548c12b,0x46d02384c1c060e01405410044175370825198a419749b28e1802f7ad2e1802f70d2b2002fa5c1d348d9a47c0e026a8e1464dc3005ef5a5c3005ee1a564005f4b83a691b348f81c04d4dc0dc2b006d8039c01d820d700790c1314c11c020476c0017f0268811db0005fc09a99820476c0017d602db017c09,0x2b006d8039c01d820d7007c0b034090390c6310c24b08f040798a6308e0280c0310c82088a35991c2a470b4112d348f8174701dc4d4ea2b016d80b9c05d022f040798a6304a0394c52088a359d516083e0581a0481c86098a609202e04750236811c260e030700a02a080220ba5c08ea0] = true := by decide +kernel
def p0_20 : AtlasEntry := (16, e0 ++ [(5,13),(9,14),(7,15),(11,12),(12,10)], x0 ++ [(5,6),(9,10),(7,8),(7,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 22 14 p0_20 [0x72e03a701ad80c5c06262380641b044193268168a9c1cb60e0942ab01cb80e9c06b6031701e0280f0340c8360a233088268be5580e5c074e035b018b80f81a0641b0511104d16a9701d380d6c062e03e0681906c144441345aaac072e03a701ad80c5c0704c0320d8220c58a054e0e5b07049941841324a9,0x6062e031991ea2a8e0340c8360a2220be5580e5c074e035b01cca0c5c062623c0601906c104441929701d380d6c07328317018988f0180641b04111064aa7172d8b8a669ca7696aab01cb80e9c06b60342c18b80d01e0731906c1105518cab01cb80e9c06b603968198c0c5c061623c0771906c1105eaac0,0x2220b55580e5c074e035b018b80f0180641b050904441949701d380d6c07038344c18b80f6158701cc641b0441d45f0a42b006b803c111e0350f0300d02c090280823288a220cd2e00f044780d43c0c0340b0240a0208ca2288833556039701d380d6c062e03a0641b0511105ac9a2ac072e03a701ad80cc,0x5b058b82f294a649b2449345eaa7072d83cc50c502a7072d8332f30ab01e0280d0360c0320a2208b224880220ba4b80c344780a0340d8300c8330a2208b224880220c25b84260f0140681b06019051104591245510044184370ab01cb80e9c06b6031701d0320d8288882d52e03a701ad80c5c0740c8360a,0x80e5c074e035b018b80e41b0621105aac2475603c4c1cb80e9c06b6031701e4290c8360882b8c6552ada957538b96c5c5334e53b4c42d42d04f1538396c1e62852d83cc50aac072e03a701ad80c5c0680d0390c03a8c8360cc220922a8ca4b80e9c06b6031701e0358e2320d831088228b55582e5c174e0b,0x9226410062112469a4ab01cb80e9c06b6031701e5294e0320d8310882a4b56d05580e5c074e035b018b80f2148601906c11062c5e2740756034d01e0280f22c8c0320e6240a8200882e98a0b9345e5294f22c8d5304e9284c92e86e153036981ce80eac072e03a701ad80c5c0720d8310882d4d3039d01d5,0xd6c062e03c852180641b044114632ac07c0d03c8b2388c0320e6240a824880220ba62a2c4c17c0e13c8b2300c8304a1324ba1b85032d8197538b96c5c5334e53b4c50c45582e5c174e0b5b058b82f294a649b24497aac01ae00f010780a03c0d02c0903208031096220d25602d70178083e870942789a258,0x8c0320e031898200882e56e03ac01cb80d30061a23c451180641987018c4c10044184ac01d580d300788a2300c8380c626080220b95b85c08eb00709834c01e2288c0320e0318982a880220c24982f1516960be2711446098a76972370a651b328ea7072d8342868168a9c1cb60cca5b066556039701d380,0x6c91266a9306c983ab01cb80e9c06b60317018d88f11906c1c84417c298a651b328ea7072d8343340a9c5cb62e299a729da5aab0074b036581d580e5c074e035b018b80f4150641b04417ca5c5b2e2e9956ccaba9c5cb62e299a729da5f09e2b00756034c01e2288c0320e031898200882e556034c01e228,0x6698a41972370ab01cb80e9c06b6031701e2288c8360882d50d156034c019808f9164701c451180641cc63100441749305e2a2f9164729c4511825198a41974370a651b328ea7072d83426651d4e0e5b0684b823c101e2288f2310d2308b2248cc208ca3208a359560b9705d382d6c162e0bcc7294a60992,0x20c252e2d971794e2288c0320c1334c520cc21c05580f01c451180641404118c4c10044172c071144601905010463130401105cadc072e030d11e0388a2300c8330a0208c626080220c25580f01c451180641404118c4c10044172b70b811c260f01c451180641404118c4c1544011061329c45118064182,0x5580f014071144601907310463124401105d25c061a23c0501c45118064198731046312440110612dc2130780a0388a2300c839882318922a880220c21b85580e5c074e035b018b80f1144641b04416a9701d380d6c062e03c4511906c1105aa5c07a8aa380e2288c0320a0208c6260802] = true := by decide +kernel
def p0_21 : AtlasEntry := (16, e0 ++ [(5,13),(9,14),(7,15),(11,12)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(12,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 22 14 p0_21 [0x4a701cb80c5c07c8f0340c8248a22209a2d5580bd060952a68a701cb80d6c062e0382601904911062a9c072e035b018b80f01407a1a06412478130661104d17ca701cb80d6c062e03e868190491e06c1104d16a9701ad80c5c07d0d0320923c0d82209a2d5580b826a952a8914096c1e43049941841324b1,0x324c5334b91b84b60f218250a9c072e035b018b80f0140781a06412451198441345f1b068460394e6b4e03c0501e06818064160411704910044174a78a701cb80d6c062e03e06819049144441345aa5c06b6031701f0340c8248a22209a2d4d8142301ca635a811d380f01e0681806416041170491004417,0xa06c18064144411644910044172b70ab11b588e9c473803a46d1846514040160481044519ca601cc08e650740d8300c8288822c8922008830530239941d0360c0320a2208b224880220c1116c80d2e7d588e700748da308ca280802c0902088a3393283a06c180641826498a66982380a701d0360c0320c1,0xe03a06c18064144411644910044172a06c18064144411644910044172ac01d020fa168781c06818050100581206611867298070683a06c180641444116449100441828341d0360c0320a2208b224880220c15600e81060603e8781c06818050100581206611867297170683a06c180641826498a66982380,0x72e0bc8689b2609925110459124409126129706cb83e2709a260952a80ac01ce00e810626030301f43c0e0340c0280802c0903308c339560ba26c9826494641966499024499c998a5c5b2e2e81b060190609926299a609b147e8ba340d8300c8298862d8962b880220d652e0d97074cdb30ccb2a55007014,0xd6c062e03e0581c06b1c464124621104516ca701cb80dc046b6031701d0390c03a8c8388cc220922a8c94b80dc046b6031701d0390c03a8c8388cc220922a8c95382e5c16e0cb5b058b82f294a649c6449345ea5b0790e62862812d83c84cbcc29806cc039811d0360c0320a2208b224880220c25300d980,0x240a824880220c25600e81060603e0581c050180721006212066118690e03916471180641cc481504910044172b70a601cc08e6507c8b2388c0320e6240a824880220c2116c80d2e7ce00f816070184651c84915448104451a4380a701f22c8d5300c8304a3284c92e46e12d83c873142c873142a701cb80,0xcc11c05380f11446019060946629065c8dc25b079099642654c036601cc08f916471180641cc481504910044184a5c5b2e2f91646a980641825194264984a5c1b2e0f89626a18665954a80380a701f22c8e2300c8398902a092200882e5c8b2388c0320e6240a824880220b95300e0d07c8b2388c0320e6,0x288c0320c128cc520cc11c062288c0320e6208c624880220b95b85588dac474e239c01e0280c2328e4200c424082228ce5300e60473283c451180641cc4118c49100441829811cca0f1144601907310463124401106088b6406973eac473803c050184651c840188481044519c9941e2288c0320c128cc52,0xcb83c25098665952a80380a701e2288c0320e6208c624880220b962288c0320e6208c624880220b95600e8107d0b4380a0340c039080310903308c3394c038341e2288c0320e6208c624880220c141a0f11446019073104631244011060ab00740830301f4380a0340c039080310903308c3394b8b8341e2,0x10463124401106129806cc039705e4388a2304c93988231892204893094b8365c1e1284d1304a95405600e7007408313018180fa1c0501a0601c840188481984619cab05e328cc1324e720cc724c81224ce4cc52e2d971788a2300c8304a331483304d8a3f45d1cc53180641c4431844b15c401106b29706,0x14c036601cc08f11446019073] = true := by decide +kernel
def p0_22 : AtlasEntry := (16, e0 ++ [(5,13),(9,14),(7,15),(11,14),(14,6)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 22 13 p0_22 [0x1c4511106511460a81462e0390601c4511106511460b314c6a1c05017477164a8701405d1dc54b01405d1dc5484555ac01b600d7007c0e0280c02c090310822a8ba228c666350e0280ba3b8b154380a02e8ee2a58a16023a0518b80f0190601c451110451821701d5340dd240e820488314bd7c05139499,0x9856c01ae00f0107c8b2380a02c090200c83108a220d26285808c5c07c0b0390c0320d0388903a0883366d153039301e2a0d31a07d1745924c078a83a07d17454a70072e034c01d380f81607a18064198681404c13440110692a7072603c541d03e8ba2a58a02d1c8b23d0d1390a16a05808e81462e03906,0x15449818b80cd84788f02c0c8350d0310903a0882f42e033611e23c0b0320d4340c4240e8220bd722c8e4285c8160231701f02c0e4300c8340e2240e82208a339e45ab916b60835c019a00f118068120721884315044114690a609c062e03e2589c4641a8541884416a90a4a5c0f5383e0681f45d1dc552b,0xd4c0fd174531dc593d425c074e03e4591e0581e860190661a0411b84d100441aca9c1fa2e8c13b8a914b02d087aa457d585756166c064e031701e2320d42a0b0220b6a2814b02b087aa457d485752166c064e031701e2320d42a090220b69a8628722c8f4390a1323d0e42856c03a641c9c8f01407d17477,0x2a707e8ba3b8aa569ca8d03a981a63e8ba3b8b2a28568cb0d03a981a63e8ba3b8b29a8715aac56a] = true := by decide +kernel
def p0_23 : AtlasEntry := (16, e0 ++ [(5,13),(9,14),(7,15),(11,14),(14,8)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(14,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 22 12 p0_23 [0xc0320cc360902a09a200883495383c501c9a0fd1746a152c50278b011d028c5c0790c0320c2330883288a30540a31701e4300c8308cc220ca228c15cc8a98d0390d4290ee2e8b250390d4290ee2e8a95808e81462e03c0721806418466110651821701e2354d0374903a088264b56c0743909979841314a1,0x144601247319443150441146906205c17c4b1394c9350d131091224bd485252e07a9c1e83e8ba380ee2a95cc2b600d70078083e4591c05016048190401884b110693142c0462e03e0581c864180681c4481d04418b178a981e280e4d0698fa2e8d42c98a039341fa2e8d42a53a039701d380d3407e0b83d0,0x41844111065114609700780838141e0280c035090370c2200c82108834942354b81d846a9703d450a80e4290bc2e8aa7d05808e81462e03c0721486019061104441946085c0788a2354d0374903a088214b56c074390996426560231701f02c0e4320c0340e2240e82208a319e45ab916b63235c119800f1,0x240e8220b6615aa856ad4e0fd174771485531a30ad542b56a607e8ba3b8a6290b253454e0e4c078a83c87d174552a7072603c541e43e8ba2aa2a14ca52c09d994a5813d4e0e4c078a83c87d1745531421717ccb3320c5324e9394b50b45808e81462e03c85218064184411106511460a81462e03c8521806,0x5c07c0b0388a2320d0] = true := by decide +kernel
def p0_24 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,15),(11,14),(14,16),(6,8)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(14,6),(14,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 22 17 p0_24 [0x341380c5c07a0c1320c02a088315368a9380d6c062e03e4591e8681d0641e0541104d16c824d60d35a5c1f83a0a941a6b4b83f074152a581c1354e52c5911368ad608db0464e031701f4340e8320a83c0d82209a2d9049ac1a6b4b03f0531d058a0d35a581f8298e82c54b83b045c1354a95448a06430499,0x380c5c0780a03c0d03a0c82c8a8288cc2209a2f98a04e031701f0340e8320a828888268b50b80f81a07419054144441345ab3135a5c1e4340e8290aa5608c9c062e03e0681d064144441345aa9607a0c1394b16346626b4b03c8681d0531485905c07c8f0340e8320cd2a0a22209a2d54b83b045e8304a95,0xa63f8b244c8140037b4a7140037b08b740037d548ff152694e28006f6116e8006faa91fe2a4501241830011ef39430011ea1a5d0011f5523cc531fc59248306001bde7286001bd845ba001beaa47f8a93ce50c0037b08b740037d548ff152180080c860942a5c1e4290e82a94b03c8521d053164f506c119,0xb2308b740037d4e0f0953150920c129dea1a56e8009769426408ef50d2e80097a24d6a60750a6280b2308b740037d4e0ea9c254bd4226408e56a8695ba0025de7120c12b5434ba0025e8935a981d0298a42c8c22dd000df5383c26a98254b54309c6729ce60a2640a0023da538a0023d434ba0023eaa4798,0x740047d4c0f314c7096516050d2e8008fa981e6298d5384b27b02869740047d4c0f314c709aa60964d606116e8006fa9c1a954e0d4a26094e2449434ba0025de7284c8928695ba0025e0935a981dc298a82c8c22dd000df53835325092047284d150d2e80097694e241a2a1a56e80097824d6a60760a62b0,0x401146411066a171780c0314a0200c114054e0e9a478a83f45d1dc552a7074d23c541fa2e8d53b8aa7a854e0e9a478a83f45d1a2609dc55314246476003a0418b88f31a46518470140451904419ab001d020c5c4798d2328c2380a0228c8220cd42e2f81a0629604818218050d2e8008fa981e6298b22869,0xc98264964a9c1b4e0e970744d9304c92a58a160a3a041f0380d0300a0200b0240c15020f81c068180501005812060aa7074d23c501fa2e8ee2a95383a691e280fd1746a9dc553542a7074d23c501fa2e8d93b8c92a98a12323b001d020c5c4748e6308ca30080228c8220cd5800e81062e23a47318465180,0x40e8320a8260882d9538369c1d2e0d4c9405c07c8f52d4e8304c8300cd2a08222089319538369c1d2e0f0953150e9055a415990549c062e03a87416464180541404c110632a706d383a5c1d5384a97a80b80f91ea5a9a2681d06419a54144441125b2a706d383a5c1e1354c12a5aa153036981d2c0f31a26,0xa9c1b4e0e9706a9d28ab4a2b328a9380c5c0750b23] = true := by decide +kernel
def p0_25 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,15),(11,14),(14,16),(6,15)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(14,6),(14,8),(6,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 22 13 p0_25 [0x171794c8314a331431190e628598a15808c9c062e03c87418264180541c44411463246990643d380d9c078a83a5c1e0360cc2a8311602327018b80e81c874180641d4541c466110491546489c062e03a0721d06019075150711984412455192b0659382c5c1794a53a4c92a4e32249a2f590e62862819099,0x40636031e2a0e97072263c0550ea09c162e0bca529d2649524497aa40924c0ec8124981e0924c043d808c9c062e03d0641c0541884411c5b31e290649303b20c9260786493010f602327018b80f4190541c0621104716ca78b011d4c0da607652327018b80d9c47a0c82a0ee310882d84f140cb6065b82ae,0xd81069703c11ab4682e8380b8338aa8505820d70078023d070140601a0481c86518869184441186b2c0164e031701e5294e03a0c82a0e1310882a4b56d05808c9c062e03c8521d064180541c44418af88b001d8c8d70466003c4511a46012473194431146b2c4c740636031e2a0e96072263c05912a2c4c7,0xf294a74992549125f29607d4b538ca3304e52c98f14b83b045f52d4e328cc12a94f14e236711d4c0da6073a03b2919380c5c07a0c82a0ee310882d84f1602327018b80f21487419060150711104518a27018b80f21487419060150711104518ab051ae00f010780a034090398c8200c42588834940834b81,0x27058b82] = true := by decide +kernel
def p0_26 : AtlasEntry := (19, e0 ++ [(5,13),(9,14),(7,15),(11,14),(14,16),(6,17),(6,18),(8,13)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(14,6),(14,8),(6,8),(6,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 22 15 p0_26 [0x918ab0259380c5c0788a23a0c82a0e32209a2d6481602b27018b80f29d06099060150719104598c91a60190f46836341e280e970790dc320aa1445828c9c062e03a0721d0751906015071198441544919227018b80e81c8741d464180541c4661105512464ac0964e031701e2288e8320a838c88268b58a0,0xbd0b41403ce50c0047a869740047d548daa4698d03f8b2308b740037d548daa4740fe2a430010190a1580ac9c062e034a7418264180541c64411665246a80643c9a0d4d078a03a5c1e4370d82a852160c327018b80e81c8741d464180541c466110551246289c062e03a0721d0751906015071198441544,0x53184e328ce7284c10a00095a87c8e0e1307018327018b80f214860190541104519c6116e8006f9a41a700f21a06e1fc551a6268140012bedc469a03a7118680c5c0788a2320882d42800256a1f238384c1c060c9c0752831701ae390a4300c82a0883393803a981b4c0e13070183270198e0c5c0720a822,0xf06eae280f2155468918253890d6116e80077898253890d6116e80077834d6a7078a03c85531a1845ba001bed0175383c6519825529a2d04753036981d948c9c06c9831701b388f4190541dc4417c1687400129c4fa065b032dc1570b8bea62946669845ba001be46786943d4e0f140754834e01fc2a8d30,0x95b37c0012b5137d808d70078083c0501a0481c44019062114441aca40012b50fb0119380c5c0790a43a0c0320a838888335b30c22dd000df53839a41a700f21a06e154a400134d0fe011d832c9c062e03c4511d064150719104d16a69827018b80f114474190541105b2a11a9703d0a2d4e076145a9c0,0x81dc552c50760234c018600c5c0790a43a0c0320e2314883366d0f395a100ded094e200df5383a691b348f150740aa3ce2434307a0472b4307d52a0c0076a541800f60031711e6328a83388a320883498a02d10b8be07398a5098848182180a40012b50fb0119380c5c0790a43a0c0320a838888228ce520,0x212060ac007408381918b88eb1cc531846510045190441a4a145a9c0ec28b5381e8a05c501e4340ee2e8aa6d05032d81970b8b8a7210062182280a9c1d348d9a478a83c8681dc552a7074d236691e2a0f21a0609dc553142c047098380c19380c5c0788a2320a8220b54852d2e07a9c1d348d9a478a83e06,0x2a706d383a5c1d02a9538369c1d2e0e8155150a9c1b4e0e970740e1284aa7a854e0da7074b83c651982553542a706d383a5c1d0304c92a953036981a540e960740e6304c92ca4a153036981c540e960740e6304c92ca2a18a160a3a041f0380a0340c039080310903054083e07014068180721006] = true := by decide +kernel
def p0_27 : AtlasEntry := (19, e0 ++ [(5,13),(9,14),(7,15),(11,14),(14,16),(6,17),(6,18)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(14,6),(14,8),(6,8),(6,15),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 22 14 p0_27 [0x190541c44412466a09c04643ca26b09a327018b80f01447419054188441145f16609c062e03c474190541104516b36898cd66625ac119380c6c062e03c4511d064140541104517ca581c8330a1304e52c58d1319accc4a4e031701f2388a23a0c82a0a026088228be52e0ec11720cc284c12a54d190a18a0,0x29707608bb05099860952a68c850c902c0464e031701e0280e4290e8300c82a0e22209233922cb7055c2e2d459784a1394c8314a33383304e031701e2288e8320a82208a2d42e03c4511d064150441145a827050443e44aa512ad820d700780a0300d0240e4310822208a349602327018b80f01c8521d060,0x30451a4b0119380c5c0780e4290e8300c82a0e22209233504e02321e513544d19380c5c0780a23a0c82a0c42209a2f8b304e031701a23a0c82a088228b59b44c66b3312d608c9c0636031701e2288e8320a02a088268be52c0ec1426618272962c6898cd6662527018b80f91c4511d06415050130441345f,0x1800477db88d30074e230c018b80d764788a23a0c8220be0b40c00406428485602327018b80f0140721487418064150711104919c91a5b82ae1716a34bc2509ca6418a5199c19827018b80f114474190541104516a1701e2288e8320a82208a2d413828221f225528956c106b803c0501806812072188411,0xcd02394268a86974004bd4c0e2a0740c8290b28a86a861284e328cd0300c15102800257cd02800257db88d34074e230d018b80f1144741904416c14001694efa1c1b0e0e13070183270198e0c5c0788a2320a8220be0b414052e0d9707098380c19380c5c0788a2320a8220b648c1800477c4c180047795a,0x4e0f094255246094e2451434ba0025e26094e2451434ba0025ea6069503a86e14059514246094e244d434ba0025e26094e244d434ba0025ea6071503a866140594d43d41845ba001bea70784a1304aa5102394269286974004bcd02394269286974004bd4c0d2a0740d8290b29285102394268a86974004b,0x29465b268a34201bde72b4201bda129c401bea7074d236691e2a0f2155468a226d0806f79cad0806f684a71006fa9c1d348d9a478a83c8554da05a21717c0b0340c5390c4240c10c0308b740037d4e0d51845ba001bea706aa6a0c22dd000df5383c2509552506116e8006fa9c1e1284aa8a8308b740037d,0x48184b001d020c5c4798a6308ca30080228c8220d650a0d4e076141a9c0f4102d4e0e9a478a0374771553a83405d822c5c4784a1398a6304e531480228c8359b510b8bc050180629c840188608a02c047098380c19380c5c0788a2320a8220b65808e1307018327018b80f1144641504416d3687055c2e2e,0x2c1474083e0581c0501a0601c840188] = true := by decide +kernel
def p0_28 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,15),(11,16),(6,8)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(11,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 22 15 p0_28 [0x44ab50231b01e0280d0300c82a0b02e0c4200882e98f12e031701f4340c8248f0370d82209a2d42e03e868190491e06e1b0441345aa6511a043b44ab50231b01e0340c0320a02c0d42e080220ba5608e5c062e03e868190781b86c1104d16af070982689d058b1a27017608b826a952a891409705c930499,0x45c124401105d29e25c06b8235b018b80fa1a0641e06e1104d16a5c11ad80c5c07d0d0320f037088268b5560508c0720d56a04780d0300c83c0b0208b824880220ba4b80d6c062e03e47a1a0641e06e1104d16a9c05f8304e82a54d104d1354e52c59112e031701e0280f4340c8248f03709833088268be3,0xc0320a82c0b824880220ba63c4b80c5c07c8f0340c8248a22209a2d558142301ea0463603e068180641c0581045c154401105d341826894858b1a27017608bd060952a689701ae08c5c0720c130092220c54b80d704636031701e0280f4340c83c0dc33088268be560d08c0720957014068180641e05810,0x9a2d4b8231701f0340c8248a22209a2d558239701ae08c6c062e03c0781a06414049144441345f2b0684603998aa3603c0781a0601905016041170401105d29e2b0472e035c118b80f81a064144441345ab4182689ca58b1a25c06b8231701e03c8f0340c8248a0288982209a2f8662ad408c6c0780f034,0x190581045c124401105d2b0472e031b018b80f0140781a06415049144661104d17ca045e4290e8344b16384b80d380670231701e8380a03c0d0320a233088268be4e02ec11790a43a0aa53c65294e9340c0320c1324c5334b95098f2148741dc55321487418658b1c0dc25c06b8231701f0340c8248a222,0x851104591244011060a81b06019062144411644910044182b601cb00f190732830d51d0360c0320a6218b625880220ce5632e89b26099251906599264091260a602f14789839941d0360c0320a6218b6258ae2008833940d8300c8310c1324c5334c12405336cc332cb16381b84b82e498250b0140781a06,0x7cca8e91b461194521085a12856104451a4480a46d184651826498a6699aac11c8c0cac4740d8300c8390a2208b224880220c24caae99b66199658b26126281b060190609926299a5ca58073283dc571a06c1806414c4316c4b1004419ca585b2c2e650740d8300c8304c9314cd3389315c03a06c1806418,0xb2a95009013803a46d1846514040160481044519aa46d1846514040160481044519aae01d300e46063623a06c180641c8511045912440110612581744d9304c9280802c090204893359315c0380c1d0360c0320a2208b224880220c24b08f194732a30d41d2368c2328a4210b425082228d24c038695c093,0x48188421106930055c41572055cc1569b074b836ac1b2e0d542825807408ba06c180641c451184411004419b370a045f1384d1304b16385700db8074c03a06c18064144411644910044184ae01b700e89b260992519065992640912612602a616d30ba601d0360c0320c1324c5334c2570adb8574cdb30cc,0x601d608e81b06019062144411644910044184b601cb00e044740d8300c8330e2288c220880220ce5608e89b26099251906599264091260a602c44709838111d0360c0320e2288c220880220ce5300e81b060190621826498a66982480a06c180641444116449100441725801c088f81c0681806414040160,0x51826498a669aca5c1b2e0e65574cdb30ccb2a95507514c036601d0360c0320c1324c5334c15620e70072c03bc01f0380d0300a0200b0240883308c2a0ce5782e89b2609926294641966499024499c998a5c1b2e0e99b66199654aa0120281b0601905110459124401105cac18064144411644910044172a,0x806ce031701e82a0d0320a2220b65b00e5c06ce031701e82a0d1340c8288882d98d16b83a5c1b2e0ec11784d5304aa5345b00e5c0763233601b380cc6062e031991e82a0d0320e6288882f82d144d9304c928c832cc93204893053014c236611cc00e91b4611945010058120411146b29716cb8ba46d1846,0xa601b300e81b0601905110459124401106129806cc03a26c982649444116449102449849701d0360c0320cb388a23088220088359886ae41ab986ad2c0e9a06cb03bc5952a31055c81573055a581d340d960778b29d4ac052e0d9707608be2709a260952a80b601cb80cd] = true := by decide +kernel
def p0_29 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,15),(11,16),(6,14)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(11,14),(6,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 22 13 p0_29 [0xc0320903408236092200883052e03b091b380c5c0760da390c83009828888328963196462e6c6b4b036581e8280aa398b27c460c8f91c460992689ba6c99a4091260aac75aa1d69a074b036581e83b0e62c92e03f46d18064196681b86c1984011066ce02c117a0ec3b8e62a5501382b8250a1c270174499,0x62e03e471190741a8501104316caa8972545d06a14296c1d2e0f41dc73152f50a045c3304b16385380d9c072e03b091b848c5c0790c8300e628888328963194e032521d9c064a43e03a0a03b8e62a94e0367018b80f11906a92462120541a8441545ebe230647c8e2300c8240d0208d824880220c172388,0xc0320e6318822008832942b4cca1d85699943cb0d33287d06a144490a065b032e49968d8b85c5f5314a32d55803ac11d2c0e5c062e03e45919068124481504417c6655b2e2f9164749aa6418a649465f09e38962741a86594286816896c1d2e0f41dc73152a5c1e83b8e62a4c0d02301e2935ac11cb80c6c,0x883288a3194b83b045d0384d1398a954052e0e701750a16a00b82f118060904401105cab0472e031b018b80f916471190741a8621105b2b0472e031b018b80f916471190741a8621105b111c5ac11b300f064780e2300c8310902808226080220c2ab44e02f8962741a850a1a2580698038111e0390a4350,0x80f91d071190481a04416d260a5c1d822f19a273152a80a5c1d42860814e036701cb80ec046e0231701e4320c0388cc220ca228c652e0fa96a68182731aa552a2198078323e4681c46019048140411304011060b0647c8d0388c0320902808226080220c16612b2e03b011b380c5c0768e4320c0260e2330,0xc046ce031701d0390c830090288883288a3194c030a01d70078083e870140601a8481c46418440194621106b25c07602367018b80e81c864180481444411462be22a625cc4d694c5a581ccc0f3154592a2391a27298264122549244490044182ab1565a073303a581ec398b27394b48aaa4aab2e035c118b,0x198078323e4591a0711806412041124401106125c07602367018b80ed1c8521906013071144441944518ca5c1d822f8962709a273152a80a5c1d428550a14b80e] = true := by decide +kernel
def p0_30 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,15),(11,16),(6,15)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(11,14),(6,8),(6,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 22 14 p0_30 [0x120541244011060b20959701d808d9c062e03b47219060130611984419445194a5c1d822f89a87318254aa005c17c8e5304c833480220b96884b2a1ad608e5c062e03e4591c4641a049120541105b3229596c1d2e0f61a8771cc54a5b074b83d86a1dc73152a045d428cc32c58e1380bc273142e409c0599,0x80ed1c864180541846611065114652b046360be472982641885419a4490044182a045f1350e6304b163861398a18205380d9c072e03b011b808c5c0740e4320c0388902a088228c652e2d81970b8b65c5e5294d5320c5324a3318310cc03c191d83c8e2300c8260902a092200883058323b0791c4601904c,0x1794c5324a5318311a4a93c8e5304c82a0cd22480220c16516b2e03b091b008c5c07a0a8390c8300c6330883288a3295012e03b091d008c5c07a0a8390c8300c6330883388e3297322d2e0d970723a3486a15455364260391c460190481246310044172c460190481246310044172c82565c0740231b018b,0x800f064788d2300923b8ca3188a3383112e03b011b808c5c0740e4320c03a8e2288cc220922a8c95808dc0462e03a072190601d471144661104915464a5c1760cb70658b82f294a649c6519124d17acc50c5025c07602367018b80e81d0541c864180481c4511104518ca5c5b2e2e6716c0cb9701b82ae17,0x314311c8b2354c0320a3324b95700f916471180641884815049100441849601e320e65061aa3ec5b1cc60190711205412c4011069260313073283ec5b1cc60190711205412c57100441a4480e2589a86199658b1c0dc33142429701d808dc0462e03c864182601c4511104518c6711ce08eca46b82347119,0x52190601c4511104518cb801ce00ec1467003c041e0280d0240e63208031096220d64b80ec0469c031701e8390a4320c0388a2220c57c44e00f91e0581c0611947212455120411146931516260be4781606119460942649a4c541ccaaf99ea5a98665964ca04a0a5c5d032d8197270bc5c5b82ae171714a3,0x46019048124401105ca98075823e4591c4601906212054124401106129807c8b2354c0320c428ca1324c2240722c8e2300c824092200882e4b0038111f02c0e0280c0320e2200c2240c4210883592c03a045f12c4e1300c8388902a082200883468e1408be2589a85098258b1c25c0760234e018b80f41c8,0x12e03b011b808c5c07a0a8390a4320c0388a22208a3194b8b65c5d032d81972e037055c2e2e418a5198c188e4591c46019048124401105c991c] = true := by decide +kernel
def p0_31 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,15),(11,16),(6,16)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(11,14),(6,8),(6,14),(6,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 22 12 p0_31 [0xcb80e9c062e03e4681c4641884c120541105b4d829707608bc67318254aa005c17c8e5304c824880220b94a2d8328796c1cce0e9707b0ee398aa08d023087e72969155a701d608e5c062e03c4641a049120541105b5142b04794e2300c1310912a4d422480220c15022f19a273162c7099c1a1304a143819,0xe12e03a0118b80e81c8641804815051110651146329c061403d808d700782238041f4380c028090350c830880310883592e03a0118b80e81c86418048150511104518af8891b05190f5312d298b4b8399c1e62a8aa64451394e2300c1244a92088920088305562accc0e5a074b03d07316419606610fc752,0x41944b18cb23173635a5c1b2e0f414073154553e22970750c128510188c032082248c6200882e5033ad560dab074d83a5c1cce0d970798aa2c00e044780a0340c0320e2200b4240c4260883350223c0501a060190711005a120621304419a9601d022ed180641c4511846610044193270a045e1344e62c58,0x1106711c6324c85a5c1b2e0e474740a02a8aa7c44c052e0d970733839c05a16a062300c82089231880220b94032082248c6200882e54b8399c1e4350a26612b2e03a0118d80c5c07a0da320c02a0e2330883288a319a8158231b05e9388c0304c420889200883052e031b018b80f21d06d19060150731444,0xae08c5c0788e82a0c4240d5350882a8bd7c452e0d9706860812e03a011b008c5c0790e82a0c8300e2330883288a319904aa02ab4b8365c1cce0e815455322329d2549c4601825019a4490044182c82d65c07612360118b80f21d054190601cc6611065114632a025c076123a0118b80f21d054190601cc66,0x65294e92a4e2300c120889200883094b8365c1d822f194661982552a025c076123a0118b80f214874150641807314c4419c4718c980a5c1b2e0e670684cb8399c1a14b80ec2462e03c874150641807314c511106512c633437550dd701d0501dc731649701] = true := by decide +kernel
def p0_32 : AtlasEntry := (17, e0 ++ [(5,13),(9,14),(7,15),(11,16)], x0 ++ [(5,6),(9,10),(7,8),(7,13),(11,12),(11,14),(6,8),(6,14),(6,15),(6,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_32 : verifyLeaf 22 16 p0_32 [0x98a4199c498ae01e2288c0320c43988224880220c162288c0320c43988224880220c15b00e58078c83994186a8f314c601907110c6112c40110672b197214bc651982649064990244982980bc51e260e650798a6300c838886308962b880220ce62288c0320c4304a320cc124061284c332cb16381b81919,0x94701086012841114692601c34ae049be654790a4308ca38084300942b082228d224060280c2328c128cc520ccd5608e46065623c451180641c87310449100441849955e5294c332cb164c24c62288c0320c128c832e52c039941ee2b8e6298c0320e2218c225880220ce52c2d96173283cc531806418251,0xb80ec0969c0338118b80f41c451190719104d16d140d409c01e0280c2328e4200c424082228cd60280c2328e4200c424082228cd5700e980723031b11e2288c0320e43988224880220c24b02f01406099272100621204091266b262b8070183c451180641cc411244011061258478ca3995186a0f2148611,0x9c2509cc60952a80e47294a609904910044172ac11b300f0647c8e2288c0320c4260d424880220c25022f19466898658b1c2701784a1304a143852e0e4e078b83e85a144a5c1c9c0f1707d0b428a2814b839381e2e0fa168512b806dc039701d812d380670231701e8388a2320e32209a2da4815c036e01c,0x1106916007d0e1284d1304c83948131491224c42108d3494c036005e2288c0320c438482248a9200883061412c03a045e1284c0320e2288c220880220cd9b85022f09426898258b1c198078323b0791c4511806413041124401106125c07602367018b80ed1c8521906013061104441944519ca5c1d822f8,0x2e0e9946cca3a8512c0174b83a651b328ea145040a5c5cb80d1b170b8baa6418a5196aac01d608e9606cb0397018d80c5c07a0c82a092398882f94b8ba655b32ae5c068d8b85c5d5320c528cbe13c52e0e9946cca3a865942868168c4511806410449100441725801c088f014068180641c4401844818842,0xb06850f4b83a8681b851494246c16143d2e0ea1b868145150ac11cb80c5c07a0e2288c82a092220b55345300eb04780e2288c0320c42808226080220c25300f29c451180641886099a41984480ac11cb80c6c062e03d07114464150491105aa9707580b65c1e328ce6304aa52e0e701750e328ca15344345,0x5098665954a80480a5c1b2e0e7016852e03b061b830c5c07a0a8390c83a8c0388a2330882a89231a4812e03b051b828c5c07a0a8390c83a8c0388a2330882a89232a281a8188a2300c820892200882e488c03208224880220b95608e5c0636031701e8388a2320a8248882d94b83ac05b2e0f21cc6095491,0x686281c8e92a4e5294c13209222480220c252e0d9707608bc6519a261954a809701d848e80462e03d0541c8521906018c431106711c6b26029706cb83c250943040a601b300f91c45118064140411304011061399c6519826494241932409126126029806cc03a271144601906099a41984a5c1b2e0e81c2,0x1e82a0e2288c82208a2d9ab12c152b4b8365c1d8330a42aaad18d14b8365c1ce02ec11760a1330c12a94d14b8365c1a19204b80d70462e03d0541c451190491104516c9701ae08c5c07a0a8388a232088228b66a44b054ad2e0d970720cc290aaab463452e0d9707380bb045c8330a1304aa53452e0d970,0x52e0d9706892e035c118b80f41507114464124441145b25c06b82317] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31,p0_32]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 18 r0 [0x219de6031a0c2019041124401105c85f4380b6670e5815c29a9831625c16742784b7a808ec509701ae08c5c072092220b5086c680fd4d104ad076e580dd8b1a701982f6284b82d082b32041c4929413823418492b40fb162495206d8a1490540b81362868390a501ea483a02d0706403803524211d418314,0x1061fe0603dbcc0777180e6830826495a1bc35b50321323] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ e0, e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x0, e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end W3NCCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro V G _ _ hmin hcyc hpat
  by_contra hlt
  have hn22 : Fintype.card V ≤ 22 := by omega
  have hno := W3NonCubicGlue.ring_of_walk_no4816 hcyc
  let ctx : W3NonCubicFast.Context G := ⟨fun v => hmin.trans (G.minDegree_le_degree v), hno⟩
  exact W3NCCert.ref0 ctx hn22 hpat
