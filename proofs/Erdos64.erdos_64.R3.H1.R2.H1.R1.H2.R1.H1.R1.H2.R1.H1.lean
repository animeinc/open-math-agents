import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1`

Closes all non-cubic minimum-degree >= 3 graphs up to `N = 22` (`23 <= |V|`) avoiding `C4, C8, C16`
using pure-Nat chunked 960-bit certificate streams (342 words across 44 leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(5,9)]
def x0 : List (Nat × Nat) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12)]
def r0 : AtlasEntry := (13, e0, x0)
def p0_0 : AtlasEntry := (13, e0 ++ [(6,5)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 22 21 p0_0 [0x67100632c146e0a39801eb00f0507c8b2380f02c0d4280883055a036d01daa0ec146e0a3c07618041188549b4076a83b051b828f01d86010462152ad01b680ec256e12b6435e039ca55680db4076b03b051b828e8142740b051b828e42478283cc621985a9c1472123c141e6310cc2d560a37051e239899,0xa95a00ec146e0a3d501e0a0d418079164781606a1a040110672c346e1a3c291e8388a23c0b0380d8280ce3255a036d01daa0ec146e0a3d07515460152ad01b680ec296e14b68359d4a85680db4076b03b051b828e8144621426d01dac0ec146e0a3a05118850ad00761a370d1e128dc1e4591d078160601b,0x2c106e083c141a120f8160701406c14864108661105eac106e083c141a120f8160701406c14864108661105cbdc2c106e083c141a120f8160701406c14864108661105f2c156e0ab9095e0a2f695a7294a7398a66972670ad01b680ed50760a37051ea2a8c0208c42a4da03b541d828dc147a8aa30082310,0x606a1c074100441953589b456ed159b01da00f540782838151ec2b0f02c0d4380e82008833a4b1368adda2b3603b401eb00f0507b0ac3c0b0350c03a0a03288830a2b1368adda2b3603b401eb00f0507b0ac3c0b0350c03a0a03288831a0b18b1506b6835d21ad90d75a036d01d84afc1b0681805715624e,0x360d4300a659c5680db4076a83a601f8360d03a0c0310ae5680db4076a83a601f8360d03a0c0310ae92c5680db4076a83a601f8360f12c4d03a0c0310ae8ac5680db4076a83a601f8360f12c4d03a0c0310ae82c5680db4076a83a601f8360d03a0c0310ae4da2b768acd80ed007aa03c141c0b0f6158781,0xb041b820f05068483e0581c0501b052190421984417cb041b820f05068483e0581c0501b05219042198441727041e0a0d0907c0b0380a0360a432084330882e5506b6835d680db407e0d83409e521ad90d75a036d01f8360d4300a661c521ad90d75a036d01f8] = true := by decide +kernel
def p0_1 : AtlasEntry := (15, e0 ++ [(6,13),(6,14),(8,7)], x0 ++ [(6,5)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 22 17 p0_1 [0x90b041b820e340782831d01f02c0e0280c0320902a088339468b6345d82adc1570e8bc145e5294d52848932512146836341d828dc1470e83c141e4290d4280882f4c683b051b828e1d078283c8521a8501105eac146e0a3c07715c76180621527051e03b8ae3b0c0310a950e8d874760a37051d0310a13a4,0xcd80e35074c03c1419a80f81607615870180641504516ce589b056ec159b01c6a0e980782833501f02c0ec2b0e0300c82a08a2e9ab18b1404b6025d84afe1b87a1687996668188571d62c106e0838d01e0a0c7407c0b0380a0300c8240a8220cd5820dc1071a03c1418e80f8160701406019048150441933,0x1a0761806215d0587641fc370f42d0f12c4e0340ec300c42b9cb0ec83f86e1e85a1e2589c0681d860188573561d907f0dc3d0b4380d03b0c0310ae4d82b760acd80dd40782838161f82e0e8390a4300e037080220c28ac4d82b760acd80dd40782838151f82e0e8390a4300e037080220c682c4d82b760a,0x3b0c0320c42a560ab7055e0a0f09ca6a980621125ab502c256e12bc6519ce52ac106e0838d01e0a0c7407c0b0380a0300c8240a8220ce5820dc1071a03c1418e80f8160701406019048150441927041c680f05063a03e0581c0501806412054110649d907f0dc3d0b4380d03b0c0310ae3b20fe1b87a1687,0x6e0a3e8701b8761806c188549c147d0e0370ec300d8310a9582adc1578283c2529aa6018844972e40b051b828f0947c0b03c8b2340de3a0c02e0d8338802f960a37051e0a0f61587d1c07118064188661245c9c1478283d8561f4701c4601906219849172b051b828fa1b8701d860190621527051f4370e0,0x690760a37051a700fa1c06e1d86018854ac146e0a34e01f4380dc3b0c0310a95828dc147828bc0721486a18262910609a02c146e0a3c26818850ac146e0a3c251d0240f22c8f03a0de300b8360ce200be5830dc1878283d8561f4701c460190621984916a7061e0a0f61587d1c07118064188661245aac14,0x1c852180411b0591004419a7011e0a0fc170741c072148601046c1644011066ac146e0a3e85a1c0761804118854b542c146e0a3c141e0390a4350c228088304e0a3c141e0390a4350c22808830560837041e0a0dd1e4591a46d18061190411504518c9a51d828dc14784a3e4591d06f1805c1b0671005ea,0x761804118854ac186e0c3c141f82e0ec3c0b0380ac300c8310cc248b65808dc0478283f05c1d0701c852180411b0591004419a7011e0a0fc170741c072148601046c1644011066ac146e0a3e85a1c0761804118854b942c146e0a3c141f82e0ec3c0b0380ac300c8310cc248ba5808dc0478283f05c1d07,0xf0947c8b23e0b83a0c0318d8338802f960a37051e128f81e4591f05c1d06018c6c19c4017cb045b822f0507b0ac3c0b0380a1300c83308d2e5cf160a37051e128e81e4591f05c1d06018c6c19c4017cb045b822f0507b0ac3c0b0380e1300c83308d2d5af160a37051f42d0e03b0c0208c42a4e0a3e85a1c,0xb051b828] = true := by decide +kernel
def p0_2 : AtlasEntry := (15, e0 ++ [(6,13),(6,14),(8,13)], x0 ++ [(6,5),(8,7)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 22 16 p0_2 [0x2b051b828f0507e0b83c0b03c8e429090208982008832960237011e0a0f41e0581c8521c0511b0501244417a7011e0a0f41e0581c8521c0511b0501244417ab051b828f9164641985518062152950b051b828f050790a4388c0320c4330922e4e0a3c141e4290e2300c8310cc248b95828dc14740a2310a1,0x85281da090a503d808f0507a0e02c0a8290d4288da28092220be582af9966589c6689224c900559884098b148a8242940ed0485281ec0478283d0781c0541486a14465140491105f2c157ccb33c4e334491264802acc4204c18245b45828dc147c8b2320cc2a8c0208c42a4e0a3e45919066154601046215,0x813060918d16023c141e03c0b0390a4350a2218a0248882f9510ae0a0fc1c05c1e0581c8521a0481305118440110652c0478283c078160721486a144431244417b378a88570507e0e02e0f02c0e4290d024098288c2200883396023c141e03c0b0390a4350a221892220bd93c48330a3354d1300c5295504,0x220ce3808f050780f02c0e4290d428886248882f64f120cc28cd1354c0314a5541214a0768242940ee023c141e8380b02a0a4350a2368a0248882f8e0abe659962719a248932401566210262c522a090a503b41214a077011e0a0f41e070150521a851194501244417c7055f32ccf138cd124499200ab310,0xa3350a222cbe509ad84d69a03b035b81ae8990661b85295e30507b0ac390e5354c0310cc224b53808f050780f02c0e4290d42888628092220be5442b8283f0701707816072148681204c14461100441947011e0a0f01e0581c8521a85110c491105ecde2a215c141f8380b83c0b0390a434090260a230880,0xca310a22c973160237011e0a0f8160721486a144491105ecde30507e0d03c4f02c0e424081260912a488329c4aae8a4aa292cb40f5190661b868180651885115cc90e25574525514965a07a8c8330dc340c0328c4288b25c85808dc0478283e0581c8521a8511244417b278b011b808f0507ccb33c0b038c,0x160237011e0a0f8160721486a144501244417cc141f8340b13c0b03909020498244a9220ce312aba692a9a4b3503d4641986e1a060194621445732618955d34954d259a81ea320cc370d0300] = true := by decide +kernel
def p0_3 : AtlasEntry := (15, e0 ++ [(6,13),(6,14),(8,14)], x0 ++ [(6,5),(8,7),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 22 16 p0_3 [0x2b051b828f0507e0b8340903c8e4290b0208982008832960237011e0a0f41a0481c8521c0511b0501244417a7011e0a0f41a0481c8521c0511b0501244417ab051b828e91246c1546618062152950b061b830f050790a4388c0320c4330922d4e0c3c141e4290e2300c8310cc248b55828dc14740a2310a1,0x5281da0a0a503d808f0507a0e0240e42a0d4288da28092220be582af9966489c6789624c9005d9884098b148a8282940ed0505281ec0478283d0681c0721506a14465140491105f2c157ccb3344e33c4b1264802ecc4204c18245b85828dc1474892360aa330c0208c42a4e0a3a4491b055198601046215,0x813060918e16023c141e034090390a4350a2218a0248882f9710ae0a0fc1c05c1a0481c8521e0581305118440110652c0478283c068120721486a144431244417b378b88570507e0e02e0d0240e4290f02c098288c2200883396023c141e034090390a4350a221892220bd93c5838ccc374d1300cd295505,0x220ce3808f050780d0240e4290d428886248882f64f160e3330d1374c0334a5541414a0768282940ee023c141e838090390a8350a2368a0248882f8e0abe659922719e258932401766210262c522a0a0a503b41414a077011e0a0f41a0701c8541a851194501244417c7055f32ccd138cf12c499200bb310,0xa3350a222cbe489ad44d69a03b035b81ae89b0661b85295e30507b0ac390a5354c0310cc224b93808f050780d0240e4290d42888628092220be5c42b8283f0701706812072148781604c14461100441947011e0a0f01a0481c8521a85110c491105ecde2e215c141f8380b834090390a43c0b0260a230880,0xca310a22c973160237011e0a0e8120721486a144491105ecde30507e0f03c4d0240a42c081260912a488329c4aae8a4aa292cb40f51b0661b868180651885115cc90e25574525514965a07a8d8330dc340c0328c4288b25c85808dc0478283a0481c8521a8511244417b278b011b808f0507ccb33409038c,0x160237011e0a0e8120721486a144501244417cc141f83c0b134090290b020498244a9220ce312aba692a9a4b3503d46c1986e1a060194621445732618955d34954d259a81ea360cc370d0300] = true := by decide +kernel
def p0_4 : AtlasEntry := (17, e0 ++ [(6,13),(6,14),(8,15),(8,16),(7,9),(10,9)], x0 ++ [(6,5),(8,7),(8,13),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 22 14 p0_4 [0x80a036080320902a0b8220cd5820dc1078283e0581c0501b040190481505c11064ce42c106e083c141f02c0e0280d8200c8240a82e08833960ab7055e0a2f695a7294a6a9ba4091264aa42c146e0a3c141ec2b0e4290d437080220c53828f0507b0ac390a4350dc2008831560a37051ea2a8ee2b8c0310a9,0xca220be82c4d02b740adb00e6c07c803c141f82e0e4290c0370e8280ca220c27ac4d02b740adb00e6c07ca03c141f82e0e4290c0320a02a08a2d9cb1340add02b6c039b01f280f0507e0b8390a4300c8280a8228ba6ac62c5540e6a075b036d81d012d809760abc6519806215c958b041b820f0507c0b03,0x36681c0310ae5540e6a075b036d81dc80f9406ad036681c0310ae7ac5540e6a075b036d81dc80f9406ad036681e1284c0310ae72c5540e6a075b036d81dc80f9406ad036681e1284c0310ae6ac5540e6a075b036d81dc80f9406ad036681c0310ae4d02b740adb00e6c07c803c141f82e0e4290c0370e828,0x160837041e0a0f8160701406c10064120541704419cb041b820f0507c0b0380a036080320902a0b8220c93820f0507c0b0380a036080320902a0b8220c95540e6a075b036d81dc80f9406ad0] = true := by decide +kernel
def p0_5 : AtlasEntry := (19, e0 ++ [(6,13),(6,14),(8,15),(8,16),(7,9),(10,17),(10,18),(13,1)], x0 ++ [(6,5),(8,7),(8,13),(8,14),(10,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 22 10 p0_5 [0x9e30507b0ac390a4350c0320a02a0b96c2b0e4290d4300c8280a82e56023b141b8a0cc047c0b0380a0360c0320d0200a82e0883498283d8561c8521a860190501505cb1c2c047628371419808f8160701406c180641a0401505c1106930507b0ac390a4350c0320a02a0b95b8582adc157acab3bcaf344b5,0x581a076158521a8601d0501105f28c06c603b005e2a0f896268182601026212259230066283e0581a076158799486a180741404417cb60c78a301b180ec0178a83e2589a060980409884895c8c0198a0f8160681d8561e6521a8601d0501105f3162de28c16c60b8c55e2c2ec156e0aba6759566898a5f0,0x4600cc5078283e] = true := by decide +kernel
def p0_6 : AtlasEntry := (19, e0 ++ [(6,13),(6,14),(8,15),(8,16),(7,9),(10,17),(10,18)], x0 ++ [(6,5),(8,7),(8,13),(8,14),(10,9),(13,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 22 14 p0_6 [0x11d25951c36158721486a18064140541145d14145d85156145b001f42a8e0280c0200842a0b02408c220d2ab84e02f59e2589c2509b2609926890254972449a5470c706c01f02c0e0280d8300c8340c6200a82e088335c0b0380a0360c0320d0318802a0b8220cd6c2b0e4290e3350c0320a02a0b562c5b4,0x2a914b81236071180611c07414040110672a016d00bd478962681c460184701d050100441a4a805b402f8962581c460184701d0501004419b498e2589c2509a0711805119458b1c39a389627094268182601a2621025696c078283d8561c8521a8601905015045174d01554055d41555055d0541a0711805,0xc0320a02a0862e950036801d808f8160701c4601844012062108441146931c389627094271180611c0741404019b3689c01d808f8160701406c180641a0401505c11069289501303b12a02607a15804c0ec2b00981f0246c0e2300c2380e828080220ce2506c2b0e4290d4300c8280a82e5a052a814ba45,0x70e2589c2509c460184701d050100674dc3896270942681c4601446210258b406550197486552197819871180611c07414040110673050798ec2b0e4290d4300c8280a82e68c18e1630371819808f8160701406c180641a0401505c1106905c30507b0ac390a4350c0320a02a0b55380f0507b0ac390a435,0x20cd6c2b0e4290e3350c0320a02a0b55b063460a0f6158721486a1806414054174e0789627094271180611c0741404019c3c01f02c0e0280c4360c0320d0338802a0b8220d224c6c2b0e4290d4300c8280a82e66e18283d8561c8521a860190501505d14065d21954865e071180611c074134501004419d5,0x45174d01554055d41555055d0541a071180511d25751c36158721486a18064140541145d14145d851561457001f42a8e0280c0200842a0b02408c220d2ab85602f59e2589c2509b2609926890254972449a5470b705c01f02c0e0280d8300c8340c6200a82e088335c0b0380a0360c0320d0318802a0b82,0x6c2b0e4290d4300c8280a82e5a052a814ba452a914b81236071180611c07414040110672a016d00bd478962681c460184701d050100441a4a805b402f8962581c460184701d0501004419b498e2589c2509a0711805119456adc39a389627094268182601a2621025895c078283d8561c8521a8601905015,0xa4350c0320a02a0b55580f0507b0ac390a4350c0320a02a0862e950036801b808f8160701c460184401206210844114692dc389627094271180611c0741404019b368ac01b808f8160701406c180641a0401505c11069289501303b12a02607a15804c0ec2b00981f0246c0e2300c2380e828080220ce250,0xd21954865e071180611c074134501004419d570e2589c2509c460184701d050100674dc3896270942681c4601446210256b406550197486552197819871180611c07414040110673050798ec2b0e4290d4300c8280a82e68b16e1630371819808f8160701406c180641a0401505c1106905c30507b0ac390,0x4b70b011b808f81607014068980609a0401106692630507b0ac390a4350c0320a02a0b573460a0f6158721486a1806414054174e0789627094271180611c0741404019c3c01f02c0e0280c4360c0320d0338802a0b8220d224c6c2b0e4290d4300c8280a82e66e18283d8561c8521a860190501505d14065,0xb06019068100541704419a7011f02c0e0280d8300c8340802a0b8220cd5e00ec046e023e0581c0501b0601906810054170441acd8561c8521a860190501505ca89501643b12a02c87a1580590ec2b00b21f0106c8e0308c0388ea28882228d26386816aa05ae916aa45ae020d91c061180711d451104451a,0x5a982f161698abb055b82af99d6559a26297c278b055b82af59567795e68972170c141ec2b0e4290d4300c8280a82d5b0ac390a4350c0320a02a0b560a0f6158721486a18064140541747015e82a0f12c4e1284d0304c0344812c98e1602bd0541e2589c2509a06098068902572dc2c046e023e0581c0501,0xe4290d4300c8280a82e56e098033141e0a0f81a0481d8561c86a180741404417cb005c980d4c078a83e2589a06098040988489644c0198a0f81a0481d8561e6721a8601d0501105f2d831e2c01726035301e2a0f896268182601026212257130066283e06812076158799c86a180741404417cc58b78930,0x55b82af99a6499d6559de6898a5f09e30507b0ac390a4350c0320a02a0b96380b80f0507c0d0240ec2b0e4290b0350c03a0a0220be0b80f0507c0d0240ec2b0e4290d4300e8280882f9da2ad68aa5a2af12c4e1370d0388c0328c4288ae83c63c22e2ec156e0abe66992675956779a26297c278c141ec2b,0xc141ec2b0e4290d4300c8280a82e83603c141f0340903b0ac390a42c0d4300e8280882f83603c141f0340903b0ac390a4350c03a0a0220be768ab5a2a968abc4b1384dc340e2300ca310a22ca0f16f08d8bb] = true := by decide +kernel
def p0_7 : AtlasEntry := (17, e0 ++ [(6,13),(6,14),(8,15),(8,16),(7,11)], x0 ++ [(6,5),(8,7),(8,13),(8,14),(7,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 22 15 p0_7 [0x398064140621125d3962b056d82be0581a072148719ce60190501884496cd58b051ab80f0507b0ac380e4290c0350c22808a220c12b80f0507b0ac380e4290c0350c22808a220c144c0e5607c0e43a8aa340a2300c4330b14ac0f81c875154681446018866162b055ab80f05078ce4290c031ca0204bd7a4,0x310892d9ab160c35701e0a0f6158701c8521806a184501144417a5701e0a0f6158701c8521806a184501144417a4981cac0f81c87515468144601886e1629581f0390ea2a8d0288c0310dc2c560ab5701e0a0d19c85218063940409830488981d84af795e781c8681886615cac15b60af8160681c8521467,0xb06119065100541106718a472b03a941d6320e43b8ae340c0310b12ac0b80f61c272148729a860990501884496a7051cae0f51546a1804118854b54282578ca3350c02949303b095ef2bcf0390d0310dc2b9582b6c15d0240f0390a428ce7300c8280c4224ba72c560adb05740903c0e4290e339cc0320a0,0xb03a941f6360e43b8ae340c0310b12ac0b80f61c272148529a86099050188449727051cae0f51546a1804118854b941c1462e03c0761c8521586a18064140621245d3946565196c046ae03d0701c8521806a10454164401106545c21a07612ba2641c871946599a06215a6c01c680d70063a03a070140601,0xee2b8ea2a8d0300c42c4ab0e0a395c1ea2a8d430082310a94ae0f51546a18041188549c1862e03c0761c8521586a18064140621245b3946565196c046ae03d0701c8521806a10454164401106545a11a07612be26c1c871946599a06215a6c01c680d70063a03a070140601b06119065100541106711a072,0xe4290a3300c8280c4224b972c0b80f61587d1c8521c06a18064140621145d36158709c8521c660190501884496ad58ac11b608ec14721a33401c128f916471144631d04018ca341b1a0f54062e03d8561c8521c26a180641404696cd88a291b148e56075283c87715c7515468180621626291cac0ea50790,0x780ec2b0e4290d4300c8280c42d82e03c076158721486a18064140621045d45a05c0780ec2b0d1390a4350c0320a0310ba0b80f01d8561a2721486a180641406216ae681701e03b0ac348e4290d4300c8280c42e82d1612be6599c871946681885685c07b0ac3e8e4290e0350c0320a03108a2d9b0ac384,0x5c] = true := by decide +kernel
def p0_8 : AtlasEntry := (17, e0 ++ [(6,13),(6,14),(8,15),(8,16),(7,12)], x0 ++ [(6,5),(8,7),(8,13),(8,14),(7,9),(7,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 22 15 p0_8 [0x398064140621125d39827056b82be0581a072148719ce60190501884496cd607051ad80f0507b0ac380e4290c0350c22808a220c12d80f0507b0ac380e4290c0350c22808a220c144c0e5607c0e43a8aa340a2300c4330ad4ac0f81c87515468144601886615a7055ad80f05078ce4290c031ca0204bd7a4,0x310892d9ac0e0c35b01e0a0f6158701c8521806a184501144417a5b01e0a0f6158701c8521806a184501144417a4981cac0f81c87515468144601886e15a9581f0390ea2a8d0288c0310dc2b4e0ab5b01e0a0d19c85218063940409830488981b84af795e781c868188661649c15ae0af8160681c8521467,0xb06119065100541106718a872b03a941d6320e43b8ae340c0310ad2b00d80f61c272148729826a190501884496ab051cb60f51546a1804118854b54282578ca3350c029493037095ef2bcf0390d0310dc2c9382b5c15d0240f0390a428ce7300c8280c4224ba7304e0ad705740903c0e4290e339cc0320a0,0xb03a941f6360e43b8ae340c0310ad2b00d80f61c272148529826a1905018844972b051cb60f51546a1804118854b942c1463603c0761c8521586a18064140621245d3946565195c046b603d0701c8521806a10454164401106545c21a06e12ba2641c871946599a0621625c01a680db0063a03a070140601,0xee2b8ea2a8d0300c42b4ac160a396c1ea2a8d430082310a94b60f51546a1804118854ac1863603c0761c8521586a18064140621245b3946565195c046b603d0701c8521806a10454164401106545a11a06e12be26c1c871946599a0621625c01a680db0063a03a070140601b06119065100541106711a072,0xe4290a3300c8280c4224b97300d80f61587d1c8521c06a18064140621145d36158709c8521c660190501884496ad609c11ae08dc14721a33401c128f916471144631d04018c9341a9a0f54063603d8561c8521c26a180641404696cd88a2a1b150e56075283c87715c75154681806215a62a1cac0ea50790,0x780ec2b0e4290d4300c8280c42d83603c076158721486a18064140621045d45a06c0780ec2b0d1390a4350c0320a0310ba0d80f01d8561a2721486a180641406216ae681b01e03b0ac348e4290d4300c8280c42e82d0e12be6599c871946681885886c07b0ac3e8e4290e0350c0320a03108a2d9b0ac384,0x6c] = true := by decide +kernel
def p0_9 : AtlasEntry := (18, e0 ++ [(6,13),(6,14),(8,15),(8,16),(7,17),(10,9)], x0 ++ [(6,5),(8,7),(8,13),(8,14),(7,9),(7,11),(7,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 22 10 p0_9 [0x90a43a0c0320c4330922d4e0c3c141fa390a43a0c0320c4330922d560ab7055e0a0e09c85214a6419844972e50b091b848f0a47c0b0340e2288de3a0e02e0d8280ce31960a37051e0a0fd1c8521d06019062198491727051e0a0fd1c8521d0601906219849172b055b82af050704e4290e5320cc224b56a8,0xe0a3c141c03c8b2390a4350822008832560837041e0a0d5184711446919440190411504519c9a91d848dc2478523d0711446f1c05c1b05019c62ac146e0a3c145c0394a5390a4350c933488324d2160a37051c13a8aa300c42a561237091e148e8120781c4511d06f1c05c1b05019c632c186e0c3c141fa3,0x1e148fc170741c4511c0631b05019c632c246e123c291f03e0b83a0e2288e0318d8280ce319608b7045e0a0fc170741c852142601906211a5cba22c246e123c291d03e0b83a0e2288e0318d8280ce319608b7045e0a0fc170741c8521c2601906211a5ab622c146e0a3c141c03c8b2390a43508220088324,0x16123709] = true := by decide +kernel
def p0_10 : AtlasEntry := (18, e0 ++ [(6,13),(6,14),(8,15),(8,16),(7,17),(10,13)], x0 ++ [(6,5),(8,7),(8,13),(8,14),(7,9),(7,11),(7,12),(10,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 22 11 p0_10 [0x57ccb3324ab344c53145116d160a37051e0a0f61c8521586019062198491727051e0a0f61c852158601906219849172b011b808f0507c0c0380a0360a2320c2200ca3108833961237091e0a2f81e47114448130409406298ab051b828f0507b0e4290ac300c8310922e62e160a37051c13a8aa30082310a9,0xb3324ab344c53145118d16123e0581e471144591a04813055140632c146e0a39091f42d0f2388a2380b2398c62a88a359484b6425ab82c9897c0b03cca3354d9314b1160234d01e0a0f41e058180721486a1045910044194a1166500ec22cca01ec0599413e280e4d0780e1284d0300c4204ae7c8582adc1,0x188661125a9c247c0b03c8e2288b234090260aa280c65828dc1472123e85a1e471144701647318c551146b29096c84b5b059312f8160799466c9aa629621c0469a03c141e83c0b0300e4290d4208b220088328c22cca01da24d0183cc260d4079c45714070d039341e0320d0300c42a8ae7c8582adc157cc,0x5848dc24740f02c0f2388a22c890260a031961237091d03c0b0324e2288b2344c53193163a8b1b458e5607436361b1c340ea50720d0300c42b8b1091160ab7055d33ccb3324ab344c53185118283d8609c8521ca64] = true := by decide +kernel
def p0_11 : AtlasEntry := (18, e0 ++ [(6,13),(6,14),(8,15),(8,16),(7,17)], x0 ++ [(6,5),(8,7),(8,13),(8,14),(7,9),(7,11),(7,12),(10,9),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 22 18 p0_11 [0xc93364ab344c53145116e160c37061e0a0f61c85215860190621984916a7061e0a0f61c85215860190621984916ab011b808f0607c0c0380a0360a2320c2200ca3108833961237091e0c2e81e47114458130409406298ab061b830f0507b0e4290ac300c8310922d62d160a37051c13a8aa30082310a9728,0x64ab344c53145118e16123a0481e471144591e0581305d140632c146e0a39091d4250f2388a22c8a0398c62e89a359484b6425ab82c989740903cce3374d9314b1160234d01e0a0f41a048180721486a104591004419491166500ea22cca01ec0599413e280e4d0780e1284d0300c4204ae7c8582adc1574,0x661125c9c24740903c8e2288b23c0b0260ba280c65828dc1472123a84a1e471144591407318c5d1346b29096c84b5b059312e8120799c66c9ba629621c0469a03c141e834090300e4290d4208b220088328a22cca01da24d0183d4260d4079c45714068d039341e0360d0300c42a8ae7c8582adc1574c933,0x350c233880220c9581adc0d788a23a8aa300a52c45828dc147a8aa30082310a98a85848dc247c0d0240f2388a22c8b0260a031961237091f034090364e2288b2344c5319516398b1ac58e5607436361b1a340ea50760d0300c42b8b1091160ab7055f334c93364ab344c53185118283d8609c85214a64188,0x4208ca2308a334e083c241f22c8e0280e4300c4208ca2308a33561237091e0a2f91c4511ca5298c5010262ac146e0a3c0d1c068f715c791c4511886a1d04019cd501d822dc1178283f05c1a87214870980641985496cd98b091b848f050780c03b8ae390a4350c233880220c93848f050780c03b8ae390a4,0xd438ca3300c42c9d0b4380d42b0e4290e8370c0320a83308a2d9cc1d0b4380d42b0e4290e3300c82a0cc224b66b06244ac0ec1568d03e85a1c06a1c6519806215ce85a1c06a15872148741b860190541984516ce58e85a1c06a158721487198064150661125b3562d22c106e083c241f22c8e0280e4300c,0xa0338c50b80f615872148501b87918064150661045b05c07b0ac390a4284dc344c0320a8234b97440b80f615872148501b87918064150661045d05c07b0ac390a4384dc344c0320a8234b56c45a45828dc147a8aa30082310a93828f51546010462152e85a1c071144719466014c9581b82ad1a07d0b438,0x208ba0d80f615872148709a26e180641504696ad88c489581d82af014079966719466018857301407615872148741b860190541984516ce58c0501d8561c8521c660190541984496cd586291cac0f01407715c75154721a060188591562c246ae03e4591c4511c0631505019c6295c07c8b2388a2380c62a,0x180a03b0ac390a438cc0320a8330892d9ac0c5439581e0280ee2b8ea2a8e4340c0310ae2b03848d6c07c8b2388a2380c62a0a0338c52d80f9164711447018c541406718a1b01ec2b0e4290a03c8dc300c82a0cc208b60d80f615872148509a26e1806415046972e881b01ec2b0e4290a03c8dc300c82a0cc,0x34683a3dc571e4591c46a1d05018cd501d822dc1178283e0581d8561c870980641885496cd88a291b148ec246e123c141a148e01c0721486a184501106098a4761237091e0a0d0a4700e0390a4350c228088304af1e912b037055e0280f32cce328cc0310b260280ec2b0e4290e8370c0320a83308a2d9cc,0x80c66a80ec116e08bc141d0240ec2b0a4384c0320c42e4b66c45150d8a87614370a1e0a0d0a8700e0390a4350c2280882f4c543b0a1b850f0506854380701c8521a8611404417a581048b051b828f0547c0b0348e0280e6300c6200c82388834960ab7055e0a0f9966601c672148639404097ab091b848f0,0x60ab7055e03acab314c558b0dc5878283e476158721487018064188661345b3a22c546e2a3c141f23b0ac390a4380c0320c43309a2e9b105118ca3300a55828dc14782a3e0581a47014073180631006411c441a4b055b82af0507ccb3300a3390a431ca0204c15848dc24781a341d1ee2b8f22c8a2370e82,0xb1d098d84c790d0300c42b9456362b1d0d8d86c742636131e4340c0310b25158d8ac7436361b1d098d84c790d0300c42b58b0b1091160a37051a680f1947a0f22c8c0388a2318ce200d25822dc1178283c0761587214870980641984696cda0b051b828e13169a03c145e83c8b2388a2394a528480349141,0xc52c44ca0c3c0780ec2b0e4290d4300c8280c42d932830f01e0344ec2b0e4290d4300c8280c42d9cd1328bc0709d8561c8521a25b05a2c246e123ca79164711446298a99418780f91d8561c8521c06a18064140621045b3a2265061e03e47615872148701a8601905018841174d88a2b1b158e5607436361,0x3e0701e4591c45118c5018cb045b822f050744ec2b0e4290a1300c83108d2e5d1161237091d0380f22c8e2288c6280c65822dc1178283a2761587214870980641884696ad88b051b828e42478483a47916471144701407318c6b2995784832655e92a4e1284e328cd60545212d909761237091f32cce328c,0x2c246e123c0791647114463140632c246e12] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 15 r0 [0x2f056d5009d2a18ca33409d046c3807d6700d8170b45828dc147a8aa3b8ae300c42a4e0a3d4551dc571806215204d2a127160a37051d0288c4284e0a3a0511885080f720016d4001ce8160a37051e2398993828f11cc4c803298] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ e0, e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x0, e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def e1 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(6,9)]
def x1 : List (Nat × Nat) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,9),(7,9),(5,10),(7,10),(5,11),(7,11),(5,12),(7,12)]
def r1 : AtlasEntry := (13, e1, x1)
def p1_0 : AtlasEntry := (13, e1 ++ [(5,6)], x1)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_0 : verifyLeaf 22 15 p1_0 [0x922631e22a096d04bb051b828f41507014064144509902c246e123c191e82a0f22c8c0328f0320ce200b93848f0647a0a83c8b2300ca3c0c8338802e561237091e0c8f916468194701904819c5a9c2478323e4591a0651c0641206716ab051b828fc1c8601527051f8390c02a560cb7065f839cc02959c9d,0x280f0320a2390a18204b40f415070140661e07c190721806215c9681e82a0e0280cc3c0f8320e4300c42b92d03d0541c050198781f072188593d63162c146e0a3d0541c0501e06414472142f40b841d820dc107c003c2419300fe17878160681c85018054110632e017612b7095e0c2f495279966689aa70,0xb051b828f41507014078190511c85126a07a0a8380a0330f03e0c8390c0310ae4d40f415070140661e07c190721806215c9a81e82a0e0280cc3c0f8390c42ca0b18b160a37051e82a0e0] = true := by decide +kernel
def p1_1 : AtlasEntry := (15, e1 ++ [(5,13),(6,8),(8,14),(7,13)], x1 ++ [(5,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_1 : verifyLeaf 22 16 p1_1 [0xb552c0dc257bcaf3e0dc304c42c58914b03c0791647c1b8751d85c180621641701e83e0b83c0dc290d4348b0340a82d54b03b095ef2bcf8370c1310ad5a45808dc0478283e06014061150651004417a7011e0a0f81805018454194401105eac146e0a3c141f2300cc20890268b95828dc14748a1300a9538,0x603d2c0f61f06e1c05c1806215ca6864580ecd0c8b01e9606e08bd87c1b85c18062162c68a6864580ecd0c8b01e9607b0f8370e02e0c0310b2534322c0766864580f4b03b045ec3e0dc2e0c0310ad5b4792e4f8388b8300a552c0f01e4591f06e1d476170601885706c07a0f82e0f0370a4348d42c0d02a0,0x8071140541004418ab051b828fc17069152950b051b828f050700cc20890268b93828f050700cc20890268b9534322c0766864580f4b03c0761f06e17060188572a816d40ba581e03b0f8370b8300c42c9540b6a05d2c0f01d87c1b85c1806215ac58c281d23e0b83c0dc290b0340cc2d54d0c8b01d9a191,0x1885925630a07e0b83a0f02c0f1348d0330b554c0da6074b03d07c17070190511806215ca981b4c0e9606e08bd07c170641626018858b1a2a606d303a581e83e0b8380c8288c0310b254c0da6074b03b045e83e0b8320b1300c42b56d160a37051e0a0fc1707818071140541004418a7051e0a0fc170781,0x82a8983482e03d07214878160789a8691aa681505aa9607612be6599f05c1826215ab48b051b828fc17069180549c147e0b8348c02a553036981d2c0f01d07c170641806215ca981b4c0e960780e83e0b8320d9300c42c953036981d2c0f01d07c170641806215ac58a981b4c0e9607ac83c0741f05c1906,0x143ac14aa34ae0a0e81f05c1e0601c07114061150401106545829607608bd8789627c170641806215ab68f05c1826014aac01b820db007c0b03e0b8380d0320e2280a82a8983483603d07214878160789a46a1aa681505aa9606e12be6599f05c18262162c489c01d820d7007c0b03e0b8380d0320e2280a,0x310ae54a4b0307582954695c141d03e0b83c0c0380e2280c22a080220c692c54a4b0287582954695c141d03e0b83c0c0380e2280c22a080220ca8ac52c0dc117b0f12c4f82e0c8300c42c58d14b03d87c1707019060188592a5258183ac14aa34ae0a0e81f05c1e0601c0711406115040110634982a5258,0x5820dc10740f02c0f82e0e0320a4388a02a8983497823b091b848f01e4591f05c1e060140541744019ca6590530eccb20a61f18074b03c07c170641806215c398a585d820dc107b4f02c0f92e4c9290c1314983449418503a47214878160789aa681985aa9607b0f82e0e0320c] = true := by decide +kernel
def p1_2 : AtlasEntry := (16, e1 ++ [(5,13),(6,8),(8,14),(7,15),(10,9)], x1 ++ [(5,6),(7,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_2 : verifyLeaf 22 11 p1_2 [0xe4e0a3c141f82e0e8300d036082240ce2e560837041e0a0fe178781a8601a0501844012446110692c146e0a3c141e03e0b83a0c0340d820890338b95822dc1178503f05c1d0691a0641984696ad70b051b828f050700f0320e22909220088304e0a3c141c03c0c8388a424880220c15828dc14748f1324a9,0x53036981d2c0fc170741486414460188572a606d303a581b822fc17074182641626018858b1a2a606d303a581f82e0e8290c8288c0310b254c0da6074b03b045f82e0e8304c82c4c0310ad5b458c8dc6466303c18194c8fd1747c170741e0681646c1205f05a2c146e0a3c141f82e0e8300d036082240ce2,0xc281f02c0f82e0e8348d0320cc2d9] = true := by decide +kernel
def p1_3 : AtlasEntry := (16, e1 ++ [(5,13),(6,8),(8,14),(7,15)], x1 ++ [(5,6),(7,13),(10,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_3 : verifyLeaf 22 18 p1_3 [0xc42b58f1e4b9374e4300a5532304c0766460980f4b03c0681d87219050180621649c11e0c0fc170791e06a9c0511304818c5ea99182603b32304c07a581d822f6190501806215af48b68b011b808f050700f0320c2290aa24880220c13808f050700f0320c2290aa24880220c15828dc14748e1300a96a8,0x8062162f48c68a581d822f0140761826414a60188572960780a03b0d0390c8288c0310b292c52c0f0140761a0721905118062165158c181d03e0b83c8f0380a028898240c62f540f82e0f23c0e0280a226090318bd2a40a255ae0a0fa1a07c1706a18059154701404c1205d36215588569607b0a0320a530,0x8c5ea81f05c1e4781c0501444c1206317a548144ab59c11e0a0e81f05c1a860164701545013048174a581ec3b4ad340e4320a2300c42b56f1e4b9390dd300a5532304c0766460980f4b03c0681d872190501806215cac11e0c0fc170791e0701aa511304818c5ea99182603b32304c07a581b822f6190501,0xe0a2ec9f25c9a6609726709191d820dc10782a3c47d1746b1845114c4d124451a4a465b0b2ec156e0abd6559a264972270c281e43c4c8330892d54b037045e0280ec304c8294c0310b252c0f0140761a072190511806215d260a581e0280ec340e4320a2300c42ba2c18303a07c170791e07014051130481,0x1d99182603d2c0fc170721a07619060188573d229607e0b8390f22c8d03b0c8300c42b98914b03f05c1c879164681d86418062164b48b051b828f050780f82e0d4300b228098240b93828f050780f82e0d4300b228098240b95848dc2474123c141d63d8b63c8c22c8a62089a228d25412ec146e0a36525,0x7a0a83b0a42e0fc300c42c96d161237091e068e0347b8ae3c8c0320c43e0d4200cd3848f034701a3dc571e460190621f06a10066ac0d6e06bf25c9c47514a670b011b808f050700f0320a43088232880220c13808f050700f0320a43088232880220c15828dc14748c02a5ca1e0b8390f92e4c02994c8c13,0xc01b820f050750c0340e4280e220092230883394b037095f83bcaf370c1324c42c589154130a01da8261403ce00ec1078283a8601a07214071100491184419ca581d84afc1de579b8609926215ab48b051b828f0507c8c032482240812e5b203c281e82a0d23e0b8370d0320cc2e8b67782ade0acf00e960,0xc02a560837041e0a0e81a8601c8501c440124461106725225c391721e5a581fc3b0f82f0dc2e0c0310ae5820dc1078283a06a180501c4401244611066ca625225c191721e5a581fc3b0f82f0dc2e0c0310ae5820dc1078283a06a180501c4401244611066c663c1f25c9c46098052aa8261403b504c2807a,0x3c0d0350a8240be0b45828d5c07a0f22c8c0340822a090338b92b80f41e4591806810454120671729c01d820d7007c0b0300e0340c8280822a0ca2289833960a35701e03a0f22c8c0340822a090338b90b80f41c8521a8691a0641504696ad70a581d84af9966609926215ab48b051b828e9180549c14748,0x4120671725b01e83c8b2300d0208a8240ce2e558037041b600f8160601c068190501045419445130671c146b603c0741e4591806810454120671721b01e8390a4348d4340c82a08d2d5ae14b037095f32ccc1324c42c58902e03e0581d0721486a1a4681905416cb191ae08d5c0663032991fa2e8e83c8b2,0x701e2589d8641806215ab68b041b820f0947c0b03d0c0390a03808223888324e083c251f02c0f4300e4280e02088e220c9584adc2578303e4591e051106481025ebd206c07c0b03a0e4290d2350d0320a82d8e3236c11ad80cc6065323f45d1d079164781a06a1504817c1687051ad80f41e459180681045,0x338e1234d019680f1a4780f22c8c0280c8378ce200c95822dc11785031311d2390a4340cc2d5ae04e104c02958503e85a1c0721487b140641984316cac11e140fa168701c8521ec501906610c5b29606e08be85a1c078962761906018858b1a270478503e85a1c0721487b140641984316ca581d822fa168,0xc229892228ce5848dc2469a03c691f83c8b2300f03208233880324e1234d01e348fc1e459180781904119c40192b411d818dc0c68983c181d03c8b2350a2240ba2f9682bb091b848d1317830be659980519225d992790a165b0b2ec156e0aba65cac106e0834651e088c5946a0d03c0b0300e0320a428098,0x99060188572da2e00761237091e068e0347c8b2300c82e082200c95848dc24781a380d1f22c8c0320b8208803257003b031b818f06061c23a079164781a8511984817cb805d848dc247830b0e15f32ccc028ccd244c93c85412da09760a37051e0a2e99825c99c2464760837041c2c8f0547a8aa348f02c0,0xa1444817c168b051b828f050740f22c8c0208902e4e0a3c141d03c8b230082240b95820dc1078223a078160601c06414850104651144c19cb051b828f050780d03c8b230082240b95822dc1178503a472148681906611a5ab5c364078503d0541e0691c8521a0641984d16ca581d822f41507c1d87896260,0xc281f02c0d2390a4340c8330b65608f0a07c0b0348e4290d0320cc2d94b037045f82e0ec3c4b1304c8300c42c58d13823c281f02c0d2390a4340c8330b652c0ec117e0b83b0f12c4c1320c0310ad5b458c8dc6466303c18194c8fd174681e4591e06] = true := by decide +kernel
def p1_4 : AtlasEntry := (15, e1 ++ [(5,13),(6,14),(7,8)], x1 ++ [(5,6),(6,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_4 : verifyLeaf 22 18 p1_4 [0x61806215ab601ad80cd80685a302d1f82e0e83c0b0380c0348822e98b12b160a37051e0a0fc170741c464180521b040110649c1478283f05c1d071190601486c10044192b051b828fa168701d860152950b051b828f050720c2398a424890220bd3828f050720c2398a424890220bd5828dc14724c8288a1,0xea5a9c276982419b0668e62c146e0a3e85a1c07618054ac196e0cbe85a1c07618052b942a606d3039681e83d0b4380ec320c0310ae3500e98072c035a01f82e0e8320d0288c0208d824080220d654c0da6072d03d07a168701d8641806215ac586981cb40f41e85a1c07619060188592a606d303e85a1c07,0x8dc0478283a07c17074190601486c10066ba62c246e1233181e0c0ec1f0721a47816070190661585b2a197c0ab91a5d82adc15794f12c4e0294b60b460a0f81607018069104409125cac5878c03a581a340f51e85a1c076190601885731c2c5478c03a581a340f51e85a1c07619060188592dc2c156e0ab,0x601486c1004419ab091b848f0607e0d8348f02c0e0320e63309c2d9c852b214b60237011e020f91e060140681004810845110692c246e123c181f8360d23c0b0320e63309c2d4ed150980881da1301103d800ec046e0233001e020f8180501a04010845110692469760ab7055ed394f12c4e0294b50b458,0x2d5c0794f82e0e8320c0290d824480220c993062c5a45828dc147d0b4380ec300a93828fa168701d860152c141f02c0e0300d220881224ba3822fa96a689e85a1c076190601885931c2c117d4b5344f42d0e03b0c8300c42b96e160237011e0a0e81f05c1d064180521b040110669c0478283a07c1707419,0xc0310ad4b00d604790a43e0b83a0c83008236090200883494e039a91ad80ef1e0581c0601d0691045419c47174aa09605f42d0e03b0c8300b15380d6c07e0de3c0b0380c03a0d2208a83388e2e92c0b5701a53e0b83a0c8300a436091200883366c14e035b01d8378f02c0e0300e8348822a0ce238ba4b0,0xf05c1d064180521b04890044193258b60c481701e8390a43c0b0380c8350d2398a22a0b65820d7007c0b03d0b4380e2340c8240a8330883582e03d07214878160641a8691cc511505a9da1864713235c018b88d0647a8f22c8e2328d0320c02a8d6382ae1717a0e4290f12c4e0354b50b4732ccf42d0e03b,0x9601ac08f21487c17074190601046c12040110692ac0735235701de3c0b0380c03a0d2208a83388e2e95412c0be85a1c0761906015aab01ab80fc1bc7816070180741a4411506711c5d25816b6034a7c17074190601486c1224011066cd62ac06ae03b06f1e0581c0601d0691045419c471749605ad80f29,0xc4b13d0b4380ec320c02b56e1c903603d0721487816070190691a8731445416c7041b600f81607a168701c46819048150661106b06c07a0e4290f02c0c8348d4398a22a0b53b430c8d2646d8031b11a0c8f51e4591c4651a064180551acb055c362f41c8521e2589c06a96a168e6599e85a1c07618062162,0x1e85a1c0761906018856b81a5606957006d803e0581c0611cc601404013454110694d6380a5602957006d803e0581c0611cc6014040114541106949631630507ccb33c0b0380c034882204b96a2a8f42d0e03b0e8320c0310ae3822f89627a168701d86418058b1c351547a168701d87419060188592c117,0x3c8b2388ca320a4300c635960ab7055d2390a43c4b1380e32d42d1d0b4380ec300a5683d0b4380ec320c0310ae7034ac0d2d820dc107c0b0380c2398c028080268a8220d29ac7014ac052d820dc107c0b0380c2398c028080228a8220d292c5408da0464c03e07c170741a064160601046c120401106b34,0x5848dc2478303a4721487816070190731445b1c1078483a0781607a168701c46414848198441acb091b848f060748e4290f02c0c8398a22d4ed160837041e0a8e91e0581f45d1d4611206d198411acb055b82afa96a70990731444196a3686191d820dc10782a34191d] = true := by decide +kernel
def p1_5 : AtlasEntry := (15, e1 ++ [(5,13),(6,14),(7,13)], x1 ++ [(5,6),(6,8),(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_5 : verifyLeaf 22 22 p1_5 [0xeb016ce035b018b80f050720c0370e0290cc240882f60f10c08b601e9c0758a36701ad80c5c07828390601b87014866120441842789601ea2a8c0388a2308c624080220c59446a2a8e2380c8288c0310b12a388e0320a2300c42c5608bc2509c66414a6018856ada2c146e0a3cc64144509c14798c8288a1,0xdc380a433090220bd83c430235807a701b380db146d6031701e0a0e41806e1c052198481106109e25807a8aa300e2288c231890200883167110c08b601e7445a701b380d6c062e03c141c8300dc380a433090220be43022d807a701d602d9c06b6031701e0a0e41806e1c0521984811061218116c03d380,0x28f81c6519a47018055292258078223d455180711446118c481004418ac111ea2a8c0388a2308c624080220c54302358079d1169c06ce036b018b80f050720c0370e0290cc240882f90c08d601e9c06ce036c05b580c5c07828390601b870148661204418486046b00f4e036701b602dac062e03c141c830,0x4711c06414460188569c11784a138cc8294c0310b16345382d9c17c0e5294c1374e0300a65380d9c06d8235701e0a0fa1c852180541c06618c43175348a701b380eb046ae03c141f4390a4300a8380cc318862ea4914e036701d608db046ae03c141f4390a4300dc380cc204ba7245382d9c17582b6c15d8,0x1204417c86045700f56039c05b580d5c063603c141c8300e0370a433090220c243022b807ab01ce02dac06ae031b01e0a0e4180701b852198481105ec1e218115c03d580e7146d60357018d80f050720c0380dc290cc240883084f12c03d455180711446118c481004418b288d4551c470190511806215a5,0xb80b67018d80f050720c0380dc290cc240883090c08ce01eac06d6035c05b380c6c07828390601c06e148661204417b07886046700f56036b01ae28d9c063603c141c8300e0370a433090220c213c4b00f5154601c451184631204011062ce2218115c03ce88b56036b01ab80c6c07828390601c06e14866,0xc5d4922ac06d6039c11ae08d6c078283e872148601c06e19840974e48ab05b582e7056b82b7051f038ca3348e0300aa5244b00f0447a8aa300e2288c231890200883158223d455180711446118c481004418a86046700f3a22d580dac06ce031b01e0a0e4180701b852198481105f218119c03d580dac06,0x258478203d05418470140601884910445192c101e82a0c2380a0300c424882228c95820dc10780a0388c9290c1314883149118303c651990659444896aab05b582f81ca52982701ba6014cab01b580d7046b603c141f4390a4300e02a0cc318862ea69156036b01ce08d6c078283e872148601c054198631,0xf05b782e6917c0e0394a5304dd300a55e00ec106e083d070140601cc64148401704c1106b14345b051b828f419c5c1e0701a4601553a8af01b780e69069e03c141f4380e4290c0370cc204b97243780ef04760a37051e0a0f01e4591c46018c50150401106b2bc16de0bb051b828f81c0719466918054a92,0xc0078203d0541d8611c050180621204611067245978203e2709427192046110648242c106e083c0501c464148631204b110629c10780a0388c8290c624096220c55780dbc0734834f01e0a0fa1c072148601b866174b055b82ad0f17ecbb3c4e1324cc2e84e160ab7055c832fd976789c27394e71974170a,0x198e50952409126b5542c156e0abc145f32cce331ca12a481224d2a285245800dc0078203d0541d87014060188481184412266ac006e003c101e82a0ec380a0300c42408c220c99c85800dc0078203d0541d870140601884811844124672c116e08bc101e1284e3324a531c9125cc96c84802395b17d800d,0x8c02aa8c0ae03f86e1e85a1c072148601d0661045419c47174b60c48e0581c07194660188571434595c1d828f41dc78160701a46015555850d16570760a3dc741e0581c0691805551616c07f0dc3d0b4380e4290c03a0cc208a83388e2e98b169160a37051f02c0e038ca3348c02a960ab7055e0a2f99667,0x2c0e0348e8300aaab068e8aa3a2b828fc1e0581c0691d060155460c70b045f02c0e0384a1320c02b9a3a2a8e8b60a3f078160701a474180555563474551d16c147e0f02c0e0348e8300aaa2c5b8724702c0e038ca3300c42c8a1a2cb60dc147a0ee3c0b0380d2300aaab02868b2d837051ee3a0f02c0e034,0x1b800f0407a0a83b0e0280c0310902308833922cbc101e1284e32408c220ce04c5800dc0078203d0541d8701406018848118441927001e080f4150761c050180621204611064be9ba78160701ca529826014cc141fc370f42d0e0390a4300cc208812e8e08be0581c07094264180593474551d15c147e0f0,0xb00] = true := by decide +kernel
def p1_6 : AtlasEntry := (16, e1 ++ [(5,13),(6,14),(7,15),(8,13),(8,14)], x1 ++ [(5,6),(6,8),(7,8),(7,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_6 : verifyLeaf 22 10 p1_6 [0x320e2288a02e09824080220d23822f8962721a2681b0641b86018858b1e354155505658078223c068180641c4511405c13048100441a4b045f12c4e4344d0360c8370c0310ad5bc5828dc14790d2340d8370c02a4e0a3c8691a06c1b860152b025b812f060748c838ca22449a2d560cb7065eb340d838ca5,0x60c8f41507916470180641406b1704c18c401844071144721a06c150641b860188592e030647c8b2380d0320ca358c433090268bd722c8e0340c8328d6310cc2409a2f5aa0aaa82b2c03c111e0340c0] = true := by decide +kernel
def p1_7 : AtlasEntry := (17, e1 ++ [(5,13),(6,14),(7,15),(8,13),(8,16),(10,9)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_7 : verifyLeaf 22 10 p1_7 [0xe82e18303f05c1d0641a4511224496ab161d4c0da6078a039681e83a8e4320a2300c42b98d162a3a981b4c0f14072d03d0751c86414460188592da2c156e0abea5a9d276992519b0608a02c146e0a3c141f2300e2320a02909820088314e0a3c141f2300e2320a0290982008831560a37051d0348c9300a9,0x441a4b091b848f0507c0f82e0d0348c03309c2e52e150980881da1301103d800ec046e0233001e020f81c0681404018845110692c156e0abd27a96a741c273972170b011b808f0507e0b83a0c0320d0290d8240c16c05848dc2478283a0781f05c1d0721a46019856174d065d82adc15784f33d4b53a0e72,0x53036981cb40dc117d4b53a0c1320b1300c42c98d153036981cb40ec117d4b53a0c1320b1300c42b96d160237011e0a0fc17074180641a0521b048110609c0478283f05c1d060190681486c12044182b091b848f0507c0f82e0e8340d2300cc270ba7314acc52d808dc0478083e4781c0681404012062114,0x30607e0b83a0c8348a2244892d9] = true := by decide +kernel
def p1_8 : AtlasEntry := (17, e1 ++ [(5,13),(6,14),(7,15),(8,13),(8,16),(10,13)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,14),(10,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_8 : verifyLeaf 22 10 p1_8 [0xf8390d2340dc330aa228b94152b55036a81d2c0ec1e0681c464194601885731c20a95aa81b540e960760f0340e2320ca300c42c96e160237011e020f81a0701c4501a84012042118441927011e020f81a0701c4501a8401204211844192b011b808f0507a8c0320a431892200c57445828dc14748e3300a9,0xd0370cc2a0aa228b938390d2300d0370cc2a0aa228b92b80f41f05c1e471190581a0701a84c1504819c5f3a03d680f59607c0d0304e2300c42b58e169160237011e0a0f5180641486312440110629c0478283d4601905218c491004418af4095d025b041b820f81c06014064148611005c130441acc141,0xb9340ea388c0294b603e0581f05c1e471190681c06a130541206717cf05c1c869180681b866150551145c9c1c869180681b866150551145ca70462e03f05c1e47119068160701a84c1504819c5f39164781a0609d4689906018856adc31215c07c0b03e0b83c8e2320d0380d4260a8240ce2f9e0b8390d23,0xc141f82e0e4348c0340dc330aa228ba4aa2a3603a07c170791c464160701a84c1344819c5f31c255151701d03e0b83c8e2320b0380d42609a240ce2f96e1e4] = true := by decide +kernel
def p1_9 : AtlasEntry := (17, e1 ++ [(5,13),(6,14),(7,15),(8,13),(8,16),(10,14)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,14),(10,9),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_9 : verifyLeaf 22 14 p1_9 [0x1404c12040110652c1a05514470190501806215aa05514470190501806215a7045d8340e1304c8280c02c58f158303021db0606043cb00c68078223bc6d18064160501304810044194b068154511c0641406018858a8154511c0641406018858ac11760d0384c1320a0300ad5bc7a45828dc14740d2300a9,0x7c0f2380c0390a0310822208c325f312bcc4ac2636031e0360d0320a0300c42b92c231a11e080ee1b061194591444d1244111466868478203b86c1846516451134491044519ab041b820ec9a270180649426095246192490c191f23889826490204bd4e0c0c0875c181810f2c031a01e088ef1b46019058,0x68701b068190501806215cc58c181f42d0e0390c828091218b53808f0107e0b83d0f0340e0388a0200902608a220d65808dc0478283f45d1d078980641605213048183068e85a1c06c1a0711c864140601885731a3a168701b0681c4721905018062164b68b041b820f81e470180721406210444118649c1,0xd03c8e2320e0350b026090338be2340ec1a0751c47219060188569c1168d03a26c182589906018858b1a1b04738231701e0c8e81e4711906a1c0581304819c5f11a0760d03a8e2390c8300c42c5608b4681d1360c12c4c8300c42b56d160cb7065d0388c029590f42d0e0360d0320a0300c42b92c0bc87a1,0xbd3c4d134cc13349d31871160237011e020e81e0701c4501004818845110669c0478083a0781c07114040120621144419ab041b820f0047a0d03c0e0300e4280c43489025088230d25802dc0178323a0791c0641604c102481525ebe62c046e023c141d03c4c0320b029098240c18342e08eb0463603c191,0x692c046e023c141d0300b029098220c18c05a00ec106e0833401d03c0c02c0c82909021898220ce5a08e66061e0364c1e0340f2320d42c098240ce2f893140cbb055b82ae99b26499a4c182280c181d2390c833091224b5740aad02ad808dc0478283f0681c060190501484c1004418c9065d82adc157f4,0x2c046e023c141f82e0e0340c0320a0290982008831920cbb055b82afc170729a66099a4c18c388b011b808f050740c0320b02909824088304e023c141d0300c82c0a426090220c1642ab60237011e020f41a0781c0501c440120411884911] = true := by decide +kernel
def p1_10 : AtlasEntry := (17, e1 ++ [(5,13),(6,14),(7,15),(8,13),(8,16)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,14),(10,9),(10,13),(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_10 : verifyLeaf 22 17 p1_10 [0x8691806e1a0661025d392270462e03c191f22c8e2320d4380ca31090338bd0b80f0647c8b2388c8350e0328c4240ce2f53803b041b820f8160791c0601c850188411504411869270462e03c191f22c8e2350e031090338bd4bc5822f8962609c66414a6018856ada2c146e0a3a069180549c14740d2300a9,0x8661025d3922b0463603c191f22c8e2320e0350ca31090338bd0d80f0647c8b2388c8380d4328c4240ce2f55803b041b820f8160791c0601c8501884115044118692b0463603c191f22c8e2380d431090338bd4bc3822f8962609c66414a6018858b1a30140781a0609ba7218053270478283c0501e6599c,0x2c0e0388a0200903108a220cd3808f0107c0b0380e228080240c42288833560837041e008f41e0581c0601c850188691204a110461a4b005b802f0647c8b2380c8328a131081240a92f5f3160237011e0a0f896260190711484892060c1a30140781a0609c86e980532b0478283c0501e6599c869180681b,0xd0348c03309c2e9f0bc3c0ea2a8d03a0c8300c42b98e1608bf85e1e0789626818264180572dc3923e178781e6599a06098062164615c0a40eae03f85e1e0681a4601d0661504e11c5d2d83123e178781e6599a0609806215c616c0a40eb603f85e1e0681a4601d0661504e11c5d3162d22c046e023c041f0,0x83264c14e035b01d8340de390d2300e8330a83388e2e92c0b5701e0394f3300c8280a426091200883162c18b16918303c852190511224496af85e1e0681826014cc191f42d0f22c8e031099240812f9f0bc3c0ea2a8d0380c8300c42b98f1608bf85e1e078962681c264180572de3d230507f0bc3c0f32cc,0xc55124451ac95c5b82ad5c07a4e03c8b2354c928cbd13c643ccb3340c1300c42b52c035811e0390a43c8c0320a02089824080220d25380e6a46b603a06f1c869180741985419c47174aa09605e4340c1320c02c54e035b01f8340de390d2300e8330a83388e2e92c0b5701e0294f3300c8280a4260912008,0xe53ccc0320a02909824480220c58ac5b06242e08d5c07a0e03c8b2388c8340ca2a0902f958235c11ab80f41c07916471190651504817cc878962681c26418062162c78b051ae08e064758f22c8e2380d2328c4248aa228d65032c5c17a4e5294e2324d534ca32a4bd2bc2b88f51c4781606b194601a47214,0x304c0310b14b00d604780e4290f2300c828082260902008834956039a91ab80e81bc721a4601d0661506711c5d2a82581790d0304c8300ad5580d5c07e0d0378e4348c03a0cc2a0ce238ba4b02d6c0780a53ccc0320a02909824480220c992c5580d5c0760d0378e4348c03a0cc2a0ce238ba4b02d6c0780,0x2320d0328a8240be4e08db046b603d0701e4591c464194541205f321e2589a0709906018856ade1c146d8238191d63c8b2388e0348ca310922a88a35940cb1b05e9394a5388c934cd528ca92f4af0b623d4711e0581ac65180691c853154491146b25b1760ab5b01e9380f22c8d5324a32f44f190f32ccd0,0xb3390d2300cc204b9643a8aa340e8320c0310ae6528ba902aa40a2c8ab808f050700d03c0e22c0a824088309eb0e08bc878962681826418058b1c321d4551a074190601885932945d4815520516456c047828380681e0711605412044184f60b045e43c4b1340c1320c02b56e1c90d8235b01e8380f22c8e,0xd4551a0701906018859286506c03b0ca0d807124555c063603c141fa300c82c0e833090220c27305822f21e2589a0709906015ab78f48b041b820fb1e0581c06014073190521004c110693040788e82a0c2348ca380a22009a24882228d65820dc1068b0bca7816068980501926099a441a24a0c141d03cc,0x461a4a131b098f01c8681906018857284c6c2639605e4340c8300c42b98b160837041e53c0b0344e0300c9284c12a48c3449418323c079164711884c9204097ac875154681c0641806215ca1941700ec3282e01c49155b018b80f0507e8c0320e82c0cc24088309cb0e08bc878962681c26418058b1e321,0x621205f2c11744e43c4b1340e1320c0310ad5bc3828f06470323a46b1e4591c47019453188491146b2c196e0cba065e0c2e99ca529c4649205e95e1c1070323c151d2388f02c0d6328c0390a62488a35940cbb055b82ae99c079164649885e89e321a06098052ac106e083ec78160791c0601c8501884111,0xc191d0380f22c8e2320ca310902f95823c191d0380f22c8e2320ca310902f8e08ba2721e2589a0709906018858b1e270478323a0701e4591c464194] = true := by decide +kernel
def p1_11 : AtlasEntry := (16, e1 ++ [(5,13),(6,14),(7,15),(8,14)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_11 : verifyLeaf 22 14 p1_11 [0x31e2c117b4ad3bcaf340d8384c1320a0300ae5bc5808dc0478283f05c1a8601546416052130491004418a7011e0a0fc1706a18055190581484c1244011062ac046e023c141d4300c82a8a02909824092220c13808f050750c0320aa280a4260902488830560a37051d8298a0300a96a87a45828dc14720a1,0xb96d160237011e020f8160681806a140611004813045110669c0478083e0581a0601a850184401204c1144419ab011b808f0507a8aa300c8330a436890248c16c05828dc14760a6280c02a4e0a3b05314060152c191f82e0f92e4f23889226090268be341303407e51959465a06c144551c0641406018857,0xb163c6c4aab12aea2a8d8288e0320a0300c42c9608bde579e2589b070982641406015ab78b011b808f0507a8aa300c8330a43689024888304e023c141ea2a8c0320cc290da24092220c160c0f81c8521404c9145b132c5a2557e178681b0711c864140601885731a2c117f0bc3c4b1360c1284c8280c42,0xc82a8a02909824092220c13808f050750d0300c82a8a02909824092220c15828dc14760d2284cc300a96a85832dc19760a5304e329560837041ee2b8f02c0f2380c0390a0310822208e359832bf25c9e4591c449188481345eb62555895751546c14470190501806215c7045ef2bcf12c4d8384c1320a03,0xa85018440120621184419ab0906510ee120ca21f064780a83c8a0300c82c0d4260c43188031960a48321dc1490643e0c0d01c8691b8551145abe62c046e023c141ea340c0320a421890248c16c05828dc14748c02a5ca160237011e0a0fc170681a86015464160521304910044194b011b808f050750d030,0x6a1304d18c4018cb68b011b808f0507a8d0300c82908624092220c13808f0507a8d0300c82908624092220c160c0f81c8691b8551145b28c55f85e1a07c1b0711c864198601885731a2c117f0bc3e0d1360c1284c8330c42b96d160237011e020f81a0601a85018440120621184419a7011e020f81a0601,0xc2f294a69992711464811660ac106e083c0c1c060f81606818050190521204c110692c0c6e063c1818898f2148691445ab601602c146e0a3b069198601527051d8348cc300a960c0f8160721a4641b8551145b255951b01f82e0f2388c0320a02c0d42609a318803198d12aca8b80fc170791c4601905016,0x88a424092220c15808dc0478083e0581a0601a8501844012062114441a4b0119190ee0232321f0647a0a83c8b2280c0320b02608231880319600b7005e022f9164681406419449188481345ebe82c046e023c141ea2a8d0300c8388a424092305b0160637031e0c0c44c790a4348c82888a2d960237011e0,0xc181f02c0e4290d2320a2228b65822fa96a78962689b0609426419860188572da2c156e0abd6559906696c368b011b808f0507a8aa340c0320e22909024888304e023c141ea2a8d0300c83] = true := by decide +kernel
def p1_12 : AtlasEntry := (18, e1 ++ [(5,13),(6,14),(7,15),(8,16),(8,17),(9,10)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,13),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_12 : verifyLeaf 22 8 p1_12 [0x2c106e083c151fa2e8ea380a0308d236880248cc35960ab7055f52d4e9300a3208b91383820f05468323f45d1d47314c60184681905218c6b2c156e0abea5a9d07214869172170b051b828f0507c8b2300e2320c62909220088324e0a3c141f22c8c0388c8318a424880220c95828dc1478ca3348c9300a9,0xb091b848f0507e0b83a0e4290d2300822e8e083c241f42d0f0380a0300c2320a4200cc220d65848dc2478283f05c1c8521a4601045ca5c] = true := by decide +kernel
def p1_13 : AtlasEntry := (18, e1 ++ [(5,13),(6,14),(7,15),(8,16),(8,17),(9,11)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,13),(8,14),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_13 : verifyLeaf 22 13 p1_13 [0x1d66498251992490c651982649806215a9601ac08f81607916460190731046a120401106525806ae0bc87896279164609927314a6a120409126525707f4bd3c4b1348c13a0c02a55214e03a091ad80f214869180741045419c47172a091ad80f214869180741045419c471729605f32ccc13a8c8300b162c,0x2c83204c94c84b08d6007c8b23c0b0308ca39080358922088a3394e03a091a780f41c8521a4601045419c47172a091a780f41c8521a4601045419c471729611ac00f91b87816061194721006b12441114672b0474e03a091a780f214869180411506711c5cb0942609d46418062162c709601a2c2f916460,0x102b440b6c0386c1b068e570760a3a460155060b601ec00d9c06ae03e0581c451190651aa541204097cf60b601d048d9c0681a300d1e4290d2300822a0b95048d9c0681a300d1e4290d2300822a0b95608ec147c8b2348e2308e631882248962208e3396c03c250982751906018858b1c140978ca3304c93,0x5382d9c162e0bd271144649aa69994519525e95e29c46ce23b041ab88f5194601a47214c55124451acea195a865c501cae0e4d0760a3c074168601550a895c5b82ad5c07d4b53a4d5324a32f44f12c03e459180641cc631044910044192e459180641cc631044910044192a581b2c0ed807a8c8300c42c9d,0xc45119068194541205f2a606d303c0709d46418062164eab95aae54ac1cae0f01d06a1b850180554583aa656a9962b072b83c0741a86614060155060a701b380d7046ae03d07114464194541205eb1e2704760a35c11e2288e0348ca310922a894228d66c68ab1a2b680e57073283b051e03a0d2300aa9d4,0x29c06ce035c11ab80f41] = true := by decide +kernel
def p1_14 : AtlasEntry := (18, e1 ++ [(5,13),(6,14),(7,15),(8,16),(8,17),(9,12)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,13),(8,14),(9,10),(9,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_14 : verifyLeaf 22 13 p1_14 [0x1646019260992490c65198264980621629601ac08f81607916460190731046a120401106525806b60bc87896279164609927314a6a120409126525b07f4bd3c4b1348c13a0c02a55215603a091ab80f214869180741045419c47172a091ab80f214869180741045419c471729605f32ccc13a8c8300ad5b0,0x9929909611ac00d1647c8b23c0b0308ca3908024882228ce5580e82469e03d07214869180411506711c5ca82469e03d07214869180411506711c5ca5846b003e46e1e058184651c84018c491044519c9c11d580e82469e03c8521a4601045419c47172c250982751906018856adc2580722cb5065a2c2f9,0x816d8070b8350d1cb60dc14748c02aa0b16c03d801b580d6c07c0b0388a2320ca354a8240812f9eb16c03a091b580d034601a3c8521a46010454172a091b580d034601a3c8521a460104541729c11b828f9164691c4611cc631044912c4411c672d80784a1304ea320c0310ad5b82812f194660992659064,0x582c6c17a4e2288c934cd5328a32a4bd2bc5588dac46e0835b11ea328c0348e4298aa2488a359d432b50cb8a0396c1c9a0dc14780e82d0c02aa1512d8bb055ad80fa96a749aa649465e89e25807c8b2300c8398c62089220088325c8b2300c8398c620892200883254b036581db00f519060188573a20568,0x20d0328a8240be54c0da60780e13a8c8300c42b9d572b55ca938396c1e03a0d4370a0300aa8ac754cad532c4e0e5b0780e8350cc280c02aa0b156036b01b608d6c07a0e2288c8328a8240bd5bc5608dc146d823c4511c0691946212455128451acd8d1563456d01cb60e6506e0a3c0741a4601553a8ab05b,0x5580dac06d8235b01e8388a23] = true := by decide +kernel
def p1_15 : AtlasEntry := (18, e1 ++ [(5,13),(6,14),(7,15),(8,16),(8,17),(9,14)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,13),(8,14),(9,10),(9,11),(9,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_15 : verifyLeaf 22 12 p1_15 [0x1d060152f0691cc74180549b0685043c988a3403c111ea2a8c0340c82e08221890200883288d03b8551c4741906018858ac147e0d2398e8300a98a8360b0a0879311468078223d455180681904c10443120401106521a0730aa388e8320c0310b15828fc1a4731d060153050b045e1284c130cc8300ad5b8,0x2f0942609866418058b1c30447a8aa300d0320e2308822189020088328d003b011b808d6007c0b0340c0350a02009031084230943598223d45518068190711844110c4811064c641a00760237011ac00f8160681806a1404012062108461286b30447a8aa300d0320e23088221890220c98485828fc1a473,0x4811064c241c147e0d2398e8300a978348e63a0c02a4b8342821e4c451a01e088f5154601a0641704110c48100441944681dc2a8e23a0c8300c42b4e0a3f0691cc7418054c54170585043c988a3403c111ea2a8c0340c82608221890200883290d0398551c47419060188569c147e0d2398e8300a9828382,0x601846498252110649243050790a4348c0208812e58223d45518068190711844110c48100441946801d808dc046b003e0581a0601a85010048188421184a1acc111ea2a8c0340c8388c22088624088326320d003b011b808d6007c0b0340c0350a02009031084230943598223d45518068190711844110c,0x882228ce6080f8962611c2609c060102421244519d098b051b828fc1d0691cc601527051f83a0d2398c02a5262a8d08f0407a0a8308d2328ba2008424882228ce5828dc147e0e8348e6300a98a8498aa3423c101e82a0c2348ca26880210922088a33960a37051f83a0d2398c02a60a160837041a2c2f014,0xc146e0a3c141f02e0c0340b02a082240c6220c6854582adc156a0cbf25c9d2699ce419aca69969cc5c601c340d2e07e0b83a0c8300c42ba35075160a37051f82e0e8348e6300a98285820dc10780a0300c2398c82908025888324e083c050180611cc641484012c44192c101e82a0c2348ca380c02008424,0x2a960237011e0a0fa16878180681905218466100441ac998969865a33151a0770f82e0e8320c0310ae854582adc156a0cbf25c9d2699ce419aca61969cc5c601c5c0d1a07e0b83a0c8300c42ba15075160a37051f82e0e8348e6300a98a85808dc0478283e85a1e0601a06414861198401106b3a235688d6,0x5828dc147e0b83a0d2398c0] = true := by decide +kernel
def p1_16 : AtlasEntry := (18, e1 ++ [(5,13),(6,14),(7,15),(8,16),(8,17),(9,15)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,13),(8,14),(9,10),(9,11),(9,12),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_16 : verifyLeaf 22 15 p1_16 [0x90b62a099228ba2650b44aad540daa074b03b0681c4641806215cc70aa81b540ec11740e1284c12c4c0310ae5b85808dc0478083e0581a0701c4501a8401204c1144419a7011e020f8160681c0711406a100481304511066ac046e023c141ea2a8c0320cc290da24880325d2160a37051e6298ed300a96a8,0xcc191f82e0f2388a224898240c62f5b10aac42b40e2288aa380c8300c42b8e08bda569a079966709826418058b1e362155885681c4511547019060188592c117b4ad340f32cce1304c8300ad5bc5808dc0478283d45518064198521b449100441927011e0a0f515460190661486d1244011064b0507e0e42,0x80760981b00ea40a8b80c6c078283f460190501d06610044194d60c141f4390a4300dd380a8338862e501aaf8360e2288aa380c8300c42c82e03c141fa384a1300c8370e8330da200c99385822ec1e6599c2609906015ab78b051b828f314c60152e50b041b820f6158781e4591c0601c85018841114461a,0x581d8388a22a8e0320c0310ae504c0b80760981700ea40a8d80c5c078283f460190741406610044194d58c141f4390a4300e0374a8338862e501aaf8360e2288aa380c8300c42b83603c141fa384a1300c83a0dc330da200c99383822ec1e6599c26099060162c78a581d8388a22a8e0320c0310b2504c0d,0x300e4280c42088a238cd52c0e80c6c0636131e0360c8300c42b94b03a031b018d84c760c9320c0310ae62c4d22f0507d0e0390a4300dd2a0ce218b9501e05407603c0a80f34854021ee715c181f4380d8320a0270862da4e160837041d93c8b2380c0324a1304a9238cd24c60caf91c451130629204097aa,0xf4280e0218b583423c5828dc14798a6300a93828f314c60152c141f42d0e0390a4300a8204862e960237011e0a0fd174741c25098064198521b4401952707045f42d0e0384a13b4c8300c42c98e1608be85a1c0709427699060188572dc2c106e083e0791647018072140621044511c669c107c0f22c8e0,0x7010c5d2a5061e03ec5b1c8521807a1507010c5d49c2a6063e03c8521907a1407010c5a87c0790a4320f4280e0218b55820dc106f8038a41f02c0e0280c03b0c8240823a0dc220d254c0c7c0790a4320f4280e0218b58b45820dc106f8038a41f02c0e0280c03b0c8240823a0dc220d254c0c7c0790a432,0x1c05010c5b39635205548170507d0e4290c0380b62a0ce218ba6ac3822f896279966709826418058b1e3515471144701906018859312454491706070523e872148641c05010c5b39835205548170507d0e4290c02d8e02a0ce218ba6b05822f896279966709826418056ade2a5061e03ec5b1c8521807a15,0x22cbca529c2509c6559a27192fa008f694efa008fa131b098e80c6c0639060188571c64be8023da53be8023e84c6c263a031b018e4180621647192fa008f694efa008fa131b098e80c6c063906018856b16128028391647114449106481025eb515471144701906018857312454491706070523e87214864,0xc5820dc107c0b03c8b2380c0324a1304a934494143236191d800dc00782a34191e6298ca308e0390c6359426b6135d01ad80d760ab7055c832f19ac1a8b055b82ae4197c0b03c8b238cd10d00d2fa00257db48dda478303e8701c8521905010c5b0697d0012beda46ed23c181f4380e4290c8280862da0d1,0xb041b820f81607916470180721406210469284c6c263a031b018f01906018857284c6c263a031b018f01da641806215cd58a131b098e80c6c0639605c9320c0310ae62] = true := by decide +kernel
def p1_17 : AtlasEntry := (19, e1 ++ [(5,13),(6,14),(7,15),(8,16),(8,17),(9,18),(10,13)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,13),(8,14),(9,10),(9,11),(9,12),(9,14),(9,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_17 : verifyLeaf 22 8 p1_17 [0x320c0310ae3250b241ab820f41a070140601506414840134431106749630647c0d0388a2320a02e098240c62f58f14b03c071144681b050190601885919285920d6c107a0d0380a0300a8320a42009a2188833a4c18323e0681c451190501704c1206317ab78b015b80af050790a4348c020881228b9728,0x164b045e0340d138ca3384c1320c0310ad0d060c8f91a07114464140491304818c5eade2c146e0a3c2509a460152c191e82a0f0388a2300c8328d6310cc268803294b03b045e0280f12c4d0360c8300ae5c860c8f81a071144641405c1304818c5eb81a071144641405c1304818c5ea960780e2288d0360a,0x317ae4681c451190501244c1206317ab041b820f81a07916470180721406210448128461a4a661e0340e2288ea280c8300c42b8e08bc0681a2719467098264180621621a0c191f2340e2288c82809226090318bd63c5820dc107c0d03c8b2380c0390a03108224094230d25328f01a071144751406418062,0xb011b808f0507a0a8340ea2a8c0320c2290922008833960637031e0a0c44c780a0390a4348c02088a2e8d318323e4681c451190501244c1206] = true := by decide +kernel
def p1_18 : AtlasEntry := (19, e1 ++ [(5,13),(6,14),(7,15),(8,16),(8,17),(9,18),(10,14)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,13),(8,14),(9,10),(9,11),(9,12),(9,14),(9,15),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_18 : verifyLeaf 22 11 p1_18 [0x8a2300c83c0d4328c4200ca5608dc0c680634131f2340e2288c83c0b0260ba240be3c83822e89c250982619906018858b1c270462e03c191c148f91c451180641a87819462100652704760634031a098f91a071144641e0581305d1205f1e42c11744e1284c130cc8300c42b56e160a37051e1284d2300a9,0x55ab32e99824199a2a0398c141e4290d230082204892e560237011e020f816068180501844012042114441a4b045b822f0107d0f12c4d1304a031481244952248d349600b7005e0c8f81c451180641945098262152401932a0b011b808f050740e1284c0320c229081200cd9b85608c6c0783238291f238,0xd8240d2320cc2d960ab70559a00f0507c0d038cc0290982e085306130b31608370419c00e81c050180611905218c40110692930733030f01b260e1a47c0e2288c0320d4328c4200ca5820dc1068b0ba07014060184649825218a441a24a0b801d82adc156270ba66119264148441a4a665b332e419760ab7,0x41e0581a0601c4501006112042124441acb011b808f050740c0320c22908833613160a37051e020f41a471144611945312448108451acb011b808f06174cc8308a4220cd5818dc0c7830311318a18f81b0581a4641985b2c156e0ab3401e0a0f81a051980521305c10a62c662c0c6e063c1818898c50c740,0x2c046e023c141d0300c8308a42008833960237011e020f41e0581a0601c4501006112042124441acb011b808f050740c0320c22908833633160237011e020f] = true := by decide +kernel
def p1_19 : AtlasEntry := (19, e1 ++ [(5,13),(6,14),(7,15),(8,16),(8,17),(9,18)], x1 ++ [(5,6),(6,8),(7,8),(7,13),(8,13),(8,14),(9,10),(9,11),(9,12),(9,14),(9,15),(10,13),(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_19 : verifyLeaf 22 13 p1_19 [0x1ec3c8d0380a2320a0328922b090318be8b44340ec11730d1284c1320c0310ad4a32a4e031701c0c8d41e4711446019050194621344019427018b80f91a07114464140651344818c5eb962da2864760837041e0a8d064740e6298c0328922909a318d2582adc15724d2334a42d42d160a37051d2300a9828,0x340e0288c8280ca248ac240c62fa2d10d037045cc344a1304c8300c42c528ca9580c6c07032350791c45118064140651884d100650ac063603e4681c451190501944d1206317ae60c68a0a561a0790cc388a4320c0310b24340f219868962711486418062164f609c11e0c0f21a452190511145aaa485170,0x9052184411206293407602370118e80f050780d0280c0320a4308da2008833982329881ec106e0831691f0340e0280c0398c82909020888349d305118303c869190511145ac5a282958681e4330e2290c8300c42b90d03c8661a2589c45219060188573d62b0478303c869148641444516aa92146c07b0f2,0x641486110448110632c146e0a3c141e0280d0300c8290c22088831a11160ab7055a8b2f0140699905198cb165b8b2f050780a0340c0320c22488b2408830a7105118303c869148641444516ac869148641444516ab011b808f0507c0d0380c0388a030880240922108835960a37051e0a0f01e268142601,0x48a4240c62fa0d08d03b045dc344e1304c8300c42b528ca9380c5c07032350791c45118064140651884d1006509c062e03e4681c451190501944d1206317ae58b68a191d820dc10782a34191d0398a6300ca2c8a4268c634960ab7055d9348a4334b50b45828dc14748c02a62a160a37051e0a0f01406818,0x318be8342340dc11770d1384c1320c0310b14a32a56031b01c0c8d41e471144601905019462134401942b018d80f91a07114464140651344818c5eb9831a286954681e4370e2290c8300c42c88d03c86e1a2589c45219060188593d8270478303c869148641444d16aa92145c0790f2340e2380c8280ca2,0x8dc0463a03c141e0340a0300c8290c236880220ce608cc6207b041b820c6a47c0d0380a0300e6320a424082220d274c14060c0f21a4641444d16b068a1a551a0790dc388a4320c0310ae2340f21b86896271148641806215cf58ac11e0c0f21a452190511345aaa4851b01e43c8d0388e0320a0328922909,0x1b830f050780a0340c0320a430882220c28c0582adc156a34bc0501a664146612c596e2cbc141e0280d0300c83089222c90220c69c014060c0f21a452190511345ab21a452190511345aac046e023c181f0340e0300e2280c22009024884220d65830dc1878283c0789a0709806414861104481828d01d80,0xc8b5522d5af01a780f050618a3a060190751b85218448110634162de11e2c106e083c151f02c0d2328c0390a624092228d65820dc10782a3e0581a4651807214c48124451ad0a8b055b82af916469990649245e89e2c146e0a3a4601527051d2300a95830dc1878283c0501a060190521844112044184b06,0x310b1645aa916ad780d3c0782830c61d0300c83a8dc290c22408830a2c1916aa45ab5e034f01e0a0c314740c0320ea370a430890220c683063c5428da147418360c1cb00e130740c8388a625890200883594263e2589a6659906018856b22d548b56bc069e03c1418630e8180641d46e1486112044185158,0x4290d2300d4208a02ea6e1e0ab9945e0390a4344ba38c8cf0472d034f018588f41e0591c45118064194541006551c1c64678239581a780c2c47a0f23c0e2288c0320ca2a08032a6e02e08b0be4591a071144641926297aa851b428e8306c1839601c260e81907114c4b120401106b284c7c4b134ccb320c0,0x82888e2d9430032c1d86006583cca0f1148751c0641806215d0687055f32ccd338ca3384c8300c42c58f13823b031e0c0e0a4790a4348c82888e2d9430032a1d86006543cca0f1148751c06418062165068b055f32ccd338ca3384c8300c42b56f0af132830f01e0390a4348c035082280ba4ca0c3c0780e,0x64194491205eb1e2c11780f12c4d1384c1320c0310ae4e08f06070323c072148691ac641405110c5b4562704783038191e0390a4348d6320a0288862da0b1c8b2340e2288c832892240bd5bc5828dc147c8b2348e2288e0328a6310922508a35994a534ce2288c9328902f558237031e0c0e0a4790a4348c,0x722c8d0388a2320ca248902f8e08bc078962689c26099060188592b04783038191e0390a4348d6320a0288862da2c15823c181c0c8f01c8521a46b190501444316d060e4591a071144] = true := by decide +kernel
def a1 : List AtlasEntry := [p1_0,p1_1,p1_2,p1_3,p1_4,p1_5,p1_6,p1_7,p1_8,p1_9,p1_10,p1_11,p1_12,p1_13,p1_14,p1_15,p1_16,p1_17,p1_18,p1_19]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv1 : verifyCoverRoot a1 20 r1 [0x13c25b940476a865294c1300a5086f480fdc901db120375a4066a48b051b828e4144509c14720a228417b9002b04ee5008daa00fa542c146e0a3905114206dc81a81249d02ed3804d07160a370519901e02d2a1249d00ed38b051b828e09905110650a0c0a803314] = true := by decide +kernel
theorem ref1 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ e1, e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x1, e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv1
  simp only [a1, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_0
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_1
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_2
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_3
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_4
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_5
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_6
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_7
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_8
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_9
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_10
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_11
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_12
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_13
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_14
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_15
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_16
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_17
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_18
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_19
def e2 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,13),(5,14),(6,15),(6,16)]
def x2 : List (Nat × Nat) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,8),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,10),(9,11),(9,12),(10,11),(10,12),(11,12)]
def r2 : AtlasEntry := (17, e2, x2)
def p2_0 : AtlasEntry := (17, e2 ++ [(7,13)], x2)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_0 : verifyLeaf 22 19 p2_0 [0xcc2ba0b140c0310cc2a500c4330a94340d160720d8340c0310cc2b940c0310cc2a5ea140c0310cc2960910b03906818062198572160720d0300c4330aea2c712c4d0300c4330ae7ac50300c4330a940310cc2a50b034681d8320d0300c4330ae50300c4330a982850300c4330a57a462288a1622889d720,0x228540c0310cc2a88d03b068180621985711a0760d0300c4330ae9ac51244d0300c4330ae82c50300c4330a98284340e41a0601886615c8681c8340c0310cc2ba6b14491340c0310cc2b9eb140c0310cc2a5ea140c0310cc29500c4330a522c0ec1a0601886615c4581d8340c0310cc2ba8b1c4b1340c031,0x50c0310c82ba4b150c0310c82a500c4320a94340d160730dc350c0310c82b950c0310c82a62a150c0310c82964910b03986a18062190572160730d4300c4320aea2c712c4d4300c4320ae8ac54300c4320a940310c82a50b034681dc330d4300c4320ae54300c4320a992854300c4320a58a479c62288a12,0x829629207150c0310c82a88d03b86a180621905711a0770d4300c4320ae9ac51244d4300c4320ae92c54300c4320a99284340e61a8601886415c8681cc350c0310c82ba6b14491350c0310c82ba2b150c0310c82a62a150c0310c829500c4320a522c0ee1a8601886415c4581dc350c0310c82ba8b1c4b13,0x50c4360aea2c712c4c0350c4360ae92c40350c4360a954310d82a50d034581cc370c0350c4360ae40350c4360a98a840350c4360a592442c0e61806a1886c15c8581cc300d4310d82ba8b1c4b1300d4310d82ba2b100d4310d82a550c4360a942c0d1a0770cc300d4310d82b900d4310d82a64a100d4310d,0x388a2310aa61284e328ca56a41d40350c4360aa2340ee1806a1886c15c4681dc300d4310d82ba6b14491300d4310d82ba4b100d4310d82a64a10d0398601a8621b05721a0730c0350c4360ae9ac51244c0350c4360ae8ac40350c4360a98a840350c4360a554310d82948b03b8601a8621b0571160770c03,0xae2340ee18070988573d611a070b03b8641c24895cd58806214454c9421a070b0398641806215c8681cc300a1310ae7ac4340e160730c8284912b9ab100c4288a98a842c0d1a0760c8300c42b90b034681d8320c0310ae8ac42c0d1a0760c8384a12b9ab100e1284c4288a982840384a1310a57a4403a8aa,0x11a068b03b86c1c24895cd58806214454c9421a068b03986c1806215c8681cc300a1310ae82c4340d160730d8284912b9ab100c4288a98a84340d160720d8300c42b90d034581c8360c0310ae8ac4340d160720d8384a12b9ab100e1284c4288a97a840384a1310a582440310a22a88d038581dc320c0310,0x30e328cae6ac40310a22a64a10b034681d8330c0310ae42c0e61805098857416216068d03b0661425895cd588070988511530508581c340e419860188572160730c0284c42b9eb10b038681c8330a12c4ae6ac40384c4288a97a840310a58a440310a22a88d034581dc360c0310ae2340ee1807098857416,0xa22a62a08b034681d8370c0310ae22c0ee1807098857416116068d03b06e1c25895cd588050988511530504581c340e41b860188571160770c0384c42b9eb08b038681c8370e12c4ae6ac40284c4288a97a840310a592440310a22a90b034681dc330c0310ae42c0d1a0770cc300c42b9eb10b034681dc3,0x100c42a900c42aa2a100e1284c42aa0a100e1284c42a9ea184a138ca32a9aa100c429510a540310a22a90d034581cc370c0310ae4340d160730dc300c42b9eb10d034581cc370e328cae6ac4031] = true := by decide +kernel
def p2_1 : AtlasEntry := (17, e2 ++ [(7,14)], x2 ++ [(7,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_1 : verifyLeaf 22 19 p2_1 [0xc42ba0b100d0330c42a540cc310a94340d160720d8300d0330c42b900d0330c42a5ea100d0330c42960910b0390601a066188572160720c0340cc310aea2c712c4c0340cc310ae7ac40340cc310a950330c42a50b034681d8320c0340cc310ae40340cc310a982840340cc310a57a462288a1622889d6a0,0x228500d0330c42a88d03b0601a0661885711a0760c0340cc310ae9ac51244c0340cc310ae82c40340cc310a98284340e4180681986215c8681c8300d0330c42ba6b14491300d0330c42b9eb100d0330c42a5ea100d0330c429540cc310a522c0ec180681986215c4581d8300d0330c42ba8b1c4b1300d033,0x50d0320c42ba4b150d0320c42a540c8310a94340d160730dc350d0320c42b950d0320c42a62a150d0320c42964910b03986a1a064188572160730d4340c8310aea2c712c4d4340c8310ae8ac54340c8310a950320c42a50b034681dc330d4340c8310ae54340c8310a992854340c8310a58a479c62288a12,0x429629207150d0320c42a88d03b86a1a0641885711a0770d4340c8310ae9ac51244d4340c8310ae92c54340c8310a99284340e61a8681906215c8681cc350d0320c42ba6b14491350d0320c42ba2b150d0320c42a62a150d0320c429540c8310a522c0ee1a8681906215c4581dc350d0320c42ba8b1c4b13,0x50d8310aea2c712c4d0350d8310ae92c50350d8310a954360c42a50d034581cc370d0350d8310ae50350d8310a98a850350d8310a592442c0e61a06a1b06215c8581cc340d4360c42ba8b1c4b1340d4360c42ba2b140d4360c42a550d8310a942c0d1a0770cc340d4360c42b940d4360c42a64a140d4360c,0x388a2310aa61284e328ca57241d50350d8310aa2340ee1a06a1b06215c4681dc340d4360c42ba6b14491340d4360c42ba4b140d4360c42a64a10d0398681a86c1885721a0730d0350d8310ae9ac51244d0350d8310ae8ac50350d8310a98a850350d8310a554360c42948b03b8681a86c188571160770d03,0xae2340ee1a070988573d611a070b03b8641c24895ce58a07118854c9421a070b0398641a06215c8681cc340a1310ae7ac4340e160730c8284912b9cb140e2310a98a842c0d1a0760c8340c42b90b034681d8320d0310ae8ac42c0d1a0760c8384a12b9cb140e1284e2310a982850384a1310a57a4503a8aa,0x11a068b03b86c1c24895ce58a07118854c9421a068b03986c1a06215c8681cc340a1310ae82c4340d160730d8284912b9cb140e2310a98a84340d160720d8340c42b90d034581c8360d0310ae8ac4340d160720d8384a12b9cb140e1284e2310a97a850384a1310a582450388c42a88d038581dc320d0310,0x30e328cae72c50288c42a64a10b034681d8330d0310ae42c0e61a05098857416216068d03b0661425895ce58a070944621530508581c340e419868188572160730d0284c42b9eb10b038681c8330a12c4ae72c50384a2310a97a850310a58a450388c42a88d034581dc360d0310ae2340ee1a07098857416,0x8c42a62a08b034681d8370d0310ae22c0ee1a07098857416116068d03b06e1c25895ce58a050944621530504581c340e41b868188571160770d0384c42b9eb08b038681c8370e12c4ae72c50284a2310a97a850310a592450288c42a90b034681dc330d0310ae42c0d1a0770cc340c42b9eb10b034681dc3,0x140c42a940c42aa2a140e1284c42aa0a140e1284c42a9ea184a138ca32a9ca140c429510a550288c42a90d034581cc370d0310ae4340d160730dc340c42b9eb10d034581cc370e328cae72c5028] = true := by decide +kernel
def p2_2 : AtlasEntry := (17, e2 ++ [(7,15)], x2 ++ [(7,13),(7,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_2 : verifyLeaf 22 17 p2_2 [0xc8310cc2b9cb160c8310cc2a520c4330a94340d160700d0360c8310cc2b960c8310cc2a5aa160c8310cc295c910b03806c19062198572160700d8320c4330aea2c712c4d8320c4330ae6ac58320c4330a948310cc2a50b034681d0300d8320c4330ae58320c4330a972858320c4330a56a462288a18201d,0x88a12228560c8310cc2a88d03a06c190621985711a0740d8320c4330ae9ac51244d8320c4330ae72c58320c4330a97284340e01b0641886615c8681c0360c8310cc2ba6b14491360c8310cc2b9ab160c8310cc2a5aa160c8310cc29520c4330a522c0e81b0641886615c4581d0360c8310cc2ba8b1c4b136,0x42b88d038581dc300e12b9eb08d03b870990621025735624188511533508681c2c0e6180641885721a070b039860142573d621a0730a1320c4204ae6ac48310a22a64a10b034681d0300c8310ae42c0d1a0740c0320c42ba4b10b034681d0300e1284ae7ac61284c8310a22a5ca184a1320c4204a56a4622,0xc2340ee1c2641884095ce58906214454cd421a068b0398681906215c8681a2c0e61a05095cf588681cc284c8310812b9cb120c4288a99284340d160700d0320c42b90d034581c0340c8310ae92c4340d160700d0384a12b9eb184a1320c4288a96a861284c831081295c9120c4288aa2340e160770c0320c,0x34681d0330c8310ae42c0d1a0740cc284ae7ac42c0e6142641884095ce58c26418851152e508581c340e01986418857216070d038066142573d62160730a1320c4204ae6ac61320c4288a96a848310a59246a2a8c8310e2288aa61284a57a448310a22a88d034581dc340c8310ae2340d160770d0384ae7a,0xd1a0740dc384ae7ac22c0ee1c2641884095ce58426418851152e504581c340e01b86418857116070d03806e1c2573d61160770e1320c4204ae6ac21320c4288a96a848310a59a448310a22a90b034681dc330c8310ae42c0d1a0770cc320c4204ae72c42c0d1a0770cc320c4204ae6ac48310a22a66a10b0,0x120c42a920c42aa4a184a12a9ea184a1320c4204aa72861284c8310812a9aa120c429510a548310a22a90d034581cc370c8310ae4340d160730dc320c4204ae72c4340d160730dc320c4204ae6ac48310a22a64a08b034681d0370c8310ae22c0] = true := by decide +kernel
def p2_3 : AtlasEntry := (17, e2 ++ [(7,16)], x2 ++ [(7,13),(7,14),(7,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_3 : verifyLeaf 22 17 p2_3 [0xd8330c42b9cb120d8330c42a560cc310a94340d160700d0320d8330c42b920d8330c42a5aa120d8330c4295c910b0380641b066188572160700c8360cc310aea2c712c4c8360cc310ae6ac48360cc310a958330c42a50b034681d0300c8360cc310ae48360cc310a972848360cc310a56a462288a17a01d,0x88a12228520d8330c42a88d03a0641b0661885711a0740c8360cc310ae9ac51244c8360cc310ae72c48360cc310a97284340e01906c1986215c8681c0320d8330c42ba6b14491320d8330c42b9ab120d8330c42a5aa120d8330c429560cc310a522c0e81906c1986215c4581d0320d8330c42ba8b1c4b132,0x42b88d038581dc300e12ba0b08d03b8709b040988573562c1c4621533508681c2c0e61806c1885721a070b0398601425741621a0730a136081310ae6ac58388c42a64a10b034681d0300d8310ae42c0d1a0740c0360c42ba4b10b034681d0300e1284ae82c61284d8388c42a5ca184a136081310a56a4622,0xc2340ee1c26c1026215ce58b07118854cd421a068b0398681b06215c8681a2c0e61a05095d0588681cc284d8204c42b9cb160e2310a99284340d160700d0360c42b90d034581c0340d8310ae92c4340d160700d0384a12ba0b184a1360e2310a96a861284d8204c4295c9160e2310aa2340e160770c0360c,0x34681d0330d8310ae42c0d1a0740cc284ae82c42c0e61426c1026215ce58c26c14462152e508581c340e01986c18857216070d038066142574162160730a136081310ae6ac61360a2310a96a858310a59246a2a8d8310e2288aa61284a582458388c42a88d034581dc340d8310ae2340d160770d0384ae82,0xd1a0740dc384ae82c22c0ee1c26c1026215ce58426c14462152e504581c340e01b86c18857116070d03806e1c2574161160770e136081310ae6ac21360a2310a96a858310a59a458288c42a90b034681dc330d8310ae42c0d1a0770cc36081310ae72c42c0d1a0770cc36081310ae6ac58288c42a66a10b0,0x160c42a960c42aa4a184a12aa0a184a136081310aa72861284d8204c42a9aa160c429510a558288c42a90d034581cc370d8310ae4340d160730dc36081310ae72c4340d160730dc36081310ae6ac58288c42a64a08b034681d0370d8310ae22c0] = true := by decide +kernel
def p2_4 : AtlasEntry := (19, e2 ++ [(7,17),(7,18),(8,13)], x2 ++ [(7,13),(7,14),(7,15),(7,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_4 : verifyLeaf 22 16 p2_4 [0x8b1c4b1370c0330c82ba4b170c0330c82a500cc320a94340d160710d4370c0330c82b970c0330c82a62a170c0330c82964910b03886e18066190572160710dc300cc320aea2c712c4dc300cc320ae8ac5c300cc320a940330c82a50b034681d4310dc300cc320ae5c300cc320a99285c300cc320a58a47a0,0xdc330d829629208170c0330c82a88d03a86e180661905711a0750dc300cc320ae9ac51244dc300cc320ae92c5c300cc320a99284340e21b8601986415c8681c4370c0330c82ba6b14491370c0330c82ba2b170c0330c82a62a170c0330c829500cc320a522c0ea1b8601986415c4581d4370c0330c82ba,0x60750c0370cc360aea2c712c4c0370cc360ae92c40370cc360a95c330d82a50d034581c4350c0370cc360ae40370cc360a98a840370cc360a592442c0e21806e1986c15c8581c4300dc330d82ba8b1c4b1300dc330d82ba2b100dc330d82a570cc360a942c0d1a0750c4300dc330d82b900dc330d82a64a1,0x4403a8aa388a2330aa41204e328ca56a42140370cc360aa2340ea1806e1986c15c4681d4300dc330d82ba6b14491300dc330d82ba4b100dc330d82a64a10d0388601b8661b05721a0710c0370cc360ae9ac51244c0370cc360ae8ac40370cc360a98a840370cc360a55c330d82948b03a8601b8661b05711,0x320c0330ae2340ea18060998573d611a070b03a8641824895cd58806614454c9421a070b0388641806615c8681c430081330ae7ac4340e160710c8204912b9ab100cc288a98a842c0d1a0760c8300cc2b90b034681d8320c0330ae8ac42c0d1a0760c8304812b9ab100c1204cc288a98284030481330a57a,0x9985741611a068b03a86c1824895cd58806614454c9421a068b03886c1806615c8681c430081330ae82c4340d160710d8204912b9ab100cc288a98a84340d160720d8300cc2b90d034581c8360c0330ae8ac4340d160720d8304812b9ab100c1204cc288a97a84030481330a582440330a22a88d038581d4,0x34681d4310e328cae6ac40330a22a64a10b034681d8310c0330ae42c0e21804099857416216068d03b0621025895cd588060998511530508581c340e418860198572160710c0204cc2b9eb10b038681c8310812c4ae6ac40304cc288a97a840330a58a440330a22a88d034581d4360c0330ae2340ea18060,0xe6ac40330a22a62a08b034681d8350c0330ae22c0ea1806099857416116068d03b06a1825895cd588040998511530504581c340e41a860198571160750c0304cc2b9eb08b038681c8350c12c4ae6ac40204cc288a97a840330a592440330a22a90b034681d4310c0330ae42c0d1a0750c4300cc2b9eb10b0,0x100cc2a900cc2aa2a100c1204cc2aa0a100c1204cc2a9ea1048138ca32a9aa100cc29530a540330a22a90d034581c4350c0330ae4340d160710d4300cc2b9eb10d034581c4350e328ca] = true := by decide +kernel
def p2_5 : AtlasEntry := (19, e2 ++ [(7,17),(7,18),(8,14)], x2 ++ [(7,13),(7,14),(7,15),(7,16),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_5 : verifyLeaf 22 16 p2_5 [0x8b1c4b1370d0320cc2ba4b170d0320cc2a540c8330a94340d160710d4370d0320cc2b970d0320cc2a62a170d0320cc2964910b03886e1a064198572160710dc340c8330aea2c712c4dc340c8330ae8ac5c340c8330a950320cc2a50b034681d4310dc340c8330ae5c340c8330a99285c340c8330a58a47a0,0x40dc360cc29629208170d0320cc2a88d03a86e1a0641985711a0750dc340c8330ae9ac51244dc340c8330ae92c5c340c8330a99284340e21b8681906615c8681c4370d0320cc2ba6b14491370d0320cc2ba2b170d0320cc2a62a170d0320cc29540c8330a522c0ea1b8681906615c4581d4370d0320cc2ba,0x60750d0370d8330aea2c712c4d0370d8330ae92c50370d8330a95c360cc2a50d034581c4350d0370d8330ae50370d8330a98a850370d8330a592442c0e21a06e1b06615c8581c4340dc360cc2ba8b1c4b1340dc360cc2ba2b140dc360cc2a570d8330a942c0d1a0750c4340dc360cc2b940dc360cc2a64a1,0x4503a8aa388a2330aa41204e328ca57242150370d8330aa2340ea1a06e1b06615c4681d4340dc360cc2ba6b14491340dc360cc2ba4b140dc360cc2a64a10d0388681b86c1985721a0710d0370d8330ae9ac51244d0370d8330ae8ac50370d8330a98a850370d8330a55c360cc2948b03a8681b86c1985711,0x320d0330ae2340ea1a060998573d611a070b03a8641824895ce58a07119854c9421a070b0388641a06615c8681c434081330ae7ac4340e160710c8204912b9cb140e2330a98a842c0d1a0760c8340cc2b90b034681d8320d0330ae8ac42c0d1a0760c8304812b9cb140c1204e2330a98285030481330a57a,0x9985741611a068b03a86c1824895ce58a07119854c9421a068b03886c1a06615c8681c434081330ae82c4340d160710d8204912b9cb140e2330a98a84340d160720d8340cc2b90d034581c8360d0330ae8ac4340d160720d8304812b9cb140c1204e2330a97a85030481330a582450388cc2a88d038581d4,0x34681d4310e328cae72c50288cc2a64a10b034681d8310d0330ae42c0e21a04099857416216068d03b0621025895ce58a060944661530508581c340e418868198572160710d0204cc2b9eb10b038681c8310812c4ae72c50304a2330a97a850330a58a450388cc2a88d034581d4360d0330ae2340ea1a060,0xe72c50288cc2a62a08b034681d8350d0330ae22c0ea1a06099857416116068d03b06a1825895ce58a040944661530504581c340e41a868198571160750d0304cc2b9eb08b038681c8350c12c4ae72c50204a2330a97a850330a592450288cc2a90b034681d4310d0330ae42c0d1a0750c4340cc2b9eb10b0,0x140cc2a940cc2aa2a140c1204cc2aa0a140c1204cc2a9ea1048138ca32a9ca140cc29530a550288cc2a90d034581c4350d0330ae4340d160710d4340cc2b9eb10d034581c4350e328ca] = true := by decide +kernel
def p2_6 : AtlasEntry := (19, e2 ++ [(7,17),(7,18),(8,15)], x2 ++ [(7,13),(7,14),(7,15),(7,16),(8,13),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_6 : verifyLeaf 22 14 p2_6 [0xcc2b88d038581d4300c12b9eb08d03a864182661425735624198511532508681c2c0e2180641985721a070b038860102573d621a0710c8204cc284ae6ac48330a22a62a10b034681d0300c8330ae42c0d1a0740c0320cc2ba2b10b034681d0300c1204ae7ac4830481330a22a5ca120c1204cc284a56a421,0xac2340ea190609985095ce58906614454c9421a068b0388681906615c8681a2c0e21a04095cf588681c432081330a12b9cb120cc288a98a84340d160700d0320cc2b90d034581c0340c8330ae8ac4340d160700d0304812b9eb120c1204cc288a96a84830481330a1295c9120cc288aa2340e160750c0320,0x34681d0310c8330ae42c0d1a0740c4204ae7ac42c0e2190409985095ce58906099851152e508581c340e01886419857216070d038062102573d62160710c8204cc284ae6ac48304cc288a96a848330a58a4483a8aa330e2288aa41204a57a448330a22a88d034581d4340c8330ae2340d160750d0304ae7,0xd1a0740d4304ae7ac22c0ea190609985095ce58904099851152e504581c340e01a86419857116070d03806a182573d61160750c8304cc284ae6ac48204cc288a96a848330a592448330a22a90b034681d4310c8330ae42c0d1a0750c4320cc284ae72c42c0d1a0750c4320cc284ae6ac48330a22a64a10b,0x120cc2a920cc2aa2a104812a9ea120c1204cc284aa7284830481330a12a9aa120cc29530a548330a22a90d034581c4350c8330ae4340d160710d4320cc284ae72c4340d160710d4320cc284ae6ac48330a22a62a08b034681d0350c8330ae22c] = true := by decide +kernel
def p2_7 : AtlasEntry := (19, e2 ++ [(7,17),(7,18),(8,16)], x2 ++ [(7,13),(7,14),(7,15),(7,16),(8,13),(8,14),(8,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_7 : verifyLeaf 22 14 p2_7 [0xcc2b88d038581d4300c12ba0b08d03a86c18250998573562c1c4661532508681c2c0e21806c1985721a070b0388601025741621a0710d8204a1330ae6ac58388cc2a62a10b034681d0300d8330ae42c0d1a0740c0360cc2ba2b10b034681d0300c1204ae82c5830481388cc2a5ca160c1204a1330a56a421,0x2c2340ea1b0609426615ce58b07119854c9421a068b0388681b06615c8681a2c0e21a04095d0588681c436081284cc2b9cb160e2330a98a84340d160700d0360cc2b90d034581c0340d8330ae8ac4340d160700d0304812ba0b160c1204e2330a96a85830481284cc295c9160e2330aa2340e160750c0360,0x34681d0310d8330ae42c0d1a0740c4204ae82c42c0e21b0409426615ce58b06094466152e508581c340e01886c19857216070d038062102574162160710d8204a1330ae6ac58304a2330a96a858330a58a4583a8aa330e2288aa41204a582458388cc2a88d034581d4340d8330ae2340d160750d0304ae8,0xd1a0740d4304ae82c22c0ea1b0609426615ce58b04094466152e504581c340e01a86c19857116070d03806a182574161160750d8304a1330ae6ac58204a2330a96a858330a592458288cc2a90b034681d4310d8330ae42c0d1a0750c4360a1330ae72c42c0d1a0750c4360a1330ae6ac58288cc2a64a10b,0x160cc2a960cc2aa2a104812aa0a160c1204a1330aa7285830481284cc2a9aa160cc29530a558288cc2a90d034581c4350d8330ae4340d160710d4360a1330ae72c4340d160710d4360a1330ae6ac58288cc2a62a08b034681d0350d8330ae22c] = true := by decide +kernel
def p2_8 : AtlasEntry := (21, e2 ++ [(7,17),(7,18),(8,19),(8,20),(9,13)], x2 ++ [(7,13),(7,14),(7,15),(7,16),(8,13),(8,14),(8,15),(8,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_8 : verifyLeaf 22 11 p2_8 [0x581f32ccc0320ae92c62398a92540d1a0713038581d4370c0320aea284540d1a0713038581d4330c0320ae9a89284340e26070b0388601905721a0713038581c4300c82ba6b113038581f32ccc0320ae8ac62398a92540e1a0713038581c4370c0320aea284540e1a0713038581c4330c0320ae9a88a87a4,0xa209188e62a88d038981c2c0ee1806415c4681c4c0e160770b1300c82ba4b08d038981c2c0ee1626019057456311cc54d1421a0713038581cc300c82b90d038981c2c0e6162601905749621a0713038581cc2c4c0320ae8ac62398a99a82340e26070b03a8601905711a0713038581d4300c82ba6b113038,0x4c0e1607ccb3300d82ba4b088e62a495034681a4c0e160750dc300d82ba8a115034681a4c0e160750cc300d82ba6a24a10d034981c2c0e21806c15c8681a4c0e160710c0360ae9ac24c0e1607ccb3300d82ba2b088e62a495038681a4c0e160710dc300d82ba8a115038681a4c0e160710cc300d82ba6a22,0x84c1204a522398aa2340d26070b03b8601b05711a0693038581dc2c4c0360ae92c2340d26070b03b8589806c15d15844731534508681a4c0e160730c0360ae4340d26070b0398589806c15d2588681a4c0e160730b1300d82ba2b088e62a66a08d034981c2c0ea1806c15c4681a4c0e160750c0360ae9ac2,0x985722a068d038581c0350cc2b9eb115034681d4330e328cae6ac9a892862288aa2540e1a070b0380621b85712a070d038581c0310dc2b9eb095038681c4370e328cae6aca284540e1a070b0380621985722a070d038581c0310cc2b9eb115038681c4330e328cae6ac9a88a861284c1204e2288aa728612,0x62288aa62288aa9a862288aa2540d1a070b03806a1b85712a068d038581c0350dc2b9eb095034681d4370e328cae6aca284540d1a070b03806a1] = true := by decide +kernel
def p2_9 : AtlasEntry := (21, e2 ++ [(7,17),(7,18),(8,19),(8,20),(9,14)], x2 ++ [(7,13),(7,14),(7,15),(7,16),(8,13),(8,14),(8,15),(8,16),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_9 : verifyLeaf 22 11 p2_9 [0x581f32ccd0320ae92c62298a92540d1a0713034581d4370d0320aea284540d1a0713034581d4330d0320ae9a89284340e26068b0388681905721a0713034581c4340c82ba6b113034581f32ccd0320ae8ac62298a92540e1a0713034581c4370d0320aea284540e1a0713034581c4330d0320ae9a88a87a4,0xa209188a62a88d038981a2c0ee1a06415c4681c4c0d160770b1340c82ba4b08d038981a2c0ee16268190574563114c54d1421a0713034581cc340c82b90d038981a2c0e6162681905749621a0713034581cc2c4d0320ae8ac62298a99a82340e26068b03a8681905711a0713034581d4340c82ba6b113034,0x4c0d1607ccb3340d82ba4b088a62a495034681a4c0d160750dc340d82ba8a115034681a4c0d160750cc340d82ba6a24a10d034981a2c0e21a06c15c8681a4c0d160710d0360ae9ac24c0d1607ccb3340d82ba2b088a62a495038681a4c0d160710dc340d82ba8a115038681a4c0d160710cc340d82ba6a22,0x84c1204a522298aa2340d26068b03b8681b05711a0693034581dc2c4d0360ae92c2340d26068b03b8589a06c15d15844531534508681a4c0d160730d0360ae4340d26068b0398589a06c15d2588681a4c0d160730b1340d82ba2b088a62a66a08d034981a2c0ea1a06c15c4681a4c0d160750d0360ae9ac2,0x985722a068d034581d0350cc2b9eb115034681d4330e328cae72c9a892862288aa2540e1a068b03a0621b85712a070d034581d0310dc2b9eb095038681c4370e328cae72ca284540e1a068b03a0621985722a070d034581d0310cc2b9eb115038681c4330e328cae72c9a88a861284c1204e2288aa6a8612,0x62288aa62288aa9a862288aa2540d1a068b03a06a1b85712a068d034581d0350dc2b9eb095034681d4370e328cae72ca284540d1a068b03a06a1] = true := by decide +kernel
def p2_10 : AtlasEntry := (21, e2 ++ [(7,17),(7,18),(8,19),(8,20),(9,15)], x2 ++ [(7,13),(7,14),(7,15),(7,16),(8,13),(8,14),(8,15),(8,16),(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_10 : verifyLeaf 22 9 p2_10 [0xe588a81a340e160720d4330912b9ab26a24a188a22a895038681c2c0e41886e15c4a81c340e160720c4370912b9cb095038681c2c0e41886e1225735651422a070d038581c8310cc2b915038681c2c0e4188661225739622a070d038581c8310cc244ae6ac9a88a861284c1204e2288aa82861284c1204a5,0x62288aa62288aa9a862288aa2540d1a070b03906a1b85712a068d038581c8350dc244ae72c2540d1a070b03906a1b84895cd594508a81a340e160720d4330ae4540d1a070b03906a1984895c] = true := by decide +kernel
def p2_11 : AtlasEntry := (21, e2 ++ [(7,17),(7,18),(8,19),(8,20)], x2 ++ [(7,13),(7,14),(7,15),(7,16),(8,13),(8,14),(8,15),(8,16),(9,13),(9,14),(9,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_11 : verifyLeaf 22 13 p2_11 [0x8a81a340d160760d4330912b9ab26a24a188a22a895038681a2c0ec1886e15c4a81c340d160760c4370912b9cb095038681a2c0ec1886e1225735651422a070d034581d8310cc2b915038681a2c0ec188661225739622a070d034581d8310cc244ae6ac9a88a861284c1204e2288aa7a861284c1204a5824,0xae6ac62398a944c0e160695038681c4330c0360ae82844c0e160715038681c4330c0320ae7a86a89a48a462288aa62288aa9a862288aa2540d1a068b03b06a1b85712a068d034581d8350dc244ae72c2540d1a068b03b06a1b84895cd594508a81a340d160760d4330ae4540d1a068b03b06a1984895ce58,0x8681c8310cc2c4ae6ac62398a97a844c0e16068d03a06219857226070b034681d0310cc2b9eb113038581c4330e328cae72c62398a944c0e160695034681c4330d0360ae82844c0e160715034681c4330d0320ae7a872844c0e16070d03806219857226070b038681c0310cc2b9eb113038581c4330e328c,0x8ca32b9ab088e62a493038581a540e1a0710dc300d82ba0a093038581c540e1a0710dc300c82b9ea1aa289188e62a913038581a340ec1886615c8981c2c0d1a0760c4330b12b9cb113038581a340ec1886616257356311cc54c14226070b038681c8310cc2b913038581c340e41886616257396226070b03,0xc2c0e1a0720c4370b12b9ab088e62a5ea093038581a340e81886e15c4981c2c0d1a0740c4370ae7ac24c0e160710dc38ca32b9cb088e62a493038581a540d1a0710dc340d82ba0a093038581c540d1a0710dc340c82b9ea1ca093038581c340e01886e15c4981c2c0e1a0700c4370ae7ac24c0e160710dc3,0x360ae8ac82842c0e2a070d038860190572160715038681c4300c82ba6b115038681f32ccc0320ae8ac7a86a82522398aa24c0e16068d03b0621b857126070b034681d8310dc2c4ae72c24c0e16068d03b0621b85895cd5844731530504981c2c0e1a0720c4370ae24c0e16070d0390621b85895ce584981,0x304aa7a862288c12a90b034a81a340e21a06c15c8581a540d1a0710d0360ae9ac2540d1a07ccb3340d82ba2b20a10b038a81a340e21a06415c8581c540d1a0710d0320ae9ac4540d1a07ccb3340c82ba2b1ea1ca188a2304aa42c0d2a070d0388601b0572160695038681c4300d82ba6b095038681f32ccc,0xc0d160695034681d4330d0360ae82844c0d160715034681d4330d0320ae7a872844c0d16070d03806a19857226068b038681c0350cc2b9eb113034581d4330e328cae6ac62298a944c0d160695038681d4330c0360ae82844c0d160715038681d4330c0320ae7a86a89a492462288aa62288c12aa0a188a2,0xa86615c8981a2c0d1a0760d4330b12b9cb113034581a340ec1a866162573563114c54c14226068b038681c8350cc2b913034581c340e41a86616257396226068b038681c8350cc2c4ae6ac62298a97a844c0d16068d03a06a19857226068b034681d0350cc2b9eb113034581d4330e328cae72c62298a944,0x2a493034581a540d1a0750dc340d82ba0a093034581c540d1a0750dc340c82b9ea1ca093034581c340e01a86e15c4981a2c0e1a0700d4370ae7ac24c0d160750dc38ca32b9ab088a62a493034581a540e1a0750dc300d82ba0a093034581c540e1a0750dc300c82b9ea1aa289188a62a913034581a340ec1,0x3b06a1b857126068b034681d8350dc2c4ae72c24c0d16068d03b06a1b85895cd5844531530504981a2c0e1a0720d4370ae24c0d16070d03906a1b85895ce584981a2c0e1a0720d4370b12b9ab088a62a5ea093034581a340e81a86e15c4981a2c0d1a0740d4370ae7ac24c0d160750dc38ca32b9cb088a6,0x6415c4581c540d1a0750d0320ae9ac4540d1a07ccb3340c82ba4b1ea1ca188a2204aa22c0d2a070d03a8601b0571160695038681d4300d82ba6b095038681f32ccc0360ae92c82822c0e2a070d03a860190571160715038681d4300c82ba6b115038681f32ccc0320ae92c7a86a82522298aa24c0d16068d,0xe6122601b0574564142160715038681cc300c82b90b038a81c340e612260190574962160715038681cc244c0320ae8ac7a86a8259a462288aa62288812aa0a188a2204aa7a862288812a88b034a81a340ea1a06c15c4581a540d1a0750d0360ae9ac2540d1a07ccb3340d82ba4b20a08b038a81a340ea1a0,0x22a90b034a81a340e61a06c15c8581a540d1a073091340d82ba4b10b034a81a340e6122681b0574564142160715034681cc340c82b90b038a81a340e612268190574962160715034681cc244d0320ae8ac7a872861388a22a90b034a81c340e61806c15c8581a540e1a073091300d82ba4b10b034a81c340,0x81dc244d0320ae8ac7a872821388a22a88b034a81c340ee1806c15c4581a540e1a077091300d82ba4b08b034a81c340ee122601b0574564141160715038681dc300c82b88b038a81c340ee12260190574961160715038681dc244c0320ae8ac7a86a825a2462288aa61388a22aa0a184e2288aa7a861388a,0x2662288aa21388a22aa0a084e2288aa7a821388a22a88b034a81a340ee1a06c15c4581a540d1a077091340d82ba4b08b034a81a340ee122681b0574564141160715034681dc340c82b88b038a81a340ee122681905749611607150346] = true := by decide +kernel
def a2 : List AtlasEntry := [p2_0,p2_1,p2_2,p2_3,p2_4,p2_5,p2_6,p2_7,p2_8,p2_9,p2_10,p2_11]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv2 : verifyCoverRoot a2 16 r2 [0x5e0ade9013b920236a4212103f04006de800bb900136a01d1d01f03802de7003b8e00369c] = true := by decide +kernel
theorem ref2 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 17 → j < 17 → f i = f j → i = j) ∧ (∀ e ∈ e2, e.1 < 17 ∧ e.2 < 17 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x2, e.1 < 17 ∧ e.2 < 17 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv2
  simp only [a2, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_0
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_1
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_2
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_3
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_4
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_5
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_6
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_7
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_8
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_9
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_10
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_11
end W3NCCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ hmin hcyc hpat
  by_contra hlt
  have hn22 : Fintype.card V ≤ 22 := by omega
  have hno := W3NonCubicGlue.ring_of_walk_no4816 hcyc
  let ctx : W3NonCubicFast.Context G := ⟨fun v => hmin.trans (G.minDegree_le_degree v), hno⟩
  rcases hpat with h0 | h1 | h2
  · exact W3NCCert.ref0 ctx hn22 h0
  · exact W3NCCert.ref1 ctx hn22 h1
  · exact W3NCCert.ref2 ctx hn22 h2
