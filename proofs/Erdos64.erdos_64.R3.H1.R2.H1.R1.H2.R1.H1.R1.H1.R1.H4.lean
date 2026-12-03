import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H1.R1.H4`

Closes all non-cubic minimum-degree >= 3 graphs up to `N = 22` (`23 <= |V|`) avoiding `C4, C8, C16`
using pure-Nat chunked 960-bit certificate streams (483 words across 69 leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,6),(3,7),(3,8),(4,9),(4,10)]
def x0 : List (Nat × Nat) := [(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(5,7),(5,8),(5,9),(5,10),(6,7),(6,8),(6,9),(6,10),(7,9),(7,10),(8,9),(8,10)]
def r0 : AtlasEntry := (11, e0, x0)
def p0_0 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,11),(6,13),(7,8),(7,14),(8,15),(12,1)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 22 12 p0_0 [0x7a0a83c0d0320b02994914ca36651d880dc4078083b0781a0701205818462148629994762037101e020ec1e0681c048160611885218ab101b880cc0478b03f0781a048160621a84618271019808f1607e0f0340902c0c43508c30560237011e208e41b04a1686916ab161b8b0f028720d8250b4318ad6b0,0x1a84619cb015b80af105724d9380952d4d330562c37161e0d0e41b0711285a18c569a01300760237011e208f81906c1285a1a44516ab011b808f1047c0c8360942d0d2228b55828dc1472cdb250b42c556036b01a580f4150781a064160531ac069603d0541e0681c464160553922ac06d6039605cd02d2c,0x781607a1c4641985525c1162b006d8033501e060d03060383f05c1e0701d0481744d41b340fc170781607a1c4641985329c13506cd03f05c1e0581e87119066154970358b101b880f0507c8b2328da380962d8c4304e203c141f22c8ca368e0258b6310c15c80ec406e2033011e2c0fc170781a04816062,0xad11b688ec047620371019808f1607e0b83c0d0240b0310d4359580b6c05d8b0dc58720d8388942d0ad5600db0066a031f018780fc170781c074140481a05d13506cd03f05c1e0581e8711906614ca704d41b340fc17] = true := by decide +kernel
def p0_1 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,11),(6,13),(7,8),(7,14),(8,15)], x0 ++ [(12,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 22 17 p0_1 [0xc6580adc057882bf65d9fa649b24a96a6998c688b001b800f1007a0a8328da338d2258b634084334e003c401e82a0ca368ce348962d8d0210cd5880dc4079ca732cdb240b030450160237011e208f81906c1604a1686910c5a9c0478823e0641b0581285a1a44316ab051b828f114720d8250b4348b15b0,0xa6782e0f02c0e8388c8340b42a9e91e0b83c0b03a0e2320d02d0aa7244b02e6817e0b83c0b03a0c8340b42a92c0b9a05f82e0f02c0e8320d02d0a55245880dc4078283f05c1e0681c04816062148609c4078283f05c1e0681c0481606214860ac406e2031301e020c0c07f0bc3d0f83c0d0380902c0c429,0xec406e2033401e4c0f81a048160671a85a19a6711ce80ec406e2033401e4c0f81a048160671a85a19aa741b3a0ec986e4c3c661c8360942d0da2b44d162037101e0a0f81a0701205818462194521827101e0a0f81a070120581846219452182b051b828f114720d8250b4348b16b0782e0f02c0e8320d02d,0x1e07c1707a1e26894c958b101b880f0107d0b43c0d0380902c0c2310ca290cd3880f0107d0b43c0d0380902c0c2310ca290cd5808dc0478823e0641b04a1686916a9d01a680f4150681f05c1905814c4d01e82a0d03e0b8388c82c0aa7244e80e5817340b4d01e82a0d03e0b8320b02994914e236711ce80,0x3c4c1c260c5307e8ba3c0d0240b0318ce582adc15788ab926c9c04a96a69992b131b898f14c70a63906c1285a15a590b011b808f8160659b64a1685a89a2c146e0a3c451c8360942d0d22c4e0a3c451c8360942d0d22c580c3f85e1fa5e9906c1285a184571c417f0bc3c0f82e0f43c4d12a94b1620bf85e,0x6da034d01b340f81e85a1c4641985525c1162b406da03b4019a00f0306818301c1f02c0e03a0982e95a036d01a680d9a07c0f42d0e2320cc2994e15a036d01a680d9a07c0f42d0e2320cc2a92e06b162037101e020f9164651b47012c5b188649c4078083e4591946d1c04b16c62192ad01d880dc406680,0xc5b1a04619ab101b880f394e659b648160648642c046e023c411f02c0c8360942d0d22d56d15a036d01da00ec406e2033401e2c8fd174781a048160631ac6b2b406da03b165b8b2e41b04a16856ab406da03b4019a00c7c061e03e0581c0741404c1a05d2b406da034d01b340f81e85a1c4641985329c2b4,0xa168681985814aa48b101b880f0107e0b83c0d0380902c0c4290c93880f0107e0b83c0d0380902c0c4290c95880dc406a603c1418180fe1787a1f0781a0701205818852184b055b82af1157ecbb3f4c9364952d4d3308b0160037001e200f4150651b46919c4b16c68118669c0078803d0541946d1a46712,0x7a1687119066154c0c1a060c0707e0b83c0b0380e8240982e52e06b160237011e208f8160641b04a1686916a7011e208f8160641b04a1686916af85e1e07a168681985814cf85e1e07a168711a066160553d23e178781e85a1c46819858154e489605cd02fe178781e85a1a0661605525817340bf85e1e07,0x6e2037801e0a0fe1787c170781a070120581b046148612781760ab7055e22af495278962649b24a96a6116030306818301c1f82e0f02c0e03a090260b92060c0707e0b83c0b0380e8240982e54d03c461b340f81607a168711906614cc0c1a060c0707e0b83c0b0380e8240982e54e14d03c451b340f8160,0xe828090260d02e41e03f05c1e0581c0741404813068172a711b388e8c46c623a811d820dc106d0230311f0380a0300d0210a43483e030f01f82e0f02c0e03a090260d02e54e14e236711d188d8c475023b041b820da0460623e070140601a0421486907c061e03f05c1e0581c0741204c1a05ca5c1162c40,0x6310c5f381607a16864198681529c11e08afc17078160701d0501204c18c4317c9c11e092fc17078160701d0501204c18c43172f50e50b105f02c0f42d0f1344a54ac5340d9a07c0b03d0b4320cc2994d036681cb12f81607a168532d229a06cd039605f02c0f42d0c8330a65240f80c3c07e0b83c0b0380,0xb03d0b4320cc340a55608f0457e0b83c0b0380e828090260c6218be5608f0497e0b83c0b0380e828090260c6218b97a47243882f81607a168789a254a96381607a1686419868154ac11ce08fc17078160701d0501a0481306310c5d381607a1686419868152f50ac11ce08fc17078160701d0501a048130,0xc0f42d0e2320cc2a9e9140f02c0f42d0e2320cc2a9c912c0b9a05d03c0b03d0b4320cc2a92c0b9a05d03c0b03d0b4320cc29549120d8250b42b5c0b03d0b4320cc340a64e08eb047e0b83c0b0380e8280d024098318862e9c0b03d0b4320cc340a57a44e08eb047e0b83c0b0380e8280d024098318862f9c,0x503c0b03d0b4320cc29940f02] = true := by decide +kernel
def p0_2 : AtlasEntry := (14, e0 ++ [(5,11),(5,12),(6,11),(6,13)], x0 ++ [(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 22 20 p0_2 [0xe22b0a62c4e0a3c451f42d0d4250e22b0a62c562037101e020fa16878160681c0741506118846148652c406e203c141f02c0d0380e82a0c2310cc290c53880f0507c0b0340e03a0a8308c4330a431560237011e208f81e85a1a8711584316ab051b828f1147d0b4350e22b0a62c5ac120cc28530a11d59c,0xca5880dc4078283f05c1e0581a0701d0541886614862ca23900762037101e0a0fc17078160681c0741506118866148651a22c406e203c141f82e0f02c0d0380e82a0c2310cc290ca2c45808dc0478823e0581e85a1a84a1c45610c5a9c0478823e0581e85a1a84a1c45610c5aac146e0a3c451f42d0d425,0xc406e203c141f034090380e82a0c2310cc290c53880f0507c0d0240e03a0a8308c4330a431560237011e208f81e86a128511584316ab051b828f1147d0d4250a22b0a62c5ac08568120cc275309d5880dc4078283f05c1e0581a0701d05418866148632c406e203c141f82e0f02c0d0380e82a0c1310cc29,0x6118866148651a22c406e203c141f82e0f034090380e82a0c2310cc290ca2c45808dc0478823e0581e86a1285a1445610c5a9c0478823e0581e86a1285a1445610c5aac146e0a3c451f4350942d0a22b0a62c4e0a3c451f4350942d0a22b0a62c562037101e020fa168781a0481c0741506118846148652,0xc0478823e85a1a84a1c4511a45aac586e2c3c0a1f42d0d4250c62b5ac02c120cc28530a15880dc4078283f05c1e068120701d05418866148632c406e203c141f82e0f034090380e82a0c1310cc290ca5880dc4078283f05c1e068120701d0541886614862ca23900762037101e0a0fc170781a0481c07415,0xc07194669994b161b8b0f0687d0b435094388c62b4d209803b011b808f1047c0f42d0d4250e2288d2228b55808dc0478823e07a1686a12871144691145aac146e0a3e85a1a84a1c4511626651d880dc4078083b07816068120701d05418462148671c4066023c581f83c0b0340903a0a8310d4230c95808d,0xf41507b16c6b12c671a470140681086b2c406e203ce539e0581a0481d054192290b011b808f1047c0f42d0d4250b0388a2348862d4e023c411f03d0b4350942c0e2288d2218b55828dc14788a3e85a1a84a1c4511a458ad82c406e203c141f22c8f62d8d6258e03a0a8310ca580adc057882bea5a9aa4a9,0x880cd0079303e0581a0481d05419c6a1686b29d06ce83b261b930f1987d0b435094368ad1345880dc4078283e0581a0481c0741506118865148649c4078283e0581a0481c074150611886514864ac146e0a3c451f42d0d4250e2288d22c5ac162037101e0a0fc1707816068120701d054188521947001e20,0xbea5a9aa4a9c071946699a4b131b898f14c70a63e85a1a84a15a5a0b011b808f81607a1686a128711445a89a2c146e0a3c451f42d0d4250e2288d22c4e0a3c451f42d0d4250e2288d22c4e203c041f42d0f02c0d0240e03a0a8308c4328a435960237011e208f81e85a1a84a1c4511a45a99c473a03b101b,0x11e208f81607a1686a128711446916ab101b880f0107e0b83c0b034090380e82a0c4290d23800f1007a0a83d8b635896348ce380a03408c35962037101e729cf02c0d0240e82a0d10d05808dc0478823e0581e85a1a84a1c4511a45aada2c406e203c041f22c8f62d8d6258e03a0a8310d2582adc15788a,0xd0f12c4d1244a64ac5880dc406f803f05c1e0581a0481c0741506c188461486527c174c8be2589ea5a9aa4a9da7194669994590458b101b880de0078283f05c1e0581a0481c0741506c118521949e05d82adc1574c8bc455f12c4f52d4d5254ed328b206b160237011e208f81607a1686a128711446916a7,0x1d0b4350942b8e20be0581e85a1e2589a248954a58b105f02c0f42] = true := by decide +kernel
def p0_3 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,12),(6,13),(7,8),(7,14),(8,15),(11,1)], x0 ++ [(6,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 22 12 p0_3 [0x7e0b83c0d0360b029949154a36a51d880dc4078083f0781a0501205818462148629a94762037101e020fc1e06814048160611885218ab101b880cc0478a83f0781a048160621a84618271019808f1507e0f0340902c0c43508c30560237011e208e41b04a1686916ab151b8a8f024720d8250b4318b16ac,0x1a84619cb015b80af105724d9380952d4d330562a37151e0c8e41b0711285a18c589a02300760237011e208e81906c1285a1a44516ab011b808f104740c8360942d0d2228b55830dc1872cdb250b42b556036b01a580fc170781a06c160531ac069603f05c1e0681c46c160553922ac06d6039605cd02d2c,0x781606a1c46c1985525c1182b006d8033501e060d03060383f05c1a070150581748d41b340f4150781606a1c46c1985329c23506cd03d0541e0581a8711b066154970360b101b880f0607c8b2328da380962d8c4304e203c181f22c8ca368e0258b6310c15c80ec406e2033011e2a0fc170781a04816062,0xad11b688ec047620371019808f1507e0b83c0d0240b0310d4359580b6c05d8a8dc54720d8388942d0b15600db0066a031f018780fc170681c050150581e05d23506cd03d0541e0581a8711b06614ca708d41b340f415] = true := by decide +kernel
def p0_4 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,12),(6,13),(7,8),(7,14),(8,15)], x0 ++ [(6,11),(11,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 22 17 p0_4 [0xc6580adc057882bf65d9da649b24a96a6998c688b001b800f1007a0a8328da378f2258b634084334e003c401e82a0ca368de3c8962d8d0210cd5880dc407bcaf32cdb240b030450160237011e208e81906c1204a1686910c5a9c0478823a0641b0481285a1a44316ab061b830f118720d8250b4348ad62c,0xa6682a0f02c0f8388d8250d02a9e91a0a83c0b03e0e236094340aa7244b02e6817a0a83c0b03e0d8250d02a92c0b9a05e82a0f02c0f836094340a55245880dc4078303f05c1e0681c04816062148609c4078303f05c1e0681c0481606214860ac406e2031301e020c0c07f0bc3d0d83c0d0280902c0c429,0xec406e2033401e4a0f81a048160671a85a19a6711ce80ec406e2033401e4a0f81a048160671a85a19aa741b3a0ec946e4a3c651c8360942d0da2c44d162037101e0c0f81a0701205818462194521827101e0c0f81a070120581846219452182b061b830f118720d8250b4348ad6ac682a0f02c0f83609434,0x1e0741506a1e26894c960b101b880f0107d0b43c0d0280902c0c2310ca290cd3880f0107d0b43c0d0280902c0c2310ca290cd5808dc0478823a0641b04a1686916a9d01a680fc170681d0541b05814c4d01f82e0d03a0a8388d82c0aa7244e80e5817340b4d01f82e0d03a0a8360b02994914e236711ce80,0x260e13062983b44d1e0681205818c672c196e0cbc465c232e49b25012a5a992b131b898f14c70a63906c1285a162590b011b808e8120659b64a1685a89a2c186e0c3c461c8360942d0d22b4e0c3c461c8360942d0d22b580a3f85e1da569906c1285a184591c417f0bc3c0e82a0d43c4d12a94c1620bf85e,0x6d01a680d9a07c0d4250e2360cc2a92e08c15a036d01da00cd007818340c180e0e8120701504c174ad01b680d3406cd03e06a128711b06614ca70ad01b680d3406cd03e06a128711b066154970360b101b880f01074892328da280962d8c4324e203c041d2248ca368a0258b6310c95680ec406e2033401e,0xd8d0230cd5880dc4079ca732cdb240b032432160237011e208e8120641b04a1686916ac68ad01b680ed007620371019a00f1647689a3c0d0240b0318d63595a036d01d8b2dc59720d8250b42c55a036d01da00cd0063e030f01d0240e0280a8260f02e95a036d01a680d9a07c0d4250e2360cc2994e15a03,0x606614aa48b101b880f010760983c0d0280902c0c4290c93880f010760983c0d0280902c0c4290c95880dc406a603c1818180fe1787a1f0781a0701205818852184aa65b532ec196e0cbc465c232fe9926c92a5a984580b001b800f1007a0a8328da348ce258b63408c334e003c401e82a0ca368d2338962,0x1b066154c0c1a060c0707e0b834090380a82c0982e52e06c160237011e208e8120641b04a1686916a7011e208e8120641b04a1686916af85e1e06a128681606614cf85e1e06a128711a058198553d23e178781a84a1c46816066154e489605cd02fe178781a84a1a0581985525817340bf85e1e06a128681,0x1e0c0fe1787c170781a070120581b046148612781760cb7065e232f495278962649b24a96a6116030306818301c1f82e0d0240e02a0b0260b92060c0707e0b834090380a82c0982e54d03c461b340f81606a128711b06614cc0c1a060c0707e0b834090380a82c0982e54e14d03c451b340f81606a12871,0x260f02e41e03f05c1a0481c0501505813078172a711b388e4c46a623a811d820dc106d0230311f0380a0300d0210a43483e030f01f82e0d0240e02a0b0260f02e54e14e236711c988d4c475023b041b820da0460623e070140601a0421486907c061e03f05c1a0481c0541604c1e05ca5c1182c406e20378,0x381606a1286c198681529c11e08afc1706812070140541604c18c4317c9c11e092fc1706812070140541604c18c43172f50e50b105f02c0d4250f1344a54b05340d9a07c0b035094360cc2994d036681cb12f81606a1285331229a06cd039605f02c0d4250d8330a65240f80c3c07e0b834090380a02a0b0,0x4360cc340a55608f0457e0b834090380a02a0b0260c6218be5608f0497e0b834090380a02a0b0260c6218b97a47243882f81606a128789a254a98381606a1286c19868154ac11ce08fc1706812070140541e0581306310c5d381606a1286c19868152f50ac11ce08fc1706812070140541e0581306310c5f,0xe2360cc2a9e9140f02c0d4250e2360cc2a9c912c0b9a05d03c0b035094360cc2a92c0b9a05d03c0b035094360cc29549120d8250b42c5c0b035094360cc340a64e08eb047e0b834090380a02a0f02c098318862e9c0b035094360cc340a57a44e08eb047e0b834090380a02a0f02c098318862f9c0b03509,0x503c0b035094360cc29940f02c0d4250] = true := by decide +kernel
def p0_5 : AtlasEntry := (14, e0 ++ [(5,11),(5,12),(6,12),(6,13)], x0 ++ [(6,11),(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 22 20 p0_5 [0xe22b0a62b4e0c3c461f42d0d4250e22b0a62b562037101e020fa1687816068140741506118846148652c406e203c181f02c0d0380e82a0c2310cc290c53880f0607c0b0340e03a0a8308c4330a431560237011e208e81e85a1a8711784316ab061b830f1187d0b4350e22b0a62b5ab160cc28530a11d61c,0xca5880dc4078303f05c1e0581a0701d0541886614862ca23900762037101e0c0fc17078160681c0741506118866148651a22c406e203c181f82e0f02c0d0380e82a0c2310cc290ca2c45808dc0478823a0481e85a1a84a1c45e10c5a9c0478823a0481e85a1a84a1c45e10c5aac186e0c3c461f42d0d425,0xc406e203c181f034090380e82a0c2310cc290c53880f0607c0d0240e03a0a8308c4330a431560237011e208e81e86a128511784316ab061b830f1187d0d4250a22b0a62b5ab08588160cc275309d5880dc4078303f05c1e0581a0701d05418866148632c406e203c181f82e0f02c0d0380e82a0c1310cc29,0x6118866148651a22c406e203c181f82e0f034090380e82a0c2310cc290ca2c45808dc0478823a0481e86a1285a1445e10c5a9c0478823a0481e86a1285a1445e10c5aac186e0c3c461f4350942d0a22b0a62b4e0c3c461f4350942d0a22b0a62b562037101e020fa168781a048140741506118846148652,0xc0478823e85a1a84a1c4511a45aac546e2a3c091f42d0d4250c62c5ab02b160cc28530a15880dc4078303f05c1e068120701d05418866148632c406e203c181f82e0f034090380e82a0c1310cc290ca5880dc4078303f05c1e068120701d0541886614862ca23900762037101e0c0fc170781a0481c07415,0xc07194669994b151b8a8f0647d0b435094388c62c4d211803b011b808f104740f42d0d4250e2288d2228b55808dc0478823a07a1686a12871144691145aac186e0c3e85a1a84a1c45115a6a51d880dc4078083f07816068120501d05418462148671c4066023c541f83c0b0340903a0a8310d4230c95808d,0xf41507b16c6b12c6f1e470140681086b2c406e203de579e0581a0481d054192290b011b808f104740f42d0d425090388a2348862d4e023c411d03d0b435094240e2288d2218b55830dc18788c3e85a1a84a1c4511a456b162c406e203c181f22c8f62d8d6258e03a0a8310ca580adc057882bea5a9aa4a9,0x880cd0079283e0581a0481d05419c6a1686b29d06ce83b251b928f1947d0b435094368b11345880dc4078303e0581a0481c0741506118865148649c4078303e0581a0481c074150611886514864ac186e0c3c461f42d0d4250e2288d22b5ab162037101e0c0fc1707816068120701d054188521947001e20,0xc465c232fa96a6a92a501a4b131b898f14c70a63e85a1a84a1625a0b011b808e81207a1686a128711445a89a2c186e0c3c461f42d0d4250e2288d22b4e0c3c461f42d0d4250e2288d22b4e203c041f42d0f02c0d0240a03a0a8308c4328a435960237011e208e81e85a1a84a1c4511a45a99c473a03b101b,0x11d0240f42d0d4250e2288d22d562037101e020ec1307816068120501d054188521a47001e200f41507b16c6b12c6919c70140681186b2c406e203ce539e0581a0481d0541a21a0b011b808f104740903d0b435094388a2348b56345880dc4078083a4491ec5b1ac4b14074150621a4b065b832e8196c0cb,0x12992c162037101be00fc1707816068120701d0541b062118521949f05d322e8196c0cb8465f12c4f52d4d5254ed328b208c162037101bc00f0607e0b83c0b034090380e82a0d8230a43293c0bb065b832e991788cbe2589ea5a9aa4a9da651640d82c046e023c411d0240f42d0d4250e2288d22d4e023c4,0x742d0d4250b23882f81606a1287896268922552982c417c0b0350943c4b13449] = true := by decide +kernel
def p0_6 : AtlasEntry := (17, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,1)], x0 ++ [(6,11),(6,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 22 11 p0_6 [0xc117c4b1384a12952f163237191e320f014074150761a4461827191e320f014074150761a446182b041b820f0347e0b83a8f02c0e028096300a4328400d100bdf60837041fa3c0b0380a02d8c0290c55820dc107e8f02c0e0280b6300a4315606b7035e0280d2304a20068805e920068805f80a0348bd0c0,0xa600f04461803c0501d0541c46110466a9606cb039301b822f89627094254a9e2ac06d603a581b2c0e4c074d03f45d154ab01b580e9606cb039301d340fd174552d42a806d4039601cd00d300782230c01e0280e82a0e230882334d4039601cd00d300782230c01e0280e82a0e2308823354b036581c980e,0x290cd5508da8472c239a11a608f04061823c4511d4551c0601006929616cb0b9305d820dc107c0b0380a02d8c033493194a5380a0348bd5580dac074b036581c980e9a07e8ba29956036b01d2c0d96072603a681fa2e8a65a45500da8072c039a01a600f04461803c0501d0541c461104669a8072c039a01,0x5800f500760837041e320fc1707816070140601a06c1484c18cac05b602ed417632b7195e322f094274952769a646948632222c106e083f45d19478160701405b1805219a7041fa2e8ca3c0b0380a02d8c0] = true := by decide +kernel
def p0_7 : AtlasEntry := (17, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,2)], x0 ++ [(6,11),(6,12),(15,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 22 11 p0_7 [0xc117c4b1384a12952f163237191e320f014074150611d8461827191e320f014074150611d846182b041b820f0347e0b83a8f02c0e02809634084328400d1013df60837041fa3c0b0380a02d8d0210c55820dc107e8f02c0e0280b634084315606b7035e82a0c2304a20068809e920068809fa0a8308bd140,0xa680f04461a03c0501d0541c46114466a9606cb039341b822f89627094254a9e2ad06d683a581b2c0e4d074d03f45d154ab41b5a0e9606cb039341d340fd174553542a806d4039601cd00d340782230d01e0280e82a0e2308a2334d4039601cd00d340782230d01e0280e82a0e2308a23354b036581c9a0e,0x210cd5508da8472c239a11a688f04061a23c4511d4551c0601406929616cb0b9345d820dc107c0b0380a02d8d033493194a53a0a8308bd55a0dad074b036581c9a0e9a07e8ba29956836b41d2c0d96072683a681fa2e8a66a45500da8072c039a01a680f04461a03c0501d0541c461144669a8072c039a01,0x5a00f400760837041e320fc1707816070140601a0421b04c18cad05b682ed017632b7195e322f094274952619da4211a632222c106e083f45d19478160701405b1a04219a7041fa2e8ca3c0b0380a02d8d0] = true := by decide +kernel
def p0_8 : AtlasEntry := (17, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,4)], x0 ++ [(6,11),(6,12),(15,1),(15,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 22 15 p0_8 [0x741507398e628e22bc077823c0501d0541b8611a46611860af04780a03a0a8370c2348cc230c14e00d034601a3f85e1c4511d45518c601a05c19419d1023d2faa01ac28d03060183c0501d05418c6b18aaa01ac28d03060183c0501d05418c6b18a9035c01af0140741506e1824809615e328ceb2aca54bc,0x55952a789c01ae00e64077803f85e1e0581c05018068170421484c194a705b382ebc17782bc2509d2549ba619a65c19a46994890aa01b500e5806b0a340c18060f014074150631ac629a8072c035851a060c030780a03a0a8318d6315500359918980fa16871144751546f1806819c471a4aa01b500f0140,0xf0140741507398e628e22bc077823c0501d0541b8611a46611860af04780a03a0a8370c2348cc230c15600e064681a300d1fc2f0e2288ea2a8c0340b832833a2047a9f54035851a060c030780a03a0a8318d631554035851a060c030780a03a0a8318d6315206b8035e0280e82a0dc3049012c2bc6519d6,0xa03a0a8308d22f558036c01de00fe17878160701406c18068170421484c194ab05b582ebc17782bc2509d2549ba619a65c19a46994890aa01b500e5806b0a340c18060f014074150631ac629a8072c035851a060c030780a03a0a8318d6315500399918980fa16871144751546f1806819c471a4aa01b50,0x46d423c4511d4551ce63992390af01de08e690780a03a0a8370c2348cc230c15e08e690780a03a0a8370c2348cc230c14a2400d107a0677c4907a068c0346f0e2288ea2a8c0340b833954235841a068c034788a23a8aa310d432534839035c01af0140741506e1824809611c81ae00d788a23a8aa3149118,0x8609b3476c23a611c368d340681a300d1e2288ea2a8c0340ce40801a0f17cd08f9164711446d1846910c5313464aa61726835341c81ae00d780a03a0a830490184a13a4a930cd3210a4314f1154236a11cb08d610681a300d1e2288ea2a8c4350ca5420e69462683e0581c4511d4551bc621a86711c6b2a8,0x218aa841d828dc147c0b03c8b2388a2308d2218a6328f8c803441f5a03bc01cc80d3407e0f02c0e0280d8300d0210a4260ce11f1900687d782e4d16a68bfa7094274952619a66691a67226293d6c9eba0f5f22c8e2288c90485780e4d06a683c0501d05418469198461829341a9a0f014074150611a46611,0x107c0f42d0e4290c435080280ce7c854c2da617206b8035e0280e82a0c15300da14626a340c18060fd1747014074150631ac692a606d303c6519d655952a80a601b428c4d46818300c1fa2e8e0280e82a0c6358d254c0da6078ca33acab2953009012c23c4511d455180681085218ac4511d455180681085,0x905f12c4e1284a54c00ce8811f178068811f17d420ec006e0035841f03d0b4390a4310d4200a032833a2047c5e01a2047c5f5083b001b800d6107c0f42d0e4290c435080280ce0ce8811f178068811f17d420ec006e0035841f03d0b4390a4310d4200a032672033a2047c5e01a2047c5f5083b001b800d6,0x8cc230c13780ef04780a03a0a8308d23308c305e0839901ac08fc17078160701406c18068108521306b299075e036f01de08f014074150611a46611860aa606d303e2589c2509b254aa03c10732035811f82e0f02c0e0280d8300d0210a4260d65780dbc077823d87014074150611a46611860aa606d3039,0x5e00fc1073203f05c1e0581c0501b0601a0421484c1a4af05b782ef0573203c2509d2549b0619a66691a692282f007e0839901ac28fc17078160701406c18068108521306b1282bc06de03bc11e0280e82a0c234] = true := by decide +kernel
def p0_9 : AtlasEntry := (17, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,9)], x0 ++ [(6,11),(6,12),(15,1),(15,2),(15,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 22 12 p0_9 [0xc200a0230ce5540ea6074b03a681b2c0f094254b143898562616c0074083c101ea3c0e22a8e0300ac200a0230ce5540ea6074b03a681b2c0f094254ad42c106b023f07816070140601a04214846192b041b408f816070140601a0421484618b288c115e0280e82a0c2348c6218c182460280e82a0c2348bd,0xda047c0b0380a0300d0210a4230c55540ea6074b03a681b2c0d53898562616c0074083c101ea3c0e22a8e0300ac200a0230ce5540ea6074b03a681b2c0d4b943898562616c0074083c101ea3c0e22a8e0300ac200a0230ce5540ea6074b03a681b2c0d4b543898562616c0074083c101ea3c0e22a8e0300a,0xe03c0501d054198611a46310c60a70074c239a11b8388a23a8aa318c034098210a4339e0839a01b408f8160701406c180681085213062a9a1780a03a0a8330c2348c12405340ec117c4b1384a129560837041ac08fc1707816070140601a04214846194b041b820da047c0b0380a0300d0210a4230c53820,0xaa01b500e58073403c111e0280e82a0e230882288ca5828dc146b003e85a1e4591c4511846910c5311c6b258078223c2509d2549866998e43992890a991b4c8ea04706037041b408c0c07c0b0380a0300d0210a431872138239701e0280e82a0cc308d2318863052] = true := by decide +kernel
def p0_10 : AtlasEntry := (17, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,10)], x0 ++ [(6,11),(6,12),(15,1),(15,2),(15,4),(15,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 22 12 p0_10 [0xc200a0230ce5540ea6074b03a681b2c0f094252b123898562615c0074083c101ea3c0e22a8e0300ac200a0230ce5540ea6074b03a681b2c0f094252ad21c106b023f07816070140601a042148461927041b408f816070140601a0421484618b288c115e0280e82a0c2348c6218c182860280e82a0c2348bd,0xda047c0b0380a0300d0210a4230c55540ea6074b03a681b2c0d33898562615c0074083c101ea3c0e22a8e0300ac200a0230ce5540ea6074b03a681b2c0d2b923898562615c0074083c101ea3c0e22a8e0300ac200a0230ce5540ea6074b03a681b2c0d2b523898562615c0074083c101ea3c0e22a8e0300a,0x1e0280e82a0cc308d2318863055803a611cd08e0646e0e2288ea2a8c034098210a4339e0839a01b408f8160701406c180681085213062a9a1780a03a0a8330c2348c12405340dc117c4b1384a12a560837041ac08fc1707816070140601a04214846194b041b820da047c0b0380a0300d0210a4230c53820,0x5500da8072c039a01e088f0140741507118441144652c146e0a35801f42d0f22c8e2288c2348862988e3592c03c111e1284e92a4c334cc721cc944854c8da6475023b041a180da0460603e0581c050180681085218c390ac11cd80f014074150661846918c431829b0] = true := by decide +kernel
def p0_11 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,17),(15,18),(17,0)], x0 ++ [(6,11),(6,12),(15,1),(15,2),(15,4),(15,9),(15,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 22 8 p0_11 [0xc107ac83e0581c0501806810852192a4a201a20fb041b820e0347ac83707816070140601a042148672c106e083e0581c0501806819319093e201a20f4d01d820dc107ac83f0781607014065180681085219c9c2201a0efb595bacaf5a1784a13a4a930cd33b4ad324f216b237591e0280e82a0c2348c18c0,0x743ed646eb23d641e0280e82a0c2348cc230c15ac8dd647ac83c0501d054184691984618293e201a20fb041b820f5907e0b83c0b0380a0300d0210a4339593e201a1f493e201a1f27c4033a1f6b2b7595eb22f094274952619a66691a67226270880677bec106e083d641f02c0e0280c034084290c95820d,0x79019df10124faa11b508e58473423c101e2288ea2a8e030080280d641077c4047d2c2d961760837041f02c0e0280c0340c949f100d107a680cf0073a035d01d83c0b0380a0300d02e08429098338493e201a1f268b4f05cd22f0942749526e9866999a4699c898a6f5b37af816070140629e412424f8806,0xaa51b528e594760837041f02c0e0280c034084290ca54a0ec006e0035941e080f81607a1687214870180401406b2a946d4a39651d820dc107c0b0380a0300d032632154a36a51d820dc10784a13a4a930cd3210a432982c3e4591e0581c05018a] = true := by decide +kernel
def p0_12 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,17),(15,18),(17,4)], x0 ++ [(6,11),(6,12),(15,1),(15,2),(15,4),(15,9),(15,10),(17,0)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 22 12 p0_12 [0x7d820dc107c0b0380a0300d031517c803441f1a033c01ce80d7407e0f02c0e0280c034098210a42e0d2122f900687d1a2e3c172c8bc2509d25499a619a66e93a692280917c80343e8d071e039641e0280e82a0cc308d23709c30546838f01cb20f01407415066184691b84e18278890f5f02c0e0280c9048,0x466c2380d1a168c0b4788a23a8aa300d0260d654c2da6171b0b9641c85ae02d780a03a0a8330c12403c47820ea14760837041b428f816070140601a04214864aa14760837041b428f816070140601a04214864a7200cef8bd077c8048bc677c8048be58473423c101e2288ea2a8e030080280d241077c804,0xc4178203e0689227018056140461a4da0c18b5062d518b655165e030f01e002e1417e4e82a0c83d4812c99418316a0c5ba316caa2cbc061e03c005c282fc9d0541907a902572e82c116e08b5855f93c4b1384a1304d1214a5234cd9c084451a0d8d071e039641a3a0c1d0780a03a0a8330c2348c23568e98,0x230ce5882dc4178203e06892270180561404619cd98c18b5062d518b656165e030f01e002e1417e4e82a0c83d4812c99318316a0c5ba316cac2cbc061e03c005c282fc9d0541907a902572e62c116e08b5855b93c4b1384a1304d1214a5234d1a405800dc0074283c101f0388e0300ac200a0230d25882d,0xf014074150661846918c43184bc11c780e590780a03a0a8330c2348c6218c29c054c2da6174d0b9641e0280e82a0cc308d23089014d0bb041b820f816070140601a062bc10760837041ac28fc1707816070140601a042148461acc105e0280e82a0c2348c6218c15800dc0074283c101f0388e0300ac200a,0x178238f01cb20] = true := by decide +kernel
def p0_13 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,17),(15,18),(17,7)], x0 ++ [(6,11),(6,12),(15,1),(15,2),(15,4),(15,9),(15,10),(17,0),(17,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 22 10 p0_13 [0x4999b380b041b820f0547c0b0380a0300d0210a432612138be401a1f4683b691bb48f690780a03a0a8308d23709c30982a3e0581c050192a424019e2f8480341e2fb051b828f5947c8b2388a2308d2218a6368ce4e2f900687db48dda4780a03a0a8308d230612012160837041e1284e92a4c334c84290c5,0x31086728d07600b7005e082f014074150611a440942608d04760037001e080fc1c8701804610050128692c416e20bc101f83c4d1380c0230a0250d26d05882dc4178203f0789a27094270180461004a1a4ca0b105b882f0407e0f1344e1284e03008c20094349741608b7045e00af896270942609a24294a,0xa44314c672c146e0a3c101f22c8e2288c234886298cea4c51a0d8d07608b7045e0a2f014074150611a44294a6142628d06c683b6d1bb68f6d06b6831b41e0280e82a0c2348c204c5820dc10782a3e0581c05018068108521927041e0a8f816070140601a042148649c1478203e06d1e4591c4511846910c5,0x160a37051e080f916471144611] = true := by decide +kernel
def p0_14 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,17),(15,18),(17,16)], x0 ++ [(6,11),(6,12),(15,1),(15,2),(15,4),(15,9),(15,10),(17,0),(17,4),(17,7)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 22 12 p0_14 [0x6ce41e42c106e083e0581c050180681085218ab041b820f0147e0f02c0e0280c6300d0210a4248ca5820dc1078023e0581c050180681085212466ce22c106e083c011f82e0f02c0e0280c6300d0210a4248ce5820dc10780a3e0581c050180681085212464ca22c016e00bc105e0280e82a0c234881284c1,0xa4248ce5820dc10780a3c2509d25498669908521923411d800dc0078203f0721c060118401404a1a4b105b882f0407e0f1344e03008c28094349b41620b7105e080fc1e2689c2509c06011840128693282c416e20bc101f83c4d1384a1380c023080250d25d05820dc1078023e0581c05018068108521246,0x33801d800dc0078203dc701805a100501286927407620b7105e080f89a2701805a1404a1a4da09d01d882dc4178203e2689c2509c060168401286932827407620b7105e080f89a270942701805a1004a1a4ba0898b041b820f0147c0b0380a0300d0210a4248c99c83820f0047e0f02c0e0280ca300d0210,0x160837041e028f816070140601a04214849194b041b820f0047e0f02c0e0280c034084290923393a0] = true := by decide +kernel
def p0_15 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,8),(7,15),(8,16),(15,17),(15,18)], x0 ++ [(6,11),(6,12),(15,1),(15,2),(15,4),(15,9),(15,10),(17,0),(17,4),(17,7),(17,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 22 15 p0_15 [0x215503b001b800d6a078203e0581f85e1d8561c0601005019c9c5f200d0fba91bd48fa90780a03a0a8308d23f0bc30575237a91f520f014074150611a47e17860ac006e0035a81e080c4e07c0fc2f0ec2b0e030080280ce5d48dea4780a03a0a8308d230650012160837041f02c0e0280c034084290c5944,0x981ccc0d6606d3037045f12c4e1284a95403300e580734034c01e088c3007e8da380a03a0a8388c2208d654c0e6606b3036981d822f89627094252a600602c106e083c105f02c0e0280c034084290c95820dc1078023b04c1e0581c05018c601a042148491a4b005b802f041780a03a0a8308d2204a13061,0x4611446b2a60733035981b4c0dc117c4b1384a12a5500cc039601cd00d340782230d01fa368e0280e82a0e2308a235953039981acc0da607608be2589c25094a980280b041b820fc1b0751546d1e0581c05012c601486b3a9aa70140691826601cb00e68069803c1118600fd1b4701407415071184411aca,0x3060183f46d1c0501d05418c6b1aca981ccc0d6606d303c6519d655952a80a601b300e6806d0a340c18060fd1b47014074150631ac6b2a60733035981b4c0f19467595652a601202c106e083f06c1d4551b478160701404b1a0421acea6a9d05418460998072c039a01a680f04461a03f46d1c0501d0541c,0x3a0a8308d230953039981acc0da606e08be2589c250952a809c11cc370e0280e82a0c2348c254c0e6606b3036981d822f89627094252a6029846cc239a11f8360e2288ea2a8c034084290d654c2e6616b30b6985cd08e40d7006bc4511d4551ac4a8a985ccc2f014074150611a460a9806cc039a01b428d0,0x2fb001b800d66078203e07a168721487018056100501b0672b0900677bec116e08bd645f12c4e1284c134485294ce7cc522f900687ce2f900687db48dda4780a03a0a8308d230650012160837041f02c0e0280c034084290c53820f816070140601a04214862a61b87014074150611a4612b04730dc380a0,0xb045b822d615764f12c4e1284c1344852949d33670212126835341cd20d1d060e83c0501d0541b8611a46116b46cc233611c068d0b4605a3c4511d455180681706b26616b30b9a41c85ae02d780a03a0a8370c12403c8248522f900687ce2f900687db48dda47b483c0501d054184691b84e184848033be,0x41ea4095cb98b045b822d615664f12c4e1284c1344852949d34690160037001d0c0f0407c0e2380c02b0802808c349620b7105e080f81a2489c060158501186936830e2d438b54e2d95459780c3c07800b8605f93a0a8320f5204b265061c5a8716e9c5b2a8b2f018780f00170c0bf274150641ea4095cba,0xdc106b0a3b04c1e0581c05018068108521386b3041780a03a0a8308d23388e30560037001d0c0f0407c0e2380c02b0802808c339620b7105e080f81a2489c060158501186736630e2d438b54e2d95859780c3c07800b8605f93a0a8320f5204b264c61c5a8716e9c5b2b0b2f018780f00170c0bf2741506,0xd0541846910a529850a89341a9a0edb46eda3db41ada0c6d0780a03a0a8308d230815160837041e1284e92a4c334c84290c93c85e08e690780a03a0a8370c2348ce238c25e08e690780a03a0a8370c2348ce238c29c04cc2d66173483c0501d0541b8611a4611202c106e083e0581c05018068192f041d82,0xa428084349b41d00bb105b882f040760d1384a1380c029080210d26507402ec416e20bc101d8344e1284e0300a42008434974113270160837041f02c0e0280c034084290c98485828dc1478203e4591c4511846910c531acb051b828f0407c8b2388a2308d2218a635a75126835341d822dc117828bc0501,0x39d00bb105b882f040760d1380c0290a0210ce6cc7402ec416e20bc101d8344e1284e0300a420084339931d00bb105b882f040760d1384a1380c029080210ce5cc450a405822dc117802bb27896270942609a24294a4999cb001b800f040760f0388e0300a4200a0210d27402ec416e20bc101d8344e0300,0x5820dc107c0b0380a0300d0210a4329600b7005e082f014074150611a440942612c116e08bc015d9264f12c4e1284c1344852949335ab01608b7045e00acc9e2589c2509826890a52926692c006e003c101d83c0e2380c029080280843] = true := by decide +kernel
def p0_16 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,11),(7,15),(15,1)], x0 ++ [(6,11),(6,12),(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 22 11 p0_16 [0xc55828dc1478183e8741c2509286514458a4c0760a3ec5b142c40b165b8b2f030784a13a4ad5180d8c071c23b241b920e1646f0a3c991f62d8f02c0c02b0c25828dc1474983c0c1f42d0e83d8b6250a22c4e0a3a4c1e060fa168741ec5b12851162b051d338fb16c50a99c7d8b62846b160237011e0280bd,0x5880dc4078b230301f02c0e0280e82a0c2348c55320d304760037001c1a8f10061823ec5b1d46b1e0581086928356c1abb101b880e0c17aca8308c51444980ec147d8b628560a3ec5b1429301d808ec406e203c1418180d51a07014074150611a46219cb011d880dc40783030301f0380a03a0a8308d2310,0x29306c983b051b828f0307d0b43a094328a22c9498364c1d828dc1478183e85a1d04a19451164d60b011d880dc4078b230301f02c0e0280e82a0c2348c5] = true := by decide +kernel
def p0_17 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,11),(7,15),(15,2)], x0 ++ [(6,11),(6,12),(7,8),(15,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 22 13 p0_17 [0x4451a446182a651d120f91647816077124451a4461824588c11d920dc9070ea3c641f62d8f22c8f02c0922288430946036301d380e3507e8ba284c603a701c6a0fd1745085629946cca34d01d828dc1470683c6518680f41a8511626651a680ec146e0a38341e328c3407a0d4288b15808dc04714a8308bd,0x1478183a078160741684a1204411841172b051b828f030740f02c0e82d09424088230822e5a8162cb71658680ea1c2509d256ab406da03b431d218d90c70b034d01f42d0c82995a036d01da18e90c6c8638581f42d0c82a95a036d01da18e90c6c8638581f42d0c82954911e23a651d120f9164781607712,0xa13a4ed314c1350543d0b43d8a182050240d43d0b43d8a22da0d1a070b034d01d0240d43d0b4370c829a0810983b061b830f030740f02c0e82d09424088230822d560c37061e060e81e0581d05a12848110461045ab90381606a1e85a1ec5121a06b6838581a680f81606a1e85a1986414d04084c1d828dc,0x18083ec5b1a479164781607012445108610d0162c0bc041b302fb16c689e2589c2509d2612602a1e85a1ec50ba1687b142b401d888dc4478c83a0781607014074150761b462118692b40736834e41cd40d6a070b034d01d43d0b4320a67202ec196e0cbc645d13c4b1384] = true := by decide +kernel
def p0_18 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,11),(7,15),(15,16),(15,17),(11,1)], x0 ++ [(6,11),(6,12),(7,8),(15,1),(15,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 22 7 p0_18 [0xa03a0a8330dc310d258cadc657838bea5a9d2549aa7394e779c66e1a45a0b191b8c8f0707d0b43a0a8350e6298ee2c4e323c1c1f42d0e82a0d4398a63b8b15380d9c073823b101b880cd44792a3e0581c4511ec6e12c6929c16ce0bb255b92afd97677162360a701b380e3507e8ba284ce038d41fa2e8a1,0x14e036701d880dc4078c830701f02c0d038] = true := by decide +kernel
def p0_19 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,11),(7,15),(15,16),(15,17),(11,3)], x0 ++ [(6,11),(6,12),(7,8),(15,1),(15,2),(11,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 22 12 p0_19 [0x62d8a22c548636431fd2f4a143053c0d9e0748636431c2c0f80c7e0b8320a653c0d9e0748636431f018fc17064154a781b3c0e90c6c863e031f82e0c82954914c236611cf08c58478283c4511d0491d86911864998473c231611e0a0f114474124761a446192a785b3c2ec146e0a3a605c93d8b6250b1230,0x288aa4d05180d8c0764837241e020d0c060603e0581c0601a05618b180a431b218fa16850c102780760a37051e82a0f62d894288b15828dc147a0a83d8b6250a22c4d483b101b880de00782830311fc2f0d0380a03a0ec3488c338e02390c1e060f51547d1c0501d0691884d1929e01d828dc147d0e82a0f,0x340ac318c6233711d800dc0074b03c901a188c0c47c8b2388a2308d2228d63c45920dc907218bc0c5f12c4e1284e9340c52b0c15180d8c0764837241b848f010686030301f02c0e0300d02b0c6a4034e0e43066023c0c1ec3c0b0380a03a0e631082349481808a1d90301143d4c0e6606d3038581f42d0c8,0xdc906e143c041a180c0c07c0b0380c0340ac30a910b38390c19808f0307f0f02c0e0280e8398c4208d2520602287640c0450f33035981d4c0e1607d0b4320a22a934146036301d920dc907808343018180f8160701806815860c22290c6c863e85a143140a301b180ec906e483c041a180c0c07c0b0380c0,0xa300d2a3a301b180ec906e483c041a180c0c07c0b0380c0340ac318f0148636431f42d0a13218fa16850a8c06c603b241b920f010686030301f02c0e0300d02b0c23188cdc4760037001d2a0f240686230311f22c8e2288c23488a358f0164837241c862f0317c4b1384a13a4d0314ac31546036301d920,0xa301b180ec906e483c041a180c0c07c0b0380c0340ac30946036301d920dc907808343018180f81607018068158615202a416d20ba301b180ec906e483c041a180c0c07c0b0380c0340ac3] = true := by decide +kernel
def p0_20 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,11),(7,15),(15,16),(15,17),(11,4)], x0 ++ [(6,11),(6,12),(7,8),(15,1),(15,2),(11,1),(11,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 22 9 p0_20 [0x4288b14f80e3c074c831f01f82e0f03d0e82a0943b0b024088340b651e2e9f16cf8ba605b1e2fd9766c9926299a7499e5b09a27c07602370118780f51547014074150611a0691a864ac046e0230f01ea2a8e0280e82a0c2340d2350c94f80ec146e0a31f01f43a0a83d8b6250a22c54f8367c1e1284a1430,0x2d0c9314943a4902d84d14f8367c1f42d0a133e0fa16850a7c071e03a6418f80fa1e0581d0541684a1d848110681045b29f06cf83e85a142e409f01c780e99063e03e878160741505a12876120441a041174a7c1b3e0fa16850b5027c0760a370518f80f41507b16c4a14458ac146e0a31f01e82a0f62d89,0x27c071e03a6418f80fa16878160741504a1d8481106816ca3c5b1e2e9f16cf8ba605f4] = true := by decide +kernel
def p0_21 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,11),(7,15),(15,16),(15,17),(11,9)], x0 ++ [(6,11),(6,12),(7,8),(15,1),(15,2),(11,1),(11,3),(11,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 22 12 p0_21 [0xc8e2288c2348aa2008a220ce4c08dc007f8f22c8e22f8c2348c62188e298c93800ff1e4591c45f1846918c4311c53192e225588959b01d380c9c0760a3e8741504a1544511c51164c22b508ad89c1c2e0ea9d050a24198162c0bc041e1284e935491300c5230c55445302f105784a13a4e330c8729cc1824,0xc321ca73162913023b001b800ff17c79164711846918c4311c531949c11d020d8107e8ba3f0f22c8e2288c2348aa2108a230d61382c5c17f8be384a13a4d5344c2318c5238c94484e00e8146c0a3c041f02c0e0300d02108c290c55028d81478083e0581c0601a0421185218a9811d800dc007e8ba3e0f22,0x1fa2e8f83c8b2388a2308d22a8802288833930237001de3c8b23889e308d231886238a6324e003bc791647113c611a46310c4714c64b8895622566c074e032701d828fa1d0541285d1144714459308ad422b527070b83aa74142890a6058b02f010784a13a4d5244c03148c305500cc0bc415e1284e938c,0x46110c53192f90b105e1284a54c08ec006e003bc4f1e4591c4611a46310c4714c652704740836041da268bc3c8b2388a2308d22a8842288c3584e0b1705de278e1284e9354d1308c63148e3251213803a061b030f0107c0b0380c034084230a430540c36061e020f816070180681084614860a6047600370,0xe1707a0a26a04c00ec046e023e0581c0601a0621084614866ac046e023e0581c0601a0621084614866a704740036001f82e0f22c8e2288c2348aa2008a220d27116ac45ad380f9806ce03b051b728c394760e82a094238a22c9540ce0b1705e1284e9354d1300c43148c3351314c036601e208f0140741c,0x220ac230c52d94e036701ce20ec1474123d0541a84a14458b582a4c6d263a531b298e90c6c8638581c8350aa2305498da4c74a636531d218d90c70b83d0510d829806cc03c411e0280e82a0e2308d2218a6324cc03c411e0280e82a0e2308d2218a6325538369c1cce0d67070b83d0512a706d38399c1ace,0x5380d9c073883b051d048f41506a12851164a701b380e7107620be0741506a142681d2481105611862974a701b380e710760a3a091e82a0d4250a22c5cc14e036701ce20ec417c0e82a0d4384d03a490] = true := by decide +kernel
def p0_22 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,11),(7,15),(15,16),(15,17),(11,10)], x0 ++ [(6,11),(6,12),(7,8),(15,1),(15,2),(11,1),(11,3),(11,4),(11,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 22 12 p0_22 [0xc8e2288c2348aa2008a220ce4c08ec007f8f22c8e22f8c2348c62188e298c95800ff1e4591c45f1846918c4311c53192e225588959701d580c5c06e0a3e8741504a1544511c51164c22b508ad8ac1c360ea9d050a24198162c0bc041e1284e935491300c5230c54c45302f105784a13a4e330c8729cc1828,0xc321ca73162a13023b001b800ff17c79164711846918c4311c53194ac11d020d8107e8ba3f0f22c8e2288c2348aa2108a230d61582c6c17f8be384a13a4d1354c2318c5238c94485600e8146c0a3c041f02c0e0300d02108c290c55028d81478083e0581c0601a0421185218a9811d800dc007e8ba3e0f22,0x1fa2e8f83c8b2388a2308d22a880228883393023b001de3c8b23889e308d231886238a63256003bc791647113c611a46310c4714c64b8895622565c0756031701b828fa1d0541285d1144714459308ad422b52b070d83aa74142890a6058b02f010784a13a4d5244c03148c305300cc0bc415e1284e938c,0x46110c53192f907105e1284a94c08ec006e003bc4f1e4591c4611a46310c4714c652b04740836041da268bc3c8b2388a2308d22a8842288c358560b1b05de278e1284e9344d5308c63148e3251215803a061b030f0107c0b0380c034084230a430540c36061e020f816070180681084614860a6047600370,0xe1b07a0a26a04c00ec046e023e0581c0601a0621084614866ac046e023e0581c0601a0621084614866ab04740036001f82e0f22c8e2288c2348aa2008a220d27116ac45a8b80f9806d6037051b728c394760e82a094238a22c9340d60b1b05e1284e9344d5300c43148c3351314c036601e208f0140741c,0x220ac230c52d956036b01d620dc1474123d0541a84a14458b582a4c6d263a531b298e90c6c8638581c8350a62305498da4c74a636531d218d90c70d83d0510d829806cc03c411e0280e82a0e2308d2218a6324cc03c411e0280e82a0e2308d2218a632555836ac1cd60d6b070d83d0512ab06d5839ac1ad6,0x5580dac0758837051d048f41506a12851164ab01b580eb106e20be0741506a142681d2481105611862974ab01b580eb106e0a3a091e82a0d4250a22c5cc156036b01d620dc417c0e82a0d4384d03a490] = true := by decide +kernel
def p0_23 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,11),(7,15),(15,16),(15,17),(11,18),(8,12)], x0 ++ [(6,11),(6,12),(7,8),(15,1),(15,2),(11,1),(11,3),(11,4),(11,9),(11,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 22 10 p0_23 [0x220c55828dc147804bd0541c2509284d14458c502c146e0a3c041d2350f02c0e02a8c034084220a43194820cd01d90419a03d4c0e66070b03e86a1706c190532c146e0a3c041d2350f02c0e02a8c021088290c59c4580adc057882ba2759c2509d26198a44182b051b828f0097a0a8384a12508a288b1820,0xf030740ea2a8e0280a83108e338e2037801e0c0c0c47c0fc2f0e0280a83b0d2230c91b054384a128560c37061e020e91a87816070154601a04211052184a4106680ec820cd01e660753038581f4350d82e0c829960c37061e020e91a87816070154601084414860ce02c056e02bc415d12ace1284e930cc5,0x33433160a37051f43a0a8350e128494288b14f80d3c0754831f01f82e0d03a0a8350b43f0b0240883c0b653e2d9f17278baa05a9e2ec9d6559926299a7c98e5b09a26247602370118780e81d4551c0501d05418c6918866ac046e0230f01d03a8aa380a03a0a8318d2310cd2303260e530760237011c860,0x5808dc0478823a0751547014074150611a46219c9391ccc0ec406e203c18181c8f81a87014074150611a462194f98b011c980ec406e203c1818180f81c0501d05418469188652c0472603b101b880f06060603e0701407418469188654242469760237011cb3acab380a] = true := by decide +kernel
def p0_24 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,11),(7,15),(15,16),(15,17),(11,18)], x0 ++ [(6,11),(6,12),(7,8),(15,1),(15,2),(11,1),(11,3),(11,4),(11,9),(11,10),(8,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 22 14 p0_24 [0x330c8340a65344540e1a070b03d0541a86619068154968b101b880ed1e07014074150611a44510c649c40768f0380a03a0a8308d2228863254c2366119508c68478803b471144751544d1a0421486922a170d0bb101b880e899a501224a9846910c64a651740e82a0e13a494354882b08c314b52488206a0,0x93880f81b47014074150611a44511c64a9846cc232a118d08f100768e2288ea2a89a34084290d22542e1a1762037101d1334a024495308d2238c94ca2e81d0541c2749286a910561186296a4911408a81c340e160740e82a0d4330c8299804bd8561a074150709d24a1104618a5aa2a070d038581e82a0d4,0x73483e07a1a0741506a1686e12044160461045d21a1760a37051cd3a0a8324b4250b12305428495038681c2c0e81d0541a8661905330097b0ac340e82a0e13a4942208c314b52540e1a070b03d0541a8661906814ca684a81c340e1607a0a8350cc320d02a92d162037101f0368e0280e82a0c23488a238c,0x8c314b92488207205828dc147c0b03d0d03a0a8350b4250902208c208ba5828dc147d0e82a0d42d094230a22c4e0a3e8741506a1684a118511627101e0a0f81b075154681c0501d05418469108451acb051b828f0517c0f4340e82a0d42d0902208c208b95828dc147d0e82a0d42508c288b17307828d3c0,0x68d038581e82a0d4370c83c0a65384540d1a070b03d0541a86e19078154970b101b880ed1e07014074150611a44510c649c40768f0380a03a0a8308d2228863254c2366119508c68478803f471144751545d1a0421486922a168d0bb101b880f89ba701624a9846910c64a651740e82a0a13a494354882b0,0xe82a0c23488a238c93880f81b47014074150611a44511c64a9846cc232a118d08f1007e8e2288ea2a8ba34084290d22542d1a1762037101f1374e02c495308d2238c94ca2e81d054142749286a91056118629724911408a81a340e1607c0e82a0d4370c8299804bd8561a074150509d24a1104618a5ca2a0,0x288b16b07830d3c073483e07a1a0741506a1686e12044160461045b11a1760a37051dd3a0a8324b4250b12305428495034681c2c0f81d0541a86e1905330097b0ac340e82a0a13a4942208c314b92540d1a070b03d0541a86e1907814ca704a81a340e1607a0a8350dc320f02a92e162037101f0368e0280,0xdc407c0cd2ac95234c232452150a18205830dc187c0b03d0d03a0a8350b4250902208c208b65828dc147d0e82a0d42d094270a22c4e0a3e8741506a1684a138511627101e0c0f81b075154681c0501d05418469108451acb061b830f0517c0f4340e82a0d42d0902208c208b55828dc147d0e82a0d42509c,0x1607014074150611a443192a611b308c684788039871144751547018068108521a48685d880dc406b30be0581c05012a611a443192490b001b800f1007d8ea2a89a3c0b0258e02388434960237011e208fa1d4551a879164721c451184691b4451acb105b882f0517c4ea2c4d1384a13a4cd314d16505880,0x1b880f81d66696a46984648a42a1431408681c2c0f41506a1905321607a0a8350c829a0910d038581e82a0f1350b1320a67244340e1607a0a83c4d42c4c8299a910d036605c2c0f41506a190709425321a06cc0b8581e82a0d4320e1284aa9a45245880dc407c0ca2c0e0280e82a0c234886324e203e065,0xb0328e0280e82a0c23488e3254c2366118d08f100770e2288ea2a8e0300d0210a43488d0bb101b880da617c0b0380a0254c23488e32492160037001e200fb1d455134781604b1c047108692c046e023c411f43a8aa350f22c8e4388a2308d23688a359620b7105e0a2f8962551a2709427499a629a2ca0b1,0xb03d0b4380a0364e4348c92481b054284848d038581e82a0d4320a642c0f41506a1905345211a070b03d0541e26a1626414ce484681c2c0f4150789a85899053352298168d038581e82a0d4320e1284a65302d1a070b03d0541a8641c250955348a48b101b880f8160651c0501d0541846911c649c407c0,0x2acc9364b61345828dc147d0b43a0a8324942c49e039a41f42d0d03a0a8350f037090220b02308a2d9cc09e039a41f42d0d03a0a8350f037090220b02308a2e9ac08c1620371018188f81607a1687014074150721a4421946601d308d984788030e11e8388a23a8aa380c02c8c835962037101cd02c0c47c,0x51f42d0e82a0d4250a22c9620b7105e0a2f81e85a1a0741506a142481104618a5d2c146e0a3e85a1d0541a84a14458b982c416e20bc145f03d0b4340e82a0d4384902208c314b65828dc147d0b43a0a835094288b16b02780e6907c0f42d0d03a0a8350dc240882c08c2d9278b4f15cd02d4f17c0f42d0eb,0x160a370] = true := by decide +kernel
def p0_25 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,12),(7,15),(15,1)], x0 ++ [(6,11),(6,12),(7,8),(7,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 22 11 p0_25 [0xc55830dc1878183e8741c2509286514456a4c0760a3ec5b142b40b165b8b2f030784a12a4b14980d4c069c23b241b920e1a46f0a3ca91f62d8f02c0c02b0c25830dc1874983c0c1f42d0e83d8b6250a22b4e0c3a4c1e060fa168741ec5b1285115ab051b338fb16c50999c7d8b62846c160237011e0280bd,0x5880dc4078b230301f02c0e0280e82a0c2348c52608d990760037001c1a8f10061823ec5b1d46b1e0581086928356c1abb101b880e0c17aca8308c51444980ec147d8b628560a3ec5b1429301d808ec406e203c1818180d51a07014074150611a46219cb011d880dc40782830301f0380a03a0a8308d2310,0x29306c983b061b830f0307d0b43a094328a22b9498364c1d830dc1878183e85a1d04a1945115cd58b011d880dc4078b230301f02c0e0280e82a0c2348c5] = true := by decide +kernel
def p0_26 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,12),(7,15),(15,2)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(15,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 22 13 p0_26 [0x4451e446182aa51d120e9124781607f164451e4461824604c11d920dc9070ea3c641f62d8d2248f02c0b22288430926035301d380d3507e8ba284a603a701a6a0fd1745085829986ccc34d01d830dc1870683c6618680f41a85115a6661a680ec186e0c38341e330c3407a0d4288ad5808dc047a0c5308bd,0x1478183e068120741684a1604413841172b051b828f0307c0d0240e82d0942c088270822e5a8162cb71658680ea1c25095258ab406da03b431d218d90c69a034581d4250d82995a036d01da18e90c6c8634581d4250d82a95a036d01da18e90c6c8634581d4250d82954909e23aa51d120e9124781607f16,0xa12a4ed314c135074350942d8a182050240f4350942d8a22da0d1a069a034581d0240f435094370d829a0808983b061b830f0307c0d0240e82d0942c088270822d560c37061e060f81a0481d05a128581104e1045ab90381607a1a84a16c5121a06b6834d01a2c0f81607a1a84a1986c14d04044c1d828dc,0x18083ec5b1e469124781605016445108610d0162c0bc041b302fb16c789a2489c250952612603a1a84a16c50aa1285b142b401d888dc4478c83e0681207014074150761b462118692b40736834e41cd40d6a069a034581f435094360a67202ec196e0cbc645f134491384] = true := by decide +kernel
def p0_27 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,12),(7,15),(15,16),(15,17),(12,1)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(15,1),(15,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 22 7 p0_27 [0x8330dc310d25252d9297634b71a5d0d2e4197838bea5a9d2549aa6e1a45a0b1a1b8d0f0707d0b43a0a8350e6298ee2b4e343c1c1f42d0e82a0d4398a63b8ad5380d9c073823b101b880cd44792a3e0581c4511ec6e12c6929c16ce0bb255b92afd9767715a358a701b380d3507e8ba284ce034d41fa2e8a1,0x14e036701d880dc4078d030701f02c0d0380a03a0a] = true := by decide +kernel
def p0_28 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,12),(7,15),(15,16),(15,17),(12,3)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(15,1),(15,2),(12,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 22 12 p0_28 [0x62d8a22b548636431fd2f4a142c53c0d9e0748636431f018d1607a0a8360a653c0d9e0748636431f018f41506c154a781b3c0e90c6c863e031e82a0d82954914c236611cf08c58478303c4511d0591d87911864998473c231611e0c0f114474164761e446192a785b3c2ec186e0c3aa05d93d8b6250ad22c,0x288aa4d04980d4c0764837241e020d0c060603e058140601a05618b180a431b218ea12850c102780760c37061e82a0f62d894288ad5830dc187a0a83d8b6250a22b4d503b101b880de00783030311fc2f0d0380a03a0ec3488c338e02390c1e060f51547d1c050150691884d1929e01d830dc187d0e82a0f,0x340ac318a6233711d800dc0074b03c901a188c0c47c8b2388a2308d2228d63c45920dc907218bc0c5d1244e1284a9340c52b0c14980d4c0764837241b848f010686030301f02c0a0300d02b0c6a4034e0e43066023c0c1ec34090380a02a0e631082349481808a1d90301143d4c0e6606d3034581d4250d8,0xdc906e143c041a180c0c07c0b0280c0340ac30a910b38390c19808f0307f0d0240e0280a8398c4208d2520602287640c0450f33035981d4c0d16075094360a22a934126035301d920dc907808343018180f8160501806815860c22290c6c863a84a1431409301a980ec906e483c041a180c0c07c0b0280c0,0xa300d2a39301a980ec906e483c041a180c0c07c0b0280c0340ac318f0148636431d4250a13218ea12850a4c06a603b241b920f010686030301f02c0a0300d02b0c22988cdc4760037001d2a0f240686230311f22c8e2288c23488a358f0164837241c862f03174491384a12a4d0314ac31526035301d920,0x9301a980ec906e483c041a180c0c07c0b0280c0340ac30926035301d920dc907808343018180f81605018068158615202a416d20b9301a980ec906e483c041a180c0c07c0b0280c0340ac3] = true := by decide +kernel
def p0_29 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,12),(7,15),(15,16),(15,17),(12,4)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(15,1),(15,2),(12,1),(12,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 22 9 p0_29 [0x4288ad4f80d3c0754831f01f82e0d03d0e82a0943f0902c0883c0b649e2e9f16cf8baa05a9e2fd976649b26698a7c98e5b09a27c07602370118780f51547014074150611e0691a864ac046e0230f01ea2a8e0280e82a0c23c0d2350c94f80ec186e0c31f01f43a0a83d8b6250a22b54f8367c1e1284a142c,0x2d0d9250c53e4b02d84d14f8367c1d4250a133e0ea12850a7c069e03aa418f80fa1a0481d0541684a1f858110781045b29f06cf83a84a142e409f01a780ea9063e03e868120741505a1287e160441e041174a7c1b3e0ea12850b5027c0760c370618f80f41507b16c4a14456ac186e0c31f01e82a0f62d89,0x27c069e03aa418f80fa16868120741504a1f8581107816c93c5a9e2e9f16cf8baa05f4] = true := by decide +kernel
def p0_30 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,12),(7,15),(15,16),(15,17),(12,9)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(15,1),(15,2),(12,1),(12,3),(12,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 22 12 p0_30 [0xc8e2288c2348aa2008a220ce4c08dc007f8f22c8a22f8c2348c62188e298c93800ff1e4591445f1846918c4311c53192e225588959b01d380c9c0760c3e8741504a1544511c5115cc22b508ad89c1a2e0ea9f050a24198162c0bc041e1284a9354b1300c5230c55445302f105784a12a4e330c8729cc1824,0xc321ca73162913023b001b800ff17c79164511846918c4311c531949c11d020d8107e8ba3f0f22c8e2288c2348aa2108a230d61382c5c17f8be384a12a4d53c4c2318c5238c94484e00e8146c0a3c041f02c0a0300d02108c290c55028d81478083e058140601a0421185218a9811d800dc007e8ba3e0f22,0x1fa2e8f83c8b2388a2308d22a8802288833930237001de3c8b22889e308d231886238a6324e003bc791645113c611a46310c4714c64b8895622566c074e032701d830fa1d0541285d1144714457308ad422b527068b83aa7c142890a6058b02f010784a12a4d52c4c03148c305500cc0bc415e1284a938c,0x46110c53192f90b105e1284a54c08ec006e003bc4f1e459144611a46310c4714c652704740836041da268bc3c8b2388a2308d22a8842288c3584e0b1705de278e1284a9354f1308c63148e3251213803a061b030f0107c0b0280c034084230a430540c36061e020f816050180681084614860a6047600370,0xd1707e0a26a04c00ec046e023e058140601a0621084614866ac046e023e058140601a0621084614866a704740036001f82e0f22c8e2288c2348aa2008a220d27116ac45ad380f9806ce03b061b730c398760e82a094238a22b9540ce0b1705e1284a9354f1300c43148c3351314c036601e208f0140541c,0x220bc270c52d94e036701ce20ec1874143d0541a84a14456b562a8c6d463a631b318e90c6c8634581d83d0aa22c5518da8c74c636631d218d90c68b83f0510d629806cc03c411e0280e82a0e2308d2218a6324cc03c411e0280e82a0e2308d2218a6325538369c1cce0d67068b83f0512a706d38399c1ace,0x5380d9c073883b061d050f41506a1285115ca701b380e7107620ba0741506a142781d2581105e13862974a701b380e710760c3a0a1e82a0d4250a22b5cb14e036701ce20ec41740e82a0d4384f03a4b0] = true := by decide +kernel
def p0_31 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,12),(7,15),(15,16),(15,17),(12,10)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(15,1),(15,2),(12,1),(12,3),(12,4),(12,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 22 12 p0_31 [0xc8e2288c2348aa2008a220ce4c08ec007f8f22c8a22f8c2348c62188e298c95800ff1e4591445f1846918c4311c53192e225588959701d580c5c06e0c3e8741504a1544511c5115cc22b508ad8ac1a360ea9f050a24198162c0bc041e1284a9354b1300c5230c54c45302f105784a12a4e330c8729cc1828,0xc321ca73162a13023b001b800ff17c79164511846918c4311c53194ac11d020d8107e8ba3f0f22c8e2288c2348aa2108a230d61582c6c17f8be384a12a4f1354c2318c5238c94485600e8146c0a3c041f02c0a0300d02108c290c55028d81478083e058140601a0421185218a9811d800dc007e8ba3e0f22,0x1fa2e8f83c8b2388a2308d22a880228883393023b001de3c8b22889e308d231886238a63256003bc791645113c611a46310c4714c64b8895622565c0756031701b830fa1d0541285d1144714457308ad422b52b068d83aa7c142890a6058b02f010784a12a4d52c4c03148c305300cc0bc415e1284a938c,0x46110c53192f907105e1284a94c08ec006e003bc4f1e459144611a46310c4714c652b04740836041da268bc3c8b2388a2308d22a8842288c358560b1b05de278e1284a93c4d5308c63148e3251215803a061b030f0107c0b0280c034084230a430540c36061e020f816050180681084614860a6047600370,0xd1b07e0a26a04c00ec046e023e058140601a0621084614866ac046e023e058140601a0621084614866ab04740036001f82e0f22c8e2288c2348aa2008a220d27116ac45a8b80f9806d6037061b730c398760e82a094238a22b9340d60b1b05e1284a93c4d5300c43148c3351314c036601e208f0140541c,0x220bc270c52d956036b01d620dc1874143d0541a84a14456b562a8c6d463a631b318e90c6c8634581d83d0a622c5518da8c74c636631d218d90c68d83f0510d629806cc03c411e0280e82a0e2308d2218a6324cc03c411e0280e82a0e2308d2218a632555836ac1cd60d6b068d83f0512ab06d5839ac1ad6,0x5580dac0758837061d050f41506a1285115cab01b580eb106e20ba0741506a142781d2581105e13862974ab01b580eb106e0c3a0a1e82a0d4250a22b5cb156036b01d620dc41740e82a0d4384f03a4b0] = true := by decide +kernel
def p0_32 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,12),(7,15),(15,16),(15,17),(12,18),(8,11)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(15,1),(15,2),(12,1),(12,3),(12,4),(12,9),(12,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_32 : verifyLeaf 22 10 p0_32 [0x220c55830dc187804bd0541c2509284d14456c502c146e0a3c041d2350f02c0a02a8c034084220a43194820cd01d90419a03d4c0e66068b03a87a150641b0532c146e0a3c041d2350f02c0a02a8c021088290c59c4580adc057882be2759c2509526198a44182b061b830f0097a0a8384a12508a288ad820,0xf0307c0ea2a8e0280e83108e338e2037801e0a0c0c47c0fc2f0e0280a83b0d2230c91ac74384a128560c37061e020e91a87816050154601a04211052184a4106680ec820cd01e660753034581d43d0c82a0d829960c37061e020e91a87816050154601084414860ce02c056e02bc415f12ace1284a930cc5,0x33433160c37061f43a0a8350e128494288ad4f80e3c074c831f01f82e0f03a0a8350b43b0902c088340b653e2d9f17478ba605b1e2e49d6559b26698a7499e5b09a26247602370118780f81d4551c0501d05418c6918866ac046e0230f01f03a8aa380a03a0a8318d2310cd22c3460e630760237011c860,0x5808dc0478823e0751547014074150611a46219c9391cca0ec406e203c14181c8f81a87014074150611a462194f98b011c980ec406e203c1418180f81c0501d05418469188652c0472603b101b880f05060603e0701407418469188654242459760237011cb3acab380a] = true := by decide +kernel
def p0_33 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,12),(7,15),(15,16),(15,17),(12,18)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(15,1),(15,2),(12,1),(12,3),(12,4),(12,9),(12,10),(8,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_33 : verifyLeaf 22 14 p0_33 [0x330d8340a65344540e1a068b03f05c1e8661b068154968b101b880ed1e07014074150611a44510c649c40768f0380a03a0a8308d2228863254c2366119508c68478803b471144751544d1a0421486922a170d0bb101b880e899a501225a9846910c64a6517c0e82a0e1250a9354882f09c314b52488206a0,0x93880f81b47014074150611a44511c64a9846cc232a118d08f100768e2288ea2a89a34084290d22542e1a1762037101d1334a0244b5308d2238c94ca2f81d0541c24a1526a9105e1386296a4911408a81c340d160740f82e0f4330d8299804bf85e1e07415070928549104e18a5aa2a070d034581f82e0f4,0x72c83a07a1e0741506a16866160441204e1045d21a1760c37061cd3a0a8364b4250ad22c7428495038681a2c0e81f05c1e8661b05330097f0bc3c0e82a0e1250a92209c314b52540e1a068b03f05c1e8661b06814ca684a81c340d1607e0b83d0cc360d02a92d162037101f0368e0280e82a0c23488a238c,0x9c314b92488207205828dc14740903d0f03a0a8350b4250b02209c208ba5830dc187d0e82a0d42d094230a22b4e0c3e8741506a1684a1185115a7101e0a0f81f075154681c0501d05418469108451acb051b828f061740f43c0e82a0d42d0b02209c208b95830dc187d0e82a0d42508c288ad72c4780fc14,0x68d034581f82e0f4370d83c0a65384540d1a068b03f05c1e86e1b078154970b101b880ed1e07014074150611a44510c649c40768f0380a03a0a8308d2228863254c2366119508c68478803f471144751545d1a0421486922a168d0bb101b880f89ba701625a9846910c64a6517c0e82a0a1250a9354882f0,0xe82a0c23488a238c93880f81b47014074150611a44511c64a9846cc232a118d08f1007e8e2288ea2a8ba34084290d22542d1a1762037101f1374e02c4b5308d2238c94ca2f81d0541424a1526a9105e138629724911408a81a340d1607c0f82e0f4370d8299804bf85e1e07415050928549104e18a5ca2a0,0x288ad6ac4780fc1872c83a07a1e0741506a16866160441204e1045b11a1760c37061dd3a0a8364b4250ad22c7428495034681a2c0f81f05c1e86e1b05330097f0bc3c0e82a0a1250a92209c314b92540d1a068b03f05c1e86e1b07814ca704a81a340d1607e0b83d0dc360f02a92e162037101f0368e0280,0xdc407c0cd2ac95234c2324521d0a18205830dc18740903d0f03a0a8350b4250b02209c208b65830dc187d0e82a0d42d094270a22b4e0c3e8741506a1684a1385115a7101e0c0f81f075154681c0501d05418469108451acb061b830f061740f43c0e82a0d42d0b02209c208b55830dc187d0e82a0d42509c,0x1607014074150611a443192a611b308c684788039871144751547018068108521a48685d880dc406b30be0581c05016a611a443192490b001b800f1007d8ea2a89a3c0b0258e02788434960237011e208fa1d4551a879164521c451184691b4451acb105b882f0617c4ea2c4d1384a13a4cd314d15d05880,0x1b880f81d66696a46984648a43a1431408681a2c0fc1707a1b05311607e0b83d0d829a0910d034581f82e0f13d0b1360a67244340d1607e0b83c4f42c4d8299a910d036605a2c0fc1707a1b0709425321a06cc0b4581f82e0f4360e1284aa9a45245880dc407c0ca2c0e0280e82a0c234886324e203e065,0xb0328e0280e82a0c23488e3254c2366118d08f100770e2288ea2a8e0300d0210a43488d0bb101b880da617c0b0380a02d4c23488e32492160037001e200fb1d455134781604b1c04f108692c046e023c411f43a8aa350f22c8a4388a2308d23688a359620b7105e0c2f8962551a2709427499a629a2ba0b1,0xb03d0b4380a0324e4348c92481ac74284848d034581f82e0f4360a622c0fc1707a1b05345211a068b03f05c1e27a1626c14ce484681a2c0fc170789e8589b053352298168d034581f82e0f4360e1284a65302d1a068b03f05c1e86c1c250955348a48b101b880f8160651c0501d0541846911c649c407c0,0x2acd9324b61345830dc187d0b43a0a8364942b51e039641f42d0f03a0a8350d0330b0220902708a2d9cb11e039641f42d0f03a0a8350d0330b0220902708a2e9ab08b1620371018188f81607a1687014074150721a4421946501d308d984788030e11e8388a23a8aa380c0248c835962037101cb02c0c47c,0x61f42d0e82a0d4250a22b9620b7105e0c2e81e85a1e0741506a142581104e18a5d2c186e0c3e85a1d0541a84a14456b962c416e20bc185d03d0b43c0e82a0d4384b02209c314b65830dc187d0b43a0a835094288ad6ac4780e590740f42d0f03a0a8350cc2c0882409c2d9478b8f15cb02d8f1740f42d0eb,0x160c370] = true := by decide +kernel
def p0_34 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,13),(7,15),(15,1)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_34 : verifyLeaf 22 11 p0_34 [0x498b001d880dc40660039941e0a0c340740e0280e821094325620371019800e650782830d01d0380a03a084250c9532ad995760ab7055c1a2f1956180bd26a986629a2130074ca36651d828dc1470683c6518600f41a8611045ca9946cca3b051b828e0d078ca30c01e8350c2208b95808dc04714a0308bd,0xf02c0e0280c0340a8220d25800dc007060bd6781605019a298b001d880dc40660039941e0a0c340740e0280e8210943256003b101b880cc0073283c1418680e81c0501d04212862ca22c047622371119808e654782a30d11d2388a23a886258ce5808ec446e2233011cca8f05461a23a4711447510c4b19d,0x19800e650782830d01d0380a03a084250c55880dc40660039941e0a0c340740e0280e8210943156803c001d800dc0078803e0581c050180681504419cb401e000ec006e003c401f23c0b0380a0300d0230a8220d25802ec416e20b3005e2caf0942749a65411066b662c0476803c001b320ec006e003c401,0xb001d880dc40660039941e0a0c340740e0280e8210943296023b111b888cc04732a3c1518688e91c4511d44312c6b2c047622371119808e654782a30d11d2388a23a886258d69d4532ad995760ab7055c1a2f1956180bd26a986649a42c0076203710] = true := by decide +kernel
def p0_35 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,13),(7,15),(15,2)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(15,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_35 : verifyLeaf 22 12 p0_35 [0x28f62d8e0280d0220c242c0d3407628be2589e0681b8661ca5294c980b401e0a0ec046e023c641d8380a03a0a83b0d22a8c43158283b011b808f190760e0280e82a0ec348aa310c55828dc1478183e874128749526119441172b061b830f030634cbe85a1d2549845aac147d8b6285c8160237011e82a0bd,0x62c5260d930761237091e060c7907d0b43a094208b93260ec246e123c0c18f20fa1687412841172568a301b180e384764837241c2c8de1479323ec5b1c0501a046184b051b828f0307d0b43a094398a6358822e4e0a3c0c1f42d0e8250e6298d6208b91b45828fb16c50bb16c50a16468d23c041fa2e8da3,0x88ec006e0038351e200c3447d8b63a8d63c0b0290d2506ad835762037101c1a2f59506919a198b165b8b2f0307d0b4384e92a4b55338d340760637031c1a0f10c61a035071f02c0f42d0e8350ae5338ec0c6e0638341e218c3407c0b03d0b43a0d42c94ce3b031b818e0d0788630d01f02c0f42d0e8350ad,0x5260d930760a37051e060fa168741286119441174b105b882e0d07828b0d01ec2b0d03d0b43a0d4384852b96e16823b101b880f16460603e0581c0501d0541846919ab101b880f16460603e0581c0501d0541846919aa641a6] = true := by decide +kernel
def p0_36 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,13),(7,15),(15,16),(15,17),(8,11)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(15,1),(15,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_36 : verifyLeaf 22 12 p0_36 [0x2037101da3c0e0280e82a0c2348aa228863390b038681d0320cc2a8d4295588370709d25a1a06a930561186296a8a81c2c0dc41730a12a54b0d8039c01d880dc40768f0380a03a0a8308d22a88a218ce42c0e1a0740c8330aa350a94e20dc1c2749686a9a04c1584618a5aa2a070b03b105cc284a54ac820,0xb828f41505c1285a1a056118511648a81c2c0e1a0750c8330d02950b038681d4320cc340a54540e1a06e20ba864152a68ac41b620e710760a3d0541704a16868158461445922a070b038681d4320cc340a942c0e1a0750c8330d02a515038681d882ea19052a5a30097a0a8384943a48c314ad2e00eb0076,0x9c41b8384e92d0d5340982b08c314b52540e1607620b985094a9591408a81c2c0e1a0740d4320cc2a90b038681d0350c8330a55600e7006b8036c01d8368f0380a03a0a8308d22288633915038581c340e81a86419854a2a070b038681d0350c8330a552460b2e8170709d25a1304618a5aa7106b883ac41,0x92a070d03b105d4320a54b46012f415070928749186295a5c01d600ec406e203e06d1c0501d054184691544511c67216070d03a064198551a852ab106e0e13a4b4340d5260ac230c52d495038581b882e614254a961b0073803b101b880f81b47014074150611a4551144719c8581c340e8190661546a152,0xd03a06a1906614aa48c1a5d02e0e13a4b42608c314b54e20d710758837051e82a0b8250b4340ac230a22c895038581c340ea190661a052a16070d03a8641986814a4a81c340dc41750c82a54d158836c41ce20ec147a0a82e0942d0d02b08c288b22540e16070d03a864198681528581c340ea190661a054,0xd3c073483e07a1d0541a84a1b84813058118411744f01cd20f81e86a1c2749b84c1604618a5aa161760a37051c93a0a8334942d0b12306128495038581c340e81a86419855216070d03a06a1906614aac01ce00d7006d803b0781b47014074150611a44511c6712a070b038681d0350c8330a92540e16070,0x96a649d05419a4a1684a9305d13c073483e8741506a1c2749b8581186295a470b051b828fa1d0541a84a16846144589c147d0e82a0d4250b4230a22c562037101e0a0f81d4551a07014074150611a462114672c146e0a3c145f03d0e82a0d4250902608c208b95828dc147d0e82a0d42d08c288b17307828,0xb051b828f81607a1d0541a84a16848130461045d2c146e0a3aa7a] = true := by decide +kernel
def p0_37 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,13),(7,15),(15,16),(15,17),(8,12)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(15,1),(15,2),(8,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_37 : verifyLeaf 22 12 p0_37 [0x2037101da3c0e0280e82a0c2348aa228863390b034681d0360cc2a8f429558837070968549e06a9305e1386296a8a81c2c0dc41730a12a54c0d8039c01d880dc40768f0380a03a0a8308d22a88a218ce42c0d1a0740d8330aa3d0a94e20dc1c25a1526a9e04c1784e18a5aa2a070b03b105cc284a54b0820,0xb830f41505c1285a1a0561185115c8a81c2c0d1a07d0d8330d02950b034681f4360cc340a54540d1a06e20be86c152a68ac41b620e710760c3d0541704a16868158461445722a070b034681f4360cc340a942c0d1a07d0d8330d02a515034681d882fa1b052a5a30097a0a8384942a48c314b12e00eb0076,0x9c41b8384b42a4d53c0982f09c314b52540e1607620b985094a9611408a81c2c0d1a0740f4360cc2a90b034681d03d0d8330a55600e7006b8036c01f8368f0380a03a0a8308d22288633915038581a340e81e86c19854a2a070b034681d03d0d8330a552460b2f817070968549304e18a5aa7106b883ac41,0x92a068d03b105f4360a54b46012f41507092854918629625c01d600ec406e203e06d1c0501d054184691544511c67216068d03a06c198551e852ab106e0e12d0a93c0d5260bc270c52d495038581b882e614254a981b0073803b101b880f81b47014074150611a4551144719c8581a340e81b0661547a152,0xd03a07a1b06614aa48c1a5f02e0e12d0a92609c314b54e20d710758837061e82a0b8250b4340ac230a22b895038581a340fa1b0661a052a16068d03e86c1986814a4a81a340dc417d0d82a54d158836c41ce20ec187a0a82e0942d0d02b08c288ae2540e16068d03e86c198681528581a340fa1b0661a054,0xfc1472c83a07a1d0541a84a1985813048138411748f01cb20e81e86a1c2549984c1204e18a5aa161760c37061d93a0a8334942d0ad22c6128495038581a340e81e86c19855216068d03a07a1b06614aac01ce00d7006d803f0781b47014074150611a44511c6712a070b034681d03d0d8330a92540e16068,0x92a6c9d05419a4a1685a9305d13c073483e8741506a1c2549b85811862962470b061b830fa1d0541a84a16846144569c187d0e82a0d4250b4230a22b562037101e0c0f81d4551a07014074150611a462114672c146e0a3c185d03d0e82a0d4250b02609c208b95830dc187d0e82a0d42d08c288ad72c4780,0xb051b828e81207a1d0541a84a168581304e1045d2c146e0a3ea6a] = true := by decide +kernel
def p0_38 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,13),(7,15),(15,16),(15,17),(8,14)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(15,1),(15,2),(8,11),(8,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_38 : verifyLeaf 22 13 p0_38 [0x2c146e0a3c041d2350f0380a02a8c034088210a43194820cd01d90419a03d4c0e66070b034681f0340bc370cc29960a37051e020e91a8781c050154681104214862ce22c056e02bc415d93ace13a4a930c88314c15828dc147804bd054128749526111441172b061b830f0596e0b43a4a93088a208b5820,0x8560c37061e020e91a8781c050154601a04410852184a4106680ec820cd01e660753038581a340f81a06e1786614cb061b830f010748d43c0e0280aa34088210a4306701602b7015e20aec956709d2549864418a62ac146e0a3c025e82a0943a4a93089a208b95830dc187834b705a1d254984451045ac5,0x30f01ea2a8e0280e82a0c2360d2250c95808dc0461e03d4551c0501d0541846c1a44a1929f01d828dc1463e03e8741504a1cc531ac411724686a41d880dc406f003c1418188fe178681c0501d0611985619c7011c860f0307a8aa3e8e03a0a8348da310c94f00ec146e0a3c0c5f43a0a8398a6358822e46d,0xa8aa380a03a0a8358d2310c92383540ec406e2037801e0c0c0c47c0fc2f0e0280a8308cc2b0ce5808dc0472183c0c1d83a8aa280e82a08e310c91b85830dc187d0d42d0e92a4c2208b54f80e3c074c831f01f82e0f03d0e82a0943b0d02b9478ba7c5b3e2e9917ecbb364c9314cd3a4ae0ac4f80ec046e02,0x37101e0c0c0c07c0e0280e8308d2210ce84c48d2ec046e023967595674150648a42c146e0a3e8741506a12874952611045ca7c069e03aa418f80fc170681d0541a85a1f87815ca7c5b3e2e4f17548bb2759566498a669f25705626247602370118780ec1d4551c0501d0541ac6918864ac046e0230f01d83,0xb011b808f104760ea2a8e0280e82a0c2348c432927239981d880dc40783030391f0350e0280e82a0c234884339f2168239301d880dc40783030301f0380a03a0a8308d2210ce5a08e4c07620] = true := by decide +kernel
def p0_39 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,13),(7,15),(15,16),(15,17),(8,16)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(15,1),(15,2),(8,11),(8,12),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_39 : verifyLeaf 22 15 p0_39 [0xe82a0d63488a3389e039a41f43a0a8260f0370b0230aa2b53483e8741504c1e06e1604615456ba1d054130559604610a58b1c3a15568556c406e203e075160681c0501d0541ac691146713c073483e8741504c1e06e1604615458a6907d0e82a0983c0dc2c08c2a8b1743a0a8260eb2c08c214ad5b823821,0x300a8200a0220d250c29e207b841a780e6907c0f43a0a8260dc2c08c2b970834f15cd22fa9e07a1aa5a9926c95c158a5184264eca3084c9fc007348b1065f1374e328cd11d05e00e61078083e0701406a180681044214862c6021a1760a37051f42a0cd250c22e550aa942ab62037101f03a8b0340e0280,0x5898418782fc9c2749526a1806817262982bc01cc20f0107a0f0380a0350c034082210a431920b0d421ed84754239a11d308d98466c231611e0a0f5154741344219cb015b80ac3c17a0f9384e92a4c32e48b314f11600b70058780fc1c0501d0541866997062193280d24954925f001d800dc007a0e2290e,0xe323c051f03d0e82a098250b0230822c853160a37051d03d0e82a098250c2228822e5620b7105e0a2fa1d054130709184295ab704f01cd20ec1e07a1d0541306e1604615c4f01cd20ec1e07a1d0541306e160461644f01cd20ec1e07a1d0541306e1604615ac584f01cd20ec1e07a1d0541306e160461641,0x8260943088a208b93828fa1d0541304a184451045cac406e203c411f03a8b0340e0280e82a0c23488a339634371a1e030f81e8741504c128581184115c298b051b828f81e8741504c1286111441172b105b882f0517d0e82a0982848c214b16385880dc4078823e075160681c0501d05418469114672c646,0x17818bf25c9c2749526011862982a301b180ec906e4837091e020d0c060603e070140601a04618d28069c19808e43078183d87c170701d0541cc6118865280301143b00602287a981ccc0da6070b03e05819851154990a301b180ec906e483c041a180c0c07c0e0280c03408c3163006d160a37051f43a0a,0xf12c4e1284a54b45818dc0c788635071f02c0f43a0a826094230ae5818dc0c78863e0581e8741504c118592c0c6e063c431f02c0f43a0a82608c2b58b0ad146036301d920dc907808343018180f81c050180681186318c466e23b001b800e9607920343118188f916471144611a4451ac788b241b920e43,0x880f0507c0f22c0d0380a03a0a8328cc210ac33a95162037101e0a0f99e075960681c0501d066108674ea06a30597d098384e92a4c32d4cc031a01e208fc170671c0501d0541c4611a44314c6b21a06e20be0581e2589c250952a6866018d00f1047e0b8338e0280e82a0e2308d2218a63590d03b105f02c,0x162037101f0328b0380a03a0a8308d2218d65880dc407c0ca2c0e0280e82a0d2218d69d44342ec406e2035985f12c4f02c0e028091308d2218d62545880dc407c0cd2ac95234d23596003b101b] = true := by decide +kernel
def p0_40 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,13),(7,15),(15,16),(15,17)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(15,1),(15,2),(8,11),(8,12),(8,14),(8,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_40 : verifyLeaf 22 17 p0_40 [0xa0d63488a3389e039a41f43a0a8260f0370b0230aa2b53483e8741504c1e06e1604615456ba1d054130559604610a58b1c3a35568d56c406e203e058154681c0501d0541ac691146713c073483e8741504c1e06e1604615458a6907d0e82a0983c0dc2c08c2a8b1743a0a8260eb2c08c214ad5b8238218a0,0xa8200a0220d248c29e207b841a780e6907c0f43a0a8260dc2c08c2b970834f15cd22ea9e07a12a7a9926c95c158a5184264eca3084c9fc007348b1065f1374e328cd11d05e00e61078083e0701406a180681044214860c2211a1760a37051f43a0cd250c22e551aa946ab62037101f02c0aa340e0280e82,0x8418782fc9c2749526a180681726298abc01cc20f0107a0f0380a0350c034082210a430920a8d421ed84754239a11d308d98466c231611e0a0f5154741344219cb015b80ac3c17a0f9384e92a4c32e48b304f01600b70058780fc1c0501d0541866997062193288d24954925f001d800dc007a0e2290e030,0x3c051f03d0e82a098250b0230822c853160a37051d03d0e82a098250c2268822e5620b7105e0a2fa1d054130709184295ab704f01cd20ec1e07a1d0541306e1604615c4f01cd20ec1e07a1d0541306e160461644f01cd20ec1e07a1d0541306e1604615ac584f01cd20ec1e07a1d0541306e160461641589,0x943089a208b93828fa1d0541304a1844d1045cac406e203c411f02c0aa340e0280e82a0c23488a339634371a1e030f81e8741504c128581184115c298b051b828f81e8741504c1286113441172b105b882f0517d0e82a0982848c214b16385880dc4078823e058154681c0501d05418469114672c646e32,0x18bf25c9c274952601186298aa301b180ec906e48370a1e020d0c060603e070140601a04618528859c19808e43078183f87c170701d0541cc6118865280301143b006022879981acc0ea6070b03e05819851154990a301b180ec906e483c041a180c0c07c0e0280c03408c3061106d160a37051f43a0a826,0x2c4e1284a54b45818dc0c788635071f02c0f43a0a826094230ae5818dc0c78863e0581e8741504c118592c0c6e063c431f02c0f43a0a82608c2b58b0ad146036301d920dc907808343018180f81c050180681186118c466e23b001b800e9507920343118188f916471144611a4451ac780b241b920e43178,0xf0507c0b02c8d0380a03a0a8328cc210ac33a95162037101e0a0f99e058156681c0501d066108674ea06a30697d098384e92a4c72d4cc031a01e208fc1706f1c0501d0541c4611a44314c6b11a06e20be0581e2589c250952a6866018d00f1047e0b8378e0280e82a0e2308d2218a63588d03b105f02c0f1,0x4e01d8a8dc54780a3e85a1d0541a87816055164b105b882f0517d0b43a0a8350eb2c0c72b56e06e0848562037101f02c0ca380a03a0a8308d2238d65880dc407c0b0328e0280e82a0d2238d69d42342ec406e2036985f12c4f02c0e028091308d2238d62545880dc407c0eb334b5234d23596003b101b880,0x589ea5a9c250952a686611d300d980788230e01f83a8e0280e82a0e2308b8228d65882f81e2589ea5a9c25094a968a701b380e7447620371019a08f2547c0b03a8aa3d8dc258d21345828dc147a0a838cb92700ec586e2c3c061f42d0e82a0d43c0b02a8ae5882dc417828be85a1d0541a85596063962c70,0xa0a8350f0370b0230aa2b9d0b43a0a8350ab2c08c214b16382780e6907d0b43a0a8350f0370b0230aa2c9d0b43a0a8350eb2c08c214ad5b82385c00ec406e2030311f02c0f42d0e0280e82a0c2310a4359818be85a1a8711446916a6611d300d980788230e01f83a8e0280e82a0e2308b8228d63882f81e2,0x7a168741506a128611045cac416e20bc145f42d0e82a0d43848c214ad5b82780e6907c0f42d0e82a0d4370b0230ae2780e6907c0f42d0e82a0d4370b0230b22780e6907c0f42d0e82a0d4370b0230ad62c2780e6907c0f42d0e82a0d4370b0230b20ac5828dc147d0b43a0a833494308b92780e6907d0b43,0xa84a118590562c146e0a3e85a1d0541a84a184411727051f42d0e82a0d4250c2208b95880dc4078823e0581d4551a07014074150611a4451a4b051b828f81e85a1d0541a84a18441172b105b882f0517d0b43a0a8350a1230852c58e162037101e208f816075154681c0501d05418469114692c146e0a3a0,0x89e85a19a4a15c9e01f02c0f42d0e82a094340b262c53c0d9e070b03e031f02c0f12c4cc2a94b14f036781c2c0f80c7c0b03c4b1330a64ac1b45380d9c07620371019e00c1c07c0b0340e0280e82a098370843491e0b96459e22fa96a749526a94e669de489b8691a809a1162c546e2a3e0581e85a1d0541,0x1c0b03d0b43a0a835094230ae702c0f42d0e82a0d4250e9230ae52c702c0f42d0e82a0d4250e9230ae4ac4780e59067883e85a1a870952661205b29e16cf0be25] = true := by decide +kernel
def p0_41 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,14),(7,15),(15,1)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_41 : verifyLeaf 22 11 p0_41 [0xc5800ec406e2033001ccc0f06061a03a070140741084a192b101b880cc0073303c1818680e81c0501d04212864a9996cccbb065b832e0d1700cbc6658602f49aa629a2130074cc36661d830dc1870683c6618600f41a8611045aa9986ccc3b061b830e0d078cc30c01e8350c2208b55808dc04780c5308bd,0x601a054110692c006e0038305eb3c0b0280cd14c5800ec406e2033001ccc0f06061a03a070140741084a192b001d880dc40660039981e0c0c340740e0280e8210943165116023b111b888cc0473323c1918688c06463323a4711447519cb011d888dc44660239991e0c8c344603231991d2388a23a8cea4,0x3c1818680e81c0501d04212862ac406e2033001ccc0f06061a03a070140741084a18ab401e000ec006e003c401f02c0e0280c0340a8220ce5a00f000760037001e200f91e0581c0501806811854110692c017620b71059802f165784a13a4d32a088335d316023b401e000e990760037001e200f81607014,0x2c007620371019800e660783030d01d0380a03a084250ca5808ec446e2233011ccc8f06461a2301918cc8e91c4511d46b2c047622371119808e664783230d1180c8c664748e2288ea35a7514ccb6665d832dc197068b8065e332c3017a4d5324d216003b101b880cc007330] = true := by decide +kernel
def p0_42 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,14),(7,15),(15,2)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(15,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_42 : verifyLeaf 22 12 p0_42 [0x68f62d8e0280d0220c22680d1607628be2589e0681986e1ca5294c980b401e0a0ec046e023c641f8380a03a0a83b0d22a8c43158283b011b808f1907e0e0280e82a0ec348aa310c55828dc14781831665f42d0e92a4c22e560c37061e060fa1d04a1d254984651045aac147d8b6285a8160237011e82a0bd,0x62c5260d9307614370a1e060c7907d0b43a094208b53260ec286e143c0c18f20fa168741284116a5709301a980d384764837241c348de1479523ec5b1c0501a046184b061b830f0307d0b43a094398a6358822d4e0c3c0c1f42d0e8250e6298d6208b51b85828fb16c50bb16c50a1a468b23c041fa2e8ca3,0x20ec006e0038351e200c3447d8b63a8d63c0b0290d2506ad835762037101c1a2f59506919a198b165b8b2f0307d0b4284e92a4b92680d99c760637031c1a0f10c61a035071d0240f42d0e8350ae3338ec0c6e0638341e218c340740903d0b43a0d42c8cce3b031b818e0d0788630d01d0240f42d0e8350ad,0x5260d930760c37061e060fa16874128611944116cb105b882e0d07830b0d01fc2f0f03d0b43a0d4384852b96d16823b101b880f16460603e0581c0501d0541846919ab101b880f16460603e0581c0501d0541846919a4d11b3] = true := by decide +kernel
def p0_43 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,14),(7,15),(15,16),(15,17),(8,11)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(15,1),(15,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_43 : verifyLeaf 22 12 p0_43 [0x2037101da3c0e0280e82a0c2348aa228863388b038681f0320dc2a8d4295588370509d25a1a06a93056118629728a81a2c0dc41770e12a54b0d8039c01d880dc40768f0380a03a0a8308d22a88a218ce22c0e1a07c0c8370aa350a94e20dc142749686a9a04c1584618a5ca2a068b03b105dc384a54ac820,0xb828f41505c1285a1e05e138511648a81a2c0e1a0750c8370f02948b038681d4320dc3c0a54540e1a06e20ba864152a70ac41b620e710760a3d0541704a168781784e1445922a068b038681d4320dc3c0a922c0e1a0750c8370f02a515038681d882ea19052a5c30097a0a8250a13a49c314ad2e00eb0076,0x9c41b8284e92d0d5340982b08c314b92540d1607620bb87094a9591408a81a2c0e1a07c0d4320dc2a88b038681f0350c8370a55600e7006b8036c01d8368f0380a03a0a8308d22288633915034581c340f81a8641b854a2a068b038681f0350c8370a552460b2e8170509d25a1304618a5ca7106b883ac41,0x92a070d03b105d4320a54b86012f41504a142749386295a5c01d600ec406e203e06d1c0501d054184691544511c67116070d03e0641b8551a852ab106e0a13a4b4340d5260ac230c52e495034581b882ee1c254a961b0073803b101b880f81b47014074150611a4551144719c4581c340f81906e1546a152,0xd03e06a1906e14aa48c1a5d02e0a13a4b42608c314b94e20d710758837051e82a0b8250b43c0bc270a22c895034581c340ea1906e1e052916070d03a8641b87814a4a81c340dc41750c82a54e158836c41ce20ec147a0a82e0942d0f02f09c288b22540d16070d03a8641b8781524581c340ea1906e1e054,0xd3c073483e07a1d0541a84a1b848130581184116c4f01cd20f81e86a142749b84c1604618a5c9161760a37051c93a0a8374942d0b12302128495034581c340f81a8641b855116070d03e06a1906e14aac01ce00d7006d803b0781b47014074150611a44511c6712a068b038681f0350c8370a92540d16070,0x96a649d0541ba4a1684a9305b23c072c83e8741506a14274998481386295a468b051b828fa1d0541a84a1684e144589c147d0e82a0d4250b4270a22c562037101e0a0f81d4551a07014074150611a462114672c186e0c3c145f03d0e82a0d4250902608c208b55828dc147d0e82a0d42d09c288b16b07830,0xb061b830f81607a1d0541a84a16848130461045b2c186e0c3aa7a] = true := by decide +kernel
def p0_44 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,14),(7,15),(15,16),(15,17),(8,12)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(15,1),(15,2),(8,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_44 : verifyLeaf 22 12 p0_44 [0x2037101da3c0e0280e82a0c2348aa228863388b034681f0360dc2a8f429558837050968549e06a9305e138629728a81a2c0dc41770e12a54c0d8039c01d880dc40768f0380a03a0a8308d22a88a218ce22c0d1a07c0d8370aa3d0a94e20dc1425a1526a9e04c1784e18a5ca2a068b03b105dc384a54b0820,0xb830f41505c1285a1e05e1385115c8a81a2c0d1a07d0d8370f02948b034681f4360dc3c0a54540d1a06e20be86c152a70ac41b620e710760c3d0541704a168781784e1445722a068b034681f4360dc3c0a922c0d1a07d0d8370f02a515034681d882fa1b052a5c30097a0a8250a12a49c314b12e00eb0076,0x9c41b8284b42a4d53c0982f09c314b92540d1607620bb87094a9611408a81a2c0d1a07c0f4360dc2a88b034681f03d0d8370a55600e7006b8036c01f8368f0380a03a0a8308d22288633915034581a340f81e86c1b854a2a068b034681f03d0d8370a552460b2f817050968549304e18a5ca7106b883ac41,0x92a068d03b105f4360a54b86012f41504a14254938629625c01d600ec406e203e06d1c0501d054184691544511c67116068d03e06c1b8551e852ab106e0a12d0a93c0d5260bc270c52e495034581b882ee1c254a981b0073803b101b880f81b47014074150611a4551144719c4581a340f81b06e1547a152,0xd03e07a1b06e14aa48c1a5f02e0a12d0a92609c314b94e20d710758837061e82a0b8250b43c0bc270a22b895034581a340fa1b06e1e052916068d03e86c1b87814a4a81a340dc417d0d82a54e158836c41ce20ec187a0a82e0942d0f02f09c288ae2540d16068d03e86c1b8781524581a340fa1b06e1e054,0xfc1872c83a07a1d0541a84a19858130481384116c8f01cb20e81e86a142549984c1204e18a5c9161760c37061d93a0a8374942d0ad22c2128495034581a340f81e86c1b855116068d03e07a1b06e14aac01ce00d7006d803f0781b47014074150611a44511c6712a068b034681f03d0d8370a92540d16068,0x92a6c9d0541ba4a1685a9305b23c072c83e8741506a142549984813862962468b061b830fa1d0541a84a1684e144569c187d0e82a0d4250b4270a22b562037101e0c0f81d4551a07014074150611a462114672c186e0c3c185d03d0e82a0d4250b02609c208b55830dc187d0e82a0d42d09c288ad6ac4780,0xb061b830e81207a1d0541a84a168581304e1045b2c186e0c3ea6a] = true := by decide +kernel
def p0_45 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,14),(7,15),(15,16),(15,17),(8,13)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(15,1),(15,2),(8,11),(8,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_45 : verifyLeaf 22 13 p0_45 [0x2c146e0a3c041d2350b0380a02a8c034088210a43194820cd01d90419a03d4c0e66070d034581f0340ac330dc29960a37051e020e91a8581c050154681104214862ca22c056e02bc415f93aca13a4a930c88314c15828dc14782cb705a1d254984451045cac186e0c3c025e82a0943a4a93088a208b5820,0x8560c37061e020e91a8581c050154601a04410852184a4106680ec820cd01e660753038681a2c0f81a0661586e14cb061b830f010748d42c0e0280aa34088210a4306501602b7015e20afc956509d2549864418a62ac146e0a3c1a5b82d0e92a4c2228822e560c37061e012f41504a1d2549844d1045ac5,0x7602370118780fc1d4551c0501d0541ac6918864ac046e0230f01f83a8aa380a03a0a8358d2310c94f80ec146e0a31f01d42d0e6298d6208b92343520ec406e2037801e0a0c0c47c0fc2f0e0280a8308cc2b0ce5808dc0472183c0c1f83a8aa380e82a08e310c94f00ec146e0a3c0c5d4398a6358822e46d,0x1ea2a8e0280e82a0c23e0d2250c92383540ec406e2037801e0c0c0c47f0bc340e0280e8308cc2b0ce3808e43078183d4551f4501d0541a46d188648dc2c186e0c3e8741506a12874952611045aa7c071e03a6418f80fc170781d0541a85a1d86815ca7c5b3e2e8f174c8b92759566c99a629d2570562624,0x800ec016e00bc041d53a4b0380a0284d0220d8260c284c48b2ec046e023967595674150648a42c146e0a3e86a16874952611045ca7c069e03aa418f80fc170681e8741504a1f87815c93c5d3e2d9f17548bf65d9926c99a629f25705627c07602370118780f51547014074150611f06912864ac046e0230f,0x160237011e208fc1d4551c0501d054184691886524e473283b101b880f05060723e06a1c0501d05418469108693e42d0475323b101b880f06060603a07014074150611a44219cb401e] = true := by decide +kernel
def p0_46 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,14),(7,15),(15,16),(15,17),(8,16)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(15,1),(15,2),(8,11),(8,12),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_46 : verifyLeaf 22 15 p0_46 [0xe82a0d63488a3391e039641f43a0a8260d033090270aa2b52c83e8741504c1a0661204e15456ba1d054130559204e10a58b1a3a15568556c406e203e075160681c0501d0541ac691146723c072c83e8741504c1a0661204e15458a5907d0e82a098340cc2409c2a8b1743a0a8260eb2409c214ad5b423421,0x300a8200a0220d250c31e207b841c780e590740f43a0a8260cc2409c2b970838f15cb22fa9a07a1aa5a9b26495c158a5144264eca2884c9fc0072c8b1065d1334e328cd11d05e00e5107808360701406a180681044214862c6021a1760c37061f42a0dd250c22d550aa942ab62037101f03a8b0340e0280,0x5894418782ec942749526a1806813262982bc01ca20f0107a0b0380a0350c034082210a431920b0d421ed84754239a11d308d98466c231611e0c0f5154741744219cb015b80ac3c17a0d9284e92a4c32648b314f11600b70058780ec1c0501d0541866993062193280d24954925f001d800dc007a0e2290e,0xe323c051d03d0e82a09825090270822c853160c37061d03d0e82a098250c2228822d5620b7105e0c2fa1d054130709384295ab688f01cb20ec1a07a1d054130661204e15c8f01cb20ec1a07a1d054130661204e1648f01cb20ec1a07a1d054130661204e15ac588f01cb20ec1a07a1d054130661204e1641,0x8260943088a208b53830fa1d0541304a184451045aac406e203c411f03a8b0340e0280e82a0c23488a339634371a1e030e81e8741504c128481384115c298b061b830f81e8741504c128611144116ab105b882f0617d0e82a0982849c214b16345880dc4078823e075160681c0501d05418469114672c646,0x17818bb24c9427495260118629829301a980ec906e4837091e020d0c0606036070140601a04618d28069c19808e43078183d86c130501d0541cc6118865280301143b00602287a981ccc0da6068b03a0481b8511549909301a980ec906e483c041a180c0c06c0e0280c03408c3163006e160c37061f43a0a,0xf12c4e1284a54b85818dc0c788635071d0240f43a0a826094270ae5818dc0c78863a0481e8741504c138592c0c6e063c431d0240f43a0a82609c2b58b0ae126035301d920dc907808343018180d81c050180681186314c466e23b001b800e9607920343118188f916471144611a4451ac788b241b920e43,0x880f0607c0f22c0d0380a03a0a8328cc210ac33a95162037101e0c0e99e075960681c0501d066108674ea06a30597d098284e92a4c32e4cc031a01e208ec130671c0501d0541c4611a44314c6b21a06e20ba0481e2589c250952a7066018d00f10476098338e0280e82a0e2308d2218a63590d03b105d024,0x162037101f0328b0380a03a0a8308d2218d65880dc407c0ca2c0e0280e82a0d2218d69d44342ec406e2035985d1244f02c0e0280b1308d2218d62545880dc407c0cd2ac95234d23596003b101b] = true := by decide +kernel
def p0_47 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,14),(7,15),(15,16),(15,17)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(15,1),(15,2),(8,11),(8,12),(8,13),(8,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_47 : verifyLeaf 22 17 p0_47 [0xa0d63488a3391e039641f43a0a8260d033090270aa2b52c83e8741504c1a0661204e15456ba1d054130559204e10a58b1a3a35568d56c406e203e058154681c0501d0541ac691146723c072c83e8741504c1a0661204e15458a5907d0e82a098340cc2409c2a8b1743a0a8260eb2409c214ad5b4234218a0,0xa8200a0220d248c31e207b841c780e590740f43a0a8260cc2409c2b970838f15cb22ea9a07a12a7a9b26495c158a5144264eca2884c9fc0072c8b1065d1334e328cd11d05e00e5107808360701406a180681044214860c2211a1760c37061f43a0dd250c22d551aa946ab62037101f02c0aa340e0280e82,0x4418782ec942749526a180681326298abc01ca20f0107a0b0380a0350c034082210a430920a8d421ed84754239a11d308d98466c231611e0c0f5154741744219cb015b80ac3c17a0d9284e92a4c32648b304f01600b70058780ec1c0501d0541866993062193288d24954925f001d800dc007a0e2290e030,0x3c051d03d0e82a09825090270822c853160c37061d03d0e82a098250c2268822d5620b7105e0c2fa1d054130709384295ab688f01cb20ec1a07a1d054130661204e15c8f01cb20ec1a07a1d054130661204e1648f01cb20ec1a07a1d054130661204e15ac588f01cb20ec1a07a1d054130661204e1641589,0x943089a208b53830fa1d0541304a1844d1045aac406e203c411f02c0aa340e0280e82a0c23488a339634371a1e030e81e8741504c128481384115c298b061b830f81e8741504c128611344116ab105b882f0617d0e82a0982849c214b16345880dc4078823e058154681c0501d05418469114672c646e32,0x18bb24c94274952601186298a9301a980ec906e48370a1e020d0c0606036070140601a04618528859c19808e43078183f86c130501d0541cc6118865280301143b006022879981acc0ea6068b03a0481b8511549909301a980ec906e483c041a180c0c06c0e0280c03408c3061106e160c37061f43a0a826,0x2c4e1284a54b85818dc0c788635071d0240f43a0a826094270ae5818dc0c78863a0481e8741504c138592c0c6e063c431d0240f43a0a82609c2b58b0ae126035301d920dc907808343018180d81c050180681186114c466e23b001b800e9507920343118188f916471144611a4451ac780b241b920e43178,0xf0607c0b02c8d0380a03a0a8328cc210ac33a95162037101e0c0e99e058156681c0501d066108674ea06a30697d098284e92a4c72e4cc031a01e208ec1306f1c0501d0541c4611a44314c6b11a06e20ba0481e2589c250952a7066018d00f10476098378e0280e82a0e2308d2218a63588d03b105d0240f1,0x8e01d8a8dc54780a3e85a1d0541a86812055164b105b882f0617d0b43a0a8350eb240c72b56d06d0848562037101f02c0ca380a03a0a8308d2238d65880dc407c0b0328e0280e82a0d2238d69d42342ec406e2036985d1244f02c0e0280b1308d2238d62545880dc407c0eb334b5234d23596003b101b880,0x589ea5a9c250952a706511d300d980788230e01d83a8e0280e82a0e230898228d65882e81e2589ea5a9c25094a970a701b380e7447620371019a08f2547c0b03a8aa3d8dc258d21385830dc187a0a838cb54700ec586e2c3c061f42d0e82a0d4340902a8ae5882dc417830be85a1d0541a85592063962c68,0xa0a8350d033090270aa2b9d0b43a0a8350ab2409c214b16344780e5907d0b43a0a8350d033090270aa2c9d0b43a0a8350eb2409c214ad5b42345c00ec406e2030311f02c0f42d0e0280e82a0c2310a4359818be85a1a871144691726511d300d980788230e01d83a8e0280e82a0e230898228d63882e81e2,0x7a168741506a128611045aac416e20bc185f42d0e82a0d43849c214ad5b44780e590740f42d0e82a0d433090270ae4780e590740f42d0e82a0d433090270b24780e590740f42d0e82a0d433090270ad62c4780e590740f42d0e82a0d433090270b20ac5830dc187d0b43a0a837494308b54780e5907d0b43,0xa84a138590562c186e0c3e85a1d0541a84a1844116a7061f42d0e82a0d4250c2208b55880dc4078823e0581d4551a07014074150611a4451a4b061b830f81e85a1d0541a84a1844116ab105b882f0617d0b43a0a8350a1270852c58d162037101e208f816075154681c0501d05418469114692c186e0c3a0,0x1686e928572780740903d0b43a0a8250f02c98b14f036781f018d160740903c4b1370aa52c53c0d9e07c0634581d0240f12c4dc2992b06e14e036701d880dc40678030701f02c0d0380a03a0a8260dc210d24782d82972c8ba1a59e22fa96a749526a99a489b8691a809c1162c546e2a3a0481e85a1d0541,0x50240f42d0e82a0d42509c2b940903d0b43a0a8350943a49c2b94b140903d0b43a0a8350943a49c2b92b11e0396419e20fa1686a1425499848174a785b3c2e89227a] = true := by decide +kernel
def p0_48 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,11),(8,17),(12,3)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_48 : verifyLeaf 22 10 p0_48 [0xc58780c3f05c1e86a128781204c1604516cb105b882f0516832bf05c1e86a1285193058172e604e01d8a8dc54780a3f05c1e86a128781204c16045174b105b882f0516832bf05c1e86a128719305816ad60b011b808e4307818340c1ea2a8e0280a83488a314e02390c1e060d0307a8aa380a02a0d2228c5,0x22c8ad3500e984788230e01f03a8aa380a03a0a8288c22c0ca359530b6985b882fa1a2489c250952a586a01d308f10461c03e075154701407415051184581946b2a616d30bb105f434491384a12952b14e036701ce08ec406e20399919a88f26469323a0481c4511b8690562c146e0a3f05c1624e01d8b0d,0x2e00753036981d880dc4060623a0481c0501d0541c8691086b30317d0d4250f] = true := by decide +kernel
def p0_49 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,11),(8,17),(12,4)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(12,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_49 : verifyLeaf 22 13 p0_49 [0x204c1604618a5cb982c406e203f05c1b0681207014074150721a4421186b38160681e86a128791206310c56a90c7c0b0340c83a8aa240d42994b14863e0581a0641d4551206a1549584f01cd20fa1a84a1e06e1204c160461145ca6907d0d4250f037090260b02308a2e5d0d4250e3240982c08c314b56b0,0x935094364b51345828dc14724d4250b42c562037101d8260f834090380a03a0a8390d22108c35940903c0f4350942c8b0318862b4c863a0481e0641d4551606a14ca586431d0240f0320ea2a8b0350aa4ac2780e6907d0d4250f037090260b02308a2d53483e86a128781b848130581184516ae86a128519,0x86141e2c046e0230f01f8360f0380a03a0a8308b0328c57c42780e6907c0f43509437090260b0230b92780e6907c0f43509437090260b0230b57345a08cd0463423c141fa2e8f034090388a2248a8310ca2780e6907c0f43509437090260b0230b94d20f81e86a1286e1204c160461724f15cd02d4f17c0c,0x962709826895641912459ad580b015b80ac3c07e0d83c0e0280e82a0c1344b0310be7c05808dc0461e03f06c1e07014074150611606518b08898458780fc1b0781c0501d06a982689606217c90936c24dbc05d80adc057c4b1384c1344ab20c8922cd6abc580adc0561e03f06c1e07014074150609a25818,0x2d04668231a11e0a0ed134781a0481c451124541886513c57340b53c5f0324d4250d92e44e09e039a41f03d0d4250dc240982c08c2d53483e07a1a84a1b848130581185aac046e0230f01f8360f0380a03a0a8308b0348ca319308b0f01f8360f0380a03a0d5304d12c0c43092126d849b780bb015b80af8,0x13c073483e07a1a84a1b848130581185d] = true := by decide +kernel
def p0_50 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,11),(8,17),(12,13)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(12,3),(12,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_50 : verifyLeaf 22 7 p0_50 [0x2fc170681e8641a2489205094c970b101b880f0507c0d0240e0280e82a0c2348c4324e203c141f034090380a03a0a8308d2310c92cac900467db28dd94780a3f8781e86a128581204c1184117461a5e0a0e59a04819a45992090b105b882f0517c0f435094384902608c314b55828dc147d0d4250b4288b1,0xc051fc2f0f03d0d4250b02d0902608c208ba588] = true := by decide +kernel
def p0_51 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,11),(8,17)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(12,3),(12,4),(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_51 : verifyLeaf 22 19 p0_51 [0x170781e8641a2489605094c968b101b880f0507c0d0240e0280e82a0c2348c4324e203c141f034090380a03a0a8308d2310c92cac900467db30dd98780c3f8781e86a128581204c1184116c61a5e0a0e59a04819a45992090b105b882f0517c0f435094284902608c314b95828dc147d0d4250b4288b1730,0xd323b101b880f16460603a0481c0501d054184691acb165b8b2f03075094384a13a4ad5180d8c071c23b241b920de1468b23c991d6258f02c0c02b0d21ac48b2d459760237011f02c0e0280c50c45828dc147d0d4250b4288b13828fa1a84a16851162c061fc2f0f03d0d4250b02d0902608c208b65882fc,0x61b830f1a0740f02c0e0280e83b0c42f4d01f1162cb71658680fa1a84a1c2509d256a3c474ca36241f22c8d6258f02c0ee2489a3488c349478b63c5cc48d62474c0b9a541d26318a4588c11d920dc9068ea3c641f22c8d6258f02c09226884349460b6305c8ead475763237191cd308c50ac1445808ea646,0xa8308c55a00ec586e2c3c681d03c0b0380a03a0a83b0da3108c2f972038e41a5a0e5606ab038681a680ea1e85a190532131762c37161e062e89e2589f2701405a932469885e99e4222d00762a37151e340e81e0581c0501d0541d86d18846184ad01c5a0d390733035981c340d340750f42d0c8299c803b0,0x280e82a0c2315f116803b101b880cd0073283c1418680f81a0481c05015062128652d007620371019a00e650782830d01f034090380a02a0c4250ca5a00ec406e2033401cca0f05061a03e06812070140541884a19d491390a655b32aec156e0ab4345e32ac3417e4f53549538cca2c85808dc047c0b0334,0x60f816070140741a26215a5ea430660a3c0c1ec3c0b0380a03a0e631082309481828a1d90305143d2c0e5606d5038681f42d0c8288aa4c05182d8c17602b7015e48ad0c16060be2589c2609a2449a3478a301b180ec906e4837091e020d0c060603787816070180681586941e0d62c046e023c411f02c0e0,0xa03a0a8288c234886298d64ac0dc417d0b434491384a12a54b0ac036a01e208f8160671c0501d054144611a44314c6b25607620be85a1a2489c25094a958a301b180ec906e483c041a180c0c07c0b0380c0340ac348c6033701d808dc047922343018180f8160701407b180681106b2282c916e48b90c1e0,0x1a0481c0501d054184431ad2a89585d880dc406350bea5a9a0481c05012a611a4431ac4a8b101b880e29a05d90a4e9846b2d00762037101e0a0f91e06812070140741506519862158654ea2c406e203c141fb3ccf034090380a02a0cc310ca9541546032c41a870942749065695806d403c411f02c0ce380,0x290306143b2060c287a981ccc0daa070d03e85a19051154978a305b182ec056e02bc915a182c0c17c4b1384c13448934690146036301d920dc906e123c041a180c0c0670f02c0e0300d02b0d27c01ac5808dc0478823e0581c0501d05418462c222c406e20394681207014074150611a4431acb101b880e5,0x11f02c0ce380a03a0a8288c234886298d64cc0ec417d0b434491384a12952b146036301d920dc907808343018180f816070180681586918c066e03b011b808f244686030301f02c0e0280f6300d0220d64505922dc9172183c0c1f02c0e0280e8344c42b4c14860cc1878183d87816070140741cc621045f,0x23488635895162037101d52ec902549d308d65a00ec406e203c141f23c0d0240e0280e82a0ca330c42b0ca9d45880dc4078283f6799e0681207014054198621952a82a8c065a8250e1284e920cad3300da8078823e05819c7014074150511846910c531ac9981b882fa168689227094254a9619806d403c4,0x90380a03a0a8330dc310ca58cadc657838bf25c9ea6a92a7394e579c66e194590158b011b808f1047c0b0380a03a0a8308d2314e023c411f02c0e0280e82a0c2348c55880dc40768d0240e0280e82a0c23488635962037101da34090380a03a0a83088635a551330bb101b880c6a17d4b534090380a0254c,0xc5b3e2e8f16c78ba605c9350942d0e9240b613422c5520da90762037101bc00f0507c0d0240e0280a83b08c3293c0bb055b82af0507e4b9354953dcb72a0c7328b2154836a41d21ad90d7606b7035c832fa950650e428697530bc141e5294f52d4e02808b3281206b14e036701d880dc4078c830701f0340,0x2c0e0280e8350d030cc73108f30a151302b1701f02c0e0280e8350d030cc73108f2f9f52a91540bc415f12c4e1284e928cc321ca7348b02b1701f02c0e0280e8350d030cc73108f30a141302b1701f02c0e0280e8350d030cc73108f2f9f428912b13e03a6418f80fc170781606a1285a1d8481306816ca7,0x6211e6142a260563603e0581c0501d0681a86198e6211e5f3ea5542a817882be2589c2509d2519864394e69160563603e0581c0501d0681a86198e6211e61428260563603e0581c0501d0681a86198e6211e5f3e85142962c417d0b434491384a1298d40bc415f12c4e1284e928cc321ca7358b02b1701f0,0x7435094384a13a4ae3882fa1686892270942551a817882be2589c2509d2519864394e6b160563603e0581c0501d0681a86198e] = true := by decide +kernel
def p0_52 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,12),(8,17),(11,3)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_52 : verifyLeaf 22 10 p0_52 [0xc58780c3f05c1e86a128681604c1204516cb105b882f0616832bf05c1e86a1285193048172e588e01d8a8dc54780a3f05c1e86a128681604c12045174b105b882f0616832bf05c1e86a128719304816ad58b011b808e4307818340c1ea2a8e0280e83488a314e02390c1e060d0307a8aa380a03a0d2228c5,0x22c8b13500e944788230e01d03a8aa380a03a0a8288c2240ca359528b6945b882ea1a2489c250952a606a01d288f10461c03a075154701407415051184481946b2a516d28bb105d434491384a12952c14e036701ce08ec406e20399919a88f26469323a0481c4511b8690582c186e0c3f05c15a8e01d8b0d,0x2e00752836941d880dc4060623a0481c0501d0541c8691086b30317d0d4250f] = true := by decide +kernel
def p0_53 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,12),(8,17),(11,4)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(11,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_53 : verifyLeaf 22 13 p0_53 [0x604c1204e18a5cb962c406e203f05c1b0681207014074150721a4421186b38160681e86a128791206310c58a90c7c0b0340d83a8aa240f42994c14863e0581a06c1d4551207a1549608f01cb20fa1a84a1a0661604c1204e1145ca5907d0d4250d0330b0260902708a2e5d0d4250e32c0982409c314b56ac,0x935094324b51345830dc18764d4250b42b562037101d8260f834090380a03a0a8390d22108c35940903c0f4350942c8b0318862c4c863a0481e06c1d4551607a14ca606431d0240f0360ea2a8b03d0aa4b04780e5907d0d4250d0330b0260902708a2d52c83e86a1286819858130481384516ae86a128519,0x86141e2c046e0230f01f8360d0380a03a0a830890328c57c44780e590740f435094330b026090270b94780e590740f435094330b026090270b57345a08cd0463423c181fa2e8f034090388a22c8a8310ca4780e590740f435094330b026090270b94b20e81e86a128661604c1204e1728f15cb02d8f1740d,0x962509826895641912459ad580b015b80ac3c07e0d8340e0280e82a0c134490310be7c05808dc0461e03f06c1a07014074150611206518b08894458780fc1b0681c0501506a982689206217c90936c24dbc05d80adc057c4b1284c1344ab20c8922cd6abc580adc0561e03f06c1a07014074150609a24818,0x2d04668231a11e0c0ed134781a0481c451164541886523c572c0b63c5d0364d4250c92e44e11e039641d03d0d4250cc2c0982409c2d52c83a07a1a84a19858130481385aac046e0230f01f8360d0380a03a0a830890348ca319288b0f01f8360d0380a02a0d5304d1240c43092126d849b780bb015b80af8,0x23c072c83a07a1a84a19858130481385d] = true := by decide +kernel
def p0_54 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,12),(8,17),(11,13)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(11,3),(11,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_54 : verifyLeaf 22 7 p0_54 [0x2f4150681a86c1a2489c24814c970b101b880f0607c0d0240e0280e82a0c2348c4324e203c181f034090380a03a0a8308d2310c930ab900467db28dd94780a3d8681e86a128481604c1384117451a5e0c0ed9a04818a4d992090b105b882f061740f435094384b02609c314b55830dc187d0d4250b4288ad,0xc051ec2b0d03d0d4250902d0b02609c208ba588] = true := by decide +kernel
def p0_55 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,12),(8,17)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(11,3),(11,4),(11,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_55 : verifyLeaf 22 19 p0_55 [0x150781a86c1a2489c25814c968b101b880f0607c0d0240e0280e82a0c2348c4324e203c181f034090380a03a0a8308d2310c930ab900467db30dd98780c3d8681e86a128481604c1384116c51a5e0c0ed9a04818a4d992090b105b882f061740f435094284b02609c314b95830dc187d0d4250b4288ad72c,0xb323b101b880f16460603a0481c0501d054184691acb165b8b2f03075094384a12a4b14980d4c069c23b241b920de1468d23ca91d6258f02c0c02b0d21b048d2d469760237011d0240e0280c50c45830dc187d0d4250b4288ad3830fa1a84a1685115ac061ec2b0d03d0d4250902d0b02609c208b65882f4,0x61b830f1a07c0d0240e0280a83b0c42f4d01f1162cb71658680fa1a84a1c2509525893c4754a36241d2248d6258f02c0fe2c89a3c88c349278b53c5cc48d6247540bd0669f26318a4604c11d920dc9068ea3c641d2248d6258f02c0b226884349260b5305c8ead475763237191cd308c50b01445808e6646,0xcd308c55a00ec586e2c3c681f034090380a03a0a83b0da3108c2f972038e41a5a0e5606ab034d01a340fa1a84a1b0531131762c37161e062f89a2489f2701405a9324e9885e99e4222d00762a37151e340f81a0481c0501d0541d86d18846184ad01c5a0d390733035981a680d1a07d0d4250d8299c803b0,0x741506118af88b401d880dc40668039981e0c0c3407c0d0240e0280a8310943296803b101b880cd0073303c1818680f81a0481c05015062128652d007620371019a00e660783030d01f034090380a02a0c4250cea489c85332d999760cb7065a1a2e41978ccb0d05f93d4d5254ca2c85808dc04740903a0,0x74090380a02a0d1310ad2f521833051e060f61a0481c0501507318841184a40c1450ec81828a1e96072b036a81a340ea1286c1445526024c16a60bb015b80af2456860b0305f12c4a1304d1224d1a3c4980d4c0764837241b848f010686030301bc3c0b0280c0340ac34a0f06c160237011e208e81207014,0x1d054144611a44314c6b25606e20ba84a1a2489c250952a605601b500f10474090338e0280e82a0a2308d2218a63592b03b105d4250d1244e1284a54b04980d4c0764837241e020d0c060603e058140601a0561a453019b80ec046e023c911a180c0c07c0b0380a03d8c034088359141648b7245c860f030,0x240e0280e82a0c2218d69544ac2ec406e2031a85d5254d0240e0280b5308d2218d62545880dc40714d02ec85274c23596803b101b880f0607c8f034090380a03a0a8328cc310ac32a75162037101e0c0fd9a6781a0481c05015066188654aa0aa3019620d4384a12a4832c4ac036a01e208e8120671c050,0x81830a1d90306143d4c0e6606d5034681d4250d8288aa4bc4982d4c17602b7015e48ad0c16060be258942609a2449a34809301a980ec906e4837091e020d0c06060338781605018068158693e00d82c046e023c411d0240e0280e82a0c231611162037101ca34090380a03a0a8308d2218d65880dc40728d,0xe8120671c0501d054144611a44314c6b26607620ba84a1a2489c25094a9609301a980ec906e483c041a180c0c07c0b0280c0340ac348a6033701d808dc047922343018180f8160701407b180681106b2282c916e48b90c1e060e812070140541a26215a60a430660c3c0c1ec34090380a02a0e6310822f94,0xa4431ac4a8b101b880ea9764812a4e9846b2d00762037101e0c0f91e06812070140741506519862158654ea2c406e203c181fb34cf034090380a02a0cc310ca9541546032d412870942549065899806d403c411d0240ce380a03a0a8288c234886298d64cc0dc417509434491384a12a54c0cc036a01e208,0x541986e1886529296c94bb1a5b8d2d869720cbc1c5f92e4f535495370ca2c80b05808dc0478823a0481c0501d0541846918a7011e208e81207014074150611a462ac406e203b4681207014074150611a4431acb101b880ed1a0481c0501d054184431ad2a89985d880dc406350baa4a9a0481c05016a611,0xbaa05d9350942d0f92c0b61342305540daa0762037101bc00f0607c0d0240e0280a83b08c3293c0ba4a5b252ec196e0cb90a5e0c0fc9726a92a54194590aa81b540e90d6c86bb035b81ae419754a8328721234baa85e0c0f695a7e97a701404d994090360a701b380ec406e203c6818380f81a0481c0501d,0x30cc73108f30a151302b1701d0240e0280a8350f030cc73108f2f9f52a91540bc415d1244e1284a928cc321ca7348b02b1701d0240e0280a8350f030cc73108f30a141302b1701d0240e0280a8350f030cc73108f2f9f428912c13e03aa418f80fc170681206a1285a1f8581307816ca7c5b3e2e4f16a78,0x63603a0481c050150781a86198e6211e5f3ea5542a817882ba2489c250952519864394e69160563603a0481c050150781a86198e6211e61428260563603a0481c050150781a86198e6211e5f3e85142982c417509434491384a1298d40bc415d1244e1284a928cc321ca7358b02b1701d0240e0280a8350f,0x7435094384a12a4b23882ea1286892270942551a817882ba2489c250952519864394e6b160563603a0481c050150781a86198e6211e6142a2605] = true := by decide +kernel
def p0_56 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,13),(8,17),(14,3)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_56 : verifyLeaf 22 10 p0_56 [0x5c1724e01d8b0dc58780c3f05c1e86a128781605515cb105b882f0516832bf05c1e86a1285596058b1c1380762a37151e028fc1707a1a84a1e058154592c416e20bc145a0cafc1707a1a84a1d65815ab70b011b808e4307818300c1ea2a8a03a0a8348ca314e02390c1e060c0307a8aa280e82a0d2328c5,0xe86a128711446916a6a01d308f10461c03f0751547014074150511845c1146b2a616d30b7105f034491384a12a54d0d403a611e208c3807e0ea2a8e0280e82a0a2308b8228d654c2da617620be0689227094252a5a29c06ce039d11d880dc40668239991e4c8c264740903a8aa370d21345828dc14720cbf,0x17003a981b4c0ec406e2030311d0240e0280e82a0c2310a4359818b] = true := by decide +kernel
def p0_57 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,13),(8,17),(14,4)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(14,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_57 : verifyLeaf 22 13 p0_57 [0xaa2b5d0d4250ab2c08c214b16385880dc407e0b8360d0240e0280e82a0c2310a4230d61780f8160681e86a128481c46310c5aa90c7d0b4350cc3a8aa250d02994d14863e85a1a8661d455128681549684f01cd20fa1a84a1e06e1604615458a6907d0d4250f0370b0230aa2c5d0d4250eb2c08c214ad5b8,0xb0230b1278ae6917c0c935094364ad0ac5828dc14734d4250b4308b95880dc40760983e0d0240e0280e82a0c2310a4230d61780e8120781e86a128581446310c5a990c750943d0cc3a8aa2d0d02994d0c863a84a1e8661d455168681549684f01cd20fa1a84a1e06e1604615456a6907d0d4250f0370b023,0xb55e2c056e02b0f01f0340f8380a0240b0304d12e0c430a0f1602370118780f81a07c1c050120581845c11462be213c073483e07a1a84a1b8581185893c073483e07a1a84a1b85811856b162304634233511e0a0f9164691e06812055134541086513c073483e07a1a84a1b85811858a6907c0f435094370,0x481606a982689706218494936d24dbc05d80adc057c4e1284c1344ab224a322cd6ac0580adc0561e03e0681f07014048160609a25c1885f3e02c046e0230f01f0340f8380a0240b0308b8228c58444c22c3c07c0d03e0e0240b0354c1344b8310be4a49b6926de02ec056e02be270942609a255912519166,0x4f01cd20f81e86a1286e160461644c118d08cd4478283e469124781a0481d44d150421944f15cd22f81926a1286c9621604f01cd20f81e86a1286e1604615a9a41f03d0d4250dc2c08c2b5602370118780f81a07c1c050120581845c1a44518c98458780f81a07c1c0] = true := by decide +kernel
def p0_58 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,13),(8,17)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(14,3),(14,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_58 : verifyLeaf 22 18 p0_58 [0x31b818f0147c0f4350942d0b0230822c8ad162037101e208f81a0481c0501d05418469114649c4078823e0681207014074150611a445192b051d8c8dc64780a3e07a1a84a16858118411649165a8b2ec406e203e074150648a42c146e0a3a07a1a84a168611045cac416e20bc145f4350943848c214ad5b8,0x4150611a445192b061d8d0dc68780c3e07a1a84a168581184115c9165a8b2ec406e203e074150648a42c146e0a3e07a1a84a168611045cac416e20bc145f4350942848c214b16386030f6158681e86a128481d2611045b34150781a8661d455128581a05329a2c417a0a83c0d434491384b02992d0cc63b0,0xc146e0a3e86a1285a184411727051f4350942d0c2208b96030fe178781e86a12858152611045b3c170781e8661d455168581a05329a2c417e0b83c0f4344912c0a12992d0cc63b031b818f0187c0f4350942d0b0230822b8ad162037101e208f81a0481c0501d05418469114649c4078823e068120701407,0x4f92d4e82a099234c42f4af162cb7165cb22f02961803504a1c2749527696b088b501d8a8dc5478d03b07c1707014074150761b446188612b50716034e01c340d350733035981d03c0b0330a67280ec186e0c3c681d83e0b8380e82a0ec310bd2c058b2dc5972a8bc0a58600c41a8709d2549ca5abe20622,0xd880dc40660039941e0a0c3407c0d0240e0280a8210943267216003b101b880cc0073283c1418680f81a0481c05015042128671a42c046e023f05c19a5018462ad40762c37161e340ec1f05c1c0501d0541d86d1186217cb941c700d2c070d034d41cac0d560740f02c0cc299098bb161b8b0f031744f12c,0xa128592c0c6e063c4318680fc1e0581e86a12856b1615a28c06c6038e11d920dc906f0a34591e4c8eb12c7014068118690da24596a2cbb011b808fc17074150628a22c007620371019800e650782830d01f034090380a02a084250ca5800ec406e2033001cca0f05061a03e06812070140541084a19cb001,0xd8c0764837241b848f010686030301bc3c0e0280c03408c34a0f06d160237011e208fc17070140741506118af88b411d4c8da64762037101e2c8c0c074090380a03a0a8308d235962cb7165e060ea128709d25496a4d01d818dc0c788630d01a838fc1e0581e86a128572c0c6e063c4318680fc1e0581e86,0x461a463019b80ec046e023c911a180c0c07c0b0380a03d8c034088359141648b7245c860f0307e0b8380e82a0c1234c42f460a390c1e060f61f05c1c0741507318462184a00c1450ec01828a1e96072b036a81c340f8160661445526028c16c60bb015b80af2456860b0305f1384a1304d1224d1a3c5180,0x689227094254a9a15806d403c411f82e0ce380a03a0a8288c234886298d64ac0ec417c0b034491384a12952d160637031e218d41c7e0f02c088350b82d08c2b960637031e218fc1e0581106a17046164b031b818f10c7e0f02c088350b8230ad62c2b45180d8c0764837241e020d0c060603e070140601a,0xb880c6a17c4b134090380a0244c23488635895162037101c5340bb2149d348d65800ec406e203c141f23c0d0240e0280e82a0ca330842b0ca9d45880dc4078283f6799e0681207014054198421952a81a8c06588350e13a4a930cb52b00da8078823f05c19c7014074150511846910c531ac9581b882f816,0x7c0b0330a22a92f1460b6305d80adc057922b43058182f89c2509826891268d2028c06c603b241b920dc247808343018180ce1e070140601a0461a4f80368b011b808f1047e0b8380a03a0a8308c58445880dc40728d0240e0280e82a0c23488635962037101ca34090380a03a0a83488635a5512b0bb101,0x863f078160541704a11856b1615a28c06c603b241b920f010686030301f0380a0300d0230d23180cdc0760237011e488d0c060603e0581c0501ec601a0441ac8a0b245b922e43078183f05c1c0741506091a621823061c860f0307b0f82e0e03a0a8398c2310be50060c287600c1850f53039981b540e1a0,0x709d2549865a99806d403c411f82e0ce380a03a0a8288c234886298d64cc0dc417c0b034491384a12a54d0cc036a01e208fc170671c0501d054144611a44314c6b26607620be0581a2489c25094a968b031b818f10c6a0e3f078160541704a1684615cb031b818f10c7e0f02c0a82e094230b25818dc0c78,0x681207014074150611a4431acb101b880ed1a0481c0501d0541a4431ad2a89985d880dc406350be2589a0481c050122611a4431ac4a8b101b880ea9764812a4e9a46b2c00762037101e0a0f91e06812070140741506519842158654ea2c406e203c141fb3ccf034090380a02a0cc210ca9540d46032d4128,0x81f018f8160661a24894c958368a701b380ec406e2033c018380f81a0481c0501d0541306e1086523c172c8b3c45f92e4f53549529ccd2bc91370ca34813422c58a8dc547e0b83c0b03d0d4250b4230b20ac5808dc0478823f05c1c0501d0541846918a7011e208fc1707014074150611a462ac406e203b4,0x3c170781607a1a84a1684615cf05c1e0581e86a1285a1d24615ca58f05c1e0581e86a1285a1d24615c9588f01cb20cf107d0d4250e12a4cc240b653c2d9e17c4b1334d4250b42b93c03f05c1e0581a84a16868164c58a781b3c0e1a07c063e058198689225529629e06cf0386] = true := by decide +kernel
def p0_59 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,14),(8,17),(13,3)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_59 : verifyLeaf 22 10 p0_59 [0x5c16a8e01d8b0dc58780c3f05c1e86a128681205515cb105b882f0616832bf05c1e86a1285592058b1a2380762a37151e028fc1707a1a84a1a048154592c416e20bc185a0cafc1707a1a84a1d64815ab68b011b808e4307818300c1ea2a8e03a0a8348ca314e02390c1e060c0307a8aa380e82a0d2328c5,0xe86a12871144691726a01d288f10461c03b0751547014074150511844c1146b2a516d28b7105d034491384a12a54e0d403a511e208c380760ea2a8e0280e82a0a230898228d654a2da517620ba0689227094252a5c29c06ce039d11d880dc40668239991e4c8c264740903a8aa370d21385830dc18720cbf,0x17003a941b4a0ec406e2030311d0240e0280e82a0c2310a4359818b] = true := by decide +kernel
def p0_60 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,14),(8,17),(13,4)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13),(13,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_60 : verifyLeaf 22 13 p0_60 [0xaa2b5d0d4250ab2409c214b16345880dc407e0b8360d0240e0280e82a0c2310a4230d61780f8160681e86a128481c46310c5ca90c7d0b4350dc3a8aa250f02994e14863e85a1a86e1d455128781549708f01cb20fa1a84a1a0661204e15458a5907d0d4250d033090270aa2c5d0d4250eb2409c214ad5b4,0x90270b1478ae591740d935094324ad0ac5830dc18774d4250b4308b55880dc40760983e0d0240e0280e82a0c2310a4230d61780e8120781e86a128581446310c5c990c750943d0dc3a8aa2d0f02994e0c863a84a1e86e1d455168781549708f01cb20fa1a84a1a0661204e15456a5907d0d4250d03309027,0xb55e2c056e02b0f01f0340d8380a0240b0304d1260c430a0f1602370118780f81a06c1c050120581844c11462be223c072c83a07a1a84a1984813858a3c072c83a07a1a84a1984813856b162304634233511e0c0f9164691e06812055174541086523c072c83a07a1a84a1984813858a590740f435094330,0x481606a982689306218494936d24dbc05d80adc056c4e1284c1344ab224a322cd6ac0580adc0561e03e0681b07014048160609a24c1885f3e02c046e0230f01f0340d8380a0240b030898228c58444a22c3c07c0d0360a0240b0354c134498310be4a49b6926de02ec056e02b6270942609a255912519166,0x8f01cb20e81e86a128661204e1644c118d08cd4478303e469124781a0481d45d150421948f15cb22e81b26a128649621608f01cb20e81e86a128661204e15a9641d03d0d4250cc2409c2b5602370118780f81a06c1c050120581844c1a44518c94458780f81a06c140] = true := by decide +kernel
def p0_61 : AtlasEntry := (18, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,14),(8,17)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13),(13,3),(13,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_61 : verifyLeaf 22 18 p0_61 [0x31b818f014740f4350942d090270822c8ae162037101e208f81a0481c0501d05418469114649c4078823e0681207014074150611a445192b051d8c8dc64780a3a07a1a84a168481384116491a5a8d2ec406e203e074150648a42c186e0c3a07a1a84a168611045aac416e20bc185f4350943849c214ad5b4,0x4150611a445192b061d8d0dc68780c3a07a1a84a168481384115c91a5a8d2ec406e203e074150648a42c186e0c3e07a1a84a168611045aac416e20bc185f4350942849c214b16346028f6158681e86a128481d2611045d34150681a86e1d455128481e05329c2c417a0a8340d434491384902992e0ca63b0,0xc186e0c3e86a1285a1844116a7061f4350942d0c2208b56028fe178781e86a12858152611045d3c170681e86e1d455168481e05329c2c417e0b8340f434491240a12992e0ca63b031b818f018740f4350942d090270822b8ae162037101e208f81a0481c0501d05418469114649c4078823e068120701407,0x4f92d4e82a099274c42f4af162cb7165cb22f02961803504a1427495276973088b501d8a8dc5478d03f06c1307014074150761b446188612b50716034e01a6a0d1a0733035981f034090370a67280ec186e0c3c681f836098280e82a0ec310bd2c058b2dc5972a8bc0a58600c41a8509d2549ca5cbe20622,0xd880dc40660039981e0c0c3407c0d0240e0280a8210943267216003b101b880cc0073303c1818680f81a0481c05015042128671a42c046e023b04c1c06698462ad40762c37161e340fc1b04c1c0501d0541d86d1186217cb941c700d2c069a834681cac0d5607c0d0240dc298898bb161b8b0f0317c4d124,0xa128592c0c6e063c4318680fc1a0481e86a12856b1615c24c06a6034e11d920dc906f0a34691e548eb12c7014068118690dc24696a34bb011b808ec13074150628a22c007620371019800e660783030d01f034090380a02a084250ca5800ec406e2033001ccc0f06061a03e06812070140541084a19cb001,0xd4c0764837241b848f010686030301bc2c0e0280c03408c34a0f06e160237011e208ec13070140741506118af88b411ccc8d664762037101e2c8c0c074090380a03a0a8308d235962cb7165e060ea128509d2549724d01d818dc0c788630d01a838fc1a0481e86a128572c0c6e063c4318680fc1a0481e86,0x461a453019b80ec046e023c911a180c0c07c0b0380a03d8c034088359141648b7245c860f03076098280e82a0c1234c42f460a390c1e060f61b04c140741507318462184a00c1450ec01828a1e96072b036a81a340e81206e1445526024c16a60bb015b80af2456860b0305b1384a1304d1224d1a3c4980,0x689227094254a9c15806d403c411d8260ce380a03a0a8288c234886298d64ac0ec417409034491384a12952e160637031e218d41c7e0d024088350b82d09c2b960637031e218fc1a0481106a1704e164b031b818f10c7e0d024088350b8270ad62c2b84980d4c0764837241e020d0c0606036070140601a,0xb880c6a17449134090380a02c4c23488635895162037101c5340bb2149d348d65800ec406e203c181f23c0d0240e0280e82a0ca330842b0ca9d45880dc4078303f6699e0681207014054198421952a81a8c06588350a13a4a930cb92b00da8078823b04c19c7014074150511846910c531ac9581b882e812,0x74090370a22a92f1260b5305d80adc057922b43058182d89c2509826891268d2024c06a603b241b920dc247808343018180ce16070140601a0461a4f80370b011b808f10476098380a03a0a8308c58445880dc40728d0240e0280e82a0c23488635962037101ca34090380a03a0a83488635a5512b0bb101,0x863f068120541704a13856b1615c24c06a603b241b920f010686030301b0380a0300d0230d22980cdc0760237011e488d0c060603e0581c0501ec601a0441ac8a0b245b922e43078183b04c140741506091a621823061c860f0307b0d8260a03a0a8398c2310be50060c287600c1850f53039981b540d1a0,0x509d2549865c99806d403c411d8260ce380a03a0a8288c234886298d64cc0dc417409034491384a12a54e0cc036a01e208ec130671c0501d054144611a44314c6b26607620ba0481a2489c25094a970b031b818f10c6a0e3f068120541704a1684e15cb031b818f10c7e0d0240a82e094270b25818dc0c78,0x681207014074150611a4431acb101b880ed1a0481c0501d0541a4431ad2a89985d880dc406350ba2489a0481c050162611a4431ac4a8b101b880ea9764812a4e9a46b2c00762037101e0c0f91e06812070140741506519842158654ea2c406e203c181fb34cf034090380a02a0cc210ca9540d46032d4128,0xd03a0481b868922532560dc29c06ce03b101b880cf0060e03e06812070140741504c1b8421948f05b052e5916c34b3c45f92e4f53549533491370ca34813822c58a8dc547e0b8340903d0d4250b4270b20ac5808dc0478823b04c1c0501d0541846918a7011e208ec1307014074150611a462ac406e203b4,0xf05c1a0481e86a1285a138573c170681207a1a84a16874938572963c170681207a1a84a168749385725623c072c833c41f435094284a9330902e94f0b6785d1244dd350942d0ae4f00fc170681206a1285a1e05931629e06cf03e031a340e81206e1a248954a58a781b3c0f80c68] = true := by decide +kernel
def p0_62 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,17),(8,18),(11,1)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_62 : verifyLeaf 22 15 p0_62 [0x4470d23ec5b1ac4b1c0501d0541a4a6a5b352e4d16a68be85a1a84a15a298b151b8a8fa1686a12871144589182e14762037101e348fb16c6b12c70140741507219c3082b98d8f2002b98d8f1002b98d8fb101b880cd447c0b034090388a2350d21cc58a8dc54788a22c5634b71a5f42d0d4250f22c8ad1b0,0xb9ae4b9c25094a958b151b8a8fa1686a12871144589c547d0b435094388a22c55e2b6f15f42d0d4250f22c8ae5218d90c6e20bf05c1ee5b9ae4b954a58a431b218ec417e0b83dcb735c972992b06a23c541f02c0d0240e2288e82a0c4350cd62a0f8160681207114474150621a866af14726a35351cd48d3,0x546e2a3c551f02c0f42d0d4250d0368822e91803b155b8aaf0257d4b53549531cba5830dc18788c3e0581e85a1a84a1a45a95c356230078823e0581ec5b1ac4b1c0501507715c611a46b28c06c6037105f72dcd725ce1284a952c4600f1047c0b03d8b635896380a02a0ee2b8c2348d65180d8c07620bee5,0xe8a0ec406e2033051e2a0f8160681207014074150621a8690a62601056563ec406e2033551e2a0e91e0581a0481c0501d0541886a1a4098e85a1a84a15a8c01d8b0dc5878ac3e0581e85a1a84a1a06d1045b2c146e0a3c451f02c0f42d0d4250d22e91803b155b8aaf0257d4b53549531cb52b472c4600ec,0xb101b880f1507c0b034090380a03a0a8310d433962037101e2a0f8160681207014074150621a8672c406e203c541f02c0d0240e0280e82a0c4350962d8d2acca4c58aadc5578a83ea5a9aa4a9c6519d6559886a19c598b051] = true := by decide +kernel
def p0_63 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,17),(8,18),(11,3)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13),(8,14),(11,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_63 : verifyLeaf 22 17 p0_63 [0x2d0d4250d0240b6742d0f12c4d1244d42a94d1470b6385d2cad96570b8b5c41c5c2f49ce539a05b09a2b806b8832e01f42d0d4250f22c8a62c4b8832e01f42d0d4250f22c8a62c55c03a541b2a0f10461c03e85a1c0501d0541c451184481a8693896268922709426a152a60b105f12c4d1244e328ca54ac,0x89a85325a28e16c70ba595b2cae1b16d8834b85e939ca7340b61345700db1065c03e85a1a84a1e45914c589b1065c03e85a1a84a1e45914c58ab8074b036581e208c3807d0b4380a03a0a8388a230890350d2712c4d1244e1284d42952c0e20be2589a2489c651952a58ae01c700d71062e032e01f02c0f4,0x6c863a855294c6ca639531aa98e90c6c863a852994c72a635531d218d90c750a552e0d97072b8355c1ca60d530721832e01a060c380780a02c0903394a636531ca98d54c748636431a95298d94c72a635531d218d90c6954908c18b15c038e01b620c6c065c03e0581e85a1a84a1a04816ce85a1e2589a24,0x692c416e20bc415f12c4d1244e1284e92a4e5214a434994162037101e208f816068120701407415072108669c4078823e0581a0481c0501d0541c84219aa501b280ec006e0039611e82a0f02c0d6328c0290d252c2d96178823ca529c05019a098b105b882fa1686a1287916458a94c6ca639531aa98e90c,0xa64b05882dc4167083e85a1a84a1c64816a8f01d320f81607a1686a128761a0571644688d01d948dca478d23e0581e85a1a84a10c5909a2380762a371519c20f0147d0b43509434090228b958a8dc5467083c051f42d0d4250d02408a2e5ab14a036501d800dc0078803d0541e0581c0501806819044148,0x416e20b3841f42d0d4250a3240b92780ea90740903d0b4350943f0f02b8b22382680eca46e523c691d0240f42d0d4250862c84e11c03b161b8b0ce10780c3e85a1a84a1a0481145aac586e2c33841e030fa1686a128681204516ae58c091d03c0b03d0b4350943c8862c91703b105d03c0b03c4b13449135,0x1d218d90c750aa5298d94c72a635531d218d90c750a54b02305880dc4066a23c581f23c0b034090388a2310d433970a3b101b880e4d46a6a39991e2c8d3447d8b635896380a034853162cb7165f42d0d4250f22c8b10b02d6048f81a0481e85a1a84a164431644b81d882f81a0481e2589a2489a8532582c,0xc0501d0541c45118448194692c41750f12c4d1244e1284a54b05298d94c72a635531d218d90c750a65298d94c72a635531d218d90c750aa5298d94c72a635531d218d90c750a5524742d0d4250f22c8b15298d94c72a635531d218d90c750a65298d94c72a635531d218d90c750a95305298d94c72a63553,0x678030f11f22c8f02c0d0240e22889a339486bf035cb22e40d7d4b5334ce1cc2344700ec546e2a33841f02c0d03d0b435094240ba134742d0d4250f22c8b134350943c8b22c54a236511e208c380740ea2a8e0280e82a0e2288c2240ca348e20ba878962689227094254a9829446ca23c4118700e81d4551,0x4700ce107c0b0340f42d0d4250902d8e20be85a1a878962689225529a2c417d0b4350f12c4d1244a64b45880dc40] = true := by decide +kernel
def p0_64 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,17),(8,18),(11,4)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13),(8,14),(11,1),(11,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_64 : verifyLeaf 22 14 p0_64 [0x4250a2330902e52c833c41f42d0d4250a2330902e56823b101b880cd04678030f11f02c0d0240ea2a892350d24780e5816788344649723708f15cb02fa1686a1286496a8f01cb20cf1070d83e0581e85a1a84a198481748d01cda0d6d07d0b435094340de218b14da0d6d07d0b435094340de218b15b4134,0x2380763237191f42d0d4250d0240ae2c563237191f42d0d4250d0240ae2c56d06d11a0be2589a27a1686a1285723407a0a3e0581a07a1686a128592a8c6d4639a31ad18e3407a063e0581a0530d831623407a063e0581a078962689225529623407a063e0581a078962689225325623c072c833c41f42d0d,0x9c2509d25493252948693a82c406e2033c01f02c0d0240e0280e82a098290cd3880cf007c0b034090380a03a0a8260a43354a036501f800e58472ca3d0541a47819467180521a4a595b2caf394e701306682623c072c833c41f42d0d4250a2330902e5cd11e0396419700f81607a1686a128681984811c5d,0x58992670e623c072c833c41f42d0d4250a2330902e52c833c41f42d0d4250a2330902e56823b101b880cd04678030f11f02c0d0240ea2a892350ce478afc5972c0be85a1a84a1925c89c23c072c0b3c41c92d54a036501f800ec006e003c401e82a0f0380a0300d032088290d25882dc416780be2589a248,0x9e20fa1686a128661205ab9a38160681e85a1a84a1e44818c43164a431d882f8160681e2589a24894c9608f01cb20cf107d0b435094340cc240c2228b94b20cf107d0b435094340cc240c2228b91e20fa1686a128719205aada2c406e2033c018788fd1747816068120751544919ca435f81ae5817006be2,0x760037001e200fc170781c050180681b04c148692c416e20b3c05f12c4d1244e1284e92a4992b4a4349b41620371019e00f81606812070140741504c158669c4067803e0581a0481c0501d0541305619aaa01b500fc0072c23aa51f82e0b23c0ca3f8c0290d2554adaa57fcbf380983341306e11e039641,0xc406e2033c01f02c0d0240e0280e82a098348ce5800ec406e2033c01f02c0d0240e0280e82a098330ac34962037101d0b2d85967803e0581a04819a198acc01119cfb101b880cf007c0b034090380a03a0a8260d22b0d2702c0d0240e0260d23341311e0396419e20fa1686a1285099848172aa01b500fc0,0x481e85a1a84a164aa31b518e68c6b463d031a680f81a04814c360c58d031a680f81a0481e2589a248954a58d031a680f81a0481e2589a24894c9588f15cb02fa1686a128649724d01cda0d6d0740903d0b4350943c0de218b25b81384780e59067883e85a1a84a1984816a96419e20fa1686a128661205aa,0xf42d0d4250b22c0c6218b23218ec417c0d0240f12c4d1244a64b01e20fa1686a12848172b70b101b880cf0061e23b44d1e0581a0481d4551246b290d7e06b9605c01ae8922649ac3a88f01cb02cf10724b92700ec646e323a0481e85a1a84a1e05815c592dc0dc389a2489e85a1a84a15cd051a680f81a0,0x8f01cb20cf107d0b435094330902e9c0d024] = true := by decide +kernel
def p0_65 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,17),(8,18),(11,9)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13),(8,14),(11,1),(11,3),(11,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_65 : verifyLeaf 22 8 p0_65 [0x1a04818e74150611a22a0ad0012ad2f095740112fa991b4c8e6646b323c411e0280e82a0e2288c2348ce702c0d0240e0280d14d2ba00257c903a00257c503a00257c0e3a00257bce3a00257912ba002578e802256579c20eca47d8b6288b21d00504e20fa1686a128709427495ab105f12c4d1244e1284a5,0x162037101f02c0d0240e0280e82a0c2348d25328d99470703d06a1d4551285529946cca38381e8350ea2a8942a9aa16203c05012a74150611a4688e827146b8a3b001f62d8d6258f02c0e02808e34084358e203e058] = true := by decide +kernel
def p0_66 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,17),(8,18),(11,10)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13),(8,14),(11,1),(11,3),(11,4),(11,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_66 : verifyLeaf 22 8 p0_66 [0x1a04818e74150611a22a0ad0012ad4f095740114fa991b4c8e6646b323c411e0280e82a0e2288c2348ce702c0d0240e0280d14d4ba00257c903a00257c503a00257c0e3a00257bce3a00257914ba002578e802296579c20dca47d8b6288b21d00505620fa1686a128709427495a7105f12c4d1244e1284a9,0x162037101f02c0d0240e0280e82a0c2348d25330d99870703d06a1d4551285329986ccc38381e8350ea2a894299a90e203c05012a74150611a4688e82b146d8a37001f62d8d6258f02c0e02808e340843596203e058] = true := by decide +kernel
def p0_67 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,17),(8,18),(11,12)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13),(8,14),(11,1),(11,3),(11,4),(11,9),(11,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_67 : verifyLeaf 22 11 p0_67 [0x82e0f02c0e0280c0340d8260a4349620b7105e20af89626892270942749527691a521a4ba0b101b880f1047c0b034090380a03a0a83b08c334e203c411f02c0d0240e0280e82a0ec230cd5500da80760037001d508fc170781605b1f460148692aa16d50bc411fd2f4e0280cd04c1b0742d0d4250e1284ad,0xc0ba5502c7c07a4952d4f92d5498022339f620371019e00ec1e0581a0481c0501d0541f0521acaa418f80f61a07a1686a128481607e1e05cb9a0da2a9063e03d8681e85a1a84a120581f878174615730044f4f15d502f49e85a1a84a1f25a89a3816068120701406919a098460aa01b500ec006e003c401f,0x3b0d2230cd3880f8160681207014074150761a44619aaa418f80f61a07a1686a128481607e1e05b2a9063e03d8681e85a1a84a120581f878174a4c01119afb101b880cf00760f02c0d0240e0280e82a0f82b0d61b85520c7c07b0d03d0b435094240b03f0f02d5cd154831f01ec340f42d0d4250902c0fc3,0x1d0541d8691186931047c0b034090380a0348cd04c5882dc417d0b435094384a12c554831f01ec2b0d03d0b435094240b03f0f02d9540b1f01e92a4d9254b53e4b65520c7c07b0ac340f42d0d4250902c0fc3c0ba7341b4278aea817a4a9364f42d0d4250903e4b61345880dc407c0b034090380a03a0a8,0xb101b880f1047c0b034090380a03a0a8308d23396803b101b880f1907c0b034090380a03a0a8308cc2b0d25880dc407c0b0340903a0a8308cd14c5660104ac7d880dc4078823e0581a0481c05] = true := by decide +kernel
def p0_68 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(6,13),(6,14),(7,15),(7,16),(8,17),(8,18)], x0 ++ [(6,11),(6,12),(7,8),(7,11),(7,12),(7,13),(7,14),(8,11),(8,12),(8,13),(8,14),(11,1),(11,3),(11,4),(11,9),(11,10),(11,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_68 : verifyLeaf 22 16 p0_68 [0x823e0581a0481c0501d0541846919ab051d8c8dc64780a3e85a1a84a184411648591a348ec006e003c401f62d8d6258b2380a034088349cc162037101f02c0d0240e82a0cd14c30ab9804679573004467db28dd94780a3d8681e85a1a84a120611045d31047c0b034090314a0348cd04c742d0d4250ad6ac,0x206b1045d15a23c074c83e85a1a84a1d868184551648f01d320fa1686a128761a0611545951811a2380764a37251e028fa1686a12868154592380764a37251e028fa1686a12868154595180da19d071a03b251b928f1947d0b435094368822c84d162037101e208f8160681207014074150611a4669c4078,0x184411648691a2c8ec006e003c401f62d8d6258b2380a034088349ac162037101f02c0d0240e82a0cd14c30ab9804679573004467db30dd98780c3d8681e85a1a84a120611045b31047c0b034090380c5348cd04c742d0d4250ad72c5882dc41740f42d0d4250e12d961237091e248f6158681e85a1a84a1,0x6a1287e1e0611545951811c1380764a37251e028fa1686a12878154591380764a37251e028fa1686a12878154595180dc19d069a03b251b928f1947d0b435094368822c84e162037101e208f8160681207014074150611a4669c4078823e0581a0481c0501d0541846919ab051d8c8dc64780a3e85a1a84a,0x4c06e20bee5b9ae4b9c250952a604c01e208e81207b16c6b12c70140741dc57184691ac9301a980ec417dcb735c97384a12952c02c1d0b4350942b4d0d4250ad5882dc41740f42d0d4250a12e9614370a1e250f6158681e85a1a84a1206b1045b15c13c075483e85a1a84a1f878184551644f01d520fa168,0x1e85a1a84a1e06d1045b2c146e0a3c451d0240f42d0d4250d22e962cb7165e052e0297d4b5354952d4ad1cc162a37151e2a8e81207a1686a128781b441174b165b8b2f0297014bea5a9aa4a974b061b830f118740903d0b435094348b52b86b02600f104740903d8b635896380a03a0ee2b8c2348d64980d,0x7101e2c0f8160681207014074150621a84b16c6956652629196c8cbb165b8b2e8596c2cbc581f52d4d5254c4350ce2cc5828f4607620371019828f1607c0b034090380a03a0a8310d434853130082c2adf620371019aa8f1607c8f02c0d0240e0280e82a0c4350d204c742d0d4250b158b0dc5878ac3a048,0xa1e2589a2489c651952a60ae01ae20c5c065c03a0481e85a1a84a1e05816ca84a1e2589a2489e85529a24e16a70ba695b34ad7107170bf27795e7816c268b105d4250f12c4d1244e328ca54b01b05880dc4078b03e0581a0481c0501d0541886a19cb101b880f1607c0b034090380a03a0a8310d43396203,0x68b151b8a8ce107c0d0240f42d0d4250b02e84d0c562c371619c20f018740903d0b4350943c0b0228b673058a8dc5467083c051d0240f42d0d4250f02c08a2e9ac15c036c418d80cb80740903d0b4350943c0b02d950943c4b1344913d0a64b449c2d4e174d2b6695b620d2e17e4ef2bcf02d84d0e20ba84,0x2254a982a146d0a39851ac28e4307018340c1d0240e0280a8388a235948636431d4250f12c4d1244a54b02301c20f81a0481e85a1a84a1605b1c417d0d4250f12c4d1244aa5345882fa1a84a1e2589a24894c968b101b880cf0061e23a4491e0581a0481c4511346b290d7e06b9645c81aea92a669ac3a84,0xc96c9a419e20f81a0481e85a1a84a1b858174e6836893c5a9e2e6817c0f42d0d4250d92d84d1d0b4350942c534833c41d0240f42d0d4250f0370b03088a2d9cc134833c41d0240f42d0d4250f0370b03088a2e9ac150a36851cc28d6147218380c1a060e812070140541c4511aca431b218ea12878962689,0x82fa1a84a1e2589a24894c9707101e060e03062183d4551e0581a04814074150611946b15c3a1686a12858b582b107d0b435094384a12c8e20ba84a1e2589a2489c250952a609c41f42d0d4250e1284b25882ea12878962689227094252a58269067883e0681207a1686a1286e1605b268167883ea6a92a6,0x3a1686a1285930187c0d0240f42d0d4250b0308822d9620be86a12878962689225325a1c407818380c18860f51547816068120701d054184651ac568e85a1a84a162e60c051f0340903d0b4350942c0c2208ba58] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31,p0_32,p0_33,p0_34,p0_35,p0_36,p0_37,p0_38,p0_39,p0_40,p0_41,p0_42,p0_43,p0_44,p0_45,p0_46,p0_47,p0_48,p0_49,p0_50,p0_51,p0_52,p0_53,p0_54,p0_55,p0_56,p0_57,p0_58,p0_59,p0_60,p0_61,p0_62,p0_63,p0_64,p0_65,p0_66,p0_67,p0_68]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 26 r0 [0xc411e0280e82a0c2348bd08e27810c2f184a12756701f83b84406e7880cc910178223014074150611a45e901d0541846917a0ad4f013a5e02323c03e27806c2f184a13a4a928584a13a4a927507064640b81301e158b05099850ac1426613a83832c3002c038030b048330a128520cc2849d41c195981515,0x80e82a0c2348bd11e27822c2f075a70438835a054384a12a4b10fea601ed2c03b9180731b00de160b011b808f104780a03a0a8308d22f4e023c411e0280e82a0c2348bd0d627819c2f184a12758703185f62054384a13a4ad0b6a5815d2b02991604f1ac096158b011b808f104780a03a0a8308d22f4e023,0x38c6e085a806f8db6ac1ae45834c6b184a1285880678cb6b018e46030c6c184a128568074745f8bb82016ed402cd88057ad02c046e023c411e0280e82a0c2348bd3808f104780a03a0a8308d22f45589e0a70bc1d71c14627e0804db90097620126b40b011b808f104780a03a0a8308d22f4e023c411e02,0x44c87b1610b52c20e95840c8b07f8d60fb0ac21211ee3cc8d0778da10b900eb1ce47] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j) ∧ (∀ e ∈ e0, e.1 < 11 ∧ e.2 < 11 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x0, e.1 < 11 ∧ e.2 < 11 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_37
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_38
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_39
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_40
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_41
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_42
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_43
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_44
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_45
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_46
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_47
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_48
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_49
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_50
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_51
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_52
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_53
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_54
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_55
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_56
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_57
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_58
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_59
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_60
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_61
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_62
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_63
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_64
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_65
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_66
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_67
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_68
end W3NCCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro V G _ _ hmin hcyc hpat
  by_contra hlt
  have hn22 : Fintype.card V ≤ 22 := by omega
  have hno := W3NonCubicGlue.ring_of_walk_no4816 hcyc
  let ctx : W3NonCubicFast.Context G := ⟨fun v => hmin.trans (G.minDegree_le_degree v), hno⟩
  exact W3NCCert.ref0 ctx hn22 hpat
