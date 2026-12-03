import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1`

Closes all non-cubic minimum-degree >= 3 graphs up to `N = 22` (`23 <= |V|`) avoiding `C4, C8, C16`
using pure-Nat chunked 960-bit certificate streams (340 words across 42 leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4),(1,5),(2,6),(3,7),(4,8),(5,7)]
def x0 : List (Nat × Nat) := []
def r0 : AtlasEntry := (9, e0, x0)
def p0_0 : AtlasEntry := (17, e0 ++ [(5,8),(7,9),(8,10),(6,11),(6,12),(9,13),(9,14),(10,15),(10,16),(11,2)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 22 14 p0_0 [0xa82988633a4d1cd12c68d801e1991b003da00f40075803f05c1e07018052110541585d2b417680bab05b582cd017e4b9384a13c4cd2d4ed156236b11ad88fd174791a46d1545912462ca22ac06d6035b01f82e0f0340d82a0b0240b13580d6c07e0b83c0d0360a82c0902c52d8b99c5f92e4e92a4ed354ad,0x5c1e07018052110541585d2d0075803f05c1e070148441505616b26886d1b000ecc8d8021d6346c0038cc8d8007d001d800f0407e0b83c0e0300c8200a02a0d64b1a3600786646c00f6803d001d600fc170781c060148441505616aab009b00ed6013601cd1b00643f760b7b12d600dc407b0f0380a02c0,0x80b02a0a6218ca9b47344d1a3600746646c00f6803d001d600fc170781c0601484415056174ad05da02eac16d60b3405f92e4e1284f1334b53b45588dac46b623f45d1e4691b4551644918b38896346c00f0cc8d801ed007a003ac01f82e0f0380c0290882a0ac2d92c68d801e1991b003da00f40075803f,0x600fc170781c0601484415056174b401d600fc170781c052110541585acda1991b0043a368d800768d1b000e33236001f40076003c101f82e0f0380c032080280a83593468d801d1991b003da00f40075803f05c1e07018052110541585aaac026c03b5804d807346c01a0fdd82dec4b58037101ec3c0e02,0x29e8d1b0053d600dc407e4b9380e12c0a8284a932a4d1cd15a0b6d05da02eac16d60b3405f92e4e1284f1334b63b45588dac46b623f45d1e4691b4551644918a6b11ad88fd174791a46d1545912462a68d1b003a33236007b401e800eb007e0b83c0e0300a4220a82b0b64d1a3600746646c00f6803d001d,0x307691b0060f1a3600c1d91b00583dec0bea2aba8ab58837141f4390a42d0ac2888234aad1523600a1da46c0143c68d80287646c0150f7b02fa8aaea2ad620dc507d0e4290b42b0a2208d6a34568d803076d1b0060e68d802c1ef625f5155d455ac01b880f81c0501605414441195368a646c014ecc8d80,0x5a00f40075803f05c1e07018052110541585b2d0075803f05c1e07018052110541585b51a2b016d80bb401e800eb007e0b83c0e0290882a0ac2da6d1580b6c05da00f40075803f05c1e070148441505616d268b401e800eb007e0b83c0e0300a4220a82b0b6548d8] = true := by decide +kernel
def p0_1 : AtlasEntry := (17, e0 ++ [(5,8),(7,9),(8,10),(6,11),(6,12),(9,13),(9,14),(10,15),(10,16),(11,12)], x0 ++ [(11,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 22 15 p0_1 [0xd003ac01b880f31e07014058150652b007e0b82c0e0290882a0ac2e52d48d821eb04790ec3e8ba3c8b2388c22988a2a8ae33958037101e63e4b93c0e02c0a8284a93164e22e1560b6b05f9364e1284f1314cd2d4ed156036b01ad80fc170781a06c1505812058aac06d6035b01f82e0f0340d82a0b0240ad,0x398f83c0a0300882a0ac30a2f20f1740baa05ec02fe97a7c9b2709426898a6697c878ac01f82e0f02c0e0300a4220a82b0b9782e0f02c0e0300a4220a82b0b951c940087f4195d065569953265e801d600dc40798f0380a02c0a83195803f05c1e0701484415056173270a3928010fe832ba0caad32a64cb,0x1e63e0b83c0e0300a4220a82b0b98b47345c80fa00750037041fc2f0f83c0b0280c0220a82b0be5c80fa00750037041fc2f0e23e0f02c0a0300882a0ac30a2f17203e801d400dc107f0bc3e0f02c0a0300882a0ac2f97203e801d400dc107f0bc398f82c0a0300882a0ac30a4f17203e801d400dc107f0bc,0xd82fa0cae832ab2ca98b2d600dc407b0cc3c0e0280b02a0c65600dc407e4b9380b02a0a12a4c95600f31f05c1607018052110541585cc9a37b05f4195d065565953165ac01b880f6198781c05016054194a4d1a1a0ec0078203f05c198781c060190401405419cd90ac01b880fc97270160541425498aac0,0x5cb3b05f4195d065565953165ac01b880f61e07014058150632b006e203f25c9c0581505095264c9c33b05f4195d065565953165ac01b880f61e0701405815065293468703b001e080fc170661e0701806410050150673a42b006e203f25c9c0581505095262c5c2b007e0b83c0b0380c0290882a0ac2d5b,0x8ac01b880fc972781c0581505095262c5a2591b0043cd2360087b001e080fc170781c060190401405419caa500380ed4a00701d44904e0388c809c079381d600dc407c0e0280b02a0c664c5528809876a510130f3b0adec2b580371018818c00c7c0e0280b02a0c65cc5600fc17078160701805211054158,0x581c052110541585aa9991b003ec26b5803c47c170781607018052110541585d2591b0043d802f0417e4b93c4c132481284a93366d15803e47b1f05c1e0581c06014844150561744e4a0040ed2360c21f7605f0315c0c5b001b800e61e4701805018442148671dc2b006e203f25c9e070160541425499326,0xa0ac2e9348d8029ec0078203f05c1e060190401405419b390ac01f82e0f0380a4220a82b0b59345600f11f05c1e0581c0601484415056174cea17d0657419558e54c396b006e2034c661e07014058150654dc24e4a0043ca7250007f4195d065569953265e801d600dc407c0e0280b02a0ca3b85600fc170,0x300a4220a82b0b55600f11f05c1e0581c0601484415056174cea17d0657419558e54c396b006e2034c661e070140581506351c253928003c9c940087f4195d065569953265e801d600dc407c0e0280b02a0c63b85600dc407e4b93c0e02c0a8284a932552c8d801f6135ac01e23e0b83c0b0380c0290882,0x107709c2e0f02c0a0300882a0ac2f97203e801d400dc107709c398b82c0a0300882a0ac30a4f17203e801d400dc107709c398b83c0a0300882a0ac30a2f20f1740bd805b502ee93a7c9b2709426898a6697c878ab05b582fc9b2709427898a66972770ac01f82e0f02c0e0300a4220a82b0b5782e0f02c0e,0xa6e93a7c9b2709426898a6697c878ac01f82e0b0380a4220a82b0b95600dc40798a63e4b93c0e02c0a8284a932958037101e6298f92e4f0380b02a0a12a4c59388b85c80fa00750037041dc270b83c0b0280c0220a82b0be5c80fa00750037041dc270e22e0f02c0a0300882a0ac30a2f17203e801d400dc,0x2b007e0b83c0b0380c0290882a0ac2e98d42d400dc107f0dc270bc3e0b83c0b0280c0220a82b0be5502da817f4dd274f9364e1284d1314cd2f90f15803f05c1e0701484415056173270c6a16a006e083f86e1385e1f05c1e05814060110541585f2a816d40bf] = true := by decide +kernel
def p0_2 : AtlasEntry := (19, e0 ++ [(5,8),(7,9),(8,10),(6,11),(6,12),(9,13),(9,14),(10,15),(10,16),(11,17),(11,18),(12,2)], x0 ++ [(11,2),(11,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 22 12 p0_2 [0x20a82b0b555804d8076b009b00e68d80321fbb05bd896b006e203d8781c0501605414c43195168e6895346c00f0d48d801ed007a003ac01f82e0b0380c0290882a0ac2e95a0bb405d582dac16680bb24c9c2509e26696a768ab11b588d6c47e8ba3c8d2368aa2c8923363312d8b99c5f92e4e92a4ed354b1,0x3d001d600fc170581c060148441505616c95346c00f0d48d801ed007a003ac01f82e0b0380c0290882a0ac2e96803ac01f82e0b0380a4220a82b0b58b42a68d800786d1b000ed48d8021c6a46c003e800ec0078203f05c1e07018064100501506b254d1b003c35236007b401e800eb007e0b82c0e0300a42,0x290882a0ac2d556013601dac026c039a3600d07eec16f625ac01b880f61e070140581505310c6349a39a264d1b003a35236007b401e800eb007e0b82c0e0300a4220a82b0ba5682ed017560b6b059a02ec932709427899a5a9da2ac46d6235b11fa2e8f2348da2a8b2248cd94c4a9a3600786a46c00f680,0x3da00f40075803f05c1607018052110541585b264d1b003a35236007b401e800eb007e0b82c0e0300a4220a82b0ba5a00eb007e0b82c0e0290882a0ac2d64d0c9a36001da91b0043a368d80071a91b000fa003b001e080fc170781c06019040140541ac99346c00e8d48d801ed007a003ac01f82e0b0380c,0xc0160f7b12fa8aaea2ad600dc407c0e0280b02a0a2208c69345523600a76a46c014f268d8029eb006e203f25c9c070960541425498d168e68ad05b682ed017560b6b059a02ec932709427899a5b1da2ac46d6235b11fa2e8f2348da2a8b2248cd3588d6c47e8ba3c8d2368aa2c8923353268d801d1a91b00,0x2e0b0380a4220a82b0b68b45a00f40075803f05c1607018052110541585b2646c0183ac8d80307a46c0160e9a3600c1ef605f5155d455ac41b8a0fa1c85216856144411a5568991b0050eb23600a1e91b00543a68d80287bd817d45575156b106e283e8721485a158511046b51a2b46c0183b68d80307346,0x2d007a003ac01f82e0b0380c0290882a0ac2d96803ac01f82e0b0380c0290882a0ac2da8d1580b6c05da00f40075803f05c16070148441505616d268ac05b602ed007a003ac01f8] = true := by decide +kernel
def p0_3 : AtlasEntry := (19, e0 ++ [(5,8),(7,9),(8,10),(6,11),(6,12),(9,13),(9,14),(10,15),(10,16),(11,17),(11,18)], x0 ++ [(11,2),(11,12),(12,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 22 15 p0_3 [0x89385600fc170781607014844150561745a91b000e95238691d608fd1747916471184531145515c6b51c15a46c003c548e1a475823f45d1e4591c46114c45154571ad371170ab05b582fc9726c932709427898a6696a768ab01b580d6c07e0b83c0d0360a82c0902c4d6035b01f82e0f0340d82a0b0240b1,0x94ac01b880f394e7c972701c2581505110462c9c45a39a2b007e0b83c0b0380c0290882a0ac2e95803f05c1e0581c052110541585d4dc2b007e0b83c0b0380a4220a82b0ba2d48d80074a91a348eb047e8ba3c8b2388c22988a2a8ae35a8e0ad236001e2a468d23ac11fa2e8f22c8e2308a6228aa2b8d69b,0xac2e558037101e729cf92e4e0384b02a0a2208ca5600dc4079ca73e4b9380e12c0a8288823162e24d19682a5a0b5aa2d400dc107f0dc3e0b83c0b0280c0220a82b0be5502da817f4f92e4d9264e1284d1314cd2f90f15803cc531f05c1e07018052110541585cab006e203ce539f25c9c07096054144411,0x4c5334be43c5600f314c7c170581c0601484415056172ac01b880f394e7c972701c25815051104692b006e203ce539f25c9c070960541444119b471368cb4152d05ad516a006e083f86e1f05c1e05814060110541585f2a816d40bfa7c9726c932709426898a6697c878ac01e6298f82e0f0380c0290882a,0x80441505617caa05b502fe9f25c9b24c9c2509a26299a5f21e2b00798a63e0b82c0e0300a4220a82b0b95600dc4079ca73e4b9380e12c0a82888234958037101e729cf92e4e0384b02a0a2208cd9b8a3456a8b9682a5a0b50037041fc370f82e0f02c0a0300882a0ac2f9540b6a05fd3e4b936499384a134,0x37041dc3f0f82e0f02c0a0300882a0ac2f9540b6a05dd3e4b936499384a1344c5334be43c93864a0a9282d2a8b50037041dc3f0f82e0f02c0a0300882a0ac2f9540b6a05dd3e4b936499384a1344c5334be43c8b85600fc170781607018052110541585aab545cb4152d05a801b820fe1b87c17078160501,0x369168ac01f82e0f02c0e0300a4220a82b0ba52a8b9282a4a0b50037041dc3f0f82e0f02c0a0300882a0ac2f9540b6a05dd3e4b936499384a1344c5334be43ca3852a8b9282a4a0b50037041dc3f0f82e0f02c0a0300882a0ac2f9540b6a05dd3e4b936499384a1344c5334be43c9b864a0a9282d2a8b500,0x1585aab00688e63e0b83c0b0380c0290882a0ac2e8b5236001d26470b23ac11fa2e8f22c8e2308a6228aa2b8d65582dac16e4d9384a13c4c5334b93b8a345600f11cc7c170781607018052110541585d15a46c003c4c8e16475823f45d1e4591c46114c45154571acab05b582fc9b2709427898a66972771,0xe499384a13c4c5334b93b8a345600f114c7c170781607018052110541585d15a46c003c4c8d16475823f45d1e4591c46114c45154571acab05b582fc932709427898a66972771369268ac01e2288f82e0f02c0e0300a4220a82b0ba5582dac17e4b9364e1284f1314cd2e8ee15803f05c1e0581c05211054,0x4a13c4c5334ba3b85600fc1707816070148441505616b368ac01e2288f82e0f02c0e0300a4220a82b0ba5582dac17e4b9264e1284f1314cd2e8ee15803f05c1e0581c052110541585aab00688a63e0b83c0b0380c0290882a0ac2e8b5236001d26468b23ac11fa2e8f22c8e2308a6228aa2b8d65582dac16,0x15803f05c1e0581c060148441505616cac01e2288f82e0f02c0e0300a4220a82b0ba5582dac16e4d9264e1284f1314cd2e8ee15803f05c1e0581c052110541585ad1a2b00788a23e0b83c0b0380c0290882a0ac2e9560b6b05f93649938] = true := by decide +kernel
def p0_4 : AtlasEntry := (17, e0 ++ [(5,9),(8,10),(8,11),(7,6),(6,12),(9,13),(9,14),(12,15),(12,16),(10,4)], x0 ++ [(5,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 22 14 p0_4 [0x501806814c441504319d268e6896346400f2c82de00eb007b0037101f82e0e0340f02a0842b0ba5782eac16d60bb6059b02f89627c9d25499a5a95a0a8463423f45d1e4591c475144691b462ca20a8063403f05c1e0581c074140681b05686807e0b83c0b0380e8280d0360ad712c4f52d4e93b4d5344a9,0x200796416f0075803d801b880fc170701a078150421585d2f00758037101f82e0e03c0a8210ac2d64d0b1a32001e720559054b205f001d800dc007e0b83c0e0300a0320882a0d64b1a3200796416f0075803d801b880fc170701a078150421585aa6a4a8503d4804d80769009b00e68c80321fba05d8781c,0x4026c039a3200d07ee81761e070140601a0531105410c654da39a268d19003cb20b7803ac01ec00dc407e0b8380d03c0a8210ac2e95e0bab05b582ed8166c0be2589f2749526696a5682a118d08fd17479164711d4511a46d18b38896346400f2c82de00eb007b0037101f82e0e0340f02a0842b0b64b1a3,0xe0b8380d03c0a8210ac2d93468c801e5905bc01d600f6006e203f05c1c0681e05410856174bc01d600dc407e0b8380f02a0842b0b59b43468c8007bc81564152c817c00760037001f82e0f0380c0280c8220a83593468c801e5905bc01d600f6006e203f05c1c0681e0541085616a9a92a140f52013601da,0xb076a710160e68c802c1f81c050180681444415041195368a3464014fb20eac83b600b7005f92e4f0280c0220a82a4ca9347345782dbc17560b6b05db02cd817c4b13e4e92a4cd2d8ad054231a11fa2e8f22c8e23a8a2348da3143423f45d1e4591c475144691b462a68d19003cb20b7803ac01ec00dc407,0x1e0541085616d268bc01d600f6006e203f05c1c0681e0541085616c9a92a000f54e202c1da9c40583c68c80307f2055c81564157a1c8521886a14446158411a55689a92a000f54e202a1da9c40543c68c80287f2055c81564157a1c8521886a14446158411ad468ad190060eda3200c1e6a4a8503d53880,0x5e00eb007b0037101f82e0e0340f02a0842b0b65e00eb006e203f05c1c0681e0541085616d468ac05b602ef0075803d801b880fc170701e0541085616d368ac05b602ef0075803d801b880fc1707] = true := by decide +kernel
def p0_5 : AtlasEntry := (17, e0 ++ [(5,9),(8,10),(8,11),(7,6),(6,12),(9,13),(9,14),(12,15),(12,16),(10,11)], x0 ++ [(5,8),(10,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 22 15 p0_5 [0x2074c997800798f0380a0300d0220a8328d8037101f82e0e03c0a8210ac2e5bc8ad608db046e223c8761f45d1c4691e45510c5719c7005e63e4b93c0e0280c0220a82a4c59388b85582e6c17c4b13e4e92a4d5334b52b41500c6807e0b83c0b0380e8280d0360ad1500c6807e0b83c0b0380e8280d0360a9,0x9078b805d582e6c16700bfa5e9e2589d2549aa6697c678ac01b600dc407e0b8380d03c0a8210ac2e4d8037101f82e0e0340f02a0842b0b951c950087aa700680ed4e00d01dc4951a03a64cbc003cc781c050180681105418cac01b880fc170701e05410856173270a392a010f54e00c81da9c01903b892a3,0x47345c80f800758036c01b880fe1787c1c068160541485617cb901f000eb006d8037101fc2f0e23e0e0340b02a0a42b0c28bc5c80f800758036c01b880fe1787c1c068160541485617cb901f000db006e203f85e1cc7c1c0681605414856185278b901f000eb006e203f85e1cc7c1c068160541485618517,0xa8318e00bf25c9e05018044150549926c01b880f31f05c1c0681e05410856173268a6a4a800f54e00c81da9c01903b8920b2074c5976198781c0501806811054194a4d1a1a0ec006e003f05c1e0661c060140641105419cd907005f92e4f0280c0220a82a4c55600dc40798f82e0e0340f02a0842b0b98b,0x82a4c993852d254007aa700640ed4e00c81dc4905903a62cbb0f0380a0300d0220a832949a34381d800dc007e0b83c0cc380c0280c8220a8339d20e00bf25c9e050180441505498b170ac01b600dc407e0b8380d03c0a8210ac2d54d495001ea9c01a03b5380340771241680e98b2ec330f0380a0300d022,0x380ed4e00701dc4904e0388c809c079381f0380a0300d0220a83197312d254021e6a4a8043d538809876a710130e20630031f0380a0300d0220a831953158036c01b880fc170701a078150421585ca9692a003d538034076a700680ee2482d01d3165d8781c050180681105418c7005f92e4f0280c0220a,0xc9e270982509924495266cda2b006d8037101f23d8f82e0e0340f02a0842b0ba526b200074e4a8040ff062bc18ae42ad000f0047008398791c060100501486715c1c017e4b93c0e0280c0220a82a4c99343802fc972781c050180441505498b16899056e415b001b800fc170781c060140641105419caa70,0xe05410856174aa700640ed4e00c81dc4906903e740a9872a6330f0380a0300d0220a832a6e127254021e5392a003d538032076a700640ee24b0c81d3265e001f0380a0300d0220a8328ae0d8037101f82e0e03c0a8210ac2d525402121f5905ac01b600dc40788f82e0e0340f02a0842b0ba4c82ae00bf25,0x79392a010f54e00d01da9c01a03b892c34074c9978007c0e0280c0340882a0c62b83802fc972781c050180441505499292a01190fcc82d600db006e203c47c170701a078150421585d2e41d7001f82e0f0380c0280c8220a833672158037101f82e0e03c0a8210ac2d64d158036c01b880f11f05c1c0681,0x582e6c16700bba4e9e2589d2549aa6697c678ab05cd82f89627c9d2549aa66972570ac01b600dc407e0b8380d03c0a8210ac2d4d8037101f82e0e0340f02a0842b0b55600db006e203c47c170701a078150421585d2a9c01a03b5380340771241a80f9d02a61ca98cc3c0e0280c0340882a0c6a384a72540,0x800758036c01b880ee1385c1c068160541485617cb901f000eb006d8037101dc270e22e0e0340b02a0a42b0c28bc5c80f800758036c01b880ee1385c1c068160541485617cb901f000db006e203b84e1cc5c1c0681605414856185278b901f000eb006e203b84e1cc5c1c0681605414856185179078b805d,0x354cd2f8cf158037101f82e0e03c0a8210ac2e64e140d33801eb006d8037101fc3709c2f0f82e0e0340b02a0a42b0be5582e6c17f4dd274f12c4e92a4d9354cd2f8cf0d8037101f82e0e03c0a8210ac2e4e00bcc531f25c9e0701406011054152651c01798a63e4b93c0e0280c0220a82a4c59388b85c80f,0xac01b600dc407e0b8380d03c0a8210ac2e920d33801eb006d8037101fc3709c2f0f82e0e0340b02a0a42b0be5582e6c17f4dd274f12c4e92a4d9] = true := by decide +kernel
def p0_6 : AtlasEntry := (19, e0 ++ [(5,9),(8,10),(8,11),(7,6),(6,12),(9,13),(9,14),(12,15),(12,16),(10,17),(10,18),(11,4)], x0 ++ [(5,8),(10,4),(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 22 12 p0_6 [0x340f02a0842b0b54d4950c07a9009b00ed2013601cd1900643f740bb0f0380a0300d0298882a08632a2d1cd12a68c801e7905bc01ec00db006e203f05c1c0681e05410856174af05db02e6c16b60b3605f12c4f93a4a9334b52b41508c6847e8ba3c8b2388ea288d2368cd8cc712c4f52d4e93b4d5344ad,0x365312a68c801e7905bc01ec00db006e203f05c1c0681e0541085616c95346400f3c82de00f6006d8037101f82e0e0340f02a0842b0ba5e00db006e203f05c1c078150421585ac5a21b464003c640af20a9e40be003b001b800fc170781c06014064110541ac95346400f3c82de00f6006d8037101f82e0e,0xf20b7803d801b600dc407e0b8380d03c0a8210ac2d535254301ea4026c03b4804d807346401a0fdd02ec3c0e0280c0340a6220a8218c69347344c9a320079e416f007b0036c01b880fc170701a078150421585d2bc176c0b9b05ad82cd817c4b13e4e92a4cd2d4ad054231a11fa2e8f22c8e23a8a2348da3,0x6686847e8ba3c8b2388ea288d2368cd4c9a320079e416f007b0036c01b880fc170701a078150421585b264d19003cf20b7803d801b600dc407e0b8380d03c0a8210ac2e978036c01b880fc170701e0541085616b26846d19000f5902bc82a7902f800ec006e003f05c1e07018050190441506b264d19003c,0x2af4390a4310d42888c2b08235a8d15a3200c1db4640183cd4950c07aa710160ed4e202c1cd1900583f0380a0300d0288882a08231a4d1268c8029fe41d79076c016e00bf25c9e050180441505498d168e68af05b782ed817360b5b059b02f89627c9d25499a5b15a0a8463423f45d1e4591c475144691b4,0xd8037101f82e0e03c0a8210ac2da4d1580b6c05de00f6006d8037101f82e0e03c0a8210ac2da2d17803d801b600dc407e0b8380d03c0a8210ac2d935254001ea9c40583b53880b074d190060f640a9902bc82af4390a4310d42888c2b08234aad135254001ea9c40543b53880a874d190050f640a9902bc8,0xbc01ec00db006e203f05c1c0681e0541085616cbc01b600dc407e0b8380d03c0a8210ac2da8d1580b6c05de00f6006] = true := by decide +kernel
def p0_7 : AtlasEntry := (19, e0 ++ [(5,9),(8,10),(8,11),(7,6),(6,12),(9,13),(9,14),(12,15),(12,16),(10,17),(10,18)], x0 ++ [(5,8),(10,4),(10,11),(11,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 22 15 p0_7 [0x385600db006e203f05c1c078150421585d2f2054a91c348eb046d8237111fa2e8e2348f22a8862b8d6a384e40b15238691d608db046e223f45d1c4691e45510c571ad371170ab05b582e6c16b60be2589f2749526a99a5a95a0a8063403f05c1e0581c074140681b05686807e0b83c0b0380e8280d0360ad,0x39f25c9e050180511105410462c9c45a39a2b006d8037101f82e0e0340f02a0842b0ba5600db006e203f05c1c078150421585d4dc2b006d8037101f82e0e03c0a8210ac2e97902a548d1a4758236c11b888fd174711a4791544315c6b51c272058a91a348eb046d8237111fa2e8e2348f22a8862b8d69b89,0xe4b93c0a0300a2220a8208ca5802f394e7c9727814060144441504118b17126889a67100f96c2a5b0b58036c01b880fe1b87c170701a058150521585f2ac16d60b9b05ad82fe9e2589d2549b26a99a5f19e2b006e203cc531f05c1c0681e05410856172b005e729cf92e4f0280c0288882a082329600bce5,0xf05c1c0681e05410856172b005e729cf92e4f0280c0288882a082349600bce539f25c9e050180511105410466d1c4da12699c403e5b0a96c2d600db006e203f86e1f05c1c068160541485617cab05b582e6c16b60bfa78962749526c9aa6697c678ac01b880f314c7c170701a078150421585cac0179ca73,0x749526c9aa6697c6786c01b880f314c7c170701a078150421585cac0179ca73e4b93c0a0300a2220a8208d25802f394e7c9727814060144441504119b37146889a67100f96c2a5b0b58036c01b880fe1b87c170701a058150521585f2ac16d60b9b05ad82fe9e2589d2549b26a99a5f19e1b006e203cc531,0x3a4a9364d5334be33c93844b338807c96152585ac01b600dc40770fc3e0b8380d02c0a8290ac2f9560b6b05cd82d6c1774f12c4e92a4d9354cd2f8cf22e158036c01b880fc170701a078150421585a92699c403e5b0a96c2d600db006e203f86e1f05c1c068160541485617cab05b582e6c16b60bfa78962,0x2a0a42b0be5582dac17360b5b05dd3c4b13a4a9364d5334be33ca3844b338807c96152585ac01b600dc40770fc3e0b8380d02c0a8290ac2f9560b6b05cd82d6c1774f12c4e92a4d9354cd2f8cf26e092cce201f258549616b006d8037101dc3f0f82e0e0340b02a0a42b0be5582dac17360b5b05dd3c4b1,0x1ac17360be2589f2749526a99a5c95c51a2b006d8037101e2398f82e0e0340f02a0842b0ba4e40b13238591d608db046e223f45d1c4691e45510c571acab05cd82f89627c9d2549aa66972571369168ac01b600dc407e0b8380d03c0a8210ac2e892cce201f258549616b006d8037101dc3f0f82e0e0340b,0xa218ae359560b5b05f12c4f93a4a9354cd2e4ae26d24d158036c01b880f11447c170701a078150421585d2ac16d60b9b05f12c4f93a4a9354cd2e8ae158036c01b880fc170701e0541085616aac01b600dc40688e63e0b8380d03c0a8210ac2e97902a4c8e164758236c11b888fd174711a4791544315c6b,0x9a5d15c2b006d8037101f82e0e03c0a8210ac2d558036c01b880d114c7c170701a078150421585d2f2054991a2c8eb046d8237111fa2e8e2348f22a8862b8d63582d6c17c4b13e4e92a4d5334b92b8a345600db006e203c4531f05c1c0681e054108561749c81626468b23ac11b608dc447e8ba388d23c8a,0xad82f89627c9d2549aa66974570ac01b600dc407e0b8380f02a0842b0b5a345600db006e203c4511f05c1c0681e05410856174ab05cd82d6c17c4b13e4e92a4d5334ba2b85600db006e203f05c1c078150421585acda2b006d8037101e2288f82e0e0340f02a0842b0ba5582dac16b60be2589f2749526a9,0x5600db006e203f05c1c0681e0541085616cac01b600dc40788a23e0b8380d03c0a8210ac2e8d60b9b05] = true := by decide +kernel
def p0_8 : AtlasEntry := (12, e0 ++ [(5,9),(8,10),(8,11)], x0 ++ [(5,8),(7,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 22 19 p0_8 [0xb06a1604817493c5cce2e68169b0bf25c9d2549da759565a89a2a846d423ac01b600f11446918c6b1506717a6a11d600db00788a2348c6358a8338bd5608db046e2234341f0380a0348c4350b13608dc4468683e070140691886a162c6519a87394a448a711cce0f51547313299c1ea2a8e6265a4a93a89d,0xa16852188461585419535096404c14f34809829eb057500b13058182fc97278962709426091254995250b50e2689f25c9d254922589aa73954450af01b780d3c066c03f05c1e0681d0541b06a16048172af01b780d3c066c03f05c1e0681d0541b06a1604816ae68af01b780d3c066c03f05c1e0681d0541,0x80cd807e0b83c0d03a0a8360d42c0902d4de034f019b00fc170781a0741506c1a8581205aaa806d4031a01f8360f0380a0340a8310d4330aa5500da8063403f06c1e07014068150621a866155250aa01b500c6807e0d83c0e0280d02a0c4350cc2a92c8d00c1e691a0183cd20ea10782c3b001b800fe1787,0xd00f816070140681d06215cad05b682e4d17350b4d05e93d4b538ca3354a92284e28f916478160751546d1ac6711062b916478160751546d1ac6711062b695a75956739885889827107c8b23a0a8350c22a8a5722c8e82a0d4308aa2955e036f01a780cd807e0b83c0d03a0a8360d42c0902e95e036f01a7,0x61405419536896604c14f34c09829eb057580b6c05b882c4c16060bf25c9e2709a2589526549a39a26717d4d53f4bd3b4ad254b539cb61345680db40768033401a680da8063403e0581c0501a07418856ab406da03b4019a00d3406d4031a01f02c0e0280d03a0c42a56a15a036d01da00cd0069a036a018,0x1f02c0e0280d03a0c42a4da03b4019a00d3406d4031a01f02c0e0280d03a0c42a556039b01ce20d9c07e0f02c0e82a0d8350cc240b65580e6c0738836701f83c0b03a0a8360d4330902da4d156039b01ce20d9c07e0f02c0e82a0d8350cc240b64c82b720acd20f058758836c41b8a0fe178721a8701685,0x36a018d00f816070140681d0541886a198569a8063403e0581c0501a074150621a86615ad2549ea5a9c6519aa759ce6a152450ac11b608dc447c0b0380a0348c4350b13608dc447c0b0380a0348c4350b15680db40768033401a680da8063403e0581c0501a074188572b406da03b4019a00d3406d4031a,0x816ae68ab01cd80e7106ce03f05c1e0581a0741506c1a8661205d09a2a806d4031a01f02c0e0280d03a0a8310d4330ad5500da8063403e0581c0501a074150621a866152b50ab01b580ed8066c039c41b380fc17078160681d0541b0661205b29c571b0b99c59b0ae7107d4b5354e92a4ed2b4ab2d84d154,0x92a4f52d4e328cd53ace7350ad22c5500da8063403e0581c0501a074150621a8661526a018d00f816070140681d0541886a19854aac0736039c41b380fc17078160681d0541b06a1984816cab01cd80e7106ce03f05c1e0581a0741506c1a8661205d2ac0736039c41b380fc17078160681d0541b06a1984,0x154036a018d00f816070140681d0541886a198572d80736035b019b00e7106ce03f05c1e0581a0741506c1984816ca715a6c2e67166c2b9c41f5354953a4a93b4ad3acb61346] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 16 r0 [0x6a2a8e6264c71a8e628598a11501e02c4c156036b01ad80fc170781a06c15058120569ac06b603f05c1e0681b0541604815a01d8b0018962a806d403c0501a0621a855198549a80780a0340c4350aa330a93888f0140781886a19852b0140781886a19852a5b073383d86a13299c1ec3509966285989d414,0x4607c0d9160a8063403f05c1e0581c074140681b05486807e0b83c0b0380e8280d0360a902eb5004c8a13883e0581d0541b06a19845162e0581d0541b06a198451629c41f83a0a8350cc2a8a5783a0a8350cc2a8a5] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 9 → j < 9 → f i = f j → i = j) ∧ (∀ e ∈ e0, e.1 < 9 ∧ e.2 < 9 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x0, e.1 < 9 ∧ e.2 < 9 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_0
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_1
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_2
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_3
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_4
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_5
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_6
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_7
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_8
def e1 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4),(1,5),(2,6),(3,7),(4,8)]
def x1 : List (Nat × Nat) := [(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]
def r1 : AtlasEntry := (9, e1, x1)
def p1_0 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,11),(8,14),(10,1)], x1)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_0 : verifyLeaf 22 12 p1_0 [0xd600cd40740e03a0a02408a2a8ad7301b05328d994758039c01b880ec1e0581c06818454148609994758039c01b880ec1e0581c0681845414860ab00738033011b880fc1e0581a0621504617a9c019808dc407e0f02c0d0310a8230bd5380c6c06e023d0541305116ad50a7018d80dc587a0e22a0982a8a5,0x90308822b5cc1e44ab912bcc4ab312b58036a019a80f024740e03a0a024082288ba5b03912bcc4ab312b5403ac01a700cd4078c23a0701d050120411445d2ac16d60b4b05e92a4f1344c92c4b9244b17912ae44af312acc4ad600cd40740e03a0a024082288ba54a601607694c02c0f49500581d92a00b03,0x513460a59d70ccbca529ce5817a078a701a600c6c06e023e0741504c1444516a4c018d80dc047c0e82a0982888a2d50d8b59c5cd2ac952a5e44ab912bcc4ab312b58033501d0380e828090208a22c9e44ab912bcc4ab312b58033501d0380e828090208a22c9e40ab902bcc0ab302b58033501d0380e8280,0xf695a749c05493251982680b011d600e700660237101f82e0f02c0d0310a82f558039c019808dc407e0b83c0b0340c42a0bd4b48e1b469aa359d18cc8fd174791647b19467150671a64bc0153cc97804153e9c463623d991ccc8f71e4591a4751544d182325e01054fa7118d88f66473323dc79164691d45,0xa7118d88dc407b8ae3c8b2348ea380aa268a8308cc83ac11ce08dc447f0bc368f22c8e2348c02a8a63594e0b1b05b80a] = true := by decide +kernel
def p1_1 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,11),(8,14),(10,9)], x1 ++ [(10,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_1 : verifyLeaf 22 15 p1_1 [0xa430630158039c018980dc4060603f85e1e87c1e0581c0681505218c680a7118d88dc007a0a83a8ce2a8d2268a0210c90d88dc007a0a83a8ce2a8d2268a0210c94362d67179ca7334ab254bd13c5380c6c06e023e074150581305110c5a86c06e023e074150581305110c5aa9c0636037051e82a098288a9,0x96970d8b59c5f72dce9334ab254a930430158039c01b880fc170701e0581a0541485ea7006e203f05c1c078160681505217aac01ce00c4c06e2030301fc2f0f43e0f02c0e0340a8290c25600e7006260371018180fe1787a1f078160701a054148632b00738031301b880c0c07f0bc3d0f83c0b0380d02a0,0xb880fa1687c1e0581c06815052183180ac01ce00dc407d0b43e0f02c0e0340c22a09a290c65382c6c16e02bfa5e9e2749524c946609a03800758039c01b880fa1687c1e0581c068184541945218ca7058d82dc157d0b43c4e92a49928cc12c06120eb00738035a51b880fa1687c1e0581c06813454148632,0x90c65382c6c16e0abe85a1d2549325198c58886c5ace2fb96e7499a5592a5498c188ac01ce00dc407d0b43e0f02c0e0340a8290c14e00dc407d0b43e0f02c0e0340a8290c14b388480795316c006e003f05c1d07816070180501904c110692b00738037101f42d0f83c0b0380d0304a8264a431558039c01,0xac01ce00dc407d0b43e0f02c0e0340a82] = true := by decide +kernel
def p1_2 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,11),(8,14),(10,13)], x1 ++ [(10,1),(10,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_2 : verifyLeaf 22 12 p1_2 [0x7c0d0380a02608a2a8ad7301b05388d9c473a03ac01ce00cd006e203e0581a0671505a17a6711ce80eb00738033401b880f81606819c541685e89a2b00738037101d8380f02c0d0308a8328a430538037101d8380f02c0d0308a8328a43054e031b01b828f41504c14454a9c063603c061e82a098308a5,0x410fcc4ab312ad40374019a00f0247c0d0380a026082288ba5b0342682087e62559895aa01a700dd0066803c611f0340e028098208a22e93a0b4d05e92a4f92e4d1324b1264912c5509a0821da1341043f312acc4aba00cd007c0d0380a026082288ba523a01607647402c0f50c80581da1900b03ba00cd,0xe203e85a1b078160701a0611506514866a9c0636037011f03a0a8260a22d5509a08a1da1341143f312acc4aba00cd007c0d0380a026082288b2542682287684d0450fcc4ab312ae8033401f0340e028098208a22c9509a00c1da1340183f302acc0aba00cd007c0d0380a0260c2208ad730542682087684d,0x1a44aa912ba54aa952be0f0340e03a0a024098208a22c9a44aa912ba54aa952be0f0340e03a0a024098208a22c96c1a44aa912ba54aa952a9c03c611f83c0d0380e82809026082288ba1b05600e7006e203e85a1b078160701a0611506514866a7006] = true := by decide +kernel
def p1_3 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,11),(8,14)], x1 ++ [(10,1),(10,9),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_3 : verifyLeaf 22 17 p1_3 [0x7c8f62d8ca338ac338a2a620135e54c401135f4e231b11ecc8e6647b8d23c8b23a8aa268c915310044d7d388c6c47b3239991ee348f22c8ea2a89a3252ceb8665e539ca72c0c50444362d6717c0b0334ab254b55380c6c06e2cbd0541305594a268a7018d80dc147a0a8260a22a436037051e82a098288a9,0xa0a8260a22d52d14e231b11b880f715c691e4591d4551c04d150651990758239c11b888ed1f85e1c479164691805514c6b29c16360b7055ed2b4e92a4e0264a3324b216803ac01ce00cd006e203f45d1e0581a06315062ab00738033401b880fd174781606818c5418aad11b688e5a470da34d11ace8c664,0xf43e0e03c0b0340a8290c25600e7006a60371018180fe1787a1f0701e0581a0541485ec1e2b00738035301b880c0c07f0bc3d0f8380f02c0d02a0a4308af14e231b11b800f4150751a45519c4d140461921b11b800f4150751a45519c4d1404619286c5ace2f394e669564a98a188a7018d80dc047c0b03,0x789d2549325197a578c241d600e700634a37101f42d0f8380f02c0d0268a8290c250d2e1b16b38bee5b9d2669564a9525e89e2b00738037101f82e0f02c0e0340a8290c54e00dc407e0b83c0b0380d02a0a431558039c01a980dc4060603f85e1e87c1c078160681505217cac01ce00d4c06e2030301fc2f,0x300a0260c8220d25600e7006e203e85a1f0701e0581a0609504c94860ab00738037101f42d0f8380f02c0d02a0a42f60f1c803ac01ce00dc407d0b43e0e03c0b0340c22a0ca290c25382c6c16e02be85a1e2749524c9465e99e2b00738037101f42d0f8380f02c0d0308a8268a43094e0b1b05b82afe97a,0xa22d436037011f02c0e82a098288b55600e7006e203e85a1f0701e0581a0541486129c16360b7055fd2f4f13a4a9264a3308b010d8b59c5f72dce9334ab254a930850158039c01b880fa1687c1c078160681505217a9c01b880fa1687c1c078160681505217a96710900f2a62d800dc007e0b83a0f02c0e,0x260b10f00c3807e0b83c0b0380e828090260b972c5380d9c0746036301d600c0c07e0b83c0e0280c0340882a0ce5500da80781231e018700fc17078160701d0501204c1726a01e048c78061c03f05c1e0581c074140481305c903060383f05c1e0581c0741204c162c58348a7018d80dc047c0b03a0a826,0x83c0b0380e8240982b554836a41d600e7006f0037101f82e0e03c0b0340a8230a42f94b388a09ea906d483ac01ce00de006e203f05c1c07816068150461485f41e2ac173c0ba7058d82fc97278962749524c9da5f15e2ac07012340c180e0fc17078160701d04813058a0246818301c1f82e0f02c0e03a09,0x9c0746036301d600e80460603b0781c050180681944415069103060383f05c1e0581c0741204c162e60c6118f00c3807b0ac3e0b83c0b0380e828090260ba1d830110b7d380d9c0746036301d8c0c0c07c0e0280c0340882a0cd5380d9c0746036301d8c0c0c07c0e0280c0340882a0cd1b02060c0707e0b,0x364a9264ed2f8af154036a01e048d03060383f05c1e0581c0741204c1726a01e048d03060383f05c1e0581c0741204c1721f018780fc17078160701d0501204c162c58448aa01b500c78061c03f05c1e0581c074140481305d103060383f05c1e0581c0741204c16201c1f82e0f02c0e03a090260b15380d,0x48c7c061e03f05c1e0581c0741404813058a02463e030f01f82e0f02c0e03a0a0240982c4818301c1f82e0f02c0e03a090260b972c5520da90758039c01be00dc407e0b8380f02c0d02a08c290be6549b54836a41d600e7006f8037101f82e0e03c0b0340a8230a42fa0f1560b6b05cf82c6c17e4f12c4e9,0x741404813058b9831846818301c1ec2b0f82e0f02c0e03a090260ba5388d9c4746236311d8c0ce0460623e070140601a0441506699c4746236311d8c0ce0460623e070140601a044150668d807c061e03f05c1e0581c0741204c15aa701b380e8c06c603a8018180fc170781c050180681105419cab01c0,0xb83c0b0380e8280902608a2a8ad1b05380c6c07a0a8260a55500da806818301c1f82e0f02c0e03a090260ba0f80c3c07e0b83c0b0380e828090260b10780fc17078160701d0501204c162a90f0110ed21e0221ea47c0443b48f80887ac01d008ec1e070140601a065110541486907c061e03f05c1e0581c,0xc1e0581c07414048130411445d281f05c1e0581c074140481304114458ad8138078c23a07c17078160701d0501204c10451174a2789627a96a6499a5192a48962a5940b00ecb281601e86402c03b0c805807b1819c08fc1e070140601a044150461a4a07c17078160701d0501204c10451172e60ac61d03e,0xa22e940f82e0f02c0e03a0a02409822cab2b88e140f82e0f02c0e03a0a024098208a22c5e0b83c0b0380e82809026082288b1654aa952ae44aa912ad600e804760f0380a0300d0328882a0a435940f82e0f02c0e03a0a024098208a22c540f82e0f02c0e03a0a024098308822b5cc154036a01e048e81f05,0x5500da80740f82e0f02c0e03a0a024098208] = true := by decide +kernel
def p1_4 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,12),(8,14),(10,1)], x1 ++ [(8,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_4 : verifyLeaf 22 12 p1_4 [0xd600cd40740e03a0a02408a2a8b172c1ac5328d994758039c01b880ec1e0581c06818454148609994758039c01b880ec1e0581c0681845414860ab00738033011b880fc1e0581a0621504617a9c019808dc407e0f02c0d0310a8230bd3380c6c06e023d0541705116ad5067018d80dc587a0e22a0b82a8a5,0x90208a22b5cb1e44ab912bcc4ab312b58035a019a80f024740e03a0a024082288ba62c3912bcc4ab312b3403ac01c700cd4078a23a0701d050120411445d2ac16d60b4b05e92a4f1344c92c4b9244ad7912ae44af312acc4ad600cd40740e03a0a024082288ba54a601607694c02c0f49500581d92a00b03,0x517460a69d68ccbca529ce7817a0786701a600c6c06e023e0741505c1444516a4c018d80dc047c0e82a0b82888a2d48d8b69c5dd2ac952a5e44ab912bcc4ab312b58033501d0380e828090208a22b9e40ab902bcc0ab302b58033501d0380e828090308822c9e44ab912bcc4ab312b58033501d0380e8280,0xf695a749c05497251982680b011d600e700660237101f82e0f02c0d0310a82f558039c019808dc407e0b83c0b0340c42a0bd4d48d1b469aa369d18cc8fd174791647b19467150671a64bc0153cc97804153d9c463623d991ccc8f71e4591a4751545d182325e01054f67118d88f66473323dc79164691d45,0x67118d88dc407b8ae3c8b2348ea380aa2e8a8308cc83ac11ce08dc447f0bc368f22c8e2348c02a8a6358ce0b1b05b80a] = true := by decide +kernel
def p1_5 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,12),(8,14),(10,9)], x1 ++ [(8,11),(10,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_5 : verifyLeaf 22 15 p1_5 [0xa430630158039c018980dc4060603f85e1e87c1e0581c0681505218c68067118d88dc007a0a83a8ce2a8d22e8a0210c90d88dc007a0a83a8ce2a8d22e8a0210c92362da7179ca7374ab254bd13c3380c6c06e023e074150581705110c5a86c06e023e074150581705110c5a99c0636037051e82a0b8288a9,0x96968d8b69c5f72dce9374ab254a930430158039c01b880fc170701e0581a0541485ea7006e203f05c1c078160681505217aac01ce00c4c06e2030301fc2f0f43e0f02c0e0340a8290c25600e7006260371018180fe1787a1f078160701a054148632b00738031301b880c0c07f0bc3d0f83c0b0380d02a0,0xb880fa1687c1e0581c06815052183180ac01ce00dc407d0b43e0f02c0e0340c22a09a290c63382c6c16e02bfa5e9e2749525c946609a03800758039c01b880fa1687c1e0581c068184541945218c67058d82dc157d0b43c4e92a4b928cc12c06120eb00738035a51b880fa1687c1e0581c06813454148632,0x90c63382c6c16e0abe85a1d2549725198c58846c5b4e2fb96e749ba5592a5498c188ac01ce00dc407d0b43e0f02c0e0340a8290c14e00dc407d0b43e0f02c0e0340a8290c14d388480795316c006e003f05c1d07816070180501904c110692b00738037101f42d0f83c0b0380d0304a8264a431558039c01,0xac01ce00dc407d0b43e0f02c0e0340a82] = true := by decide +kernel
def p1_6 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,12),(8,14),(10,13)], x1 ++ [(8,11),(10,1),(10,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_6 : verifyLeaf 22 12 p1_6 [0x7c0d0380a02608a2a8b172c1ac5388d9c473a03ac01ce00cd006e203e0581a0671505a17a6711ce80eb00738033401b880f81606819c541685e89a2b00738037101d8380f02c0d0308a8328a430538037101d8380f02c0d0308a8328a4304ce031b01b828f41505c1445499c063603c061e82a0b8308a5,0x410fcc4ab312ab40374019a00f0247c0d0380a026082288ba62c342682087e625598959a01c700dd0066803c511f0340e028098208a22e93a0b4d05e92a4f92e4d1324b1264912b5509a0821da1341043f312acc4aba00cd007c0d0380a026082288ba523a01607647402c0f50c80581da1900b03ba00cd,0xe203e85a1b078160701a061150651486699c0636037011f03a0a82e0a22d5509a08c1da1341183f312acc4aba00cd007c0d0380a026082288ae542680287684d0050fcc0ab302ae8033401f0340e028098308822c9509a08c1da1341183f312acc4aba00cd007c0d0380a026082288ad72c542682087684d,0x1a44aa912ba54aa952be0f0340e03a0a024098208a22b9a44aa912ba54aa952be0f0340e03a0a024098208a22b98b1a44aa912ba54aa952b1c03c511f83c0d0380e82809026082288ba1ac5600e7006e203e85a1b078160701a0611506514866a7006] = true := by decide +kernel
def p1_7 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,12),(8,14)], x1 ++ [(8,11),(10,1),(10,9),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_7 : verifyLeaf 22 17 p1_7 [0x7c8f62d8ca338ac338a2a620135e54c401135ece231b11ecc8e6647b8d23c8b23a8aa2e8c915310044d7b388c6c47b3239991ee348f22c8ea2a8ba32534eb4665e539ca73c0c50442362da717c0b0374ab254b53380c6c06e2cbd0541705594a26867018d80dc147a0a82e0a22a436037051e82a0b8288a9,0xa0a82e0a22d52d0ce231b11b880f715c691e4591d4551c05d150651990758239c11b888ed1f85e1c479164691805514c6b19c16360b7055ed2b4e92a4e02e4a3324b216803ac01ce00cd006e203f45d1e0581a06315062ab00738033401b880fd174781606818c5418aad11b688e6a468da34d11b4e8c664,0xf43e0e03c0b0340a8290c25600e7006a60371018180fe1787a1f0701e0581a0541485ec1e2b00738035301b880c0c07f0bc3d0f8380f02c0d02a0a4308af0ce231b11b800f4150751a45519c5d140461921b11b800f4150751a45519c5d1404619246c5b4e2f394e6e9564a98a18867018d80dc047c0b03,0x789d2549725197a578c241d600e700634a37101f42d0f8380f02c0d0268a8290c250d2d1b16d38bee5b9d26e9564a9525e89e2b00738037101f82e0f02c0e0340a8290c54e00dc407e0b83c0b0380d02a0a431558039c01a980dc4060603f85e1e87c1c078160681505217cac01ce00d4c06e2030301fc2f,0x300a0260c8220d25600e7006e203e85a1f0701e0581a0609504c94860ab00738037101f42d0f8380f02c0d02a0a42f60f1c803ac01ce00dc407d0b43e0e03c0b0340c22a0ca290c23382c6c16e02be85a1e2749525c9465e99e2b00738037101f42d0f8380f02c0d0308a8268a4308ce0b1b05b82afe97a,0xa22d436037011f02c0e82a0b8288b55600e7006e203e85a1f0701e0581a0541486119c16360b7055fd2f4f13a4a92e4a3308b008d8b69c5f72dce9374ab254a930850158039c01b880fa1687c1c078160681505217a9c01b880fa1687c1c078160681505217a9a710900f2a62d800dc007e0b83a0f02c0e,0x260ad0f00c3807e0b83c0b0380e828090260b97305380d9c0746036301d600c0c07e0b83c0e0280c0340882a0ce4d00d680781231e018700fc17078160701d0501204c1725a01e048c78061c03f05c1e0581c074140481305c903060383f05c1e0581c0741204c15ab6034867018d80dc047c0b03a0a82e,0x83c0b0380e8240982c534835a41d600e7006f0037101f82e0e03c0b0340a8230a42f94d388a09e6906b483ac01ce00de006e203f05c1c07816068150461485f41e2ac173c0b67058d82ec93278962749525c9da5f15e2ac07014340c180e0fc17078160701d04813056a0286818301c1f82e0f02c0e03a09,0x9c0746036301d600e80460603b0781c050180681944415069103060383f05c1e0581c0741204c15ae58c5118f00c3807f0bc3e0b83c0b0380e828090260ba1d630110c7d380d9c0746036301d8a0c0c07c0e0280c0340882a0cd5380d9c0746036301d8a0c0c07c0e0280c0340882a0cd1ac2060c0707e0b,0x2a4f92e4ed2f8af134035a01e048d03060383f05c1e0581c0741204c1725a01e048d03060383f05c1e0581c0741204c1721f018780fc17078160701d0501204c15ab604489a01ad00c78061c03f05c1e0581c074140481305d103060383f05c1e0581c0741204c15a01c1f82e0f02c0e03a090260ad5380d,0x50c7c061e03f05c1e0581c0741404813056a02863e030f01f82e0f02c0e03a0a0240982b4818301c1f82e0f02c0e03a090260b97305520da90758039c01be00dc407e0b8380f02c0d02a08c290be6549b54836a41d600e7006f8037101f82e0e03c0b0340a8230a42fa0f1560b6b05cf82c6c1764f12c4e9,0x741404813056b9631446818301c1fc2f0f82e0f02c0e03a090260ba5388d9c4746236311d8a0ce0460623e070140601a0441506699c4746236311d8a0ce0460623e070140601a044150668d607c061e03f05c1e0581c0741204c162a701b380e8c06c60368018180ec130781c050180681105419cab01c0,0xb83c0b0380e8280902608a2a8b11ac3380c6c07a0a82e0a54d00d6806818301c1f82e0f02c0e03a090260ba0f80c3c07e0b83c0b0380e828090260ad0780fc17078160701d0501204c15aa90f0110ed21e0221ea47c0443b48f80887ac01d008ec1e070140601a065110541486907c061e03f05c1e0581c,0xc1e0581c07414048130411445d281f05c1e0581c074140481304114456b16238078a23a07c17078160701d0501204c10451174a2789627a96a6499a5192a4895aa5940b00ecb281601e86402c03b0c805807b1419c08fc1e070140601a044150461a4a07c17078160701d0501204c10451172e58ac51d03e,0xa22e940f82e0f02c0e03a0a02409822cab2c88e140f82e0f02c0e03a0a024098208a22b5e0b83c0b0380e82809026082288ad654aa952ae44aa912ad600e804760f0380a0300d0328882a0a434940f82e0f02c0e03a0a024098308822c540f82e0f02c0e03a0a024098208a22b5cb134035a01e048e81f05,0x4d00d680740f82e0f02c0e03a0a024098208] = true := by decide +kernel
def p1_8 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,14),(8,15),(10,1)], x1 ++ [(8,11),(8,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_8 : verifyLeaf 22 14 p1_8 [0x48d3293214ca36651d600db00738037101d83c0b0380d0308a8290c53328eb006d8039c01b880ec1e0581c0681845414862ab006d8039c019808dc407e0f02c0d0310a8230c13600e700660237101f83c0b0340c42a08c3054e036701ce20dc047a0a8350a22d5aa14e036701ce20dc587a0a8388d42a8a5,0xfc170709c05011254950652b02c0183b60580307702c0260fe22ab88ab7312d600cd40740e03a0a0240a2208ae9c86485600eb016d80bb005d800fc170709c05011254950652980b0093b30160127a702c024f58033501f92e4e03a09030481224ae9c85c85582dac17580b6c05ce02dc417e4f12c4d12a,0x82e0e1380892a4a8329501600c1da02c0183ce0580307602c0260fe22ab88ab7312d600cd40740e03a0a0240a2208ba9c87c85600ec01760037001f82e0e1380892a4a8329501600a1da02c0143ce0580287602c0250fe22ab88ab7312d600cd40740e03a0a0240a2208be9c87485600eb016d80bb005d80,0x82699300054f326001054fa711b388e7147b3239991ee3c8b2348ea2a8d631958036c01e5294e73c0b03041014e036701a600e7106e023e0741506a1444516a6701a600e7106e023e0741506a1444516aa715b38ae7107acab350a95600f010760037001f82e0f0380a02208c2a0ca5600ec01760037001f,0x5388d9c4738a37101ee2b8f22c8d23a8aa380d62a0c65808eb006d8039c019808dc407e0b83c0b0340c42a0c15600db00738033011b880fc1707816068188541] = true := by decide +kernel
def p1_9 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,14),(8,15),(10,9)], x1 ++ [(8,11),(8,12),(10,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_9 : verifyLeaf 22 12 p1_9 [0x82e7116e02bf65d9fa749526a946631a229c46ce239c51b800f415075154671a46b1404219a6711ce28dc007a0a83a8aa338d2358a0210cd538ad9c573803ce539d6559a0608a029c06ce039c41b808f81d0541606a1444316a6701ce20dc047c0e82a0b0350a2218b55380d9c0738837051e82a0d4288a9,0x758036c01ce00dc407d0b43e0f02c0e0340c22a0ca290ca2c46120eb006d8039c01ad28dc407d0b43e0f02c0e03409a2a0a432831158036c01ce00dc407e0b8380f02c0d02a0a4304d8039c01b880fc170701e0581a05414860ab006d8039c018980dc4060603f85e1e87c1e0581c0681505218ca705b3,0x2b006d8039c01b880fa1687c1e0581c0681505218cac01b600e7006e203e85a1f078160701a0609504c948652b006d8039c01b880fa1687c1e0581c0681505218b288ac01b600e7006e203e85a1f078160701a0611504d148651a238] = true := by decide +kernel
def p1_10 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,9),(6,13),(8,14),(8,15)], x1 ++ [(8,11),(8,12),(10,1),(10,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_10 : verifyLeaf 22 17 p1_10 [0x4e236711ce80eb006d8039c019a00dc407c0b0340ce2a0b4304ce239d01d600db00738033401b880f81606819c541686089a2b006d8039c01b880ec1c07816068184541945218a6c01ce00dc40760e03c0b0340c22a0ca290c55380d9c0738837051e82a0d4288a95380d9c073883c061e82a0d4308a56a8,0xb4284e0304a0224a9220ca52680130764d00260eb509a081dc6940983ea42aa90aba00cd007c0d0380a0260e2208ae9c86484d20eb016d80bb001f42d0a1380c1280892a4883294e34a049f5d1d57474d007c4b1340e02809830481264ae9c85c8534ad9a57580b6c05ce02dc41764f12c4d12a4a5329521,0x4194a4d00260ec9a004c1d6a134103d388a030767114060f38d280c1d745574019a00f81a0701404c1c441175390f909a41d800dc007d0b4284e0304892a48832949a004a1d93400943ad4268207a7114050ece2280a1e71a50143ae8aae8033401f0340e028098388822fa721d213483ac05b602ec007d0,0xcab350b55380d9c0738837165e82a0d42aca51345380d9c0738837051e82a0d4288a93380e7106e0a3d0541a851152ac01b600e7006e203e85a1b078160701a061150651486929c06ce039c41b808f81d0541a85116a9a41d800dc007d0b42c0e0300a03a0c8220ca4d20ec006e003e85a14270182449524,0xaa5a29c46ce239c51b880f715c691e4591d4551c06b150672d00758036c01ce00cd006e203f45d1e0581a06315064ab006d8039c019a00dc407e8ba3c0b0340c62a0c928a99004d795320044d7d388d9c4738a3d991ccc8f71a479164751546b19cac01b600f29ce539e058192090a715b38ae7107c0b03a,0x414864ab006d8039c01a980dc4060603f85e1e87c1c0781606815052184a705b382e7116e0abf65d9fa749526a9466116029c46ce239c51b800f4150751546919c6b1404619a6711ce28dc007a0a83a8aa348ce358a0230cd538ad9c573803ce539d6559a06486429c06ce039c41b808f8160741506a1445,0x6815052183180e401d600db00738037101f42d0f8380f02c0d0308a8328a4318d0158036c01ce00dc407d0b43e0e03c0b0340c22a09a290c62c06120eb006d8039c018d28dc407d0b43e0e03c0b03409a2a0a431850158036c01ce00dc407e0b83c0b0380d02a0a4324d8039c01b880fc17078160701a05,0x3c0b0340a8230a43193c0ba705b382e7117c4b13a4a9354ed304b006914e036701ce20dc047c0b03a0a8350a22d4ce039c41b808f8160741506a1445aab006d8039c01b880fa1687c1c0781606815052184ac01b600e7006e203e85a1f0701e0581a0609504c948632b006d8039c01b880fa1687c1c07816,0xf82e0e03c0b0340a8230a430558036c01ce00ce006e203e86a1f05c1e0581c068150561486529c16ce0b8e05ce22fe9ba78962749526a9da651a42b006d8039c01bc00dc407e0b8380f02c0d02a08c290c55600db00738037801b880fc170701e0581a05411852183180ac01b600e7006f0037101f82e0e0,0xdb00738037c01b880fc170701e0581a05411852183180ac01b600e7006f8037101f82e0e03c0b0340a8230a43193e0ba705b382e7117c4b13a4a9354ed304b0089158036c01ce00de006e203f05c1c0781606815046148632b006d8039c01bc00dc407e0b8380f02c0d02a08c290c13600e7006f0037101,0x815046148632b006d8039c01be00dc407e0b8380f02c0d02a08c290c13600e7006f8037101f82e0e03c0b0340a8230a430558036c01ce00cf006e203e86a1f05c1e0581c068150561486529c16ce0b8f05ce22fe9ba78962749526a9da651a42b006d8039c01be00dc407e0b8380f02c0d02a08c290c5560,0xb0aa29c16ce0b9c45b82af8962749526a946689682b40082553cc9a002553eb006d8039c01b880ec1f05c1c0781606815046148611a64d0012be9c16ce0b9c45b82af69e2589d2549aa51984580ac01b600f294a7394e781606882829c06ce039c41e82a0d429558036c01ce00df006e203f05c1c0781606,0x54531acac11b608ec016e00bd2549e4591e270942449ad2a8a665b332e9c56ce2b9c11e729ceb2acd23583514e0b6705ce22dc057c4b13a4a9354a3344d4158236c11ce08dc447e8ba388f22c8d22a8a635958236c11d802dc017a4a93c4f22c8e12848935a1514ccb6665d38ad9c573823ce539d6559a46,0xac01b600e7006e203f05c1f45d1e0581a0541a4ac11b608e7046e223f45d1e4591c4691] = true := by decide +kernel
def p1_11 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,11),(8,14),(9,1)], x1 ++ [(6,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_11 : verifyLeaf 22 12 p1_11 [0xd600cd407c0e0280a82c08a2a8ad7301b05528da94758039c01b880fc1e0581406818454148609a94758039c01b880fc1e058140681845414860ab00738033011b880fc1e0581a0621504617a9c019808dc407e0f02c0d0310a8230bd5380c6c06e023d0541305116ad48a7018d80dc547a0e22a0982a8a9,0xb0308822b5cc1e44ab912bcc4ab312b58036a019a80f0247c0e0280a82c082288ba5b03912bcc4ab312b5403ac01a700cd4078c23e07014054160411445d2ac16d60b4b05f92e4f1344d92c4a9244b17912ae44af312acc4ad600cd407c0e0280a82c082288ba54c601607698c02c0f49300581d92600b03,0x513460a59d70ccbda569ce5817a078a701c600c6c06e023a0741504c1444516a8c018d80dc04740e82a0982888a2d50d8b59c5cd2ac95295e44ab912bcc4ab312b58033501f0380a02a0b0208a22c9e44ab912bcc4ab312b58033501f0380a02a0b0208a22c9e40ab902bcc0ab302b58033501f0380a02a0,0xfe97a749c05493251982680b011d600e700660237101f82e0f02c0d0310a82f558039c019808dc407e0b83c0b0340c42a0bd4b48e1b471aa359d18cc8f5154791646b1b467150671a653c014bcca780414be9c463623da91cd48f71e4591a4751544d182329e01052fa7118d88f6a473523dc79164691d45,0xa7118d88dc407b8ae3c8b2348ea380aa268a8308d483ac11ce08dc447f0bc3e8f22c8a2348c02a8a63594e0b1b05b80a] = true := by decide +kernel
def p1_12 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,11),(8,14),(9,10)], x1 ++ [(6,9),(9,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_12 : verifyLeaf 22 15 p1_12 [0xa430630158039c018980dc4060603f85e1e86c1e058140681505218c680a7118d88dc007a0a83a8de2a8f2268a0210c90d88dc007a0a83a8de2a8f2268a0210c94362d6717bcaf334ab254bd13c5380c6c06e023a074150481305110c5a86c06e023a074150481305110c5aa9c0636037061e82a098288a5,0x95970d8b59c5f72dce9334ab254a930430158039c01b880fc170701e0581a0541485ea7006e203f05c1c078160681505217aac01ce00c4c06e2030301fc2f0f4360f02c0a0340a8290c25600e7006260371018180fe1787a1b078160501a054148632b00738031301b880c0c07f0bc3d0d83c0b0280d02a0,0x407d0b4360f02c0a0340a8290c18c05600e7006e203e85a1b078160501a0611504d1486329c16360b7015ed2b4d13a4a9264a3304d01c003ac01ce00dc4068ca3e85a1b078160501a0611505218ca7058d82f0557d0b43c4e92a49932cc12c06120eb00738035651b880fa1686c1e0581406813454148632,0x6329c16360bc155f42d0e92a49932cc62c44362d6717dcb73a4cd2ac952a4c60c45600e7006e203e85a1b078160501a05414860a7006e203e85a1b078160501a05414860a59c42403ca98b60037001f82e0e83c0b0380c0280c82608834958039c01b880fa1686c1e05814068182541325218aac01ce00dc,0x5600e7006e203e85a1b078160501a054148] = true := by decide +kernel
def p1_13 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,11),(8,14),(9,13)], x1 ++ [(6,9),(9,1),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_13 : verifyLeaf 22 12 p1_13 [0x7c0d0380a02608a2a8ad7301b05388d9c473a03ac01ce00cd006e203e0581a0671505a1826711ce80eb00738033401b880f81606819c541686089a2b00738037101d8380f02c0d0308a8328a42f538037101d8380f02c0d0308a8328a42f54e031b01e028f41504c18454a9c0636037061e82a098288a5,0x410fcc4ab312ad40374019a00f0247c0d0380a026082288ba5b0322682087e62559895aa01a700dd0066803c611f0340e028098208a22e93a0b4d05f92e4e92a4d1364b1224912c5489a0821d91341043f312acc4aba00cd007c0d0380a026082288ba543a01607687402c0f48c80581d91900b03ba00cd,0xe203e85a1f078160501a0611506514866a9c0636037011d03a0a8260a22d5489a08a1d91341143f312acc4aba00cd007c0d0380a026082288b2522682287644d0450fcc4ab312ae8033401f0340e028098208a22c9489a00c1d91340183f302acc0aba00cd007c0d0380a0260c2208ad730522682087644d,0x1a44aa912bad4aab52be0f0340e0280a82c098208a22c9a44aa912bad4aab52be0f0340e0280a82c098208a22c96c1a44aa912bad4aab52a9c03c611f83c0d0380a02a0b026082288ba1b05600e7006e203e85a1f078160501a0611506514866a7006] = true := by decide +kernel
def p1_14 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,11),(8,14)], x1 ++ [(6,9),(9,1),(9,10),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_14 : verifyLeaf 22 17 p1_14 [0x7c8d6258da338ac33892aa20135e554401135f4e231b11ecc8e6647f8f2348923a8aa268c915510044d7d388c6c47b3239991fe3c8d2248ea2a89a3252ceb8665ed39ca72c0c50444362d67174090334ab254b55380c6c06e2cbd05413055952268a7018d80dc187a0a8260a229436037061e82a098288a5,0x98288b55345388c6c46e203fc5f1e4691247515450134541946641d608e7046e2231191da3709c388f22c8d2300aa3594e0b1b05b032dc197b4ad3a4a928099324b216803ac01ce00cd006e203b44d1e0581a06315062ab00738033401b880ed134781606818c5418aad11b688e5a470da34d11ace8c664,0xf8380f02c0d02a0a430958039c01a980dc4060603f85e1e87c1c078160681505217b078ac01ce00d4c06e2030301fc2f0f43e0e03c0b0340a8290c22bc5388c6c46e003d0541d46915467134501186486c46e003d0541d469154671345011864a1b16b38bce5399a5592a6286229c0636037011d0240e82a,0x89d2549325e95e30a0758039c018d28dc407d0b43e0e03c0b0340ba2a0a4309234b86c5ace2ff97e7c99a5592a5c97a278ac01ce00dc40760983c0b0280d02a0a431538037101d8260f02c0a0340a8290c55600e7006a60371018180fe1787a1f0701e0581a0541485f2b00738035301b880c0c07f0bc3d0,0x60c8220d25600e7006e203e85a1f0701e0581a0609504c94860ab00738037101f42d0f8380f02c0d02a0a42f60f1c803ac01ce00dc407d0b43e0e03c0b0340c22a0ca290c25382c6c16e02be85a1a2749524c9465e99e2b007380371018528fa1687c1c07816068184541486129c16360b6065b832fe97a7,0x1b808e8120741504c1445aab00738037101f42d0f8380f02c0d02a0a43094e0b1b05b032dc197f4bd3c4e92a499308b010d8b59c5ff2fcf9334ab254b930850158039c01b880fa1687c1c078160681505217a9c01b880fa1687c1c078160681505217a96710a00f2a62d800dc007e0b83a0f02c0e0300a02,0x61c03f05c1a0481c050150581305cb9629c06ce039301a980eb0060603f05c1e070140601a044150672a806d403c0918f00c3807e0b834090380a02a0b0260b93500f02463c030e01f82e0d0240e0280a82c0982e4818301c1f82e0d0240e02a0b0260b162c1a85380c6c06e023a0481d0541305116a1b0,0x541604c15aaa81b540eb00738037801b880fc170701e0581a0541185217ca59c4604f55036a81d600e7006f0037101f82e0e03c0b0340a8230a42fa0f1560b9e05d382c6c17e4b93c4b13a4a9264ed2f8af156038091a060c0707e0b834090380a82c0982c5012340c180e0fc17068120701505813058878,0x980eb00740230301d83c0e0280c0340ca220a8348818301c1f82e0d0240e02a0b0260b17306308c78061c03d8561f05c1a0481c050150581305d0ec180885be9c06ce039301a980ec6060603e070140601a04415066a9c06ce039301a980ec6060603e070140601a044150668d8103060383f05c1a0481c0,0x697c578aa01b500f0246818301c1f82e0d0240e02a0b0260b93500f0246818301c1f82e0d0240e02a0b0260b90f80c3c07e0b834090380a02a0b0260b162c2285500da8063c030e01f82e0d0240e0280a82c0982e8818301c1f82e0d0240e02a0b0260b100e0fc17068120701505813058a9c06ce039301a,0x1f82e0d0240e0280a82c0982c501231f018780fc1706812070140541604c16240c180e0fc1706812070150581305cb962aa06d503ac01ce00df006e203f05c1c07816068150461485f32a4daa81b540eb00738037c01b880fc170701e0581a0541185217d078ab05b582e7c16360bf278962749b2549327,0x982c5cc18c2340c180e0f61587c1706812070150581305d29c46ce239311a988ec60670230311f0380a0300d0220a8334ce239311a988ec60670230311f0380a0300d0220a83346c03e030f01f82e0d0240e02a0b0260ad5380d9c0726035301d400c0c07e0b83c0e0280c0340882a0ce5580e02463e030f,0xc0501505813045154568d829c063603d05413054aa806d40340c180e0fc1706812070150581305d07c061e03f05c1a0481c050150581305883c07e0b834090380a02a0b0260b1548780887690f0110f323e0221d647c0443d600e804760f0380a0300d0328882a0a43483e030f01f82e0d0240e0280a82c0,0x280a82c098208a22e9c0f82e0d0240e0280a82c098208a22c56c09c03c611f03e0b834090380a02a0b026082288ba513c4b135495364a3334b5244b1534a0580766940b00f23201601d46402c03d8c0ce047e0f0380a0300d0220a8230d2703e0b834090380a02a0b026082288b97305630f81f05c1a0481,0x1706812070140541604c1165595c470e07c1706812070140541604c10451162f05c1a0481c050150581304114458b6a555a957225548956b0074023b0781c0501806819444150521ace07c1706812070140541604c10451162e07c1706812070140541604c1844115ae60aa01b500f0247c0f82e0d0240e0,0x2a806d403e07c1706812070140541604c10451174e07c] = true := by decide +kernel
def p1_15 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,12),(8,14),(9,1)], x1 ++ [(6,9),(8,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_15 : verifyLeaf 22 12 p1_15 [0xd600cd407c0e0280a82c08a2a8b172c1ac5528da94758039c01b880fc1e0581406818454148609a94758039c01b880fc1e058140681845414860ab00738033011b880fc1e0581a0621504617a9c019808dc407e0f02c0d0310a8230bd3380c6c06e023d0541705116ad4867018d80dc547a0e22a0b82a8a9,0xb0208a22b5cb1e44ab912bcc4ab312b58035a019a80f0247c0e0280a82c082288ba62c3912bcc4ab312b3403ac01c700cd4078a23e07014054160411445d2ac16d60b4b05f92e4f1344d92c4a9244ad7912ae44af312acc4ad600cd407c0e0280a82c082288ba54c601607698c02c0f49300581d92600b03,0x517460a69d68ccbda569ce7817a0786701c600c6c06e023a0741505c1444516a8c018d80dc04740e82a0b82888a2d48d8b69c5dd2ac95295e44ab912bcc4ab312b58033501f0380a02a0b0208a22b9e40ab902bcc0ab302b58033501f0380a02a0b0308822c9e44ab912bcc4ab312b58033501f0380a02a0,0xfe97a749c05497251982680b011d600e700660237101f82e0f02c0d0310a82f558039c019808dc407e0b83c0b0340c42a0bd4d48d1b471aa369d18cc8f5154791646b1b467150671a653c014bcca780414bd9c463623da91cd48f71e4591a4751545d182329e01052f67118d88f6a473523dc79164691d45,0x67118d88dc407b8ae3c8b2348ea380aa2e8a8308d483ac11ce08dc447f0bc3e8f22c8a2348c02a8a6358ce0b1b05b80a] = true := by decide +kernel
def p1_16 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,12),(8,14),(9,10)], x1 ++ [(6,9),(8,11),(9,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_16 : verifyLeaf 22 15 p1_16 [0xa430630158039c018980dc4060603f85e1e86c1e058140681505218c68067118d88dc007a0a83a8de2a8f22e8a0210c90d88dc007a0a83a8de2a8f22e8a0210c92362da717bcaf374ab254bd13c3380c6c06e023a074150481705110c5a86c06e023a074150481705110c5a99c0636037061e82a0b8288a5,0x95968d8b69c5f72dce9374ab254a930430158039c01b880fc170701e0581a0541485ea7006e203f05c1c078160681505217aac01ce00c4c06e2030301fc2f0f4360f02c0a0340a8290c25600e7006260371018180fe1787a1b078160501a054148632b00738031301b880c0c07f0bc3d0d83c0b0280d02a0,0x407d0b4360f02c0a0340a8290c18c05600e7006e203e85a1b078160501a0611504d1486319c16360b7015ed2b4d13a4a92e4a3304d01c003ac01ce00dc4068ca3e85a1b078160501a0611505218c67058d82f0557d0b43c4e92a4b932cc12c06120eb00738035651b880fa1686c1e0581406813454148632,0x6319c16360bc155f42d0e92a4b932cc62c42362da717dcb73a4dd2ac952a4c60c45600e7006e203e85a1b078160501a05414860a7006e203e85a1b078160501a05414860a69c42403ca98b60037001f82e0e83c0b0380c0280c82608834958039c01b880fa1686c1e05814068182541325218aac01ce00dc,0x5600e7006e203e85a1b078160501a054148] = true := by decide +kernel
def p1_17 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,12),(8,14),(9,13)], x1 ++ [(6,9),(8,11),(9,1),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_17 : verifyLeaf 22 12 p1_17 [0x7c0d0380a02608a2a8b172c1ac5388d9c473a03ac01ce00cd006e203e0581a0671505a1826711ce80eb00738033401b880f81606819c541686089a2b00738037101d8380f02c0d0308a8328a42f538037101d8380f02c0d0308a8328a42f4ce031b01e028f41505c1845499c0636037061e82a0b8288a5,0x410fcc4ab312ab40374019a00f0247c0d0380a026082288ba62c322682087e625598959a01c700dd0066803c511f0340e028098208a22e93a0b4d05f92e4e92a4d1364b1224912b5489a0821d91341043f312acc4aba00cd007c0d0380a026082288ba543a01607687402c0f48c80581d91900b03ba00cd,0xe203e85a1f078160501a061150651486699c0636037011d03a0a82e0a22d5489a08c1d91341183f312acc4aba00cd007c0d0380a026082288ae522680287644d0050fcc0ab302ae8033401f0340e028098308822c9489a08c1d91341183f312acc4aba00cd007c0d0380a026082288ad72c522682087644d,0x1a44aa912bad4aab52be0f0340e0280a82c098208a22b9a44aa912bad4aab52be0f0340e0280a82c098208a22b98b1a44aa912bad4aab52b1c03c511f83c0d0380a02a0b026082288ba1ac5600e7006e203e85a1f078160501a0611506514866a7006] = true := by decide +kernel
def p1_18 : AtlasEntry := (15, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,12),(8,14)], x1 ++ [(6,9),(8,11),(9,1),(9,10),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_18 : verifyLeaf 22 17 p1_18 [0x7c8d6258da338ac33892aa20135e554401135ece231b11ecc8e6647f8f2348923a8aa2e8c915510044d7b388c6c47b3239991fe3c8d2248ea2a8ba32534eb4665ed39ca73c0c50442362da7174090374ab254b53380c6c06e2cbd0541705595226867018d80dc187a0a82e0a229436037061e82a0b8288a5,0xb8288b55343388c6c46e203fc5f1e4691247515450174541946641d608e7046e2231191da3709c388f22c8d2300aa358ce0b1b05b032dc197b4ad3a4a9280b9324b216803ac01ce00cd006e203b44d1e0581a06315062ab00738033401b880ed134781606818c5418aad11b688e6a468da34d11b4e8c664,0xf8380f02c0d02a0a430958039c01a980dc4060603f85e1e87c1c078160681505217b078ac01ce00d4c06e2030301fc2f0f43e0e03c0b0340a8290c22bc3388c6c46e003d0541d46915467174501186486c46e003d0541d46915467174501186491b16d38bce539ba5592a6286219c0636037011d0240e82a,0x89d2549725e95e30a0758039c018d28dc407d0b43e0e03c0b0340ba2a0a4309234b46c5b4e2ff97e7c9ba5592a5c97a278ac01ce00dc40760983c0b0280d02a0a431538037101d8260f02c0a0340a8290c55600e7006a60371018180fe1787a1f0701e0581a0541485f2b00738035301b880c0c07f0bc3d0,0x60c8220d25600e7006e203e85a1f0701e0581a0609504c94860ab00738037101f42d0f8380f02c0d02a0a42f60f1c803ac01ce00dc407d0b43e0e03c0b0340c22a0ca290c23382c6c16e02be85a1a2749525c9465e99e2b007380371018528fa1687c1c07816068184541486119c16360b6065b832fe97a7,0x1b808e8120741505c1445aab00738037101f42d0f8380f02c0d02a0a4308ce0b1b05b032dc197f4bd3c4e92a4b9308b008d8b69c5ff2fcf9374ab254b930850158039c01b880fa1687c1c078160681505217a9c01b880fa1687c1c078160681505217a9a710a00f2a62d800dc007e0b83a0f02c0e0300a02,0x61c03f05c1a0481c050150581305cb9829c06ce039301a980eb0060603f05c1e070140601a0441506726806b403c0918f00c3807e0b834090380a02a0b0260b92d00f02463c030e01f82e0d0240e0280a82c0982e4818301c1f82e0d0240e02a0b0260ad5b01a83380c6c06e023a0481d0541705116a1b0,0x541604c1629a81ad40eb00738037801b880fc170701e0581a0541185217ca69c4604f35035a81d600e7006f0037101f82e0e03c0b0340a8230a42fa0f1560b9e05b382c6c1764993c4b13a4a92e4ed2f8af1560380a1a060c0707e0b834090380a82c0982b5014340c180e0fc17068120701505813056878,0x980eb00740230301d83c0e0280c0340ca220a8348818301c1f82e0d0240e02a0b0260ad72c6288c78061c03f85e1f05c1a0481c050150581305d0eb1808863e9c06ce039301a980ec5060603e070140601a04415066a9c06ce039301a980ec5060603e070140601a044150668d6103060383f05c1a0481c0,0x697c5789a01ad00f0246818301c1f82e0d0240e02a0b0260b92d00f0246818301c1f82e0d0240e02a0b0260b90f80c3c07e0b834090380a02a0b0260ad5b02284d00d68063c030e01f82e0d0240e0280a82c0982e8818301c1f82e0d0240e02a0b0260ad00e0fc17068120701505813056a9c06ce039301a,0x1f82e0d0240e0280a82c0982b501431f018780fc1706812070140541604c15a40c180e0fc1706812070150581305cb982aa06d503ac01ce00df006e203f05c1c07816068150461485f32a4daa81b540eb00738037c01b880fc170701e0581a0541185217d078ab05b582e7c16360bb278962749527c9727,0x982b5cb18a2340c180e0fe1787c1706812070150581305d29c46ce239311a988ec50670230311f0380a0300d0220a8334ce239311a988ec50670230311f0380a0300d0220a83346b03e030f01f82e0d0240e02a0b0260b15380d9c0726035301b400c0c0760983c0e0280c0340882a0ce5580e02863e030f,0xc0501505813045154588d619c063603d05417054a6806b40340c180e0fc1706812070150581305d07c061e03f05c1a0481c050150581305683c07e0b834090380a02a0b0260ad548780887690f0110f323e0221d647c0443d600e804760f0380a0300d0328882a0a43483e030f01f82e0d0240e0280a82c0,0x280a82c098208a22e9c0f82e0d0240e0280a82c098208a22b58b11c03c511f03e0b834090380a02a0b026082288ba513c4b135495364a3334b5244ad534a0580766940b00f23201601d46402c03d8a0ce047e0f0380a0300d0220a8230d2703e0b834090380a02a0b026082288b972c5628f81f05c1a0481,0x1706812070140541604c11655964470e07c1706812070140541604c1045115af05c1a0481c050150581304114456b6a555a957225548956b0074023b0781c0501806819444150521a4e07c1706812070140541604c18441162e07c1706812070140541604c1045115ae589a01ad00f0247c0f82e0d0240e0,0x26806b403e07c1706812070140541604c10451174e07c] = true := by decide +kernel
def p1_19 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,14),(8,15),(9,1)], x1 ++ [(6,9),(8,11),(8,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_19 : verifyLeaf 22 14 p1_19 [0x48d32952154a36a51d600db00738037101f83c0b0280d0308a8290c53528eb006d8039c01b880fc1e058140681845414862ab006d8039c019808dc407e0f02c0d0310a8230c13600e700660237101f83c0b0340c42a08c3054e036701ce20dc047a0a8350a22d5a914e036701ce20dc547a0a8388d42a8a9,0xfc170509c05011254950652b02c0183b60580307702c0260fe22ab88ab7312d600cd407c0e0280a82c0a2208ae9c86485600eb016d80bb005d800fc170509c05011254950652980b0093b30160127a702c024f58033501f92e4e02a0b030481224ae9c85c85582dac17580b6c05ce02dc417e4f12c4d12a,0x82e0a1380892a4a8329501600c1da02c0183ce0580307602c0260fe22ab88ab7312d600cd407c0e0280a82c0a2208ba9c87c85600ec01760037001f82e0a1380892a4a8329501600a1da02c0143ce0580287602c0250fe22ab88ab7312d600cd407c0e0280a82c0a2208be9c87485600eb016d80bb005d80,0x82699500052f32a001052fa711b388e7147b5239a91ee3c8b2348ea2a8d631958036c01ed2b4e73c0b03041014e036701c600e7106e023a0741506a1444516a6701c600e7106e023a0741506a1444516aa715b38ae7107acab350a55600f010760037001f82e0f0380a02208c2a0ca5600ec01760037001f,0x5388d9c4738a37101ee2b8f22c8d23a8aa380d62a0c65808eb006d8039c019808dc407e0b83c0b0340c42a0c15600db00738033011b880fc1707816068188541] = true := by decide +kernel
def p1_20 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,14),(8,15),(9,10)], x1 ++ [(6,9),(8,11),(8,12),(9,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_20 : verifyLeaf 22 12 p1_20 [0x82e7116e02bf65d9da749526a946631a229c46ce239c51b800f4150751546f1e46b1404219a6711ce28dc007a0a83a8aa378f2358a0210cd538ad9c573803de579d6559a0608a029c06ce039c41b808e81d0541206a1444316a6701ce20dc04740e82a090350a2218b55380d9c0738837061e82a0d4288a5,0x3ac01b600e7006e2034651f42d0d83c0b0280d0308a8290ca2c46120eb006d8039c01ab28dc407d0b4360f02c0a03409a2a0a432831158036c01ce00dc407e0b8380f02c0d02a0a4304d8039c01b880fc170701e0581a05414860ab006d8039c018980dc4060603f85e1e86c1e058140681505218ca705b3,0x158036c01ce00dc407d0b4360f02c0a0340a8290c65600db00738037101f42d0d83c0b0280d0304a8264a432958036c01ce00dc407d0b4360f02c0a0340a8290c59445600db00738037101f42d0d83c0b0280d0308a8268a4328d11c00] = true := by decide +kernel
def p1_21 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,10),(6,13),(8,14),(8,15)], x1 ++ [(6,9),(8,11),(8,12),(9,1),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_21 : verifyLeaf 22 17 p1_21 [0x4e236711ce80eb006d8039c019a00dc407c0b0340ce2a0b4314ce239d01d600db00738033401b880f81606819c541686289a2b006d8039c01b880ec1c0781606818454194521826c01ce00dc40760e03c0b0340c22a0ca290c15380d9c073883c051e82a0d4308a95380d9c0738837061e82a0d4288a56a4,0xb4384e0304a0224a9220ca52680130764d00260eb489a081dc6980983ea42aa90aba00cd007c0d0380a0260e2208ae9c86484d20eb016d80bb001f42d0e1380c1280892a4883294e34c049f5d1d57474d007c4b13c0e02809830481264ae9c85c8534ad9a57580b6c05ce02dc41764f12c4d12a4a5329321,0x4194a4d00260ec9a004c1d69134103d388c030767118060f38d300c1d745574019a00f81a0701404c1c441175390f909a41d800dc007d0b4384e0304892a48832949a004a1d93400943ad2268207a7118050ece2300a1e71a60143ae8aae8033401f0340e028098388822fa721d213483ac05b602ec007d0,0xcab350b55380d9c0738837165e82a0d42aca91345380d9c0738837061e82a0d4288a53380e7106e0c3d0541a85114aac01b600e7006e203e85a1f078160501a061150651486929c06ce039c41b808e81d0541a85116a9a41d800dc007d0b42c0e0300a03a0c8220ca4d20ec006e003e85a1c270182449524,0xaa9a29c46ce239c51b880ff17c791a4491d4551406b150672d00758036c01ce00cd006e203b44d1e0581a06315064ab006d8039c019a00dc407689a3c0b0340c62a0c924aa9004d795520044d7d388d9c4738a3d991ccc8ff1e469124751546b19cac01b600f69ce539e058192090a715b38ae710740903a,0x95600db00738035301b880c0c07f0bc3d0f8380f02c0d02a0a430954cb6a65d382d9c17388b6065b832fe9d2549aa6116029c46ce239c51b800f4150751546919c6b1404619a6711ce28dc007a0a83a8aa348ce358a0230cd538ad9c573803ce539d6559a06486429c06ce039c41b808e8120741506a1445,0x2183180e401d600db00738037101f42d0f8380f02c0d0308a8328a4318d0158036c01ce00dc40614a3e85a1f0701e0581a0611505218c580c281d600db00738031a51b880fa1687c1c0781606817454148630a02b006d8039c01b880ec13078160501a054148649b00738037101d8260f02c0a0340a8290c,0xa8230a43193c0ba705b382e7117c4b13a4a9354ed304b006a14e036701ce20dc04740903a0a8350a22d4ce039c41b808e8120741506a1445aab006d8039c01b880fa1687c1c0781606815052184ac01b600e7006e203e85a1f0701e0581a0609504c948632b006d8039c01b880fa1687c1c078160681505,0x3c0b0340a8230a430558036c01ce00ce006e203e86a1b04c1e05814068150561486529c16ce0b4e05ce22f699a68922749526a9fa651a42b006d8039c01bc00dc407e0b8380f02c0d02a08c290c55600db00738037801b880fc170701e0581a05411852183180ac01b600e7006f0037101f82e0e03c0b034,0x8037c01b880fc170701e0581a05411852183180ac01b600e7006f8037101f82e0e03c0b0340a8230a43193e0ba705b382e7117c4b13a4a9354ed304b008a158036c01ce00de006e203f05c1c0781606815046148632b006d8039c01bc00dc407e0b8380f02c0d02a08c290c13600e7006f0037101f82e0e0,0x48632b006d8039c01be00dc407e0b8380f02c0d02a08c290c13600e7006f8037101f82e0e03c0b0340a8230a430558036c01ce00cf006e203e86a1b04c1e05814068150561486529c16ce0b4f05ce22f699a68922749526a9fa651a42b006d8039c01be00dc407e0b8380f02c0d02a08c290c55600db0073,0x82e7116c0cb7065f12c4e92a4d5344b415a00412a5e6550012a5f58036c01ce00dc40760f82e0e03c0b0340a8230a4308d32a80095f4e0b6705ce22d8196e0cbda78962749526a984580ac01b600f695a7394e781606882829c06ce039c41e82a0d42a558036c01ce00df006e203f05c1c07816068150461,0xc11d802dc017a4a93c8b22c4e12848935a5514d4b66a5d38ad9c573823ce539d6559a46b06a29c16ce0b9c45b80ae8922749526a946689a82b046d8239c11b888c4647e8ba388f22c8d22a8d65608db047600b7005e92a4f13c8b2384a1224d68544b32d59974e2b6715ce08f795e75956691ac2a8a705b3,0x158036c01ce00dc407e0b83689a3c0b0340a834958236c11ce08dc447689a3c8b2288d22a8a635958236] = true := by decide +kernel
def p1_22 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,11),(8,15),(12,3)], x1 ++ [(6,9),(6,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_22 : verifyLeaf 22 14 p1_22 [0x3a7019b80f0017020bf25c9d04c102534e426429946cca3a801d808ec1e0581c050180681105414862999475003b011d83c0b0380a0300d0220a8290c558c0ce047e0f02c0e0280c0340882a08c3047023f07816070140601a04415046182c0501d0541886a1045117af60ac61e0280e82a0c43508a2a8ad,0x5d4e43642ac16d60bf278962609a24495246994b90ac01dc02dc417e0b8384a13c4b1380c02a4802a0ca5563013076ac60260f481600c1d902c0183a81601307b9a96b8074e033701d83a0a8260a2208a69c85485600ee016e20bf05c1c2509e2589c06015240150652900b0093b20160127a502c024f5c0,0xb7105f82e0f1380c02a4a02a0ca5563013076ac60260f401600c1d802c0183ca0580307402c0260f7352d700e9c066e03b0741504c1444116d390e90ac01dc02dc417e0b83c4e0300a9280a8329558c04a1dab180943d00580287600b0050f281600a1d00b00943dcd4b5c03a7019b80ec1d05413051104,0x1707816070140601a044150609e85c00363d0b8008363eac46d6239b11acc8c6647b8e2288ea2a8c6358c652d2d9697436be0581c050182080aa01a700f184780a03a0a8310d4208a22f49c03c611e0280e82a0c435082288bd6328ceb2acc4350b15600f81078c03f05c1e0701804610050150652b00770,0x5588dac473623ac01ee2b8e2288ea2a8c6358882a0c65c08ec6067023f05c1e0581c0501806811054182b1819c08fc] = true := by decide +kernel
def p1_23 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,11),(8,15)], x1 ++ [(6,9),(6,10),(12,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_23 : verifyLeaf 22 18 p1_23 [0xe0280c0340882a0a4319ecbb3f4e1284e92a4c53548328cc64444d08f0107a0a8338e2288ea2a8c635880280cd6020f4150671c4511d45518c6b1005019ace539c6519d65598068182480aa01b500f024780a03a0a8310d4208a22f4d403c091e0280e82a0c435082288bd60280e82a0c435082288b15b0,0x65115003a051f42d0f83c0b0380a0300d0268882a0a4329111d003a801d828fa1687c1e0581c050180681944415052194788c241d400d6947d0b43e0f02c0e02809a300d0220a8290ca1c45600fc1707816070140601a04415052182f05c1e0581c050180681105414860aa00626030301fc2f0f43e0f02c,0x86091e2b0074023b07816070140601a0651105414862a804760f02c0e0280c0340ca220a8290c560280e82a0c435082288b160280e82a0c4350c2208ad7b05400fa1687c1e0581c0501806811054148632a007400be85a1f07816070140601a04c91054148652a007d0b43e0f02c0e0280c0340882a0a431,0x983ad426c207c485512155d155d8066c031b01f8360e82a0e2208a69c85484d20dc417d0b4384a13c4b1344e0300a9200883298e8ea3a3bae8e9b00c6c07800b8905f12c4d83a0a8204a69c84c85388d9c473a033c01d148f816070140601a0441505a1826711ce80cf0074523e0581c050180681105416,0x745576019b00c6c07e0d83a0a8388822da721d2134837105f42d0b1344e0300a92808832949e004a1d93c00943ad426c207d48555215ae854745576019b00c6c07e0d83a0a8388822ea721b214d2b6695d93c4b1304d1224a9294ca6484d20dc417d0b4384a13c4b1344e0300a92008832949e004c1d93c0,0x74150621a8459565691e3014074150621a84114458901d0541886a10451162a801d808fa1686c1e0581c0501806819444150521a4aa01e0280e82a0c435082288bd4d20ec007d0b42c0e0300e8320802808832934837105f42d0b1344e0300a92808832949e004c1d93c00983ad426c207d48555215ae854,0xbc4d08ea846d423a801ee2b8e2288ea2a8c6358882a0ce5e00cf0074323f45d1e0581c05018068110541923c01d0c8fd1747816070140601a044150649875c8047bceb900647be684754236a11acc8c6647b8e2288ea2a8c6358ce52d2e86d6c36be0581c050192090aa01b500f194675956621a85eb0140,0x325e0b83c0b0380a0300d0220a8290c95600d4c060603f85e1e87c1e0581c0501806811054148613d9767e9c2509d25498a6a906519847809b11c0a0f415071144671d45518c6b1005019a8141e82a0e2288ce3a8aa318d6200a03359ca738ca33acab300d032472154036a01e0280e82a0c435082288bd5,0xe0280c034099220a8290c65600fa1687c1e0581c050180681105414860c603b0075803a051f42d0f83c0b0380a0300d0328882a0a43191015803b051f42d0f83c0b0380a0300d0268882a0a4318f018483ac018d28fa1687c1e0581c050134601a0441505218c480a801f82e0f02c0e0280c0340882a0a4,0x5218aac01b800fc1707816070140601a0561105414860c602b006e003f05c1e0581c05018068158441505218cab05b582e701784a13a4a9314d53b4c13c00ac5500da80780a03a0a8310d4208a22f4d403c0501d0541886a1045117aac01f42d0f83c0b0380a0300d0220a8290c25600ec017d0b43e0f02c,0x58037001f82e0f02c0e0280c0340ac220a8290c65600dc007e0b83c0b0380a0300d02b0882a0a4304e003f05c1e0581c050180681584415052182a8019800dc907d0d43e0b83c0b0380a0300d0220a8290ca5502da817180bfa6e9c2509d25498a6a9da652242b006e003f05c1e0581c0501806815844150,0x41f4350f82e0f02c0e0280c0340882a0a4329540b6a05c682fe9ba7094274952629aa76994890ac01ba00fc1707816070140601a0561105414862ab006e803f05c1e0581c050180681584415052183180ac01ba00fc1707816070140601a05611054148632ac16d60b9d05e1284e92a4c5354ed304f004b1,0xa0300d0220a8290c23d0ba00677d582dac17b4e1284e92a4c53548328cc23c052d2d9697436b61b5f02c0e0280d105060280e82a0c4350ad5600dd007e0b83c0b0380a0300d02b0882a0a431958037401f82e0f02c0e0280c0340ac220a8290c13a00fc1707816070140601a0561105414860aa006680372,0x32f394e7194675956611a46b0ea2a816d40bc2509d25498a6a906519a28a0ac11fa2e8f22c8e2288c23488a2a8a6359a4a93c4f22c8e2288e1304812848935a1514ccb6665e729ce328ceb2acc2348d62545582dac1784a13a4a9314d520ca3344f415a00833b1e85d0033b1f58036641d83e0b83c0b0380,0x782e0fa2e8f02c0e0280c0340882a0d25408fd1747916471144611a445154531acd2549e4591e2711447098240942449ad2a8a665b3] = true := by decide +kernel
def p1_24 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,12),(8,15),(11,3)], x1 ++ [(6,9),(6,10),(8,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_24 : verifyLeaf 22 14 p1_24 [0x367019b80f0017020bf25c9d05c102534e42642a946d4a36801d808fc1e0581c0501806811054148629a946d003b011f83c0b0380a0300d0220a8290c558a0ce047e0f02c0e0280c0340882a08c3047023f07816070140601a04415046182c0501d0541886a1045117af58ac51e0280e82a0c43508a2a8b1,0x5d4e43642ac16d60bf278962609a24495246994c90ac01dc02dc417e0b8384a13c4b1380c02a4802a0ca5562813076ac50260f481600c1d902c0183a81601307b9a96b806ce033701f83a0a82e0a2208a69c85485600ee016e20bf05c1c2509e2589c06015240150652900b0093b20160127a502c024f5c0,0xb7105f82e0b1380c02a4a02a0ca5562813076ac50260f401600c1d802c0183ca0580307402c0260f7352d700d9c066e03f0741505c1444116d390e90ac01dc02dc417e0b82c4e0300a9280a8329558a04a1dab140943d00580287600b0050f281600a1d00b00943dcd4b5c0367019b80fc1d05417051104,0x1707816070140601a044150609e8640035bd0c800835beac46d6239b11ad48c6a47b8e2288ea2a8c6358c65352d9a97236be0581c0501820809a01c700f144780a03a0a8310d4208a22f51c03c511e0280e82a0c435082288bd6328ceb2acc4350ad5600f81078a03f05c1e0701804610050150652b00770,0x5588dac473623ac01ee2b8e2288ea2a8c6358882a0c65c08ec5067023f05c1e0581c0501806811054182b1419c08fc] = true := by decide +kernel
def p1_25 : AtlasEntry := (16, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,12),(8,15)], x1 ++ [(6,9),(6,10),(8,11),(11,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_25 : verifyLeaf 22 18 p1_25 [0xe0280c0340882a0a4319ecbb3b4e1284e92a4c53548328cc64445508f0107a0a8378e2288ea2a8c635880280cd6020f41506f1c4511d45518c6b1005019ade579c6519d655980681824809a01ad00f024780a03a0a8310d4208a22f4b403c091e0280e82a0c435082288bd60280e82a0c435082288ad62c,0x886801d028fa1686c1e0581c050180681344415052194888e801b400ec1468ca3e85a1b07816070140601a04415052194788c241b400d5947d0b4360f02c0e02809a300d0220a8290ca1c45600fc1707816070140601a04415052182f05c1e0581c0501806811054148609a00626030301fc2f0f4360f02c,0x148f15803a011d83c0b0380a0300d0328882a0a43054023b07816070140601a0651105414860b014074150621a86110458b014074150621a84114456bd61a007d0b4360f02c0e0280c0340882a0a4318d003a005f42d0d83c0b0380a0300d0264882a0a4328d003e85a1b07816070140601a0441505218b2,0xc1d69136103e242a890aae8aaec0336018d80fc1b07415071104534e42a426906e20be85a1c2509e2589a2701805490044194c74751d1dd7474d8063603c005c482f89627c1d054102534e426429c46ce239d019e00e8a47c0b0380a0300d0220a82d0c53388e74067803a291f02c0e0280c0340882a0b43,0x2abb00cd8063603f06c1d0541c44116d390e909a41b882fa168789a2701805494044194a4f00250ec9e004a1d69136103ea42aa90ad742a3a2abb00cd8063603f06c1d0541c441175390d90a695b34aec9e258982689125494a652e426906e20be85a1c2509e2589a2701805490044194a4f00260ec9e004,0xa8310d422cab2c48f180a03a0a8310d4208a22b480e82a0c435082288ad3400ec047d0b43e0f02c0e0280c0340ca220a8290d24d00f014074150621a8411445ea69076003e85a160701807419040140441949a41b882fa168789a2701805494044194a4f00260ec9e004c1d69136103ea42aa90ad742a3a,0x2a84734235a11b400ff17c7114475154631ac44150672f0067803a191da268f02c0e0280c0340882a0c91e00e8647689a3c0b0380a0300d0220a8324b3b24023de76480323df54239a11ad08d66463323fc7114475154631ac6729a97236b51b5f02c0e0280c90484d00d68078ca33acab310d42f580a03a,0x581c050180681105414864ab006a6030301fc2f0f43e0f02c0e0280c0340882a0a430954cb6a65a032d4197f4e1284e92a4c5354c23c04d88e0507a0a8388a2338ea2a8c635880280cd40a0f415071144671d45518c6b1005019ace539c6519d655980681923909a01ad00f014074150621a8411445eb1e,0x264882a0a43195803e85a1f07816070140601a04415052183180ec01d600e8147d0b43e0f02c0e0280c0340ca220a8290c64405600ec14614a3e85a1f07816070140601a0441505218c780c281d600c6947d0b43e0f02c0e0280ba300d0220a8290c62403400ec1307816070140601a04415052192b04c1e,0x3f05c1e0581c050180681584415052183180ac01b800fc1707816070140601a05611054148632ac16d60b9c05e1284e92a4c5354ed304f002c134035a01e0280e82a0c435082288bd2d00f014074150621a8411445eab007d0b43e0f02c0e0280c0340882a0a43095803b005f42d0f83c0b0380a0300d0,0xb83c0b0380a0300d02b0882a0a431958037001f82e0f02c0e0280c0340ac220a8290c13800fc1707816070140601a05611054148609a00660037241f4350d8260f02c0e0280c0340882a0a4329340b5a05a602f699a7094274952629aa7e994890ac01b800fc1707816070140601a0561105414862ab006e,0x83c0b0380a0300d0220a8290ca4d02d68169a0bda669c2509d25498a6a9fa652242b006e803f05c1e0581c05018068158441505218aac01ba00fc1707816070140601a0561105414860c602b006e803f05c1e0581c05018068158441505218cab05b582e741784a13a4a9314d53b4c13c01305600dc007e0,0xc23d0ca00677d582dac1680cb5065ed384a13a4a9314d5308f014d4b66a5c8dad46d7c0b0380a034414180a03a0a8310d42c558037401f82e0f02c0e0280c0340ac220a8290c65600dd007e0b83c0b0380a0300d02b0882a0a4304e803f05c1e0581c05018068158441505218268019a00dc907d0d43609,0x348d61d44d02d681784a13a4a9314d520ca334514158231191fa2e8f22c8e2288c23488a2a8d6692a4f13c8b2388a2384c1204a1224d68544b32d5997bcaf38ca33acab308d2358951560b6b05a032d419784a13a4a9314d5344f415a00833ade8650033adf58036681d83e0b83c0b0380a0300d0220a829,0xf05c1b44d1e0581c05018068110541a46811da268f22c8e2288c23488a2a8a6359a4a93c8b22c4e2288e1304812848935a5514d4b66a5e729ce328ceb2acc2] = true := by decide +kernel
def p1_26 : AtlasEntry := (17, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,15),(8,16),(9,1)], x1 ++ [(6,9),(6,10),(8,11),(8,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_26 : verifyLeaf 22 15 p1_26 [0x681a8551045c99c0718039c41b8a8f816074150681a8551045cae40758036c01ce00dc407e0b83c0b0380a0340c22a0a43394e0b6705c600e7116e2abd2549aa55972570a701b380e7106e20be0581d0541c26a1525ab5229c06ce039c41b8a8f4150711446a1545499c0738837151e82a0e2288d42a8a9,0x4ce038c01ce20dc587c0b03a0a8340d42a8822d57203ac01b600e7006e203f05c1e0581c0501a0611505219ca705b382e3007388b7155e92a4d52acb52b45380d9c0738837105f02c0e82a0a1350a92e5c9158036c01ce00dc407f8be3e0b83c0b0380a0340c22a0ce5380d9c0718039c41b8a8f81607415,0x233ead074e036701c600e7106c2637131a018e81e0581d0541a85b28d56c6abac11b608e0e57c8b23441414e0b6705ce22dc407c4b13a4a9380a0354a8334d314e2b6715ce20f59566a14aac01b600e7006e203bc4f1f05c1e0581c0501a0611506729c06ce038c01ce20dc587c0b03a0a8340d42a8822d,0x5a483520eb106d883c091ce20dc50790a43d0b4350c02b082288d28c82720eb106d883c611ce20dc50790a43d0b4350c02b082288d25630eb006d8039c01b880f01407816068188541145518a590a711b388e7146e203d4551c0501ac5419b198ac11b608e7046e223f45d1e4591c4511a460154690a99d0,0x41b8a0f21487a1686a18056104511a4ac51d600db00738037101e0280f02c0d0310a8228aa324b114e236711ce28dc407a8aa380a0358a833653158036c01ce00dc40780a03c0b0340c42a0922c8ca5600db00738037101e0280f02c0d0310a8248b232958036c01ce00dc40780a03c0b0340c42a0e2288c,0xa0358a8334ce239c51b880f5154701406b15066ab006d8039c01b880f01407816068188541245918cac01b600e7006e203c0501e0581a06215071144652b006d8039c01b880f01407816068188541245918b4885a41d620db10781239c41b8a0f21487a1686a18056104511a52888e41d620db1078a239c,0xac01b600e9c06ce038c01ce20e81e0581d0541a85b2b006d803a705b382e3007388bd2549c66a96c568a305b182e9c06ce038d459a8af49526a9c66a16c468a305b182e351738833515e92a4d53a0a838cb61b45182d8c174e2b6715c600e7107a4a9340eb2acd42d84d14e236711ce28dc407a8aa38] = true := by decide +kernel
def p1_27 : AtlasEntry := (17, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,15),(8,16),(9,3)], x1 ++ [(6,9),(6,10),(8,11),(8,12),(9,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_27 : verifyLeaf 22 9 p1_27 [0xf59567398c628a229c06ce03dc41ce20f4150791646a1545499c07b8839c41e82a0f22c8d42a8a95708db84758036c01ce00d0d4748e2288f02c0c6358a832958036c01b880d0d47c8e2288f02c0d0318d6314d8037101a1a8f91c4511e0581a0631ac62a9c06ce03c6519a85491427107a0a838ca33aca5,0xae01b700e9c06ce038e01ee20e71066e03e0581a0741506a1984816ca385b1c2edc574e2b6715c6e2f71072c0bd2549d6559ce5b09a2b006d8037101f22c8e2288f02c0d0318d6314d8037101f22c8e2288f02c0d0318d63154e236711c708f714738a3e4591d4551e85a1ac671186928e16c70ba715b38a,0x0] = true := by decide +kernel
def p1_28 : AtlasEntry := (17, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,15),(8,16),(9,4)], x1 ++ [(6,9),(6,10),(8,11),(8,12),(9,1),(9,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_28 : verifyLeaf 22 9 p1_28 [0xf59567398c628a229c06ce03d841ce20f4150791646a1545499c07b0839c41e82a0f22c8d42a8a95788dbc4758036c01b880d0d4748e2288f02c0d0318d632958036c01ce00d0d47c8e2288f02c0c6358a8314d8039c01a1a8f91c4511e05818c6b15062a7107a0a838ca32a46a14e036701e328ceb350a5,0xaf01b780e9c06ce038f01ec20e71066c03e0581a0741506a1206616ca3c5b1e2ed8574e2b6715c6c2f61072c0bd2549d6559ce5b09a2b006d8039c01f22c8e2288f02c0c6358a8314d8039c01f22c8e2288f02c0c6358a83154e236711c788f614738a3e4591d4551e85a1ac671186928f16c78ba715b38a,0x0] = true := by decide +kernel
def p1_29 : AtlasEntry := (17, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,15),(8,16),(9,10)], x1 ++ [(6,9),(6,10),(8,11),(8,12),(9,1),(9,3),(9,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_29 : verifyLeaf 22 17 p1_29 [0xc06ce039c41fc3b0f0340e82a0902c0d4228ba1549880837ce20fc9d2741507192a5a96a3682a931008cfa701b380e7106e2a3f8761e0681d054120581a855174268ac01b600f014078160648242b006d803c0501e05818a088a701b380e7106e20bd0541c2509a854952a701b380e7107a0a8384a1350a5,0x883f8761e0681d054120581a85b0aa4c40233e9c06ce039c41b882fe1d8781a074150481606a1525d0aa4c40233e9c06ce039c41fc3b0f0340e82a0902c0d42d5cd0552620119fb083a701b380e7107f0ec3c0d03a0a8240b03508a2e8552620191f4e036701f93a4e3254b5350b52341549880467ee20e9,0x549880647d380d9c07e4b93a4c938c952d4d42d88d055262020df3883f25c9d2649d0541c64a96a5b0da1454c40113e9c56ce2b9c41f92e4e9324eb2acb0350b61344e20104aa7d600db00738037101e0280f02c0d03b0a8230c95600db00738037101e0280f02c0d03b0a8230c91549880467d380d9c073,0xc01ce00dc40780a03c0b0340c22a0c55680db4076803ac01b600e7006e203c0501e0581a06115056194a711b388e7146e003e47515478160591ac501086699c4738a37001f23a8aa3c0b02c8d6280843354e2b6715ce00f595668184628a20aa4c40233e9c06ce039c41fc2f0ec3c0d03a0a8240b0350b61,0x7d380d9c073883f876158781a074150481606a16c2a55200c8fa701b380fc9d2549b27192a5a9a85b11a0a9548041be7107e4e92a4d93a0a838c952d4b61b424aa900227d38ad9c573883f2749526c9d6559206a16c268ac01b600f695a7014078160648242b006d8039c01b880f014078160681845418a6,0x4150481606a1a445174468dc41d380d9c073883f876158781a074150481606a1a445174368a715b38ae7107e4e92a4c9364eb2ac902c0d42d84d158036c01ce00dc40780a03c0b0340c22a0c99c83388e7146e003dc571a47515478160491ac501086b29c56ce2b9c01e92a4eb2acd0308c9148152a90046,0x445174368a715b38ae7107e4e92a4c9364eb2ac902c0d42d84d158036c01ce00dc40780a03c0b0340c22a0c9a485380d9c073883f876158781a074150481606a16c9665d382d9c17388b96561d2549aa5b29c06ce039c41b828fe1d8561e0681d0541a851174e68568d841d380d9c073883f876158781a07,0xdc40780a03c0b0340c22a0ca5380d9c073883f876158781a074150481606a16c9a65d382d9c17388bd8659d2549aa5b29c06ce039c41b828fe1d8561e0681d0541a851174e68568d841d380d9c073883f876158781a074150481606a1a445174468dc41d380d9c073883f876158781a074150481606a1a,0x158036c01ce] = true := by decide +kernel
def p1_30 : AtlasEntry := (17, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,15),(8,16),(9,13)], x1 ++ [(6,9),(6,10),(8,11),(8,12),(9,1),(9,3),(9,4),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_30 : verifyLeaf 22 12 p1_30 [0xb0340c22a0da210c52b85380d9c073883c061f0340e82a0b0350c2208b55600db00738037101aa3e8e03c0b0340c22a0da210ca5600db007380371018348fc1c078160681504218aa701b380e7106e123e0681d0541a8531045c95a29c06ce039c41e028f41506a18441152e50a701b380e7107a0a8350a5,0x38037101f8380a03c0b0340c22a08431958036c01ce00dc40798f83c0b0380a0340c22a086210ce94460a0eb006d8039c01b880ec1c0501e0581a06115055108650a229c06ce039c41e028f81a074150481a8611045ca530758036c01ce00dc406a8d8280f02c0d02a08e210ca5600db00738037101a03c0,0x845418c268a701b380e710780a3e0581a074150481a8611045c99c073883c051f02c0d03a0a8240d4308822e54c236611d600db007380371018860fc1407816068184541946329c16ce0b9c45e02af49526a9865c95c29c06ce039c41e028f41506a184411526701ce20f0147a0a8350c2208a95600db007,0x14e036701ce20dc417c0b0340e82a0e1350a92d958036c01ce00dc4062183f05c1c07816068150632b006d8039c01b880c4307e0b8380f02c0d02a0c694451cad8e5742cb6165d38ad9c573803d6559a0630a215a2b006d8039c01b880fc1707f17c7014078160681] = true := by decide +kernel
def p1_31 : AtlasEntry := (17, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,15),(8,16),(9,14)], x1 ++ [(6,9),(6,10),(8,11),(8,12),(9,1),(9,3),(9,4),(9,10),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_31 : verifyLeaf 22 12 p1_31 [0xa03c0b0340a8210c52b85380d9c073883c061f0340e82a090350c2208b54c60eb006d8039c01b880d51f0701e0581a05411c42194ac01b600e7006e203c07816068184541b44218aa701b380e7106e123e0681d0541a8531045c95a29c06ce039c41e028f41506a18441152d50a701b380e7107a0a8350a5,0x38037101d8380a03c0b0340c22a08431958036c01ce00dc40798d83c0b0380a0340c22a086210ce94460a0eb006d8039c01b880fc1c0501e0581a06115055108650a229c06ce039c41e028f81a074150581a8611045cab006d8039c01b880d51f4501e0581a0611506d108652b006d8039c01b880c1a4760,0x845418c270a701b380e710780c3e0581a074150481a8611045a99c073883c061f02c0d03a0a8240d4308822d54a236511d600db007380371018860ec1c07816068184541946329c16ce0b9c45e02af49526a9865a95a29c06ce039c41e028f41506a184411526701ce20f0147a0a8350c2208a95600db007,0x14e036701ce20dc417c0b0340e82a0a1350a92e958036c01ce00dc4062183b04c1407816068150632b006d8039c01b880c43076098280f02c0d02a0c694449cad4e57434b61a5d38ad9c573803d6559a0630a215c2b006d8039c01b880ec1307f17c7014078160681] = true := by decide +kernel
def p1_32 : AtlasEntry := (17, e1 ++ [(5,9),(5,10),(7,11),(7,12),(6,13),(6,14),(8,15),(8,16)], x1 ++ [(6,9),(6,10),(8,11),(8,12),(9,1),(9,3),(9,4),(9,10),(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_32 : verifyLeaf 22 17 p1_32 [0x394e036701ce20dc54740903a0a83c0d42a8822e4ce039c41b8a8e812074150781a8551045cae40758036c01ce00dc40760983c0b0380a0340c22a0a43394e0b6705ce22d8596e2cbd2549aa5c95c29c06ce039c41b882e812074150709a85496ad50150a701b380e7107a0a8350a53380e7107a0a8350a5,0xa701b380e7106e2c3a0481d0541e06a1544116a6701ce20dc58740903a0a83c0d42a8822d57203ac01b600e7006e203b04c1e0581c0501a0611505219ca705b382e7116c2cb7165e92a4d52d4ad14e036701ce20dc41740903a0a8284d42a4b97285600db00738037101fe2f8d8260f02c0e0280d0308a83,0x58236c11ce08dc447689a3c8b2388a2348c02a8d21553a00467d5a0e9c06ce039c41b098dc4c68063e068120741506a16c9355a9aaeb046d8234395f22c8d10505382d9c17388b7101d1244e92a4e0280d52a0cd34c538ad9c573883d6559a854ab006d8039c01b880ef13c6c1307816070140681845419c,0x194ac01b600e7006e203c0501e0581a0621507114462d241990758836c41e048e7106e283c8521e85a1a86015841144694641390758836c41e308e7106e283c8521e85a1a86015841144692b18758036c01ce00dc4068cc31661e0280f02c0d0310a8314b214e236711ce28dc407a8aa380a0358a8336331,0x2d0d4300ac208a234a5111c83ac41b620f144738837141e4290f42d0d4300ac208a234958a3ac01b600e7006e20346518b28f0140781606818854192588a711b388e7146e203d4551c0501ac5419b298ac01b600e7006e203c0501e0581a06215049164652b006d8039c01b880f014078160681885412459,0x2781d6559a85b09a29c46ce239c51b880f5154701406b1506699c4738a37101ea2a8e0280d62a0cd5600db00738037101e0280f02c0d0310a8248b231958036c01ce00dc40780a03c0b0340c42a0e2288ca5600db00738037101e0280f02c0d0310a8248b2316910ac83ac41b620f024738837141e4290f4,0x686b1bc461a49385a9c2e9c56ce2bd6559de6319a2989c41e82a0e328ca91a85600db0074e036701ce20f81a0481d0541a85b2b006d803a465d382d9c17388bd2549aa5b15a24c16a60ba701b380cd457e4b93d4e3350b62344982d4c1738833515f92e4f53a0a838cb61b44982d4c174e2b6715ce20fc97,0xbd6559de6319a298a701b380f19466a152450ae01b700e9c06ce03dc41ce20cdc07c0d0240e82a0d4370b02d96e2b9385a9c2e9c56ce2bdc41cd02fc972759567796c268ac01b600dc4074892388a23c0b0340c6358cd3600dc4074892388a23c0b0340c6358cd5388d9c47b8a34e11ce28e9124751547a1,0x6a152d50af01b780e9c06ce03d841ce20cd807c0d0240e82a0d42c0dc2d96c2b93c5a9e2e9c56ce2bd841cd02fc972759567796c268ac01b600e70074892388a23c0b0318d62a0cd3600e70074892388a23c0b0318d62a0cd5388d9c47b0a34f11ce28e9124751547a1686b1bc461a493c5a9e2e9c56ce2,0x559a0670a615a2b006d8039c01b880fc1706f13c7014078160681845419c268a701b380e710780a3e06812074150581a8611045c99c073883c051f0340903a0a82c0d4308822e558036c01ce00dc4062183f075154501e0581a0611506519ca705b382e711780cb8065e92a4d52e4ae14e036701ce20f415,0xea2a8e03c0b0340c22a0ca3394e0b6705ce22f019700cbd2549aa5a95a29c06ce039c41e82a0d42a5ca14e036701ce20dc417c0d0240e82a0e1350a92d958036c01ce00dc4062183f05c1c07816068150672b006d8039c01b880c4307e0b8380f02c0d02a0ce8cc51cad8e5722cb5165d38ad9c573803d6,0x5600db007380371018860ec130501e0581a05419d1989395a9cae4696a34ba715b38ae7007acab340ce14c2b85600db00738037101d8260de278e0280f02c0d0308a83384e14e036701ce20f0187c0d0240e82a0b0350c2208b53380e710780c3e06812074150581a8611045aab006d8039c01b880c43076,0x3a701b380e7106bc83e0581a0481d0541a845174568368a701b380e7106e2a3e0581a0481d0541a855174a715b38ae7107c0b0340903acab350b51345380d9c073883d0541a85499c073883d0541a854a9c06ce039c41b882f81a0481d0541426a1525d2b006d8039c01b880c43076098280f02c0d02a0ce,0x340a8290d65380d9c0738837051f02c0d0240e82a0d4288b97342b46c20e9c06ce039c41f02c0d0240e82a0d43488a2e94e036701f52d4d5254e3350b56c20e9c06ce039c41af20f816068120741506a1145d15a11a371074e036701ce20f816068120741506a1a4451749c41f52d4d5254e82a0e32d5b88,0x2c0d0240e82a0d42d94e036701ce20dc417c0b0340903a0a8350a92e958036c01ce00dc407e0b8360983c0b0380a0340a82b0d62b85380d9c073883e0581a0481d0541a85ab9a29c06ce039c41b828f816068120741506a1445d29c16ce0b9c45e92a4d52d558036c01ce00dc407e0b8360983c0b0380a0,0x29c06ce039c41f] = true := by decide +kernel
def a1 : List AtlasEntry := [p1_0,p1_1,p1_2,p1_3,p1_4,p1_5,p1_6,p1_7,p1_8,p1_9,p1_10,p1_11,p1_12,p1_13,p1_14,p1_15,p1_16,p1_17,p1_18,p1_19,p1_20,p1_21,p1_22,p1_23,p1_24,p1_25,p1_26,p1_27,p1_28,p1_29,p1_30,p1_31,p1_32]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv1 : verifyCoverRoot a1 19 r1 [0x6711990ae14d490278522c14466142446614212c23b5204352407e148b05119850b1003b06ed480cd490178522c14466142b40a711b388cca8c02b04e95008c2a120cc288a14c288a103e06daa00ba540130a848330a22858800780b6a800e95000c2a120cc288a15a05388d9c4665261a8aa274a89d1515,0x4187f7240f6d481dd4903991206f1a40d6148c4511d4551424475154508670c6358c4511d455142c4017c2d8d8311447515450ad029c46ce2332] = true := by decide +kernel
theorem ref1 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 9 → j < 9 → f i = f j → i = j) ∧ (∀ e ∈ e1, e.1 < 9 ∧ e.2 < 9 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x1, e.1 < 9 ∧ e.2 < 9 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv1
  simp only [a1, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_20
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_21
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_22
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_23
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_24
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_25
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_26
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_27
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_28
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_29
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_30
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_31
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k1_32
end W3NCCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ hmin hcyc hpat
  by_contra hlt
  have hn22 : Fintype.card V ≤ 22 := by omega
  have hno := W3NonCubicGlue.ring_of_walk_no4816 hcyc
  let ctx : W3NonCubicFast.Context G := ⟨fun v => hmin.trans (G.minDegree_le_degree v), hno⟩
  rcases hpat with h0 | h1
  · exact W3NCCert.ref0 ctx hn22 h0
  · exact W3NCCert.ref1 ctx hn22 h1
