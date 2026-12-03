import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H2.R1.H4`

Closes all non-cubic minimum-degree >= 3 graphs up to `N = 22` (`23 <= |V|`) avoiding `C4, C8, C16`
using pure-Nat chunked 960-bit certificate streams (379 words across 47 leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,6)]
def x0 : List (Nat × Nat) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,11),(9,12),(10,11),(10,12)]
def r0 : AtlasEntry := (13, e0, x0)
def p0_0 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(7,8),(7,15),(8,16),(9,10)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 22 19 p0_0 [0x45915866172c0c1c060c4c47c0e0320d8248b2208a22f8e134a1011f2c0988c1e68131183ed00f01d0711585731e1c26942023e58131143cd0262287da01e03a0e22b0b25bc581adc0d7406b6035c8360b93080099c27ac80099c27a860099c27a460099c27c8360b513813449364c1344a949364c1344a5,0x31311e03c0b0320d8300922c882288be4d02622879341e8380a0388ac2c96f184a1320d8248b22d496231b01e060e03060583e0581906c18070124591045f31a22c462e03c0c1c060c0b07c0b0320d8300e0248b2208be5b458c8dc646cc83c641c8360c0340922c8ac330b938c8d99078c83906c1806812,0x720d8300d02b082288cc2e5818340c18988f81c0641b04916441144631c36942023e54131183cc8262307da01b340f01d07115cc8870da50808f9504c450f320988a1f6806cd03c0741c4592e22c0d6e06b9035a81ae01a05c984004ce1bd64004ce1bd02004ce1bce2004ce1be01a05a8dc0da30307018,0x11a3030681831311e03c0b0320d8300922c882288c64c82622879381b340f41c0501c4592e230942601a0411445a92c463603c0c1a060c0b07c0b0320d8300e0248b2208c66344588c5c07818340c18160f8160641b0601c0491644118cb68b191b8c8d99078c83906c1806815841144661727191b320f19,0x6cc32c58d12c039a01ac28da147018340c1f02c0c8360c0258b6218ce5780ef0470c83906c180681b8491644114466172bc11c320e41b0601a06e12459104511985c8253388d5be580734035851b428e03068183e0641b04b16c4319ca035b01ae40d6a06b906c180681b85c91c25857342b966d98656ada,0xc18068124591045116a9601cd00d6146d0a380c1a060f8160641b06012c5b10c672bc0778238641c8360c0340dc248b2208a2330b95e08e190720d8300d0370922c882288cc2e41299c46b1f2c039a01ac28da147018340c1f0320d8258b6218ce501ad80d7206b5035c8360c0340dc2e48e12c2b9a15cb3,0x80d22cc18256cc8e7cb08e684701a340d1ca368902c080280b8348931406b6035c81ad40d720d8300d02e43004ce235e2004ce235f58039611cd08d064728da240b0200a02e0ce4b0ae68572cdb2c58e03004ce235e2004ce235f38039611cd08e51b44816040140631706725857342b966d95ab70470906,0x1de08e190720d8300d0248b2208a2330b971344e1304d92c58e1e0839901c320f81a0701806c1205810050104661306b2f0470c83d8641b0601a04916441144661729905f1344e1304ad5b80c013388d788013388d7cb08e6847c8ca368902c080280ce4b08e68470da34d01c068d034788ca368902c0802,0xc0340922c882288b55b42780c3c07c0b0380c8360c0340922c8a2280be2780c3c07c0b0380c8360c0248b2288a02f96f1278b9905c1e2f0942749a0689445f0de2f0470c83906c1806812459104511985ca190720d8300d0248b2208a2330b97820e64070c83e0681c0601b04816040140411984c1aca64,0x248b2208a2318ba7820e68070c83e0681c0601b04816040140511984c19c470b045e83c4d1384c12b560837041f0340e0300902c080280a231886230ce5820fc1e0681c06012058100501046310c461a4b041f0340e0300902c080280a231886230cda4c608ae064720d8300d0248b2208a2318b972c4836,0xa0288cc260ce2383822f41e2689c260962b041b820f81a07018048160401405118c43118671c107e0f0340e0300902c0802808231886230d23820f81a07018048160401405118c4311866d26304570323906c18068124591045118c5cb98241b0601a049164411445ab1a270472e038191c8360c0340cc,0x8dc646cc83c641e0280c8360c0340922c8ac330c2581adc0d7406b6035e0280c8360c23080122017ac80122017a860122017a460122017e0280c8360bd0c00bc48360c0340922c882288b558300d0248b2208a22d558239b01c0c8e41b0601a066124591045118c5d3c10734038641f0340e0300d8240b02,0x9104511186125857342bd05419661962c78af01de08e190780a0320d8300d0370922c8822888c3092c2b9a15e82a0cb30cad5bc23c58c8dc646cc83c641e0280c8360c0340ac208a2230c2581adc0d7006b4035e92a4c0340c23080122037ac8012203798201220379420122037e92a4c0340bd1c01bc58c,0x14443185058c0501906c18068124591045117ab78bc11c320f0140641b0601a04916441144461849905e82a0f1344e12b9701406b6035c01ad00d7a4a9320d8300d03092c2b9a15e82a0c32c99012c2b9a15e82a0c32b9700901a4a9320d8300d0248b2208a22f55e03bc11c320f0140641b0601a06e1245,0x30140641b0601a049164411445f1c117b0e82a0f1344e12c9822b8191e0280c8360c0340922c8822888630a0c180a0320d8300d0248b2208a22f58f1608bd874150789a27095cc115c0c8f0140641b0601a04916441] = true := by decide +kernel
def p0_1 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(7,8),(7,15),(8,16),(9,13)], x0 ++ [(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 22 16 p0_1 [0xaa632cb60037001e080f8154711c06010062190441584619d050c6596c006e003c101f02a8e2380c0200c4320882b08c339ea160837041e028fc1c0601c8401404110c46192b041b820f024780c039080280a22188c316511602b7015e0c8e01a0411446598c5cac096e04bc191c034082288cb318b5724,0x4b041b820f024740e0300a42c8802808a230c99c8580adc0578323a4601a0411106590c60ac096e04bc191d2300d02088832c862f60a1ea184c129560837041e028fc1707018072148401404110c46194b041b820f024780c0390a4200a028886230c53820f024780c0390a4200a028886230c5783c0e03a,0xd0328da280c6260cd5820dc10703231191f0340ca368a031898334c2002568deb2002568de81002568de71002568df40cb5a5c8da0dc31152b041b820f0146e0d0380c0390a4248802808a230ce3820f024740e0300e4290b2200a02288c32584b2d800dc0078203e0751c455140721804019056110461a,0x50d0380ae63849c0ec117c0b03a0d4340cb36cae5b87020ec106e0839a01e320f81c0601b040140511984c19ab041b820e68078c83e0701806c100501446613066a9a0763237191e340f6180681044c1985a880095a34bec046e0231391fa2e8f0320d8310b6218a43184004ad1b9f60837041c0c8c4647c,0x260c62e4928ad820dc107c0d0380c0240e429080280822608c3495823c191f2348c0340a020898318b93822ea1a07098248962c7049456c106e083e0681c060120721484014041130461a49c11e0c8f91a4601a0501044c18c5cac11750d0384c1244ad5b85032f89627495a411305d313159381f02c0e83,0x5816c9381ec380a0350d03a0ae63449c0ec117b0e0280d4384ae5b45340ec646e323c681f02c0ec300d020888230bd10023bc6a7d808dc0462723f078160601a04b1885314865184008ef1bd64008ef1bcc1008ef1bca1008ef1bf094271952608de0e030647c8d2300d028082260c62e5c8d2300d028082,0xc106e083419188c8f81a0651b44018c4c19a610012b46f590012b46f408012b46f388012b46f9065a52e46d06e188a982860c8f8160791a4601a0501044410c61301406a1a071148571c11780a0350d02c4c12c590180a0350d0388a42c9608bc0501a8681626095ab80c0c58700f01e2589e4691a041130,0x8be0581d06e1a0659b6572dc3810760837041cd00f1907c0e0300d8200a0288cc260cd5820dc1073403c641f0380c036080280a2330983354d03b191b8c8f1a07b0c034098288cc2d44004ad1a5f6023701189c8fd174781906c12c6210c5218c2002568dcfb041b820d06462323e0681946d1006313066a,0x83e0681c060120721484014041130461a4ac11e0c8f91a4601a0581305118c5c9c11770d0384c1244b163824a2b60837041f0340e030090390a4200a020898230d24e08f0647c8d2300d02c098288c62e5608bb8681c26092256adc24197c4b13a4a5260a22e9898ac9c0f8160741b8681c05731c24e0760,0xa0370d03a0ae63449c0ec11790e0280dc304ae5b45320ec646e323c641f02c0ec300d020888230c15808dc04781831391e83c0b0300d02d8c4298a4328c2004880deb2004880de60804880de50804880df84a138ca92f47006f18323e469180681604c14463172e469180681604c1446317249456c106e0,0xb0340ca36880280c6260d23080095a37ac80095a37a040095a379c40095a37c0340cc2e46d06e188a92960c8f8160791a4601a0501044410c5f301406e1a071158571c11780a0370d02c4c12c58f180a0370d0388ac2c9608bc0501b8681626095ab78c0c58700f81e2589e4691804c1445016c9381e438,0x822f8962681c26092258b1c2c106e083e0581a070180481c852100501044c1186b270478323e4591a4601a0661045118c5cac117c4b1340e1304912b56e1c083b041b820e68078c83e0581c0601b040140511984c1a4a681b340ec646e323c681ec300d0208a2330b510012b46e788012b46e7d820dc107c,0xe088f8160641b0601a0611044518d288b065b832f034681a3e2589e45918068104511965b1a22c046e023e0581ce539906c1844118c188c191f22c8d2300d033082288c62e5c8b2348c0340cc208a2318b95820dc107c0b0340e030090390a4200a020898230d65608f0647c8b2348c0340cc208a2318b93,0xb011b808f0447c0b0320d8300d0308823288a31960237011] = true := by decide +kernel
def p0_2 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(7,8),(7,15),(8,16),(9,14)], x0 ++ [(9,10),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 22 15 p0_2 [0xe083c051b8340e0300e429092200a02288c338e083c091d0380c0390a42c8802808a230c9612cb60037001e080f81d471154501c8601006415844118692c106e083c091d0380c0290b2200a02288c326721602b7015e0c8e9180681105119643182b025b812f064748c034088288cb218bd8287a861304a5,0x3608028082330983354c83b191b8c8f1907b0c034082260cc2e560237011e060c4e47e8ba380c8360c42d8a6290c610013386d7d820dc10703231191f0340ca368a03189833560837041c0c8c4647c0d0328da280c6260cd3080099c37ac80099c37a040099c379c40099c37d032d696a370368c454ac106,0x37041f0340e030090390a4200a028898230d24e08f0647c8d2300d028082260c62d5608ba86c1c26092256ada28197e4b9384ad208982d9898ac9c0fc170701a86c1d05731a24e07608bf05c1c06a1b0659b6572da3810760837041cc80f1907c0e0300d8200a0208cc260cd5820dc1073203c641f0380c0,0x1391f8380a0300d025886310a4328c2004778deb2004778de60804778de50804778dfa4a938ca13046f07018323e46918068140411306316ae46918068140411306316a49056c106e083e0681c060120721484014051130461a4ac11e0c8f91a4601a0501044c18c5a9c11750d8384c1244b16342482b608,0xd02c08828886309a0a8350d8388a42b8e08bd0541a86c16270962c80d0541a86c1c452164b045e82a0d4360b1384ad5c06062c380780e1284f2348d0208982c0ba49c0f61d0541a86c1c05731c24e07608bd8741506a1c2572dc29a0763237191e340f01407618068110511185e88011de353ec046e023,0x983354c83b191b8c8f1907b0c034098288cc2e560237011e060c4e47e8ba380c836096310a6290c610013386d7d820dc10683231191f0340ca368803189833560837041a0c8c4647c0d0328da200c6260cd3080099c37ac80099c37a040099c379c40099c37c832d296a370368c454c143064780a03c8d23,0x90390a4200a028898230d24e08f0647c8d2300d02c098288c62d5608bb86c1c26092256ada24197e4b9384a5260a22d9898ac9c0fc170701b86c1d05731a24e07608bf05c1c06e1b0659b6572da3810760837041cc80f1907c0e0300d8200a0208cc260cd5820dc1073203c641f0380c03608028082330,0xd02d886310a4328c2004880deb2004880de60804880de50804880dfa4a938ca12f47006f18323e469180681604c1446316ae469180681604c1446316a49056c106e083e0681c060120721484014051130461a4ac11e0c8f91a4601a0581305118c5a9c11770d8384c1244b16342482b60837041f0340e03,0x105110c5f341506e1b071158571c117a0a8370d82c4e12c58f1a0a8370d8388ac2c9608bd0541b86c1627095ab78c0c58700f81c2509e4691804c144501749381e43a0a8370d8380ae63849c0ec11790e82a0dc304ae5b85320ec646e323c641e0280ec300d0220a2230c15808dc04781831391e8380a030,0x1360e1304912b56d1c083b041b820e64078c83e0581c0601b040140411984c1a4a641b320ec646e323c641ec300d0208a2330b910013386d788013386d7d820dc107c0b0340ca36880280c6260d23080099c37ac80099c37a040099c379c40099c37c0340cc2d46e06d188a92960c8f0140791a4601a0581,0x188c191f22c8d2300d033082288c62d5c8b2348c0340cc208a2318b55820dc107c0b0340e030090390a4200a028898230d65608f0647c8b2348c0340cc208a2318b53822f89626c1c26092258b1a2c106e083e0581a070180481c852100501444c1186b270478323e4591a4601a0661045118c5aac117c4b,0x2c046e023c111e0280c8360c0340c2208ca228c65808dc0478223c0501906c1806818441114634a22c196e0cbc0d1a068f094279164601a04114465974588a1a5b0d2ec046e023c0501906c1844118c] = true := by decide +kernel
def p0_3 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(7,8),(7,15),(8,16),(9,15)], x0 ++ [(9,10),(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 22 16 p0_3 [0xaa632cb60037001e080f81c4551c07218040190561104619ce50c6596c006e003c101f0388aa380e430080320ac2208c339aa160837041e028fc1c0601c8491005010c46192b041b820f024780c0390b2200a02188c316511602b7015e0c8e01a0411446590c60ac096e04bc191c034082288cb218bd824,0x8461a4b041b820f024740e0300a4200a02888a230c99c8580adc0578323a4601a0411106598c5cac096e04bc191d2300d02088832cc62d5ca1aa09560837041e028fc1707018072148491005010c46194b041b820f024780c0390a42c88028086230c53820f024780c0390a42c88028086230c57c3d0e43b,0x838191f0340ca368c628098298cd5820dc1070323e0681946d18c501305319a610012b46f590012b46f408012b46f388012b46fc65c8da0dc31152b041b820f0146e0d0380c0390a4200a02088a230ce3820f024740e0300e429080280a22288c32584b2d800dc0078203e0751547114060100621904415,0xb2703e0581d0681a87015cc709381d822f8160741a06a1966d95cb70e041d820dc1073403c641d0380c036080280a23309833560837041cd00f190740e0300d8200a0288cc260cd5340ec646e323c681ec300d020888330b510012b46a7d808dc0462723f45d1e0641b06216c4314865080095a373ec106e,0x20888318b972348c034082220c62e4928ad820dc107c0d0380c02c0e429080280822608c3495823c191f2348c034082220c62e4e08ba06a1c26096258b1c12515b041b820f81a070180581c852100501044c11869270478323e469180681044418c5cac11740d4384c12c4ad5b8712c4e938c82220ba6262,0x2c380780f12c4f2348d0208882c0b649c0f61c0501a06a1d05731a24e07608bd8701406a1c2572da29a0763237191e340f816076180681044c1185e88011de34bec046e0231391f83c0b0300d0258c4298a4318c2004778deb2004778de60804778de50804778df40cbc250952608de0e030647c8d2300d0,0xb820d0647c0d0328da318a0260a633560837041a0c8f81a0651b4631404c14c66984004ce1bd64004ce1bd02004ce1bce2004ce1bf196a370368c454b9430647c0b03c8d2300d0280822608630980a0340d4388a42b8e08bc0501a06a12260962c80c0501a06a1c452164b045e0280d035091304ad5c0606,0x5b313159381f82e0e0360d43a0ae63449c0ec117e0b8380d8350cb36cae5b47020ec106e0839901e320e81c0601b040140411984c19ab041b820e64078c83a0701806c100501046613066a990763237191e320f618068104441985cac046e023c0c189c8fd174701906c1885b14c521942002670dafb041,0x69180681044418c5ab91a4601a0411106316a49056c106e083e0681c060160721484014051130461a4ac11e0c8f91a4601a0411106316a7045d8350e1304b12c58d0920ad820dc107c0d0380c02c0e429080280a22608c3493823c191f2348c034082220c62d5608bb06a1c26096256ada3c972709c64111,0x6ae0303161c03c070942791a468104441605d24e07b0e82a0d8350e02b98e12703b045ec3a0a8350e12b96e14d03b191b8c8f1a0780a03b0c0340982888c2f44008ef1a5f6023701189c8fc1c0501806812c431885218c610023bc6f590023bc6f304023bc6f284023bc6f9065e92a4a13046f07018323e4,0xc0340822888c2f44008ef1c1e1008ef1c1f60837041f02c0d0308d23188028098348c2004778deb2004778de60804778de50804778df00d0330c11bc1c0622a4a58323c0501e469180681604c14443184d0541b06a1c45215c7045e82a0d835091384b1640682a0d8350e2290b25822f41506c1a8489c25,0xa02608c3595823c191f22c8d2300d03308228886304e08be2589a8489c260962c80b041b820f81606812070180721484910050130461ac9c11e0c8f916469180681984114443182b045f12c4d4244e1304ad5c07020ec106e0839a01e320f8160701806c16440140461306929a06cd03b191b8c8f1a07b,0x46e023c111f82e0c8360c0340c2208ca228c65808dc0478223f05c1906c1806818441114634a22c196e0cbc0d18068fc97279164601a0411446597c888b011b808fc1707394e601a061104630a230647c8b2348c0340cc208a2218c1722c8d2300d0330822888630560837041f02c0d0240e0300e4290922,0x2c0] = true := by decide +kernel
def p0_4 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(7,8),(7,15),(8,16),(9,16)], x0 ++ [(9,10),(9,13),(9,14),(9,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 22 15 p0_4 [0xac106e083c051b8340e0300e429080280822288c338e083c091d0380c0390a4200a02888a230c9612cb60037001e080f81d4551c450180401886411056118692c106e083c091d0380c029080280a22288c326721602b7015e0c8e9180681105119663172b025b812f064748c034088288cb318b57286a825,0xd0380c036080280a2330983354d03b191b8c8f1a07b0c034088288cc2d44004ad1a9f6023701189c8fd174781906c12c6210c521942002568dcfb041b820e0647c0d0328da200c6260a633560837041c0c8f81a0651b44018c4c14c66984004ad1bd64004ad1bd02004ad1bce2004ad1bf1972368370c454,0x962c7049456c106e083e0681c060160721484014041130461a49c11e0c8f91a4601a04414463172b045d0370e1304b12b56e1c4b13a4e3220a22e9898ac9c0f8160741a06e1c05731c24e07608be0581d0681b8659b6572dc3810760837041cd00f190740e0300d8200a0288cc260cd5820dc1073403c641,0x608c30560237011e060c4e47a0f02c0c0340b6310a6290c63080122037ac8012203798201220379420122037d032f09425497a380378c191f2348c034088288c62e5c8d2300d0220a2318b924a2b60837041f0340e0300b0390a4200a020898230d25608f0647c8d2300d0220a2318b93822e81b87098258,0x1b4622a5ca18323e0581e46918068140411304317cc0501a06e1c45615c7045e0280d037091304b163c60280d0370e22b0b25822f0140681b84898256ade303161c03e078962791a460110511405b24e0790e0280d0370e82b98d12703b045e4380a0370c12b96d14c83b191b8c8f1907c0b03b0c0340822,0xdc1073203c641d0380c03608028082330983354c83b191b8c8f1907b0c034088288cc2e560237011e060c4e47e8ba380c836096310a6290ca10013386d7d820dc1068323e0681946d100631305319ab041b820d0647c0d0328da200c6260a6334c2002670deb2002670de81002670de71002670df8cb51b8,0x2ec1b87098258962c6849056c106e083e0681c060160721484014051130461a49c11e0c8f91a4601a0441446316ab045d8370e1304b12b56d1e4b9384e3220a22d9898ac9c0fc170701b06e1d05731a24e07608bf05c1c06c1b8659b6572da3810760837041cc80f190740e0300d8200a0208cc260cd5820,0xa03b0c0340982888c30560237011e060c4e47a0e0280c0340b6218c4290c63080122037ac8012203798201220379420122037c832f49525097a380378c191f2348c034088288c62d5c8d2300d0220a2318b52482b60837041f0340e0300b0390a4200a028898230d25608f0647c8d2300d0220a2318b5382,0xdf00d0330bd1c01bc622a4a58323c0501e469180681604c1444317cd0541b06e1c45615c7045e82a0d837091384b163c682a0d8370e22b0b25822f41506c1b8489c256ade303161c03e070942791a460110511405d24e0790e82a0d8370e02b98e12703b045e43a0a8370c12b96e14c83b191b8c8f190780,0x461ac9c11e0c8f91646918068198411444317ab045f12c4dc244e1304ad5bc7020ec106e0839901e320f8160701806c12440140461306929906cc83b191b8c8f1907b0c0340822888c3044009101bde1009101bdf60837041f02c0d0308d23188028098348c2004880deb2004880de60804880de50804880,0x451196611e228696c34bb011b808f4150601a061104630a230647c8b2348c0340cc208a2218bd722c8d2300d033082288862f560837041f02c0d0240e0300e4290b2200a02608c3595823c191f22c8d2300d033082288862f4e08be2589b8489c260962c78b041b820f81606812070180721485910050130,0xb011b808f0447a0a8320d8300d0308823288a31960237011e088f4150641b0601a0611044518d288b065b832f034601a3d2549e4591806810] = true := by decide +kernel
def p0_5 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(7,8),(7,15),(8,16)], x0 ++ [(9,10),(9,13),(9,14),(9,15),(9,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 22 18 p0_5 [0xd1bce2004ad1be01a05c8da0dc3098254ac106e083c091d0240e0300e429080280a22188c33960837041e028fc1a0481c060148401404110c461a4b041b820f02474090380c029080280a22188c336931602b7015e0c8e9124601a0411446598c5cac096e04bc191d2248c034082288cb318b57286a82525,0x90a4200a020898230d64e08f0647c8d2248c034082288c62e5608ba068922709825895ab70e041d820dc1073403c641d0240e0300d8200a0288cc260d25340ec646e323c681ec2b0c034082288cc2d44004ad1b9e2004ad1b9f60837041c0c8f81a0481946d1005013069184004ad1bd64004ad1bd02004a,0x781a340d1f12c4d2248c034082288cb2d8d3160237011f02c0e729cc8360c2208ce0cc60c8f91a449180681045118c5cb91a449180681045118c5cac106e083e06812070180581c852100501044c1186b2b0478323e469124601a041144631727045d034491384c12c4b16385820dc107c0d0240e0300b03,0x41d8c8dc6478c83d85618068104511985c880099c36bc40099c36bec106e0834191f034090328da200a0260d23080099c37ac80099c37a040099c379c40099c37c0340b51b81b461304a97285808dc0478223e0581906c18068184411944519cb011b808f0447c0b0320d8300d030882228ce8cc5832dc19,0x107c0d0240e0300b0390a4200a028898230d65608f0647c8d2248c034082288c62d4e08bb0689227098258962c68b041b820f81a0481c060160721484014051130461ac9c11e0c8f91a449180681045118c5aac11760d1244e1304b12b56d1c083b041b820e64078c83a0481c0601b040140411984c1a4a6,0x4601a0411446590c5ec143d42c046e023c111e0280c8360c0340c2208ca228ce5808dc0478223c0501906c1806818441114674662c196e0cbc0d1a068f094269124601a0411446597459891a5a8d2ec046e023c0501906c1844119c198c191f234892300d0208a2318b57234892300d0208a2318b55820dc,0x8098348c2004778deb2004778de60804778de50804778df00d03046f0700a560837041e048e81207018072148591005010c4619cb041b820f0147e0d0240e0300a42488028086230d25820dc1078123a0481c060148591005010c4619b498b015b80af06474892300d0208a232c86305604b7025e0c8e912,0x98258b202c106e083e068120581c0601c852124401404c1186b270478323e469124601a04114443182b045d4344912c4e1304ad5c07020ec106e0839a01e320e8120701806c16440140461306929a0763237191e340f6158601a0411444617a2004778e0f0804778e0fb041b820e0647c0d0240c2348802,0x5c1906c1806818441114674662c196e0cbc0d18068fc97269124601a0411446597c898b011b808fc1707394e601a061104670a630647c8d2248c03408228886305c8d2248c0340822888630560837041f0340902c0e0300e429092200a02608c3595823c191f234892300d0208a2218c13822ea1a2489627,0x73203c641d0240e0300d8248802808c260d25320ec646e323c641ec2b0c0340822888c3044009101bde1009101bdf60837041a0c8f81a048184691005013069184009101bd64009101bcc1009101bca1009101be01a05e8e00de14c142c046e023c111f82e0c8360c0340c2208ca228ce5808dc0478223f0,0x1045110c5eb91a449180681045110c5eac106e083e068120581c0601c852164401404c1186b2b0478323e469124601a0411444317a7045dc344912c4e1304b163c5820dc107c0d0240b0380c0390a42c88028098230d64e08f0647c8d2248c034082288862f5608bb868922589c26095ab78e041d820dc10,0x581adc0d7c8b2348922e8c20026709eb20026709fc8b2348922d44e04d0a4a560237011e088f4150641b0601a06110465114672c046e023c111e82a0c8360c0340c22088a33a33160cb7065e068c0347a4a934892300d0208a232cc23cc48d2d469760237011e82a0c0340c2208ce14c60c8f91a44918068,0x3449132cdb30cb16345780ef0470c83e4591a449180681b84114466174e2589a2489966d98656ada11a29906cc83b191b8c8f1907b0ac300d0208a2330ba581adc0d7206b5035c0340ba3080099c37ac80099c37a040099c379c40099c37c0340b51b81b458c8dc646cc83c641f22c8d2248c0340ac330ba,0x34892300d0208a2318ba72c722c8d2248c034082288b55b45e08e1907c8b234892300d0208a2330ba4c82f89626892270982572dc240d6a06be4591a44918068174e2589a2489966d964c70e2589a2489966d95cb70470e4591a449180681045116aaf01de08e1907c8b234892300d037082288cc2e9c4b1,0x1c8b234892300d0208a22d8e08bd078962689227098259304570323e4591a449180681045118c5d3983916469124601a0411445ab1a2c117a0f12c4d1244e1304ae608ae0647c8b2] = true := by decide +kernel
def p0_6 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(7,13),(8,15),(8,16),(7,14)], x0 ++ [(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 22 6 p0_6 [0x48f014072148621085118c4618a7041e048f014072148621085118c4618ab001b800f0407c0ea2a8e2380a0300c4320882b08c33960837041e028fc1c0501c8521884118c46192b041b820f024780a0390a4310a23188c316511602b7015e0c8f114471946631165cac096e04bc191e2288e328cc622cb5,0x2c106e083c051f82e0e0280e4290c4210823188c32960837041e] = true := by decide +kernel
def p0_7 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,13),(8,15),(8,16),(7,17),(17,1)], x0 ++ [(7,8),(7,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 22 16 p0_7 [0x6019867174b045f12c4f03b4d0384a1204ae5b85828e81d4551c474152a075154711d054ac05784a138ce52952d154a36a51d920dc906d323ca518980fa168701d85619c6f194aa41b520eca46e523ca41c988f01dc571986e1726a41d948dca4794839311e03b8ae330dc2e44d160237011e729ce2288c5,0x7174ac05b602f81da681c2509ca5325c2c14740ea2a8e23a0b1503a8aa388e82c5602bb045e1284e32b56d14983a0c1b060f03070183a4491c0601b86619c5d2c11744913c0ed340e1284812b96e160c3a075154711d052a81d4551c47414ab015e1284e3294a95345260e8306c183c0c1c060f9164701b8,0x740a55245808ec106e08383058982c0c0780a0388e4290a9334731418360c1e060e0306d538235c11d260e8306c183c0c1c060f01806e198671749c05ae02f81da681c2509ca5325c2c18740ea2a8e23a0ad503a8aa388e82b5602b7045e1284e32c58d158236c11d260e8306c183c0c1c060f01b8601986,0x80c0c0780a0388e429084288cd5820dc10706030301e0280e2390a4210a23356063a131b098e80c7a0d02b96063a131b098e80c740b25818e84c6c263a031d02b58b16023b041b820e0c16260b0301e0280e2390a42a4cd24c5818e84c6c263a031e8340a65818e84c6c263a031d02a96063a131b098e80c,0x45802f8160741a0533d238160741da681c25094ce48e0581d0749a06094ce0581d0749a060954a9994160ed33282c1f050760c37061b320f190780e9300d0310ca290be7a8824702c0e83a4d0304aa54cca0b0769994160f8283b061b830d99078c83c07498068188651485f4143d22922c04760837041c1,0xe0581d06814cb005f02c0e8340a682] = true := by decide +kernel
def p0_8 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,13),(8,15),(8,16),(7,17),(17,6)], x0 ++ [(7,8),(7,14),(17,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 22 6 p0_8 [0x1c4511cc5318c431006211c672c0c6e063a031b018f064700c2388a2330c62e4e063a031b018f064700c2388a2330c62e56803b311e820ec106e0839a01e320f0140721486c14466130652c0c6e063a031b018f49985c89c2c046e023c195e328cc0388a231c8a31560cb7065e068e034788a238ca322cb5,0x5828dc1478083e85a] = true := by decide +kernel
def p0_9 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,13),(8,15),(8,16),(7,17),(17,15)], x0 ++ [(7,8),(7,14),(17,1),(17,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 22 17 p0_9 [0x740e2380a0208a2318a8258d23cc580adc057822bd0609c65190065992b015b80af014700d038ca3310aa308a43060f0f216023b041b820c4c078d239470140711c8521085119c4319cb011b808c199748e729ce2288893250983b1a5b8d2f01960983207394e6196a190b011b808f044700d0388a2328c5,0x888250ce6320ec146e0a30e51e008ec1c0601cc531005018444108694663130760a37051b328f004780c0398a6200a030888210d244c5802dc01780a38070942621546114860c242c196e0cbc045c038ca3310a1314a42f560237011e028fc1e4701807114440140631104219c43e133c64fb001b800f014,0x440140631104519c8391d800dc00780a3d4711c0501045118c5412c692c046e023c191e0388a2200a031888228cd8cc4cc8ec006e003c051ea340e2380a0208a2318a8258d25808dc04780abf0609a271144629566194a66a262c056e02bc115c138ca3200cb3255a03b011b808f064780c0388a2200a031,0x3ca41e0240a03b8ae330dc2e8f944ed139e4004ad139e3004ad139f60837041fe300ce390a431898359393e27689ec20025689eb20025689ea18025689e918025689e87ca27689ee44e04d16023701188b2f19c4511844999a298b015b80af010784e328c81284c422cc97c85808dc0478323f0701807114,0x2288c2208c6218883356803d0419a00ec106e083c0501c472148621085110c6b2c4c74263a031e83d0d4340b42987516823c06590388c32d562c3e86a1a075168711d05731a2c547d0d4340ea2d0e23a0b25b458b0fa1a8681d45a1c47414ca68b151f4350d03a8b4388e82a92d17483c641d520eca46e52,0x3d0d4384b438cae5b4772dcf4350e12d0e3294aa534772dcf4350e12d0e3394a64b45520eca46e523ca41f638090280ee2b8cc370ba4c8cb9882a420b2683404c1a8681685351c299d7606b7035d01ad80d634ebee5b9c05d09c09a2c046e023c051e63a0a4388a23088231886220cd3808f014798e8290e,0x14c6211c4419c6701d940dca0749a3c991e0300ec2b080280d62208a34a3301e03b281b940e9a479323f07018076158401406b110451a5098b265b932f011700eb2acc4298c5290bd1405808dc0478083c271144409426210a64c2430197d4b539490388c32d8e08bee5b9e86a1c25a1c65931a2c117dcb7,0x80c22208434a331600b7005e028e01a070942621026114860ac046e023c041b2328e228894308823108a210863488c82b490b2882e828098330d02d0a6580a2340770144680f8532a14cb80cb6278120661864796aea0b011b808f005784c1388a2204a130c89214cd9c05808dc0478083bc7318c7114443,0x65237291e520f81ec5b1c0481a0501dc571986e174a9c1b4e0ec056e02b3051e060e030700e328cc4290c183c1345808dc0478083c0711444014062128649c0478083c071144401406212864ac046e023c041e8328e2288c2208c4228a8220ce582282c8770450590f925aa496a7203c011e0300c6328802,0x7a168661a05498253341e85a1986815260955048a48c065e529490388c32d5d0b4330d03a8aa388e82b98d1d0b4330d03a8aa388e82c96d1d0b4330d03a8aa388e82994d1d0b4330d03a8aa388e82a92d15483b291b948f290740f62d8e0240a03b8ae330dc2e9648b7245e060e030700ed2b4c4284a42f5,0xd07a168661a053341e85a1a0533d2341e85a198681c25094ce48d0] = true := by decide +kernel
def p0_10 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,13),(8,15),(8,16),(7,17),(17,16)], x0 ++ [(7,8),(7,14),(17,1),(17,6),(17,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 22 17 p0_10 [0x7c0e2380a0208a2318a8258d23cc580adc057822bf0609c65190065992b015b80af018700d038ca3310aa308a42f5f00f216023b041b820c4c078d23b470140711c8521085119c4319cb011b808c199748e729ce2288993248983b1a5b8d2f01960983607394e6196a190b011b808f044700d0388a2328c5,0x888250ce6340ec146e0a30e51e008ec1c0601cc531005018444108694663130760a37051b328f004780c0398a6200a030888210d244c5802dc01780c3807094262154611485ebe42c196e0cbc045c038ca3310a1314a430560237011e028fc1e4701807114440140631104219c441f33c64fb001b800f014,0x5018c441146710e4760037001e028fd1c47014041144631504b1a4b011b808f064780e228880280c62208a336330b323b001b800f0147e8f0388e028082288c62a096349602370118b32f019700cbf0609a2711446294a66a262c056e02bc115c138ca3200cb3255a03b011b808f064780c0388a2200a031,0xde2c046e023c041de398c6388a2218a63108e220ce3380ec906e483a4d1e4c8f018076158401406b110451a51980f01d920dc9074d23c991f8380c03b0ac200a035888228d27cc5932dc997808b80759566214c629486089e2c046e023c041e1388a2204a131085325f2160237011e0c8fc1c0601c451100,0x92d524b53901e008f0180631944014061110421a5198b005b802f018700d0384a131081308a42f560237011e020d9194711444a1844118845108431a4c6415ac859441741404c15868168532c0611a03b80c23407c29950a65c065b1340b0330c323cb57505808dc047802bc2609c451102509864490a66c,0x90012b44e78c012b44e7d820dc107f8c0338e4290c6260d64e5089da27b080095a27ac80095a27a860095a27a460095a27a21289da27b91381345808dc046234bc67114461126668a62c056e02bc041e138ca3204a13108b32612160237011e020f419471144611046211454110672c1141643b82282c87c,0x1b820f0140711c85218842144431acb131b098e80c7a0f4350d02d0a61d45a08f0196c0a230cb558b0fa1a868168551c47415cc68b151f4350d02d0aa388e82c96d162c3e86a1a05a154711d05329a2c547d0d4340b42a8e23a0aa4b45d20f1906d483b291b948f290780b0280ee2b8cc370ba42513b44e7,0xca52a94d1dcb73d0d42d0a138ce52992d0d483b291b948f2907d8e02c0a03b8ae330dc2e93272a620a9082c9a0d01306a1a05a14d470a675d81adc0d7406b60358d3afb96e70174270268b011b808f014698e8290e2288c2208c621888334e023c051a63a0a4388a23088231886220cd5a00f41066803b04,0xdca479483a07b16c70160501e07715c661b85d2a706d383b015b80acc187818380c1c038ca3310a42f5f004d160237011e020f01c451100501884a1927011e020f01c451100501884a192c065fd2f4ed2c0a230cb63822fb96e7a1a85a14271964c68b045f72dcf4350b4284e32b96d1dcb73d0d42d0a138,0xa1b8681526094cd07a1686e1a054982553d229230197b4ad2c0a230cb5742d0dc340ea2a8e23a0ae634742d0dc340ea2a8e23a0b25b4742d0dc340ea2a8e23a0a6534742d0dc340ea2a8e23a0aa4b43520eca46e523ca41f03d8b6380b0280ee2b8cc370ba5922dc917818380c1c03b4ad310a1290c15948,0xd07a1686e1a053341e85a1b86814cf48d07a1686e1a07094253392341e85] = true := by decide +kernel
def p0_11 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,13),(8,15),(8,16),(7,17)], x0 ++ [(7,8),(7,14),(17,1),(17,6),(17,15),(17,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 22 13 p0_11 [0x410760837041cd00f190780a0390a4288cc260d19505340d9a0763237191e340f61cc531985a880095a273c60095a273ec106e083d85618070140721486313069184004ad13d64004ad13d43004ad13d23004ad13f014066172268270b011b808f044700d0388a23288a314e023c111c0340e2288ca228c5,0x95298da8d041d820dc1073403c641e0280e4290a233098346741a003b001b800f04061883c4511c05018062190581306b2c016e00bc0158602f5956749c25098060986419126b4aa2c016e00bc0418980c0c07acab380e1284c1200c4329600b7005e020c4c060603d6559c0709426910050188674e436a3,0x81c2509027294a970d041d820dc1073403c641e0280e4290d8288cc260d26800ec006e003c1018620f11447014060188641604c1acb005b802f0406180bc4511d270942601826414a449ad2a8b005b802f010626030301eb2ace0384a130480310ce5802dc017808313018180f5956701c2509a440140621,0x4d0384a1204ad5b86d2b4d0384a1204a52a54e160837041ec2b0c0380a0200e4290c4210822608c3598323a470140611c45119863172ac11ad80f06470523a4611c4511906e1986316c7045ed2b4d0384a1204b16384e08d5c0783238291d2308e2288dc320cc318b65822f695a681c25090256adc3695a6,0x898230d64e08f064780a0308e2288cc318b95822f695a681c25090256adc2c106e083d85618070140401c852188421044c1186b30647c8e0280c2388a2330c62e558235b01e0c8e0a47c8c2388a2360dc330c62d8e08bda569a07094240962c709c11ab80f06470523e4611c4511b86c1986316cb045ed2b,0x390a4310a93148c34894160837041e13b0ac344e028080390a4310a93148c3487418323c050184711446618c5cb0140611c45119863172b041b820f6158601c050100721486210841130461acac11e0c8f0140611c451198631727045ed2b4d0384a1204b16385820dc107b0ac300e028080390a43108420,0x160837041ec2b0c0380a0200e4290c421098230d25820dc10784a130ce328ce4290cd21098348d4160837041e13b0ac344e028080] = true := by decide +kernel
def p0_12 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,14),(7,15),(8,16),(8,17),(15,1)], x0 ++ [(7,8),(7,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 22 16 p0_12 [0xce2d9608be2589f0769c2509b04095cb68b051ea2a8d8388e02a5a8aa360e2380a9580af0942619ca52a5c2aa46d523b241b920ea54795238a918980fa168601d8561ec652aa06d503b291b948f2a072623c07715c661b85a9aa0765237291e540e4c4780ee2b8cc370b513850d2d869760237011e2288bd,0x80b6c05f83b4e1284d8394a64b45828f51546c1c470162d4551b0711c058ac057608bc25098656adc29307418360c1e060e03074892380c0370cc338b65822e89227c1da709426c102572da2c187a8aa360e2380a56a2a8d8388e0295602bc25098652952a70a4c1d060d8307818380c1f22c8e0370c0330,0xa48b011d820dc107060b13058180f0140611c852142668e628306c183c0c1c060dca7046b823a4c1d060d8307818380c1e0300dc330ce2d9380b5c05f83b4e1284d8394a64b45830f51546c1c47015ad4551b0711c056ac056e08bc25098658b1c2b046d823a4c1d060d8307818380c1e0370c0330ce2d95,0xf0140611c8521084119ab041b820e0c060603c050184721484210466ac0c742636131c818f01b0572c0c742636131c818ec164b031d098d84c72063b056b162c04760837041c182c4c160603c050184721485099a498b031d098d84c72063c06c14cb031d098d84c72063b0552c0c742636131c818ec14a,0x2fc170701b0534522c017e0b8380d829a091e0b8380ed384a1360a66a4782e0e03a4d8344a6782e0e03a4d8344aa754aad52ae0a0ec186e0c3c641f03a4c0340ac310ca290c28288a4782e0e03a4d8344aa754aad52ae0a0ec186e0c3c641f03a4c0340ac310ca290c28a88245245808ec106e0838301818,0x782e0e0360a6580] = true := by decide +kernel
def p0_13 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,14),(7,15),(8,16),(8,17),(15,5)], x0 ++ [(7,8),(7,13),(15,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 22 6 p0_13 [0x1c4511cc5318c431406211c672c0c6e063a031b018f064700e2288c2330c62d4e063a031b018f064700e2288c2330c62d56803b311e820ec106e0839901e320f0140721486c10466130652c0c6e063a031b018f09985a89a2c046e023c195e328cd0388a231c8a2f560cb7065e068e034788a238ca322cb9,0x5828dc1478083e85a] = true := by decide +kernel
def p0_14 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,14),(7,15),(8,16),(8,17),(15,16)], x0 ++ [(7,8),(7,13),(15,1),(15,5)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 22 17 p0_14 [0x740c2380a0208a2318a8258d23cc580adc057822bd0689c65194065992b015b80af014700d038ca32a8c4308a4316300f216023b041b820c4c078d239470140611c8521084119c4319ca1a5d808dc04748ab388a22248b3250983b1a5b8d2f01960983207394e61972190b011b808f044700d0388a2328bd,0x888250ce6320ec146e0a30e51e008ec1c0601cc531005018444108693e63130760a37051b328f004780c0398a6200a030888210d244c5802dc01780a3a070942551886114862c642c196e0cbc045d038ca3204c4314a430560237011e028fc1e4701807114440140631104219c442333be4fb001b800f014,0xa031888228ce41c8ec006e003c051ea308e028082288c62a096349602b7015e022c459704e328c81284c5254cd7cc4cc8ec006e003c051ea340c2380a0208a2318a8258d25808dc04780abf0609a2711445598a6194a66a262c056e02bc115d138ca3280cb3255a03b011b808f064780c0388a2200a031,0x540f0140481dc571986e16c849e7709af20026709af18026709afb041b820ff19c601c85218c4c1ac9ca0f3b84f610013384f590013384f50c013384f48c013384f4424f3b84f6a268270b001b800c45978ce02808024ccd14c5808dc04780838071144401406212864c242c046e023c191f8380c0388a22,0x4060100621504419ab401e820cd00760837041e0280c2390a431084208863596263a131c818f01e86a1686c14c3a8b411e032f112061972b161f4350ea2d0d8388e02b98e162a3e86a1d45a1b0711c0592dc2c587d0d43a8b4360e2380a653858a8fa1a8751686c1c470154970ba81e340eaa0765237291e,0x84b430cae5b8772dcf4350e12d0c3294aa538772dcf4350e12d0c3394a64b85540eca46e523ca81f6380a0240ee2b8cc370b6548a0c8079919521459341a8240d42d0d829a8d14cebb035b81ae80d6c06b1a75f72dce02d84d04e160037001e020f3148741c0501804018854110669c0078083cc521d0701,0x504419c0f01d940dca074d23c991f8380c03b0ac200a035888228d28cc3380eca06e503a4d1e4c8f018076158401406b110451a4f98b265b932f011740eb2ac86310c5290c11445808dc04780838071144401406212864c6430197d4b5394e2240c32e8e08bee5b9e86a1c25a1865931c2c117dcb73d0d43,0x84349f31600b7005e028e01a070942609886114862ac046e023c001b2328e2288c8308823008a200863488ca2a590ae482e82a090330b4360a6580a08a2770141144f84b6a12db8323e0501206618c4696ada0b001b800f005784c1380a0204a130c89214cd9c45800dc0078083a0521d07014060100621,0x91e540f81ec5b1c068140481dc571986e16ca9c1b4e0ec056e02b3051e060e030740e328cc4290c58c01385808dc047808380711444014062128649c04780838071144401406212864ac006e003c041a43a0e0280c0200c4228a8220ce582282c8770450590f925aa496a7203c011e0300c632880280c222,0x61526c1a253301e85a198549b068955148a48c065e5294e2240c32e5d0b4330ea2a8d8388e02b98e1d0b4330ea2a8d8388e02c96e1d0b4330ea2a8d8388e02994e1d0b4330ea2a8d8388e02a92e15503b291b948f2a0740f62d8e0280903b8ae330dc2d9648b7245e060e030740ed2b481310a4305652372,0xc07a168661b053301e85a1b053412301e85a198709426c14cd48c07a1686] = true := by decide +kernel
def p0_15 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,14),(7,15),(8,16),(8,17),(15,17)], x0 ++ [(7,8),(7,13),(15,1),(15,5),(15,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 22 17 p0_15 [0x7c0c2380a0208a2318a8258d23cc580adc057822bf0689c65194065992b015b80af018700d038ca32a8c4308a4306110f216023b041b820c4c078d23b470140611c8521084119c4319c61a5d808dc04748ab388a22648b3248983b1a5b8d2f01960983607394e61972190b011b808f044700d0388a2328bd,0x888250ce6340ec146e0a30e51e008ec1c0601cc531005018444108693e63130760a37051b328f004780c0398a6200a030888210d244c5802dc01780c3a070942551886114860c242c196e0cbc045d038ca3204c4314a431560237011e028fc1e4701807114440140631104219c446133be4fb001b800f014,0xc62208a3388723b001b800f0147e8c2380a0208a2318a8258d2580adc057808b1165c138ca3204a131495335f30b323b001b800f0147e8f0308e028082288c62a096349602370118b32f019700cbf0609a2711446294a66a262c056e02bc115d138ca3280cb3255a03b011b808f064780c0388a2200a031,0x160037001e020f8148741c05018040188541106703c0764837241d348f2647e0e0300ec2b080280d62208a34a130ce03b241b920e93479323c0601d856100501ac44114693e62c996e4cbc045d03acab218c4314a431450160237011e020e01c451100501884a193090b011b808f0647e0e0300e22888028,0x6a925a9c80f004780c0318ca200a030888210d27cc5802dc01780c380681c2509826218452182b011b808f0006c8ca388a2320c2208c022880218d26328a9642bb20ba0a8240ac2d0d829960282289dc0504513e12da84b6e0c8e8140581986311a5ab682c006e003c015e1304e028081284c32248533670,0x99c26bc60099c26bec106e083fc6718072148631306b2728bcee13d84004ce13d64004ce13d43004ce13d23004ce13d1193cee13da89a09c2c006e00311a5e3380a02009333453160237011e020e01c451100501884a193190b001b800f010690e8380a0300803108a2a088339608a0b21dc1141643e49,0xc10780a0308e4290c421082218d65898d84c72063c07a1a85a1b0530ea2d04780cb44581865cac587d0d42d0aa360e2380ae63858a8fa1a85a1546c1c470164b70b161f4350b42a8d8388e02994e162a3e86a168551b0711c05525c2ea078d036a81d948dca479503c0501607715c661b85b23279dc26bc8,0x4e1dcb73d0d42d0a130ce52992e0d503b291b948f2a07d8e0280b03b8ae330dc2d8d2283201e64e5485164d06a090350b4360a6a34533aec0d6e06ba035b01ac69d7dcb7380b61341385800dc00780834c521d07014060100621504419a7001e020d3148741c050180401885411066ad007a0833401d820d,0x503a07b16c70140781607715c661b85b2a706d383b015b80acc187818380c1d038ca3310a43061104e160237011e020e01c451100501884a1927011e020e01c451100501884a192c065fd2f4ed288b030cba3822fb96e7a1a85a14261964c70b045f72dcf4350b4284c32b96e1dcb73d0d42d0a130ca52a9,0x9b06894cc07a1686e1526c1a25541229230197b4ad288b030cb9742d0dc3a8aa360e2380ae638742d0dc3a8aa360e2380b25b8742d0dc3a8aa360e2380a6538742d0dc3a8aa360e2380aa4b83540eca46e523ca81f03d8b6380a02c0ee2b8cc370b65922dc917818380c1d03b4ad204c4290c55948dca479,0xc07a1686e1b053301e85a1b86c14d048c07a1686e1c2509b053352301e85a1b854] = true := by decide +kernel
def p0_16 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,14),(7,15),(8,16),(8,17)], x0 ++ [(7,8),(7,13),(15,1),(15,5),(15,16),(15,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 22 13 p0_16 [0x410760837041cc80f190780a0390a4208cc260d19505320d990763237191e320f61cc531985c880099c26bc60099c26bec106e083d8561c050180721486313069184004ce13d64004ce13d43004ce13d23004ce13f01406616a270268b011b808f044700d0388a23288a2f4e023c111c0340e2288ca228bd,0x95298ea8d041d820dc1073203c641e0280e42908233098346741a003b001b800f04061883c4511c05018042190581306b2c016e00bc0158602f5956749c25098040986419126b4aa2c016e00bc0418980c0c07acab300e1284c1280c4329600b7005e020c4c060603d655980709426910050188674e43aa3,0x9426c1027294a968d041d820dc1073203c641e0280e4290d8208cc260d26800ec006e003c1018620f11447014060108641604c1acb005b802f0406180bc4511d270942601026414a449ad2a8b005b802f010626030301eb2acc0384a1304a0310ce5802dc017808313018180f5956601c2509a440140621,0x4e1284d8204ad5b46d2b4e1284d8204a52a54d160837041ec2b0e0280c0200e4290c4210a22608c3598323a47014071144611986316aac11ad80f06470523a471144611906e198631747045ed2b4e1284d8204b16344e08d5c0783238291d2388a2308dc320cc318ba5822f695a709426c10256ada3695a7,0x898230d64e08f064780a0388a2308cc318b55822f695a709426c10256ada2c106e083d8561c050180401c852188421444c1186b30647c8e0280e2288c2330c62d558235b01e0c8e0a47c8e2288c2360dc330c62e8e08bda569c2509b040962c689c11ab80f06470523e471144611b86c19863174b045ed2b,0x390a4310a13148c34894160837041e93b0ac380a036480390a4310a13148c3487418323c0501c4511846618c5ab014071144611986316ab041b820f61587014060100721486210851130461acac11e0c8f014071144611986316a7045ed2b4e1284d8204b16345820dc107b0ac380a030080390a43108428,0x160837041ec2b0e0280c0200e4290c421098230d25820dc10784a138ca330ce4290cd21098348b4160837041e93b0ac380a036480] = true := by decide +kernel
def p0_17 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,13),(8,14)], x0 ++ [(7,8),(7,13),(7,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 22 6 p0_17 [0x48e010072148621085118c4618a7041e048e010072148621085118c4618ab001b800f0407c0ea2a8e2380a0200c4320882b08c33960837041e028fc180401c8521084118c46192b041b820f02470080390a4210a23188c316511602b7015e0c8e110471946631165cac096e04bc191c2208e328cc622cb5,0x2c106e083c051f82e0c0200e4290c4210823188c32960837041e] = true := by decide +kernel
def p0_18 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,13),(8,17),(17,1)], x0 ++ [(7,8),(7,13),(7,14),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 22 16 p0_18 [0xc0c1c060f9164781b86819c5d2c117c4b13c0ed340c1204a12b96e160a3a075154711d054a81d4551c474152b015c1204e3394a54b45920dc9075323ca518980fa1687f17c701d85619c6f194b291b948f29072623e07e1787715c6e1727291e520e4c47c0fc2f0ee2b8dc2e44d160237011e729ce2288c5,0xa183c0c1c060f81b86819c5d2b016d80be0769a0609027294c970b051d03a8aa388e82c540ea2a8e23a0b1580aec117048138cad5b45260e4306a183c0c1c060e9124781a06e19c5d2c11744913c0ed340c1204a12b96e160c3a075154711d052a81d4551c47414ab015c1204e3294a95345260e4306a183,0xe80c740aa5818e44c6a263a031d02954916023b041b820d0c16260b0301c0200e2390a42a4cd1cc4860d4307818380c1b54e08d7047498390c1a860f03070183e0681b8671749c05ae02f81da68182409ca5325c2c18740ea2a8e23a0ad503a8aa388e82b5602b7045c1204e32c58d158236c11d260e4306,0x7d050f48a48b011d820dc10686030301c0200e2390a4310a233560837041a180c0c070080388e4290c4288cd5818e44c6a263a031e8340ae5818e44c6a263a031d02c960639131a898e80c740ad62c5808ec106e08343058982c0c070080388e4290a933493160639131a898e80c7a0d029960639131a898,0x741a0532c017c0b03a0d029a091600be0581d06814cf48e0581d0769a0609025339238160741f2681825338160741f268182552a6690583b4cd20b07c181d830dc186cd03c681e03e4c0340c4328a42f9ea2091c0b03a0f9340c12a9533482c1da6690583e0c0ec186e0c36681e340f01f2601a062194521,0x38160] = true := by decide +kernel
def p0_19 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,13),(8,17),(17,6)], x0 ++ [(7,8),(7,13),(7,14),(8,14),(17,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 22 6 p0_19 [0x20fa168611047314c6310c401884719cb031b818e80c6c063c191d0388c2208c62e4e063a031b018f064740e230882318b95a00ecc47a083b041b820e68078c8380401c8521b0511984c194b031b818e80c6c063d25c89c2c046e023c195c320cc0388a231c8a31560cb7065e068e0347088238ca322cb5,0x160a37051e] = true := by decide +kernel
def p0_20 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,13),(8,17),(17,15)], x0 ++ [(7,8),(7,13),(7,14),(8,14),(17,1),(17,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 22 17 p0_20 [0x740e2380a0208a2318a8258d244c580adc057822bd0609c65190065992b015b80af014700d038ca3310aa308a43060f11216023b041b820c4c078d239460100711c8521885119c4319cb011b808c199748e729ce2288813250983b1a5b8d2f01960983007394e6196a190b011b808f044700d0388a2328c5,0x888250ce6320ec146e0a30e51e008ec1c0601cc531005018444108694663130760a37051b328f004780c0398a6200a030888210d23cc5802dc01780a38070942621546114860c242c196e0cbc045c038ca3310a1314a42f560237011e028fc1e4701807114440140631104219c3be134464fb001b800f014,0x440140631104519c8391d800dc00780a3d4711c0501045118c5412c692c046e023c191e0388a2200a031888228cd8cc4cc8ec006e003c051ea340e2380a0208a2318a8258d25808dc04780abf0609a271144629566194a669e62c056e02bc115c138ca3200cb3255c03b011b808f064780c0388a2200a031,0x8dca47948380401f8581dc571b85d1f28a1a273c80095a273c60095a273e1a4760837041c0c8fb1c0721484c1ac9c9f14344f610012b44f590012b44f50c012b44f48c012b44f72270268a065d808dc04608cbc4511845199a298b015b80af010784e328c81284c422cc97c85808dc0478323f0701807114,0x798e8290e2288c2208c6218883356803d0419a00ec106e08380401c472148621085110c6b2c4c72263a031e8390c4340bc2987516823c06580308c32d562c3c8621a075178711d05731a2c54790c4340ea2f0e23a0b25b458b0f2188681d45e1c47414ca68b151e4310d03a8bc388e82a92d17483c641d94,0x871964c68b045f72dce4310c12f0e32b96d1dcb7390c4304bc38ca52a94d1dcb7390c4304bc38ce52992d165237291e520fb180401f8581dc571b85d26425cc41521059341a0260c4340bc29a8e14cebb035b81ae80d6c06be6599805d09c09a2c046e023c051e63a0a4388a23088231886220cd3808f014,0xc0418348f318c711444314c621106719c0765037281b268f264780c03b0ac200a035888228d28cc0780eca06e5036691e4c8fc1c0601d856100501ac44114694262c996e4cbc045c03acab310a6314a42f450160237011e020f09c4511025098842993090c065f52d4e5200c230cb63822fb96e721886097,0x1e0300ca31880280c22208434a331600b7005e028e01a070942621026114860ac046e023c041b2328e228894308823108a210863488c82b490b2882e828098310d02f0a6580a2340770144680f8532a14cb80cb6270100661864796aea0b011b808f005784c1388a2204a130c89214cd9c04d48ec046e023,0x3b4ad310a1290bd5948dca479483c07b16c78100601407715c6e174a9c1b4e0ec056e02b3051e060e030700e328cc4290c183c1345808dc0478083c0711444014062128649c0478083c071144401406212864ac046e023c041e8328e2288c2208c4228a8220ce582302c8770460590f925aa496a7403c01,0xbc310d030481299c91a0fc2f0c4340b9304a6683f0bc310d02e4c12aa09149180cbca52900611865abe178621a075154711d05731a3e178621a075154711d0592da3e178621a075154711d05329a3e178621a075154711d05525a2ca46e523ca41c03d8b63c0803f0b03b8ae370ba5922dc917818380c1c,0x1a0fc2f0c4340a6683f0bc340a67a4683f] = true := by decide +kernel
def p0_21 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,13),(8,17),(17,16)], x0 ++ [(7,8),(7,13),(7,14),(8,14),(17,1),(17,6),(17,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 22 17 p0_21 [0x7c0e2380a0208a2318a8258d244c580adc057822bf0609c65190065992b015b80af018700d038ca3310aa308a42f5f011216023b041b820c4c078d23b460100711c8521885119c4319cb011b808c199748e729ce2288913248983b1a5b8d2f01960983407394e6196a190b011b808f044700d0388a2328c5,0x888250ce6340ec146e0a30e51e008ec1c0601cc531005018444108694663130760a37051b328f004780c0398a6200a030888210d23cc5802dc01780c3807094262154611485ebe42c196e0cbc045c038ca3310a1314a430560237011e028fc1e4701807114440140631104219c3c1f34464fb001b800f014,0x5018c441146710e4760037001e028fd1c47014041144631504b1a4b011b808f064780e228880280c62208a336330b323b001b800f0147e8f0388e028082288c62a096349602370118b32f019700cbf0609a2711446294a669e62c056e02bc115c138ca3200cb3255c03b011b808f064780c0388a2200a031,0xa91d808dc04780830691e6318e228886298c4220ce3380ec906e48364d1e4c8f018076158401406b110451a51980f01d920dc906cd23c991f8380c03b0ac200a035888228d27cc5932dc997808b80759566214c629486089e2c046e023c041e1388a2204a131085325f2160237011e0c8fc1c0601c451100,0x492d4e8078023c060194631005018444108694662c016e00bc061c0340e1284c4204c2290bd5808dc047808364651c45112861104621144210c69319056b2165105d050130521a05e14cb0184680ee0308d01f0a65429970196c4c0280cc30c8f2d5d4160237011e00af09827114440942619124299b3789,0x3c80095a273c60095a273d1a4760837041c0c8ff1c0721484c1ac9ca114344f610012b44f590012b44f50c012b44f48c012b44f72270268a065d808dc04608cbc4511845399a298b015b80af010784e328c81284c422cc98485808dc0478083d0651c45118441188451504419cb0460590ee08c0b21f24b5,0xec106e08380401c472148621085110c6b2c4c6a263a031e83d0d4340bc2987516823c065a0208c32d562c3e86a1a05e154711d05731a2c547d0d4340bc2a8e23a0b25b458b0fa1a868178551c47414ca68b151f4350d02f0aa388e82a92d17483c641d948dca479483c0501605e1dc571b85d2128a1a27,0xb73d0d42f08138ca52a94d1dcb73d0d42f08138ce52992d165237291e520fb1c0501605e1dc571b85d264a54c41521059341a0260d4340bc29a8e14cebb035b81ae80d6c06bee5b9c05d09c09a2c046e023c051a63a0a4388a23088231886220cd3808f014698e8290e2288c2208c6218883356803d0419a,0x2b4c4284a430565237291e520e01ec5b1e050100701dc571b85d2a706d383b015b80acc187818380c1c038ca3310a42f5f004d160237011e020f01c451100501884a1927011e020f01c451100501884a192c065fd2f4ed2808230cb63822fb96e7a1a85e10271964c68b045f72dcf4350bc204e32b96d1dc,0xd4340c1204a6724683f0bc350d02e4c1299a0fc2f0d4340b9304aa7a45246032f695a501046196af85e1a8681d4551c47415cc68f85e1a8681d4551c474164b68f85e1a8681d4551c47414ca68f85e1a8681d4551c474154968b291b948f290780f62d8f0280b02f0ee2b8dc2e9648b7245e060e030700ed,0x1a0fc2f0d4340a6683f0bc350d0299e91a0fc2f0] = true := by decide +kernel
def p0_22 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,13),(8,17)], x0 ++ [(7,8),(7,13),(7,14),(8,14),(17,1),(17,6),(17,15),(17,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 22 13 p0_22 [0x1b51a083b041b820f19070080390a4360a2330983465414d03b191b8c8f1a07b0ac398a6330b510012b44e78c012b44e7d820dc1070323d8561c060100721484c1a4610012b44f590012b44f50c012b44f48c012b44fe058172268270b011b808f044700d0388a23288a314e023c111c0340e2288ca228c5,0x14062195298da8d041d820dc1078c8380401c8521b0511984c1a33a0d001d800dc00782030c41e2288e028080310c82c098359600b7005e00ac3017acab3a4e128480304c320c8935a551600b7005e020c4c060603d6559c0709424090062194b005b802f010626030301eb2ace0384a134880280c433a72,0x3695a68182409427294a970d041d820dc1073403c641c0200e4290d8288cc260d26800ec006e003c1018620f11447014040188641604c1acb005b802f0406180bc4511d270942401826414a449ad2a8b005b802f010626030301eb2ace0384a120480310ce5802dc017808313018180f5956701c2509a440,0x2c117b4ad340c1204a12b56e1b4ad340c1204a1294a95385820dc107b0ac380c0200a0390a43108420898230d660c8e91e0581c46110463172ac11ad80f06470523a471184411906e1986316c7045ed2b4d030481284b16384e08d5c0783238291d2388c2208dc320cc318b65822f695a681824094256adc,0x80e4290c4210822608c3593823c191f02c0e230882318b95822f695a681824094256adc2c106e083d8561c060100501c852188421044c1186b30647c8f02c0e230882318b95608d6c0783238291f2388c2208d8370cc318b63822f695a681824094258b1c27046ae03c191c148f91c4611046e1b06618c5b,0x7041e13b0ac344c0200a0390a42a4843348c34894160837041e13b0ac344c0200a0390a42a4843348c3487418323e0581c46110463172e0581c46110463172b041b820f61587018040140721486210841130461acac11e0c8f8160711844118c5c9c117b4ad340c1204a12c58e160837041ec2b0e0300802,0x160837041ec2b0e030080280e4290c421098230d25820dc107c4b138cc320ce4290c433498348d416083] = true := by decide +kernel
def p0_23 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,14),(8,17),(17,1)], x0 ++ [(7,8),(7,13),(7,14),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 22 16 p0_23 [0xc8b23c0dc340ce2d9608be2589f0769b0609025095cb68b051d83a8aa388e02a560ea2a8e2380a9580ae0902619ca52a5c26a46b523b241b920ea54795238a918980fa168601d8561ec652ca46e523ca81c988f81f85e1dc571b85a9ca4795039311f03f0bc3b8ae370b513848d2d469760237011e2288c5,0x307c0dc340ce2d9580b6c05f83b4d830481394a64b45828ec1d4551c470162b075154711c058ac057608b824098656adc29307218350c1e060e030748923c0d0370ce2d9608ba2489f0769b0609025095cb68b061d83a8aa388e029560ea2a8e2380a5580ae09026194a54a9c29307218350c1e060e0307,0x2c0c722635131c818ec14aa48b011d820dc106860b13058180e0100611c852142668e624306a183c0c1c060dca7046b823a4c1c860d4307818380c1f0340dc338b64e02d7017e0ed360c1204e52992d160c3b075154711c056ac1d4551c47015ab015b822e090261962c70ac11b608e9307218350c1e060e,0x245808ec106e08343018180e0100611c8521884119ab041b820d0c0606038040184721486210466ac0c722635131c818f01b0572c0c722635131c818ec164b031c898d44c72063b056b162c04760837041a182c4c1606038040184721485099a498b031c898d44c72063c06c14cb031c898d44c72063b055,0x782e0e0360a65802fc170701b0534122c017e0b8380d8299e91e0b8380ed360c1204a66a4782e0e03e4d8344a6782e0e03e4d8344aa75caad72ae0c0ec186e0c3c681f03e4c0340ac310ca290be7a8824782e0e03e4d8344aa75caad72ae0c0ec186e0c3c681f03e4c0340ac310ca290be8287a45] = true := by decide +kernel
def p0_24 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,14),(8,17),(17,5)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(17,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 22 6 p0_24 [0x20fa168611047314c6310c501884719cb031b818e80c6c063c191d0388c2208c62d4e063a031b018f064740e230882318b55a00ecc47a083b041b820e64078c8380401c8521b0411984c194b031b818e80c6c063c25a89a2c046e023c195c320cd0388a231c8a31560cb7065e068e0347088238ca322cb9,0x160a37051e] = true := by decide +kernel
def p0_25 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,14),(8,17),(17,15)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(17,1),(17,5)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 22 17 p0_25 [0x740c2380a0208a2318a8258d244c580adc057822bd0689c65194065992b015b80af014700d038ca32a8c4308a43060f11216023b041b820c4c078d239460100611c8521884119c4319c91a5d808dc04748ab388a22048b3250983b1a5b8d2f01960983007394e61972190b011b808f044700d0388a2328c5,0x888250ce6320ec146e0a30e51e008ec1c0601cc531005018444108694663130760a37051b328f004780c0398a6200a030888210d23cc5802dc01780a3a070942551886114860c242c196e0cbc045d038ca3204c4314a42f560237011e028fc1e4701807114440140631104219c3be134464fb001b800f014,0x440140631104519c8391d800dc00780a3d4611c0501045118c5412c692c046e023c191c0388a2200a031888228cd8cc4cc8ec006e003c051ea340c2380a0208a2318a8258d25808dc04780abf0609a2711445598a6194a669e62c056e02bc115d138ca3280cb3255c03b011b808f064780c0388a2200a031,0x8dca47950380401f8581dc571b85b1f28a1c26bc80099c26bc60099c26be1a4760837041a0c8fb1c0721484c1ac9c9f14384f610013384f590013384f50c013384f48c013384f6a2682709065d808dc04608cbc4511464119a298b015b80af010704e328c81284c422cc97c85808dc0478323f0701807114,0x798a43a0e2288c2208c6218883356803d0419a00ec106e083804018472148621084110c6b2c4c722639031e0390c4360bc2987516823c06580308c32e562c3c8621b075178711c05731c2c54790c4360ea2f0e2380b25b858b0f21886c1d45e1c47014ca70b151e4310d83a8bc388e02a92e17503c681d94,0x861964c70b045f72dce4310c12f0c32b96e1dcb7390c4304bc30ca52a94e1dcb7390c4304bc30ce52992e165237291e540fb180401f8581dc571b85b26425f621521459341a8240c4360bc29a8d14cebb035b81ae80d6c06be6599805b09a09c2c046e023c051e6290e8388a23088231886220cd3808f014,0xc0418348f318c711444314c621106719c0765037281b268f264780c03b0ac200a035888228d28cc0780eca06e5036691e4c8fc1c0601d856100501ac44114694262c996e4cbc045d03acab218c4314a42f450160237011e020e09c4511025098842993090c065f52d4e5200c230cba3822fb96e721886097,0x4780c0328c6200a030888210d28cc5802dc01780a380681c2509826218452182b011b808f0106c8ca388a2250c2208c422884218d22328a9642b920ba0a8240c4360bc29960302289dc0604513e12da84b6e0c8f01005818c4696ada0b011b808f005784c1388a2204a130c89214cd9c04d48ec046e023,0x740ed2b481310a42f565237291e540f01ec5b1e040180501dc571b85b2a706d383b015b80acc147818380c1d038ca3310a43060f04e160237011e020e01c451100501884a1927011e020e01c451100501884a192b011b808f010728e8388a2308823108a2a088339608c0b21dc1181643e496a925a9d00f,0xfc2f0c4360c1204a66a4603f0bc310d82e4d129980fc2f0c4360b9344aa8245246032f294a4018461972f85e1886c1d4551c47015cc70f85e1886c1d4551c470164b70f85e1886c1d4551c47014ca70f85e1886c1d4551c470154970b291b948f2a0700f62d8f0200fc2c0ee2b8dc2d9648b7245e060e03,0x603f0bc310d829980fc2f0d8299e918] = true := by decide +kernel
def p0_26 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,14),(8,17),(17,16)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(17,1),(17,5),(17,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 22 17 p0_26 [0x7c0c2380a0208a2318a8258d244c580adc057822bf0689c65194065992b015b80af018700d038ca32a8c4308a42f5f011216023b041b820c4c078d23b460100611c8521884119c4319c51a5d808dc04748ab388a22448b3248983b1a5b8d2f01960983407394e61972190b011b808f044700d0388a2328c5,0x888250ce6340ec146e0a30e51e008ec1c0601cc531005018444108694663130760a37051b328f004780c0398a6200a030888210d23cc5802dc01780c3a07094255188611485ebe42c196e0cbc045d038ca3204c4314a430560237011e028fc1e4701807114440140631104219c3c1f34464fb001b800f014,0x5018c441146710e4760037001e028fd1847014041144631504b1a4b011b808f064700e228880280c62208a336330b323b001b800f0147e8f0308e028082288c62a096349602370118b32f019700cbf0609a2711446294a669e62c056e02bc115d138ca3280cb3255c03b011b808f064780c0388a2200a031,0xa91d808dc04780830691e6318e228886298c4220ce3380ec906e48364d1e4c8f018076158401406b110451a51980f01d920dc906cd23c991f8380c03b0ac200a035888228d27cc5932dc997808ba07595643188629486089e2c046e023c041c1388a2204a131085325f2160237011e0c8fc1c0601c451100,0x2d524b53a01e008f01806518c4014061110421a5198b005b802f018700d0384a1304c4308a42f560237011e020d9194711444a1844118845108431a4c65152c85764174150481486c178532c0604513b80c08a27c25b5096dc191c0280b03188d2d5b4160237011e00af09827114440942619124299b3789,0x9af20026709af18026709af4691d820dc1068323fc701c8521306b2728450e13d84004ce13d64004ce13d43004ce13d23004ce13da89a09c24197602370118232f114453904668a62c056e02bc041c138ca3204a13108b32612160237011e020e51d071144611046211454110672c1181643b82302c87c9,0x66803b041b820e0100611c85218842104431acb131a898e40c780f4350d82f0a61d45a08f0196808230cb958b0fa1a86c178551c47015cc70b151f4350d82f0aa388e02c96e162c3e86a1b05e154711c05329c2c547d0d4360bc2a8e2380aa4b85d40f1a0765237291e540f0140581787715c6e16c84a287,0x772dcf4350bc204c3294aa538772dcf4350bc204c3394a64b85948dca479503ec70140581787715c6e16c99295d885485164d06a090350d82f0a6a34533aec0d6e06ba035b01afb96e7016c268270b011b808f014698a43a0e2288c2208c621888334e023c051a6290e8388a23088231886220cd5a00f410,0x3b4ad204c4290c15948dca479503807b16c78140401c07715c6e16ca9c1b4e0ec056e02b3061e060e030740e328cc4290bd7c01385808dc047808380711444014062128649c04780838071144401406212864b0197f4bd3b4a0208c32e8e08bee5b9e86a178409865931c2c117dcb73d0d42f08130cae5b8,0xbc350d830481299a9180fc2f0d4360b9344a6603f0bc350d82e4d12a9e9149180cbda56940411865cbe1786a1b075154711c05731c3e1786a1b075154711c0592dc3e1786a1b075154711c05329c3e1786a1b075154711c05525c2ca46e523ca81e03d8b63c0a02c0bc3b8ae370b65922dc917818380c1d0,0x603f0bc350d829980fc2f0d4360a67a4603f0] = true := by decide +kernel
def p0_27 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,14),(8,17)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(17,1),(17,5),(17,15),(17,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 22 13 p0_27 [0x1d51a083b041b820f19070080390a436082330983465414c83b191b8c8f1907b0ac398a6330b910013384d78c013384d7d820dc1068323d8561c060100721484c1a4610013384f590013384f50c013384f48c013384fe05816a270268b011b808f044700d0388a23288a314e023c111c0340e2288ca228c5,0x14062195298ea8d041d820dc1078c8380401c8521b0411984c1a33a0d001d800dc00782030c41e2288e028080210c82c098359600b7005e00ac3017acab3a4e128480204c320c8935a551600b7005e020c4c060603d655980709424094062194b005b802f010626030301eb2acc0384a134880280c433a72,0x3695a6c182409427294a968d041d820dc1073203c641c0200e4290d8208cc260d26800ec006e003c1018620f11447014040108641604c1acb005b802f0406180bc4511d270942401026414a449ad2a8b005b802f010626030301eb2acc0384a1204a0310ce5802dc017808313018180f5956601c2509a440,0x2c117b4ad360c1204a12b56d1b4ad360c1204a1294a95345820dc107b0ac380c0200a0390a43108428898230d660c8e91e0581c4611046316aac11ad80f06470523a471184411906e198631747045ed2b4d830481284b16344e08d5c0783238291d2388c2208dc320cc318ba5822f695a6c1824094256ada,0x80e4290c4210a22608c3593823c191f02c0e230882318b55822f695a6c1824094256ada2c106e083d8561c060100501c852188421444c1186b30647c8f02c0e230882318b55608d6c0783238291f2388c2208d8370cc318ba3822f695a6c1824094258b1a27046ae03c191c148f91c4611046e1b06618c5d,0x7041e93b0ac364c0200a0390a4284843348c34894160837041e93b0ac364c0200a0390a4284843348c3487418323e0581c4611046316ae0581c4611046316ab041b820f61587018040140721486210851130461acac11e0c8f8160711844118c5a9c117b4ad360c1204a12c58d160837041ec2b0e0300802,0x160837041ec2b0e030080280e4290c421098230d25820dc107c4b138cc320ce4290c433498348b416083] = true := by decide +kernel
def p0_28 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,10),(9,15)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 22 12 p0_28 [0xb051b828f394e601a061104608e03314c609a254ac146e0a3c181f22c8e0300b0398a6200a02109433960a37051e0a0fd1e4591c06012073100501084a1a4b051b828f0607c8b2380c02c0e6200a02109433693160a37051e0a8f9966601a0611046511460ac186e0c3c161f32ccc0340c2208ca228bd828,0x7916470180581c853100501acb801d8c0dc607070b0311f03c8b2344ad358351818b00c5f22c8c034082288bd5060d83063603c0c18060f4180681906e198411446719cc78a0c1b060c5c07818300c1e8300d0370c833082288ce3396f154836a41d948dca466823ca41c988f418068198411444e19c278,0xdc33082288ce218ce63c0b80f0247a0f22a098300d0370c833082288ce218ce5bc5520eca46e5233411e520f41504c18068198411444e19c7041e0e8c0747b0ce2c0d0308d2318802809835960eb7075c03ad01d7a0c0340cc3345304f160a37051e0a8e41b0601a06110445183180b801d8c0dc6060623e,0x1138671c10783a301d1ec3c0ce340c2348c6200a0260d6583adc1d700eb4075e8300d0330cd14c13c5828dc14782a3906c180681844111460ca02c146e0a390781e4591c0601607314c40140421acb051b828e49e07916458122449086b06a30187cc99300d020ca3208bd0d80f0247a0f22a098300d0320,0x44119445182b051b828ec1e07916470180581cc53100501086b2c146e0a3b2781e45916048932421ac1a8c061b32e4c03408328c822f43603c091e82a0b22e0c0340c8370cc208a2338863398f02e03c091e82a0b22e0c0340dc320cc208a2338863396f0d483b291b948cd0479483d054170601a0661045,0x444319c8981d822f695a78962489c26095cb98b031b818e00c68063c131a098c04c7ccb334cc0340be3cc5342d9a17632b7195e060c0307b4c03408328cbe30801a5e27ac801a5e2798201a5e2794201a5e27e82a0c0340cc3384f053160a37051e0a8e41b0601a06110465114609c14782a3906c1806818,0x6048f4150791646918068198411] = true := by decide +kernel
def p0_29 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,10),(9,16)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 22 12 p0_29 [0xb061b830f394e601a0611045e8de3314c609a254ac146e0a3c181f22c8e030090398a6200a02109433960a37051e0a0fd1e4591c06016073100501084a1a4b051b828f0607c8b2380c0240e6200a02109433693160a37051e0a8f9966601a0611046511460ac186e0c3c161f32ccc0340c2208ca228bd7a8,0x7916470180581c853100501acb801d8a0dc507070b0311f03c8b2304ad358351818b00c5f22c8c034082288c15060d83063603c0c18060e4180681d06e198411446719cc80a0c1b060c5c07818300c1c8300d0370e833082288ce33970154836a41d948dca466823ca41d188e418068198411444e19c280,0xdc33082288ce218ce6400b80f024720f222098300d0370e833082288ce218ce5c05520eca46e5233411e520e41104c18068198411444e19c7041e0e8c0747b0c62c090308d2338802809835960eb7075c03ad01d720c0340cc33453050160c37061e0b0e41b0601a0611044517b178b801d8a0dc5060623e,0x1138671c10783a301d1ec3c0c6240c2348ce200a0260d6583adc1d700eb4075c8300d0330cd14c1405830dc18782c3906c18068184411145ec9e2c146e0a390781e4591c0601607314c40140421acb051b828e49e07916458102449086b06a30147cc99300d020ca3208c10d80f024720f222098300d03a0,0x4411944517ab051b828ec1e07916470180581cc53100501086b2c146e0a3b2781e45916040932421ac1a8c051b32e4c03408328c823043603c091c8220b22e0c0340e8370cc208a2338863399002e03c091c8220b22e0c0340dc3a0cc208a233886339700d483b291b948cd04794839044170601a0661045,0x444319c4981d822f695a78962689c26095cb98b031b818e00c68063c131a098c04c7ccb324cc0340c23cc5342d9a17632b7195e060c0306b4c03408328cc230801a6027ac801a602798201a602794201a6027c8220c0340cc33850053160c37061e0b0e41b0601a061104651145e9c18782c3906c1806818,0x6048e4110791644918068198411] = true := by decide +kernel
def p0_30 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,10),(9,17)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,15),(9,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 22 12 p0_30 [0xb051b828f394e601a061104648e43314c609a254ac146e0a3c181d2248e0300b0398a6200a02109433960a37051e0a0fd1a4491c06012053100501084a1a4b051b828f06074892380c02c0a6200a02109433693160a37051e0a8e9926601a0611046511464ac186e0c3c161d324cc0340c2208ca228c5928,0x88f81a4491c06016073148401406b2e00763037181a1c2c0c47c0d2248d92b4d60d46062c03174892300d0208a2315218350c18d80f03060183f0601a06c1b8661045119c6732224306a1831701e060c0307e0c0340dc360cc208a2338ce5c45948dca466823ca41c988fc1f85e18068198411444e19c288,0xc1b8661045119c4319cc881701e048fc11069170601a06e1b0661045119c4319cb88b291b948cd0479483f0441f85c18068198411444e19cb041b820e164783a301d1ec3c090308d2200a0260d6583adc1d700eb4075f8300d0330cd14c1445828dc14782a3906c180681844111464be42e0076303718181,0x9c33960837041c2c8f074603a3d8781a0611a4401404c1acb075b83ae01d680ebf0601a06619a298288b051b828f054720d8300d030882228c98485828dc14720f034892380c02c0e6298802808435960a37051c13c0d2248b020499210d60d46030c49a6601a0419464118a1b01e048fc11069170601a06,0x44119445192b051b828ec1e06912470180581cc53100501086b2c146e0a3a2781a44916048932421ac1a8c061a924cc03408328c823143603c091f82a0b8248c0340d8370cc208a2338863399102e03c091f82a0b8248c0340dc360cc208a233886339711652372919a08f2907e0a82e0bc300d033082288,0x2288863391303b045ed2b4b134491384c12b973160637031c018d00c7826341318098f99a6499806818c898a685d8cadc657818300c1ed2b4c03408328cc630801a6227ac801a622798201a622794201a6227f82e0c0340cc33851053160a37051e0a8e41b0601a06110465114649c14782a3906c1806818,0xc091f82e0f234892300d03308] = true := by decide +kernel
def p0_31 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,10),(9,18)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,15),(9,16),(9,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 22 12 p0_31 [0xb061b830f394e601a061104628e23314c609a254ac146e0a3c181d2248e030090398a6200a02109433960a37051e0a0fd1a4491c06016053100501084a1a4b051b828f06074892380c0240a6200a02109433693160a37051e0a8e9926601a0611046511464ac186e0c3c161d324cc0340c2208ca228c58a8,0x88f81a4491c06016073148401406b2e00762837141a1c2c0c47c0d2248c92b4d60d46062c03174892300d0208a2325218350c18d80f03060183b0601a07c1b8661045119c6732424306a1831701e060c030760c0340dc3e0cc208a2338ce5c85948dca466823ca41d188ec1f85e18068198411444e19c290,0xc1b8661045119c4319cc901701e048ec11069130601a06e1f0661045119c4319cb90b291b948cd0479483b0441f84c18068198411444e19cb041b820e1a4783a301d1ec2c090308d2200a0260d6583adc1d700eb4075d8300d0330cd14c1485830dc18782c3906c180681844111462be22e0076283714181,0x9c33960837041c348f074603a3d8581a0611a4401404c1acb075b83ae01d680ebb0601a06619a298290b061b830f058720d8300d030882228c58445828dc14720f034892380c02c0e6298802808435960a37051c13c0d2248b020489210d60d46028c49a6601a041946411921b01e048ec11069130601a07,0x4411944518ab051b828ec1e06912470180581cc53100501086b2c146e0a3a2781a44916048912421ac1a8c051a924cc03408328c823243603c091d82a098248c0340f8370cc208a2338863399202e03c091d82a098248c0340dc3e0cc208a233886339721652372919a08f290760a8260bc300d033082288,0x2288863389303b045ed2b4f134491384c12b973160637031c018d00c7826341318098d99a649980681948986685d8cadc657818300c1ed2b4c03408328cca30801a6427ac801a642798201a642794201a6427d8260c0340cc33852053160c37061e0b0e41b0601a06110465114629c18782c3906c1806818,0xc091d8260b234892300d03308] = true := by decide +kernel
def p0_32 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,10),(9,19),(10,15)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,15),(9,16),(9,17),(9,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_32 : verifyLeaf 22 10 p0_32 [0x37181cca2e0e160623a079164529ac1a8c0c58062f9164601a0411445ea8306c1831b01e060c0307a0c0340c8370cc208a2338ce63c5060d83062e03c0c18060f4180681b864198411446719cb78aa81b540eca46e5233411e540e4c47a0c0340cc208a2270ce13c5052d829760a37051c0340c2208c11c0,0xa8260c0340dc320cc208a2338863396f15503b291b948cd0479503d054130601a06610451138671c10783a301d1ec338b0340c2348c6200a0260d6583adc1d700eb4075e8300d0330cd14c13c5828dc14782a3b064180681844111460c602e007630371818188e81e4591c0601207214c401406b2e007630,0x318802809835960eb7075c03ad01d7a0c0340cc3345304f160a37051e0a8ec190601a06110445183280b051b828e41a07916470180481cc53100501086b2c146e0a392681e45912048912421ac1a8c061f3264c03408328c822f43603c091e83c8a8260c0340c8370cc208a2338863398f02e03c091e83c8,0x1207314c40140421acb051b828ec9a079164481224c9086b06a30186ccb9300d020ca3208bd0d80f0247a0a82c8b8300d0320dc33082288ce218ce63c0b80f0247a0a82c8b8300d0370c833082288ce218ce5bc3540eca46e5233411e540f41505c18068198411444e19c7041e0e8c0747b0f0338d0308d2,0x72e62c0c6e0638031a018f04c682630131f32ccd3300d02f8f314c8b6645d8cadc657818300c1ed300d020ca32f8c2006a789eb2006a789e60806a789e50806a789fa0a8300d0330ce13c14c5828dc14782a3b0641806818441194451827051e0a8ec190601a0611046511460ac146e0a3b0681e4591c060,0x18123d0541e4591a4601a0661045110c6722a07608bda569e258922709825] = true := by decide +kernel
def p0_33 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,10),(9,19),(10,16)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,15),(9,16),(9,17),(9,18),(10,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_33 : verifyLeaf 22 10 p0_33 [0x37141caa2e0e160623a079164529ac1a8c0c58062f9164601a04114460a8306c1831b01e060c030720c0340e8370cc208a2338ce6405060d83062e03c0c18060e4180681b874198411446719cb80aa81b540eca46e5233411e540e8c4720c0340cc208a2270ce1405052d829760c37061c0340c2208bd1bc,0x88260c0340dc3a0cc208a2338863397015503b291b948cd04795039044130601a06610451138671c10783a301d1ec318b0240c2348ce200a0260d6583adc1d700eb4075c8300d0330cd14c1405830dc18782c3b06418068184411145ec5e2e007628371418188e81e4591c0601207214c401406b2e007628,0x338802809835960eb7075c03ad01d720c0340cc33453050160c37061e0b0ec190601a0611044517b278b051b828e41a07916470180481cc53100501086b2c146e0a392681e45912040912421ac1a8c051f3264c03408328c823043603c091c83c888260c0340e8370cc208a2338863399002e03c091c83c8,0x1207314c40140421acb051b828ec9a079164481024c9086b06a30146ccb9300d020ca3208c10d80f024720882c8b8300d03a0dc33082288ce218ce6400b80f024720882c8b8300d0370e833082288ce218ce5c03540eca46e5233411e540e41105c18068198411444e19c7041e0e8c0747b0f031890308d2,0x72e62c0c6e0638031a018f04c682630131f32cc93300d0308f314c8b6645d8cadc657818300c1ad300d020ca3308c2006a809eb2006a809e60806a809e50806a809f2088300d0330ce14014c5830dc18782c3b06418068184411944517a7061e0b0ec190601a061104651145eac146e0a3b0681e4591c060,0x1812390441e459124601a0661045110c6712a07608bda569e2589a2709825] = true := by decide +kernel
def p0_34 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,10),(9,19)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,15),(9,16),(9,17),(9,18),(10,15),(10,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_34 : verifyLeaf 22 13 p0_34 [0xdc607348b43858188e81a44914a6b06a30316018ba449180681045118a90c1a860c6c07818300c1f8300d0360dc33082288ce339911218350c18b80f03060183f0601a06e1b0661045119c672e22ca46e5233411e540e4c47e0fc2f0c0340cc208a2270ce1444852d429760a37051c0340c2208c91c88a8,0x45c180681b86c198411446710c672e22ca46e5233411e540fc1107e170601a06610451138672c106e0834591e0e8c0747b0f0240c2348802809835960eb7075c03ad01d7e0c0340cc33453051160a37051e0a8ec190601a06110445192f90b801d8c0dc6060623a06912470180481cc52100501acb801d8c,0x9100501306b2c1d6e0eb8075a03afc18068198668a60a22c146e0a3c151d8320c0340c22088a32612160a37051c8340d2248e030090398a6200a0210d65828dc14704d034892240812648435835180c3126998068106519046286c078123f0441a45c180681b06e198411446710c6732205c078123f0441a,0x7314c40140421acb051b828e89a069124481224c9086b06a30186a493300d020ca3208c50d80f0247e0a82e092300d0360dc33082288ce218ce6440b80f0247e0a82e092300d0370d833082288ce218ce5c45948dca466823ca81f82a0b82f0c0340cc208a2270ce5820dc1068b23c1d180e8f61e0681846,0x5cc5818dc0c700634031e098d04c60263e669926601a06322629917632b7195e060c0307b4ad300d020ca3318c2006a889eb2006a889e60806a889e50806a889fe0b8300d0330ce14414c5828dc14782a3b0641806818441194451927051e0a8ec190601a0611046511464ac146e0a3b0681a4491c060120,0xd43063603c0c18060ec180681f06e198411446719cc9090c1a860c5c07818300c1d8300d0370f833082288ce339721652372919a08f2a074623b07e178601a06610451138670a424296a14bb061b830e01a061104628e249430247e0b83c8d2248c0340cc208a2218ce4540ec117b4ad2c4d1244e1304ae,0x330822889c33960837041a348f074603a3d858120611a4401404c1acb075b83ae01d680ebb0601a06619a298290b061b830f058760c8300d030882228c57c45c00ec506e2830311d034892380c0240e629080280d65c00ec506e2839645a1c2c0c4740d2248a5358351818b00c5d2248c034082288c9486,0x90601a0611044518b088b051b828e41a06912470180481cc53100501086b2c146e0a382681a44912040912421ac1a8c0518934cc03408328c823243603c091d8220d2260c0340f8370cc208a2338863399202e03c091d8220d2260c0340dc3e0cc208a233886339721652372919a08f2a0760883f098300d,0x106519046486c078123b05413049180681f06e198411446710c6732405c078123b05413049180681b87c198411446710c672e42ca46e5233411e540ec1504c178601a06610451138672c106e0834691e0e8c0747b0b0340c2348802809835960eb7075c03ad01d760c0340cc33453052160c37061e0b0ec1,0xaf03060183da569806810651994610035484f590035484f304035484f284035484fb04c18068198670a40a62c186e0c3c161d8320c0340c2208ca228c53830f058760c8300d0308823288a31560a37051d8340d2248e030090398a6200a0210d65828dc14744d034892240912248435835180a3524998068,0xec646e323c641c8360ec2b0922c8cc2e9606b7035d01ad80d720d82e8c20026709eb20026709ea18026709e918026709f20d82d44e04d104d12a58123b04c16469124601a0661045110c6712a07608bda569e26892270982572e62c0c6e0638031a018f04c682630131b334c93300d0329130cc8bb195b8c,0xaf01de08e190720d8388a230882370922c8cc2e92c2b9a15e1284c1204c32c58d15e03bc11c320e41b071144611046e124591985d25857342bc2509824098656ada11a2c646e3236641e320e41b07114461104561985d2c0d6e06bc45118441174610013386f590013386fc4511844116a370368a641b320,0x2c117a0f1344e1284c1204ae608ae064720d8388a230882248b2318ba72c48360e2288c2208922c8b55b45e08e190720d8388a230882248b2330ba4c82f89a27094260902572dc280d6c06b906c1c451184411749615cd0af0942609025931c25857342bc2509824095cb70470906c1c451184411245916a,0x120d8388a230882248b22d8e08bd0789a2709426090259304570323906c1c451184411245918c5d398241b07114461104491645ab1a] = true := by decide +kernel
def p0_35 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,13)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_35 : verifyLeaf 22 13 p0_35 [0x12b46f590012b46fc451184411985c8da0dc309426090252ac106e083c091e0280c0200e4290c4210a22188c33960837041e028fc1c050180401c8621084110c461a4b041b820f024780a030080390c4210a22188c336931602b7015e0c8f1144611046598c5cac096e04bc191e2288c2208cb318b5724,0x248962c70b041b820e81c05018040120721486210841130461ac9c11e0c8e91c4511844119863172b045d0384a130481244ad5b87020ec106e0839a01e320f0140601006c1884214466130692c646e323c681ec388a230882330b510012b469788012b4697d808dc0462723e07b16c6b12c611044319c61,0x2a070d03c0501a0621b85712a070d03c0501a0621b86895cc592508a81c340f0140681886615c8a81c340f014068188661a2573164543d43064748e2288c2208cc318b952388a230882330c62e560837041d0380a030080240e4290c4210822608c3595823c191d2388a230882330c62e4e08ba070942609,0x3014071154c0501c45545430140711544a81a340f0140681a86e15c4a81a340f0140681a86e1a25731649422a068d03c0501a06a1985722a068d03c0501a06a1986895cc59151050c0501c4551] = true := by decide +kernel
def p0_36 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,14)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_36 : verifyLeaf 22 12 p0_36 [0x108428898230d64e08f064748e2288c2208cc318b55822ec1c2509824092256ada3810760837041cc80f190780a030080360c4210823309834963237191e320f61c451184411985cac046e023c0c1a060c4e4780f62d8d6258c2208a6338c2002670deb2002670df88a230882330b51b81b461284c1204a5,0x10dc304ae62c9284540e1a07a0a8360c4330ae4540e1a07a0a8360c4330c12b98b22a1ea18323a471144611046618c5aa91c451184411986316ab041b820e81c05018040120721486210851130461acac11e0c8e91c451184411986316a7045d8384a130481244b16345820dc10740e0280c020090390a43,0x1a0a8388aa682a0e22aa2a1a0a8388aa2540d1a07a0a8360d4370ae2540d1a07a0a8360d4370c12b98b24a115034681e82a0d8350cc2b915034681e82a0d8350cc304ae62c8a8828682a0e22a895038681e82a0d8310dc2b895038681e82a0d83] = true := by decide +kernel
def p0_37 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,15),(9,17)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_37 : verifyLeaf 22 13 p0_37 [0x89701cd80d7046d823c191f2388a230882318ba44c0e160740c4330c1344b144c0e160740c4330c1344ad62c62398a944c0e160780e8310cc340d82b913038581e03a0c4330d0360b244c0e160780e8310cc340d82b58b1602b7015e0c8f1144611046598c5cac096e04bc191e2288c2208cb318b57286a8,0x46d823c191f2388a230882318b644c0e160760c4330c1344b144c0e160760c4330c1344ad62c62398a972844c0e160740c4330b244c0e160710cc38cb26b044c0e160740c4330ad42c0e81886615a8981c2c0e8188661c459226070b03a06219856b96226070b03a062198711648981c2c0e21987195ad5,0x886618441194451a48161f32ccd324cc0340c4330c2208ca228cda309ac62c62398a9662a513038581d8310cc2c913038581d8310cc2c4b26b044c0e160760c4330ad42c0ec1886615a8981c2c0ec188661c459226070b03886615ae588981c2c0ec188661c459226070b03b0621985895ad589701cd80d7,0xe2288c2208b82d875113038581c4330c1344b140a8f996669926601a06219861104651146920587ccb334c93300d0310cc308823288a3366c28b1502326018b00f916469124601a0441045118c431ac9701cd80ce0461c036b01f2388a230882260b61d444c0e160710cc304d12c502a3e6599a649980681,0x124601a0441045118c431ac9b01cb80ce0461c036701b2388a2308822e0b61d4a305408c98062c03e4591a44918068110411446310c6b26c072e0338118700d9c07c8e2288c2208982d87526c113038581c4330c1344ad3408c98062c03e4591a44918068110411446310c6b25c07360338118700dac06c8,0x2208c62d9cc1ac113038581c4330ad9ac4e08e0647c8b2388a230882330c62d913038581f12c4c4330ad72c4e08e0647c8b2388a230882330c62e913038581f12c4c4330ad608ae0647c8b2388a230882318ba6092e0647c8b2388a230882318b572c6ac44c0e160710cc304d12c8d02326018b00f916469,0x44c0e160710cc2b913038581c4330b244c0e1606c4c4330b273044c0e1606c4c4330b24e08f04970323e4591c4511844118c5b398358226070b03886615b4588981c2c0e219859226070b03e26219859398226070b03e2621985927047824b8191f22c8e2288c] = true := by decide +kernel
def p0_38 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,15)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14),(9,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_38 : verifyLeaf 22 15 p0_38 [0x1cd80d7046d823c191f2388a230882318ba24c0e160740c4370c1344b124c0e160740c4370c1344ad62c22398a924c0e160780e8310dc340d82b893038581e03a0c4370d0360b224c0e160780e8310dc340d82b58b1602b7015e0c8f1144611046598c5cac096e04bc191e2288c2208cb318b57286a8924,0xd823c191f2388a230882318b624c0e160760c4370c1344b124c0e160760c4370c1344ad62c22398a972824c0e160740c4370b224c0e160710dc38cb26b024c0e160740c4370ad42c0e81886e15a4981c2c0e81886e1c459126070b03a0621b856b96126070b03a0621b8711644981c2c0e21b87195ad5897,0x618441194451a48161f32ccd324cc0340c4330c2208ca228cda309ac62c22398a9662a493038581d8310dc2c893038581d8310dc2c4b26b024c0e160760c4370ad42c0ec1886e15a4981c2c0ec1886e1c459126070b03886e15ae584981c2c0ec1886e1c459126070b03b0621b85895ad589701cd80d7046,0x88c2208b82d875093038581c4370c1344b140a8f996669926601a06219861104651146920587ccb334c93300d0310cc308823288a3366c28b1502326018b00f916469124601a0441045118c431ac9701cd80ce0461c036b01f2388a230882260b61d424c0e160710dc304d12c502a3e6599a649980681886,0x601a0441045118c431ac9b01cb80ce0461c036701b2388a2308822e0b61d4a305408c98062c03e4591a44918068110411446310c6b26c072e0338118700d9c07c8e2288c2208982d87526c093038581c4370c1344ad3408c98062c03e4591a44918068110411446310c6b25c07360338118700dac06c8e22,0x8c62d9cc1ac093038581c4370ad9ac4e08e0647c8b2388a230882330c62d893038581f12c4c4370ad72c4e08e0647c8b2388a230882330c62e893038581f12c4c4370ad608ae0647c8b2388a230882318ba6092e0647c8b2388a230882318b572c6ac24c0e160710dc304d12c8d02326018b00f916469124,0xf064748e2288c2208cb318b57286a82524c0e160710dc2b893038581c4370b224c0e1606c4c4370b273024c0e1606c4c4370b24e08f04970323e4591c4511844118c5b398358126070b03886e15b4584981c2c0e21b859126070b03e2621b859398126070b03e2621b85927047824b8191f22c8e2288c220,0x895ab70b041b820e68078c83a070140601006c18842144661306b29a0763237191e340f61c451184561985a880095a353c40095a353ec046e0231391f03d8b63589631082218d23080095a37ac80095a37e328cc22e46d06e188a2304a95820dc1078123a07014060100721486210851114461a4b025b812,0x191e320f61c451184561985cac046e023c0c1a060c4e4780f62d8d6258c4208a6348c2002670deb2002670df8ca3308b51b81b462288c12a5ca18323e4691c4511844118c5d3131544c56160740c4388a02b90b037045d0310e1284812c4b16386262a898ac2c0e8188711405921607608ba0621c2509025,0x7302b8161d324cc0340c4308823288a3164c22b18b188a22a60a18323e4691c4511844118c5b3131544c56160760c4388a82b90b037045d8310e1284812c4b16346262a898ac2c0ec188711505921607608bb0621c2509025895ab68b041b820e64078c83a070140601006c18842104661306b2990763237,0xa0750c4304d12c5502b9815c0a8e9926601a0621844119445194a815cc0ae05874c93300d0310c2208ca228c58b092c5408e60462c03e469124601a054110411446310c6b25c07360334118680dac07c8d2388c2208902d85510b034681d4310c1344b1540ae605702a3a649980681886110465114652a05,0x6c072e0334118680d9c07c8d2288c2208b02d85524c1502398118b00f91a44918068150441045118c431ac9b01cb80cd0461a036701f2348e230882240b61548b042c0d1a0750c4304d12b5502398118b00d91a44918068150441045118c431ac9701cd80cd0461a036b01f2348a2308822c0b615442c0d1,0x50c42b62b138238191f2348e2288c2208cc318b642c0d1a0750c4384a12b5cb138238191f2348e2288c2208cc318ba42c0d1a0750c4384a12b5822b8191f2348e2288c2208c62e9824b8191f2348e2288c2208c62d5cb1ab10b034681d4310c1344b25408e60462c036469124601a054110411446310c6b2,0x62288a9222a50b034681d4310ae42c0d1a0750c42c90b034681d4310a12c9cc10b034681d4310a12c93823c125c0c8f91a471144611046316ce60d608581a340ea18856c96216068d03a8621648581a340ea18870964e608581a340ea188709649c11e092e0647c8d2388a230882318b67306b042c0d1a07,0xe4591a471144611045b39164691c4511844116cb688585f22c8c5388a2208b642c0f8962621c25090261964c688581f12c4c4384a1204c32b96d08d14c836641d8c8dc6478c83d8711446115866174368a641b320ec646e323c641f22c8d23b0ac330ba134] = true := by decide +kernel
def p0_39 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,16),(9,17)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14),(9,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_39 : verifyLeaf 22 13 p0_39 [0x89701cd80d7046d823c191f2388a230882318ba44c0d160740d4330c1344b144c0d160740d4330c1344ad62c62298a944c0d160780e8350cc340d82b913034581e03a0d4330d0360b244c0d160780e8350cc340d82b58b1602b7015e0c8f1144611046598c5cac096e04bc191e2288c2208cb318b57286a8,0x46d823c191f2388a230882318b644c0d160760d4330c1344b144c0d160760d4330c1344ad62c62298a972844c0d160740d4330b244c0d160750cc38cb26b044c0d160740d4330ad22c0e81a86615a8981a2c0e81a8661c459226068b03a06a19856b96226068b03a06a198711648981a2c0ea1987195ad5,0x886618441194451a48161f32ccd324cc0340c4330c2208ca228cda309ac62c62298a9262a513034581d8350cc2c913034581d8350cc2c4b26b044c0d160760d4330ad22c0ec1a86615a8981a2c0ec1a8661c459226068b03a86615ae588981a2c0ec1a8661c459226068b03b06a1985895ad589701cd80d7,0xe2288c2208b82d875113034581d4330c1344b140a8f996669926601a06219861104651146920587ccb334c93300d0310cc308823288a3366c28b1502326018b00f916469124601a0541045118c431ac9701cd80ce0461c036b01f2388a230882260b61d444c0d160750cc304d12c502a3e6599a649980681,0x124601a0541045118c431ac9b01cb80ce0461c036701b2388a2308822e0b61d4a305408c98062c03e4591a44918068150411446310c6b26c072e0338118700d9c07c8e2288c2208982d87526c113034581d4330c1344ad3408c98062c03e4591a44918068150411446310c6b25c07360338118700dac06c8,0x2208c62d9cc1ac113034581d4330ad9ac4e08e0647c8b2388a230882330c62d913034581f12c4d4330ad72c4e08e0647c8b2388a230882330c62e913034581f12c4d4330ad608ae0647c8b2388a230882318ba6092e0647c8b2388a230882318b572c6ac44c0d160750cc304d12c8d02326018b00f916469,0x44c0d160750cc2b913034581d4330b244c0d1606c4d4330b273044c0d1606c4d4330b24e08f04970323e4591c4511844118c5b398358226068b03a86615b4588981a2c0ea19859226068b03e26a19859398226068b03e26a1985927047824b8191f22c8e2288c] = true := by decide +kernel
def p0_40 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,16)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14),(9,15),(9,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_40 : verifyLeaf 22 15 p0_40 [0x1cd80d7046d823c191f2388a230882318ba24c0d160740d4370c1344b124c0d160740d4370c1344ad62c22298a924c0d160780e8350dc340d82b893034581e03a0d4370d0360b224c0d160780e8350dc340d82b58b1602b7015e0c8f1144611046598c5cac096e04bc191e2288c2208cb318b57286a8924,0xd823c191f2388a230882318b624c0d160760d4370c1344b124c0d160760d4370c1344ad62c22298a972824c0d160740d4370b224c0d160750dc38cb26b024c0d160740d4370ad22c0e81a86e15a4981a2c0e81a86e1c459126068b03a06a1b856b96126068b03a06a1b8711644981a2c0ea1b87195ad5897,0x618441194451a48161f32ccd324cc0340c4330c2208ca228cda309ac62c22298a9262a493034581d8350dc2c893034581d8350dc2c4b26b024c0d160760d4370ad22c0ec1a86e15a4981a2c0ec1a86e1c459126068b03a86e15ae584981a2c0ec1a86e1c459126068b03b06a1b85895ad589701cd80d7046,0x88c2208b82d875093034581d4370c1344b140a8f996669926601a06219861104651146920587ccb334c93300d0310cc308823288a3366c28b1502326018b00f916469124601a0541045118c431ac9701cd80ce0461c036b01f2388a230882260b61d424c0d160750dc304d12c502a3e6599a649980681886,0x601a0541045118c431ac9b01cb80ce0461c036701b2388a2308822e0b61d4a305408c98062c03e4591a44918068150411446310c6b26c072e0338118700d9c07c8e2288c2208982d87526c093034581d4370c1344ad3408c98062c03e4591a44918068150411446310c6b25c07360338118700dac06c8e22,0x8c62d9cc1ac093034581d4370ad9ac4e08e0647c8b2388a230882330c62d893034581f12c4d4370ad72c4e08e0647c8b2388a230882330c62e893034581f12c4d4370ad608ae0647c8b2388a230882318ba6092e0647c8b2388a230882318b572c6ac24c0d160750dc304d12c8d02326018b00f916469124,0xf064748e2288c2208cb318b57286a82524c0d160750dc2b893034581d4370b224c0d1606c4d4370b273024c0d1606c4d4370b24e08f04970323e4591c4511844118c5b398358126068b03a86e15b4584981a2c0ea1b859126068b03e26a1b859398126068b03e26a1b85927047824b8191f22c8e2288c220,0x895ab70b041b820e68078c83a070140601006c18842144661306b29a0763237191e340f61c451158411985a880095a353c40095a353ec046e0231391f03d8b63589631082218d23080095a37ac80095a37e328c822e46d06e188a2204a95820dc1078123a07014060100721486210851114461a4b025b812,0x191e320f61c451158411985cac046e023c0c1a060c4e4780f62d8d6258c4208a6348c2002670deb2002670df8ca3208b51b81b462288812a5ca18323e4691c4511844118c5d3131544c55160740d4388a02b88b037045d0350e1284c12c4b16386262a898aa2c0e81a8711405911607608ba06a1c2509825,0x7302b8161d324cc0340cc308823288a3164c22b18b188a22a5ea18323e4691c4511844118c5b3131544c55160760d4388a82b88b037045d8350e1284c12c4b16346262a898aa2c0ec1a8711505911607608bb06a1c2509825895ab68b041b820e64078c83a070140601006c18842104661306b2990763237,0x60710d4304d12c5502b9815c0a8e9926601a0661844119445194a815cc0ae05874c93300d0330c2208ca228c58b092c5408e60462c03e469124601a044150411446310c6b25c07360334118680dac07c8d2388c2208902d85510d034581c4350c1344b1540ae605702a3a649980681986110465114652a05,0x6c072e0334118680d9c07c8d2288c2208b02d85524c1502398118b00f91a44918068110541045118c431ac9b01cb80cd0461a036701f2348e230882240b61548b04340d160710d4304d12b5502398118b00d91a44918068110541045118c431ac9701cd80cd0461a036b01f2348a2308822c0b61544340d1,0x10d42b62b138238191f2348e2288c2208cc318b64340d160710d4384a12b5cb138238191f2348e2288c2208cc318ba4340d160710d4384a12b5822b8191f2348e2288c2208c62e9824b8191f2348e2288c2208c62d5cb1ab10d034581c4350c1344b25408e60462c036469124601a044150411446310c6b2,0x62288a9222a50d034581c4350ae4340d160710d42c90d034581c4350a12c9cc10d034581c4350a12c93823c125c0c8f91a471144611046316ce60d608681a2c0e21a856c9621a068b03886a1648681a2c0e21a870964e608681a2c0e21a8709649c11e092e0647c8d2388a230882318b67306b04340d1607,0xe4591a471144611045b39164691c4511844116cb684585f22c8d5388a2308b622c0f89626a1c25098261964c684581f12c4d4384a1304c32b96d08d14c836641d8c8dc6478c83d8711445610466174368a641b320ec646e323c641f22c8d23b0ac330ba134] = true := by decide +kernel
def p0_41 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,17)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14),(9,15),(9,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_41 : verifyLeaf 22 14 p0_41 [0x1006c18842144661306b29a0763237191e340f61c456184411985a880095a353c40095a353ec046e0231391f03d8b635896308c4218d23080095a37ac80095a37e238ca32e46d06e184e2288a95820dc1078123a07014060100721486210851114461a4b025b812f064748e2288c2208cb318b57286a825,0x3c0c1a060c4e4780f62d8d6258c2310a6348c2002670deb2002670df88e328cb51b81b461388a22a5ca18323e4691c4511844118c5d3131544c56160740cc388a02b90b037045d0330a1304812c4b16386262a898ac2c0e8198711405921607608ba066142609025895ab70b041b820e68078c83a0701406,0xf60c1eb18b188a22a64a18323e4691c4511844118c5b3131544c56160760cc388a82b90b037045d8330a1304812c4b16346262a898ac2c0ec198711505921607608bb066142609025895ab68b041b820e64078c83a070140601006c18842104661306b2990763237191e320f61c456184411985cac046e02,0x601a0621844119445184a815cc0ae0587ccb3300d0310c2208ca228bd7b082c5408e60462c03e4591a4601a05c130411446310c6b25c07360334118680dac07c8d2388a2308802d85510b034681dc330c1344b1540ae605702a3e659980681886110465114612a057302b8161f32ccc0340c4308823288a2,0x8a02d85520c1502398118b00f916469180681704c1045118c431ac9b01cb80cd0461a036701f2348e2288c2200b61547b042c0d1a0770cc304d12b5502398118b00f916449180681704c1045118c431ac9701cd80cd0461a036b01f2348e228882280b615442c0d1a0770cc304d12c5502b9815c0a8f9966,0x8cc318b642c0d1a0770cc304812b5cb138238191f2348e2288c2208cc318ba42c0d1a0770cc304812b5822b8191f2348e2288c2208c62e9824b8191f2348e2288c2208c62d5cb1ab10b034681dc330c1344b25408e60462c03e459124601a05c130411446310c6b26c072e0334118680d9c07c8d2388a220,0x1a0770cc2c90b034681dc330812c9cc10b034681dc330812c93823c125c0c8f91a471144611046316ce60d608581a340ee19856c16216068d03b8661648581a340ee19860964e608581a340ee198609649c11e092e0647c8d2388a230882318b67306b042c0d1a0770cc2b5eb138238191f2348e2288c220,0xe4591a471144611045b39164691c4511844116cb688585f22c8cd288c2208b642c0f8962661426090261964c688581f12c4cc284c1204c32b96d08d14c836641d8c8dc6478c83d8711586110466174368a641b320ec646e323c641f22c8d23b0ac330ba13462288a9222a50b034681dc330ae42c0d] = true := by decide +kernel
def p0_42 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,18)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14),(9,15),(9,16),(9,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_42 : verifyLeaf 22 14 p0_42 [0x1006c18842144661306b29a0763237191e340f615851184411985a880095a353c40095a353ec046e0231391f03d8b635896308c4218d23080095a37ac80095a37a238ca32e46d06e084e2288a95820dc1078123a07014060100721486210851114461a4b025b812f064748e2288c2208cb318b57286a825,0x3c0c1a060c4e4780f62d8d6258c2310a6348c2002670deb2002670de88e328cb51b81b421388a22a5ca18323e4691c4511844118c5d3131544c55160740dc388a02b88b037045d0370e1304812c4b16386262a898aa2c0e81b8711405911607608ba06e1c2609025895ab70b041b820e68078c83a0701406,0xf60c1eb18b188a22a62a18323e4691c4511844118c5b3131544c55160760dc388a82b88b037045d8370e1304812c4b16346262a898aa2c0ec1b8711505911607608bb06e1c2609025895ab68b041b820e64078c83a070140601006c18842104661306b2990763237191e320f615851184411985cac046e02,0x601a0661844119445184a815cc0ae0587ccb3300d0330c2208ca228bd7b082c5408e60462c03e4591a4601a04c170411446310c6b25c07360334118680dac07c8d2388a2308802d85510d034581cc370c1344b1540ae605702a3e659980681986110465114612a057302b8161f32ccc0340cc308823288a2,0x8a02d85520c1502398118b00f916469180681305c1045118c431ac9b01cb80cd0461a036701f2348e2288c2200b61547b04340d160730dc304d12b5502398118b00f916449180681305c1045118c431ac9701cd80cd0461a036b01f2348e228882280b61544340d160730dc304d12c5502b9815c0a8f9966,0x8cc318b64340d160730dc304812b5cb138238191f2348e2288c2208cc318ba4340d160730dc304812b5822b8191f2348e2288c2208c62e9824b8191f2348e2288c2208c62d5cb1ab10d034581cc370c1344b25408e60462c03e459124601a04c170411446310c6b26c072e0334118680d9c07c8d2388a220,0x160730dc2c90d034581cc370812c9cc10d034581cc370812c93823c125c0c8f91a471144611046316ce60d608681a2c0e61b856c1621a068b03986e1648681a2c0e61b860964e608681a2c0e61b8609649c11e092e0647c8d2388a230882318b67306b04340d160730dc2b5eb138238191f2348e2288c220,0xe4591a471144611045b39164691c4511844116cb684585f22c8dd388c2208b622c0f89626e1c26090261964c684581f12c4dc384c1204c32b96d08d14c836641d8c8dc6478c83d8561446110466174368a641b320ec646e323c641f22c8d23b0ac330ba13462288a9222a50d034581cc370ae4340d] = true := by decide +kernel
def p0_43 : AtlasEntry := (21, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,19),(9,20),(10,13)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_43 : verifyLeaf 22 5 p0_43 [0x18323e469124711446110463174b045d034491384a1304812c4ae5b85340ec646e323c681ec2b0e2288c2208cc2d8c2002568deb2002568df88a2308822e86d06e184a1304812a5602b7015e0c8e912471144611046598c5d2c096e04bc191d2248e2288c2208cb318b5728] = true := by decide +kernel
def p0_44 : AtlasEntry := (21, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,19),(9,20),(10,14)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_44 : verifyLeaf 22 4 p0_44 [0x60c8f91a4491c4511844118c5b2c11760d1244e1284c1204b12b96d14c83b191b8c8f1907b0ac388a230882330ba3080099c37ac80099c37e2288c2208b61b81b461284c1204a9] = true := by decide +kernel
def p0_45 : AtlasEntry := (21, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,19),(9,20),(10,15)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(10,13),(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_45 : verifyLeaf 22 11 p0_45 [0x4651146920587ccb334c93300d0310cc308823288a3366c28b130232a018d00f916469124601a0441045118c431ac9701cd80ce0461c036b01d2388a230882220b61d44540e1a0710cc304d12c502a3e6599a649980681886618441194451a48161f32ccd324cc0340c4330c2208ca228cda309ac62c8a8,0x304c08ca8063403e4591a44918068110411446310c6b26c072e0338118700d9c0748e2288c2208882d87526c115038681c4330c1344ad2c08ca8063403e4591a44918068110411446310c6b25c07360338118700dac0648e2288c2208a82d875115038681c4330c1344b140a8f996669926601a062198611,0x5038681d1244c4330ad72c4e08e06474892388a230882330c62e915038681d1244c4330ad608ae06474892388a230882318ba6092e06474892388a230882318b572c6ac4540e1a0710cc304d12c8b0232a018d00f916469124601a0441045118c431ac9b01cb80ce0461c03670192388a2308822a0b61d4a,0x24540e1a0644c4330b27304540e1a0644c4330b24e08f04970323a4491c4511844118c5b39835822a070d03886615b4588a81c340e21985922a070d03a2621985939822a070d03a2621985927047824b8191d2248e2288c2208c62d9cc1ac115038681c4330ad9ac4e08e06474892388a230882330c62d91,0xcc308823288a3366c28b130232a018d00f916469124601a0441045118c431ac9701cd80ce0461c036b01d2388a230882220b61d42540e1a0710dc304d12c502a3e6599a649980681886618441194451a48161f32ccd324cc0340c4330c2208ca228cda309ac62c9284540e1a0710cc2b915038681c4330b,0x10411446310c6b26c072e0338118700d9c0748e2288c2208882d87526c095038681c4370c1344ad2c08ca8063403e4591a44918068110411446310c6b25c07360338118700dac0648e2288c2208a82d875095038681c4370c1344b140a8f996669926601a06219861104651146920587ccb334c93300d031,0x74892388a230882330c62e895038681d1244c4370ad608ae06474892388a230882318ba6092e06474892388a230882318b572c6ac2540e1a0710dc304d12c8b0232a018d00f916469124601a0441045118c431ac9b01cb80ce0461c03670192388a2308822a0b61d4a304c08ca8063403e4591a449180681,0x644c4370b24e08f04970323a4491c4511844118c5b39835812a070d03886e15b4584a81c340e21b85912a070d03a2621b85939812a070d03a2621b85927047824b8191d2248e2288c2208c62d9cc1ac095038681c4370ad9ac4e08e06474892388a230882330c62d895038681d1244c4370ad72c4e08e064,0x491c4511844116cb688685c534892388a2208b64340e21a2489c25090261964c688681c434491384a1204c32b96d08d14c836641d8c8dc6478c83d8561c45118466174368a641b320ec646e323c641f2348923b0ac330ba134292540e1a0710dc2b895038681c4370b22540e1a0644c4370b27302540e1a0,0xe46912471144611045b391a4] = true := by decide +kernel
def p0_46 : AtlasEntry := (21, e0 ++ [(5,13),(6,14),(7,15),(7,16),(8,17),(8,18),(9,19),(9,20)], x0 ++ [(7,8),(7,13),(7,14),(8,13),(8,14),(9,10),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(10,13),(10,14),(10,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_46 : verifyLeaf 22 12 p0_46 [0x51146920587ccb334c93300d0310cc308823288a3366c28b130232a018d00f916469124601a0541045118c431ac9701cd80ce0461c036b01d2388a230882220b61d44540d1a0750cc304d12c502a3e6599a649980681886618441194451a48161f32ccd324cc0340c4330c2208ca228cda309ac62c8a8828,0xc08ca8063403e4591a44918068150411446310c6b26c072e0338118700d9c0748e2288c2208882d87526c115034681d4330c1344ad2c08ca8063403e4591a44918068150411446310c6b25c07360338118700dac0648e2288c2208a82d875115034681d4330c1344b140a8f996669926601a062198611046,0x4681d1244d4330ad72c4e08e06474892388a230882330c62e915034681d1244d4330ad608ae06474892388a230882318ba6092e06474892388a230882318b572c6ac4540d1a0750cc304d12c8b0232a018d00f916469124601a0541045118c431ac9b01cb80ce0461c03670192388a2308822a0b61d4a304,0x40d1a0644d4330b27304540d1a0644d4330b24e08f04970323a4491c4511844118c5b39835822a068d03a86615b4588a81a340ea1985922a068d03a26a1985939822a068d03a26a1985927047824b8191d2248e2288c2208c62d9cc1ac115034681d4330ad9ac4e08e06474892388a230882330c62d91503,0x308823288a3366c28b130232a018d00f916469124601a0541045118c431ac9701cd80ce0461c036b01d2388a230882220b61d42540d1a0750dc304d12c502a3e6599a649980681886618441194451a48161f32ccd324cc0340c4330c2208ca228cda309ac62c9284540d1a0750cc2b915034681d4330b245,0x11446310c6b26c072e0338118700d9c0748e2288c2208882d87526c095034681d4370c1344ad2c08ca8063403e4591a44918068150411446310c6b25c07360338118700dac0648e2288c2208a82d875095034681d4370c1344b140a8f996669926601a06219861104651146920587ccb334c93300d0310cc,0x92388a230882330c62e895034681d1244d4370ad608ae06474892388a230882318ba6092e06474892388a230882318b572c6ac2540d1a0750dc304d12c8b0232a018d00f916469124601a0541045118c431ac9b01cb80ce0461c03670192388a2308822a0b61d4a304c08ca8063403e4591a449180681504,0xd4370b24e08f04970323a4491c4511844118c5b39835812a068d03a86e15b4584a81a340ea1b85912a068d03a26a1b85939812a068d03a26a1b85927047824b8191d2248e2288c2208c62d9cc1ac095034681d4370ad9ac4e08e06474892388a230882330c62d895034681d1244d4370ad72c4e08e064748,0xc4511844116cb684685d534892388a2308b62340ea1a2489c25098261964c684681d434491384a1304c32b96d08d14c836641d8c8dc6478c83d8561c45110466174368a641b320ec646e323c641f2348923b0ac330ba134292540d1a0750dc2b895034681d4370b22540d1a0644d4370b27302540d1a0644,0xa64a1c8d2248e2288c2208b67234892388a2308822d96d10d0b9a69124511844116c8681cc34491284c1204c32c98d10d0398689225098240986572da11a29906cc83b191b8c8f1907b0ac388c2208cc2e86d14c836641d8c8dc6478c83e469124761586617426853150e46912471144611045b391a4491,0x15391a4491c4511844116ce46912471144611045b2da11a1774d2248e2308822d88d03b86892270982409865931a11a0770d1244e13048130cae5b42345320d990763237191e320f615851184411985d0da29906cc83b191b8c8f1907c8d2248ec2b0cc2e84d] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31,p0_32,p0_33,p0_34,p0_35,p0_36,p0_37,p0_38,p0_39,p0_40,p0_41,p0_42,p0_43,p0_44,p0_45,p0_46]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 24 r0 [0x1344a50ff2481ee2903bc120737a452421210de1ae11033be20632c40be18842e4016c2bc220537c409e68812c3108423b903500e8e84307f1780ee0f01b95e0330bc622848475c701782b84404ef8808cd100f8620e81b71c6228485a700b81382401ef4802dc9003b5200352441344a1413449d41c1915,0x2ec5bbd40b372815ed504a4a2ae49053c520a313f14904826c4bc523d209372411ed4822c43c140837a84] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ e0, e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x0, e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end W3NCCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro V G _ _ hmin hcyc hpat
  by_contra hlt
  have hn22 : Fintype.card V ≤ 22 := by omega
  have hno := W3NonCubicGlue.ring_of_walk_no4816 hcyc
  let ctx : W3NonCubicFast.Context G := ⟨fun v => hmin.trans (G.minDegree_le_degree v), hno⟩
  exact W3NCCert.ref0 ctx hn22 hpat
