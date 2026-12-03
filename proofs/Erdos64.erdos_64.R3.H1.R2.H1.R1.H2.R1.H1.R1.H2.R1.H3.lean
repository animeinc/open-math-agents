import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H2.R1.H3`

Closes all non-cubic minimum-degree >= 3 graphs up to `N = 22` (`23 <= |V|`) avoiding `C4, C8, C16`
using pure-Nat chunked 960-bit certificate streams (436 words across 51 leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7)]
def x0 : List (Nat × Nat) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,9),(5,10),(5,11),(5,12),(6,9),(6,10),(6,11),(6,12),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,11),(9,12),(10,11),(10,12)]
def r0 : AtlasEntry := (13, e0, x0)
def p0_0 : AtlasEntry := (13, e0 ++ [(5,6),(6,8)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 22 17 p0_0 [0xc2a088329682bb055b82af0517fcbf324d924cb3314ca4485820dc10782a3f85e1946d1e4481606018c5418a7041e0a8fe178651b479120581806315062ad04760a37051c260f050720d8248b2310aa2e560a37051c260f050720d8248b2310aa2e560ab7055c8360e328cb5134703a0a9703a0a5524211d,0x485848dc2472123c291c148fd174791a47112459134629c2472123c291c148fd174791a4711245913462ad00760a37051e0a0c344720d8300922c8cc310b95828dc14782830d11c8360c0248b2330c42e5484bb0a5b852d6096d04bc285c9364cd2d4ad1a083b041b820f0507e0b83f0f0340902c080280c,0xf0bc328da308902c0a0318a8334e083c151fc2f0ca368c2240b0280c62a0cd582adc15784a1320d838ca32e44e161237091e0c0e41b078124591885a9c2478303906c1e0491646216ab501e800ec106e083c141f82e0f0340902c080280cc2a0883295a8b6d45da02ec156e0abc145c9364c124cb3314ca4,0xc257830b926c9265998a631e22c146e0a3c151ea2a8f2348c2248b2218ce228cd3828f0547a8aa3c8d2308922c8863388a33560ab7055e0a2f0942649b2619265998a5c99c3410760837041e120fc1707e1e068120581c06019854110632d057612b7095e0c2ff97e649b2499666298c788b041b820f0547,0xa08832960837041e120fe178781a07a120581c0601985411062ca22c106e083c241fc2f0f0340f4240b0380c0330a8220ca3c45828dc1478283d4551906c18049164621727051e0a0f5154641b060124591885cad807c003b041b820f0907e0b83c0d0240b0380c0330a8220c656c2db617700be405d84ad,0x70a5d052d8297850b9a5a95a2c106e083c151bc3c0b0340903c8e4290c0318a833960a37051c260f0507c8b234892398a6310aa2e560ab7055f22c8d2248e328cb5134703a0a9682a5c0e8295a0a55820dc1078483f85e1e0681e84816070180661504418cb041b820f0907f0bc3c0d03d0902c0e0300cc2,0x581a048184721485018c541acb055b82af09427916469124719465c89c2c246e123c181f22c8d2248f0398a6310b53848f0607c8b2348923c0e6298c42d561237091d048d82472123c291c148dd1e4591a4491c44d19cb051b828f05061a23e4591a4491807314c661885caa096d04b9825ac12e9097614b,0x2c146e0a3c141ea2a8f22c8d2248c0398a6310ba3828f0547a8aa3c8b234892308e6298863388a35960ab7055e0a2f09427996669926619ce5398a5c99c1c10782a3f85e1e0] = true := by decide +kernel
def p0_1 : AtlasEntry := (14, e0 ++ [(5,6),(6,13),(7,8)], x0 ++ [(6,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 22 14 p0_1 [0xca582adc157828b1315ff2fcf1324d924cb330cc532912160837041c2c8f0547f0bc328da380902c0c62a0c53820e164782a3f85e1946d1c0481606315062ac146e0a3c1418988f81906c12459184621727051e0a0c4c47c0c8360922c8c2310b9582adc15720d838ca32d44d180e42a580e429549184a1,0x7e789926c926599866298c688b041b820e164782a3f85e1946d1c04816063150669c1070b23c151fc2f0ca368e0240b0318a833560ab7055f02c0c8360e328cb90b85828dc1478283906c1c049164611885a9c1478283906c1c049164611885aab106d883b041b820f0507f0f0340e0240b0300a0330a822,0x4194b041b820f0507f0bc3c0d0380902c0c0280cc2a08831651160837041e0a0fe178781a070120581805019854110651a22c146e0a3c141f02c0c8360e0248b2308c42e4e0a3c141f02c0c8360e0248b2308c42e558836c41d820dc1078283f8781a070120581805019854110632c156e0abc145898aff9,0xc8d2248e0398a6308c42d560837041c2c8f0546f0f02c0d0240e0390a4318a8338e0a3c1418988f81e4591a4491cc5318462172b055b82af916469124719465a89a301c854b2152c07214ac852ac106e083c141fc2f0f0340e0240b0300a0330a8220c65820dc1078283f85e1e0681c04816060140661504,0x2c146e0a3c141f02c0f22c8d2248e0398a6308c42e8e0838591e0a8fe1787816068120701c85218c541acb055b82af81607916469124719465c85c2c146e0a3c141f22c8d2248e0398a6308c42d4e0a3c141f22] = true := by decide +kernel
def p0_2 : AtlasEntry := (15, e0 ++ [(5,6),(6,13),(7,14),(8,13)], x0 ++ [(6,8),(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 22 12 p0_2 [0x80902c0c4300cc220c2584adc257818b80c5c9364ef2bce324cb3308f014e836741e280f01406c1d054a9d06ce83c501e0280d83a0a55245808dc0478283f45d18071144531885717a7011e0a0fd174601c45114c6215c5eac246e123c0c1c060f11cc531884d1727091e060e030788e6298c4268b913421,0x46b2c246e123f25c9e26c9ca66972370f05c1e06c1d072152f05c1e06c1d07214aa48b041b820f050700e4290c8210c233088304e083c141c0390a432084308cc220c15828dc1478283c8611cc531885aa9d06ce83c501e0280d83a0aa33a0f140780a0360e82954e036701d820dc10784830301f0340dc3,0x3c170781b0741c8553c170781b0741c8529c1e06c1d07214ab091b848e41b07d174781c470124591884d1749a11e120f4150791b8711205816469194661146b2c246e123906c1f25c9e26c9ca49164669724707041e120f81a074150791b871164691946611] = true := by decide +kernel
def p0_3 : AtlasEntry := (15, e0 ++ [(5,6),(6,13),(7,14)], x0 ++ [(6,8),(7,8),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 22 17 p0_3 [0xbc2759566094261952449ad57883e4e1006f708e50806fc501f43e0b8380f02d0a683c5820dc10782a31301fc2f0f2390a4300c6325f21270801335e6094ee135f60837041e0a8f01407214863150628c129dc26bec106e083c151e0280e4290c62a0c5582adc1578ca32e44e160ab7055e328cb51342121,0x2dc0178283e07094252988612b456da2bb015d88adc457802bc2759566094261952449ad5807c24e1006f708e50806fc501f43e0b8380f02d0a67c05820dc10782a31301fc2f0f2390a4300c63261206094ee121e1314ee121f580b6c05d802dc0178283e070942529885f2b456da2bb015d88adc457802,0xe56823d091d848dc24741236091cd08f1a470d23f45d1c451134652d04760837041e0a8c340780a0308e4290ce318c55820dc10782a30d01e0280c2390a4338c6315684ba685b342ec696e34ba1a5b0d2f1a1734b92b85820dc10782a31301fc2f0f2390a4300c63286094ee121e1314ee121f580b6c05d8,0xb1121f620b7105e0a0fc972601d25498a6217cb115b88af1057ecbb3cceb2ac81304a134ca9224d6abc41f4888037b5a0f140730f8380a03c0e829a0f160037001e0a8fc170611c0501426315268be82c156e0abc2509c65198a288b091b848f03070183e0711447314c5c9c247818380c1f0388a2398a62,0x94c339ca7314c53445800dc00782a3f05c184701405218c561a4284cd8890f094cd8890fb105b882f0507e4b9300e92a4c5310c2588adc457882bf65d9e67595640982509a6549126b5601f0a44401bdad078a03b87c1c0501e07414cf80b001b800f0547e0b8308e0280a1318a93461405099b1121e1299,0x82e0e0280f03a0aa4540d26078a03f05c1c0501e07415cf51048c501f82e0e0280f03a0aa44c0d2a078a03f05c1c0501e07415d050f48a48b041b820f0547a0a8380a0308e4290c6314e083c151e82a0e0280c2390a4318c55828dc14782a3d4551c4511847314c6510c67114692c156e0abc145e1284e52,0x59296074d038981a540f8160741c856b162c146e0a3c141f02c0c0380c2208ca228c15830dc1878283e05818070184411944517b050f48a48b051b828f050790a4308e6298c42d4e0a3c141e4290c2398a6310b56280fc17070140781d05331407e0b8380a03c0e8299e918a03f05c1c0501e07414cc501f,0x1230507c0b03ccc0380c928c81224be351ab1303a681ea3c0b03a0e42b98f0d46ac4c0e9a07a8f02c0e8390b25bc5828dc147828390781606c180701844118865114609c147828390781606c18070184411886511460b8160741c854a96074d038981a540f8160741c857296074d038981a540f8160741c8,0xe0581b0601c061104621944517a7061e0a0e41e0581b0601c061104621944517ae0581d072152a681d2c0e2a069303e0581d07215ca681d2c0e2a069303e0581d072164a681d2c0e2a069303e0581d07215ac58b051b828f0507c0b0300e0308823288a30560c37061e0a0f8160601c061104651145ebd44,0x8390ae63c351ab1503a581ea3c0b03a0e42c96f160a37051e0a0ec1e058190601c06110462194451827051e0a0ec1e058190601c0611046219445182f50e0581d07214ac141f02c0b3300e0324a320489308546aa4c0e9a07a8f02c0e8390ae640151aa9303a681ea3c0b03a0e42c970160c37061e0a0e41,0x94288e0581d072152c141f02c0b3300e0324a320489308546aa540e9607a8f02c0e8390ae640151aa9503a581ea3c0b03a0e42c970160c37061e0a0ec1e058190601c061104621944517a7061e0a0ec1e058190601c061104621944517b050c141f02c0f3300e0324a3204892f8d46ac540e9607a8f02c0e,0x581d07214af48b041b820f0507c0d0380a0300902c0c8210cc220c65820dc1078283e0681c05018048160641086612244194b041b820f0507c0d0380a0300902c0c8210cc220c59445820dc1078283e0681c05018048160641086612444194688c501d820dc1078283e0681c050180481606410861198441,0x81a070140601c852190421984418cb055b82af0517ccb334ce5294c339c91224c5318d1160837041e0a0f8160681c05018072148641086119844194288e0581d07215260741c854a16068d03b8661e0581d07215c8581a340ee19878160741c859216068d03b8661e0581d07215ac58e0581d072153050e0,0x582adc157828be6599a67294a619ce589126298c688b041b820f0507c0b0340e0280c0390a432084308cc220ca144702c0e8390a9303a0e42a50d034581cc370f02c0e8390ae4340d160730dc3c0b03a0e42c90d034581cc370f02c0e8390ad62c702c0e8390a97a8702c0e8390a58245820dc1078283e05,0xca144702c0e8390a98285820dc1078283e06812070140601c852190421984418cb055b82af0517ccd324ce5294c3244a7264c5318d1160837041e0a0f81a0481c05018072148641086119844194288e0581d072152f50e0581d07214a60741c852ac106e083c141f02c0d0380a0300e4290c8210cc220c6,0x38160741c8552c106e083c141f034090380a0300e4290c8210cc220c6582adc157828be6699267294a61962539326298c688b041b820f0507c0d0240e0280c0390a432084308cc22] = true := by decide +kernel
def p0_4 : AtlasEntry := (15, e0 ++ [(5,13),(6,8),(6,14),(7,8)], x0 ++ [(5,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 22 15 p0_4 [0x200cc2a088329602bb095b84af0517fcbf324d924cb3314ca3485820dc10782a3f85e1946d1a4481606018c5418a7041e0a8fe178651b469120581806315062ac04761237091c260f050720d8248b2310aa2e561237091c260f050720d8248b2310aa2e560ab7055c8360e328cb50b4743f0a9743f0a5524,0x9b2609265998a651a42c106e083c241fc2f0f0340d4240b0280cc220c53820f0907f0bc3c0d0350902c0a0330883156a03b091b848f05061a23906c18049164661885cac246e123c1418688e41b0601245919862172b091b848f060720d8340922c8c42d4ed18083b041b820f0907e0b83f0f0340902c0e0,0x2c45820dc10782a3f85e1946d184481607018c5419a7041e0a8fe178651b461120581c06315066ac156e0abc2509906c1c651972170b091b848f060720d8340922c8c42d4e123c181c8360d0248b2310b55a80f500760837041e120fc170781a048160701006615044194ad45b6a2ed417612b7095e0a2e4,0xb0bb905f282ec256e12bc185c9364932ccc5318b1160837041e120fe178781a06a1205810066110669c1078483f85e1e0681a848160401984419ab091b848f0507a8aa320d8300922c8c42e50e18083b041b820f0907e0b83f0f0340902c0c0280cc2a088319602bb095b84af0617fcbf324d924cb3314c6,0x1a848160601406615044194b041b820f0907f0bc3c0d0350902c0c0280cc2a08831651160837041e120fe178781a06a120581805019854110651622c246e123c141ea2a8c8360c0248b2310b93848f0507a8aa320d8300922c8c42e56c03e401d820dc1078483f05c1e068120581805019854110632b616d,0x172b091b848f0607c8b234892340e6298c42d4ed160837041e0a8de1e0581a0481a4721486018c5419cb091b848e13078283e4591a4491cc5318855172b055b82af916469124719465a85a3a1f854be152e87e14af852ac106e083c241fc2f0f0340d4240b0300a0330a8220c65820dc1078483f85e1e068,0xa4491807314c621728707041e0a8fe1787816068120611c8521c0631506b2c156e0abc2509e4591a4491c651972170b091b848f0607c8b234892340e6298c42d4e123c181f22c8d2248d0398a6310b55820dc10784837878160681206a1c85214066110672c246e123c1418688f916469124601cc5319862,0xb091b848f0507a8aa3c8b234892300e6298c42e8e083c241fc2f0f02c0d0240d4390a4200cc220d65848dc2478283d4551e4591] = true := by decide +kernel
def p0_5 : AtlasEntry := (15, e0 ++ [(5,13),(6,8),(6,14),(7,13)], x0 ++ [(5,6),(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 22 21 p0_5 [0x4268b95820dc107c0b0340e0300e43a0822c8802e098220d25608f0507c8b23d0c0370e0330c83109a2e4e08be2589e07098258b1c2c106e083e0581a070180721d041164401704c11069270478283e4591e8601b870198641884d172b045f12c4f0384c12b56e1a8e2380a962380a961354e52952d198a1,0x401704c11069270478283a4491e8601c06e1986c1884d172b045d1244f0384c12b56e1a8e2380a562380a561354a52a54d18283e0581e4591e8601b870198441884d17cd82556095d8561e0711505731e36095582576158781c454164b78c141f22c8f4300dc380cc320c4268b9722c8f4300dc380cc320c,0x2556095d8561e0711505731e36095582576158781c454164b78c141d2248f4300e0370cc360c4268b952248f4300e0370cc360c4268b95820dc10740903c0e0300e8290822c8802e098220d25608f050748923d0c0380dc330d83109a2e4e08ba2489e07098258b1c2c106e083a0481e0701807414841164,0x10692b046d8235701e0a0f91e8601b870198621345cab016d80be07094a54a9c2b006d8039c01d820f0180741c852104591005c130441a4ac11b608d5c078283a47a1806e1c0661884d172ac05b602f81c27294a970d4711c058b11c058ac11784d52b56d18283e0581a4491e8601c06e1984c1884d17cd8,0x27294a970d4711c056b11c0569c11784d52c58d158236c118b80f0507c0b03d0c0370e0330c4268be6c12ab04aec2b0f02a0a653c6c12ab04aec2b0f02a0aa4bc5608db046ae03c141f4300dc380cc3109a2e4d8235701e0a0fa1806e1c0661884d172ac01b600e70076083c0601d07214841164401704c1,0xa2e4b8235b01e0a0fa180701b8661884d1729c01ae00eb006e083c0601d07214841164401704c1106927046b8235b01e0a0f91e8601c06e198621345ca7016b80be07094a54a9c27006b803ac01b820f0180741c852104591005c130441a49c11ae08d6c078283a47a180701b8661884d1729c05ae02f81c,0x9a2e56e160037001e080e91b4611805419041114629c0078203a46d18460150641044518ab041b820f01a8721486098a44182380c181d1340c42d538235c118d80f0507c0b03d0c0380dc330c4268be6c12ab04aec2b0f02a0a653c6c12ab04aec2b0f02a0aa4bc4e08d7046b603c141f4300e0370cc3109,0x2b0ae55282e0076a505c00f7003b041b820f41c0601c852104591005c130441a4f58ae01b700e69069c03c141f4380c0370cc3109a2e58e15c0488a1db8091143ec3c0e02b0b25528360076a506c00f7003b041b820f41c0601c852104591005c130441a4f60ae01b700e69069c03c141f4380c0370cc310,0x4111462a91b4611c050180541904111462ac106e083c06a1c85218262910609202b806dc039a418700f0507c0b03d0e0300dc330c4268be370322287d8561e070150592de2b806dc039a41a700f0507d0e0300dc330c4268b93700e69069c03c141f4380c0370cc3109a2e55c0488c1db8091183ec3c0e0,0xb7803b041b820f41c0601c852104591005c130441a4f48af01b780e69069e03c141f4380c0370cc3109a2e54e15e0488a1dbc091143ec3c0e02b0aa7a30ae8c2de00ec106e083d0701807214841164401704c110693d42bc06de039a41a780f0507d0e0300dc330c4268b94b86080e91b4611c0501805419,0x45820dc10780d4390a4288a0220c13820f01a8721485114044182af01b780e69061e03c141f02c0f4380c0370cc3109a2f8de0c88a1f6158781c054154978af01b780e69069e03c141f4380c0370cc3109a2e4de039a41a780f0507d0e0300dc330c4268b95781223076f024460fb0f0380ac299e842ba10,0x2a5d18ab462b60237011e088ed1c0681b06018450150651004419ce0581c054bd438160701c252b923050720d83d0b4380c0248b2330823109a2e9234ad8d2bc0b0380ac2b8e08be2689e0581c070962c7091a56c695e0581c056164b045f1344f02c0e0384ad5b8702c0e0344d92a5c0b0380d1364a552,0xc4268be6a2a8dc3c0b0380e82b98f1608be2589e0581c07095cb78e0581c054981c054ba31568c56c046e023c111da380d0360c0280c22a0ca20088339c0b0380a9728702c0e0295e918283e4591a47a1687018066104621345d351546c1e0581c07615cc70b045f12c4f02c0e0384ae5b8702c0e02a4c0e,0x581c05530507c8d2248f42d0e0300cc208c4268be5c3a8aa3c0b0380e82b98f1608ba2489e0581c07095cb78e0581c054bd430507c8d2248f42d0e0300cc208c4268ba583a8aa3c0b0380ec2b98e1608ba2489e0581c07095cb70e0581c070952e50e0581c052981c052b0507c8b2348f42d0e0300cc208,0xe] = true := by decide +kernel
def p0_6 : AtlasEntry := (16, e0 ++ [(5,13),(6,8),(6,14),(7,15),(8,14)], x0 ++ [(5,6),(7,8),(7,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 22 20 p0_6 [0xdc3c0c83109a2d560837041f02c0d0300e0390e8288a0248b8260883495823c181f22c8f4340dc3c0c83109a2d4e08be2589f0609c258b1a2c106e083e0581a0601c0721d051140491704c11069270478303e4591e8681b878190621345aac117c4b13e0c1384ad5b46a388e82a588e82a504d5394a54b8,0xe0601c07414851140491704c11069270478303a4491e8681e06e1b0621345aac11744913e0c1384ad5b46a388e829588e829504d5294a953860c0f0140791647a1a06e1e044198621345f368955a25721487c1c45015cc78da2556895c8521f071140592de30607c8b23d0d0370f0320c4268b5722c8f434,0x7a1a0781b84c198621345f368955a25721487c1c45015cc78da2556895c8521f071140592de3060748923d0d03c0dc360c4268b552248f4340f0370d83109a2d560837041d0240f0300e03a0a4288a0248b8260883495823c181d2248f4340f0370d83109a2d4e08ba2489f0609c258b1a2c106e083a0481,0xd820e01c0741c852144501245c130441a4ac11b608d5c078303e47a1a06e1e0621345aab016d80bf06094a54a9a2b006d8039c01d820e01c0741c852144501245c130441a4ac11b608d5c078303a47a1a06e1e0621345aab016d80bf0609ca52a5a351c474162c474162b045c1354ad5b860c0f014069124,0x303a47a1a0781b8621345aa7016b80bf0609ca52a5a351c47415ac47415a7045c1354b16385608db0462e03c181e0280f4340dc3c0cc3109a2f9b44aad12b90a43e0a02994f1b44aad12b90a43e0a02a92f158236c11ab80f0607d0d0370f03109a2d4d8235701e0c0fa1a06e1e0621345aab006d8039c01,0x43e0a02a92f138235c11ad80f0607d0d03c0dc3109a2d4b8235b01e0c0fa1a0781b8621345aa7006b803ac01b820e01c0741c852144501245c130441a49c11ae08d6c078303e47a1a0781b8621345aa7016b80bf06094a54a9a27006b803ac01b820e01c0741c852144501245c130441a49c11ae08d6c078,0x130441a4f60ae01b700e6a069c03c181f43c0d0370c4268b55b45800dc0078203846919440150641044518a7001e080e11a465100541904111462ac106e083806a1c85219266910608e03050704c0310b94e08d70463603c181e0280f4340f0370cc3109a2f9b44aad12b90a43e0a02994f1b44aad12b90a,0x9c03c181f43c0d0370c4268b55701423076e028460f90f83a0a42b954c0b801da9817003dc00ec106e083d0601c07214851140491704c110693d62b806dc039a81a700f0607d0f0340dc3109a2d58d15c0508a1db80a1143e43e0e8290b25530360076a606c00f7003b041b820f4180701c852144501245c,0xa81a780f0607d0f0340dc3109a2d52d1820384691947014040150641044518a84691947014040150641044518ab041b820e01a8721486499a44182480ae01b700e6a061c03c181e0280f43c0d0370cc3109a2f8dc0d08a1f21487c1d050164b78ae01b700e6a069c03c181f43c0d0370c4268b53700e6a06,0xf0607d0f0340dc3109a2d55e0508c1dbc0a1183e43e0e8290a67a10ae842de00ec106e083d0601c07214851140491704c110693d22bc06de039a81a780f0607d0f0340dc3109a2d54d15e0508a1dbc0a1143e43e0e8290aa7a30ae8c2de00ec106e083d0601c07214851140491704c110693d42bc06de039,0x7074148592c117c4d13e0b83a0c12b56d1e0b83a0c1324a9782e0e8304c929549160837041c0350e42908220088304e083806a1c8521044011060abc06de039a818780f060780a03d0f0340dc330c4268be378342287c8521f0741405525e2bc06de039a81a780f0607d0f0340dc3109a2d4de039a81a780,0x621345b35154681f05c1d07215cc68b045f12c4f82e0e8304ae5b4782e0e82a4e0e82a5d18ab462b60237011e088ed1e0601a06416041170651004419cf05c1d054bd43c1707418252b523060720d83d0b43c0d0248b2288c4268b648d2b634af82e0e8290ae3822f89a27c1707418258b1a24695b1a57c1,0x74182572da3c1707418254b543c1707414a707414ac181f22c8d23d0b43c0d0288cc3109a2f9a8aa350f82e0e8380ae63c5822f89627c17074182572de3c170741527074152e8c55a315b011b808f044768f0300d0320b02e08232880220ce782e0e82a5aa1e0b83a0a57a460c0f9164691e85a1e068144,0xf05c1d05530607c8d2248f42d0f0340a2330c4268be543a8aa3e0b83a0e02b98f1608ba2489f05c1d06095cb78f05c1d054bd430607c8d2248f42d0f0340a23109a2d940ea2a8f82e0e8390ae6345822e89227c17] = true := by decide +kernel
def p0_7 : AtlasEntry := (17, e0 ++ [(5,13),(6,8),(6,14),(7,15),(8,16),(9,10)], x0 ++ [(5,6),(7,8),(7,13),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 22 14 p0_7 [0xb16445500da8072c035851d0300d8320a6218b625880220ce5780ef04740c0360c8370a2208b224880220c95e08e81806c1906e1444116449100441921a5522456faa01ac28e81806c1905310c5b12c4011067281806c1906e1826498a669924909615d330cdb32cad5c424451304d9324a951304d9324a5,0xc1324c5334cd24c50300d8320c1324c5334c55500da8072c035851d0300d8320a6218b625880220ce5780ef04740c0360c8370a2208b224880220c95e08e81806c1906e1444116449100441921a5522458faa01ac28e81806c1905310c5b12c4011067281806c1906e1826498a669924909615d330cdb32c,0x19450100581204111466abc0726835341d0300d8320a2208b224880220ca48801a9337cd08f91a4711846d144411644919c4713469124289826c99251906599264091266a662bc0778239a41d0300d8320dc288822c8922008832834aa448cdeb083a4611b465148421684a104451a44909611d2308da328,0x8320a2208b224880220c992c50300d8320a2208b224880220c55c45780dbc077823a0601b064144411644910044194a981b4c0e6417c4d1384c12b9721530b6985d0300d8320c1324c5334ca54c0da6074cc336ccb2c992153036981d330cdb32cae5c82484b08e91846d19450100581204111466a91846d,0x2c892200883264c140c0360c8288822c8922008831591138239701d0300d8320cc288822c89220088329e0839a01b408f81a0701806c1404016048198461306712429a07608be2689c26095ab041b820da047c0d0380c0280802c09031886230ce600ab902ae20ab982ad2c0e9a06cb0365498c115d0300d,0x2c8922008831500d8320a2208b224880220c55608e6c0740c0360c8330a2208b224880220ca7820e6806d023e0681c0601b05010058120661184c19c490a681b822f89a27098258ac106e0836811f0340e0300a0200b0240c62188c339802ae40ab882ae60ab4b03a681b2c0d75263045740c0360c828882,0x6216ca681b340dc117c4e1304d52c58d13823c181e82a0c8360d1340922c8a2310b65340d9a07608be2709826a95ab68b191b8c8cc60783031991e03a0a8320d8340922c8a2310be582adc157b4ad320d838ca32d563237191cb40cc60783030b11e82a0c8360e03b8922c8c42fa0d02d140c0360c828882,0x18303d0541906c1a049164511885b2c116e08bc141e03a0a8320d8300922c8a1208c430965237291e0a0c1c47a0a8320d8398c0248b23b0c42e85018303d0541906c1a049164511885ac1a2b0478303d0541906c1a26812459144] = true := by decide +kernel
def p0_8 : AtlasEntry := (17, e0 ++ [(5,13),(6,8),(6,14),(7,15),(8,16),(9,13)], x0 ++ [(5,6),(7,8),(7,13),(8,14),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 22 14 p0_8 [0xa2609b271986419564091266cd62c02a4603d02cc8c07a7019380f0607a0a8340e0280a2220c4318be5380d0287919109c0f1383e0561405539e29817822ba2609b271986419564091264c962da2c046e023c111d0300d8320c2208aa32880220c53808f044740c0360c8308822a8ca2008831584c1354a5,0xa0601b0641c4611045519440110692c06a4603d01cc8c07a701f300d9c078303d0541a070140511106218c5f29806cc03c111d0300d8388c2208aa20088346341608bc2609aa56ac02a4603d034c8c07a7019380f0607a0a8340e0280a2220c4318be5380d0287919109c0e9383e0561405539e19817822b,0xe0c0f4150681c050144441886317cab01a050f23221581d2b07c0ac280aa73c3302f045744c1364e330c832ac81224cd9b0380548c07a0599180f56032b01e0c0f4150681c050144441886317cab01a050f23221581e2b07c0ac280aa73c5302f045744c1364e330c832ac81224c99306345300d98078223,0xe43b4ad340d5384ae5bc643b4ad354e22a5ea18303a4689a0511884496aa601b300f044740c0360c8388c2208aa32880220d2380d48c07a0399180f5603e601b580f0607a0a8340e0280a2220c4318be5300d98078223a0601b071184411544011068c681c11784c1354b1380548c07a0699180f56032b01,0x1046210c5d4a64d42c0268503b804d0a07c141f8320e82a0b8300b02a882310862e9602b7015e08af09a2609b25598a4190244992b009a140ee0134281f4d85c141c83a0a82e0c02c0aa208c4218ba9c892882860c0f91c074150691a06c944441886317ca6460680ecc8c0d01ea1c8681c47015cc78b045,0x6317cc871153250c141f2380e82a0d4300923148831081309b32aaccab70e4340e23a0ae6406ccaab32adc390d0388e82c970190e22a560134281dc0268503e0a0fc190741505c180581544118843174b015b80af045784d1304d92acc520c81224cd5804d0a077009a140fa6c2e0a0e41d0541706016055,0x321c4552c1a64603b834c8c07c181f2380e82a098340a028888310c62f990e22a66a160b32301dc1664603e0c0f91c0741504c1a05014444188] = true := by decide +kernel
def p0_9 : AtlasEntry := (17, e0 ++ [(5,13),(6,8),(6,14),(7,15),(8,16),(9,14)], x0 ++ [(5,6),(7,8),(7,13),(8,14),(9,10),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 22 13 p0_9 [0x8ae8982649c661906559024499b358b00aa140f40b34281e9c064e03c141e82a0c03c0b022082310c63094e0320a1e46442703c4e0fc14854154d80a605e08ae8982649c6619065590244993258b70b011b808f044740c0360c8308822a8ca20088314e023c111d0300d8320c2208aa32880220c561304a5,0x88e81806c190711844115465100441a4b01aa140f40734281e9c07cc036701e0a0f4150601e0581104118863184a601b300f044740c0320e2308822a880220d18d05822f09826a95ab00aa140f40d34281e9c064e03c141e82a0c03c0b022082310c63094e0320a1e46442703a4e0fc14854154d806605e0,0xc078283d05418078160441046218c612ac064143c8c8856074ac1f8290a82a9b00cc0bc115d1304c938cc320cab204893366c0e0154281e81668503d580cac078283d05418078160441046218c612ac064143c8c8856078ac1f8290a82a9b014c0bc115d1304c938cc320cab204893264c18e14c036601e0,0x417060720e82a0b8340a0288c4218b69c89287a860a0e918260104621125ca9806cc03c111d0300d8320e2308822a8ca20088348e0354281e80e68503d580f9806d603c141e82a0c03c0b022082310c63094c036601e088e8180641c46110455100441a31a07045e1304d52c4e0154281e81a68503d580ca,0xdc0264603e0c0fc190741505c1a0501446210c5b2c056e02bc115f1344c1324ab30cc52048933560132301dc0264603e9a0b830390741505c1a0501446210c5b4a64d42c0264603b804c8c07c181f8320e82a0b8340a0288c4218b6580adc057822be268982649566198a4091264ac0264603b804c8c07d3,0x60160441046218c61361c454c9430507c8f03a0a8348c032488208c4318c253428340766850680f70ec360e23a0ae6405822f61da569b06a982572e0361da569c454c1430607c8f03a0a8350d024888314c4204be6c4aab12ad43b0d8388e02b98f1b12aac4ab50ec360e2380b25bc6c354e22a560132301,0xd871154b069a140ee0d34281f0507c8f03a0a8260c02c088208c4318c26c388a99a8582cd0a077059a140f8283e4781d054130] = true := by decide +kernel
def p0_10 : AtlasEntry := (17, e0 ++ [(5,13),(6,8),(6,14),(7,15),(8,16),(9,15)], x0 ++ [(5,6),(7,8),(7,13),(8,14),(9,10),(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 22 15 p0_10 [0xb031b818e80c78303d0541a4681446210c5a9c0c74063c181e82a0d2340a2310862d560837041e060e03068383d8561a0701a87214850104441a4b031b818e80c78303d0541a4681446210c5ac1a15e2c046e023c111d0300d8320aa3088232880220c53808f044740c0360c82a8c2208ca2008831554a5,0xe0288c4218b65380d0287919109c0e9383e8521505541a19817822ba26c99271956619064091266cd62c02a4603d02cc8c07a7019380f0607a0a8340e0288c4218b65380d0287919109c0f1383e8521505541a29817822ba26c99271956619064091264c962de2a50790a4388ea2a95283c8521c47515525,0x7d0a42a0aa8345302f045744d9324e32acc320c81224c993063c5300d98078223a0601b0641c4551844119440110692c06a4603d01cc8c07a701f300d9c078303d0541a0701446210c5b29806cc03c111d0360c8388aa3088220088346341608baa7098256ac02a4603d034c8c07a7019380f0607a0a8340,0x98078223a06c19071154611044011068c681c11754e1304b1380548c07a0699180f56032b01e0c0f4150681c0511884316cab01a050f23221581d2b07d0a42a0aa8343302f045744d9324e32acc320c81224cd9b0380548c07a0599180f56032b01e0c0f4150681c0511884316cab01a050f23221581e2b0,0xa7224a1ca18303e4701d0541a4689a0511884316ca6460680ecc8c0d01e81c06a1c47215cc68b045e03b4ad350e1354ae5b4603b4ad388d52a5aa18303a4681b2511884097aa601b300f044740c0360c8388aa3088232880220d2380d48c07a0399180f5603e601b580f0607a0a8340e0288c4218b65300d,0x54170681446210c5b2c056e02bc115e9344d9324c520cab2048933560d32301dc1a64603eca0b8303c0741505c1a0511884316d299350b0599180ee0b32301f0607e0e03a0a82e0d0288c4218b6580adc057822bd2689b26498a419564091264ac1664603b82cc8c07db417060780e82a0b8340a2310862d,0x301c4552c1a64603b834c8c07c181f2380e82a098340a2310862d980e22a66a160b32301dc1664603e0c0f91c0741504c1a0511884316cc071153250c141f2380e82a0d4248c0220c4224ba6c8aab22ad8380d4388ec2b98e1b22aac8ab60e0350e23b0b25b860388a95834c8c0770699180f8303f0701d0] = true := by decide +kernel
def p0_11 : AtlasEntry := (17, e0 ++ [(5,13),(6,8),(6,14),(7,15),(8,16),(9,16)], x0 ++ [(5,6),(7,8),(7,13),(8,14),(9,10),(9,13),(9,14),(9,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 22 14 p0_11 [0x4942c0c6e063a031e0a0f41506918041188431727031d018f0507a0a8348c0208c4218b95820dc107818380c1a0e0f6158681806a1c85218440110692c0c6e063a031e0a0f4150691804118843172f70680b011b808f044740c0360c82a8c2208ca20088314e023c111d0300d8320aa3088232880220c525,0xc03c082310862e94e0320a1e46442703a4e0fe15850154f706605e08ae09b2649c655986419024499b358b00aa140f40b34281e9c064e03c141e82a0c03c082310862e94e0320a1e46442703c4e0fe15850154f70a605e08ae09b2649c6559864190244993258b80aa41ec2b0e23a8aa5520f6158711d455,0xac1fc2b0a02a9ee14c0bc115c1364c938cab30c83204893264c19014c036601e088e81806c190711546110465100441a4b01aa140f40734281e9c07cc036701e0a0f4150601e04118843174a601b300f044700d8320e22a8c220880220d18d05822ea9c26095ab00aa140f40d34281e9c064e03c141e82a0,0x36601e088e01b0641c45518441100441a31a07045d5384c12c4e0154281e81a68503d580cac078283d054180781046210c5d2ac064143c8c8856074ac1fc2b0a02a9ee0cc0bc115c1364c938cab30c83204893366c0e0154281e81668503d580cac078283d054180781046210c5d2ac064143c8c8856078,0xe82a0b8300aa208c4218ba580adc057822bf2609b264986629564091264ac1668503b82cd0a07db6170507c0e82a0b8300aa208c4218ba9c89286a860a0e9180649046210260a9806cc03c111d0300d8320e22a8c2208ca20088348e0354281e80e68503d580f9806d603c141e82a0c03c082310862e94c,0x20c4224b66c0aab02ad03a0dc388e42b98d1b02aac0ab40e8370e2390b25b468388d52a560d34281dc1a68503e0a0fc1e0741505c180551046210c5d2c056e02bc115f9304d9324c3314ab2048933560d34281dc1a68503ecb0b8283e0741505c180551046210c5d4a64d42c1668503b82cd0a07c141f83c,0xb069a140ee0d34281f0507c8f03a0a8260c0208c4218ba68388a99a8582cd0a077059a140f8283e4781d054130601046210c5d341c454c9430507c8f03a0a8348c130082310862e94d0a0d01d9a141a03d83a0dc388ec2b98e1608bd07695a6e1826a95cb70d07695a71152e50c181f23c0e82a0d4248d02,0xd071154] = true := by decide +kernel
def p0_12 : AtlasEntry := (17, e0 ++ [(5,13),(6,8),(6,14),(7,15),(8,16)], x0 ++ [(5,6),(7,8),(7,13),(8,14),(9,10),(9,13),(9,14),(9,15),(9,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 22 17 p0_12 [0x21c5c078223a0601b06415061154651004419cf587045d1244e1304d52c58d140ea2a8e2390b25608e7046ae03c141f234892300b036082310862e940ea2a8e2390b1830548c0d80798191810eb0323021c6c078223a0601b06415061154651004419cf60b045d1244e1304d52b56d184c1354a96a82525,0x1806c19061104551004419b298b0199180ee0332301f0607e0e0220d22e0d0280a2260c4318be5808dc0478223a0601b064184411544011066c6630607c8d2248d1340a2310892d540ea2a8e2390ae4e08eb046b603c141f234892300d82c082310862e940ea2a8e2390ad82c548c0b80798191810eb0323,0x6850438d80f044740c0360c82e0822a8ca2008833a0c158239c11e0c0f91a4491a0501b0511884316cb0751546a9c476162f60b045d1244e1304d52b56e184c12a5ca160237011e088e81806c190611045519440110672c0664603b80cc8c07c181f8380a82e092340a028898310c62f960237011e088e8,0xc19061104551004419b198c141f234892304c0208c4224b9583a8aa388ec2b954282e01e60685043ac0d0a0871701e088e81806c1905c104551944011067416270475823c181f234892340d8280a2310862d960ea2a8d5388ec2b5eb0e08ba2489c2609aa58b1c2c1d4551c476164aa141b00f30342821d6,0xc111d0300d8320aa308822008833633154a97a85808dc0478223a0601b06418441154651004419cb019a140ee0334281f0507e0f02a0b8248c02c098208c4318c25808dc0478223a0601b064184411544011066ca62c0668503b80cd0a07c141f83c088348b8300b026082310c630960237011e088e81806,0x1ea3e0a82e0922c8c0260c42e9608b7045e0c0fc1505c124681446210c5ac1a2c046e023c111d0300d8320aa308822008833653160332301dc0664603e0c0fc11069170681446210c5b2c0664643b80cc8c87c141ea3e088348b82c8c0260c42e9608b7045e0c0fc11069170681446210c5ac1a2c046e023,0x446210c5b5562c02a46039380f0607e0b834892340e0288c4218b6a2c5bc5818dc0c78303f05c1e469124681446210c5b15e2c046e023c111d0300d8320aa3088232880220cd3808f044740c0360c82a8c2208ca2008833560332301dc0664603e0c0fc1505c124681446210c5b2c0664643b80cc8c87c14,0x8b97b85808dc0478223a0601b064154611044011066c6614c1430607c8d2248d0364a2310812f8e08ba2489aa70982591c02a46039580f0607e0b834892340e0288c4218b6ab0380548c072b01e0c0fc17069124681c0511884316d460c78b045d1244d5384c12b960152301c9c078303f05c1a4491a0701,0xc8770199190f8303d47c1505c124591404c1885b2c116e08bc141f82a0b8248c0208c4218b97b85808dc0478223a0601b064154611044011066ca62c0668503b80cd0a07c141f8220d22e0c0208c4218ba580cc8c8770199190f8303d47c11069170591404c1885b2c116e08bc141f8220d22e0c0208c421,0xe0b834892300f0208c4218baaac580550a072701e0a0fc17069124601e04118843175458b80b031b818f0507e0b83c8d2248c0208c4218ba3405808dc0478223a0601b06415461104651004419a7011e088e81806c19055184411944011066ac0668503b80cd0a07c141f82a0b8248c0208c4218ba580cc8,0x22c8d2248b558c8dc6472d033181e0c0c2c47c8b234892380ee310be8340b4292960a0f91a4491806490462102611c1174491354e1304b2380550a072b01e0a0fc17069124601e04118843175560700aa140e5603c141f82e0d2248c03c082310862ea8c1901608ba2489aa70982572c02a85039380f0507,0x8e083c111f02c0d0240e0300d4390a4280823288a220d660c0f916469124681446216b068ac11e0c0f916469124689a0511885b1c117c4b134491384c1354b16344e08f0607c8b234892344d0288c42d9608be2589a2489c2609aa56ada2c646e3233181e0c0c664780f22c8d2248d0288c42f960ab7055f,0xc181f22c8d2248d0288c42d] = true := by decide +kernel
def p0_13 : AtlasEntry := (16, e0 ++ [(5,13),(6,14),(6,15),(7,8),(8,14)], x0 ++ [(5,6),(6,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 22 11 p0_13 [0xd0370e0240b0300c433088309612b7095e0e2e071724d93bcaf38c932ccc22c05180d8c0790a4370e03b0a95180d8c0790a4370e03b0a55245828dc1478283f45d18071144531885717a7051e0a0fd174601c45114c6215c5eac246e123c1c1c0e0f11cc531884d16a7091e0e0e070788e6298c4268b50b8,0x5d1b4661046b2c246e123d2549ea6e9c26496a368d0541e86e1c076152d0541e86e1c07614aa48b051b828f054708e6298c03288033888304e0a3c151c2398a6300ca200ce220c1582adc1578283ca601ce539885ca8c06c603c8521b8701d85518c0790a4370e03b0a55180d8c0760837041e120c1c07c0,0x341507a1b8701d855341507a1b8701d852941e86e1c07614ab091b848e41b07d174781c470124591884d16c9a11e120f4150691b875120581845d1b4661046b2c246e123906c1d2549ea6e9c2491646496a4687041e120f81a074150691b875184] = true := by decide +kernel
def p0_14 : AtlasEntry := (16, e0 ++ [(5,13),(6,14),(6,15),(7,8),(8,15)], x0 ++ [(5,6),(6,8),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 22 11 p0_14 [0xd0380dc240b0300c433098309612b7095e0e2e071724d93bcaf28c932ccc22c04980d4c0790a4380dc3b0a94980d4c0790a4380dc3b0a55245830dc1878283f45d1807114453188571727061e0a0fd174601c45114c6215c5cac246e123c1c1c0e0d11cc531984d16a7091e0e0e070688e6298cc268b50bc,0x5d1b4661046b2c246e123f25c9ea709ba6c96a368f05c1e8701b876152f05c1e8701b87614aa48b051b828f054708e6298c03288033888304e0a3c151c2398a6300ca200ce220c1582adc15782834a601ce539885ea4c06a603c8521c06e1d85514c0790a4380dc3b0a54980d4c0760837041e120c1c07c0,0x3c1707a1c06e1d8553c1707a1c06e1d8529c1e8701b87614ab091b848e41b07d174781c051124591984d16c9a11e120fc170791d46e120581845d1b4661046b2c246e123906c1f25c9ea709ba491646c96a4687041e120f81a07c170791d46e184] = true := by decide +kernel
def p0_15 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(6,15),(7,8),(8,16),(16,1)], x0 ++ [(5,6),(6,8),(8,14),(8,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 22 15 p0_15 [0x1b238f05064ae3906c18062174a531b298ec0c6e0635871b438d91c782832571c8360c0310be5298d94c760637031ac38da1c6c8e3c14192b8e41b0601885cbdc2a90790a4380fc3b0a95520f2148701f87614aa48b091b848d0e07818380c1e2288e6298ba2d4e1234381e060e030788a2398a62e8b5340,0x160837041e0a8c4c07f0bc3c8e4290c0318c974849a1009107a0472b4307d820dc10782a3c0501c85218c5418a408e56860fb041b820f054780a0390a4318a831560ab7055e328cb50b4582adc1578ca33055483c8521c07e1d8552a90790a4380fc3b0a564290e03f0ec2954a636531d818dc0c6b0e3687,0xadc457802bc2759566094261952449ad57873e4d0806fe07e178641e8701604c14ce78b041b820f05462603f85e1e4721486018c64be4048395a133eb016d80bb005b802f0507c0e1284a5310ba568adb457602bb115b88af005784eb2acc1284c32a48935aae0f749a100dfc0fc2f0d83d0e02c088299ee,0x180fe1787a1c0711447214862198652d44760837041e0a8c340780a0308e4290ce318c55820dc10782a30d01e0280c2390a4338c631561237091e060e0307c0e2288e6298b53b45820dc10782a31301fc2f0f2390a4300c6328241cad099f580b6c05d802dc0178283e070942529885f2b456da2bb015d88,0x105e0a0fc972601d2549885d2c456e22bc415fb2ecf33acab304a1204d32a48935aae0f7522100ded603906c1c852110701d8533dc2c006e003c151f82e0c2380a0284c62a4d1750582adc15784a138ca331431161237091e060e0307c0e2288e6298b53848f03070183e0711447314c5aac106e083c2418,0x5398a62a222c006e003c151f82e0c2380a0290c62b0d21c4884426788e8844267d882dc4178283f25c980749526217cb115b88af1057ecbb3cceb2acc12848134ca9224d6abc39f4884037b580ec190721484c1c07614ce78b001b800f0547e0b8308e0280a1318a9345f40712211099e23a211099f620b7,0xe4290f4380ec2a915034981fc2f0e4290f4380ec2b9ca1e91f0bc390a43d0e03b0aa44c0d2a07f0bc390a43d0e03b0ae7a87245245820dc10782a3d0541c050184721486318a7041e0a8f415070140611c85218c62ac146e0a3c151ea2a8e2288c2398a6328863388a34960ab7055e0a2f09427294a619ce,0x1f0bc390a43d0e03b0a67c2f0e4290f4380ec299c91f0bc390a43d0e03b0a67c2f0] = true := by decide +kernel
def p0_16 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(6,15),(7,8),(8,16)], x0 ++ [(5,6),(6,8),(8,14),(8,15),(16,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 22 15 p0_16 [0xc06e1d852ac246e1234381c8360fa2e8f0380e2288922c89a2d95c0b6e05cd22ec246e1234e05f5384dd2d86d15c036e01cd20fa1c06e1d854ab806dc039a41f4380dc3b0a55245820dc1078283807214861190411984518a7041e0a0e01c852184641046611462ac146e0a3c145e4290c1398a6314c1340,0x40fa168701d857296074d038981a540fa168701d859296074d038981a540fa168701d856b162c146e0a3c141f02c0e0300a23288a2f560c37061e0a0f8160701805119445172f50e48a48b051b828f050790a4308e6298c4304e0a3c141e4290c2398a6310c15700db8073483e8701b8761546e01cd20fa1,0x300a23288a2f560c37061e0a0f8160701805119445172e50f48c141f02c0e038cc020c81224ba359ab1303a681ea3d0b4380ec2b98e0d66ac4c0e9a07a8f42d0e03b0b25b85828dc14782839078160701b060144621944517a7051e0a0e41e0581c06c18051188651145eba168701d854a96074d038981a5,0xb4380ec2b98f0566aa4c0e9a07a8f42d0e03b0b25bc5830dc18782839078160701b06014462194451727061e0a0e41e0581c06c18051188651145cba168701d854a9a074b038a81a4c0fa168701d85729a074b038a81a4c0fa168701d85929a074b038a81a4c0fa168701d856b162c146e0a3c141f02c0e0,0x18051188651145cbd430507c0b0380e330083204892e8d66ac540e9607a8f42d0e03b0ae638359ab1503a581ea3d0b4380ec2c96e160a37051e0a0ec1e0581c06418051188651145e9c1478283b0781607019060144621944517ae50e85a1c07614ac141f02c0e028cc020c81224be159aa9303a681ea3d0,0x5018048160641086612444194888c501d820dc1078283e0681c05018048160611904219844194188e85a1c076152c141f02c0e028cc020c81224be159aa9503a581ea3d0b4380ec2b98f0566aa540e9607a8f42d0e03b0b25bc5830dc1878283b078160701906014462194451727061e0a0ec1e0581c064,0x7615c8581a340ec1907a168701d859216068d03b0641e85a1c07615ac58e85a1c076152f50e85a1c07614ae48b041b820f0507c0d0380a0300902c0c8210cc220c65820dc1078283e0681c05018048160641086612244194b041b820f0507c0d0380a0300902c0c8210cc220c59445820dc1078283e0681c,0xc90d034581c8360f42d0e03b0ad62c742d0e03b0a9728742d0e03b0a57a45820dc1078283e0581a070140601c852190421984418cb055b82af0517ccb334ce5294c339c91224c531911160837041e0a0f8160681c05018072148611904219844194188e85a1c07615268701d854a16068d03b0641e85a1c0,0xc076152e50e85a1c07614a68701d852ac106e083c141f02c0d0380a0300e4290c8210cc220c6582adc157828be6599a67294a619ce589126298c888b041b820f0507c0b0340e0280c0390a4308c8210cc220ca0c4742d0e03b0a934380ec2a50d034581c8360f42d0e03b0ae4340d160720d83d0b4380ec2,0x8be6699267294a61962539326298c888b041b820f0507c0d0240e0280c0390a4308c8210cc220ca0c4742d0e03b0a97a85820dc1078283e06812070140601c852190421984418cb055b82af0517ccd324ce5294c3244a7264c531911160837041e0a0f81a0481c05018072148611904219844194188e85a1,0x3a168701d8552c106e083c141f034090380a0300e4290c8210cc220c6582adc15782] = true := by decide +kernel
def p0_17 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(6,15),(7,13),(8,16),(8,17),(13,3)], x0 ++ [(5,6),(6,8),(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 22 12 p0_17 [0x106e0836811c380e0c06260317018180f81607014060100481a4a1c1b0e0e8306c18384c1c2e0f030680a8200883259215023b041b820da0470e0383018980c5c060603e0581c050180401206928706c383a0c1b060e13070b83c0c1a02a080220c95c85098d84c742e36171a95098d84c742e36171a5524,0x34e018f00f4150641b072148719807a19870174b60c70a681b340f89c250982572a5069c031e01e82a0c8360e4290e3300f4330e02e98b16e154abb055b82aea5170f0bda569f67394e78974170a1c1b0e0e8306c18384c1c2e0f030680a820088324c383a0c1b060e13070b83c0c1a02a080220c95408ec,0x18b80c0c07c0b0380a02009035ab31438361c1d060d8307602b7015e060ea14062150401106952628706c383a0c1b060ec046e02384c1c2e0f03060088326721a8aa388a22a4a8e2288a95098d84c742e36171a56a454a0d380782831e01e82a0c8360e4290c03d0cc380ba5340d9a07c4e1284c12c9528,0x3a85018854100441a4b241b920e1c070603c0418980c5c060603e0581c050100481ad5a0a1c1b0e0e8306c183b015b80af030750a0310a82008833a741438361c1d060d830760237011c260e170781830044193490a1c1b0e0e8306c183b245b922f030750a0310a82008833964837241c380e0c07808313,0x44a9224d6ac850e0d8707418360c1d80adc0578183a850188541004419d390a1c1b0e0e8306c183b011b808e13070b83c0c180220d19505098d84c742e36171a96a85098d84c742e36171a53098e85c6c2e34aa1c1b0e0e8306c183b011b808e13070b83c0c180220ca50e0d8707418360c1d922dc917818,0x110672c056e02b8705c182f2456060be2589c25090248952449ad598a1c1b0e0e8306c183b015b80af030750a0310a82008832a531438361c1d060d830760237011c260e1707818300441a33a0a1c1b0e0e8306c183b245b922f030750a0310a820088329602b7015c382e0c17922b0305f12c4e1284812,0x2d831c3896268922709426095caa41b520ea5069c031e01fc2f0e4290e3300f4330e02e98b16e154ab6a55d82adc157528b8785fb2ece729cf12e82e142636131d0b8d85c6a4c263a171b0b8d4a8706c383a0c1b060ec046e02384c1c2e0f03060088349438361c1d060d8307648b7245e060ea140621504,0x154836a41d4a0d380782831e01fc2f0e4290c03d0cc380ba712c4d1244e1284c12c954836a41d4a0d38063c03f85e1c8521c6601e8661c05d] = true := by decide +kernel
def p0_18 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(6,15),(7,13),(8,16),(8,17),(13,4)], x0 ++ [(5,6),(6,8),(7,8),(13,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 22 12 p0_18 [0x4740836041c380e0c06260317018180f91647114461104491a4a1c1b0e0e8306c18384c1c2e0e030684a92048932552158236c11d020d81070e0383018980c5c060603e4591c451184411246928706c383a0c1b060e13070b8380c1a12a481224c94c85098d84c742e36171b15098d84c742e36171ad62c,0x41a780c7c0790a438cc03d0cc380ba4a85385360d9b07580bc2509825329c06ce039701cd80ea5069e031f01e4290e3300f4330e02e94912e14d8b66c5d52aea5170f8bf67394e789c651974170a1c1b0e0e8306c18384c1c2e0e030680a820088324c383a0c1b060e13070b8380c1a02a080220c95608db,0x481886b56628706c383a0c1b060e8056c02b80c1d4280c42a080220d2a4c50e0d8707418360c1c260e17070183c45110044193390d4551c451162547114458a84c6c263a171b0b8d6b5629c06ce039701cd80ea5069e031f01e4290c03d0cc380c42e94d8366c1d602f094260954a701b380e5c073603a9,0x8834944836241c380e0c06260317018180f81607014040120621ad5a0a1c1b0e0e8306c183a015b00ae030750a0310a82008833a741438361c1d060d8307098385c1c060f11444011064d2428706c383a0c1b060e8916c48b80c1d4280c42a080220ce5120d89070e0383018980c5c060603e0581c05010,0x49ad590a1c1b0e0e8306c183a015b00ae030750a0310a82008833a721438361c1d060d8307098385c1c060f11444011068ca8284c6c263a171b0b8d8b58284c6c263a171b0b8d6984c742e36171ad50e0d8707418360c1c260e17070183c45110044194a1c1b0e0e8306c183a245b122e030750a0310a820,0x88339402b6015c382e0c17122b0305f12c4e128481244a9224d6acc50e0d8707418360c1d00ad80570183a8501885410044195298a1c1b0e0e8306c18384c1c2e0e030788a220088346741438361c1d060d8307448b6245c060ea14062150401106528056c02b8705c182e2456060be2589c250902489524,0xa14e1580b6c05ce02d701784a1304a65520da90752834f018f80fe17872148719807a19870174a48970aa55b52aea5170f8bf65d9ce539e2719465d05c284c6c263a171b0b8d8984c742e36171b150e0d8707418360c1c260e17070183c451100441a4a1c1b0e0e8306c183a245b122e030750a0310a8200,0x154836a41d4a0d3c063e03f85e1c8521807a198701885d2b016d80b9c05ae02f094260954aa41b520ea5069e031f01fc2f0e4290e3300f4330e02e92] = true := by decide +kernel
def p0_19 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(6,15),(7,13),(8,16),(8,17),(13,9)], x0 ++ [(5,6),(6,8),(7,8),(13,3),(13,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 22 9 p0_19 [0xe0280d4200dc240842309435960237011e020f8160701406a1006e120421184a1ad3a8b065b832f0117c4b1384a1350a0310a820088339602b7015e028f896270942601a85018854100441a54989a8b011b808f0447a8aa3b8ae300c231880220c99c86a2a8e2288e02a4a8e2288e02a584a138ca3394a5,0x2008832960237011e020f8160701406a1006e120421184a1acb011b808f0107c0b0380a035080370902108c250d69d45832dc197808be2589c2509a85018854100441a4b015b80af0187c4b1384a1300d4280c42a080220ce9d04d45808dc0478223d4551dc571806118c4011064d242c046e023c041f02c,0xb011b808f0447a8aa3b8ae300c2318ca] = true := by decide +kernel
def p0_20 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(6,15),(7,13),(8,16),(8,17),(13,10)], x0 ++ [(5,6),(6,8),(7,8),(13,3),(13,4),(13,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 22 9 p0_20 [0xe0280d4200dc240842309435960237011e020f8160701406a1006e120421184a1ad3a8b065b832f0117c4b1384a1350a0310a820088339602b7015e028f896270942601a85018854100441a5498aa8b011b808f0447a8aa3b8ae300c231880220c99c86a2a8e2288e0294a8e2288e029584a138ca3294a9,0x2008832960237011e020f8160701406a1006e120421184a1acb011b808f0107c0b0380a035080370902108c250d69d45832dc197808be2589c2509a85018854100441a4b015b80af0187c4b1384a1300d4280c42a080220ce9d05545808dc0478223d4551dc571806118c4011064d242c046e023c041f02c,0xb011b808f0447a8aa3b8ae300c2318ca] = true := by decide +kernel
def p0_21 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(6,15),(7,13),(8,16),(8,17),(13,11)], x0 ++ [(5,6),(6,8),(7,8),(13,3),(13,4),(13,9),(13,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 22 9 p0_21 [0x3508037090310842309435940236011f02c0e0280d4200dc240c42108c250d69d45032d8197c4b1384a1350a0310a831480220ce508b2d60761165ac0f42acb581d85596b03f480e67069b83e0535262ea351547715c601c451184631944011064ce4351547114470162547114470162b045e1284e328cad,0x44194a011b008f8160701406a1006e12062108461286b28046c023e0581c0501a8401b848188421184a1ad3a8a065b032f8962709426a1406215062900441a4a11656c0ec22cad81e85595b03b0ab2b607e901a6e0e6707c0a69d05d46a2a8ee2b8c0388a2308c632880220c9a485008d8047c0b0380a0,0x18223d4551dc57180711446118c651] = true := by decide +kernel
def p0_22 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(6,15),(7,13),(8,16),(8,17)], x0 ++ [(5,6),(6,8),(7,8),(13,3),(13,4),(13,9),(13,10),(13,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 22 20 p0_22 [0x8037090310842309435940236011f02c0e0280d4200dc240c42108c250d69d45032d8197c4b1384a1350a0310a831480220ce508b2ce07611659c0f42acb381d85596703f480e6b069d83e05352632a351547715c601c451184631944011064ce435154711447015a54711447015a7045e1284e328cb1634,0x4194a011b008f8160701406a1006e12062108461286b28046c023e0581c0501a8401b848188421184a1ad3a8a065b032f8962709426a1406215062900441a4a11655c0ec22cab81e85595703b0ab2ae07e901a760e6b07c0a69d06546a2a8ee2b8c0388a2308c632880220c9a485008d8047c0b0380a0350,0xaa5c1b2e0e8706c383b711bb88e13070183805015040110672f7074b8365c1d0e0d87076e237711c260e030700a02a080220d252e0d9707438361c1db88ddc46870b5385c0304c533493142636131d018d80c6a542636131d018d80c6954907201218ca3388a22d58223d4551dc57180711446118c651004,0x6cb83a1c1b0e0e9c46ce2384c1c060e0140541004419cb9c1d2e0d9707438361c1d388d9c47098380c1c0280a8200883494b8365c1d0e0d87074e236711a1e2d4f1700c1314cd1cc5098d84c740636031b15098d84c740636031ad62c2485098d84c740636031aa5098d84c740636031a53098e80c6c0634,0xa0e6599c65195c820472b6530118ba2477798253b6530118ba2477718253b6530118ba247754c58ba0f25c9d25494ab451ba28f450780f22c8e2288c03d8a0358a820088359ecbb3acab2a549134184a138ca333413184a138ca332542636131d018d80c6c942636131d018d80c6b4c263a031b018d6a970,0x92a4a95a28dd147a303c07916471144601ec501ac54100441acf65d9d65594a950aa0d0541c0501845098c549a4b411ba08fd17475154601e4501a454100441ac5455050c250954f50c250954e504a95a0e6599c651964820472b6530116ca2477798253b6530116ca2477718253b6530116ca247754b60c,0x4d25a08dd047e8ba3a8aa300f2280d22a080220d6262682461284a67a461284a6724254ad0732cce328cb24102395b29808b65143bbcc129db29808b65143bb8c129db29808b65143ba65b0650732cce328cae4102395b29808c5d143bbcc129db29808c5d143bb8c129db29808c5d143ba662c5d0792e4e,0x300eee304a71220c22e9300ef55d27200df0d836131a68304502394267b08ba4c03bc102394267b08ba4c03bd5749c8037b098d1b0699ec11408e5099cc22e9300ef0408e5099cc22e9300ef55d27200df0d836131a67301d4aac7b2eceb2acb262c682a0e0280c2284c62a4d15d0682a0e0280c2284c62a,0x1408e5099eb2329300ef0408e5099eb2329300ef56527200dea26345c1a67ac45023942672c8ca4c03bc1023942672c8ca4c03bd5949c8037c2e0d44c699cb0752ac1ecbb3acab2b96c1a0a8380a0308a1318a9345941e4b93a4a92b9482b6415fb2eceb2acc13cca134ca920489358c8f304a71220c22e9,0x3800f415076158701406118c66ac046e023c111ea2a8ee2b8e2288c2318ca2388a349608b7045e1284e328ce5294c7314cd6cc682a0e0280c2290c62b0d2792e4e92a4b2520ad9057ecbb3acab304f3284d32a481224d62e3cc129c4882c8ca4c03bb8c129c4882c8ca4c03bd5949c8037c2e0d44c69a0b1,0x2a872b640099e23b640099f60a37051e0a0fe1787a1c07214864180661884517c950a70ace40099cfa4e40099cfe070942530e56c80133c476c80133ec146e0a3c141fc2f0f4380e4290d8300cc3108a2f94912e0811db2005f60ab7055fb2ecf139ca738ca32e82e160037001e82a0ec2b0e0280c2318cd,0xe56c80133c476c80133f0507f0bc3d0e0390a4300cc310ba5672004ce7d272004ce7f0384a12c872b640099e23b640099ff0bc3d0e0390a438cc0330c42e96c18e159c801339f49c801339fc0e1284ae1cad90026788ed900267fc2f0f4380e4290e3300cc310ba62c5b85672004ce7d272004ce7f0384a1,0x40636031aa5830dc187098b80c5e000f996671946509524091269514552284c6c263a031b018d52c186e0c384c5c062f0007ccb338ca3284a92048934aaa289149160037001e080f415076158611806219041114669c0078203d0541d85618460188641044519ab041b820f014071144721486098a648e40,0xc6c263a031b018d928186c0c384c5c062f9966719465095260102449a5561458c58c101e82a0ec2b0c2380a0300c432082228cd682a0ec2b0c2380a0300c432082228cd5820dc10780a0388a2390a4304c532492142636131d018d80c780a65098d84c740636031a6a245098d84c740636031a65098d84c7,0xb64fb001b800f0407a0a83b0ac308e0280c0310c82308834813160837041e0280e2288e4290c6310c93820f014071144721486318864a84c6c263a031b018f015ca131b098e80c6c0635d458a131b098e80c6c0635ca131b098e80c6c06364a061b030e1317018be6599c651942549804091269518556284,0xb001b800f0407a0a83b0ac380a0300c43208c220ce5800dc0078203d0541d8561c0501806219046110489a4b001b800f0407a0a83b0ac380a0300c43208c220cda4c5800dc0078203d0541d8561c0501806219046110491a4d98980472] = true := by decide +kernel
def p0_23 : AtlasEntry := (16, e0 ++ [(5,13),(6,14),(6,15),(7,14),(8,15)], x0 ++ [(5,6),(6,8),(7,8),(7,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 22 12 p0_23 [0x94e036701e2a0f4150701b0661925329229c06ce03b281b940d1c066023c181e0308ec2b0c831088314ce03b281b940d1c066023c181e0308ec2b0c8310883142f160237011e0a0e81c8601d4711446618849154609c0478283a072180751c4511986212455182b061b830f050790a4388a23109b2e598a1,0xc71188631145b2c11754f52d4e0360d4330ad5b43808f0447c0f82e0d03a8aa300c82c0902a0ca2008835954f52d4e0360d4330a52a54d0e023c111f03e0b8340ea2a8c0320b0240a832880220d6553d4b5380d8350cc394a54b45828dc1478283c86098071144621145ea9c06ce03c541e82a0e0360cc29,0xc091d03c0b0380d6388c43188a2d95823c091d03c0b0380d6388c43188a2d8e08baa7a96a701b06a19858b1a270478123a078160701a] = true := by decide +kernel
def p0_24 : AtlasEntry := (16, e0 ++ [(5,13),(6,14),(6,15),(7,14)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(8,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 22 21 p0_24 [0xf52d4e8394a5314e92b972160a3c541ea2a8e2380a962a0f5154711c054ac05784a130ce52952e164837241d4a8dd00782a3e85a1cc5318476158631d0652c04753036981d948dca4793036311ee2b8c4350b554c0da60765237291e4c0d8c47b8ae310d42d44e142cb6165d82adc1578ca32f42f198a121,0xc2532642c1478a83d4551c470162c541ea2a8e2380b1580aec61784a130cad5b824c8e164782a3a0481ec7314c611c46d18c66194c541d802ea92a741ca5298a7495cb90b061e2a0f5154711c052b1507a8aa388e0295602bc25098652952a708991c2c8f0547c0b03d8e6298c2388ca318cc3298a83b005,0xf0140611c85218250910668e63050790a4310b94e00d700693238591ad88f0547d8e6298c2388c6330ca4e22d71178a83d07294a749c2532642c1878a83d4551c47015ac541ea2a8e2380ad580adc61784a130cb16385600db00713238591ab88f0547d8e6298c2388c6330ca5622db1178a83d07294a749,0xdc6066023c05018472148641084419ab031d098d84c78a839031e02b96063a131b098f1507206364b031d098d84c78a839031ad62c5808ec606e3035305e0280c2390a4304a1220cd24c5818e84c6c263c541c818f014cb031d098d84c78a839031aa5818e84c6c263c541c818d2a922c04763037181a982,0x541c0769c25094cd48c541e82a0e03c4c92998a83d0541c078992552c1585303b82b0a607a4c1b260ec0478123c06c19048160541145b41445231507a0a8380f1324aa582b0a607705614c0f498364c1d808f024780c8360b0240a8228b68a88245245808ec606e3033011e0280c2390a432084220cd58c0,0x14071144641006212444192b041b820f0047a0e0280c0390a4368c4348c22208c339608b7045e0a0fa1c2509ca52990401884491a64ac016e00bc091ed2b4e0384a1310c62a4b56c85828dc1478283c852180711446217ae78c541e82a0e0299600bc541e82a0e029a291600bc541e82a0e029a0918a83d0,0x19cb001b800f0107b0ac3a0e0280c0200d1310902a08834960037001e020f6158741c05018040188481504419b498b001b800f0107b0ac3a0e0280c0200d2310902a088349f31aa03b001b800f0107b0ac348e8380a030080310902a088348b3160237011e0a0f0140711446410062124441927011e0a0f0,0xdc571886a16a6311d4c0da6071a03b291b948f2607b8ae310d42d51a23b041b820ea54782a3d8561cc5318072148631106928d16c68baa55b52aec156e0abc6519885a85a09c2c146e0a3c141e4290c0388a23108a2f4e0a3c141e4290c0388a23108a2f560037001e020f6158741c050180401884815044,0x200c433088329a8aa350e2380a99a85828dc1478283e068160701407419051184401886611067351546a1c470153250ee5b9c2509867394a970b241b920dd0078283e85a1c0501b87615864100621d044194b055b82aea517828bde579ca529827194662994690a311b188ea606d3038d01d948dca479303,0xb1930582afb96e709426195ab70d4551a8711c0532c186e0c3c141d03c090380a03a0c8288c2200c433088329a8aa350e2380a59a45828dc1478283a078120701407419051184401886611067351546a1c47014b248ee5b9c25098653952a70d4551a8711c0552c186e0c3c141f0340b0380a03a0c8288c2,0xc01d600d700740a36051e0a0f01407419051184401886611067351546a1c47015b2587055f72dce1284c32c58e1a8aa350e2380b25600e7006d803a061b030f050780a03a0c8288c2200c433088329a8aa350e2380b19b05600e7006d803a051b028f050780a03a0c8288c2200c433088339a8aa350e2380,0x2601085c9326b42a2c146e0a3ec5b1c0501847314c60942441a2a2b1b158e84c6c2639031e0350a65158d8ac742636131c818ea154a2b1b158e84c6c2639031d4295490f407418283c8521885cb51546a1c47015c9c01d600d700740c36061e0a0f01407419051184401886611065351546a1c47015b3589,0xa03008433082228d6722c8e1284c1380a0300842e4cc264d68545828dc147d8b6380a0308e6298c128488345456362b1d098d84c72063c06a15ca2b1b158e84c6c2639031d42c9456362b1d098d84c72063a856b161e81282c006e003c141f22c8ec308ca3008433082228d65800dc0078283e4591c25098,0x8123809181aaf595670942689ca6b02a2c096e04ba025b012f896271946689e82c006e003c151e2288e0280ca208c62408a359600b7005a982f054788a2384a1304c62448935a5514d236691d822dc1178123c074952711ca529886315a5b36a2c156e0abca5298271946641a26a0c141f22c8ec308ca380,0x5828dc147d8b6380a0308e6298c8220d25828dc14781238091f62d8e2308e6298c6359a803b045b822f05060683e0581d2721c27294a629986211a6142a28596c2cbb055b82ae1997acab38ca3358351] = true := by decide +kernel
def p0_25 : AtlasEntry := (16, e0 ++ [(5,13),(6,14),(6,15),(7,15),(8,14)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 22 12 p0_25 [0x94e036701e2a0fc17070190661925329229c06ce03b241b920d1c066023c141e0308ec2b0c831088314ce03b241b920d1c066023c141e0308ec2b0c8310883142e160237011e0a0f8180521d4711446618849154609c0478283e060148751c4511986212455182b051b828f050790a4388a23108b2f598a1,0xc51198631145b2c11754f52d4e0320cc350ad5b43808f044740f82e0f03a8c02a8c8240b02a0ca2008835954f52d4e0320cc350a52a54d0e023c111d03e0b83c0ea300aa320902c0a832880220d6553d4b5380c8330d4394a54b45830dc1878283c86098071144621145ca9c06ce03c541f82e0e0320cc29,0xc091d03c0b0380d6288cc3188a2d95823c091d03c0b0380d6288cc3188a2d8e08baa7a96a70190661a858b1a270478123a078160701a] = true := by decide +kernel
def p0_26 : AtlasEntry := (16, e0 ++ [(5,13),(6,14),(6,15),(7,15)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 22 21 p0_26 [0xf52d4f8394a5314e92b972160a3c541ea2a8e2380a962a0f5154711c054ac05784a130ce52952f165037281d4a8dd00782a3e85a1cc5318476158631d0652c04755036a81d948dca4795035311ee2b8cc370b55540daa0765237291e540d4c47b8ae330dc2d44f1434b61a5d82adc1578ca32e42e198a121,0xc2532642c1478a83d4551c470162c541ea2a8e2380b1580aec51784a130cad5bc2548e1a4782a3a0481ec7314c611c46d18c66194c541d802ea92a7c1ca5298a7495cb90b061e2a0f5154711c052b1507a8aa388e0295602bc25098652952a788a91c348f0547c0b03d8e6298c2388ca318cc3298a83b005,0xf0140611c85218250910668e63050790a4310bd4e00d700695238691ad88f0547d8e6298c2388c6330ca4e22d71178a83f07294a749c2532642c1878a83d4551c47015ac541ea2a8e2380ad580adc51784a130cb163c5600db00715238691ab88f0547d8e6298c2388c6330ca5622db1178a83f07294a749,0xdc5066023c05018472148641084419ab031d098d84c78a839031e02b96063a131b098f1507206364b031d098d84c78a839031ad62c5808ec506e2836305e0280c2390a4304a1220cd24c5818e84c6c263c541c818f014cb031d098d84c78a839031aa5818e84c6c263c541c818d2a922c04762837141b182,0x5c1c0769c25094cd48c541f82e0e0344c92998a83f05c1c068992552c1586303b82b0c607a8c1b460ec0478123c06c19048160541145b41445231507e0b8380d1324aa582b0c607705618c0f518368c1d808f024780c8360b0240a8228b68a88245245808ec506e2833011e0280c2390a432084220cd58a0,0x14071144641006212444192b041b820f0047e0e0280c0390a4368c4348c22608c339608b7045e0c0fa1c2509ca52990401884c91a64ac016e00bc091ed2b4e0384a1330c62a4b56c85830dc1878283c8521807114462172f70c541f82e0e0299600bc541f82e0e029a291600bc541f82e0e029a0918a83f0,0x19cb001b800f0107b0ac3a0e0280c0200d1310902a08834960037001e020f6158741c05018040188481504419b498b001b800f0107b0ac3a0e0280c0200d2310902a088349d31ac03b001b800f0107b0ac3c8e8380a030080310902a088348b3160237011e0c0f0140711446410062124441927011e0c0f0,0xdc571986e16a5311d540daa069a03b291b948f2a07b8ae330dc2d49a23b041b820ea54782a3d8561cc5318072148631306924d16a68baa55b52aec156e0abc6519985a85a09e2c186e0c3c141e4290c0388a23108a2e4e0c3c141e4290c0388a23108a2e560037001e020f6158741c050180401884815044,0x88329a8aa350e2380a99a85828dc1478303e068160701407419051184401886611067351546a1c470153250ae4b9c2509867394a978b281b940dd0078303e85a1c0501b87615864100621d044194a5a5b2d2ec196e0cba065b032ea517828bca52982629946909311a988eaa06d5034d01d948dca479503,0x2aeb92e709426195ab78d4551a8711c0532c186e0c3c181d03c090380a03a0c8288c2200c433088329a8aa350e2380a59a45828dc1478303a078120701407419051184401886611067351546a1c47014b248ae4b9c25098653952a78d4551a8711c0552c186e0c3c181f0340b0380a03a0c8288c2200c433,0xd700740a36051e0c0f01407419051184401886611067351546a1c47015b2587055d725ce1284c32c58f1a8aa350e2380b25600e7006d803a061b030f060780a03a0c8288c2200c433088329a8aa350e2380b19b05600e7006d803a051b028f060780a03a0c8288c2200c433088339a8aa350e2380b193058,0xc9326b42a2c146e0a3ac4b1c0501847314c60942441a292b1a958e84c6c2639031e0350a64958d4ac742636131c818ea15492b1a958e84c6c2639031d4295490f407418283c8521885eb51546a1c47015c9c01d600d700740c36061e0c0f01407419051184401886611065351546a1c47015b3589c01d600,0x33082228d652248e1284c1380a0300842e4cc264d68545828dc1475896380a0308e6298c128488345256352b1d098d84c72063c06a15c92b1a958e84c6c2639031d42c9256352b1d098d84c72063a856b161e81282c006e003c141d2248c22b0ca3008433082228d65800dc0078283a4491c250982601085,0xeb2ace1284d13b4d60545812dc097404b6025d1244e328cd13d05800dc00783238191e2288e0280ca20890228d65802dc016a60bc191c0c8f11447094260922449ad2a8b045b822f02462c8bc07715c74952511ca529986316cda8b065b832e8196c0cbca52982641a26a0c141d2248c22b0ca380a030084,0xb051b828eb12c70140611cc53190441a4b051b828f02470123ac4b144611cc5318c6b35007608b7045e0a0c0d0740903a4a4384e5294c5330c4234c285450d2d869760ab7055c352f5956719466b06a3024701230355] = true := by decide +kernel
def p0_27 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,13),(8,14)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 22 11 p0_27 [0xa651a0d8d078a03e0581c8609b86414ca48a311b188e310760837041ba00cd0068623c091c0390a4318a8314c6238c41d820dc106e8033401a188f024700e4290c62a0c51385828dc1478283a0751c8601c451188551245e9c1478283a0751c8601c451188551245eac096e04bc145e2288e328cc5268b5,0xc711886618c45184b045d53d4b5390dc340c82b5700e023c111d03c0b0380c03a8aa320a02e09832880220d6553d4b5390dc340c8294a95403808f044740f02c0e0300ea2a8c8280b8260ca2008835954f52d4e4370d0320e5295301602b7015e0a0e09ca601c65198845972a341b1a0f1407c0b0390dc32,0xc191d03c0b0380d6388c4330c6228c25608f064740f02c0e0358e2310cc3188a308e08baa7a96a721b86819058b20270478323a078160701a] = true := by decide +kernel
def p0_28 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,13),(8,15)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 22 11 p0_28 [0xa649a0d4d078a03e0581c8609b86c14ca489311a988d310760837041ba00cd0068623c091c0390a4318b8314a6234c41d820dc106e8033401a188f024700e4290c62e0c513c5830dc1878283a0751c8601c451188551245c9c1878283a0751c8601c451188551245cac096e04bc145e2288e328cc5268b5,0x46b1886618c4d184b045f535495390d0370d82b5700e023c111f034090380c03a8aa320a02e09832880220d67535495390d0370d8294a95403808f0447c0d0240e0300ea2a8c8280b8260ca20088359d4d5254e4340dc360e5295301602b7015e0a0e094a601c6519884597a9341a9a0f1407c0b0390dc36,0xc191f034090380e2358c4330c6268c25608f0647c0d0240e0388d6310cc3189a308e08bea6a92a721a06e1b058b20270478323e068120701c] = true := by decide +kernel
def p0_29 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,13),(8,17),(17,2)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,14),(8,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 22 17 p0_29 [0xce3a07218062174a671b338e44c760637031d018d80c78283a0601885f299c6cce39131d818dc0c740636031e0a0e818062172f70ac41b620ec106e0833401da00d2c4785231e01c0390a4338c93620ec106e0833401da00d2c4785231e01c0390a4338c95680db407614b70a5e3c0e1e079ca72e8b5344,0xe2288e42a58a03d47114472152b405c138ca3394a54b45920dc90752a33001e0a8fa168611cc531d85618c74194b411d4c0da60765237291b260f2606ce23dc571886a182a981b4c0eca46e52364c1e4c0d9c47b8ae310d43042d140cb6065d82adc1578ca33154ce36671c898ec0c6e063a031b018f0506,0x8e2288e42c5680bb045c138ca32b56d093238191e0a8e81207b1847314c71134631186531407600baa4a9e0749ca5298a572e42c5878a03d4711447214ac501ea388a2390a55a02e09c65194a54a9a226470323c151f02c0f6308e6298e2228c6230ca6280ec017d4b53c0e9394a5314ae5c858a8f1407a8,0x8c52d538035c01a4c8e06463623c151f6308e6298e23188c329388b5c45e280f81d27294a7094c990b161e280f51c4511c856b1407a8e2288e42b5680b7045c138ca32c58d158036c01c4c8e06462e23c151f6308e6298e23188c329588b6c45e280f81d27294a7094c990b151e280f51c4511c858b1407a,0xc78a039131d018d80c790ae5898f14072263a031b018d92c4c78a039131d018d80c6b58b16803b041b820c4d1700e2288e4290c13148a3349316263c501c898e80c6c063c8532c4c78a039131d018d80c6a96263c501c898e80c6c0634aa48b401d820dc106268b8071144721486098a4519a398c145e228,0xc0e43e4c12998a03e0581c87c98255293140583b26280b07b061b830f050740f0390c1300ac228ba7287a46280f8160721f260954a4c50160ec98a02c1ec186e0c3c141d03c0e4304c02b08a2e9ea1c914916803b041b820cd00700e2288e4290c42188a335608370419a00e01c4511c8521884311466ac4,0xc501f02c0e42998a03e0581c87694d048b405e280f816072182533d22d0178a03e0581c86094ce48c501f02] = true := by decide +kernel
def p0_30 : AtlasEntry := (18, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,13),(8,17)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,14),(8,15),(17,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 22 18 p0_30 [0xc0c6e063a031b018f050622631431d0390c0310b95808dc0468983c0c1c060f9180501c45119040130441a49131d818dc0c740636031e0a0c44c740c0310bd4898ec0c6e063a031b018f05062263a0601885cbdc2c046e023c145c0390a4304e2288c5228c57008ec196e0cbc145e2288e328cc5268b5344,0x1927011e020f014071144401906211444192b041b820f0047a0e0280c0390a4310d2328c22208c339608b7045e020fa1c2509ca52900641884491a64ac016e00bc191e0394a5384a131081318a930612160237011e0a0e01c8521c45118862b62244c760637031d018d80c7828311318a18e81c8601885f2,0x40188541204419cb001b800f0107a0e4290e0280d130080310a82408834960037001e020f41c8521c05018040188541204419b498b001b800f0107a0e4290e0280d230080310a82408834a331a203b001b800f010748e8390a4380a030080310a824088348f3160237011e020f014071144401906211444,0x60e23c4701407314c631a4a4a5d832dc19740cb6065e0e2e0717c4b138ca3304b013823b041b820ea54782a3d8561cc5318072148631106929c16ce0baa55b52aec156e0abc651988608a005a2c046e023c141c0390a4388a23108a314e023c141c0390a4388a23108a31560037001e020f41c8521c05018,0x88a2390a9928752d4c138ca3394a54b45920dc9066003c041f42d0dc380a03b0ac200c8310e8220ca580adc057528bc145ef2bcc1394a538ca3314ca4485388d9c473803a981b4c0eca46e523c981ee2b8c4350c13388e700753036981d948dca479303dc571886a182a711b388ec146e0a39291e0c8e064,0x844194a0751c4511c852cd22c146e0a3c041d03c090380a03a0e2200c8208c42308833940ea388a2390a5924752d4c138ca3294a9534503a8e2288e42a960c37061e020f81a0581c0501d071100641046211844194a0751c4511c854cd42c146e0a3c041f0340b0380a03a0e2200c8208c42308833940ea3,0x51962c68a0751c4511c8592b00738036c01d030d81878083c0501d071100641046211844194a0751c4511c858cd82b00738036c01d028d81478083c0501d07110064104621184419ca0751c4511c858c982c117d4b5304e328cad5b4503a8e2288e429960c37061e020e81e0481c0501d071100641046211,0xc6cd639131d018d80c740aa5358d9ac72263a031b018e814aa485a03a0c145e2288c52d540ea388a2390ae4e00eb006b803a061b030f010780a03a0e2200c8208c42308832940ea388a2390ad9ac4e00eb006b803a051b028f010780a03a0e2200c8208c42308833940ea388a2390ad92c3822fa96a609c6,0x451a2a6b1b358e44c740636031e4340ae5358d9ac72263a031b018e8164a6b1b358e44c740636031d02b58b0b4094160037001e080fd174741846510062190411146b2c006e003c101fa2e8e1304a1200c42e499359d5160837041f42d0c0388a2390a4304c5228d15358d9ac72263a031b018f21a05329a,0x5e0a0c4d07c0b0390e9384e5294c4234ba7545032d819760ab7055c332f5956719466b0aa3064703231345e92a4e139ce328cd60545832dc19740cb6065f12c4e328cd12d06080fd17474184651c05010062190411146b3d17470982509c05010062172641326b3aa2c106e083e85a18071144721486098a,0xb041b820fa168601c4511c852188451a4b001b800f014788a2380a0208ca31888228d65802dc016860bc051e2288e1284c131891224d69545348d9a47608b7045e0c8f01c4709427294a6210a6315a6142a2c056e02b827294a71946621a28a0b051b828f06470323ec5b1c4611cc5318c6b35407608b704,0x0] = true := by decide +kernel
def p0_31 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,14)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 22 22 p0_31 [0x4a54a9c340469a03b011b808f1847e0b83c0c0320822a8ca20088359530b6985da02e09aa7294a970a701b380e70473323b241b920cc5468323c151c23b0ac3189c3282e12183b011b808f0507c0c0290e2288aa31092228c55808dc0478283e06014871144551884911462a419760ab7055e328cbd13c21,0x1364c5220d61d460a0f2182601885cb40469a03c611f82e0f0300c8388a2208aa32880220d654c2da617680b7185c1354b16386808d34078c23f05c1e060190711444115465100441aca985b4c2ed017630b826a95ab70d011a680ec046e023c611f82e0f0300c8208aa32880220d654c2da617680b826a9,0x11e020da1b0591c0601c45118440190621144419c7011e0a0ec1c0601647114464184401884511064ac046e023c141f0300e4290e2288ca31092315b1160a37051e0a0f2148601c4511884917b078a981b4c0ed00763037181c0350e4290c8208ca2008835953036981da00ec606e3034345c0350e4290c,0x41f22c8e0300e2288c8308803108a220ca5822dc1178283ea5a9c2609ca52990629006211244194b041b820f0047d0b4380a0390a4328c22208a35ab21600b7005e022f81605014470942629145ab642c046e023c141f0300e4290e2288ca31092230c53808f0507c0c0390a4388a2328c42488c31560237,0x53952a70a651a600ec046e023c651f83c0b0300c82088633880220d6580aea656d32b82619ce52a5c28c06c6039991c688ec906e4837151a2c8f054708ec2b0c6270d213848b2ec156e0ab5165f02c0e328cc50c45828dc1478283c85218071144621245e9c1478283c85218071144621245eac046e023c1,0x609ba441ac3a890c1e0a0f298062172a651a600f1947e0f02c0c0320e228882218ce20088359602ba995b4cadc65704c32c58e14ca34c01e328fc1e058180641c4511044319c401106b2c057532b6995d8cae098656adc299469803b011b808f1947e0f02c0c032082218ce20088359602ba995b4cae0986,0xc6c063c045d0388c52d5b11aa03b065b832f050704e5300e328cc422cb95188d8c473a038d01d818dc0c740636031e4c0d11a84516ca315b18ae34172183b011b808f261788a2354c51382c45808ea646d323b191b8c8d0c0700c2398a6320ca200883596023a991b4c8ec646e32343058982e01847314c,0xb0280a2384a1298c43148a30614160237011e0a0f8160601c8521c4511884918ad88a131b098ec0c6e063a031b018e81c4511145b284c6c2634d05d818dc0c740636031d0334b61b45808dc0478283e0581c6519c45118862ac106e083c0c1c060ea1ec5b180501c852188441146b284c6c263b031b818e8,0xe2a0e4182661925329205c2c046e023c141f02c0c0390a4388a231092314e023c141f02c0c0390a4388a23109231560237011e020f91647018071144611006418845110692c116e08bc041f52d4e1304e5294c5200c831089220d25820dc1078023e85a1c0501c85219461110451ad5a0b005b802f0117c0,0x83f25c9e270182649064398840995248f25c9e2589907519871154a48970a741b3a0e8d06c683c501c8330a653a0d9d0746836341e280e41826614cd48a741b3a0e8d06c683c501c8304cc324a65241385380d9c0746036301e2a0e41985329c06ce03a301b180f150720c1330a66a45380d9c0746036301,0x380c13248321cc4204ce9a8580adc0578283f25c9e270182649064398840995250f25c9e258990751987114c950a70826194cb015b80af0106e4f12c4c1380c920c873108935aa91602b7015e020fc9e258982701924190e62112695122c056e02bc141f92e4b1380c13248321cc4204ce9a4580adc05782,0x2719464190e621126951630507e4b92c4e0304c938ca320c873108133a6b18283f25c9e270182649c6519064398840995258f25c9e2589907519871164c58b708261954b015b80af0106e4f12c4c1380c920c873108935aaa1602b7015e020fc9e258982701924190e62112695142c056e02bc141f92e4b1,0xb1304e0324e328c8321cc4224d6ab06020fc9e25898270192719464190e621126951830507e4b92c4e0304c938ca320c873108133a6c18283f25c9e270182649c6519064398840995260f25c9e258990751987115cb60c70826195cc041b93c4b1304e0324e328c8321cc4224d6aac6020fc9e2589827019,0x60a0f218272980621748261964c041b93c4] = true := by decide +kernel
def p0_32 : AtlasEntry := (17, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,15)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_32 : verifyLeaf 22 22 p0_32 [0x4a54a9e23407a023b011b808f1447e0b8340c0320822a8ca20088359528b6945da02e09aa7294a978a701b380e70473323b281b940cc5468323c151c23b0ac3189c3282f12183b011b808f050740c0390e2288aa31092228c55808dc0478283a0601c871144551884911462a419760ab7055e328cb913821,0x1324c5220d61d460a0f2182601885ea3407a023c511f82e0d0300c8388a2208aa32880220d654a2da517680b7145c1354b163c4680f40478a23f05c1a060190711444115465100441aca945b4a2ed017628b826a95ab788d01e808ec046e023c511f82e0d0300c8208aa32880220d654a2da517680b826a9,0x11e020da1b049140601c45118440190621144419c7011e0c0ec1c0601647114464184401884511064ac046e023c141d0300e4290e2288ca31092315b1160c37061e0a0f2148601c45118849173070a941b4a0ed00762837141c0350e4290c8208ca2008835952836941da00ec506e2834345c0350e4290c,0x81f22c8e0300e2288c8308803108a220ca5822dc1178303ea5a9c2609ca52990629006213244194b041b820f0047d0b4380a0390a4328c22608a35ab21600b7005e022f81607114070942629145ab642c046e023c141d0300e4290e2288ca31092230c53808f050740c0390a4388a2328c42488c31560237,0x53952a784c01b328ec046e023c651f834090300c82088633880220d6580ae6656b32b82619ce52a5e24c06a6039a91a688ec906e4837151a348f054708ec2b0c6270d213c48d2ec156e0ab51a5d0240e328cc50c45830dc1878283c85218071144621245c9c1878283c85218071144621245cac046e023c1,0x609ba441ac3a890c1e0a0d29806217a4c01b328f1947e0d0240c0320e228882218ce20088359602b9995accadc65704c32c58f098036651e328fc1a048180641c4511044319c401106b2c057332b5995d8cae098656ade13006cca3b011b808f1947e0d0240c032082218ce20088359602b9995accae0986,0xc6c063c045d0288c52d5b11aa03b065b832f050704a5300e328cc422cbd4988d4c473a034d01d818dc0c740636031e540f11b84516c9315a98ad34172183b011b808f2a1788a2374c513c2c45808e6646b323b191b8c8d0c0700c2398a6320ca2008835960239991acc8ec646e32343058982e01847314c,0x90280a2384a1298c43149a30614160237011e0a0e8120601c8521c4511884918ad889131a898ec0c6e063a031b018e81c4511145b244c6a2634d05d818dc0c740636031d0334b61b45808dc0478283a0481c6519c45118862ac106e083c0c1c060ea1ac4b180501c8521884c1146b244c6a263b031b818e8,0xe2a0ec182661925329205e2c046e023c141d0240c0390a4388a231092314e023c141d0240c0390a4388a23109231560237011e020e91245018071144611006418845110692c116e08bc041d5254a1304e5294c5200c831089220d25820dc1078023a84a1c0501c85219461110451ad5a0b005b802f011740,0x3f25c9a270182649064398840995248f25c9a2489b07519871154a48978a741b3a0e4d06a683c501d8330a653a0d9d0726835341e280ec1826614cd48a741b3a0e4d06a683c501d8304cc324a652413c5380d9c0726035301e2a0ec1985329c06ce039301a980f150760c1330a66a45380d9c0726035301,0x380c13248321cc4204ce9a8580adc0578303f25c9a270182649064398840995250f25c9a2489b0751987114c950a78826194cb015b80af0106e4d1244c1280c920c873108935aa91602b7015e020fc9a248982501924190e62112695122c056e02bc181f92e491380c13248321cc4204ce9a4580adc05783,0x2719464190e621126951630607e4b9244e0304c938ca320c873108133a6b18303f25c9a270182649c6519064398840995258f25c9a2489b07519871164c58b788261954b015b80af0106e4d1244c1280c920c873108935aaa1602b7015e020fc9a248982501924190e62112695142c056e02bc181f92e491,0x91304a0324e328c8321cc4224d6ab06020fc9a24898250192719464190e621126951830607e4b9244e0304c938ca320c873108133a6c18303f25c9a270182649c6519064398840995260f25c9a2489b0751987115cb60c78826195cc041b934491304a0324e328c8321cc4224d6aac6020fc9a2489825019,0x60a0f2182529806217c8261964c041b9344] = true := by decide +kernel
def p0_33 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,10),(9,14)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_33 : verifyLeaf 22 14 p0_33 [0x3823c145f22c8c1394c8370d12a4cc200883451410b83d0609cc54a700760a37051d2380a03009039880320922e89a220d24e0af0506ccc0390c9374d02a0cd204893264a13803b051b828e91c050180481cc40190491744d11069270578283e6601c8649ba68150669024498b150b055e1284c130cad5b8,0xa03009039880320922e89a220d2560af0506ccc0390c9340dd2a0cd204893264a15803b051b828e91c050180481cc40190491744d110692b0578283e6601c8649a06e950669024498b1507055e1284c130cb16384e08c5c078123e459180711906e1a04119840110692960735035a81c4c0e9a07a8e22c9,0x51b828f060780a0300c22c0c8208803108833693160a37051e0a0f214860980651145ea9e3050790a4304e330081224b95608c6c078123e45918071190681b84119840110692960735035a81c4c0e9a07a8e22b95823c145f22c8c1394c8344dc2a4cc200883451410d83d0609cc54ab00760a37051d238,0xca2b170150c1398a940b2b60c37061e0a0f81a064180721b04815041188651186349420595b051b828f0507c0d0320c0390d8240a8208c43288c32a2a160a37051e0a0f21486c180621145ec1e2c146e0a3c181e0280c0308b032082318803108833960a37051e0a0fd1c050180611206410440188441a4b,0x8208c43288a32a2a160a37051e0a0f21486c180621944517a7051e0a0f21486c180621944517ac145c83c0d0388a2248902a081228c53094d037045f1280c12c99572d340ea144501c05749832a65a681d4388a0380ae8b06405340ec117c4a0304ae655cb4d03a85114070165258ca9969a0750e2280e02,0x712c4c1398aa5830dc1878283e0581a064180721b0481504118865114634942c146e0a3c141f02c0d0320c0390d8240a] = true := by decide +kernel
def p0_34 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,10),(9,15)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_34 : verifyLeaf 22 14 p0_34 [0x3823c145f22c8c1294c8370f12a4cc200883451408b83f0609cc54a700760a37051d2380a03009039880320922e89a220d24e0af0506ccc0290c9374f02a0cd204893264a13803b051b828e91c050180481cc40190491744d11069270578283e660148649ba78150669024498b150b055e1284c130cad5bc,0xa03009039880320922e89a220d2560af0506ccc0290c93c0dd2a0cd204893264a15803b051b828e91c050180481cc40190491744d110692b0578283e660148649e06e950669024498b1507055e1284c130cb163c4e08c5c078123e459180511906e1e04119840110692960735035a81a4c0e9a07a8e22c9,0x51b828f050780a0300c22c0c8208803108833693160c37061e0a0f214860980651145ca9c3050790a4304a330081224bd5608c6c078123e45918051190781b84119840110692960735035a81a4c0e9a07a8e22b95823c145f22c8c1294c83c4dc2a4cc200883451408d83f0609cc54ab00760a37051d238,0xca2b170150c1398a940b2b60c37061e0a0e81e0641806c1485815041188651186349420595b051b828f050740f0320c0360a42c0a8208c43288c32a2a160c37061e0a0f21486c180621145cc1c2c146e0a3c141e0280c0308b032082318803108833960a37051e0c0fd1c050180611206410440188441a4b,0x8208c43288a32a2a160c37061e0a0f21486c18062194451727061e0a0f21486c1806219445172c185c8340f0388a2248b02a081268c53094d037045f1280c12c9b572d340ea144501c05749836a65a681d4388a0380ae8b06405340ec117c4a0304ae6d5cb4d03a85114070165258da9969a0750e2280e02,0x51244c1398aa5830dc1878283a0481e0641806c148581504118865114634942c146e0a3c141d0240f0320c0360a42c0a] = true := by decide +kernel
def p0_35 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,10),(9,17)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,14),(9,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_35 : verifyLeaf 22 11 p0_35 [0x13160a37051e0a0ec18072148611046219464b642c146e0a3c181d2380a0300b039880320922108833960a37051e0a0fd1a470140601204019049108441a4b051b828f060748e0280c02c080320922108833693160a37051e0a0e01c852192611046511464ac186e0c3c141c0390a4324c2208ca228c5548,0x320ca21088334e023c141e0280c0240b030880320ca2108833560837041e008e81c050180481606219444104451a4b045b822f050784a1304912c4c5200c822484220cd5820dc1078023e0681c0501205819444104451a4c9cd52735c05017864953498b005b802f011680d8394a5310b23048129085306,0x46e0a3c141f02c0e4360c8300c4228bd83c7285828dc1478283b0601c8521844118865114649c1478283b0601c852184411886511464be178681cc64954b050a144ee0a14289f0517c0c828892240ac214b67a8582850a277050a144f828be071190491205210a5b3942c046e023c141e0280c0240b03088,0xc1300c42e9ee0d11e4b9398c92a560c37061e0a0f8160721b0641806219445174b011b808f0607c8b2380a0300902c0c830880328c4220d65830dc1878283e0581c86c1906018845173070f50b051b828f0507c0b0390d8320c0310ca228be5808dc0478283e4591c050180481606418440194621106b2c1,0x60a0f99807214864926409126306c078123f05c1e4601c4511906c1b866124401106b32205c078123f05c1e4601c4511906e1b066124401106b2e22c0c6e063c141a0b8c50c720f02c0e4360c0310ba5818dc0c782834171c83c0b0390] = true := by decide +kernel
def p0_36 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,10),(9,18)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,14),(9,15),(9,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_36 : verifyLeaf 22 11 p0_36 [0x13160c37061e0a0ec18072148611046219462b622c146e0a3c181d2380a03009039880320922108833960a37051e0a0fd1a470140601604019049108441a4b051b828f060748e0280c024080320922108833693160a37051e0a0e01c852192611046511464ac186e0c3c141c0390a4324c2208ca228c5544,0x320ca21088334e023c181e0280c0240b030880320ca2108833560837041e008e81c05018048160621944c104451a4b045b822f060784a1304912c4c5200c826484220cd5820dc1078023e0681c050120581944c104451a4c9cd52735c05015864953498b005b802f011760a0394a5330b2304812b085306,0x46e0a3c141d0240d8290c8300c4228bd83c7285830dc1878283b0601c8521844118865114629c1878283b0601c852184411886511462b6158681cc64954b050a184ee0a14309f061740c8288922c0ac214b67a8582850c277050a184f830ba071190491605210a5b3942c046e023c181e0280c0240b03088,0xc1300c42e9ee0d216499398c92a560c37061e0a0e81206c148641806219445174b011b808f06074892380a0300902c0c830880328c4220d65830dc1878283a0481b0521906018845173070f50b051b828f05074090360a4320c0310ca228be5808dc0478283a4491c050180481606418440194621106b2c1,0x60a0d99807214864926409126506c078123b04c164601c4511907c1b866124401106b32405c078123b04c164601c4511906e1f066124401106b2e42c0c6e063c141a0b8c50c720d0240d8290c0310ba5818dc0c782834171c834090290] = true := by decide +kernel
def p0_37 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,10)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,14),(9,15),(9,17),(9,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_37 : verifyLeaf 22 14 p0_37 [0x51145eac046e023c141d0380a0300902c0c830880328c4220d25822dc1178283a27094260922589906290044988441a4b042a280ee0854501e4e65c091e0280f22c8c02a0c8208cc2008833ab41600b7005e022ec1ca5294064124621484296ada0b051b828f050760e4290c8300c4228bd83c72841324a5,0x60e5294c828092330ac214b56d05830dc1878283b07214864180621145cc1c3d43050790a4304e330081224ba0d80f0247c0b03c8b2300e2320d03708233080220ce6380b80f0247c0b03c8b2300e2320dc3408233080220ce5b85828dc1478283b07214864180621944517a7051e0a0ec1c852190601886,0x19840110672de2c186e0c3c141d8390a4320c0310ca228b93830f050760e4290c8300c43288a2e560237011e0c0e81c05018048160641844019462110692c116e08bc181d1384a1304912c4c831480264c4220d258214940770429280f2732e048f0140791646015064104661004419d5a0b005b802f0117,0x82151407939970247a0a8280c0388a2320cc24880220cead05802dc017808bb0501907294a49188609025210a60c282c146e0a3c141d8320c0390a430882310ca325b222a18283c85218251980409125f06c078123a0481e45918051190781b841198401106731e05c078123a0481e459180511906e1e041,0x50c7c0b0360e4320c0310ba5818dc0c782834171f02c0d8390c1300c42e9ee0d1160a37051e0a0ec190601c8521844118865114649c1478283b06418072148611046219445192b011b808f050740e0280c0240b030880320ca21088349608b7045e0a0e89c25098248962629006411242110692c10a8a03b,0x330922008833ab41600b7005e022ec190501ca529246618240958429830a0b061b830f050760c8300e4290c2208c4328c56c492860a0f99807214864926409126306c078123f05c1e4601c4511906c1b866124401106732205c078123f05c1e4601c4511906e1b06612440110672e22c0c6e063c141a0b8c,0xa0d05c74090360a4304c0310ba7b83485830dc1878283b0641807214861104621944518a7061e0a0ec190601c852184411886511462ac046e023c181d0380a0300902c0c2200c832884220d25822dc1178303a270942609225898a401904c908441a4b0429280ee0852501e4e65c091e82a0a0300e2288c8,0x23e45918071144641b87310463124401106925857c4b130ce1284cb2b573093104c92a5828366601c85219249902449941b01e048ec1305918071144641f06e198491004419cc901701e048ec1305918071144641b87c198491004419cb90b031b818f050682e31431d0240d8320a4300c42e960637031e0,0x9072148609806217cb031b818f0506826390721486098062172f706989611f02c0c2380a0328e4200c424082228d65e08e6907c8b2300e2288c8370e6208c624880220d2254722c8c0388a2320c1208c5248cd5780ef047c8b2300e2288c8370e6208c624880220d24b0af8962619c25099658b262bc0778,0x883355823b901ad80f0647c8b2300e2288c8370cc24880220d23822f99a27194661962c989c11dc80d5c078323e45918071144641b86612440110692c117ccd138ca330cad5cc44c5818dc0c7828341318098e41b072148601885d2c0c6e063c141a098e41b072148601884117d070b031b818f05068263,0xc1c8b2300e2288c820892200883359314d03b045f12c4d1384a1304ae608af9164601c4511907190461924401106951639164601c451190411244011066ae62c0c6e0638031a018f050682630131c8360c0390a4310c65818dc0c700634031e0a0d04c720d8384c0390a4310c66c4722c8c1394a53209220,0xe4591807114464104491004419ca681b822f8962689c2509825930457c8b2300e2288c838c8230c922008834a8] = true := by decide +kernel
def p0_38 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,13)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_38 : verifyLeaf 22 15 p0_38 [0xf1288ac224b6582d03407705a0680f8323f45d1e07014468160501504415863185268b05a0580ee0b40b01f0647e8ba3c0e2380d02c0a02a088290c630a2d160237011e0a0f014060120711906a1004c1884419a7011e0a0f014060120711906a1004c1884419ab051b828f050790a43a8cc2a8bd7b8724,0x1ac711444d10c5b4942c096e04bc191f12c4d63c8e22888a218b68a85405828dc1478283c8521d460198621545e9c1478283c8521d460198621545eac047630371819808f014780a0300e4290c8210802508833960ab7055e4290ea38cbd0bc580adc0578283c85218260188409125cac096e04bc0a5f42d,0xc0a02a088290c630a2d160237011e0c0f014060120711906a1004c1884419a7011e0c0f014060120711906a1004c1884419ab061b830f050790a43a8cc2a8b973c7a460c8f8160681c4511ac69140541104518c6130647c0b0340e2288d6348a02a088228c6309701d4b5354e22a9604b7025e0c8f896279,0x60198621545cac047628371419808f014780a0300e4290c8210802508833960ab7055e4290ea38cb90b8580adc0578283c85218260188409125eac096e04bc0a5fc2f0d1388a4224b6582b0340770560680f8323d4551a070144481e0501504415863185268b0560580ee0ac0b01f0647a8aa340e2380903,0x220aa3265122a20a184a1304a560c8e8120781c4511a46b140541104d18c613064740903c0e2288d2358a02a088268c630970154953d4a22a9604b7025e0c8e8922791ac711444d10c5b4942c096e04bc191d1244d63c8e22888a218b68a85405830dc1878283c8521d460198621545c9c1878283c8521d4,0x186e0c3c141d4390a43a8a0308882a8c58c89285828dc1478283a8601c8521d4501844418855194b181b8c0cd04780a3a070140601c854100641084a110690a42c056e02bc141d4300e4290c93148831081224c55808dc0478283a0581c05018054100641a84c108441a4b051b828f050750e4290ea280c2,0x6069c03a8681c4511c05732026606b3034e01d4340e2288e02c9700d3188a22a560c37061e0a0ea18072148751406111062154632c506e2833411e028e81c050180721504019042128441a4288b015b80af050750c0390a4324c5220c42048932560237011e0c0e81607014060150401906a13042110692c,0xc4592dc2c046e023c111da3a8aa300c83108232880335f318283d06a1c8521445418050188611045f3131544c5594955985641a8681c4592de2c046e023c111da3a8aa300c83108232880335d31c003b041b820f916470140601c85218841158451186b2664783230e11f2348e2288d62a088318c14cc0d6,0x8dc0469e03ec5b1807314c64184651004419ca241be08f0107c8e2288c23e8ca200cc20888228d65448ec046e0234f058f82f294a601cc531824c9ba4419a698468c451153150b011b808f044768ea2a8c0320c4208ca200883398283d06a1c8521445418050188611045d3131544c55949559856c1a8681,0x8223d4551807314c64184651004419c0a8e46916471144451125aac046e023c141f0340e0280c0388c2200c832884220d65828dc1478283e25098072148501844411664c9a21a0730d02a8e2288e42b90d037045cc284c138ca32c58d10d03986815471144721648681d822e6142609c65195ab68a891d80,0x8c0398a6320c232880220ce5120df0478083e471144611f46510066104441146b2a24760237011a782c7c1794a5300e6298c1264dd220cd34c23462288a99285820dc107c0e0280c0388a2390a431092228d66344a8d12d808dc0478223d455180641846218c651004419c4a8395b500d2fa991d808dc047,0xa6320c232880220ce05472348b2388a2268892d560237011e0c0f81a070140601c46110064194421106b2c186e0c3c141f1384c0390a4280c22208b3162d08d03b868154711447215c4681b822ee1c2609c651962c684681dc340aa388a2390b22340ec11770e1304e328cad5b45448ec046e0234f01f62d,0x6110465100673a62664783230e11f22c8d2388a2358a02a088318c24cc8f06461c23e4591a4711446b1405411063184b80698c4511524454ac106e083e070140601c4511c852188491146b31a2546896c046e023c111ea2a8c0320c2310c632880220ce2541cada80697d4c8ec046e023c111ea2a8c0398,0xb011b808f0447a8aa300c83088232880220ce5808dc0478223d45518064184411004419d498b011b808f0447c4b13a8aa300c83088232880339f3160237011e088f8962751546019] = true := by decide +kernel
def p0_39 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,14),(9,19),(14,11)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_39 : verifyLeaf 22 8 p0_39 [0xe6b06b58385c1ea388aa4c08f9164609ca641a8489126218a4011068a282160720c1388b14e00e8146c0a3a0691c050180731006412455114441a49815b3300e4324d524088314c4204893264c13803a051b028e81a470140601cc4019049154451106926057ccc0390c935490220c531081224c58b062c,0xe160770c82a8e22c90b83d0711532508681c2c0e6190551c45921707a0e22a62a10b83c0741c4552160780c8350dc388b292842c0f01906a198711651509c11d2388a2248d534088314aa22881305814aa052b20aa380e22c9f020a184a1304c32b530231601f22c8c0388c835090208c431880220d254e,0x85c1e8388aa234] = true := by decide +kernel
def p0_40 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,14),(9,19)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(14,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_40 : verifyLeaf 22 16 p0_40 [0x706b38386c1ea388aa4c08f9164609ca641a8489126218a4011068a282160720c1388ad5600e8146c0a3a0691c050180731006412455114441a49815b3300e4324d524088314c4204893264b15803a051b028e81a470140601cc4019049154451106926057ccc0390c935490220c531081224c58ac5b0638,0x60770c82a8e22b90d83d0711532508681c2c0e6190551c45721b07a0e22a62a10d83c0741c4552160780c8350dc388ae92842c0f01906a1987115d150ac11d2388a2248d035488314aa22881305814aa052b20aa380e22b9f020a184a1304c32c530231601f22c8c0388c835090208c431880220d25560e6,0x6d262c046e023c051b82a8cc300d0320c2208c431880220d294c5808dc04780a33066154601a0641844118863100441a5198c25098271152a78aa81b540d340795030711f22c8ec320c4370b66280ec117c4b1320e1284c12b96d154a36a51e280fd1c4549a9478a03f471152278f7086c1e8388aa2340e1,0x1155150a4119a10ec8233421ec046e02340c1e048e0160641884118c40110674142c046e023c050180719c46094665916688e82c146e0a3c141e4290c1300bd5808dc04781238058190611046218c40110672c046e023c051ea3c4b1300d0320c2208c42008834960237011e048e01606418441188401106,0x80c03d0cc320c2200c4220d254a2c3c07c0d0388a23d4cd24088204e8314c15828dc14745230f01e4290c03a09a2f60f09326e160237011e0a0e81c050180711904110062110692c046e023c111ea2a8d0348e4388a2308823289022888359608b7045e0a0e89c2509827299040188441a2da0d071154d07,0x11b808f0107c0b0340e0300e230880240842208a3494f160237011e1284c0320c220881200cd43e0f314c7115487c1e6298e22aa2a148328261d906504c3d098d84c6c2e38581c838e415d050b051b828e8a461e03c852180741b44d17a7051d148c3c0790a4300e83689a2f552833c01e0a0e290740e02,0x52b015b80af060780a0304c930c833148134960a37051e0a0f31c852182601886310c5ed143d43050790a4304c031081224b95828dc1478283d072148601886310c5f30517c0e8340e2288cd240882048a314c22052b50e8298e22a9900814ad43a0a6388aa5c05828dc1478283d072148601884317b078b,0x2280ac218b67c04f80ec146e0a34f018f80e81807214875120441b06d1386526257602b7015a780c7c0740f7300e4290c922081270c52408a88285828dc1478283c85218260188409125f2c046e023c145d0344e1284c0320c2208c4200d6abc5808dc047828bc25098064184411884019d378c250982711,0xc64c4aec056e02b4f018f80e816e601c852192441024e192481250b015b80af050740c0390a432488314c42048931960a37051e0a0f01a072150601884517d38870145a10f8323c0641a46816071144501144316d288b025b812e81a471144491106291440982b0525610ee0a4ac21f064720d2358ec380a,0x15e0a0e818072148649106298840912652c146e0a3c141e03c0a8290c03108a2fa720e028ac21f064780c8348903c0e2288a0268862da321604b7025d0348e228892220c52288130560a4b421dc1496843e0c8e41a4761ac70144501584316cf809f01d830dc1869e031f01d0300e4290ea24088360da270,0x40e6390c03e0c6218be4c52ea5163e03a07b980721927a910629024498a4a1451150e4681a471144491106291440984b051b828f050744e4290c022cbe7c042c0dc11754c83ccb3304b264042c0ec11754c83ccb3304ae5c04c48ec046e0234f01d03d8b6300e6298c8308ca2008835890154e22a5602b70,0x601c8521824811041116654a22160720d3304b24340e160730c8388aea304340e160730d1320e2324ae5b064442c0e41a66095c8681c2c0e6190711654588681c2c0e61a2641c464964c58b88c454ac146e0a3c141f8398e4290c0310c6218be580adc05780a0304c9208c331481344be03b051b828c7c07,0x4c9208c331481344be03b051b828c7c07c0e6290c03e0c6218be4c52ea5163e03a05b980721927a91062902449924a1451250c141d0300e4290c9220c531081224c65828dc1478283a0731807214848110411886310c655622c146e0a3c141e6340c0390a424088208c43188632a71160a37051e0a0e81a2,0x208c43188631a72160c37061e0a0e81a2601c8521824811041116634642160720d3304b22340e160770c8388aea302340e160770d1320e2324ae5b064842c0e41a66095c4681c2c0ee190711654584681c2c0ee1a2641c464964c58b90c454ac146e0a3c141f8398e4290c0310c6218be580adc05780a030,0x31154b051b828f050798e4290c0310c6218be5828dc1478283e2731c8521806210c5f41e31153450c141d0300e4290c9220c531081224ca5830dc1878283a0731807214848110411886310c635642c186e0c3c141e6340c0390a424088] = true := by decide +kernel
def p0_41 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,15),(9,19),(15,11)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_41 : verifyLeaf 22 8 p0_41 [0xe6b06b58345c1ea388aa4c08f91646094a641a8589126218a4011068a281160760c1388b14e00e8146c0a3a0691c050180731006412455114441a49815b3300a4324d52c088314c4204893264c13803a051b028e81a470140601cc4019049154451106926057ccc0290c9354b0220c531081224c58b062c,0xd160770d82a8e22c88b83f0711532508681a2c0e61b0551c45911707e0e22a62a08b83c07c1c4551160780d8350dc388b292822c0f01b06a198711651509c11d2388a2248d53c088314ba26881305814aa052b60aa380e22c9d020a184a1304c32b530231601f22c8c0288c8350b0208c431880220d254e,0x45c1f8388aa234] = true := by decide +kernel
def p0_42 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,15),(9,19)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14),(15,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_42 : verifyLeaf 22 16 p0_42 [0x706b38346c1ea388aa4c08f91646094a641a8589126218a4011068a281160760c1388ad5600e8146c0a3a0691c050180731006412455114441a49815b3300a4324d52c088314c4204893264b15803a051b028e81a470140601cc4019049154451106926057ccc0290c9354b0220c531081224c58ac5b063c,0x60770d82a8e22b88d83f0711532508681a2c0e61b0551c45711b07e0e22a62a08d83c07c1c4551160780d8350dc388ae92822c0f01b06a1987115d150ac11d2388a2248f035488314ba26881305814aa052b60aa380e22b9d020a184a1304c32c530231601f22c8c0288c8350b0208c431880220d25560e6,0x6d262c046e023c051b82a8cc300f0320c2208c431880220d294c5808dc04780a33066154601e0641844118863100441a5198c25098271152a70a981b4c0e340793030711f22c8e4320cc350b66280ec117c4b1360e1284c12b96d154a36a51e280fd1c4549a9478a03f471152270e7846c1f8388aa2340d1,0x1155150a4119910ec8233221ec046e02340c1e048e0120641884118c40110674142c046e023c050180719c46094665916688e82c186e0c3c141e4290c1300b95808dc04781238048190611046218c40110672c046e023c051ea3c4b1300f0320c2208c42008834960237011e048e01206418441188401106,0x80c03d0cc320c2200c4220d254c2c3c0740f0388a23d4cd2c088204e8314c15830dc18745430f01e4290c03a09a2e60e09326f160237011e0c0e81c050180711904110062110692c046e023c111ea2a8d03c8e4388a2308823289022888359608b7045e0c0e89c2509827299040188441a2da0f071154f07,0x11b808f0107c0b0340a0300e230880240842208a3494e160237011e1284c0320c220881200cd23e0f314c7115447c1e6298e22aa2a148328261d906504c3c898d44c6c2e34581c838ec15d050b061b830e8a861e03c852180741b44d1727061d150c3c0790a4300e83689a2e553033c01e0c0e2a0740e02,0x52b015b80af050780a0304c930c833148134960c37061e0a0f31c852182601886310c5cd143943050790a4304c031081224bd5830dc1878283d072148601886310c5d3061740e83c0e2288cd2c0882049a314c22052b50f8298e22a9900814ad43e0a6388aa5c05830dc1878283d0721486018843173070b,0x280a4218b67404f80ec146e0a34f018f80f81807214875160441b06d1386526257602b7015a780c7c07c0f7300e4290c922081270c52408a88285830dc1878283c85218260188409125d2c046e023c185f0344e1284c0320c2208c4200d6ab85808dc047830bc25098064184411884019d370c250982711,0xc64c4aec056e02b4f018f80f816e601c852192441024e192481250b015b80af0507c0c0390a432488314c42048931960c37061e0a0f01a072150601884517538870145a10f8323c0641a46816071144501144316d288b025b812f81a471144491106293440982b0625610ee0c4ac21f064720d2358e4388e,0x15e0a0f818072148649106298840912652c186e0c3c141e03c0a8290c03108a2ea720e028ac21f064780c8348903c0e2288a0268862da321604b7025f0348e228892220c52688130560c4b421dc1896843e0c8e41a4721ac711c0501484316ce809f01d830dc1869e031f01f0300e4290ea2c088360da270,0x40e6390c03e0c6218ba4c52ea5163e03e07b980521927a910629024498a4a1451150e4781a471144491106293440984b061b830f050744e4290c022cba74022c0dc117d4d83ccb3304b264022c0ec117d4d83ccb3304ae5c04c48ec046e0234f01f03d8b6300e6298c8308ca20088358901d4e22a5602b70,0x601c8521825811041116654a21160760d3304b24340d160730d8388aea304340d160730f1360e2324ae5b064422c0ec1a66095c8681a2c0e61b0711654588681a2c0e61e26c1c464964c58b88c454ac186e0c3c141f8398e4290c0310c6218ba580adc05780a0304c9208c331481344be03b061b830c7c07,0x4c9208c331481344be03b061b830c7c07c0e6290c03e0c6218ba4c52ea5163e03e05b980521927a91062902449924a1451250c141f0300e4290c9220c531081224c65828dc1478283e0731807214858110411886310c655622c146e0a3c141e63c0c0390a42c088208c43188632a71160a37051e0a0f81a2,0x208c43188631a72160c37061e0a0f81a2601c8521825811041116634641160760d3304b22340d160770d8388aea302340d160770f1360e2324ae5b064822c0ec1a66095c4681a2c0ee1b0711654584681a2c0ee1e26c1c464964c58b90c454ac186e0c3c141f8398e4290c0310c6218ba580adc05780a030,0x31154b061b830f050798e4290c0310c6218ba5830dc1878283e2731c8521806210c5d41c31153450c141f0300e4290c9220c531081224ca5830dc1878283e0731807214858110411886310c635642c186e0c3c141e63c0c0390a42c088] = true := by decide +kernel
def p0_43 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,16),(9,17)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14),(9,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_43 : verifyLeaf 22 9 p0_43 [0xc0a5f42d0f9288c320cac204c2582d03407705a0680f8323f45d1e068160701445610c5b3e02c1681603b82d02c07c191fa2e8f0340b0388e0290862d9d0160237011e0a0c81c05018071100641a84c1084419a7011e0a0c81c05018071100641a84c1084419ab051b828f050790a43a8cc308822a8c9944,0xc5b3d42c096e04bc191f02c0d0358d2388a2228862d9ca14d160a37051e0a0e01c8521d46618441188551927051e0a0e01c8521d4661844118855192b411d8c0dc6066823c051e0280c0390a4200c821094220ce582adc15790a43a8e3308c9148580adc0578283807214864986419884091262ac096e04b,0x18323e0581a06b1a4711444510c5b30647c0b0340d6348e22888a218b65b4752d4d5388aa5812dc0978323e0581a06b1a4711444510] = true := by decide +kernel
def p0_44 : AtlasEntry := (19, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,16)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14),(9,15),(9,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_44 : verifyLeaf 22 16 p0_44 [0x5fc2f0d9388c320ca4204c2582b0340770560680f8323d4551a0481e0701445610c5b3e02c1581603b82b02c07c191ea2a8d0240f0388e0290862d9d0160237011e0c0c81c05018071100641a84c1084419a7011e0c0c81c05018071100641a84c1084419ab061b830f050790a43a8cc308822a8c58c8924,0x3d42c096e04bc191d0240f0348d6388a2268862d9ca14d160c37061e0a0e01c8521d466184411885518a7061e0a0e01c8521d466184411885518ab411d8a0dc5066823c051e0280c0390a4200c821094220ce582adc15790a43a8e3308c5144580adc0578283807214864986419884091264ac096e04bc0a,0x40128441a4178b015b80af050750e4290c1300c4204892e560237011e0a0e81c05018058150641a84013062110692c146e0a3c141d4390a43a8aa2f5ee1ca1aa0958323a0481e0691ac711444d10c5b3064740903c0d2358e22889a218b65b455254f5288aa5812dc0978323a0481e0691ac711444d10c5b,0x18855174b141b8a0cc04780a3a070140601c854190421004a1106905c2c056e02bc141d4390a4304c031081224bd5808dc0478303a07014060160541906a1004c188441a4b061b830f050750e4290ea2a8b973c7a85828dc1478283a87214875180621545f2c606e3033011e028e81c0501807215064108,0xe0aba270140539c65099a6a1166b0aa2c046e023c111da300ea2a8c83108232888336331c803b041b820f0140601c4511c85215862124451186b2664783230e11f2348d6388a2218b54cc0d66069c83a06a1c4511c85731a26606b3034e41d0350e2288e42c96d113188a22a560c37061e0a0ea1c8521d46,0x5a1584316cf80c58b70c451152e50b011b808f044768c03a8aa320c4208ca2008833960237011e020f81607014060168511006a120441286b2c156e0aba270140539c65099a6a1166b0aa2c046e023c111da300ea2a8c8310823288833653160237011e020f81607014060168511006a120441286b2c156,0x60a81455c03b028ab8075701f23b0e0360d42d0ac218b67c05b06384e08f91a471144591aa6813062954451026110295906a154701c4593e02a1c2509826195aa0515b00ec0a2b601d6c0780f2348e2350d82d0862d8b6039c11f2348e2288d0260c52a88a204c15028ad80760515b00eb603e4761c06a1b,0x31088358896ad808dc0468183c091ee300b0320c4208c62008834875160a37051e0a0ea1c852182601165ebdc2b047c8d2388a22c8d035498314aa22881308814ac8350aa380e22b9f0150e1284c130cb15028ab80760515700eae03c0791a4711b06a1684316c5701d608f91a471144681306295445102,0xc52288130960a37051e0a0f89c8521804597cf808681b822ea9907996660964c808681d822ea990799666095cb80a891d808dc0469e03a07b16c601cc531906119440110671203050750e4290c1300c4204892e560a37051e0a0ea1c85214c601886310c5f51c2c046e023c141f0340e0280c02a0c82088,0xe80b60c789c11f2348e2288b2354f0260c52e89a204c22052b60d42a8e0388b274054384a1304c32b540a2b601d81456c03ad80f01e4691446e1b05e10c5b16c073823e4691c4511e04c18a5d13440982a0515b00ec0a2b601d6c07c8e4380dc360bc290862d9d018b16f188a22a5ea140f2348e2288b226,0xc40110690ea2c186e0c3c141d4390a4304c022cb973c5608f91a471144591e06a930629744d1026110295b06a154701c4573a02a1c25098261962a0515700ec0a2ae01d5c0780f2348a2360dc2f0862d8ae03ac11f2348e2288f0260c52e89a204c15028ab80760515700eae03e4721c06c1b85e1484316c,0x45f5360f32ccc12c99008d03b045f5360f32ccc12b97015123b011b808d3c07c0f62d8c0398a6320c232880220ce24060a0ea1c85218260188409125eac186e0c3c141d4390a4298c0310c6218baa3c5808dc0478303e0681c0501805419041100621106b112d5b011b808d03078123dc60120641884118,0x8c6309c4b13ccb3288a42c9901eb1382327018b80e0647c8b2348e2288d62808a318c2712c4f32cce2290b264072c5b45062d831763237191e062f9164691c45118c50102612c0c6e063c6519d65596c580368c4511524454b81e4691c4511644c18a4d102612c186e0c3c141f1390a43008b2e9d008d037,0x10c5b30647c8b2348e2288862da2d0e08be2589a87094260964ac119580c6c070323e4591a4711446b1404d18c61389627996651148572e03d82b04656031b01c0c8f9164691c4511ac5011463184e2589e6599c45215cb80e60c68b045f12c4d4384a1304ae4e08c9c062e038191f22c8d2388a2358a026,0x60c8f9164691c451] = true := by decide +kernel
def p0_45 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,17),(9,19),(10,13)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14),(9,15),(9,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_45 : verifyLeaf 22 11 p0_45 [0x511ac761405c1305618c612c056e02bc141f035ca4304c03109c224b9582d03407705a0680fec12e0c8e91c0511a0581405c1305618c613dc2c146e0a3c141d1284c0390a02e09822cc99345480df006c4a3c051d0380a0300f8320823388022888349312bb015b80ac7c0790a4304e7300dc224b9234728,0x7a85828dc1478283b07214875180621545f2c156e0abc26498a539d45f05e2c056e02bc141e4290c1300c4204892e560a37051e0a0ec1c8521d4601885510c5f4dc2c0516843b80a2d087c191e0348e2288d02c0a02e098228c6309ee1604b7025d2248e22888a224b558292b08770525610f8323a0691c0,0x1c0511d86b1405c1305618c612c056e02bc141f035ca4304c03109c224bd582b0340770560680fe412e0c8e91c051120781405c1305618c6139e2c146e0a3c141d1284c0290a02e09822cc99345480df006c4a3c051d0380a0300f8320823388022888349312bb015b80ac7c0790a4304a7300dc224bd234,0x1388a95830dc1878283b07214875180621545d2c156e0abc26498a539d45d05c2c056e02bc141e4290c1300c4204892f560c37061e0a0ec1c8521d4601885510c5d4de2c0515843b80a2b087c191e0348e2288903c0a02e098268c6309cf1604b7025d2248e22888a224b558292d08770525a10f8323e069,0xb3264d10b03a066154711447215c8581b822e6142609c651962c688581d0330aa388a2390b242c0ec11730a1304e328cad5b44c48ec046e0234f01f62d8c0398a6320c232880220d23e08d89078083a471144611f46510066104441146b2624760237011a782c7c1794a5300e6298c1224dd220d13502346,0xe083a070140601c4511c852188491146b31a2546896c046e023c111ea2a8c0320c2310c632880220d22541cada806a7ccc8ec046e023c111ea2a8c0398a6320c232880220d20547234892388a2228892d560237011e0a0f81a070140601446110064194421106b2c146e0a3c141d1284c0390a4280c22608,0x2c106] = true := by decide +kernel
def p0_46 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,17),(9,19)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14),(9,15),(9,16),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_46 : verifyLeaf 22 15 p0_46 [0x8681c8330aa388ae42c0e61426098658a5b058503c828ab807ab01ab80dc1478283c8521806219c4717c8581c340e4198551827115ab60c708581c340e4198551c4592160730a1304c32b52b82c281e41456c03d380d6c0760a3c141e4290c0310ce238be42c0e1a0720cc2a8c1388b162c5b861388a9728,0x310c6218be5808dc04784a1300c820cc2310803349e03b051b828c3c0740e6390c03a0c6218be5452ea6161e03a07b980721927a930629024498a499370a51968ac58581c340f41906615c8581c340f4190661826495c8581c340f4190661cc64965158c58b051b828f050744e4290c13008b2f5ee10b03,0x661c459556216070d03a26419871192593162e23050790a4304c031081224b95828dc1478283f0731c8521806218c4317cb011b808e89c2509806418462102401a2a31961606a2e38681c838e41985721606a2e38681c838e61825921606a2e38681c838e618256b1612851c2c146e0a3c141e8398e4290c,0x432498314c42048931960a37051e0a0e81cc601c8521204c1046218c43195488b051b828f050740e6300e42909026082310c6218ca9c45828dc1478283a07898072148609204c104459952888681c834cc12c90b038681c8330e22baac10b038681d1320cc388c92b96c19110d03906998257216070d0390,0x4572160730a1304c32c52d82c281e41455c03d580d5c06e0c3c141e4290c0310ce238ba42c0d1a0760cc2a8c1388ad5b063c42c0d1a0760cc2a8e22c90b0398509826195a95c16140f20a2b601e9c06b603b061e0a0f2148601886711c5d216068d03b066154609c458b162de309c454bd43050740c0390a,0x46e023c25098064106611884019a4f01d830dc1861e03a0731c8601d06310c5d2a297530b0f01f03dcc0290c93d49831481224c524c9bc528cb4522c2c0d1a07e0d8330ae42c0d1a07e0d8330c1324ae42c0d1a07e0d8330e6324b28ac62c5830dc1878283a2721486098045972e788581a340ec198551c,0x34681f1360cc388c92c98b17118283c85218260188409125eac186e0c3c141f8398e4290c0310c6218ba5808dc04744e1284c0320c231081200d1518cb0b035171a340e41c760cc2b90b035171a340e41c730c12c90b035171a340e41c730c12b58b09428f160c37061e0a0f41cc72148601886310c5d2c,0x24498cb051b828f0507c0e6300e4290b026082310c6218caa445828dc1478283e0731807214858130411886310c654e22c146e0a3c141f03c4c0390a4304b02608222cca9442340ec1a6609648581a340ec1987115d5608581a340f89b0661c46495cb60c884681d834cc12b90b034681d8330e22caab10b,0xc8310c2208c62008833960237011e048f51b0601c2509906218441100441a4b011b808f0247e0c0320c4308822008833693160a0c0c1dc1418183c0a2b8283c4681e0541806218441174f98b0506050ee0a0c0a1e0515c141e2340f02a0c0310c2208be74c944622a64a18283e0601c8521924c18a6210,0x45c0384a1320c430882220ce9c85830dc1878283807214864984411884091262ac046e023c185c0384a1320c430882220d25828dc1478283cc601c852192611046218c43193488b011b808f0617e0f1300e1284c8310c22088833960a37051e0a0f31807214864984411886310c64ce22c046e023c091f83,0x1b098e61c45739831a21606c263e2589986195ca16142b0ec2c28561e1606c2639851164f58a16142b0ec2c28561e1606c2639871164e58b68468b055b82af91646498a4916c168c45494ac146e0a3c141c0390a4324c2208c42048932960237011e0a2ec1a2601c2509906218441110695242c046e023c1,0x290a0308c43298a037045f12c4cc284c139ca72c85224d18d1c8b234892388a2228b65828c5c07c4b1344a1300e4290a0308c43298a03b045f12c4cc284c139ca72b85224d16d10b0be45919a491c45116c8581b098f89626618659285850ac3b0b0a15878581b098e6144573d8285850ac3b0b0a1587858,0x722c8d2248e22888a2d9c8b234892388a2228b63828c6c07c4b1344a1300e4] = true := by decide +kernel
def p0_47 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,18),(9,19),(10,13)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14),(9,15),(9,16),(9,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_47 : verifyLeaf 22 11 p0_47 [0x701ac721405c1305218c612c056e02bc141d035ce4304c03109c224b9582d02c07705a0580fec32e0c8e91c4701a0581405c1305218c613dc2c186e0c3c141d1384c0390a02e09822cc58b45480df006c4a3c051d0380a0300f8320823388022888349312bb015b80ac7c0790a4304e7300dc224b9234728,0x7a85828dc1478283b07214875180621545f2c156e0abc26c94e629d45f05e2c056e02bc141e4290c1300c4204892e560a37051e0a0ec1c8521d4601885510c5f4dc2c0516843b80a2d087c191e0348e2288d02c0a02e098228c6309ee1604b7025d2248e22889a224b558312b08770625610f8323a0691c4,0x1c4701c86b1405c1305218c612c056e02bc141d035ce4304c03109c224bd582b02c0770560580fe432e0c8e91c470120781405c1305218c6139e2c186e0c3c141d1384c0290a02e09822cc58b45480df006c4a3c051d0380a0300f8320823388022888349312bb015b80ac7c0790a4304a7300dc224bd234,0x1388a95830dc1878283b07214875180621545d2c156e0abc26c94e629d45d05c2c056e02bc141e4290c1300c4204892f560c37061e0a0ec1c8521d4601885510c5d4de2c0515843b80a2b087c191e0348e2288903c0a02e098268c6309cf1604b7025d2248e22889a224b558312d08770625a10f8323e069,0xb3162d08b03a06e154711447215c4581b822ee1c2609c651962c684581d0370aa388a2390b222c0ec11770e1304e328cad5b44c48ec046e0234f01f62d8c0398a6320c232880220d23e08d89078083a471144611f46510066104441146b2624760237011a782c7c1794a5300e6298c1224dd220d13502342,0xe083a070140601c4511c852188491146b31a2546896c046e023c111ea2a8c0320c2310c632880220d22541cada806a7ccc8ec046e023c111ea2a8c0398a6320c232880220d20547234892388a2268892d560237011e0c0f81a070140601446110064194421106b2c186e0c3c141d1384c0390a4280c22608,0x2c106] = true := by decide +kernel
def p0_48 : AtlasEntry := (20, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,18),(9,19)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14),(9,15),(9,16),(9,17),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_48 : verifyLeaf 22 15 p0_48 [0x8681c8370aa388ae22c0ee1c26098658a5b068503c828ab807ab01ab80dc1478283c8521806219c4717c4581c340e41b8551827115ab60c704581c340e41b8551c4591160770e1304c32b52b834281e41456c03d380d6c0760a3c141e4290c0310ce238be22c0e1a0720dc2a8c1388b162c5b821388a9728,0x310c6218be5808dc04784a1300c820cc2310803349e03b051b828c3c07c0e6290c03a0c6218be5452ea6161e03a05b980721927a9306290244992499370a53968ac54581c340f41906e15c4581c340f41906e1826495c4581c340f41906e1cc64965258c58b051b828f050744e4290c13008b2f5ee08b03,0x6e1c459556116070d03a2641b871192593162e43050790a4304c031081224b95828dc1478283f0731c8521806218c4317cb011b808e89c2509806418462102401a2a339545c68b038681c838e41b857145c68b038681c838ee18259145c68b038681c838ee18256b1612851c2c146e0a3c141e8398e4290c,0x432498314c42048932960c37061e0a0e81cc601c8521204c1046218c4318d490b061b830f050740e6300e42909026082310c6218c69c85830dc1878283a07898072148609204c1044598d1908681c834cc12c88b038681c8370e22baac08b038681d1320dc388c92b96c19210d03906998257116070d0390,0x4571160770e1304c32c52d834281e41455c03d580d5c06e0c3c141e4290c0310ce238ba22c0d1a0760dc2a8c1388ad5b063c22c0d1a0760dc2a8e22c88b03b8709826195a95c1a140f20a2b601e9c06b603b061e0a0f2148601886711c5d116068d03b06e154609c458b162de109c454bd43050740c0390a,0x46e023c25098064106611884019a4f01d830dc1861e03e073148601d06310c5d2a297530b0f01f02dcc0290c93d49831481224c924c9bc529cb4522a2c0d1a07e0d8370ae22c0d1a07e0d8370c1324ae22c0d1a07e0d8370e6324b292c62c5830dc1878283a2721486098045972e784581a340ec1b8551c,0x34681f1360dc388c92c98b17218283c85218260188409125eac186e0c3c141f8398e4290c0310c6218ba5808dc04744e1284c0320c231081200d1519caa2e34581a340e41c760dc2b8a2e34581a340e41c770c12c8a2e34581a340e41c770c12b58b09428f160c37061e0a0f41cc72148601886310c5d2c,0x244994b061b830f0507c0e6300e4290b026082310c6218c6a485830dc1878283e0731807214858130411886310c634e42c186e0c3c141f03c4c0390a4304b02608222cc68c82340ec1a6609644581a340ec1b87115d5604581a340f89b06e1c46495cb60c904681d834cc12b88b034681d8370e22caab08b,0xc8310c2208c62008833960237011e048f51f0601c2509906218441100441a4b011b808f024760c0320c4308822008833693160a0c0c1dc1418183c0a2b8283c4681e0541806218441174f98b0506050ee0a0c0a1e0515c141e2340f02a0c0310c2208be74c944622a62a18283e0601c8521924c18a6210,0xc4c0384a1320c430882220ce9c85830dc1878283807214864984411884091262ac046e023c185f8344c0384a1320c430882220d25828dc1478283cc601c852192611046218c43193488b011b808f061700e1284c8310c22088833960a37051e0a0f31807214864984411886310c64ce22c046e023c091d83,0x1a2c0ee1c45739831a284c68b03e2589b86195ca1a142b0ec3428561e84c68b03b851164f58a1a142b0ec3428561e84c68b03b871164e58b68468b055b82af91646c9246296c168c45494ac146e0a3c141c0390a4324c2208c42048932960237011e0a2e01c2509906218441110695242c046e023c145d83,0x290a0308c43198a037045f12c4dc384c139ca72c85122d18d1c8b234892388a2268b65830c5c07c4b1344e1300e4290a0308c43198a03b045f12c4dc384c139ca72b85122d16d08b0be4591ba491c45116ca131a2c0f89626e18659286850ac3b0d0a1587a131a2c0ee144573d8286850ac3b0d0a1587a13,0x722c8d2248e22889a2d9c8b234892388a2268b63830c6c07c4b1344e1300e4] = true := by decide +kernel
def p0_49 : AtlasEntry := (21, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,19),(9,20),(10,13)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_49 : verifyLeaf 22 8 p0_49 [0xac71144501344316d260ac11b812e064780d2248d6388a22808a218b68b060c8e9124711446b1e4501704c11463182c808a81d822f01a2489a06415c9c11d812e064780d2248d6388a22809a218b692c4e08ec0970323c0691246b1c4511404510c5b456306474892388a2358f2280b82608a318c15c0728,0x58a02e098268c63059009503b045e034491340d82b93823b025c0c8f01a4491ac71144501344316d2589c11d812e064780d2248d6388a22808a218b68ac60c8e912471144791ac501704c13463182b80f50c191d2248e2288d63c8a02e098228c630915037045e034491340c82c958237025c0c8f01a4491,0x708f91a4491c4511ac501704c18c612664783230e11f234892388a2358a02e098318c25c035461284c12a58323a4491c4511e46b1405c1304d18c6112a06e08bc068922681b0592b046e04b8191e034892358e2288a0268862da4c158237025c0c8f01a4491ac71144501144316d160c191d2248e2288f23,0x5808dc0478223d4551806418441194401106b2c046e023c111ea2a8c0320c220880220d69d45808dc0478223a2489d4551806418441194401acfa8b011b808f044744913a8aa300c83088232880359d513323c1918] = true := by decide +kernel
def p0_50 : AtlasEntry := (21, e0 ++ [(5,13),(6,14),(6,15),(7,16),(8,17),(8,18),(9,19),(9,20)], x0 ++ [(5,6),(6,8),(7,8),(7,13),(7,14),(7,15),(8,13),(8,14),(8,15),(9,10),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_50 : verifyLeaf 22 13 p0_50 [0x532554c96ac06ae03c141a4300b0310ce238be92c7136ba892aa24b56035701e0a0f2180481886711c5f4562d831c2892270942609865721a0720ea2a8c1388b27136ba992aa64b4e035b01e0a0d2180581886711c5f498389b5d44955125a701ad80f050790c0240c43388e2fa2c18b16e184a1304a9728,0x141e6244e4290c0310862fa0f28e160a37051e0a0f31c8521806218c4317cb051b828f050798d1390a4300c4218be83c9b85828dc1478283a2489c8521826017caa81b540d340795030711ec34892360dc2d98a03b045c834491384a1304ae5b413c7b851244e1284c130cb24340e41d4551827115ce26d7,0x826195c4681d83a8aa304e22c9c4daea64aa992d380d6c07828348601606219c47175260e26d75125544969c06b603c141e430090310ce238ba8b062c5bc61284c12a5ea18283c85218260188409125d2c146e0a3c141e6298e4290c0310c6218beab85828dc1478283cc72148601886310c5f2c146e0a3c,0x7061e0a0e892272148609805d2a606d3038d01e4c0c1c4790d2248d8350b66280ec11760d1244e1284c12b96d04e1cf14491384a1304c32c88d03b075154609c457389b5d4c955325ab01ab80f050690c02c0c43388e2ea4b1c4daea24aa892d580d5c078283c8601206219c47175158b60c78a2489c2509,0x91d2248d63c8e22888a218b55b48a882860a0f214860980621024497cb061b830f050798a6390a4300c4318862eaaf160c37061e0a0f31c8521806218c43174b061b830f05079891390a4300c4218ba838a3c5830dc1878283cc72148601886310c5d2c186e0c3c141e6344e4290c0310862ea0e26f160c3,0x580c6c070323c069124711446b1404d18c613d82b046e04b2b018d80e064780d2248e2288d62808a318c273060c8e91246b1e4711444510c5ab1a22a07608bc8689226a1985727047604b27018b80e064780d2248e2288d62809a318c27ac4e08ec0964e031701c0c8f01a4491c4511ac5011463184e58c1,0x64748923c8d6388a2268862d58d09503b045e434491350dc2b93823b0259380c5c070323c069124711446b1404d18c613d627047604b27018b80e064780d2248e2288d62808a318c272c60c8e9124791ac711444d10c5aada494306474892358f2388a2228862d915037045e434491350cc2c9582370259,0x52164c80e58b68a0c5b062ec646e323c0c5f234892388a2318a0204c25032d819744cb6265d818dc0c6d8b006d0a58323a4491e46b1c4511344316c4a81b822f21a2489a86e164ac11b812cac0636038191e034892388a2358a0268c6309ec1582370259580c6c070323c069124711446b1404518c613983,0x2809a318c251244f32cca2290ae5c07b05608cac0636038191f234892388a2358a0228c630944913ccb3388a42b9701cc18d1608ba868922709426095c9c119380c5c070323e469124711446b1404d18c61289227996651148593203d6270464e031701c0c8f91a4491c4511ac5011463184a2489e6599c4,0x61c45739831a21a06c26398689226195c916142b0ea2c28561e1a06c2639851164f58916142b0ea2c28561e1a06c2639871164e58b68468b055b82ae49a44919a5916c16853150c191f234892388a2218b660c8f91a4491c45110c5b45a1c11750d1244e1284c12c958232b018d80e0647c8d2248e2288d6,0x8c43298a037045cc34491284c139ca72c85224d18d1c8d2248b2388a2228b65828c5c07c4d1244a1300e4290a0308c43298a03b045cc34491284c139ca72b85224d16d10d0b9a69124591c45116c8681b098e61a24898659245850ac3a8b0a15878681b098e6144573d8245850ac3a8b0a15878681b098e,0x9ec123428561d46850ac3d098d1a0770e22b9cc18d142634681dc3449130cae48d0a158751a142b0f42634681dc288b27ac48d0a158751a142b0f42634681dc388b272c5b4234582adc15764d2248b2334b60b42992872348922c8e22888a2d9c8d2248b2388a2228b63828c6c07c4d1244a1300e4290a03,0xb1c1863603e2689227098072148501846218cc501b822ee1a2489c2609ce53964289168c68e469124591c4511345b2c1862e03e2689227098072148501846218cc501d822ee1a2489c2609ce5395c289168b684685dd348922c8e2288b65098d1a0770d1244c32c923428561d46850ac3d098d1a0770a22b,0x15391a449164711444d16ce469124591c4511345] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31,p0_32,p0_33,p0_34,p0_35,p0_36,p0_37,p0_38,p0_39,p0_40,p0_41,p0_42,p0_43,p0_44,p0_45,p0_46,p0_47,p0_48,p0_49,p0_50]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 26 r0 [0xee48a48424220de803fb9007b0ee288421cde8037b903500e86b0cee40f3818c2fbd038e05b0aeb6814d4d027a5a04b23408e368cc531424c50b4e04307e180420ede801bb9020e0c8c83305f0480ade9013b920236a403ea48825081b720512740bb4e01341c194181501e02da807403a0e0c803418314,0xcb18ed504a4a30c5fb5412c920bb16ed504b1482cc57c524120ab14eb78c25098252bd20a313eb70c25098252b9209b6a412e24e49047c5208b7a41] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ e0, e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x0, e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end W3NCCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro V G _ _ hmin hcyc hpat
  by_contra hlt
  have hn22 : Fintype.card V ≤ 22 := by omega
  have hno := W3NonCubicGlue.ring_of_walk_no4816 hcyc
  let ctx : W3NonCubicFast.Context G := ⟨fun v => hmin.trans (G.minDegree_le_degree v), hno⟩
  exact W3NCCert.ref0 ctx hn22 hpat
