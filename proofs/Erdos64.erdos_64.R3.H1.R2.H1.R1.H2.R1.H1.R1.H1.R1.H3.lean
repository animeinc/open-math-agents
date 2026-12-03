import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H1.R1.H3`

Closes all non-cubic minimum-degree >= 3 graphs up to `N = 22` (`23 <= |V|`) avoiding `C4, C8, C16`
using pure-Nat chunked 960-bit certificate streams (267 words across 29 leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,6),(3,7),(3,8),(4,9),(4,10),(7,9)]
def x0 : List (Nat × Nat) := [(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(5,7),(5,8),(5,9),(5,10),(6,7),(6,8),(6,9),(6,10)]
def r0 : AtlasEntry := (11, e0, x0)
def p0_0 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,8),(8,10),(9,13),(10,14),(6,11)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 22 14 p0_0 [0xdb4169a0bf27896274992689b24896c4689711ad88c5c47a0a8338fa328d23a8da22884334b6231711e82a0ce3e8ca348ea3688a210cd42e2d1b179ca73d4ed314dd3045012e035b018b80f81f064160741b04410c5e96c062e03e07c190581d06c1104317a9701ad80c5c07e0c83a0d8220b162c743b099,0x70781c06814048130621085b390a56429658061a23f05c1e0701a05019848130621085d1da390a5642961307e0b83c0e0340a0240982a8c4210ba2345600e70078283f05c1c078120681606214860a70078283f05c1c078120681606214860ab406da03b401d500cd007e0b83c0e028090260c4210b65682,0xa2fe9ea5a9e26899a589524896c4689711ad88c5c47a0a8348fa328ce3a8da2288c334b6231711e82a0d23e8ca338ea3688a230cd42e2d1b179ca73d4ed314dd3043012e035b018b80f81f0641d06c110431625b018b80f81f0641d06c110431629701ad80c5c07e0c83a0d8220bd7ac7214ac852d500fc1,0x81f0701d0501204c1884216ce529594a596018688f81607c1c074140661204c18842174768e529594a584c1f02c0f8380e828090260aa310842e88d158039c01e020fc170701e0481a058188521829c01e020fc170701e0481a05818852182ac01b600ed4075403e0581f0701d0501204c1884216cad45b6,0x345328d994758039c01e020ec1c07812068160611885218a6651d600e70078083b0701e0481a0581846214862ab00738033011e2c0fc1e0481a0581886a11860a70066023c581f83c090340b0310d4230c14b80d6c062e03f0641d06c1105ebd805825c06b6031701f8320e8360882b5ca52b294b5403e05,0xb8004163e5c46b6231711ee3c8b2348fa328ea3688a31942cb92a5e2c0f294a739a86082025c06b6031701f03e0c83a0d82208a2f4b6031701f03e0c83a0d82208a2f50b8b46c5f53b4c5374b17904ae412f304acc12d600ea8066a03a0701d050120621085b2ac16d60b4b05e92a4f1344c92c4b9244b62,0x73803c141d8380f0240d02c0c2310ca290c54e00f050760e03c090340b0308c4328a43152e035b018b80fc190741b044162f609711ad88c5c47b8ae3c8b2348e03e8ca3a8da228c65808eb00738033011e2c0fc1707812068160621a860ab00738033011e2c0fc1707812068160621a8609e65c00163cc,0x40b0308c4328a43492e035b018b80f81f0641d06c1105eaa1340603b42680c07e60959825aa01ba00cd007c0d0380a0260c4210b64e82d3417a4a93e4b9344c92c499244b62345388d9c473a03ac01ce00cd0079303e0481a05819c6a1686099c473a03ac01ce00cd0079303e0481a05819c6a1686089e2b,0xc0c6358c15600e70066803c591fa2e8f0240d02c0c6358c130ab8004f795700044f7cb88d6c462e23dc79164691f4651d46d1146728597254bc591e539ca7358c104042e2d1b17c0b03d4ed314dd2f44f12e035b018b80fc190741b0441625b018b80fc190741b044162ac01ce00f0107d0b4360e03c0903,0xa024098310842d92c030d11f82e0f02c0d0380e8280cc24098310842e8ed10983f05c1e0581a0701d0501204c154621085d11a25c06b6031701f02c0f8320e8360882f4b6031701f02c0f8320e8360882f52e235b118b88f715c79164691f4651c0751b44519cb401d600e70066803c591fa2e8f0240d02,0x2a807e0b83c0b0340e03a] = true := by decide +kernel
def p0_1 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,8),(8,10),(9,13),(10,14)], x0 ++ [(6,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 22 15 p0_1 [0x169a0bd2789627c9b2689924896c4689711ad88c5c47a0a8378fa328f23a8da22884334b6231711e82a0de3e8ca3c8ea3688a210cd42e2d1b17bcaf3d4ed314dd3045012e035b018b80e81f064120741b04410c5e96c062e03a07c190481d06c1104317a9701ad80c5c07e0c83a0d8220ad5b0743b099618,0x81c0501e058130621085b390a56429658061a23f05c1a0701407819858130621085d1da390a5642961307e0b8340e0280f02c0982a8c4210ba2345600e70078303f05c1c078120681606214860a70078303f05c1c078120681606214860ab406da03b401d500cd007e0b8340e0280b0260c4210b65682db4,0xe9aa4a9e268962669724896c4689711ad88c5c47a0a8348fa328ce3a8da2288c334b6231711e82a0d23e8ca338ea3688a230cd42e2d1b179ca73d4ed314dd3043012e035b018b80f81f0641d06c1104315a5b018b80f81f0641d06c1104315a9701ad80c5c07e0c83a0d8220bd7b07214ac852d500fc1706,0x70140541604c1884216ced295b4a596018688e81207c1c050150661604c18842174768ed295b4a584c1d0240f8380a02a0b0260aa310842e88d158039c01e020ec130501e0481a058188521829c01e020ec130501e0481a05818852182ac01b600ed4075403a0481f070140541604c1884216cad45b6a2f,0x528da94758039c01e020fc1407812068160611885218a6a51d600e70078083f0501e0481a0581846214862ab00738033011e2a0fc1e0481a0581886a11860a70066023c541f83c090340b0310d4230c14b80d6c062e03f0641d06c1105ebd605625c06b6031701f8320e8360882c5da52b694b5403a0481f,0x415be5c46b6231711ee3c8b2348fa328ea3688a31942cb92a5e2a0f695a739a86082025c06b6031701d03e0c83a0d82208a2f4b6031701d03e0c83a0d82208a2f50b8b46c5f53b4c5374ad7904ae412f304acc12d600ea8066a03e07014054160621085b2ac16d60b4b05f92e4f1344d92c4a9244b62345,0x3803c181d8380f0240d02c0c2310ca290c54e00f060760e03c090340b0308c4328a43152e035b018b80fc190741b04415af589711ad88c5c47b8ae3c8b2348e03e8ca3a8da228c65808eb00738033011e2a0fc1707812068160621a860ab00738033011e2a0fc1707812068160621a8609e6640015bccc80,0x308c4328a43492e035b018b80e81f0641d06c1105ea91340603b22680c07e60959825aa01ba00cd00740f0380a0260c4210b64e82d3417e4b93a4a9344d92c489244b62345388d9c473a03ac01ce00cd0079283e0481a05819c6a1686099c473a03ac01ce00cd0079283e0481a05819c6a1686089e2b007,0x6358c15600e70066803c591da268f0240d02c0c6358c12cac8004f795900044f7cb88d6c462e23fc69124791f4651d46d1146728597254bc591ed39ca7358c104042e2d1b1740903d4ed314dd2f44f12e035b018b80fc190741b04415a5b018b80fc190741b04415aac01ce00f0107d0b43e0a03c090340b,0x2c098310842d92c030d11f82e0d0240f0380a02a0cc2c098310842e8ed10983f05c1a0481e070140541604c154621085d11a25c06b6031701d0240f8320e8360882f4b6031701d0240f8320e8360882f52e235b118b88ff17c69124791f465140751b44519cb401d600e70066803c591da268f0240d02c0c,0xc0340a8210a4220ca5e0aff97e7094274952619a66290a652a42a8473003f85e1c4511d455180681506310c62a6007f0bc388a23a8aa300d02a0c6218c55e08e130780a03a0a8308d22a8c4210b94260f014074150611a45518842172c0501d0541c66196a468e876132d84caa807e0b8340903c0e0280a8,0x605e1284e92a4c334cc5214ca5485608ec24681235091fa2e8f22c8e2288c23489a31561234091a848fd1747916471144611a44d18ab601cb00c344780a03a0a8330c2348c4210b94b00c344780a03a0a8330c2348c4210b95612e4097284bc2509d25499a4696a768f041ac00da007e0b83f0f02c0e0280,0xcbf384a13a4a930cd3314853193112c236801fc2f0e2288ea2a8c0340a831886334d003f85e1c4511d455180681506310c66a9616cb0bc0501d0541c661972470aa01e0280e82a0c2348c4210b560280e82a0c2348c4210b55a80f6006b0036801f82e0f02c0e0280c0340a8210a4220ca56a2db5176c0b9,0x6007e0b83c0b0380a0300d02a084290883195b0b6d85dd02f981784a13a4a930cd33148531931138237051ea2a8f22c8e2288c2348862988a334e0a3d4551e4591c4511846910c5311466a9c16ce0b9c15e1284e92a4c334cc5214b94387820ea0073003f05c1f87816070140601a05410852110632f057f,0x85e1e0581e870140601a05410852110632a0073003f85e1e0581e870140601a05410852110652a0073003f85e1e0581e870140601a0541085211062ca22a0073003f85e1e0581e870140601a054108521106526225807a8aa380a03a0a8308d2310842e5a8aa380a03a0a8308d2310842e56c03e801d400e,0x2a0073003f] = true := by decide +kernel
def p0_2 : AtlasEntry := (14, e0 ++ [(5,11),(5,12),(7,8),(8,13),(9,10)], x0 ++ [(8,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 22 17 p0_2 [0xd8220862ca8b15e036f01d580dac074e039701ad80c5c07e0e82c0c836088218d262c54e0da7078b03f85e1e872132b30ac01c2c8fe17875154601a05418c4317a8591fc2f0ea2a8c0340a8318862f5540398118988f4150611a4621085ca60462623d0541846918842172d0541c66196a468a605e92a4a9,0xd0481906c110431a4b60a9c1b4e0f1607f0bc3d0e42658615e036f01d580dac074e039701ad80c5c07e0e8320d8220b25780dbc0756036b01d380e5c06b6031701f83a0c836088228d20b05780dbc0756036b01d380e5c06b6031701f83a0c8360882b55e036f01d580dac074e039701ad80c5c07e0e8320,0xc06de03ab01b580e9c072e035b018b80fc1d0641b04415caf01b780eac06d603a701cb80d6c062e03f0741906c110451a4158af01b780eac06d603a701cb80d6c062e03f0741906c11058abc06de03ab01b580e9c072e035b018b80fc1d0641b04410c575182bc06de03ab01b580e9c072e035b018b80fc1,0x50b23f85e1d455180681506310c62aa806d403d0541c661972370a701ce08f4150611a4621085aa7047a0a8308d2310842d558836c41d400e6006d003e0581f870140601a05410852110612a817302b1315e1284ff2fce92a4c334cc5214c254054e0da7078b03f85e1e87213269c1e2c0fe1787a1c84cab,0x3f05c1d0641b044114690582b806dc03ab01d380e5c06b6031701f82e0e8320d8220ad5700db8075603a701cb80d6c062e03f05c1d0641b04410c595162b806dc03ab01d380e5c06b6031701f82e0e82c0c836088218d262c5560dab075383a5c1f42d0e426566150038591fc2f0ea2a8c0340a83188631,0xb80d6c062e03f05c1d0641b044162ae01b700eac074e039701ad80c5c07e0b83a0c836088218aea305700db8075603a701cb80d6c062e03f05c1d0481906c110431a4b60aac1b560ea7074b83e85a1c84cb0c2b806dc03ab01d380e5c06b6031701f82e0e8320d8220b25700db8075603a701cb80d6c062e,0x1f02c0fc380a0300d02a084290882f9560b9c15898af09427f97e74952619a66290a5f21e2ab06d583a9c1d2e0fa168721326ac1d4e0e9707d0b4390995700db8075603a701cb80d6c062e03f05c1d0641b04415cae01b700eac074e039701ad80c5c07e0b83a0c836088228d20ac5700db8075603a701c,0x9c072e035b018b80fc170741906c11066cd62ac06d603a701cb80d6c062e03e07c17074160641b04410c672ac06d603a701cb80d6c062e03f05c1d0641b044162c58a9c1b4e0e9707d0b4390995985500da8074c039811e82a0c2348c4210b93500e98073023d0541846918842172ac41b620eb00738036c,0xc5c07c0f82e0e8320d82208a339538b69c5d2e2e1716b62bea5a9ca629b658aa1602c03b42c05807a85c0b00ed0b81601eb00738033011e2c0f812068160621a8461a5360160ab01b580e9c072e035b018b80fc170741906c11056aac06d603a701cb80d6c062e03e07c170741906c11043164ab01b580e,0x88218ce5580dac074e039701ad80c5c07e0b83a0c8360882b56c1538369c1d2e0fa16872132c30ab01b580e9c072e035b018b80fc170741906c110591a16c4503f5a4ad692d600e70078283b0701e0481a05818462194521acab01b580e9c072e035b018b80fc170741906c11058cd81ac074e039701ad8,0xf50b81601da1702c03d600e70066023c541f0240d02c0c43508c34a6b02b156036b01d380e5c06b6031701f82e0e8320d8220b15580dac074e039701ad80c5c07c0f82e0e8320d8220862b956036b01d380e5c06b6031701f82e0e8320d8220cd9b05580dac074e039701ad80c5c0740f82e0e8240c836,0x556036b01d380e5c06b6031701f82e0e8320d8220ae342d88c07eb495ad25ac01ce00f060760e03c090340b0308c4328a435956036b01d380e5c06b6031701f82e0e8320d8220ad9ac3580e9c072e035b018b80e81f05c1d0641b044114672a716d38ba5c5c2e2d6c57d4b5394c536cad542c0580768580b,0x2b00738036c01f02c0fc2f0e0280c0340a8210a4220be5600e7006d803e0581f85e1c050180681504214844184ac01ce00db007c0b03f0bc380a0300d02a084290882f60f158039c01b600f81607e17870140601a054108521106121e2a706d383a5c1f42d0e4264d383a5c1f42d0e426] = true := by decide +kernel
def p0_3 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,8),(8,13),(9,14),(6,11)], x0 ++ [(8,10),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 22 15 p0_3 [0xdb1072e031701c83a0d82d088298b15600e70076203c141fa2e8e03c090340b0308c4330a433956036b01d620e5c062e03e0641d06c1684410c5eaac06d603ac41cb80c5c0720e8360b4220a62c5ec12c03a601e208f01d0501c4511a46210860a98078823c074140711446918842182e254ad429707b099,0x25806d123f45d1c0741404813057188421826891fa2e8e03a0a0240982b8c4210c12345608e980780e8280c42409826886298b95300f01d050188481304d10c531729066152d50ab01b580eb106d88397018b80f8160641d06c1684410c5f2ac06d603ac41b620e5c062e0390741b05a110531626b01d620,0xc072e034f018b80e41d05c1b044164ab01b580e9c06ce039f01cb80d3c062e0390741706c1104517c160ab01b580e9c06ce039f01cb80d3c062e0390741b04415aab01b580e9c06ce039f01cb80d3c062e0390741706c11043164f58ab01b580e9c06ce039f01cb80d3c062e0390741605c1b04410c5f316,0xb4ad380d9c07588397018b80fc190741706c16844164b60d5a555695a701b380eb106980397018b80fc190741706c168441145f05827006e0839811e82a0f0380a0320c03408429088334e0839811e82a0f0380a0320c034084290883354e036701ce08f21c07414048130621085aaac06d603a701b380e7,0xe0e03c090340b0310a433958836c41d808e5c069e031701f03e0c83a0b036088218bd3620ec0472e034f018b80f81f0641d0581b04410c5eab106d883b051cb80d3c062e03f0641d06c11058b162499a5012a4896a46890661529854b569555a569c06ce03ac41cb80c5c07e0c83a0b8360b4220b26ad2aa,0xdb1072e034f018b80fc190741b04415abc01d600db0073803b101e020fc170781c0481a0581885219cac41b620ec1472e034f018b80f81f0641d06c110431626c41d828e5c069e031701f03e0c83a0d8220862c558836c41d808e5c069e031701f8320e8360882f5eb17803ac01b600e70076203c141f82,0xd02c0c2310ca290d25620db10760a39701a780c5c07e0c83a0d8220b17b05620db10760239701a780c5c07c0f8320e836088228be5620db1078b0b85c5a1e2fa9da629ba58af00758036c01ce00ec4066023c581f83c090340b0310d4230ce5620db10760239701a780c5c07e0c83a0d8220bd7b00b0562,0x72e031701f82e0c83a0d82d0882c58b13823c8521c07414048130621085ab2148701d0501204c1884216aac41b620ec0472e034f018b80f81607c190741b04417cac41b620ec1472e034f018b80fc190741b0441626c41d828e5c069e031701f8320e8360882c57803ac01b600e70076203c141d8380f024,0xf58036c01ce00ec4066023c581f0240d02c0c43508c349ec02c158836c41cb80c5c07e0b8320e8360b4220ad5620db10760a397018b80f81f05c190741b05a11043164ac41b620ec0472e031701f82e0c83a0d82d0882f5eb158836c41d808e5c062e03e07c170641d0581b05a1104317cac41b620ec14,0x5620db10760a397018b80fc170641d06c16844164685c4110f58036c01ce00ec4078283b0701e0481a05818462194521acac41b620ec1472e031701f82e0c83a0d82d0882c5ec0d883b011cb80c5c07c0f82e0c83a0d82d088228be5620db1074b8b85c5f52d4ed314db2d0b1542e05807685c0b] = true := by decide +kernel
def p0_4 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,8),(8,13),(9,14),(6,12)], x0 ++ [(8,10),(9,10),(6,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 22 15 p0_4 [0xdb1072e031701c83a0d82d088298ad5600e70076203c181fa2e8e03c090340b0308c4330a433956036b01d620e5c062e03a0641d06c1684410c5eaac06d603ac41cb80c5c0720e8360b4220a62b5eb12c03a601e208f0140541c4511a46210860a98078823c050150711446918842182e254b1429707b099,0x25806d123f45d1c0501505813057188421826891fa2e8e0280a82c0982b8c4210c12345608e980780a02a0c42c09826886298b95300f014054188581304d10c53172b066152d50ab01b580eb106d88397018b80e8120641d06c1684410c5f2ac06d603ac41b620e5c062e0390741b05a1105315a6b01d620,0xc072e034f018b80e41d05c1b04415cab01b580e9c06ce039f01cb80d3c062e0390741706c1104517c158ab01b580e9c06ce039f01cb80d3c062e0390741b044162ab01b580e9c06ce039f01cb80d3c062e0390741706c1104315cf60ab01b580e9c06ce039f01cb80d3c062e0390741205c1b04410c5f2d8,0xb4ad380d9c07588397018b80fc190741706c1684415cc58d5a555695a701b380eb107180397018b80fc190741706c168441145f05627006e0839811e82a0f0380a0320c03408429088334e0839811e82a0f0380a0320c034084290883354e036701ce08f21c05015058130621085aaac06d603a701b380e7,0xe0e03c090340b0310a433958836c41d808e5c069e031701d03e0c83a09036088218bd3620ec0472e034f018b80e81f0641d0481b04410c5eab106d883b061cb80d3c062e03f0641d06c11056ad82c9406696a4896a468b0661529854b569555a569c06ce03ac41cb80c5c07e0c83a0b8360b4220ae6ad2aa,0xdb1072e034f018b80fc190741b044162bc01d600db0073803b101e020ec13078140481a0581885219cac41b620ec1872e034f018b80f81f0641d06c1104315a6c41d830e5c069e031701f03e0c83a0d8220862b558836c41d808e5c069e031701f8320e8360882f5ec17803ac01b600e70076203c181f82,0xd02c0c2310ca290d25620db10760c39701a780c5c07e0c83a0d8220ad7ac5620db10760239701a780c5c0740f8320e836088228be5620db1078b0b85c5a1e2fa9da629ba56af00758036c01ce00ec4066023c541f83c090340b0310d4230ce5620db10760239701a780c5c07e0c83a0d8220bd7ac0ac562,0x72e031701f82e0c83a0d82d0882b56c13823c8521c05015058130621085ab214870140541604c1884216aac41b620ec0472e034f018b80e81207c190741b04417cac41b620ec1872e034f018b80fc190741b04415a6c41d830e5c069e031701f8320e8360882b57803ac01b600e70076203c181d8380f024,0xf58036c01ce00ec4066023c541f0240d02c0c43508c349eb02b158836c41cb80c5c07e0b8320e8360b4220b15620db10760c397018b80f81f05c190741b05a1104315cac41b620ec0472e031701f82e0c83a0d82d0882f5ec158836c41d808e5c062e03a07c170641d0481b05a1104317cac41b620ec18,0x5620db10760c397018b80fc170641d06c1684415c685c4110f58036c01ce00ec4078303b0701e0481a05818462194521acac41b620ec1872e031701f82e0c83a0d82d0882b5eb0d883b011cb80c5c0740f82e0c83a0d82d088228be5620db1074b8b85c5f52d4ed314db2d0ad542e05807685c0b] = true := by decide +kernel
def p0_5 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,8),(8,13),(9,14)], x0 ++ [(8,10),(9,10),(6,11),(6,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 22 15 p0_5 [0x30301fc3c0b0380a0300d022084290ca560ad0316018bfe5f9c2509d254986699949909601b428fd1747014074150631ac571884218a6851fa2e8e0280e82a0c6358ae31084315582340c18060f01407415062184691745c903060183c0501d054188611a45d172c6519d655952a68468a5c1ec265b099,0x4b08c340788a23a8aa338c0340c6218c55e12e4097284bc2509d25499a46972770aa11cc00c4c07f0bc388a23a8aa300d031886329271003435e819d2e235f88a23a8aa300d02a0c6218c520674b88d7e2288ea2a8c0340a83188631580a03a0a838cc32e48e180a03a0a838cc32d556036b01d400ec1073,0xb6705ce0af094274952619a66290a62a2225846d083f05c1c4511d4551886a1586310c6929616cb0bc4511d4551c66198a488aa01a060c030780a03a0a8308d22e4818300c1e0280e82a0c2348b95e08fc24734234091a848fd1747916471144611a44d194b611cb08c340788a23a8aa338c0340c6218c5,0x18a62e53823c87014074150611a4621085ab89627094254a9a2a007608398018980c0c07f0bc3d0f02c0e0280c034084290ca5502d0316018bf65d9c2509d254986699949909611e82a0e2288ea2a8c0340c6218c5682a0e2288ea2a8c0340c6218c54e08dc147a8aa3c8b2388a2328c2348862988a3494e,0xaa310d42b0c6218d25508da84788a23a8aa38cc3334731530b6985d300f014074150719865c91c2704780a03a0a8308d2310842d580a03a0a8308d2310842d538037041cc08f41507816070140641806810852110652a8075823a601e0280e82a0c4308d226886298b95608e980780a03a0a8310c23489a2,0x288cd04c5500da807204b9425e1284e92a486298b93b85e00e70067803f85e1e0581c050190601a05410852110632bc16de0ba705ce0ae651784a13a4a930cd32a0c5214c64445508da8474c239801e2288ea2a8c0340c6218cd3508e98473003c4511d4551806818c4319ac591d420e6547e0b8388a23a8,0x1a46692e980686beb40738030d01e83c0b0380a0320c03408429088318974c03435f5a039c018680f41e0581c050190601a042148441944ba601a1afad01ce00c3407a0f02c0e0280c8300d0210a4220c594425d300d0d7d680e70061a03d07816070140641806810852110652222a5d6d2eba175f22c8e2,0x4214844194488aa01b500e980780a03a0a8308d2218a62e4d403a601e0280e82a0c234886298b95680db407380370418680f41e0581c050190601a0421484418ca705c1a2c3407d4b5384a13a4a930cd3314853191115003b091a048d4247d0b43c8b2388a2308d233561234091a848fa168791647114461,0x9c01b820f415078160701406418068108521106327006e083d0541e0581c050190601a048908521106527006e083d0541e0581c050190601a0421484418b2889c01b820f4150781607014064180681244214844194888c501ce00dc10730a3d0541e0581c050190601a0] = true := by decide +kernel
def p0_6 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,13),(9,10),(10,8),(8,14),(6,11)], x0 ++ [(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 22 14 p0_6 [0x689b24896c368ab11cb88e9c46b6231711e82a0ce348ca3688a210cd4b88e9c46b6231711e82a0ce348ca3688a210cd54e2e5b179ca7314cd394ed30450156039701d380d6c062e03e0581906c1104317a9701d380d6c062e03e0581906c1104317aab01cb80e9c06b6031701c8360882c58b1538396c199,0x85b390a5642965c061a23f05c1e0701a05019848130621085d25a390a5642961307e0b83c0e0340a0240982a8c4210ba1b45600d70078283f05c1c0781a0581206214860970078283f05c1c0781a0581206214860ab406da03b401d580cd007e0b83c0e028090260c4210b65682db4169a0bf27896274992,0xa711ad88c5c47a0a8348ce328da2288c3352e23a711ad88c5c47a0a8348ce328da2288c335538b96c5e729cc5334e53b4c10c05580e5c074e035b018b80f81906c110431629701d380d6c062e03e0641b04410c58aac072e03a701ad80c5c0720d8220bd7ac7214ac852d580fc170781c068140481306210,0xa23e0581f0701d05019848130621085d25a394a5652961307c0b03e0e03a0a0240982a8c4210ba1b45600d70078083f05c1e0681c0581206214860970078083f05c1e0681c0581206214860ab006d803b501d580f81607c1c07414048130621085b2b516da8bfa7a96a789a266962549225b0da2ac472e23,0x629994758035c01e020ec1e0681c058120611885218aac01ae00cc0478b03f0781a058120621a8461825c019808f1607e0f0340b0240c43508c30556039701d380d6c062e03906c1105ebd80582ac072e03a701ad80c5c0720d8220ad7294aca52d580f81607c1c07414048130621085b394a5652965c061,0x978b03ca529ce6a182080ab01cb80e9c06b6031701f0320d82208a2f52e03a701ad80c5c07c0c836088228bd54e2e5b1714cd394ed2c5e412b904bcc12b304b5803ab019a80e81c074140481884216cab05b582d2c17a4a93c4d1324b12e4912d86d14ca36651d600d70078083b0781a0701604818462148,0x8c4328a431556039701d380d6c062e03906c11058bd82ac472e23a711ad88c5c47b8ae3c8b2348e0328da228c65808eb006b8033011e2c0fc170781a058120621a860ab006b8033011e2c0fc170781a058120621a8609e65c00163ccb8004163eac472e23a711ad88c5c47b8f22c8d2328da228c654b2e56,0x7e60959825ab01ba00cd007c0d0380a0260c4210b64e82d3417a4a93e4b9344c92c499244b61b45388d9c473a03ac01ae00cd0079303e0681604819c6a1686099c473a03ac01ae00cd0079303e0681604819c6a1686089e2b006b803c141d8380f0340b0240c2310ca290c52e00f050760e03c0d02c09030,0x4e235b118b88f71e4591a4651b44519ca965cad2f164794e729cd6304101538b96c5f02c0c5334e53b4bd13c5580e5c074e035b018b80e41b0441629701d380d6c062e03906c11058ab006b803c041f42d0d83c0d0380b0240c2310ca290d25580e5c074e035b018b80f81906c1105eaa1340603b42680c0,0x1305518842174368ab01cb80e9c06b6031701f02c0c8360882f52e03a701ad80c5c07c0b0320d8220bd5588e5c474e235b118b88f715c79164691c0651b44519cb401d600d70066803c591fa2e8f0340b0240c6358c15600d70066803c591fa2e8f0340b0240c6358c130ab8004f795700044f7d588e5c47,0xab01f82e0f02c0d0380e828090260c4210b64b80c3447e0b83c0b0340e03a0a033090260c4210ba4b44260fc17078160681c07414048] = true := by decide +kernel
def p0_7 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,13),(9,10),(10,8),(8,14)], x0 ++ [(7,8),(6,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 22 15 p0_7 [0x924896c368ab11cb88e9c46b6231711e82a0de3c8ca3688a210cd4b88e9c46b6231711e82a0de3c8ca3688a210cd54e2e5b17bcaf314cd394ed30450156039701d380d6c062e03a0481906c1104317a9701d380d6c062e03a0481906c1104317aab01cb80e9c06b6031701c8360882b56c1538396c199618,0x390a5642965c061a23f05c1a0701407819858130621085d25a390a5642961307e0b8340e0280f02c0982a8c4210ba1b45600d70078303f05c1c0781a0581206214860970078303f05c1c0781a0581206214860ab406da03b401d580cd007e0b8340e0280b0260c4210b65682db4169a0bd2789627c9b2689,0x1ad88c5c47a0a8348ce328da2288c3352e23a711ad88c5c47a0a8348ce328da2288c335538b96c5e729cc5334e53b4c10c05580e5c074e035b018b80f81906c1104315a9701d380d6c062e03e0641b04410c56aac072e03a701ad80c5c0720d8220bd7b07214ac852d580fc170681c0501e058130621085b,0xa0481f0701405419858130621085d25a3b4a56d296130740903e0e0280a82c0982a8c4210ba1b45600d70078083b04c1e068140581206214860970078083b04c1e068140581206214860ab006d803b501d580e81207c1c05015058130621085b2b516da8bfa6a92a789a25899a5c9225b0da2ac472e23a71,0xa94758035c01e020fc1e06814058120611885218aac01ae00cc0478a83f0781a058120621a8461825c019808f1507e0f0340b0240c43508c30556039701d380d6c062e03906c1105ebd60562ac072e03a701ad80c5c0720d8220b17694ada52d580e81207c1c05015058130621085b3b4a56d2965c061a23,0xa83da569ce6a182080ab01cb80e9c06b6031701d0320d82208a2f52e03a701ad80c5c0740c836088228bd54e2e5b1714cd394ed2b5e412b904bcc12b304b5803ab019a80f81c050150581884216cab05b582d2c17e4b93c4d1364b12a4912d86d154a36a51d600d70078083f0781a0501604818462148629,0x328a431556039701d380d6c062e03906c11056bd62ac472e23a711ad88c5c47b8ae3c8b2348e0328da228c65808eb006b8033011e2a0fc170781a058120621a860ab006b8033011e2a0fc170781a058120621a8609e6640015bccc800415beac472e23a711ad88c5c47b8f22c8d2328da228c654b2e56978,0x959825ab01ba00cd00740f0380a0260c4210b64e82d3417e4b93a4a9344d92c489244b61b45388d9c473a03ac01ae00cd0079283e0681604819c6a1686099c473a03ac01ae00cd0079283e0681604819c6a1686089e2b006b803c181d8380f0340b0240c2310ca290c52e00f060760e03c0d02c090308c4,0x35b118b88ff1a4491e4651b44519ca965cad2f1647b4e729cd6304101538b96c5d0240c5334e53b4bd13c5580e5c074e035b018b80e41b04415a9701d380d6c062e03906c11056ab006b803c041f42d0f83c0d0280b0240c2310ca290d25580e5c074e035b018b80e81906c1105ea91340603b22680c07e6,0x5518842174368ab01cb80e9c06b6031701d0240c8360882f52e03a701ad80c5c074090320d8220bd5588e5c474e235b118b88ff17c6912479140651b44519cb401d600d70066803c591da268f0340b0240c6358c15600d70066803c591da268f0340b0240c6358c12cac8004f795900044f7d588e5c474e2,0x3f85e1c4511d455180681506310c62ae0470983c0501d05418469154621085ca130780a03a0a8308d22a8c4210b960280e82a0e330cb51b454e0e5b06652d8332ab01f82e0d0240f0380a02a0b0260c4210b64b80c3447e0b8340903c0e0280a8330b0260c4210ba4b44260fc17068120781c05015058130,0x280c034084290883156e0397018688f01407415066184691884217297018688f014074150661846918842172ab01e0280e82a0c2348c4210b54b47020db006b803f05c1f87816070140601a05410852110652e057fcbf384a13a4a930cd33148532912156239c01fc2f0e2288ea2a8c0340a831886315380,0x88ea2a8c0340a8318863354b8b65c5e0280e82a0e330cb91b85580f014074150611a4621085ab014074150611a4621085aad407b8036c01ae00fc1707816070140601a05410852110652b516da8bb705cb82f094274952619a66290a652242b007f0bc3c0b03d0e0280c03408429088315f0bc3c0b03d0e0,0x98c7885c01fc2f0f02c0d4380a0300d0210a4220cd7c2f0f02c0d4380a0300d0210a4220cd4b80f51547014074150611a4621085ca9c381073803ac01f82e0fc3c0b0380a0300d02a08429088319702bfe5f9c2509d2549866998a4298c7889711b600fe1787114475154601a05418c4319a6c01fc2f0e22,0x883293803ac01fc2f0f02c0f4380a0300d02a084290883165113803ac01fc2f0f02c0f4380a0300d02a08429088328f112e03d4551c0501d0541846918842172d4551c0501d0541846918842172b601f600e70075803f05c1e0581c05018068150421484418cad85b6c2eec17ce0bc2509d2549866998a42,0x13803ac01fc2f0f02c0f4380a0300d02a084290883193803ac01fc2f0f02c0f4380a0300d02a084290] = true := by decide +kernel
def p0_8 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,13),(9,10),(10,14),(6,11)], x0 ++ [(7,8),(10,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 22 15 p0_8 [0xe03f05c1e85a1904a11053162ac01ce00d70078283f45d1e0701a0481d061188661486729c072e035b018b80f81f05c1e8641284410c5ea9c072e035b018b80fc1707a1904a11053162f60a701cb80ec046e023c411e03a0a0348c4210c14b80ec046e023c411e03a0a0348c4210c15602d0ad025b079099,0x2f98b12e036c91fa2e8e03a0a0240982b8c4210c13648fd174701d0501204c15c62108608dc2a0474e03c074140621204c1344314c5aa9c0780e8280c42409826886298b548330a17205380e5c06b6031701f02c0f82e0f42d0c825088218be5380e5c06b6031701f82e0f42d0c825088298b14b80d6c062,0xe9c072e034e01b580d6c062e03f05c1d054190441649e01d380e5c069c036b01ad80c5c07e0b83a0a832088228be0b04f00e9c072e034e01ad80c5c07e0b83a0a8320882b53c03a701cb80d3806d6035b018b80fc170741506411043164f589e01d380e5c069c036b01ad80c5c07e0b83a0a82c0c822086,0xecc2d88a1e9c072e036b01ad80c5c0760e82a0f432094220b25b0530b620876616c410f4e039701a600dac06b6031701d83a0a83d0c825088228be0b04c00e7046b823d0541e47114464184691085211466a7046b823d0541e47114464184691085211466a9806cc039705e4384e928491264c5214b94f0,0x20741885219cab01d380e5c069c035b018b80f81e85a160641c44410c5ea9c072e034e01ad80c5c07c0f42d0b0320e2220862f55603a701cb80d3806b6031701f42d0c8388882c58b124cd28095244b91b848330a14c2854c2d88a1d985b1143d380e5c06d6035b018b80ec1d0541e86412844164a616c45,0x34e01ad80c5c07d0b4320882b57003ac019c00d70078083f05c1e0581a070120741885219cab01d380e5c069c035b018b80f81e85a1907111043162a701cb80d3806b6031701f03d0b4320e2220862c55603a701cb80d3806b6031701f42d0c8388882f5eb17003ac019c00d70078283f05c1e0581c0681,0x8462194521a4ab01d380e5c069c035b018b80fa168641c444162f60ab01d380e5c069c035b018b80f81e85a190711104517ca9c5cb62d0e170b8b5385f42d0e5314b15c00eb00670035c019808f1607e0f02c0d0240e8310d4230ce5580e9c072e034e01ad80c5c07d0b4320e2220bd7b00b05580e9c072e,0x6031701f42d0c8250e2220b162c4c08f2148701d0501204c18842172c8521c07414048130621085caac074e039701a700d6c062e03e0581e85a190711105f2ac074e039701a700d6c062e03e85a1907111058a9c072e034e01ad80c5c07d0b4320e2220b15c00eb00670035c01e0a0ec1e0581c068120741,0x19808f1607c0b0340903a0c43508c349ec02c156036b01d380e5c06b6031701f42d0c8250882b556036b01d380e5c06b6031701f03d0b43209438888218b25580dac074e039701ad80c5c07d0b432094388882f5eb156036b01d380e5c06b6031701f03d0b42c0c8250e2220862f956036b01d380e5c06b,0x80e9c072e035b018b80fa16864128711105918a55ac01ce00d70078283b078160701a0481d061188651486b2ac06d603a701cb80d6c062e03e85a1904a1c444162f606b01d380e5c06b6031701f03d0b43209438888228be54e2da7172d8b85c5ad8afa1687298a4a162a8580b00ed0b01601eb00738035c,0xab01b5] = true := by decide +kernel
def p0_9 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,13),(9,10),(10,14),(6,12)], x0 ++ [(7,8),(10,8),(6,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 22 15 p0_9 [0xe03f05c1e85a1904a1105315aac01ce00d70078303f45d1e0701a0481d061188661486729c072e035b018b80e81f05c1e8641284410c5ea9c072e035b018b80fc1707a1904a1105315af58a701cb80ec046e023c411e0280a8348c4210c14b80ec046e023c411e0280a8348c4210c15602d0b1025b079099,0x2f96c12e036c91fa2e8e0280a82c0982b8c4210c13648fd17470140541604c15c62108608dc2a0474e03c050150621604c1344314c5aa9c0780a02a0c42c09826886298b558330a17205380e5c06b6031701d0240f82e0f42d0c825088218be5380e5c06b6031701f82e0f42d0c825088298ad4b80d6c062,0xe9c072e034e01b580d6c062e03f05c1d0541904415c9e01d380e5c069c036b01ad80c5c07e0b83a0a832088228be0ac4f00e9c072e034e01ad80c5c07e0b83a0a8320882c53c03a701cb80d3806d6035b018b80fc17074150641104315cf609e01d380e5c069c036b01ad80c5c07e0b83a0a8240c822086,0xecc2d88c1e9c072e036b01ad80c5c0760e82a0f432094220ae62c530b620876616c410f4e039701c600dac06b6031701d83a0a83d0c825088228be0ac4c00e7046b823d0541e47114464184691085211466a7046b823d0541e47114464184691085211466a9806cc039705e4384a12a4b1264c5214b94f0,0x20741885219cab01d380e5c069c035b018b80e81e85a120641c44410c5ea9c072e034e01ad80c5c0740f42d090320e2220862f55603a701cb80d3806b6031701f42d0c8388882b56c164a0334b5244b91b858330a14c2854c2d88c1d985b1183d380e5c06d6035b018b80ec1d0541e8641284415ca616c46,0x34e01ad80c5c07d0b4320882c57003ac019c00d70078083b04c1e0581a050120741885219cab01d380e5c069c035b018b80f81e85a190711104315aa701cb80d3806b6031701f03d0b4320e2220862b55603a701cb80d3806b6031701f42d0c8388882f5ec17003ac019c00d70078303f05c1e0581c0681,0x8462194521a4ab01d380e5c069c035b018b80fa168641c44415af58ab01d380e5c069c035b018b80e81e85a190711104517ca9c5cb62d0e170b8b5385f42d0e5314ad5c00eb00670035c019808f1507e0f02c0d0240e8310d4230ce5580e9c072e034e01ad80c5c07d0b4320e2220bd7ac0ac5580e9c072e,0x6031701f42d0c8250e2220ad5b04c08f214870140541604c18842172c8521c05015058130621085caac074e039701a700d6c062e03a0481e85a190711105f2ac074e039701a700d6c062e03e85a1907111056a9c072e034e01ad80c5c07d0b4320e2220ad5c00eb00670035c01e0c0ec1e0581c068120741,0x19808f1507c0b0340903a0c43508c349eb02b156036b01d380e5c06b6031701f42d0c8250882c556036b01d380e5c06b6031701f03d0b43209438888218ae5580dac074e039701ad80c5c07d0b432094388882f5ec156036b01d380e5c06b6031701d03d0b4240c8250e2220862f956036b01d380e5c06b,0x80e9c072e035b018b80fa16864128711105718a55ac01ce00d70078303b078160701a0481d061188651486b2ac06d603a701cb80d6c062e03e85a1904a1c44415af586b01d380e5c06b6031701d03d0b43209438888228be54e2da7172d8b85c5ad8afa1687298a4a15aa8580b00ed0b01601eb00738035c,0xab01b5] = true := by decide +kernel
def p0_10 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,13),(9,10),(10,14)], x0 ++ [(7,8),(10,8),(6,11),(6,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 22 15 p0_10 [0x52445300e60473283c0501d05418469188421729811cca0f014074150611a4621085cae00709a3f85e1c4511d455180681506310c65089538676beac473803c4511d4551806818c4318aab11ce00f114475154601a06310c62a650780a03a0a838cc32e46e14e03c0501d0541c66196a36896c1e42659099,0x52d1700398019c00fe178781607014064180681504214844194ae05b702e9817302b9945e1284e92a4c334ca83148532952156236b11d388e700788a23a8aa300d031886314d623a711ce00f114475154601a06310c62ab1078b239951f82e0e2288ea2a8c4350ac3188634956236b11e2288ea2a8e330cc,0xb2f81607014062822298070683c0501d05418469188421728341e0280e82a0c2348c4210b956a8db5476e2397118680f114475154671806818c43194ac01d020c0c07d0f02c0e0280c034084290c55020c0c07d0f02c0e0280c034084290c552e2e0d0780a03a0a838cc32e46e180a03a0a8308d2218a62d,0xa0300d0210a431476c404539f5a0398018680f41e0581c050190601a042148441943b620229cfad01cc00c3407a0f02c0e0280c8300d0210a4220ce1db10114e7d680e60061a03d0781607014064180681085211064ce40ed8808a73eb40730030d01e83c0b0380a0320c0340842908833952152cb6965d0,0xe82a0c6358ae310843354b8365c1e328ceb2aca14381b85380f014074150611a44314c5ab014074150611a44314c5aab406da039801b020c3407a0f02c0e0280c8300d0210a4220ca5302e0d161a03ea5a9c2509d2549866998a42994a90ac01d020fa1687816070140601a04214862a8107d0b43c0b0380,0x1d020c4c060603e87816070140601a042148652ac16818b00c5e1284e92a4c334cc53c452e2d971780a03a0a838cc32e556036b01d600e700740830301fc3c0b0380a0300d022084290c6540ad0316018bfe5f9c2509d2549866998c7889701b628fd1747014074150631ac571884219a6c51fa2e8e0280,0x180fa1e0581c050180681085218a9c01d020c4c060603e87816070140601a04214862a5c4738de3a0a8388a23a8aa300d0318863394b8b65c5ce378e2288ea2a8e330cce1cc5600e7007408313018180fa1e0581c0501806810852192ac01ce00e810626030301f43c0b0380a0300d0210a431651158039c,0x3487314c036601cc08f014074150611a4621085c998073023c0501d05418469188421729801ce08d7047a0a83c8b2388a2320c2348842908a3494c036601cb82f21c2509d2549846918a42972a5c1b2e0f89627094250a1c2b0073803a0418980c0c07d0f02c0e0280c034084290ca5600e7007408313018,0x130036041e82a0f02c0e0280c8300d0210a4220ce4c00d8107a0a83c0b0380a0320c034091210a4220d24c00d8107a0a83c0b0380a0320c0340842908833693130036041e82a0f02c0e0280c8300d024884290883495318a039801ce28d8107a0a83c0b0380a0320c03408429088] = true := by decide +kernel
def p0_11 : AtlasEntry := (14, e0 ++ [(5,11),(5,12),(7,13),(9,13),(13,1)], x0 ++ [(7,8),(9,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 22 15 p0_11 [0x70701e0581a0481d0672b106d8838741a600e0d06b8031c018600f81e85a1905810c649b1070e834c01c1a0d700638030c01f03d0b4320b0218c95620db107098385c19380c5c07d0b42a0882c58b143a361d1d068d83466566154a36a51c180f314c549a9470603cc53152aa51b528e1c0684d4a38701a1,0x98385c19380c5c07d0b42a0882b558036c01d880dc00660031d018680fc17078160681c074148672b106d88384c1c2e0c9c062e03e07a16854110431626c41c260e17064e031701f03d0b42a088218b15620db1070e834c01c1a0d700638030c01f42d0c83264b158036c01d880d7006260317018180fc1,0x8b80c0c0760e03c0b0340903a0c2328d25620db107098385c19380c5c07d0b42a0882c64c158836c41c3a0d300706835c018e00c3007b0ac3d0b43208a32856040232df58036c01d880d7006260317018180f8160681207418866ab006d803b101ae00c4c062e030301f02c0d0240e8310cd0b05620db107,0xc01c1a0d700638030c01d03d0b432090218c95620db107098385c19380c5c07d0b42a0882b56c143a361d1d068d83466586158836c41c3a0d300706835c018e00c3007c0b03d0b4320ca5620db107098385c19380c5c07d0b42a0882c4d88384c1c2e0c9c062e03e85a15044162ac01b600ec406b8031301,0x2b106d88384c1c2e0c9c062e03e07a168541104315a6c41c260e17064e031701f03d0b42a088218ad5620db1070e834c01c1a0d700638030c01f42d0c83264c158036c01d880d7006260317018180fc170701e0581a0481d0672b106d8838741a600e0d06b8031c018600e81e85a1904810c649b1070e834,0x41c3a0d300706835c018e00c3007f0bc3d0b43208a328558402331f58036c01d880d7006260317018180f8160681207418866ab006d803b101ae00c4c062e030301f02c0d0240e8310cd0ac5620db107098385c19380c5c07d0b42a0882c558036c01d880dc00660031d018680ec13078160681407414867,0x1a33261d1d068d83466558836c41c3a0d300706835c018e00c300740903d0b4320ca5620db107098385c19380c5c07d0b42a0882b4d88384c1c2e0c9c062e03e85a1504415aac01b600ec406b80313018b80c0c0760e03c0b0340903a0c2328d25620db107098385c19380c5c07d0b42a0882b64b158836c,0xc42e49803a9418e00e9c0780a0390a43a0a8330fc310b95600db007a80370019800f81607014064180681307c1d0441a49701a600ea5063803a701e0280e4290e82a0cc3f0c42e5ee12e034c01d4a0c70074e03c0501c8521d0541987e1885f2a956d4ab8705d4e2ff97e7394e71972370a1d1b0e8e8346c,0x4b80d300752831c01d380f01407214874150661f86217c9701a600ea5063803a701e0280e4290e82a0cc3f0] = true := by decide +kernel
def p0_12 : AtlasEntry := (14, e0 ++ [(5,11),(5,12),(7,13),(9,13),(13,2)], x0 ++ [(7,8),(9,10),(13,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 22 15 p0_12 [0x19a00c74061a03f05c1c078160681d05219cac41b620e13070b8327018b80f81e85a16054110431926c41c260e17064e031701f03d0b42c0a82208632558836c41c3a0d340706835d018e80c3407d0b4320b162c5098d84c742e36171ca2656610683cc531fc5f152cc531fc5f1528741fe2f8a17e2f8a1,0x620db1070e834d01c1a0d74063a030d01f42d0ad5600db00762035c018980c5c060603f05c1e0581a0701207419cac41b620e1d069a038341ae80c74061a03e07a1686410c589b1070e834d01c1a0d74063a030d01f03d0b4320862c558836c41c260e17064e031701f42d0a8220c992c5600db007620374,0x374019a00c74061a03b0701e0581a07418465148692b106d8838741a680e0d06ba031d018680fa16864163260ac41b620e13070b8327018b80f61587a1685411045194ac01b600ec406e80334019808c74061a030311f02c0d03a0c4334d803b101ba00cd00660231d018680c0c47c0b0340e8310cd0b05,0x70b8327018b80e81e85a1205411043192ac41b620e1d069a038341ae80c74061a03e85a19056ad8284c6c263a171b0b8e5132c30ac41b620e13070b8327018b80f81607a16854110652b106d8838741a680e0d06ba031d018680fa168641626c41c3a0d340706835d018e80c3407d0b4320b15600db00762,0xce5620db1070e834d01c1a0d74063a030d01f03d0b4320862b4d8838741a680e0d06ba031d018680f81e85a1904315aac41b620e13070b8327018b80fa1685411064c982b006d803b101ba00cd0063a030d01f82e0e03c0b0340e8290ce5620db107098385c19380c5c0740f42d0902a088218c93620e130,0x5620db107098385c19380c5c07f0bc3d0b42a088228ca5600db007620374019a00cc0463a030d018188f8160681d06219a6c01d880dd006680330118e80c34060623e0581a074188668562b106d8838741a680e0d06ba031d018680fa16858ab006d803b101ae00c4c062e030301d8260f02c0d0280903a0,0x1d0b8d85c728995620db107098385c19380c5c0740903d0b42a08832958836c41c3a0d340706835d018e80c3407d0b4320ad3620e1d069a038341ae80c74061a03e85a19056ab006d803b101ba00cd0063a030d01d8380f02c0d03a0c2328a434958836c41c3a0d340706835d018e80c3407d0b4320ad92c,0x5063a03a701e0280e4290e82a0cc3f0842e558036c01e800dd0066803e0581c050190601a04c1d07c1106925c06e803a9418e80e9c0780a0390a43a0a8330fc210b97b84b80dd00752831d01d380f01407214874150661f84217caa55b52ae1d17538bce539fe5f9865c8dc284c6c263a171b0b8e5132613,0x12e037401d4a0c74074e03c0501c8521d0541987e1085f25c06e803a9418e80e9c0780a0390a43a0a8330fc210b93a00ea] = true := by decide +kernel
def p0_13 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,13),(9,13),(13,14),(14,0)], x0 ++ [(7,8),(9,10),(13,1),(13,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 22 21 p0_13 [0x285538390661427b80232cafac41b620ec1464e031701f82e0f43a0c82d0a8220a62c893b5c01a1e44b5c01a1f4e039701e4290e03d0e8280cc348c4210c5112d700687d380e5c0790a4380f43a0a0330d2310843155303d064198531a054b41906614c681525112d7006fa9c1a15a0743289959860280b9,0x11f5303cc5319066152a981e6298c8330a93dc0119657d580dac0758836c419380c5c07d0b43a0c82a0e2220a62c874b5c0229e33b5c0229f4c039601e208f2148701e874140661884219a19dae0114fa601cb00f104790a4380f43a0a0330c4210cd20676b8047d4c0f314c54ad41444b5c01bea70720cc,0x1a1e44b5c01a1f4e039701e4290e03d0e8280cc240983108431893b5c01a1e44b5c01a1f4e039701e4290e03d0e8280cc240983108432893b5c01a1e44b5c01a1f4e039701e4290e03d0e8280cc240983108431651093b5c01a1e44b5c01a1f4e039701e4290e03d0e8280cc2409831084328710819dae0,0x30a154e0ec198509ee008cc2beb106d883b0619380c5c07e0b83d0e8320b42a088298ae24ed700687912d700687d380e5c0790a4380f4280a8330d23108431444b5c01a1f4e039701e4290e03d0a02a0cc348c4210c554c0fc1b05319868152f06c14c661a0549444b5c01bea70685881d0ca26586093b5c,0x8047d4c0f314c6c19854aa60798a6360cc2a4f70046615f56036b01d620db1064e031701f42d0e8320a838888298ae1d2d7008a78ced7008a7d300e58078823c8521c07a1405419862108668676b80453e98072c03c411e4290e03d0a02a0cc31084334819dae011f5303cc53152c505112d7006fa9c1d83,0x700687912d700687d380e5c0790a4380f4280a8330b0260c4210c624ed700687912d700687d380e5c0790a4380f4280a8330b0260c4210ca24ed700687912d700687d380e5c0790a4380f4280a8330b0260c4210c594424ed700687912d700687d380e5c0790a4380f4280a8330b0260c4210ca1c420676b,0x784a128588153038681f22c8d4320a6250aa54c0e1a07c8b2350c8298942aa0a093b5c01a1e44b5c01a1f4e039701e0280f43a0a8330c2348c4210c9112d700687d380e5c0780a03d0e82a0cc308d2310843242e03e8709427a9d0641d2669504410a569444b5c01bea70784a1285681d0ca265289924ed,0xd054198611a462108649444b5c01bea7068608153034681f22c8f4360a62d0aa54c0d1a07c8b23d0d8298b42aa0a093b5c01a1e44b5c01a1f4e039701e0280f43a0a8330c2348c4210c9112d700687d380e5c0780a03d0e82a0cc308d2310843242e03e8709427a9d064152669504410a589444b5c01bea7,0x506618469188421925112d7006fa9c1a18a04340ea60740f22c8cc298902a90d03a981d03c8b2330a6240aa5a80b80fa1c27a9d0641d25499a54110629829e01c700ea6074c83e45914c76120551601276b80343c896b80343e9c072e03c0501e874150661846918842192225ae00d0fa701cb80f01407a1,0x8e1284a95a828896b8037d4e0d0aa706848d03a981f03c8b2370a62c0aa2340ea607c0f22c8dc298b02a96a02e03e8509ea7419074952669504418a62a78069c03a981d520f9164531f85815458849dae00d0f225ae00d0fa701cb80f01407a1d054198611a462108648896b80343e9c072e03c0501e8741,0x9f4c039601e208f2148701407a1d05419861188421a440ced7008fa981e6298a98281d2d7008a78ced7008a7d300e58078823c8521c0501e8741506618462108691033b5c023ea60798a6384a12a58a074b5c0229e33b5c0229f4c039601e208f2148701407a1d05419861188421a440ced7008fa981e629,0x328d2044b5c01a1fca03a701cb80f2148701407a1d054198611a462108671641444b5c01bea7179ca7380a03a0a838cc3328720819dae011f5303cc53152a981e6298a91d2d7008a78ced7008a7d300e58078823c8521c0501e8741506618462108691033b5c023ea60798a62a62a074b5c0229e33b5c022,0x93b5c01a1e44b5c01a1f4e039701e4290e0280f43a0a8330c4210ca5622db117d4e0280f43a4c93a0a8330a9224c4] = true := by decide +kernel
def p0_14 : AtlasEntry := (15, e0 ++ [(5,11),(5,12),(7,13),(9,13),(13,14)], x0 ++ [(7,8),(9,10),(13,1),(13,2),(14,0)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 22 19 p0_14 [0xa62a4d303a581e8320cc298a954e0da7074b8342b406a01d300e5806b823c07a16874140661204c134621086725c06b023c07a16874140661204c1346210864aa606d303a581e6320cc284a954e0da7074b83906614250a903a168721944cacc2c1474083c0501806810852172a041e0280c034084290b9,0x1d064160541c44410c633d83162a606d303a581e6298c8330a934c0e960798a6320cc2a54c039601e208f2148701e85a1d050198511a462108692a606d303a581e6298a95a854e0da7074b83906614269c1d2e0e419850a9c072e037011e208f2148701e85a1d0501986918842194a981b4c0e9607a0c833,0x689d2701805f2c0074083c141c080f415076158799ee40140511850788996f004af839e0104afac41b620ec1464e031701f42d0e8320a8388882c80f1eb158836c41d828c9c062e03e85a1d06415071110591b107602327018b80fa168781b47419058150711104318d0606c41d808c9c062e03e85a1b478,0xa0e2220862ca110d883b0519380c5c07d0b4368f03a0c82a0e2220862c9f122b1580b6c05d882f05070203e2589a2749c060184b001d020f05070203d0541d8561e67b900501445f3e02265c0012bdee800412beb106d883b0519380c5c07d0b43a0c82a0e2220b204082c5602db017620bc141c080f8962,0xf01e85a14054198581304d1884219c9701ac08f01e85a14054198581304d18842192a981b4c0e960798d8284cc2a5538369c1d2e0ec14266142a40e85a1c865132c30ac41b620c9c062e03e85a1d0641504415cac41b620ec0464e031701f42d0e8320a838888318d883b0519380c5c07d0b43c0da3a0c82,0x6298d8330a95300e58078823c8521c07a168501506614469188421a4a981b4c0e960798a62a58a1538369c1d2e0ec198509a7074b83b066142a701cb80dc0478823c8521c07a16850150661a462108652a606d303a581f8360a6330a934c0e9607e0d8298cc2a5538369c1d2e0d0b101a8074c039601ae08,0x3c012be0e780412beb106d883b0619380c5c07d0b43a0c82a0e2220ae03c7b05620db10760c327018b80fa16874190541c44415c6c41d808c9c062e03e85a1a06d1d064120541c44410c634161b107602327018b80fa1686d1a07419048150711104318cf58b60a981b4c0e960798a6360cc2a4d303a581e,0x48b05602db017620bc141c080f8962689d270180612c0074083c141c080f4150761587996e401405117cf8089990004af7ba00104afac41b620ec1864e031701f42d0e8320a8388882b81020c1580b6c05d882f05070203e2589a2749c06017cb001d020f05070203d0541d8561e65b900501446141e2266,0xb4c0e960798e1284e92a4a954e0da7074b83c2509d254942a40e85a1c86513268721944cab106d88327018b80fa1687419054110592b106d883b0119380c5c07d0b43a0c82a0e2220c63620ec1864e031701f42d0f0368e8320a838888218ae8443620ec1864e031701f42d0da3c0e8320a838888218ae7c,0x80f42d0e82a0cc308d2310843382e03e8709427a96a741905499a5411042962a9c1b4e0e970784a12858814e039701b808f104780a03d0b43a0a8330c2348c4210ce0b80fa1c2509ea5a9d0641d2669504410a56aa706d383a5c1e1284a15a05380e5c06b023c0501e85a1d054198611a44d1884219ca981,0x85a1d054198611a46210866aa706d383a5c1a19200b80fa1c27a96a7419074952669504418a632380753036981d2c0e9907c8b2298ec2a8b114e039701b808f104780a03d0b43a0a8330c2348c4210cd4b80dc0478823c0501e85a1d054198611a46210866aa706d383a5c1a18a05380e5c06e023c411e02,0x952c50ac419380c5c07d0b4384a13d4b53a0c83a488214ae54c0da6074b03cc531c250952b50a9c1b4e0e970684d383a5c1a10b80fa1427a96a7419074952669504418a651380753036981d2c0ea907c8b2298fc2a8b214e039701b808f104780a03d0b43a0a8330c2348c4210cd4b80dc0478823c0501e,0x153036981d2c0f314c55258078823c8521c0501e85a1d0541985118469188421aca981b4c0e960798a62a64a12c03c411e4290e0280f42d0e82a0cc288c2348c4210d654c0da6074b03cc53153150ac419380c5c07d0b4384a13d4b53a0c82a488214b254c0da6074b03cc531c25] = true := by decide +kernel
def p0_15 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,11),(6,15),(8,10)], x0 ++ [(7,8),(9,10),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 22 13 p0_15 [0x6c41ae20c5c0760c82d094220b162c4b82e4198509529c01ac08d7006a0ea2a8f0350e0280c03408429088318cc03aa01cd00db04780e8280cc24098268c4210b95580e6c06d023c074140481304d1884216a9b01b408f01d0501204c134621085aa58172e03c074140481306210860c142581720cc284a1,0x62e03b0641684a1105ebd62b00738036c01ae00f0507e0b83c0e0340b0240c4290ca4b88db146b8a31711e82a0da338ca348b62588a210d64d8ae5c570b8b46c5e729cdb32cc5334c91484d80e5c06d8835c418b80f81b0641605a1284410c5ea5c06d8835c418b80f81b0641605a1284410c5ea6c072e03,0x31701d8320b4250882b558039c01b600d70078083f05c1e0681c058120621486525c46d8a35c518b88f41506d1a46519c5b12c451186b26c572e2b85c5a362f394e6d9966299a6486426c072e036c41ae20c5c07c0d8320b425088218b14b80db106b8831701f0360c82d094220862c536039701b620d710,0x2e03e06c1905a128441145ea5c06d8835c418b80f81b0641684a1104517a9b15cb8ae17168d8bb66598a669626651d600e7006d8035c01e020ec1e0681c058120611885219c9c01b600d70066023c581f83c0d02c090310d4230c94d80e5c06d8835c418b80ec1905a1284417af601609b01cb80db106b88,0xdb006b8033401e4c0f81a058120671a85a194278ac01ce00db006b803c141d83c0e0340b0240c2310ca290cd4e00db006b803c141d83c0e0340b0240c2310ca290cd4d80e5c06d8835c418b80ec1905a12844162f60b011d600e7006d8035c019808f1607e0b83c0d02c090310d432936039701b620d7106,0x1ae20c5c07c0b0360c82d094220be5a00eb00738036c01ae00cd0078b23f45d1e0681604818c6b1949b15cb8ae17168d8be0581b66598a6697a2789b01cb80db106b8831701d8320b4250882c52e036c41ae20c5c0760c82d094220b14d80e5c06d8835c418b80f81b0641684a1105f19c473a03ac01ce00,0x26c072e036c4] = true := by decide +kernel
def p0_16 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,11),(6,15),(8,11)], x0 ++ [(7,8),(9,10),(9,13),(8,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 22 9 p0_16 [0x1284414c58ac146b8831701f4320b425088298b14e00ec406b803c041f42d0f0340e0240e8308c4230a43293803b101ae00f0507c0e0340903a0c2310cc290c55880d70078283e0701a0481d0611886614862a5c0760235c418b80f81e8641284410c5ea5c0760a35c418b80fa1904a11053162f609c05a1,0x12e03b011b808f1047e0b83c0b0380e8280d2310843094e039701d808dc047e0b83c0b0380e8280d231084308b80bc045f82e0f02c0e03a0d0240982a88a2e5d012e03b011ae20c5c07c0b03d0c82d094220862f560235c418b80f81607a1905a1284410c5ea5c0760a35c418b80fa1905a] = true := by decide +kernel
def p0_17 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,11),(6,15)], x0 ++ [(7,8),(9,10),(9,13),(8,10),(8,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 22 16 p0_17 [0x62e03d07a1904c110593162a606d303b191d328e41cc661526981d8c8e994720e6330a95700db8074c039601e320e65078823c8701d05019869188421a4a981b4c0ec6474ca3cc54ad4270070323ac711d4511244d1106310c62a064758e23a8a22489a220c6218c549334a031095244b51b448330a1720,0x601c8e0e13078823c8701d050198691884219aa471b238e84c798a95a82385408f01d050188481306310c5ab01d050188481306310c5aab106d883ae01b700e5c0670831701e83d0c8260882b8d883ae01b700e5c0760a367019c20c5c07a0f432098220862c9eb158836c41d700db8072e03b051b380ce1,0x80e5c0760a36701a780c5c07a0a832098220862c9eb158836c41cf80e5c0760236701a780c5c07a0a8320b026088218be62c5238d91c74263907319854991c74263907319854aac06d603ac41cf80e5c06d8836701a780c5c07a0a832098220a62c94c036601c8e0e13078823c8701d050198691884219a6,0x8210a4230c95020f41e070140651a4601a044108521186497017d4f0380a0324c034088210a4230c58c08385620db1073e039701d828d9c069e031701e82a0c8260882c958836c41cf80e5c0760236701a780c5c07a0a8320982208a2f82c158836c41cf80e5c069e031701e82a0c8260882b558836c41cf,0x89701e03a0a032c90260c4210c14cc0d66075303a681d2c0caa0778c8330aa4e00e8107a0f0380a0328d2300d0220842908c3154083d0781c0501946918068110421484618a5c05b53c0e0280c9300d0220842908c32650153036981ccc0e9a074b032a81de320cc2a93803a041e83c0e0280ca348c03408,0xb106ce035c418b80fc1d0541b0641304414c592d417007d0b43c0e0280c8300d0258c421088335d0b43c0e0280c8300d0258c4210883357303a681cd48e9606d503bc6419855258139803f950bcc039701b620d9c06b8831701e82a0d832098220a62c96a0b803e85a1e27094264182689124294a4699ad9,0xa1904c1104317c6c41b380d71062e03b0741507a1904c11053162919c0610f3403a601b300e58078823c8701d0501c4661a462108692919c0613b23380c27a581f1398a97b052c5300d980784e928491264c5214b95540daa074d03a581c8398cc2a955036a81d340e960720e6330aa8a87950ae542cb80d,0x8831701d83a0a83d0c8260882b52e03b051b380d71062e03e06c1d0541e8641304410c5925c0760236701ae20c5c0760e82a0f432098220bd7ac4b80ec046ce035c418b80f81b0741507a190581304410c5f25c0760a36701ae20c5c0760e82a0f432098220b162c4b80db106ce035c418b80d81b0741507,0xf62035c01e0a0ec1e070160681207418462194521ac9701d828d9c06b8831701d83a0a83d0c8260882c5ec160236701ae20c5c07c0d83a0a83d0c826088228be52e2d9717338b9715e532cc526ca5334b14c2e05807a4680b00ec8d01601ec406b8033011e2c0f816068120741886a118693d805825c06b,0xdb106b8831701f42d0c8250e2220a62c558039c01d880d70078283e0581c06812074184621985219cac41cb80d71062e03e07a16864128711104317aac41cb80d71062e03e85a1904a1c44414c58bd83896268952a5890661429850a5c0760a36701ae20c5c0760e82a0f432098220b2523388a076467114,0xe2b85c5ae00f394e781606598a481922909701d808d71062e03e07a168641604a1c44410c5eac046b8831701f03d0b4320b0250e2220862f52e03b051ae20c5c07d0b432094388882c58b158839701b620d71062e03e0581e85a1904a1c44410c5f2b1072e036c41ae20c5c07d0b43209438888298b14b80,0x51186b25c570b8b5c01e729cf02c0cb314903243212e03b051ae20c5c07c0f42d0c8250e2220862c560a35c418b80f81e85a1904a1c44410c58a5c0760235c418b80fa16864128711105ebd62700762035c01e0a0fc17078160701a0481d062148652c006b8a31711e82a0f62d8ce328d2258e0228843592,0xb13328e700762035c01e020ec1e0581a0701207418462148672c406b8033011e2c0fc1e0581a0481d0621a8461929701d808d71062e03e85a1904a1c44417af601609701ae20c5c07d0b432094220ad4e00ec406b803c041f82e0f02c0d0380903a0c4290ca5800d71462e23d0541ec5b1a46519c4b1c04,0x184621945219ab101ae00f050760f02c0e0340903a0c2310ca290cd4b80ec146b8831701f42d0c8250e2220b17b05808e700762035c019808f1607e0b83c0b0340903a0c4350ca4b80ec046b8831701f03d0b43209438888228bd5808d71062e03e07a16864128711104517a9715c2e2d7107d0b432cc525,0x340903a0c6358ca4b8ae1716b883e0581e85a196629285e89e25c0760a35c418b80fa168641287111058ac146b8831701f42d0c8250e2220b14b80ec046b8831701f03d0b432094388882f8ce239d01ce00ec406b8033401e4c0f8160681207419c6a1686509e2700762035c01e0a0ec1e0581c06812074,0x4b80ec046b8831701f02c0f42d0c8250e2220be5a00e700762035c019a00f1647e8ba3c0b] = true := by decide +kernel
def p0_18 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,12),(6,15),(8,10)], x0 ++ [(7,8),(9,10),(9,13),(6,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 22 13 p0_18 [0x6c41ae20c5c0760c82d094220ad5b04b82ec142661529c01ac08d7006a0ea2a8f0350e0280c03408429088318cc03aa01cd00db04780a02a0cc2c098268c4210b95580e6c06d023c050150581304d1884216a9b01b408f0140541604c134621085aa58172e03c050150581306210860c142581760a1330a1,0x62e03b0641684a1105ebd82b00738036c01ae00f0607e0b83c0e0340b0240c4290ca4b88db146b8a31711e82a0da378ca3c8b62588a210d64d8ae5c570b8b46c5ef2bcdb32cc5334c91484d80e5c06d8835c418b80e81b0641205a1284410c5ea5c06d8835c418b80e81b0641205a1284410c5ea6c072e03,0x31701d8320b4250882c558039c01b600d70078083b04c1e06814058120621486525c46d8a35c518b88f41506d1a46519c5b12c451186b26c572e2b85c5a362f394e6d9966299a6486426c072e036c41ae20c5c07c0d8320b425088218ad4b80db106b8831701f0360c82d094220862b536039701b620d710,0x2e03a06c1905a128441145ea5c06d8835c418b80e81b0641684a1104517a9b15cb8ae17168d8bb66598a6695a6a51d600e7006d8035c01e020fc1e06814058120611885219c9c01b600d70066023c541f83c0d02c090310d4230c94d80e5c06d8835c418b80ec1905a1284417af581589b01cb80db106b88,0xdb006b8033401e4a0f81a058120671a85a194278ac01ce00db006b803c181d83c0e0340b0240c2310ca290cd4e00db006b803c181d83c0e0340b0240c2310ca290cd4d80e5c06d8835c418b80ec1905a1284415af58b011d600e7006d8035c019808f1507e0b83c0d02c090310d432936039701b620d7106,0x1ae20c5c074090360c82d094220be5a00eb00738036c01ae00cd0078b23b44d1e0681604818c6b1949b15cb8ae17168d8ba0481b66598a6697a2789b01cb80db106b8831701d8320b4250882b52e036c41ae20c5c0760c82d094220ad4d80e5c06d8835c418b80e81b0641684a1105f19c473a03ac01ce00,0x26c072e036c4] = true := by decide +kernel
def p0_19 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,12),(6,15),(8,12)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(8,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 22 9 p0_19 [0x1284414c56ac186b8831701f4320b425088298ad4e00ec406b803c041f42d0f0340a0240e8308c4230a43293803b101ae00f0607c0e0340903a0c2310cc290c55880d70078303e0701a0481d0611886614862a5c0760235c418b80e81e8641284410c5ea5c0760c35c418b80fa1904a1105315af589c05a1,0x12e03b011b808f1047e0b834090380a02a0d2310843094e039701d808dc047e0b834090380a02a0d231084308b80bc045f82e0d0240e02a0f02c0982a88a2e5d012e03b011ae20c5c0740903d0c82d094220862f560235c418b80e81207a1905a1284410c5ea5c0760c35c418b80fa1905a] = true := by decide +kernel
def p0_20 : AtlasEntry := (16, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,12),(6,15)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(8,10),(8,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 22 16 p0_20 [0x62e03d07a1904c110572d82a606d303b191d328ec1cc661526981d8c8e994760e6330a95700db8074c039601e320e65078823c8701405419869188421a4a981b4c0ec6474ca3cc54b14270070323ac71144551644d1106310c62a064758e2288aa2c89a220c6218c559280cd310b5244b51b458330a1720,0x601c8e0e13078823c87014054198691884219aa471b238e84c798a96282385408f014054188581306310c5ab014054188581306310c5aab106d883ae01b700e5c0670831701e83d0c8260882c8d883ae01b700e5c0760c367019c20c5c07a0f432098220862b9ec158836c41d700db8072e03b061b380ce1,0x80e5c0760c36701a780c5c07a0a832098220862b9ec158836c41cf80e5c0760236701a780c5c07a0a83209026088218be5b05238d91c74263b07319854991c74263b07319854aac06d603ac41cf80e5c06d8836701a780c5c07a0a832098220a62b94c036601c8e0e13078823c87014054198691884219a6,0x8210a4230c95020f41e070140651a4601a044108521186497017d4f0380a0324c034088210a4230c58c08385620db1073e039701d830d9c069e031701e82a0c8260882b958836c41cf80e5c0760236701a780c5c07a0a8320982208a2f82b158836c41cf80e5c069e031701e82a0c8260882c558836c41cf,0x89701e0280a832cb0260c4210c14cc0d66075303a681d2c0caa0778d8330aa4e00e8107a0f0380a0328d2300d0220842908c3154083d0781c0501946918068110421484618a5c05b53c0e0280c9300d0220842908c32650153036981ccc0e9a074b032a81de360cc2a93803a041e83c0e0280ca348c03408,0xb106ce035c418b80fc1d0541b0641304414c5731417007d0b43c0e0280c8300d0258c421088335d0b43c0e0280c8300d0258c4210883357303a681cd48e9606d503bc6c19855258139803f950bcc039701b620d9c06b8831701e82a0d832098220a62b98a0b803e85a1e27094264182689124294a4699ad9,0xa1904c1104317c6c41b380d71062e03b0741507a1904c1105315a919c0510f3403a601b300e58078823c870140541c4661a462108692919c0513b23380a27a581f1398a97ac5305300d980784a12a4b1264c5214b95540daa074d03a581d8398cc2a955036a81d340e960760e6330aa8a87950ae542cb80d,0x8831701d83a0a83d0c8260882c52e03b061b380d71062e03e06c1d0541e8641304410c5725c0760236701ae20c5c0760e82a0f432098220bd7b04b80ec046ce035c418b80e81b0741507a190481304410c5f25c0760c36701ae20c5c0760e82a0f432098220ad5b04b80db106ce035c418b80c81b0741507,0xf62035c01e0c0ec1e070160681207418462194521ac9701d830d9c06b8831701d83a0a83d0c8260882b5eb160236701ae20c5c0740d83a0a83d0c826088228be52e2d9717338b9715e532cc526ca5334ad4c2e05807a4680b00ec8d01601ec406b8033011e2a0f816068120741886a118693d605625c06b,0xdb106b8831701f42d0c8250e2220a62b558039c01d880d70078303e0581c06812074184621985219cac41cb80d71062e03a07a16864128711104317aac41cb80d71062e03e85a1904a1c44414c56bd63896268952a60b0661429850a5c0760c36701ae20c5c0760e82a0f432098220ae523388c076467118,0xe2b85c5ae00f795e781606598a481922909701d808d71062e03a07a168641204a1c44410c5eac046b8831701d03d0b432090250e2220862f52e03b061ae20c5c07d0b432094388882b56c158839701b620d71062e03a0481e85a1904a1c44410c5f2b1072e036c41ae20c5c07d0b43209438888298ad4b80,0x51186b25c570b8b5c01e729cf02c0cb314903243212e03b061ae20c5c07c0f42d0c8250e2220862b560c35c418b80f81e85a1904a1c44410c56a5c0760235c418b80fa16864128711105ebd82700762035c01e0c0fc17078160701a0481d062148652c006b8a31711e82a0f62d8de328f2258e0228843592,0xad3528e700762035c01e020fc1e0581a0501207418462148672c406b8033011e2a0fc1e0581a0481d0621a8461929701d808d71062e03e85a1904a1c44417af581589701ae20c5c07d0b432094220b14e00ec406b803c041d8260f02c0d0280903a0c4290ca5800d71462e23d0541ec5b1a46519c4b1c04,0x184621945219ab101ae00f060760f02c0e0340903a0c2310ca290cd4b80ec186b8831701f42d0c8250e2220ad7ac5808e700762035c019808f1507e0b83c0b0340903a0c4350ca4b80ec046b8831701d03d0b43209438888228bd5808d71062e03a07a16864128711104517a9715c2e2d7107d0b432cc525,0x340903a0c6358ca4b8ae1716b883a0481e85a196629285e89e25c0760c35c418b80fa168641287111056ac186b8831701f42d0c8250e2220ad4b80ec046b8831701d03d0b432094388882f8ce239d01ce00ec406b8033401e4a0f8160681207419c6a1686509e2700762035c01e0c0ec1e0581c06812074,0x4b80ec046b8831701d0240f42d0c8250e2220be5a00e700762035c019a00f1647689a3c0b] = true := by decide +kernel
def p0_21 : AtlasEntry := (17, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,15),(6,16),(13,1)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(6,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 22 9 p0_21 [0xa52a55116a033501e2c8d980780a03a0a8398c2348b91a80f1646cc03c0501d0541cc611a45cab046d8239711d820d304706a30c11ea3c0b0380a0340843294e238351d020d34461a23e058194701406014862a0d4740834d118688f8160651c0501805218aa5c5c182cd407a0a8308b913860280c5348b5,0x56a0db5074b036581e028e9946cca38301aa56a0db5074b036581e028e9946cca38301aa7a85388d9c4740835c51f02c0ca380a03008a290c53388e8106b8a3e05819470140601145218ab501cb00cd4073283c5118600d9807c8b2380a03a0a83a8ca310d252c0d960780a3a651b328e0c0794] = true := by decide +kernel
def p0_22 : AtlasEntry := (17, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,15),(6,16),(13,2)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(6,12),(13,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 22 9 p0_22 [0xa52a551168033401e2c8d980780a03a0a8398c2348b91a00f1646cc03c0501d0541cc611a45cab446da239711d820d344706a30d11ea3c0b0380a0300a43294e238351d020d30461823e058194701406810862a0d4740834c118608f8160651c0501a04218aa5c5c1a2cd00780a0348b90b8682a0c5308b5,0x5680db4074b036581d328d9947a0a38341aa5680db4074b036581d328d9947a0a38341aa5a85388d9c4740835c51f02c0ca380a03408a210c53388e8106b8a3e05819470140681144218ab401cb00cd0073283c5118680d9807c8b2380a03a0a83a8ca210d252c0d96074ca36651e828e0d0794] = true := by decide +kernel
def p0_23 : AtlasEntry := (17, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,15),(6,16),(13,3)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(6,12),(13,1),(13,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 22 15 p0_23 [0x74150631ac6210862a58078c83994186a8f014074150631ac6210862ab196858b02c5e1284e92a4c334cb93b85708e600732a3f85e1c4511d455180681106310c652f14789839941e0280e82a0c6358ae3108431589839941e0280e82a0c6358ae3108431580a03a0a8310e330cb92386328ceb2aca9534,0x220d24b00f715c7014074150631ac6210862b622584732a33801f42d0e2288ea2a8c0340a8318863494b0b6585cca0f01407415071986629222b80780a03a0a8310c2348d4250b960280e82a0c4308d2350942e556236b11d608ec64740a30b11f22c8e2288c234886298ca5b00e58078c83994186a8f014,0x8390c2348b94caaf19467595654aa21223014074150719865aab1073003b801cb00fe1787816070140601a04410852150652ac56d62bae05e1284e92a4c530cd3354953293212c039941ee2b8e0280e82a0c6358c4210c54ca0f715c7014074150631ac621086296007d0b43c0b0370e0280c8300d0230ac,0xc334cb93b85708e600732a30301bc388a23a8aa300d031886338d19d2e245f32a3c4511d4551886a1586310c64a030780a03a0a838cc32e48e188a23a8aa38cc33152c0399419c28f91647014074150631ac5718842194ac11c8c0cac46898304c1e0280e82a0e4308d22e523032b11a260c130780a03a0a,0x67083e0581c4511d4551886a1586310c6b29616cb0b9951e2288ea2a8e330cc92485700e0306898304c1e0280e82a0c2348b94060d13060983c0501d054184691726b11de08fc6473623a0518d88f916471144611a44314c67258478ca3995186a0f114475154621a86310c64af1968d8b06c5e1284e92a4,0xc2348802808a3295c03a601c8c0c6c4780a03a0a8390c234886298b95300e46063623c0501d0541c8611a44314c5ca581784a13a4a9300d0314853155112c239951ec2b0e2288ea2a8c4350c6218ca3808e8647b8ae3d8b6398a6338c6358822888e3594e2b6715ce02f194675956609a26390e64b642654,0x1707114475154621a85618c431acae11b708e654788a23a8aa38cc3344741530b6985d300f014074150719865cae14789839941fa2e8e0280e82a0c6358ae310843495c2b6e15e328ceb2aca14382384e00f114475154601a06310c62b114475154601a06310c62a710730235811ec2b0f22c8e2288cc328,0x59826898e43994d9049dd400d0f225d400d0fa705eb82e0d17d4e1284e92a4c4350c5214ca3202d4c87a505a990eca0b5321eb60753036981adc0d54e42242a5d6d2ebb175f22c8e2288d10505700db80784a13a4a930cd3218a62e4ee15c236e11d308e600732a3c4511d4551806818c431a4c4d1cca8fc,0x5214b92e00c4c07e0b83d0f02c0e0280c8300d031084220d65888e1307e8ba380a03a0a8388c2310843468e1588b6c45d822f89627094250a1c2b106d883b801d8c8e8147c8b2388a2308d2218a63489750036c5f5a839c4186a0f61e85a1c852198621a84014046194225d400dafa715c1aafb9c6519d65,0xc5214ca4e20dc007b0ac3d0b4390a4330c435092200a0230ce9c84484e20e6146e003d8561e85a1c852198651886a10050118671242b806dc03a601e0280e82a0c234886298b93700e980780a03a0a8308d2218a62e5622384c1e088fd17470140741507118462108692b806dc03a601e1284e92a4c2348c,0x4e20dc007b0ac3d0b4390a4330c4350802808c3294e2b6715ce02f194675956661826898e43994d90a705b382e7107098b7001e1284e92a4c4350] = true := by decide +kernel
def p0_24 : AtlasEntry := (17, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,15),(6,16),(13,10)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(6,12),(13,1),(13,2),(13,3)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 22 13 p0_24 [0x9724705801c088f81607014064180681884211064a0447c0b0380a0320c0340c4210883253003b041e83c0b0380a0348ca300d0220842908c338b003e8789627094264182689124294a46992a601b002f01407415062184691526310c5cba425807408bc0501d0541c4611884218b168a045f12c4e1284a9,0xd0220c6218cd5300f014074150621c661972470c0501d0541846916aa601f42d0e0280e82a0c4308d2318862e8d323ac11d820e81460523ec7916471144611a44314c6b10196a0cbf65d9c2509d254986699727706991d308e600703230691f6388a23a8aa300d031886359034bf65d9c0501d0541c661,0xe044780a03a0a8330e2308c4210c65608ec10740a3ac7916471144611a44314c4619ab041d028eb1e4591c4511846910c5311866ab04680cb5065e1284e92a4c334cb93b85888e13070223f45d1c0501d0541c4611884218ca611cc00e064758e2288ea2a8c0340883188633530038191d6388a23a8aa3,0xa4228ca4b00e044780a03a0a8388c2310843167114e0b6705cb00e044790e1284e92a4e2308c5214c652e0d9707d4b53c4b1398e1284a14444e00cf00740836191f62d8f02c0e0280c0340842908a3289114c03ac11e0280e82a0c4308d2318862e55823c0501d054188611a46310c5cab506da83b601cb,0x4b00e044780a03a0a8388c2310843193803a041f42d0f02c0e02809c318c0340842908a3292c038111e0280e82a0e2308c4210c5a444e00e8107d0b43c0b0380a0230c6300d021] = true := by decide +kernel
def p0_25 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,15),(6,16),(13,17),(13,18),(14,1)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(6,12),(13,1),(13,2),(13,3),(13,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 22 7 p0_25 [0x60831711ea2a8f02c0e028096300a43356a039701d888cd40732830c01b380f91647014074150651b4621a4a5c1b2e0f01474ca36651c180f294a50a2629716cb8b85c5e0280d22e556036b01d3a8d9d471603dc571ec5b154ab01b580e9746cba3a651b328e0c0684d603a5d1b2e8e9946cca38301a13b8,0x2b506da83a5c1b2e0f01474ca36651c180d12b506da83a5c1b2e0f01474ca36651c180d13d025c4760831711ea2a8f02c0e028096300a4335] = true := by decide +kernel
def p0_26 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,15),(6,16),(13,17),(13,18),(14,2)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(6,12),(13,1),(13,2),(13,3),(13,10),(14,1)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 22 7 p0_26 [0x60831711ea2a8f02c0e0280963408433568039701d888cd00732830d01b380f91647014074150651b4421a4a5c1b2e0e9946cca3d051c1a0f294a50a2629716cb8b85c5e82a0c22e556836b41d3a8d9d471683dc571ec5b154ab41b5a0e9946cca3a5d1b2e8e0d0684d683a651b328e9746cba38341a13b8,0x2b406da03a5c1b2e0e9946cca3d051c1a0d12b406da03a5c1b2e0e9946cca3d051c1a0d12d025c4760831711ea2a8f02c0e02809634084335] = true := by decide +kernel
def p0_27 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,15),(6,16),(13,17),(13,18),(14,4)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(6,12),(13,1),(13,2),(13,3),(13,10),(14,1),(14,2)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 22 10 p0_27 [0xc6358c4210ce52e2d97173283986e1c0501d0541c66199c398ac41ce00e58077803e0581c050180681104214854192ac41ce00e58077803e0581c05018068110421485418b288ac41ce00e58077803e0581c050180681104214854194af05e1284e92a4c530cd335495314f114b8365c1e328ceb2aca1438,0x2c8e0280e82a0c6358ae310843494b8365c1ccaaf19467595650a260e629806cc03c0501d0541c661972ac41ce00e58077803e0581c050180681104214854194ac41ce00e58077803e0581c05018068110421485418a9c01cb00ef007c0b0380a0300d022084290a83152e039941cc370ee2b8e0280e82a0,0x2603a0418180c4c07c0b0380a0300d0210a43195883bc01ce00e4c07408303018980f816070140601a042148652b10778039c01c980e810606031301f02c0e0280c034084290c59445620ef00738039301d020c0c062603e0581c0501806810852194788a5c5b2e2f1144751547198666a5c0732833c51f2,0x198621a849100501186b5682a82714730836001ec2b0f42d0e4290ca330c4350802808c3587414c236611cc00f114475154601a06310c66998473003c4511d4551806818c4319a9c11cc20d7047b0ac3c8b2388a2328cc308d2200a0228d25308d98472e0bc2509d2549806818a4299a898ac41de00e7007,0x26106c003d8561e85a1c852198621a840140461a4a615b30ae60178ca33acab330c1344c721cd27505302d9817308384c5b000f094274952621a86290a6926106c003d8561e85a1c852] = true := by decide +kernel
def p0_28 : AtlasEntry := (19, e0 ++ [(5,11),(5,12),(7,13),(9,14),(6,15),(6,16),(13,17),(13,18)], x0 ++ [(7,8),(9,10),(9,13),(6,11),(6,12),(13,1),(13,2),(13,3),(13,10),(14,1),(14,2),(14,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 22 14 p0_28 [0x90b93294980893b5f30112e3b5f6d83a041ed20f816070140601a04214862ca2293011276be60225c76bedb074083da41f02c0e0280c034084290ba328f114980893b5f30112e3b5f104dc93b5f6d83a041b3a8f6907c0b0380a0300d0210a43281114ceb6675f22c8e2288cd04c61284e92a4c334cb93b8,0x25d05020f81607014061180681644214849193288a4e2019daf8808971dafa041b3c8f9b07c0b0380a0308c034084290ca0445820e8147c8b2388a2308d2218a63363314980893b5f30112e3b5f6d83a041ed20f816070140601a04214863293011276be60225c76bedb074083da41f02c0e0280c0340842,0xd0210a43154083e0581c05018463180681644214849195488a641d820e800782038141b8398e431084290923494832cb81d90659703c1822c807a6d1d2e0d9706408c2e8a27d0520cb2e07641965c0f06123401e9b474b8365c1b4260ba2899414832cb81d90659703c1848b007a6d1d2e0d970650882e8a,0xb2210a4248c58c8527200ced7c8044b8ed7d020d9e87cd83e0581c050184601a042148630242c10740a3e4591c4511846910c5319b298a041f02c0e0280c2300d02c88429092328806b5035e1284e92a4c230cd3329600ba0558182f996671946619a64290e539a5490790b045d020f0417c0b0380a0300,0x2318c0340b2210a4248c6a485520ec1074003c101c0a0cc1cc7218842148491a4a419a5c0ec8334b81e0c116403d368e9706cb832046174513e8290669703b20cd2e0783091a00f4da3a5c1b2e0da1305d144ca0a419a5c0ec8334b81e0c245803d368e9706cb832844174512e828107c0b0380a0308c034,0x76b83a5c1b2e0f094274952512902c10740a3e4591c4511846910c5319aa051f22c8e2288c234886298cd5020f8160701406118068164421484918c4035a81af094274952611866998cb005d02ac0c17ccb338ca330cd32148729cd2a443c45822e8107820be0581c0501806810852192a041f02c0e0280c,0x30c994c4e00e8107a0f02c0e0280ca348c034088210a4230ca2e02fa9e0581c050192601a0441085211862c664dc29706cb83b045f12c4e1284a143854e0da7076b83a5c1b2e0d12a706d383b5c1d2e0d970689e81538369c1dae0e9706cb83c250944c40a9c1b4e0ed7074b8365c1e1284a25a054e0da70,0xa4c2348b92e00fa1687816070140641806812c62108441a49c01c098e81068863d07816070140601a044108521186317007d0b43c4b1384a1320c134489214a5234d16d04b80f014074150659c4611884219a9c01d020f41e0581c0501946918068110421484618c5c05b53c0b0380a0324c034088210a42,0x140649806811042148461932989701e088ed1c0501d0541c4611884219ca041ae02f49ea78160701406498068110421484618b198a605b302e5c078223c8701407415071184621086729606cb03ea5a9e2589c250952a989801b8c8ce007d8b63c8b2388a2328c2348862988a3487314c036601e1284e92,0x205400e600760837051f22c8f02c0e0280c0340a821088228d29a052c42c5380d9c072e03b151ae20c5c07a0a8388a2320943a8882c82b14c036601e0280e82a0c2348b93300f014074150611a45ca5c078223c0501d0541c4611884219c9701e088fd1c0501d0541c4611884219ca041ae02f496a781607,0xa4228d29a05380d9c072e031701e82a0e1284c83a494220ad52c0d960784a1250aa5600e700740836061f22c8f02c0e0280c0340a821088228c69285600e700740836051f22c8f02c0e0280c0340a821088228ca8a852e0d970784a1350a15400e600760837061f22c8f02c0e0280c0340a821088228cea,0x23c0b0380a0300d0210a4228c69285600e700740836051d43c8b23c0b0380a0300d0210a4228ca8a85380d9c072e035c418b80f415070942641d24415aa58a5c1b2e0ec41750e1284a25400e600760837061d43c8b23c0b0380a0300d0210a4228cea205400e600760837051d43c8b23c0b0380a0300d021,0xa832094220822c8af0ce038d01cb80ec946b8831701e82a0c8250ea220822c84f14e036701cb80d71062e03d0541904a11056bd629c06ce039701d882d71062e03d0541c2509904a1d244164a701b380e5c06b8831701e82a0e1284c8250882b58b14b036581d4384a13a4aa5600e700740836061d43c8b,0xe03a074150509904a1d244184a701b380e5c076063a031ae20c5c07a0a832094220822c8b00ce034d01cb80ec946b8831701e82a0c8250ea220822c85014e036701cb80d71062e03d0541904a11056c1629c06ce039701d882d71062e03a074150709904a1d24417ca701b380e5c076063a031ae20c5c07a,0x14e036701cb80d71062e03d0541904a1105729c06ce039701d882d71062] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 21 r0 [0x5f1b40b626815c2d12e23944ca513214c27b1004b5204b88e5132c3011c21ad003f5204b88e5132b30d25494a0ec1b81c34150611a45a83313405e168d480ac13b0c023598692a4a903e06d661a4a92850a1491a4a92740b81361801eb30d25494a02d491a4a928403803598692a4a9692a4a552041c1515,0xe61bc8e03589c0670b860280e82a0c2348b5203a0a8308d22d431a9a0] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 22)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j) ∧ (∀ e ∈ e0, e.1 < 11 ∧ e.2 < 11 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x0, e.1 < 11 ∧ e.2 < 11 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end W3NCCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro V G _ _ hmin hcyc hpat
  by_contra hlt
  have hn22 : Fintype.card V ≤ 22 := by omega
  have hno := W3NonCubicGlue.ring_of_walk_no4816 hcyc
  let ctx : W3NonCubicFast.Context G := ⟨fun v => hmin.trans (G.minDegree_le_degree v), hno⟩
  exact W3NCCert.ref0 ctx hn22 hpat
