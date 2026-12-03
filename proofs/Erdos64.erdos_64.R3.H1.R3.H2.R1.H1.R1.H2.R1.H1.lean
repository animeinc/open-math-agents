import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1.H1.R1.H4.R1.H1`

Closes triangle-free non-cubic minimum-degree >= 3 graphs up to `N = 24` (`25 <= |V|`) avoiding `C4, C8, C16`
using pure-Nat chunked 960-bit certificate streams (227 words across 34 leaves).

Credit: @animeinc
-/

/- Fast pure-Nat-code chunked 960-bit kernel certificate verifier for arbitrary
minimum-degree >= 3 graphs avoiding 4-, 8-, and 16-cycles (no upper degree cap). -/

namespace W3TriFreeNonCubicFast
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
                let blocked := (1 <<< u) ||| row X u ||| rn2 ||| rn3 ||| extra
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
                let blocked := (1 <<< u) ||| row X u ||| rn2 ||| rn3 ||| extra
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
                let blocked := (1 <<< u) ||| row X u ||| rn2 ||| rn3 ||| extra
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
  noTri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a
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

private theorem auto_c3_not_adj [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {k E X : Nat} {f : Nat → V} (r : Labelling G k E X f)
    {u v : Nat} (hu : u < k) (hv : v < k)
    (hrn2 : hasBit (orNeighborsSkip E (row E u) u k 0) v = true) :
    ¬ G.Adj (f u) (f v) := by
  have hk := r.hk
  rcases orNeighborsSkip_sound k 0 v (by omega) hrn2 with h0 | ⟨a, ha, _, hma, hav⟩
  · rw [hasBit_zero] at h0; cases h0
  rw [hasBit_row (by omega)] at hma
  intro hadj
  exact ctx.noTri (f u) (f a) (f v) (r.edge hu ha hma) (r.edge ha hv hav) hadj.symm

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
    let blocked := (1 <<< u) ||| row X u ||| rn2 ||| rn3 ||| extra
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
      rcases hbl' with (((hself | hxu) | hrn2) | hrn3) | hex
      · rw [hasBit_one_shl, decide_eq_true_eq] at hself
        subst hself; exact G.loopless.irrefl (f u) hadj
      · rw [hasBit_row (by omega)] at hxu
        exact r.missing hu hv hxu hadj
      · exact auto_c3_not_adj ctx r hu hv hrn2 hadj
      · have huv : u ≠ v := fun h => by subst h; exact G.loopless.irrefl (f u) hadj
        exact auto_c4_not_adj ctx r hu hv huv hnoE hrn3 hadj
      · exact hextra v hv hex hadj
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem exists_fresh_of_countAvail_lt3 [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {k E X u extra : Nat} {f : Nat → V} (r : Labelling G k E X f)
    (hu : u < k)
    (hextra : ∀ v, v < k → hasBit extra v = true → ¬ G.Adj (f u) (f v))
    (hlt : countAvail (row E u)
      ((1 <<< u) ||| row X u ||| orNeighborsSkip E (row E u) u k 0 |||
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
      ((1 <<< u) ||| row X u ||| orNeighborsSkip E (row E u) u k 0 |||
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
                let blocked := (1 <<< u) ||| row X u ||| rn2 ||| rn3 ||| extra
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
                let blocked := (1 <<< u) ||| row X u ||| rn2 ||| rn3 ||| extra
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
                let blocked := (1 <<< u) ||| row X u ||| rn2 ||| rn3 ||| extra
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

end W3TriFreeNonCubicFast

namespace W3TFNCCert
open W3TriFreeNonCubicFast
def e0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(5,9)]
def x0 : List (Nat × Nat) := []
def r0 : AtlasEntry := (13, e0, x0)
def p0_0 : AtlasEntry := (15, e0 ++ [(6,13),(6,14),(7,11)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 24 17 p0_0 [0x280c0200842c0902309c33960a32705e0a2fe97a689da569ca529825eab016d80b89c1d828f4150691c06818850a1e2b006d803b051d0360c2320803388e220c93600ec14740d8308c8200ce23888325582b6c15e139cc031cc42d5ab190ea2a8d0288c0310822c5a8aa340a2300c4208b16328cd4300a5,0x5cb11383b051cae0f816074150691c0681885122706e0a3e0581d0541e855198701a8601906215514089c1b828f8160741507a198551c06a18064188554102b046d823b0519380f5154681bc74180541005e9b04760a32701ea2a8d0378e8300a8200bd4c2e12007a1466040fb902ae40b6003c141ec3c0e,0x3a0de300a8200bd4c2e1200761466040fb902ae40b6003c141ec3c0e0280c0200842c0902309c33960a32705e0a2fe97a789da569ca529825eab016d80b49c1d828fc170791c06818850a1e2b006d803b051d0360c2320803388e220c93600ec14740d8308c8200ce23888325582b6c15e139cc031cc42e,0x41d2368c0328823308c228cd5608db04780e6304c6314c934864340c42b49383b051cae0f81607c170791c0681885112706e0a3e0581f05c1e855198701a8601b06215514049c1b828f81607c1707a198551c06a1806c188554102b046d823b0519380fd174781d06f180541005e9b04760a32701fa2e8f,0xdb8477003ac11b608e694760a36701e8378c02a0802f4dc23b801d608db04734a3b051b380f41bc601504017aa1466000ec28cc001f72255c896c1078203d07a1c852188421005a12844130692b806dc03b851d602db017338359c1d828f01a062142878ac11b608ec10748da300ca208cc2308a334d823b,0x1c8521806a184501106b29c16ce0bb051e0a2f41da569ca529826317aac05b602ec147f4bd380e1284d0310a143c5608db04780e2288e6320c628088324d823c071144731906314044192ae01b700ee147338359c1d828e5707c0b0380d0310a25700db80770a399c1ace0e5707c0b0380d0310a28205708,0x62100491184e1b4a701b380eb046d823b051e8300a8200bd5380d9c07580b6c058b80f01a87298a641405cb9e2700758036c01d820f0507f0bc380d0390c4200922309c3694e036701d608db04760a3d0601504017aa701b380eb016d80b1701e0350e5314c8280b56bc5380d9c0760235701e0a0fd1d856,0x78283f85e1c0501a072188401184e1ac9c01d600db0076083c141fc2f0e0280d0390c4200922309c368d513803ac01b600ec1078283f85e1c0501a07218840194461386d0aa29c06ce03ac11b608ec147a0c0318a8200bd3380eb046d823b051e8300c62a0802f53803ac01b600ec1078283f85e140681c8,0x13803ac01b600ec10] = true := by decide +kernel
def p0_1 : AtlasEntry := (15, e0 ++ [(6,13),(6,14),(7,12)], x0 ++ [(7,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 24 17 p0_1 [0x280c0200842c0902309c338e0a32b05e0a2fe97a689da569ca529825ea7016b80b8ac1b828f4150691c06818850a1e27006b8037051d0360c2320803388e220c92e00dc14740d8308c8200ce23888325382b5c15e139cc031cc42d5ac190ea2a8d0288c0310822b5a8aa340a2300c4208ad6328cd4300a5,0x5cc115837051cb60f816074150691c0681885122b0760a3e0581d0541e855198701a860190621551408ac1d828f8160741507a198551c06a180641885541027046b82370519580f5154681bc74180541005e97046e0a32b01ea2a8d0378e8300a8200bd4c3612007a1466040fb902ae40ae003c141ec3c0e,0x3a0de300a8200bd4c361200761466040fb902ae40ae003c141ec3c0e0280c0200842c0902309c338e0a32b05e0a2fe97a789da569ca529825ea7016b80b4ac1b828fc170791c06818850a1e27006b8037051d0360c2320803388e220c92e00dc14740d8308c8200ce23888325382b5c15e139cc031cc42e,0x41d2368c0328823308c228cd4e08d704780e6304c6314c934864340c42c495837051cb60f81607c170791c0681885112b0760a3e0581f05c1e855198701a8601b0621551404ac1d828f81607c1707a198551c06a1806c1885541027046b82370519580fd174781d06f180541005e97046e0a32b01fa2e8f,0xdb84770039c11ae08e6946e0a36b01e8378c02a0802f4dc23b801ce08d704734a37051b580f41bc601504017aa1466000ec28cc001f72255c895c1078203d07a1c852188421005a12844130692b806dc03b851ce02d701735835ac1b828f01a0621428789c11ae08dc10748da300ca208cc2308a334b8237,0x1c8521806a184501106b2ac16d60b7051e0a2f41da569ca529826317a9c05ae02dc147f4bd380e1284d0310a143c4e08d704780e2288e6320c628088324b823c071144731906314044192ae01b700ee14735835ac1b828e5b07c0b0380d0310a25700db80770a39ac1ad60e5b07c0b0380d0310a28205708,0x62100491184e1b4ab01b580e7046b8237051e8300a8200bd5580dac07380b5c058d80f01a87298a641405cb9e2b00738035c01b820f0507f0bc380d0390c4200922309c36956036b01ce08d7046e0a3d0601504017aab01b580e7016b80b1b01e0350e5314c8280b56bc5580dac06e0235b01e0a0fd1d856,0x78283f85e1c0501a072188401184e1acac01ce00d7006e083c141fc2f0e0280d0390c4200922309c368d5158039c01ae00dc1078283f85e1c0501a07218840194461386d0aa2ac06d6039c11ae08dc147a0c0318a8200bd3580e7046b8237051e8300c62a0802f558039c01ae00dc1078283f85e140681c8,0x158039c01ae00dc10] = true := by decide +kernel
def p0_2 : AtlasEntry := (16, e0 ++ [(6,13),(6,14),(7,15),(9,11)], x0 ++ [(7,11),(7,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 24 16 p0_2 [0x800f0507b0d0380a030080210b02408c270ce5608db04761232701ea2a8d0378e8380a82f5580b6c05c4e0ec147a0a8348f0300c42a54f158036c01d828e01b0641044019c47110649b00760a3806c190411006711c44192ac15b60ae09ce639906616ad589581ea2a8d0300c4208b16a2a8d0300c4208b1,0xdb05704e731cc8330b972c44e0dc14780a03a0a83d0f0350d0320c42891383b051aae0f01407415069154661e060188554502270760a355c1e0280e82a0d2330aa3c0c0310aa8205608db04761232701ea2a8d0378e8380a8280bd3608ec2464e03d4551a06f1d0701505017a985c1400fb202ac80b9292d,0x5e9b04761232701fa2e8f03a0de380a8280bd4c2e0a007d9015640549496c0078283d8681c050180401085812046138672b046d823b0919380fd174781d06f1c05417aac05b602d270760a3f05c1e47818062152a78ac01b600ec14700d832082200ce23888324d803b051c0360c8208803388e220c9560a,0x80208cc2308a334d823b041c2368ca200823308c228cd5608db04700e6318c9334c93484ac0e01885692706e0a3c0501f05c1e8781a8681b06214449c1d828d570780a03e0b83c8aa330f0300c42aa2809383b051aae0f01407c17079198551e060188554102b046d823b0919380fd174781d06f1c054140,0xd380780a03d0f0340c428a0815c236e11dc00eb046d8239a91d848d9c07a0de380a8280bd3708ee00758236c11cd48ec246ce03d06f1c0541405eb642559097250549416c1078203d06a1c852188421005a12844130692b806dc03b851d602db017338359c1d828f818062152a78ac11b608ec10708da328,0x760235701e0a0fd1d8561c8521c06a184401106b29c06ce03ac11b608ec247a0e5294e0318a82f5580b6c05d828fe97a781c25098062152a78ac11b608d580700e2288e631880220c93608d580700e2288e631880220c95700db807338359c1b828d380780a03d0f0350d0310a25700db807338359c1b828,0xc1078483f85e140681c860188591184e1b4a701b380eb046d823b091e8380a8280bd5380d9c07580b6c058b80f41b872980629505cb9e2700758036c01d820f0907f0bc380d0390c0310b22309c3694e036701d608db0476123d0701505017aa701b380eb016d80b1701e8370e5300c52a0b56bc5380d9c0,0x13803ac01b600ec1078483f85e1c0501a072180621184e1ac9c01d600db0076083c241fc2f0e0280d0390c0310b22309c368d513803ac01b600ec1078483f85e1c0501a07218062194461386d0ea29c06ce03ac11b608ec247a0e0318a8280bd3380eb046d823b091e8380c62a0a02f53803ac01b600e] = true := by decide +kernel
def p0_3 : AtlasEntry := (16, e0 ++ [(6,13),(6,14),(7,15),(9,12)], x0 ++ [(7,11),(7,12),(9,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 24 16 p0_3 [0x800f0507b0d0380a030080210b02408c270ce4e08d7046e1232b01ea2a8d0378e8380a82f5380b5c05c560dc147a0a8348f0300c42a54f138035c01b828e01b0641044019c471106497006e0a3806c190411006711c441929c15ae0ae09ce639906616ad609581ea2a8d0300c4208ad6a2a8d0300c4208ad,0xd705704e731cc8330b97304560ec14780a03a0a83d0f0350d0320c428915837051ab60f01407415069154661e0601885545022b06e0a356c1e0280e82a0d2330aa3c0c0310aa8204e08d7046e1232b01ea2a8d0378e8380a8280bd2e08dc2465603d4551a06f1d0701505017a986c1400fb202ac80b9292b,0x5e97046e1232b01fa2e8f03a0de380a8280bd4c360a007d9015640549495c0078283d8681c0501804010858120461386727046b82370919580fd174781d06f1c05417a9c05ae02d2b06e0a3f05c1e47818062152a789c01ae00dc14700d832082200ce23888324b8037051c0360c8208803388e220c94e0a,0x80208cc2308a334b8237041c2368ca200823308c228cd4e08d704700e6318c9334c93484ac0e01885892b0760a3c0501f05c1e8781a8681b0621444ac1b828d5b0780a03e0b83c8aa330f0300c42aa28095837051ab60f01407c17079198551e0601885541027046b82370919580fd174781d06f1c054140,0xd380780a03d0f0340c428a0815c236e11dc00e7046b8239a91b848dac07a0de380a8280bd3708ee00738235c11cd48dc246d603d06f1c0541405eb642559097250549415c1078203d06a1c852188421005a12844130692b806dc03b851ce02d701735835ac1b828f818062152a789c11ae08dc10708da328,0x6e0235b01e0a0fd1d8561c8521c06a184401106b2ac06d6039c11ae08dc247a0e5294e0318a82f5380b5c05b828fe97a781c25098062152a789c11ae08d580700e2288e631880220c92e08d580700e2288e631880220c95700db80735835ac1d828d380780a03d0f0350d0310a25700db80735835ac1d828,0xc1078483f85e140681c860188591184e1b4ab01b580e7046b8237091e8380a8280bd5580dac07380b5c058d80f41b872980629505cb9e2b00738035c01b820f0907f0bc380d0390c0310b22309c36956036b01ce08d7046e123d0701505017aab01b580e7016b80b1b01e8370e5300c52a0b56bc5580dac0,0x158039c01ae00dc1078483f85e1c0501a072180621184e1acac01ce00d7006e083c241fc2f0e0280d0390c0310b22309c368d5158039c01ae00dc1078483f85e1c0501a07218062194461386d0ea2ac06d6039c11ae08dc247a0e0318a8280bd3580e7046b8237091e8380c62a0a02f558039c01ae00d] = true := by decide +kernel
def p0_4 : AtlasEntry := (17, e0 ++ [(6,13),(6,14),(7,15),(9,16),(8,13)], x0 ++ [(7,11),(7,12),(9,11),(9,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 24 13 p0_4 [0x85691a07d0b4380d4320e4330a0300c42b52b034681f42d0e0350c8390cc280c0310b24ac0d1a07d0b4380d4390a02b5ab160837041e120f91a07014060188651104519a7041e120f91a07014060188651104519ab091b848f051788e0394a2318bd5828dc14720cc2a8c0310a97a85828dc14744d0288a1,0xa02f5a04aa812b2b03c06a1907214068180621545927047c8b2388e0350d02a8a02f5380bb051e0a0f6158721a27118062172e789581f12c4e4340812b56d160a37051c8330aa30082310a93828e4198551804118854a56068d03e85a1c06a1907219850180621649581a340fa168701a8641c8661406018,0x721406818062154572b047c8b2388e0340d42a8a02f5580b7051e0a0f6158721a27118062172e789581f12c4e4340812c58d13823b051e82a0f22c8e2300a234090260aa200c26240a8902cac0f0140641c8581a06018855164e809c118b80f9164711c0511a8681545017a1701f22c8e2380a2350d02a8,0x1740f22c8e2380a02f560a37051e0a0f6158721a27118062172f70c141ec2b0e1304d5300c42d558237051e82a0f22c8e2300a234090260aa200c26240a8902cac0f0140641c8581a0601885515ce80ac118d80f9164711c0511a06a1545017a1b01f22c8e2380a2340d42a8a02f5a04aa812b2b03c06a19,0x4188661727051e0a0f6158721c460190621985cac246e123d0781a079164711c05118c5017cc481512059981cc18d00c7c0c8390b0340c0310ae23c5828dc147828ba079164711804810060ac146e0a3c141ec2b0e4388c8330b98385808dc0478283a478160701a06c1446410062114441acb091b848f05,0x5848dc247c0b0340f22c8e2380a2318a02f960a37051f02c0d03c8b2388c028890260a8200c223c5828dc1478283d8561c8711806] = true := by decide +kernel
def p0_5 : AtlasEntry := (17, e0 ++ [(6,13),(6,14),(7,15),(9,16),(8,14)], x0 ++ [(7,11),(7,12),(9,11),(9,12),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 24 13 p0_5 [0x85691a07d0b4380d4360e4330a0300c42b52b034681f42d0e0350d8390cc280c0310b24ac0d1a07d0b4380d4390a02b5cb160837041e120f91a07014060188651104519a7041e120f91a07014060188651104519ab091b848f051788e0288a5318bd5828dc14760aa330c0310a97a85828dc14744d0288a1,0xa02f5a04aa812b2b03c06a1b07214068180621545927047c8b2388e0350f02e8a02f5380bb061e0a0f6158721a2711806216ad789581f12c4e4340812b56e160a37051d82a8cc30082310a93828ec154661804118854a56068d03e85a1c06a1b07219850180621649581a340fa168701a86c1c8661406018,0x721406818062154572b047c8b2388e03c0d42e8a02f5580b7061e0a0f6158721a2711806216ad789581f12c4e4340812c58e13823b051e82a0f22c8e2300a23c0b0260ba200c26240a8902cac0f01406c1c8581a06018855164d809c118b80f9164711c0511a8781745017a1701f22c8e2380a2350f02e8,0x17c0f22c8e2380a02f560c37061e0a0f6158721a2711806216af68c141ec2b0e1304d5300c42e558237051e82a0f22c8e2300a23c0b0260ba200c26240a8902cac0f01406c1c8581a0601885515cd80ac118d80f9164711c0511e06a1745017a1b01f22c8e2380a23c0d42e8a02f5a04aa812b2b03c06a1b,0x41886616a7061e0a0f6158721c460190621985aac246e123d0681e079164711c05118c5017cc481512059981cc18d00c7c0d8390b0340c0310ae23c5828dc147830be079164711805810060ac186e0c3c141ec2b0e4388c8330b58345808dc0478303a478160701a06c1446410062114441acb091b848f06,0x5848dc24740903c0f22c8e2380a2318a02f960a37051d0240f03c8b2388c0288b0260a8200c223c5830dc1878283d8561c8711806] = true := by decide +kernel
def p0_6 : AtlasEntry := (17, e0 ++ [(6,13),(6,14),(7,15),(9,16),(8,16)], x0 ++ [(7,11),(7,12),(9,11),(9,12),(8,13),(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 24 15 p0_6 [0x81806219857311b5446d6c14770ec338ac3c0ea398bc30082310aaa2c5822dc1178083e8701407290064120541084419ab041b820f050740e2288e4208ca2308a32672160237011e0a0e01c8521a86110450110629c047828380721486a184411404418ab051b828f051704e5294c630560a37051d0310a1,0x3c141d0388a2390823288c228c950a034c0761406980f33039581fc3b0ac3c0e4340c0310cc2b9885aa216b60a3f876158671e0751cc4e18041188554d62c116e08bc041f4380a039480320902a084220d15820dc1078283a071144721046511845193490a1406980ec280d301e66072b03b876158781c86,0xe07310462153350d989566259981cac0d1a07b0ac3c0e4340c0310cc2b9b312acc4b33039581a340f6158781c8681806219859396394362255889666072b038681ec2b0f0390d0300c4330ae6c44ab112ccc0e56070d03d8561e0721a06018866164d58d50b041b820f050740e2288e4208ca2308a324e08,0x30f0107c0f4380a030080320902a084220ce5080a340761014680f4502a340e66072b03d8561e0721a0601886615d598b051b828f6158781cc4118854d142c146e0a3c041f03d0e0280c0200c8240a82108834942030d01d84061a03d140b0d039981cac0f6158781c86818062198575682c146e0a3d8561,0x2c146e0a3d8561e0751cc6010462154b061b8] = true := by decide +kernel
def p0_7 : AtlasEntry := (17, e0 ++ [(6,13),(6,14),(7,15),(9,16)], x0 ++ [(7,11),(7,12),(9,11),(9,12),(8,13),(8,14),(8,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 24 17 p0_7 [0x8f91c4511c0591a048130551405eac247c8e2288e02c8d0240982a8a02f58942a250b2b03c06a19072140681806215459270476123e471144701a0481545017a9c05d828f0507b0e4290d1300c42e5cf12b03c2509c86010256ada2c146e0a3d4551826010454b542c146e0a3a051188509c14740a2310a1,0x3848f91c4511c0591a048130551405eb128544a16560780d4320e4280d0300c42a8ae5608dc247c8e2288e0340902a8a02f5580b7051e0a0f61c8521a2601885cb9e2560784a1390c0204b16344e08c5c07a0a83c8e2288c02c8d4340aa200c26012a804acac0f0140641c8581a06018855164e809c11d84,0x44a1660c72b034031e0350c8280d0300c42b890161237091e0a2e81e471144701205017ab051b828f0507b0e4290d1300c42e5ee18283c8521c2609906616aac118d80f4150791c451180591a06a15440184c025500959581e0280c8390b0340c0310aa2b9d0158237091f2388a2380b234090260aa280bd,0xe0581a0791c4511805918c541006111e2c146e0a3c141ec390a4300c8310cc2e4e0a3c141ec390a4300c8310cc2e560237011e0a0e91e070140601b06414440194621106b2c146e0a3c145d03c8e2288c0200c15828dc1478283d872148641985cc1c2c146e0a3d0781a0791c45118054164631006131285,0x581305d1405eac247c8e2288e02c8f02c0982e8a02f58942a250b2b03c06a1b072140681806215459270476123e471144701e0581745017a9c05d830f0507b0e4290d1300c42d5af12b03c2509c86010256adc2c146e0a3d4551826010454b942c246e123e0581a0791c4511c0591204c1405f2c146e0a3,0x91e0581305d1405eb128544a16560780d4360e4280d0300c42a8ae5608dc247c8e2288e03c0b02e8a02f5580b7061e0a0f61c8521a2601885ab5e2560784a1390c0204b16384e08c5c07a0a83c8e2288c02c8d43c0ba200c26012a804acac0f01406c1c8581a06018855164d809c11d848f91c4511c0591e,0x31e0350d8280d0300c42b890161237091e0c2f81e471144701605017ab061b830f0507b0e4290d1300c42d5ed18283c8521c26099066172ac118d80f4150791c451180591e06a17440184c025500959581e0280d8390b0340c0310aa2b9b0158237091f2388a2380b23c0b0260ba280bd3848f91c4511c05,0x805918c541006111e2c186e0c3c141ec390a4300c8310cc2d4e0c3c141ec390a4300c8310cc2d560237011e0c0e91e070140601b06414440194621106b2c146e0a3c185f03c8e2288c0200c15830dc1878283d872148641985ac1a2c146e0a3d0681e0791c4511805915063100613128544a1660c72b0340,0x6180641886616c9581a340fa168701a870942721406015ab68b041b820f0907c8b2340e0280c0310ca2308a344e083c241f22c8d0380a0300c43288c228d15848dc247828bc4511c07294a6317ab051b828f51546018854bd42c246e123a0481e0791c4511c0591604c1405f2c146e0a3a0481e0791c4511,0xd4551804118854b0507d0b4380d4390a42b0c0320c4330b660a0fa168701a8721485618064188661749981cac0d1a07d0b4380d4384a1390a0300ae5b860a0fa168701a872148561906616b068e85a1c06a1c8521c256180641886616c9581a340fa168701a8709427214060162c68e85a1c06a1c8521c25,0x1c8b2388a2394c52f560a370519780c81e07916471144601d06f150401840f01ec2b0e4290f2350c0320a0310b56c2b0e4290e3300c42e5cf160a370519780d81a07916471144601bc74150401840f01ec2b0e4290f2350c0320a0310b96c2b0e4290e3300c42d5af08f160a37051ea2a8c0208c42a4e0a3,0xa2288835961237091f22c8e2288e0280bd5822dc1178283d8561c8521a2601885ab5e265061e03c076158721486a180641406217499418780f01d8561c8521a860190501885a83c0780ec2b0e4290d4300c8280c42d532830f01e03b0ac390a4350c0320a0310ba4ca0c3c0780ec2b0e4290d4320a02d60d,0x60190621985b2560780a03c4b1384a1390d0300812b56d161237091f22c8e2288e0318a02f4e123e4591c4511c0631405eac046e023c111f02c0e0280d0360a2320803288a220d65848dc247c8b2388a2380a02f5608b7045e0a0f6158721486898062172e78b011b808f0447c0b0380a0340d8288c8200c,0x60a0f0140761587214860190621985b1c0478223d0541e0581c0501806c1905110065114441bcc141e0280ec2b0e4290c8330b583460280ec2b0e4290e1300c8310cc2d92b03c0501e2589c2509c86818040962c68c0501d8561c8521c2] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 12 r0 [0x1f03704005dc8009b50319466014a03d89005ad2319466813a01d87001ace2c146e0a3c4731327051e239899] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 24)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ e0, e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x0, e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_0
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_1
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_2
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_3
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_4
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_5
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_6
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k0_7
def e1 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(6,9)]
def x1 : List (Nat × Nat) := [(5,9),(7,9),(5,10),(7,10),(5,11),(7,11),(5,12),(7,12)]
def r1 : AtlasEntry := (13, e1, x1)
def p1_0 : AtlasEntry := (16, e1 ++ [(5,13),(7,14),(6,8),(8,15),(10,13)], x1)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_0 : verifyLeaf 24 15 p1_0 [0xc170681d8641406018859270478303f05c1f45d1e4781aa70172a6460980ecc8c1301e9607e0b83b0a0300c42b5c916d160237011e0a0fc170781806114855100441827011e0a0fc17078180611485510044182b051b828f050750c02c8a0260902f4e0a3c141d4300b228098240bd5828dc14784d2300a9,0xa03b0f82e0d0320a2300c42ca6b18303a07c1707d174791e070140511205ca81f05c1f45d1e4781c050144481729606c040f50360a01da06c1403d230360079c01e020f81a05a1407010058120541184419cd88556215a581ec3e0b8294c0310ad638792e4f82e0dd390a5532304c0766460980f4b03c07,0xb03d87695a7c17068190511806215ab70f25c9f05c1c86e94aa6460980ecc8c1301e960780f82e0d03b0c8280c0310ae5608f0607e0b83e8ba3c8f0380d52e54c8c1301d99182603d2c0fc170761406018858b9231a2960780a03b0f82e0c1294c0310ae52c0f0140761f05c1a0641446018859516296078,0x320b552c0f0140761f05c1825298062164a581e0280ec3e0b8340c8288c0310aea3052c0f0140761f05c1a06414460188574d83060740f82e0fa2e8f23c0e0280a2240b9503e0b83e8ba3c8f0380a0288902e52c0b8081ea05c1403b40b82807a4605c00f3803c041f0340b4280e0200b0240a8230883394,0x81da1b06103b820db007e0b8380c0340e2280a82a898354d0d83081dc106d803f05c1c0601a071140541544c1aac48a581f02c0e43c8b23e0b8340c8300c42c950b83081da1706103d820d7007e0b8380c0340e2280a82a898354d0b83081ec106b803f05c1c0601a071140541544c1aab48c281f02c0f1,0x701f05c1f45d1e478140511205d36215588569607b0e43e0b8340c8300c42b98e1b10aac42b4b03d8721f05c1a06418062164b70c87c9727c17052a99182603b32304c07a581e0390f82e0d03b0c8300c42b9612b7095e0c0f01f05c1f45d1e478172e48a581f02c0e43c8b23e0b8340c8300c42b950d83,0x18303a] = true := by decide +kernel
def p1_1 : AtlasEntry := (16, e1 ++ [(5,13),(7,14),(6,8),(8,15)], x1 ++ [(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_1 : verifyLeaf 24 16 p1_1 [0x98500ed4130a01e70076083c141e82a0d4300d0280802488c220c60b80f41f05c1e06e1486a1a4681905416ad07c170781b8521a8691a0641505aa9607bcaf3e0dc304c92b569160237011e0a0e01905218441100441827011e0a0e0190521844110044182b051b828f050700c9208bd5828dc14748a97a8,0xa020092230883181e03d0691f05c1e06e1486a1a0641505aa9617b8ae3e4dd300c8364cd344941e4b93e0e2304a55504c28076a098500f58037041e0a0f41506a1806814040124461106306c07a0f82e0f0370a4348d4340c82a0b5683e0b83c0dc290d2350d0320a82d54b03de579f06e18264962c48aa0,0xd821ea181b003b430360077041e0a0e81a86015050100491184418cc68a5845c10ecb08b821ea1817003b4302e007b041e0a0e81a86015050100491184418cb68b091b848f715c7c1e4781806418841100689c247b8ae3e0f23c0c0320c42088034554330a01da8661403de00ec106e083c141a8340d4300,0xa834080220c2638702c0d0390f32cca4304b82b569160837041e088f81606019052140651144c1927041e088f81606019052140651144c192b051b828f0507c8b2300902f5608b7045e140f2148681985ab5e2c146e0a3a4601527051d2300a96140f4150691f05c1e06e148681906616ca5846c10ecb08,0xd9258702c0d0390e72e0a53608d6c07a0ec2b0fa380f22c8a0340d42a0902e99882f950ae5429950a74a28b80d6c078283f070140601906815040110612dc38160681c879966521825c162c485c11ab80f41d8561f4701e459140681a8541205d33105f2a15ca8532a14e9451b01ab80f0507e0e0280c032,0x3816072148681906616aa581f82e0f12c4c1320a5300c42b56d160a37051e0a0f9164601044817a7051e0a0f9164601044817ab091b848fd1747c1c079164501806419c411006d2f0614103d0783080760f06100fe003b001b800f040790e0280c0200a8240b022094349c4b1344e53c8b2294c02e4d9334,0xa6018858b1a270478303a0701f45d1e4591e0501a8511205d3512554496580740f82e0f0300e2360822a890200883498e190d03e0b8304cd290a54e00ec1078283d07816068180541c8501006e13046110653460551816960780e43e0b83b0c8280c0310b2b484e08ec2578303c07d17479164781405cb92,0x50a2240ba6a24aa892cb00e81f05c1e0601c46c1045512040110692dc321a07c170609486694aac01b820f0507a0f02c0d0300a8390a0200dc2608c220ca68c0aa302d2c0f01c87c17076190501806215d690ac11b84af060780fa2e8f22c8f0280b9724702c0e4290d0320cc2d54b03f05c1e2589826414,0xb0350c0390a02008c220c95820dc1078283d0541e0581a8601c850100491184419cb041b820f0a1794a5390d1324b2160837041e0a0f4150781606a180721404012446110672c156e0abca529a6601b266992390c281f02c0e4290d0320cc2d5c0b0390a4340c8330b55608f060740e03e8ba3c8b23c0a03,0x5820dc1078283d0541e0581a8601c85010046110672c156e0abca529a6601b26699c398b041b820f0507a0a83c0b0350c0390a02008c220c93820f0507a0a83c0] = true := by decide +kernel
def p1_2 : AtlasEntry := (16, e1 ++ [(5,13),(7,14),(6,15),(8,13),(8,15)], x1 ++ [(6,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_2 : verifyLeaf 24 11 p1_2 [0x641b8601885732a32115a581f83c0b0390e2340d8320dc300c42c975160837041e0a2fc170709a26094a4c992b051b828f8160721a46c153250b041b820f0247d0d0300c82909031888314e083c091f4340c0320a4240c6220c5580adc0578283a47197ab025b812f060748e3288912d560cb7065eb360a5,0xb041b820f0147c0b03e0b83a8d0300a4200c6220ca5828dc147c0b0390d0348d8300a93828f8160721a0691b060152c141fa2e8e0340c0320a0290b826080220d66422b4b03f078160721c4681b0] = true := by decide +kernel
def p1_3 : AtlasEntry := (17, e1 ++ [(5,13),(7,14),(6,15),(8,13),(8,16),(16,6)], x1 ++ [(6,8),(8,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_3 : verifyLeaf 24 10 p1_3 [0x69c03c8681906015b158b801eb00e5807c0b0380d0320e2288a02e09824080220da52c0d96076b039a41a700f21a2681906e1806215ae58b031b818e80c782831131d0348c0330bd3818e80c782831131d0348c0330bd5808dc047828ba671182b065b832f060748c838ca2244b5489ad3807606b7035a5,0x27046b823b801eb00f0647c0b0380d0320ca358c4240ba52c0d96076b039a41a700f21a0641b86018856996076b039a41a700f21a0641b86018856a9606cb03b581cd20d3807a0e4340c8370c0310b25c00d1347c0b0380c0320a0260803154b036581dac0e69] = true := by decide +kernel
def p1_4 : AtlasEntry := (19, e1 ++ [(5,13),(7,14),(6,15),(8,13),(8,16),(16,17),(16,18),(9,11)], x1 ++ [(6,8),(8,15),(16,6)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_4 : verifyLeaf 24 8 p1_4 [0xf41e0581c86918068198541545e99c07a0f02c0e4348c0340cc2a0aa2f54b08d821d9611b043d380d9c06ae03e4741c464160681c06a15048174a91b0514ed2360a29e570760a3d07a96a69152c78a689601f82e0f2300c8398a02089820088335e0b83c8c0320e62808226080220cd792e4d0304c9300ad,0xa701b380e824740e83c0b0390d2300cc2a0be789aae26ad380d9c06b8235701e03a0e2320b0340ca2a0902e98f1ab0aaac2b4b03a981b4c0f140790d03a8c8300c42c940f52d4e93acab354c92f44f14e0367018b80f41906a1a4511505aba655699569606cb03a981b4c0e81d46418062164a701b380] = true := by decide +kernel
def p1_5 : AtlasEntry := (19, e1 ++ [(5,13),(7,14),(6,15),(8,13),(8,16),(16,17),(16,18),(9,12)], x1 ++ [(6,8),(8,15),(16,6),(9,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_5 : verifyLeaf 24 8 p1_5 [0xf41e0581c86918068198541545e9ac07a0f02c0e4348c0340cc2a0aa2f54b08b821d96117043d580dac062e03e4741c4641a0581c06a15048174a9170514ed22e0a29e5b06e0a3d07a96a69152b78a689601f82e0f2300c8398a02089820088335e0b83c8c0320e62808226080220cd792e4d0304c9300b1,0xab01b580e824740e83c0b0390d2300cc2a0be789aae26ad580dac06d8231701e03a0e2320d02c0ca2a0902e96f1ab0aaac2b4b03a981b4c0f140790d03a8c8300c42b940f52d4e93acab354c92f44f156036b018d80f4190691a8511505aba655699569606cb03a981b4c0e81d4641806215cab01b580] = true := by decide +kernel
def p1_6 : AtlasEntry := (19, e1 ++ [(5,13),(7,14),(6,15),(8,13),(8,16),(16,17),(16,18),(9,14)], x1 ++ [(6,8),(8,15),(16,6),(9,11),(9,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_6 : verifyLeaf 24 12 p1_6 [0x419a2601e83e0b83a8c0388a836890200883355823c191f92e4e2380d42e5d4b53b4c1320c42c58d13803b041b820fe17876158791c0601c8621504411869258064c03d07c17075180711506d120401106689807a0f82e0ea300e22a0da24080220cd4e08f0647e4b9388d4380b9752d4ed304c8310ad5b4,0xc829090268883352c232611b83a8fa2e8e8308e02a8d824882228d67820ec106e083d8561e4701807218854110461a2c27a16876180649426299a9981e0c8f01f25c9c46a172498c181c8334a0244b55600ec106e083f85e1d8561e4701807218854110461a496019300f41f05c1d4601c4541b4481004,0x310ae712c4e53b0ac344e0300c9304d925860c8fd976701f25c9c45ca5807e8ba380f82e0da320e2280c22609020088369c0b0390ed2b4d0384c8300b16384b00fd174701f05c1b4641c4501844c120401106d38160721da569a0709906015ab70b041b820fa1687618064148481344419a7041f42d0ec3,0x160837041e82a0f63b0ac3c8e0300e431088230da5322c018766458030fc0b0390d0320c] = true := by decide +kernel
def p1_7 : AtlasEntry := (19, e1 ++ [(5,13),(7,14),(6,15),(8,13),(8,16),(16,17),(16,18)], x1 ++ [(6,8),(8,15),(16,6),(9,11),(9,12),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_7 : verifyLeaf 24 18 p1_7 [0xc42b89618283e0581c8691985517aa8446580ed088cb01e8c5582a56c1e0681c4641806215ca27d976681825098058b1e2a1119603b42232c07a31560a95b0781a0711906018859289f65d9a0609426015ab78b011b808f050740f82e0ea300a4200d17d05828dc147d4b538cd22a54d1c4b1340c1300a5,0xa071190581c04d1205d31e296117043b2c22e087954545c07e0b83c8d0388c82c0e0268902e96f160237011e0a0e81f05c1d46014863100441a27011e0a0e81f05c1d46014863100441a2b041b820e81f45d1c06014064148401704c1106d2606404c3d42232c0768446580f280b0861e40c760f0340c830,0x903108c220c69384302e028745826050ff10abc42b710ace00f010740e03a0a0200903108c220ca8b84b00e81f05c1d4601c451104631204011068a81f05c1d4601c451104631204011068a89ea5a9c6609906215ab68c141f82e0f02c0e4348c0340cc2a8be52c23608765846c10f2a8a8d80fc170791,0x43a2c130287f8855e215b8856b0078083a0701d05010048188461106545c2580740f82e0ea300e228882318902008834540f82e0ea300e228882318902008834544f52d4e3304c8310b16345380d9c073823c191d0388c8350e0328c4240ba4302e030745826060ff10abc42b710ace00f010740e03a0a02,0x19603b42032c079404c450f46aae300ec1e06819060188592de2c116e08bc151d13e8ba384c129499355f5160ab7055f42d0e234cd11d060c0e9190511225aaac06d603ac11e0c8e81c4641c06a194621205d2181b0183a2c130307f8855e215b8856b0078083a0701d05010048188461106349c2181b01,0x6e003c151d23e8ba3a0c2298c42088a354e003c151d23e8ba3a0c2298c42088a3555080cb01da1019603d2c0f180760f0340c8300c42b9502e0361da05c06c3d018ec14760d0348a0300aa72c4d20f05062623e0581c8691985eaa1019603b42032c079404c460f46aae300ec1e068190601885731e2a1,0xa432278287f1055c415b051b828f81c8501a04e1805545c2584748fa2e8e8308e028080310922088a35548fa2e8e8308e028080310922088a35540f42d0e2300c9290c53449415c036e01cd20f05062623a078160721a4601985f193117043caa2b5c036e01dc08e66062e03c0681c4641604d1205d2de2c,0x81c540f8160721b068190601885756230507ccb3340f0348c0330812f5a70ac540f8160721d46c1a0641806215cc78d38562a07c0b0390ea360d0320c0310b25bc8a87a85820dc10740f42d0e2300c829090220d13820e81e85a1c46019052120441a2af01b780ef0473303c191e0340e2320d4328c4240b,0x3e0581c86c1a0641806215d690d391696069503e0581c86c1a0641806215d590c141f32ccd02c0d2300cc204bd69c2a9503e0581c8751b068190601885731e34e154a81f02c0e43a8d8340c8300c42c96f24a1602b7015e0a2f09a26094a4c9126334e45a581c540f8160721b06819060188575a234e45a5,0x41806215ce90b051b828f8160721a454c5430647c8fa2e8e03e0b8388c0320a026080339a026a809b60f02c0e4340e1344c8300ae5cc53206a0876640d410fa803b011b808f050780f82e0c0320a02909820088378f3160a37051f02c0e4340d2300a9580adc057828bc2689825293244994d39169606950,0x20090208c42488831960c37061e020f81a07014040120411884911063562328e5c999528e5e0581c8501a04e19060188573a22c146e0a3e0581c869153250b051b828f0107c0e8340e0280802408231092220ca5828dc1478083e0681c050100481046212444195590ca79726654a797816072140681786,0xb051b828f8160721a069180552c186e0c3c041f03a0d0380a] = true := by decide +kernel
def p1_8 : AtlasEntry := (17, e1 ++ [(5,13),(7,14),(6,15),(8,15),(8,16),(9,14)], x1 ++ [(6,8),(8,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_8 : verifyLeaf 24 15 p1_8 [0x340768260680fca32b28cb40d8388ea320a0300c42c9ca32b28cbd4b5360a1304a0300c42b56d160237011e0a0fc1706a154601605213040110629c0478283f05c1a855180581484c1004418ab011b808f050750c02a8a02909824088304e023c141d4300aa280a426090220c15828dc14760a6300a96a8,0xa0300c42b98323c07c1707c972791c45caa0981a03b41303407e51959465c8681b051190501806215cc70a8260680ed04c0d01f94656519721a06c1446414060188592dc30607c0b0354c82d5504c0d01da0981a03f28caca32d0360e23a8c8280c0310ae728caca32f52d4d8284c1280c0310b16345413,0x833501e42f0d8320a0300c42b960cb4d01dc1969a03e0c0f2148501325a9e82c046e023c041f02c0d0350a0200902608a220cd3808f0107c0b0340d428080240982288833560237011e0a0f5154601985212060b602c146e0a3b053180549c14760a6300a954130340768260680fca32b28cb80e4340d832,0x8283d455180661486d120441827011e0a0f515460198521b44811060b33254cc96c006e003c041e43a0e0280c0200a821090220d66664a9992d800dc0078083c8741c0501804015042120441a24cc96c006e003c041e43a0e0280c0200a821090220d150881a80761103500ec2cc8b01e41032603e450b1a,0x1604c10448100441aa4a3165807e0b8378c8388b02608224080220d56f2bcf12c4d8384c1320c02c58e14e036701e0c0e0a47d0f02c0e4290c8380a02d99462a518b2c03f05c1bc641c45813041120401106a928c59601f82e0de320e22c0982089020088355bcaf3c4b1360e1304c8300ad5b85808dc047,0x709d65594e5b0da2c106e083dc571e0581e470180721884411c6a9c107b8ae3c0b03c8e0300e431088238d5651aa946acb08fd1746e194701644d10049104451b4dc571e0581b270180649826a92a30657e4b93c8b2388b95580dac0783038291f43c0b0390a4320e0280b66518a9462cb00fc1706f19071,0x18303e85a1c07816072148641405b3a168701ea5a9e2589b050990501806215cb68b055b82afa96a] = true := by decide +kernel
def p1_9 : AtlasEntry := (17, e1 ++ [(5,13),(7,14),(6,15),(8,15),(8,16)], x1 ++ [(6,8),(8,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_9 : verifyLeaf 24 18 p1_9 [0x6347482ad20aec4aab12ac0aab40ea360e2320cc300c42c96d160237011e0a0fc170681a855180581484c100441927011e0a0fc170681a855180581484c10044192b011b808f050750d0300aa280a426090220c13808f050750d0300aa280a426090220c15828dc14760a1348c02a5aa160cb7065d8304a5,0xd4300c82908620088324e023c141d0350c0320a421880220c95828dc14748a97a860a0ec1f05c1aa691805097c58957a615698568555c8681b075190661806215cc7858957a615698568555c8681b0751906618062164b78c181f02c0d2354c82d5d20ab482bb12aac4ab02aad03a8d8388c8330c0310ae,0x492b524b4063a07c1b064198601885712c30607e0b8390d2370aa2d5d492b524b454ad18ab40f8360e2320cc300c42b9ecbb3e0d1284c1320cc310b16347524ad492d152b462ad03e0d8388c8330c0310b27b2ecf8344a1304c8330c42b56d160237011e0a0fc170751a06014848182d80b011b808f05074,0xed308d821e55951b01f82e0f2388c0320a02c0d4268803198d15308b821da6117043cab2a2e03f05c1e47118064140581a84d100632da2c046e023c141f82e0ea340c02908624088304e023c141f82e0ea340c0290862408830560837041fa2e8f0340a0300c8290902e098220da4c04c2187941a0130fd,0xba82c046e023c141ea2a8d0300e229090305b0160a37051e020f415079164691846514c49188451a4b031b818f06062263c8521a4641445a9c0c783031131e4290d2320a22d560237011e0c2f294a699c451920609602c146e0a3b069180549c14760d2300a960c0f81607c170721a4641b85516ca9846c1,0xa281eac451701e0a0fc1a050180641c0581484c10044194b68b011b808f0107c0b0340d428080240c422888344e023c041f02c0d0350a0200903108a220d15820dc1078023e0581a07018072140621204a110451acb045b822f0107c4b1344e52849125489220d15802dc017808be4591a064194491205c,0x212044182c191e03d8b63e0f22c8a0300c82c082200c66582b90fc2f0d0388a2360c8330c0310b25c43320c8187b031b818f04c780f22c8a0320ca248902e8f118303c8521a45118a5aa96c14503b2d828a0745b05140f56228d80f0507e0d0280c0320e02c0a426080220ca63452b828a0765705140e8ae,0xd8388c8330c0310b29bc3244b588ae712ba48ad2c0f21b0711906618062165278e0581c8521a4641445aba96a78962689b050982641986018856ada2c106e083c151fa2e8f02c0d2358a0308b22688236960ab7055eb2acc82d46d160237011e0a0f5154681807114848110609c0478283d4551a0601c45,0x45ab816072148691905116a9b01d608f050748c0284cc2f8d912d622b9c4aeb22b4b03c86c1c46419860188574de19225ac4573895d2456960790d8388c8330c0310ae93c702c0e4290d2320a22d5d4b53c4b1344d8284c1320cc300c42c58d12e039c11e0a0e9180661425f1b225ac4573895d645696079,0x60c8f01407c1707916471180641604110063301407c17079164711806416041100632e23064784a13e0b83ccb338cc62c42b33033501e4290e2288d82a8c8300c42b991190a43b4ad3ccb3360e3320c02b9710f118303e0581c8521a46414] = true := by decide +kernel
def p1_10 : AtlasEntry := (18, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,11)], x1 ++ [(6,8),(8,13),(8,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_10 : verifyLeaf 24 12 p1_10 [0x18858a45a65703f4c0bd572b55ca9583c501e03a0d4370a0300aa8b048accae07e8817aa656a9962b078a03c0741a86614060155060c27a96a74980509925e89e29c06ce035c11ab80f41c451190651205cb1c25807c8b2300c8398c62089220088325c8b2300c8398c620892200883258ca3304c9300ad,0xb850180554583a20568817aa656a9962b072b83c0741a86614060155060a701b380e82463603c0741c8521a4601405417a6701d048c6c0780e8390a4348c0280a82f5c82ab20ab4ca36651e280ea1c0741a450180553905564156d0174ca36651e280ea1c0741a450180553542960753036981e280f51906,0x1e0280ea320c0310b254c283607698506c0fd102c360d99478a03b051e0280e8348c02aa0c184a13d4b53a4c0354c92f44f14e036701ae08d5c07a0e2288c8340ca2a0902e4ce035c11ab80f41c45119068194541205ca9606cb03a981b4c0f09d46418062164e9815a605eab95aae54ac1cae0f01d06a1,0x5380d9c074123c0501d07214869180411505f29c06ce03a091e0280e8390a4348c0208be54c0da60780a0384a13a8c8300b163c52c0ea606d303c5] = true := by decide +kernel
def p1_11 : AtlasEntry := (18, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,12)], x1 ++ [(6,8),(8,13),(8,15),(9,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_11 : verifyLeaf 24 12 p1_11 [0x18856a45a65b03f4c0bd572b55ca9383c501e03a0d4370a0300aa8ac48accb607e8817aa656a99627078a03c0741a86614060155058c27a96a74980509925e89e2ac06d6036c11ad80f41c451190651205cadc25807c8b2300c8398c62089220088325c8b2300c8398c620892200883258ca3304c9300b1,0xb850180554563a20568817aa656a99627072d83c0741a86614060155058ab01b580e82462e03c0741c8521a4601405417a6b01d048c5c0780e8390a4348c0280a82f5c82ab20ab4ca36651e280ea1c0741a450180553905564156d0174ca36651e280ea1c0741a450180553542960753036981e280f51906,0x1e0280ea320c0310ae54c282e07698505c0fd102c2e0d99478a037051e0280e8348c02aa0b184a13d4b53a4c0354c92f44f156036b01b608d6c07a0e2288c8340ca2a0902e4d6036c11ad80f41c45119068194541205ca9606cb03a981b4c0f09d4641806215ce9815a605eab95aae549c1cb60f01d06a1,0x5580dac074123c0501d07214869180411505f2ac06d603a091e0280e8390a4348c0208be54c0da60780a0384a13a8c8300ad5bc52c0ea606d303c5] = true := by decide +kernel
def p1_12 : AtlasEntry := (18, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,14),(10,13)], x1 ++ [(6,8),(8,13),(8,15),(9,11),(9,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_12 : verifyLeaf 24 13 p1_12 [0x40883454081b281f32854ca1722c5458963607b2833601e4340c8300c42b9412cd009d8259a013d82821a2770504344f1b03c181ac2d534160237011e020f8160681406a1004813045110669c0478083e0581a0501a8401204c1144419ab011b808f0507a8aa300cc29080325f2160a37051e6298ed300a9,0xc224080220d56d2b4d03ccb3384c1320c02b56e160237011e0a0f515460198521b440110649c0478283d455180661486d10044192ccc953325b001b800f0107a0e4380a030080310a8240883599992a664b60037001e020f41c8701406010062150481106893325b001b800f0107a0e4380a030080310a82,0xe58063403b4641407318448100441aa60981a00f54036a01cb00c680768c8280e63089020088355b4ad340f32cce1304c8300b16385380d9c078283e87c17072148601c05b1506717ca0981a00ec1303401ea806d40396018d00ed190501cc61120401106a982606803d500da8072c031a01da320a0398,0x3c5820dc107b0ac3c0f22c8e0300e43108a230d53820f6158781e4591c0601c862114461aaa0981a10ec1303421ea846d42396118d08ec194511c860124411146d36158689e4591c060192609aa4a8c191f82e0f2388a22e556036b01e0a0fa1f05c1c8521807016c5419c5f282606803b04c0d007aa01b5,0x30507d0b4380f82e0e4290c02d8a82f9d0b4380f52d4d0384a12c4c8300ae5bc582adc157d4b5384eb2aca7324be1] = true := by decide +kernel
def p1_13 : AtlasEntry := (18, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,14),(10,15)], x1 ++ [(6,8),(8,13),(8,15),(9,11),(9,12),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_13 : verifyLeaf 24 12 p1_13 [0xc1320c02c58e14b03f05c1b071144551906018859282606c03b04c0d80717018d80f0507d0b43e8c0320a03a0cc20088329ac13803b041e0280c03b0e8320a4200ba268883456083c050180761d064148401744d11068b0507d0e4290c0374e02a0ce2f560f32cce1304c8300ad5b85828dc14798a6300a9,0x9178283c072148601ba5419c5e92630657c8e2288b952c0fc1706c1c451154641806215ca0981700ec1302e01c6c062e03c141f42d0fa300c83a0a033080220ca6ac5600dc10780a0300ec3a0c8290802e89a220d13820f0140601d874190521005d134441a2c141f4390a4300e0374a8338bd583ccb3384,0x8330a436880220ca742d0e0384a13b4c02b56f160837041f03c8b2380c0390c42288e334e083e07916470180721884511c66a960740636031b098fc1706c19060188572f00760837041e8380a0300ec320a4200ba2688834560837041e8380a0300ec320a4200ba268883454b0bb279164701806498266a6,0x5820dc107e8ba3a0e0280c03b0c82908026888369ceb2b3acb60237011e0a0fd1747418064198521b4401106512c30507d0b4380e4290c02a0812f5ceb2b3acae023c141f43e8ba3a0c0320cc290da20088329d0b4380e1284ed300b163c73acaceb2d808f0507d0fa2e8e8300c] = true := by decide +kernel
def p1_14 : AtlasEntry := (20, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,14),(10,18),(10,19),(14,4)], x1 ++ [(6,8),(8,13),(8,15),(9,11),(9,12),(10,13),(10,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_14 : verifyLeaf 24 8 p1_14 [0xb0280ec300c8240e837088345608b7045af80f896264180661487412062aa6063e03c8521907a1407016b16869162900f5203c111f02c0e0340f8388a0200902608a220d63820df0071483e0581c07618064120741b8441a2b045b822d7c07c4b1320c0330a43a09030553031f01e4290c83d0a0380b5834,0x689c106f8038a41f02c0e0280ec300c8240e83708834560837041be00e2907c0b0380a03b0c0320903a0dc220d65820dc106be0be0581926099a529d2489a28a0a9818f80f2148641e8501c05a87c0790a4320f4280e02d4d22c5201ea4078223e0581c0681f071140401204c114441ac7041be00e2907c0,0x2c106e0837c01c520f8160701407618064120741b8441acb041b820df0071483e0581c0501d860190481d06e110] = true := by decide +kernel
def p1_15 : AtlasEntry := (20, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,14),(10,18),(10,19)], x1 ++ [(6,8),(8,13),(8,15),(9,11),(9,12),(10,13),(10,15),(14,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_15 : verifyLeaf 24 17 p1_15 [0x62d8f4390a4320a02d8d0322c81e255557018d80f0507c0b0350ea320c0280e833090220c28b44e02d5c07c0b03c4b1320c03a0cc2449030a0d1a902aa40b5823c141f4390a4300b6380a8338bd2a40b5823c141f4390a4300b6380a8338bd6a2a8e2288ed320c0310b16b0712c4f32cce1304c8300ad5b8,0x48601506717c90685700fb9c2e6a8b6ae2ab80c6c078283c0501e064180581d0661204418537890585700fb9c2e6a8b6a62ab80c6c078283c0501e064180581d06612044185278c49151245ac11e0c0e0a47d0e4290c8380a02d48922d608f06070523e872148641c05016ad4551c45119060162f608291f,0x717ad4551c4511da641806215ad58e2589e6599c26099060162c70ac11b608f06070523e872148641c05016ca15c0640ec2b80c81eb046d823c141f4390a4300e02a08c2fa2d142b80c81d85701903d608db0478283e872148601c0541185f41a3515471144641806216254711446418062162ec5b1e8721,0xc11e0c0e0a47d0e4290c8380a02d5a8aa388a2320c02b5eb10523ec5b1e872148641405b1a0645903c4aaab6031701e0a0f81606a1d464180741406612044185168ac05ad80f8160789626418074198489206141a352055481670478283e872148601c05b1506717a5481670478283e872148601c05b1506,0x30be8346a2a8e2288c8300c42b4a8e2288c8300c42b5d8b63d0e4290c02a0ce2f920d0b601f7385cd516d5c55b018b80f050780a03c0c8300e82c0cc2408830a6f120b0b601f7385cd516d4c55b018b80f050780a03c0c8300e82c0cc2408830a4f18922a248b3823c181c148fa1c852190701405a912459,0x9a41e83c0b0380ec300c8240dc220da0d2ea00257db48dda478303e8701c8521905016b0689165e5294e1284e3344141c8b2388a22e538235c11e0c0e0a47d0e4290c8380a02d942d80c81d85b01903ce08d70478283e872148601c0541185f45a285b01903b0b6032079c11ae08f0507d0e4290c0380a82,0xf41e0581c0501d860190481b8441b41a5d4004afb691bb48f0607d0e0390a4320a02d56d237691e0c0fa1c072148641405aab4008e56bd2ea00256bec106e083da41cd20f41e05814076180641206e1106d069750012beda46ed23c181f4380e4290c8280b58b4568011cad7a5d4004ad7d820dc107b483,0x562c571215c40554c07d0e0320c02b9961501320a1da0264143f162ac58ae242b880aa980fa1c064180592ec28646c323b001b800f05468323cc53194611c07218c6a9864760037001e0a8d064798a6328c2380e4318d5582adc15720cbe0581e4591c6688682b4008e56bd2ea00256bec106e083da41cd2,0x418056bd6284c6c263a031b018f11906018859284c6c263a031b018f69906018856b563816079164701806498268928219064c83c001f42d0e4290ac33094210c03208c3694322d801d8645b003d8320ca0770641940f5803b141a600e690782834074190601986e12044184db0a8099060ed01320c1f8b1,0x8b055b82afa96a709ce539905a8da2c106e083e0581e4591c0601c8621a27041f02c0f22c8e0300e4310d15098d84c740636031c8300c42c942636131d018d80c7b4c8300c42c9ac142636131d018d80c720c0310ad3098e80c6c063906018856a84c6c263a031b018f11906018859284c6c263a031b018e,0xe2320c0310ae834742d0e03c4b1384a13b4c8300c42c58d1d0b4380e4290c8280b6640aa902af42d0e0390e2320c0310b28b4640aa902af42d0e0390e2320c0310b2834742d0e03c4b1384a13b4c8300c42b56d14c836641e0a0fb1e85a1c072148601506617cc601cc80f21e85a1c078962709426015cb7,0xc181f42d0e0390a4320a02d62d1608b7045e0a0f41e258990601985212248184d28154a05d5d1721a05a1c05219060188575a034a05528175345c87a1a070148641806215d580c181f42d0e0390a4320a02d60d1d0b4380e4290c8280b6640aa902af42d0e0390e2320c0310ae8b4640aa902af42d0e0390,0xc181f42d0e0390a4320a02d9608b7045e0a0f41e25899060198521224818cd38154e0555d1721a05a1c05219060188575a234e05538155345c87a1a070148641806215d588] = true := by decide +kernel
def p1_16 : AtlasEntry := (19, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,18),(14,4)], x1 ++ [(6,8),(8,13),(8,15),(9,11),(9,12),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_16 : verifyLeaf 24 10 p1_16 [0xa0701406018464100541106aad04733034f01f03c8e8388a2300c8350a8200ca6032a80cad592b8a03f06c144641806215cc90c06550195ab2571407e0d8288c8300c42c9721278bb055b82af09a66a8aa265061e03c072148691806a1045017af051c9e0e650780e1284d4300a953c50388a2320c9314b9,0x3a131f12c4c1320c02b572132830f01e0390a4348c035082280bd0780f01c8521a4601a8411405eac046e0234f01f42d0e8340c0320c2290a8200883497828a0a1e65011143d052a9e03c141f22c8f0340c8300b0290982408831a1417803b041b820cf00740e0280c0308c8200a8220d55820dc1067803,0x1d0711446019065150401924f01f02c0e8388a2300c8328a8200c95060d83072c0384c1f02c0e8320e22888224080220da1e08d3c07c0b03a0e2288c8328803254b036581d098f89626099060162c90a0c1b060e58070983e0581d0641c45110448100441b43c11a780f8160741c4511906510064a9606cb,0x5308d98472c23e4591a4651c850188481244519cb005b802d61169e03d0541e0581a06418a7094848110614260f0469e03e058] = true := by decide +kernel
def p1_17 : AtlasEntry := (19, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,18),(14,11)], x1 ++ [(6,8),(8,13),(8,15),(9,11),(9,12),(9,14),(14,4)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_17 : verifyLeaf 24 12 p1_17 [0x360e8388a2300c8280a8268803298d114ca9380c5c0780f82e0d83a0e2288c0320a820880329604ca289e70478303e0581a0701a46b1905016aa689701d028f050740c8300ea330a4308822408831540a3c141d0320c03a8cc290c220890220c550320c938ca430c83240883060b140e2288c832892240b9,0x9380c5c0780d8260f83a0e2288c0320a820880329604ca289e70478303a0481e0701a46b1905016aa689701d030f050740c8300ea330a4308822408830540c3c141d0320c03a8cc290c220890220c150320c938ca430c83240883162b13823c181c0c8f8160681c0691ac641405116c27018b80c6c07e0b8,0x63e85a1c0711446418062164bc01d820c4c460623a0791647018072140621204a19ab0418988c0c4740f22c8e0300e4280c4240943342e034585e138ca3320c132492144e1304c8300c42b53823c181c0c8e8120781c0691ac641405116c27018b80c6c0760983e0e8388a2300c8280a8268803298d134ca,0x2a0d4380d0348d8290a0300aa7b06b04e08c5c07a0e2288c0320a832882200c90b80f41c451180641506510440192ac118b80f0507a0d4380e4290d2300a8280c62f9cc4a88caa222ad600ec10740f22c8e0300e4280c4240943394f138231701e8388a2300c832882200c960388a2384c1320c02c592122,0xd0541c0711446418062164c49151245ac11ce08f06070323d0541c069190501445b34150701c45119060162f60a601b300e580768e8340ea2a8c0388a23108224080220de682a0e0388a2320c0310b1624aa892ae8] = true := by decide +kernel
def p1_18 : AtlasEntry := (19, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,18),(14,12)], x1 ++ [(6,8),(8,13),(8,15),(9,11),(9,12),(9,14),(14,4),(14,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_18 : verifyLeaf 24 12 p1_18 [0x360e8388a2300c82a0a0268803296d114ca9580c6c0780f82e0d83a0e2288c0320a820880328e04ca289eb0478303e0581a0701a46b1905016aa689b01d028f050740c8300ea330a4308822408831540a3c141d0320c03a8cc290c220890220c550320c938ca430c83240883060c140e2288c832892240b9,0x9580c6c0780d8260f83a0e2288c0320a820880328e04ca289eb0478303a0481e0701a46b1905016aa689b01d030f050740c8300ea330a4308822408830540c3c141d0320c03a8cc290c220890220c150320c938ca430c83240883162c15823c181c0c8f8160681c0691ac641405116c2b018d80c5c07e0b8,0x168701c45119060188572f006e08313118188e81e4591c0601c85018848128669c10626230311d03c8b2380c0390a031090250cd5032d819636034585e1320c132492144e1304c8300c42c55823c181c0c8e8120781c0691ac641405116c2b018d80c5c0760983e0e8388a2300c82a0a0268803296d134ca,0x50e0340d2360a0290c02a9eb1ab158231b01e8388a2300c82a0ca208803243603d07114460190541944110064a70463603c141e8350e0390a4348c0280a8318be7312a232a888ab38037041d03c8b2380c0390a031090250ce53c5608c6c07a0e2288c0320ca2088032580e2288e1304c8300ad5c84898fa,0x34150701c4511906018857312454491670475823c181c0c8f4150701a4641405116cd0541c0711446418056bd629806cc039601da3a0d03a8aa300e2288c42089020088379a0a8380e2288c8300c42b5892aa24aba0a83] = true := by decide +kernel
def p1_19 : AtlasEntry := (21, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,18),(14,19),(14,20),(10,13)], x1 ++ [(6,8),(8,13),(8,15),(9,11),(9,12),(9,14),(14,4),(14,11),(14,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_19 : verifyLeaf 24 9 p1_19 [0x6215d389168b045b822f0507e4b93c0d0300a42e0c24e48b4b03f05c1c0501c8681b0641806215d4808c9169607e0b8380a0390d0360c8300c42ba7020d160837041e028f4150681c050180641484010c441aa7041e028f4150681c050180641484010c441aab015b80af050780a0390a434882204bd7a8,0x8a4200d57d45818dc0c782831131e0280e4290d2300822f960237011e0a2f09427294a69984419006a9aa2c146e0a3c0501c2509a460152b025b812f0607d4b5380a0348b65822dc1178283f25c9e068180521706327245a581f82e0e0280e4340d8320c0310aea444648b4b03f05c1c0501c8681b06418,0x9805f09e2c046e023c141e82a0d03a8aa300c229080220d53808f0507a0a8340ea2a8c0308a42008835560237011e020fa16878160681406a10048108451106d351455451516256a81e82a0d0380a0320c0310ae5802dc017808bd0541c4511806419450904401932b0b011b808f0507a0a8340ea2a8c03,0x60a0fc1707014072148691804117cea5a9a070140689c25096264180572de2c156e0abd6559c25] = true := by decide +kernel
def p1_20 : AtlasEntry := (21, e1 ++ [(5,13),(7,14),(6,15),(8,16),(8,17),(9,18),(14,19),(14,20)], x1 ++ [(6,8),(8,13),(8,15),(9,11),(9,12),(9,14),(14,4),(14,11),(14,12),(10,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_20 : verifyLeaf 24 14 p1_20 [0xc4200ca7294aca52d600ec106e083c0c18060c1307c0e0300e4280c424094338f2180a0344e1284c3300b163c4e08f0647c8e82a0e2288c0320d43c0ca31080329ca52b294b3803b041b820f0306018304c1f0380c0390a031090250ce3c860280d1384a130cc02b56f160a37051e0280e1284d2300a97a8,0x1106d2f0473303c191f03c8e82a0e2288c0320d4328c4200ca22c2f0942681c05018061182521b24b0b411ccc0f0647c0f23a0a8388a2300c8350c4200ca6280fc1b07014078962609906015cb90b055b82af0942699846c8ac3050780a0390a4348c0208812f55823c191f23a0a8388a2300c83c0d4328,0x8c8300c42c970160237011e0a0f4150681806414861104441ab1a8c05550155b011b808f0107c0d0300a03088024092210883688b12cc40b48a2b540e1a06a0cc380a0320c0310ae9585808dc0478283d0541a07098064148411006abea2c146e0a3c0501a454c142c106e083d0541a07014060184641484,0x53808f0507a0a8340c0320a4308822008835560a37051e0a0e81906018252184411106333225a4c173245b8661c050168641806215d488cc8969105cc916e198701404a19060188574e230507a4a9340c8300c9288a3220c16212b886ac340ee1987014075190601885732031095c43561a0770cc380a03a,0x11e020d81a0601406110048124421106d116259981691456a81a340d41b870140641806215d2b0b011b808f0507a0a8340a1300c829082200d57d45828dc14780a0348a98a860a0fc170701407214869180411145f3c170701407214869180411145f2de2c046e023c141e82a0d0300c8290c220880220d,0xa340e61b87014075190601885732226a0730e0280d1384c1310ae5c45830dc1878283a06418060948611044418298424680f8b22d260b9922cc370e0280b4320c0310aea404c2123407c59169105cc91661b8701404a19060188574e02c046e023c141e82a0d0300c8290c22088835615180aaa02ab60237,0x780f214870140641a85ac1a1e41242c146e0a3c0501a4601527051e0280d2300a960a0fc170701407214869180411145f3c170701407214869180411145f2de2c046e023c141e82a0d0300c8290c220880220d53808f0507a0a8340c0320a430882200883558283d2549a064180649445191063310d59a81,0xc3c07a0e4290e0280d2320d4288a82da0d08b0be4591c2509c4511806418264a66066a0375018780f214870140641a85b2860066c3b0c00cd87a1b1b458f21c050148641806215c99819a80dd4061e03c8521c0501906a16b168a18019b0ec3003361e86c6b163c870140521906018857266066a0375018,0x8c02a0bebcc84c732cce328cc962288e0280ea2a8c8300c42b9268bc4511c0501d4551906018857356399667014078962719866418058b2431144701407515464180621649345e2288e0280ea2a8c8300c42c9ac1ccb3380a03c4b138cc3320c02b5720f2133030f01e8390a4380a0348c8350a22a0b64cc,0xb041b820f0306018304c1f02c0e0300e4280c42409433960837041e060c03060983e0581c0601c8501204a19cb009a140ee0134281f8975625d6d4078283c0501c8521a4601505f5e64662c106e083c0c18060c1307c0b0380c0390a0240943396012c281dc0258503f12eac4bada80f050780a0390a434,0x1ac701407214869180541046317d660ac11e0a0f41ac701407214869180541046317d560e4591d0541c451180641944110064b243014078962709826418057270478283d06b1c0501c8521a4601504118c5f596270478283d06b1c0501c8521a4601504118c5f556391647415071144601906510440192b9,0x391647415071144601906510440194c0501e2589c26099060164ac11e0a0f4] = true := by decide +kernel
def a1 : List AtlasEntry := [p1_0,p1_1,p1_2,p1_3,p1_4,p1_5,p1_6,p1_7,p1_8,p1_9,p1_10,p1_11,p1_12,p1_13,p1_14,p1_15,p1_16,p1_17,p1_18,p1_19,p1_20]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv1 : verifyCoverRoot a1 19 r1 [0x7051e6298c02a41bbd40336a872405ec480ad69160a37051c8288a13828e414450827046e48b051b828e4142f4007c0db92017624026b48b011b808f050720c0388a424088304e023c141c8300e229090220c101e680b051b828e41445080b7a06a05828dc147049900e00daa160a37051c1320a14181d15,0xa613daa140e2288c832892240b962288c832892240b9096c7011d6e02191c3294a609805283f076470b051b828f314c60152] = true := by decide +kernel
theorem ref1 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 24)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ e1, e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x1, e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv1
  simp only [a1, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def e2 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(9,11)]
def x2 : List (Nat × Nat) := [(5,9),(5,10),(5,11),(5,12),(6,9),(6,10),(6,11),(6,12),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12)]
def r2 : AtlasEntry := (13, e2, x2)
def p2_0 : AtlasEntry := (17, e2 ++ [(5,13),(7,14),(9,15),(11,16),(13,8)], x2)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_0 : verifyLeaf 24 14 p2_0 [0x1c07114460190501045c130401105f38160681c0711446019062140411704c10044184c789701d808dc0462e03a0641d4601c4511984415464ac046e0231701d0320ea300e2288cc220aa3252e0bb011b808c5c1724c0388a2224c54b80ec196b8231701e23209238c882d5380ba2731326889c05d1314a1,0x1044c10044184c78d079164771cc50132e4591dc731404cac2614643a224b50236701e23e0b83c8c0320a035098200882f95502f4c6ad31ad2acbc0d0398e42c5a0f22c8ee398a0266061380bb045f52d4c12a54d12e03b011b808c5c0720c0388a22208a315602370118b80e4180711444411462b816068,0x6a1884c10044185478d079164771cc50132e4591dc731404ca82614643a224b58236601e23e0b83c8c0320a03509820088308d08d8321e46145b03d540b4ab2f0340e42a5a0f22c8ee398a0265e61d4b5344c1394b16345408f11447c17079180641406a1884c1004417cd009711447c17079180641c050,0x711904c120541105d2a0289e2589ca601825019a4017a6601a8388e03e0b83c8c0320c42808226080220c278aaae2aaca86b2e031701e0388c834092240a8220b963c4e02f01e4591cc50132f309701ae08c5c072092220b562288f82e0f2300c8380a020898200882f91a02b300f11447c170791806414,0x2e031b01b380c5c0740e0388c82a090220ba63c513c4b1394c0304a033480304a0e2380f82e0f2300c8310a020898200882f9e2aab8aab2a1acb80d70462e03c071190481a06c1105caa0301e4591cc501330306601d0388e03e0b83c8c0320a020898200883096612f8caae32ac444b2e0367018b80e81c,0xc4511c07c170791806414041130401105f31144701f05c1e4601906214041130401106131e301e4591cc50132e4591cc50132a0711c07c170791806414041130401105f2646c0603f8caae32ac444b] = true := by decide +kernel
def p2_1 : AtlasEntry := (17, e2 ++ [(5,13),(7,14),(9,15),(11,16),(13,10)], x2 ++ [(13,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_1 : verifyLeaf 24 15 p2_1 [0xa0220b94b80dc0478223f45d1a06d1c8601844815040110632465b0643d91cba0a8380f0340aa280a28445608e704760835c11f2348b2248e4328ba2688a3453823b041ae08f91a459124721945d134451a2ac11cb82d6c162e0be4649b26e99a4497296c1ec3b8e63149933851304b16344e02ec11704a9,0x620088314e023c111e82a0e4300c2208c620088315a1baa86eb3383c876148771cc4d2dcc5f30d69c06ce031b01e82a0c0320e02888231080220be4184b80f41507218061104631004418aac118d00f4150601aa411884011060c222b0472e035c118b80f919070124501105ca5c06b8231701f2320e0248,0xc9701b808c5c0750d8368c8300e2330e62208a344e0231701d4360da320c0388cc39888228d14e02f01e27318a4c99c321a06894858b9825c072092220b55500da80758231a01e82a0c0320a0208c42008830948ca2d81d91945b03f4cead33acb60f61dc731484d22025c06e023c111e82a0e4300c2208c,0x58063403c072190501ca611004419aa8118d80f41c064188491004417b378c44962225ac11b300c680788a23a0e0300c82808220088309531ad948b999ab2e0e81c073132b2917333565c1d0380e62650f12e035c118b80f01e4641405c80965ac01ce00d70078083e8781a05815048168641004c198441a,0x80220cd64340a42c5ec14c036601cb00c680780e4320a0288c232880220ce6626b5312d348b4b8365c1d0380e62a89a44c5408c6c07a0e0300c82a0c424880220bd0d80f41c06019054188491004417ac0916a006b003e860190711006a12062194421106d34335b449622a5a5c1b560d21a0701544d42c2,0xd60c8c21ec82588896980758231a01e0300c8280902a080220c23385408f01806410462124401105e981a04603c526b56036b01d608e5c0636031701e03c8c8350a0220ba74c6ad31ad544b92a2d2e0f41c07313287896018d00e044780e4300c8280e2288c22008833434038111e0390c0320a0388a2308,0x1d808dc0478223a06d1c85218061120541004418c99119600f9642cb28b0c92cb00c680740e0390c0320a0240a823080220ce8445608db0472e0b1705d93c8c9248a0334892e5580b6c05ce02f01e27318a4c99c321a052162a052162ab01b580eb0472e031b018b80f41c0791904914044174ab064610e,0x612b006d8035c01e020fa1687b1a0641a84012042114441bc6809701d808f41507214860184411004418b088ac11b608da8063403c47415070144601905010440110612b016d80b9c05f52d4e0398d5264d1158236c11cb80d70462e03c07919049140441726c11cb80d70462e03c079190491404417297,0x4b80ec046e023c111e82a0e4290c0308822008831958236c118d00f4150701806a9044011] = true := by decide +kernel
def p2_2 : AtlasEntry := (17, e2 ++ [(5,13),(7,14),(9,15),(11,16),(13,12)], x2 ++ [(13,8),(13,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_2 : verifyLeaf 24 14 p2_2 [0x5cccd5970780d0398a133c5608e5c0780c828092220b9012cb58039c01b600d7007c0f4340b4240a832080260c43308835936039701d808c5c0750da320c0330a239888228d14b80ec0462e03a86d19060198511cc4411468ab01780e6344c5264ce1380bc86814854b9425c06b8231701c82d544c1394b1,0x19050188411004417ac0916a006b003e8681906a1006112062108451106d206046703d266b4b8365c1b560d21a0701350b096018d00f41c8601506118a4011062aa0463603d07018062104401105ec5e3112588896b04634036601f22c8e8380c0320a824880220c25948b521ae666acb83c0681cc50aa43,0xd5a635a55972545d0701cc7213288097018d80f044780e4300c8280e2288c2200883343603c111e0390c0320a0388a230880220cd64340a42a60a14c036601cb00c6807a0e4300a8288c232880220c654c4b909ad348b4b8365c1e0340e62a8a23445408c6c07a0e0300c8280c420880220bd0d80f41c060,0xb5c118b82f916464940669125cab017c4b1380e6344c5264ce190d0290a950290a95608e5c06b8231701d83e0b83c8e0320a0260882e9e32ab8cab6412c444b4e03a8118d80f01806414048150401105f19c06c1784e5304c9208c4204893048952c526b582397018b80fc170791c0641404c1a844174e98,0xe82a0e0288c0320a020880220be5402da017300bea5a9c0731aa4c9a22b0472e035c118b80f91647019050124441729701ae08c5c07c8b2380c828092220b94b00e81b472148601c45118448150651004418c99119700f9642cb28b0c92cb80c6c0740e0390c0320a0240a823080220ce7c44d82eb0472e0,0x12c03d0541c8521807114461104651004418ca811b408c6c07a0a8380c035482200882f950036801ac00fa1687b1a0641a84012062108451106f19e25807a0a8390a4300e23088220088315f1150236811b580c6c0788] = true := by decide +kernel
def p2_3 : AtlasEntry := (19, e2 ++ [(5,13),(7,14),(9,15),(11,16),(13,17),(13,18),(10,12)], x2 ++ [(13,8),(13,10),(13,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_3 : verifyLeaf 24 10 p2_3 [0x6c11d0388e6380a0300c8240a824880220c24d80e81c4701406019048150491004417b478a4646c00ec8d80c01f08a522194a445ac01ce00db006b803e05018058120621104618c8789b05cb82db046b8231705d9380a0324b2248892e5580b9c05f1380a0344c5264ce12e0bc85218258a581790a4304a9,0xe81d0541c050144601904810449100441a49b05b408f09426c9c050180609044017a9601e82a0e0280a2300c8240d0208d824880220d243c33c4d80e5c06d8235c118b80ec1c05019059124441729701b608d70462e03b07014064164491105ca6c06d023a0711c0501806412054124401105f29806cc03,0x9b01b408f4150701406019041124401105f25807a0a8380a0300c83948231492200883493603d0541c05018064104491004417b4789601b300ec1d0541c050164601904c10449100441a49b05b408f41506c9c250982641244417a8789601b30] = true := by decide +kernel
def p2_4 : AtlasEntry := (19, e2 ++ [(5,13),(7,14),(9,15),(11,16),(13,17),(13,18)], x2 ++ [(13,8),(13,10),(13,12),(10,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_4 : verifyLeaf 24 16 p2_4 [0x41244011060ce039035640d7a1d07214873164880a811e2380a0300c8310903a0d4200882f588e0280c0320c4240e835080220bd429340c87d109698075823c47014060190681207412440110612a04788e0280c0320c4240e835080220bd743a0e4290a12c58f1380bc0501a2629326709c05e4290a9728,0xac0dd5037599c1e43b0a43b8e62896e42f906b4e0367018d80f0140601907418859124401105f19025c0790e0280c8398c220880220cd5608c680780a0320c4354922008830613190a4344b16385300d980788e0280c0320d0240e824880220c27344acd12d2c0fa1d0721485929806cc03c470140641207,0x880220d50d00e0447a0e4380a0300c82a0e2308822008835580d4390a42c5ec12e03c050190491105caa806d403ac118d00f014060190541884910044184a46516c0ec8ca2d81fa475691d65b07b0ee398a4288d012e037011e088f21c05019073184411004419a7011e088f21c05019073184411004419,0x90a4380a0320c220880220cd84c5608db046d4031a01f23a0b2380a0300c82a09220088309580b6c05ce02f01ea5a9cc6a942898c06a1c852162a87214858aa047a0e0280c0320c420892200882f8c94b8321e51949b03f486ad21ad544b4b83d0701cc5119e2580634038111e8390e0280c0320a8388c22,0xe2288c2208aa200883492e03c050180641c451184411004419aca709426099271946619064091260b2148731a258b263214854c1425c0760237011e088f21487014064184411004419cac11b608c6807a0e0280c8354922008830958036c01ae00f0107d8f42d0c0320803509032884220de4404b80ec047,0x5252c0c8764a58190fd21ab486b4ab2e03a0e6390a23404b80d70462e03f05c1e470140641728526c190fa212f8aaae2aad408f0140601906812074124401105f19c391647214873162e609701e088f01406019071144611044011066b044780a0300c8388a2308822008833534039601e0280ea300c8330,0xca5807a8e4290e0280c8398a63188232880220da7166ac59ab300f11c05018064188481506a10044184fb0e6599c8521a658b1c27017c4b1380a0344c5264ce190a42a490a95608db0472e035c118b80fc170791c0501904c1105d3916472148731626472148731621b05e9394e1284c1324c424881224c2,0x12440110614d82a046d023a0711c0501806412054124401105eb1e1980760d0388e0280c0320902a09220088309c836b20db380bc07099a52140514e02a046d023a2729c25098264150669105eb054541516704760835c11f22c8a230092390ca2a088228da63c43c4b82d70462e0be4591c050192491125,0x408dac063603e474164701406019054124401105f2a016d00b9805e03d4b5398d52851512e035c118b80f91647014064172e2589c8521a258b1c2a046d023a0711c0501806412054124401105f301a87214859298075823a0711ac7014060190481504910044185460a601d608e81c46b1c0501806412054,0x8c2208aa2008834a6c1ec12e035c118b80f91647014064124441725c118b80f91647014064124441729601e4290e0280c8388a23088232880220d65408da0463603d070140641aa491004417ca801b400d6007d8f42d0c03208035090310ca210883790f12c03c8521c0501907118441100441aafa8a811b,0x49a4a0d83487e51959465a31d61b06cb8398701405158c2506c1643f28caca32d186b0d8365c1cc380a028aa60cf180a0390a42c66c12c038111e82a0e4290e0280c0320e2288c220880220de60280e4290b14b80f41507014075180641987114461104551004419d4609701e82a0e0280ea300c8330e228,0x3949a4a0d83487e539594e5a71d51b06cb83b8701405158c2506c1643f29caca72d386a8d8365c1dc380a028aa60cf180a0390a42c68c150236811e82a0e0280c03208224880220be5408da047a0a8384a1304c8248882f9380930a1f9465651961b06cb8398701404d5de21e21b06d80b9c05cc380a039,0x180a0390a42c950236811e82a0e0280c03208224880220be5408da047a0a8384a1304c8248882f9380930a1f94e5653951b06cb83b8701404d5de21e1b0168d839c05dc380a] = true := by decide +kernel
def a2 : List AtlasEntry := [p2_0,p2_1,p2_2,p2_3,p2_4]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv2 : verifyCoverRoot a2 11 r2 [0x2603d8a12e035c118b80e41244416a5c118b80e41244416a02d8d003a9a00343441324ad41324a51d15] = true := by decide +kernel
theorem ref2 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 24)
    (hm : ∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ e2, e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ x2, e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) f hinj hadj hnadj kv2
  simp only [a2, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_0
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_1
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_2
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_3
  · exact verifyLeaf_sound ctx hn (by decide) g ginj gadj gnadj k2_4
end W3TFNCCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ hmin htf hcyc hpat
  by_contra hlt
  have hn24 : Fintype.card V ≤ 24 := by omega
  have hno : ∀ l : List V, l.length ∈ [4, 8, 16] → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False := by
    intro l hmem hnd hch hcl
    have h3 : 3 ≤ l.length := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    obtain ⟨v, c, hc, hl⟩ := W3TriContract.walk_isCycle_of_ring h3 hnd hch hcl
    have h48 := hcyc v c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h4 | h8 | h16
    · exact h48.1 (hl.trans h4)
    · exact h48.2.1 (hl.trans h8)
    · exact h48.2.2 (hl.trans h16)
  let ctx : W3TriFreeNonCubicFast.Context G := ⟨fun v => hmin.trans (G.minDegree_le_degree v), htf, hno⟩
  rcases hpat with h0 | h1 | h2
  · exact W3TFNCCert.ref0 ctx hn24 h0
  · exact W3TFNCCert.ref1 ctx hn24 h1
  · exact W3TFNCCert.ref2 ctx hn24 h2
