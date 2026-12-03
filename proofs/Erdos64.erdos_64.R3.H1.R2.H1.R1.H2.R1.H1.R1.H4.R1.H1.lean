import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H4.R1.H1`

Closes all even cubic orders up to `N = 28` avoiding `C4, C8, C16` using 960-bit
bitmask certificate streams (293 words across 40 chunked leaves).

Credit: @animeinc
-/

/- Fast bitmask-based bounded-search certificate verifier for cubic graphs
avoiding 3-, 4-, 8-, and 16-cycles. -/

namespace W3TriFast
open SimpleGraph Finset

def MASK64 : Nat := 0xffffffffffffffff

def hasBit (m i : Nat) : Bool := ((m >>> i) &&& 1) == 1

def row (M u : Nat) : Nat := (M >>> (u * 64)) &&& MASK64

def hasEdge (E u v : Nat) : Bool := hasBit E (u * 64 + v)

def setEdge (M u v : Nat) : Nat :=
  M ||| (1 <<< (u * 64 + v)) ||| (1 <<< (v * 64 + u))

def addNb (d1 d2 n0 n1 n2 u v : Nat) : Nat × Nat × Nat :=
  if !hasBit d1 u then (n0 ||| (v <<< (u * 6)), n1, n2)
  else if !hasBit d2 u then (n0, n1 ||| (v <<< (u * 6)), n2)
  else (n0, n1, n2 ||| (v <<< (u * 6)))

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

def followSteps (E n0 n1 n2 k : Nat) (s : Nat) : Nat → Nat → Nat → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Option Nat)
    (fun _ cur _ _ => some cur)
    (fun _ ih prev cur seen code =>
      let a0 := (n0 >>> (cur * 6)) &&& 63
      let a1 := (n1 >>> (cur * 6)) &&& 63
      let a2 := (n2 >>> (cur * 6)) &&& 63
      let ch := (code &&& 1) == 1
      let nxt :=
        if a0 == prev then (if ch then a2 else a1)
        else if a1 == prev then (if ch then a2 else a0)
        else (if ch then a1 else a0)
      if nxt < k && !hasBit seen nxt && hasEdge E cur nxt then
        ih cur nxt (seen ||| (1 <<< nxt)) (code >>> 1)
      else none)
    s

def followPath (E n0 n1 n2 k u steps code : Nat) : Option Nat :=
  let a0 := (n0 >>> (u * 6)) &&& 63
  let a1 := (n1 >>> (u * 6)) &&& 63
  let nxt := if (code &&& 1) == 1 then a1 else a0
  if nxt < k && nxt != u && hasEdge E u nxt then
    followSteps E n0 n1 n2 k steps u nxt ((1 <<< u) ||| (1 <<< nxt)) (code >>> 1)
  else none

/-- Read `nbits` bits (at most 240) from a stream of 240-bit words. -/
def readBits (nbits : Nat) (ws : List Nat) (buf bits : Nat) : Option (Nat × List Nat × Nat × Nat) :=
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

def readWits (E n0 n1 n2 k u : Nat) (wf : Nat) :
    Nat → List Nat → Nat → Nat → Option (Nat × List Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List Nat → Nat → Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ _ _ _ => none)
    (fun _ ih acc ws buf bits =>
      match readBits 1 ws buf bits with
      | none => none
      | some (more, ws1, buf1, bits1) =>
        if more == 0 then some (acc, ws1, buf1, bits1)
        else
          match readBits 1 ws1 buf1 bits1 with
          | none => none
          | some (kind, ws2, buf2, bits2) =>
            let (nb, steps) := if kind == 0 then (7, 6) else (15, 14)
            match readBits nb ws2 buf2 bits2 with
            | none => none
            | some (code, ws3, buf3, bits3) =>
              match followPath E n0 n1 n2 k u steps code with
              | none => none
              | some v => ih (acc ||| (1 <<< v)) ws3 buf3 bits3)
    wf

def verifyStream (N : Nat) (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    List Nat → Nat → Nat → Option (List Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
      List Nat → Nat → Nat → Option (List Nat × Nat × Nat))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => none)
    (fun _ ih k E X d1 d2 d3 n0 n1 n2 ws buf bits =>
      match readBits 2 ws buf bits with
      | none => none
      | some (tag, ws1, buf1, bits1) =>
        if tag == 0 then
          match readBits 12 ws1 buf1 bits1 with
          | none => none
          | some (uv, ws2, buf2, bits2) =>
            let u := uv &&& 63
            let v := uv >>> 6
            if u < k && v < k && u != v && !hasEdge E u v then
              let E' := setEdge E u v
              let b := (1 <<< u) ||| (1 <<< v)
              let d3' := d3 ||| (d2 &&& b)
              let d2' := d2 ||| (d1 &&& b)
              let d1' := d1 ||| b
              let (n0a, n1a, n2a) := addNb d1 d2 n0 n1 n2 u v
              let (n0b, n1b, n2b) := addNb d1 d2 n0a n1a n2a v u
              match ih k E' X d1' d2' d3' n0b n1b n2b ws2 buf2 bits2 with
              | none => none
              | some (ws3, buf3, bits3) =>
                let X' := setEdge X u v
                ih k E X' d1 d2 d3 n0 n1 n2 ws3 buf3 bits3
            else none
        else if tag == 1 then
          match readBits 6 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k && k < 64 then
              match readWits E n0 n1 n2 k u 64 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
                if countAvail ru blocked k 0 < 3 then
                  let E' := setEdge E u k
                  let b := (1 <<< u) ||| (1 <<< k)
                  let d3' := d3 ||| (d2 &&& b)
                  let d2' := d2 ||| (d1 &&& b)
                  let d1' := d1 ||| b
                  let (n0a, n1a, n2a) := addNb d1 d2 n0 n1 n2 u k
                  let (n0b, n1b, n2b) := addNb d1 d2 n0a n1a n2a k u
                  ih (k + 1) E' X d1' d2' d3' n0b n1b n2b ws3 buf3 bits3
                else none
            else none
        else if tag == 2 then
          match readBits 6 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k then
              match readWits E n0 n1 n2 k u 64 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
                if countAvail ru blocked k 0 + (N - k) < 3 then
                  some (ws3, buf3, bits3)
                else none
            else none
        else none)
    fuel

/- ### Bitwise bridge lemmas -/

private theorem hasBit_eq_testBit (m i : Nat) : hasBit m i = m.testBit i := by
  simp only [hasBit, Nat.testBit, Nat.land_comm 1 (m >>> i), Nat.and_one_is_mod]
  cases h : (m >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hk : (m >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have : k = 0 := by omega
    subst this
    rfl

private theorem hasBit_zero (i : Nat) : hasBit 0 i = false := by
  simp [hasBit_eq_testBit]

private theorem hasBit_lor (a b i : Nat) : hasBit (a ||| b) i = (hasBit a i || hasBit b i) := by
  simp [hasBit_eq_testBit]

private theorem hasBit_land (a b i : Nat) : hasBit (a &&& b) i = (hasBit a i && hasBit b i) := by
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

private theorem testBit_MASK64 {v : Nat} (hv : v < 64) : MASK64.testBit v = true := by
  have hm : MASK64 = 2 ^ 64 - 1 := by decide
  rw [hm, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hv

private theorem hasBit_row {M u v : Nat} (hv : v < 64) :
    hasBit (row M u) v = hasEdge M u v := by
  simp only [row, hasEdge, hasBit_eq_testBit, Nat.testBit_land, Nat.testBit_shiftRight,
    testBit_MASK64 hv, Bool.and_true]

private theorem hasEdge_setEdge {M u v a b : Nat}
    (hu : u < 64) (hv : v < 64) (_ha : a < 64) (hb : b < 64) :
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

/- ### Graph context and labelling invariants -/

structure Context {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  cubic : ∀ v, G.degree v = 3
  forbiddenRing : ∀ l : List V, l.length ∈ [4, 8, 16] → l.Nodup → l.IsChain G.Adj →
    (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False

structure FastLabelling {V : Type*} (G : SimpleGraph V) (k E X d1 d2 d3 : Nat)
    (f : Nat → V) : Prop where
  hk : k ≤ 64
  inj : ∀ ⦃i j⦄, i < k → j < k → f i = f j → i = j
  symm : ∀ ⦃i j⦄, i < 64 → j < 64 → hasEdge E i j = hasEdge E j i
  edge : ∀ ⦃i j⦄, i < k → j < k → hasEdge E i j = true → G.Adj (f i) (f j)
  missing : ∀ ⦃i j⦄, i < k → j < k → hasEdge X i j = true → ¬ G.Adj (f i) (f j)
  edge_bound : ∀ ⦃i j⦄, i < 64 → j < 64 → hasEdge E i j = true → i < k ∧ j < k
  missing_bound : ∀ ⦃i j⦄, i < 64 → j < 64 → hasEdge X i j = true → i < k ∧ j < k
  deg1 : ∀ ⦃i⦄, hasBit d1 i = true → i < k ∧ 1 ≤ ((Finset.range k).filter (fun j => hasEdge E i j)).card
  deg2 : ∀ ⦃i⦄, hasBit d2 i = true → i < k ∧ 2 ≤ ((Finset.range k).filter (fun j => hasEdge E i j)).card
  deg3 : ∀ ⦃i⦄, hasBit d3 i = true → i < k ∧ 3 ≤ ((Finset.range k).filter (fun j => hasEdge E i j)).card

variable {V : Type*} {G : SimpleGraph V}

private theorem FastLabelling.withEdge {k E X d1 d2 d3 : Nat} {f : Nat → V}
    (r : FastLabelling G k E X d1 d2 d3 f) {u v : Nat}
    (hu : u < k) (hv : v < k) (hne : u ≠ v) (hno : hasEdge E u v = false)
    (adj : G.Adj (f u) (f v)) :
    let b := (1 <<< u) ||| (1 <<< v)
    FastLabelling G k (setEdge E u v) X (d1 ||| b) (d2 ||| (d1 &&& b)) (d3 ||| (d2 &&& b)) f := by
  intro b
  have hk := r.hk
  have hno' : hasEdge E v u = false := by rw [r.symm (by omega) (by omega)]; exact hno
  have hsub (i : Nat) (hi : i < k) :
      (Finset.range k).filter (fun j => hasEdge E i j) ⊆
      (Finset.range k).filter (fun j => hasEdge (setEdge E u v) i j) := by
    intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    exact ⟨hj.1, (hasEdge_setEdge (by omega) (by omega) (by omega) (by omega)).mpr (Or.inl hj.2)⟩
  have hcard_le (i : Nat) (hi : i < k) := Finset.card_le_card (hsub i hi)
  have hcard_inc {i t : Nat} (hi : i < k) (ht : t < k) (hnt : hasEdge E i t = false)
      (hadd : hasEdge (setEdge E u v) i t = true) :
      ((Finset.range k).filter (fun j => hasEdge E i j)).card + 1 ≤
      ((Finset.range k).filter (fun j => hasEdge (setEdge E u v) i j)).card := by
    have hmem : t ∈ (Finset.range k).filter (fun j => hasEdge (setEdge E u v) i j) :=
      mem_filter.mpr ⟨mem_range.mpr ht, hadd⟩
    have hnmem : t ∉ (Finset.range k).filter (fun j => hasEdge E i j) := by
      simp [hnt]
    have hss : (Finset.range k).filter (fun j => hasEdge E i j) ⊂
        (Finset.range k).filter (fun j => hasEdge (setEdge E u v) i j) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub i hi, fun he => hnmem (he ▸ hmem)⟩
    exact Finset.card_lt_card hss
  have hinc_u := hcard_inc hu hv hno
    ((hasEdge_setEdge (by omega) (by omega) (by omega) (by omega)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hinc_v := hcard_inc hv hu hno'
    ((hasEdge_setEdge (by omega) (by omega) (by omega) (by omega)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hbi {i : Nat} (hb : hasBit b i = true) : i = u ∨ i = v := by
    simp only [b, hasBit_lor, hasBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hb
    exact hb.imp Eq.symm Eq.symm
  refine ⟨hk, r.inj, ?_, ?_, r.missing, ?_, r.missing_bound, ?_, ?_, ?_⟩
  · intro i j hi hj
    apply Bool.eq_iff_iff.mpr
    rw [hasEdge_setEdge (by omega) (by omega) hi hj, hasEdge_setEdge (by omega) (by omega) hj hi,
      r.symm hi hj]
    tauto
  · intro i j hi hj h
    rcases (hasEdge_setEdge (by omega) (by omega) (by omega) (by omega)).mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r.edge hi hj h
    · exact adj
    · exact adj.symm
  · intro i j hi hj h
    rcases (hasEdge_setEdge (by omega) (by omega) hi hj).mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r.edge_bound hi hj h
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  · intro i h
    simp only [hasBit_lor, Bool.or_eq_true] at h
    rcases h with h | hb
    · obtain ⟨hi, hle⟩ := r.deg1 h
      exact ⟨hi, hle.trans (hcard_le i hi)⟩
    · rcases hbi hb with rfl | rfl
      · exact ⟨hu, by omega⟩
      · exact ⟨hv, by omega⟩
  · intro i h
    simp only [hasBit_lor, hasBit_land, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, hb⟩
    · obtain ⟨hi, hle⟩ := r.deg2 h
      exact ⟨hi, hle.trans (hcard_le i hi)⟩
    · obtain ⟨hi, hle⟩ := r.deg1 h1
      rcases hbi hb with rfl | rfl
      · exact ⟨hu, by omega⟩
      · exact ⟨hv, by omega⟩
  · intro i h
    simp only [hasBit_lor, hasBit_land, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h2, hb⟩
    · obtain ⟨hi, hle⟩ := r.deg3 h
      exact ⟨hi, hle.trans (hcard_le i hi)⟩
    · obtain ⟨hi, hle⟩ := r.deg2 h2
      rcases hbi hb with rfl | rfl
      · exact ⟨hu, by omega⟩
      · exact ⟨hv, by omega⟩

private theorem FastLabelling.withoutEdge {k E X d1 d2 d3 : Nat} {f : Nat → V}
    (r : FastLabelling G k E X d1 d2 d3 f) {u v : Nat}
    (hu : u < k) (hv : v < k) (nadj : ¬ G.Adj (f u) (f v)) :
    FastLabelling G k E (setEdge X u v) d1 d2 d3 f := by
  have hk := r.hk
  refine ⟨hk, r.inj, r.symm, r.edge, ?_, r.edge_bound, ?_, r.deg1, r.deg2, r.deg3⟩
  · intro i j hi hj h
    rcases (hasEdge_setEdge (by omega) (by omega) (by omega) (by omega)).mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r.missing hi hj h
    · exact nadj
    · exact fun e => nadj e.symm
  · intro i j hi hj h
    rcases (hasEdge_setEdge (by omega) (by omega) hi hj).mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r.missing_bound hi hj h
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩

private theorem FastLabelling.grow {k E X d1 d2 d3 : Nat} {f : Nat → V}
    (r : FastLabelling G k E X d1 d2 d3 f) {u : Nat} (hu : u < k) (hk' : k < 64)
    (v : V) (adj : G.Adj (f u) v) (fresh : ∀ i < k, f i ≠ v) :
    let b := (1 <<< u) ||| (1 <<< k)
    ∃ g, FastLabelling G (k + 1) (setEdge E u k) X (d1 ||| b) (d2 ||| (d1 &&& b)) (d3 ||| (d2 &&& b)) g := by
  intro b
  let g (i : Nat) := if i = k then v else f i
  have same (i : Nat) (h : i < k) : g i = f i := if_neg (by omega)
  have last : g k = v := if_pos rfl
  have hno : hasEdge E u k = false := by
    by_contra h
    have ht : hasEdge E u k = true := by revert h; cases hasEdge E u k <;> simp
    have := (r.edge_bound (by omega) hk' ht).2
    omega
  have r1 : FastLabelling G (k + 1) E X d1 d2 d3 g := by
    have hcard_le (i : Nat) :
        ((Finset.range k).filter (fun j => hasEdge E i j)).card ≤
        ((Finset.range (k + 1)).filter (fun j => hasEdge E i j)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ k)))
    refine ⟨by omega, ?_, r.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj eq
      by_cases ei : i = k <;> by_cases ej : j = k
      · omega
      · subst i; rw [last, same j (by omega)] at eq; exact (fresh j (by omega) eq.symm).elim
      · subst j; rw [same i (by omega), last] at eq; exact (fresh i (by omega) eq).elim
      · exact r.inj (by omega) (by omega) (by simpa only [same i (by omega), same j (by omega)] using eq)
    · intro i j hi hj h
      have ⟨hi', hj'⟩ := r.edge_bound (by omega) (by omega) h
      rw [same i hi', same j hj']; exact r.edge hi' hj' h
    · intro i j hi hj h
      have ⟨hi', hj'⟩ := r.missing_bound (by omega) (by omega) h
      rw [same i hi', same j hj']; exact r.missing hi' hj' h
    · intro i j hi hj h
      have ⟨hi', hj'⟩ := r.edge_bound hi hj h
      exact ⟨by omega, by omega⟩
    · intro i j hi hj h
      have ⟨hi', hj'⟩ := r.missing_bound hi hj h
      exact ⟨by omega, by omega⟩
    · intro i h; obtain ⟨hi, hle⟩ := r.deg1 h; exact ⟨by omega, hle.trans (hcard_le i)⟩
    · intro i h; obtain ⟨hi, hle⟩ := r.deg2 h; exact ⟨by omega, hle.trans (hcard_le i)⟩
    · intro i h; obtain ⟨hi, hle⟩ := r.deg3 h; exact ⟨by omega, hle.trans (hcard_le i)⟩
  refine ⟨g, r1.withEdge (by omega) (by omega) (by omega) hno ?_⟩
  rw [same u hu, last]; exact adj

/- ### Obstruction soundness -/

private theorem orNeighborsSkip_sound (E mask skip : Nat) :
    ∀ (m acc v : Nat), v < 64 →
      hasBit (orNeighborsSkip E mask skip m acc) v = true →
      hasBit acc v = true ∨ ∃ w < m, w ≠ skip ∧ hasBit mask w = true ∧ hasEdge E w v = true
  | 0, acc, _, _, h => Or.inl h
  | m + 1, acc, v, hv, h => by
    change hasBit (orNeighborsSkip E mask skip m (if m != skip && hasBit mask m then acc ||| row E m else acc)) v = true at h
    rcases orNeighborsSkip_sound E mask skip m _ v hv h with h1 | ⟨w, hw, hne, hm, he⟩
    · split at h1
      · rename_i hcond
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        rw [hasBit_lor, Bool.or_eq_true, hasBit_row hv] at h1
        rcases h1 with hacc | hed
        · exact Or.inl hacc
        · exact Or.inr ⟨m, by omega, hcond.1, hcond.2, hed⟩
      · exact Or.inl h1
    · exact Or.inr ⟨w, by omega, hne, hm, he⟩

private theorem followSteps_sound (E n0 n1 n2 k : Nat) :
    ∀ (s prev cur seen code target : Nat),
      cur < k → hasBit seen cur = true →
      followSteps E n0 n1 n2 k s prev cur seen code = some target →
      ∃ l : List Nat, l.length = s + 1 ∧ l.head? = some cur ∧ l.getLast? = some target ∧
        l.Nodup ∧ (∀ x ∈ l, x < k) ∧ (∀ x ∈ l.tail, hasBit seen x = false) ∧
        l.IsChain (fun a b => hasEdge E a b = true)
  | 0, _, cur, _, _, target, hcur, _, h => by
    change some cur = some target at h
    cases h
    exact ⟨[cur], rfl, rfl, rfl, List.nodup_singleton _, by simpa using hcur, by simp,
      List.isChain_singleton _⟩
  | s + 1, prev, cur, seen, code, target, hcur, hseen, h => by
    dsimp only [followSteps] at h
    set nxt :=
      if ((n0 >>> (cur * 6)) &&& 63) == prev then
        if (code &&& 1) == 1 then (n2 >>> (cur * 6)) &&& 63 else (n1 >>> (cur * 6)) &&& 63
      else if ((n1 >>> (cur * 6)) &&& 63) == prev then
        if (code &&& 1) == 1 then (n2 >>> (cur * 6)) &&& 63 else (n0 >>> (cur * 6)) &&& 63
      else if (code &&& 1) == 1 then (n1 >>> (cur * 6)) &&& 63 else (n0 >>> (cur * 6)) &&& 63
    by_cases hcond : (nxt < k && !hasBit seen nxt && hasEdge E cur nxt) = true
    · rw [if_pos hcond] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨hnxt_lt, hnxt_unseen⟩, hnxt_edge⟩ := hcond
      have hseen' : hasBit (seen ||| (1 <<< nxt)) nxt = true := by
        rw [hasBit_lor, hasBit_one_shl]; simp
      obtain ⟨l, hlen, hhead, hlast, hnd, hlt, htail, hch⟩ :=
        followSteps_sound E n0 n1 n2 k s cur nxt (seen ||| (1 <<< nxt)) (code >>> 1) target
          hnxt_lt hseen' h
      have hne_nil : l ≠ [] := by intro e; rw [e] at hlen; simp at hlen
      obtain ⟨a, tl, rfl⟩ := List.exists_cons_of_ne_nil hne_nil
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have ha_eq : a = nxt := hhead
      rw [ha_eq] at hlast hnd hlt htail hch hlen
      have hcur_not_mem : cur ∉ nxt :: tl := by
        intro hm
        rcases List.mem_cons.mp hm with he | hmem
        · rw [← he, hseen] at hnxt_unseen; cases hnxt_unseen
        · have hf := htail cur hmem
          rw [hasBit_lor, hseen] at hf; simp at hf
      refine ⟨cur :: nxt :: tl, by simp [hlen], rfl, ?_, List.nodup_cons.mpr ⟨hcur_not_mem, hnd⟩,
        ?_, ?_, List.isChain_cons_cons.mpr ⟨hnxt_edge, hch⟩⟩
      · simpa using hlast
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact hcur
        · exact hlt x hm
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact hnxt_unseen
        · have hf := htail x hm
          rw [hasBit_lor, Bool.or_eq_false_iff] at hf
          exact hf.1
    · rw [if_neg hcond] at h; cases h

private theorem followPath_sound {k E X d1 d2 d3 n0 n1 n2 u steps code target : Nat}
    {f : Nat → V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (r : FastLabelling G k E X d1 d2 d3 f)
    (hu : u < k) (hlen_ok : steps + 2 ∈ [4, 8, 16])
    (hfp : followPath E n0 n1 n2 k u steps code = some target) :
    target < k ∧ ¬ G.Adj (f u) (f target) := by
  unfold followPath at hfp
  dsimp only at hfp
  set nxt := if (code &&& 1) == 1 then (n1 >>> (u * 6)) &&& 63 else (n0 >>> (u * 6)) &&& 63
  by_cases hcond : (nxt < k && nxt != u && hasEdge E u nxt) = true
  · rw [if_pos hcond] at hfp
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
    obtain ⟨⟨hnxt_lt, hnxt_ne⟩, hnxt_edge⟩ := hcond
    have hseen_nxt : hasBit ((1 <<< u) ||| (1 <<< nxt)) nxt = true := by
      rw [hasBit_lor, hasBit_one_shl, hasBit_one_shl]; simp
    obtain ⟨l, hlen, hhead, hlast, hnd, hlt, htail, hch⟩ :=
      followSteps_sound E n0 n1 n2 k steps u nxt ((1 <<< u) ||| (1 <<< nxt)) (code >>> 1) target
        hnxt_lt hseen_nxt hfp
    have hne_nil : l ≠ [] := by intro e; rw [e] at hlen; simp at hlen
    obtain ⟨a, tl, rfl⟩ := List.exists_cons_of_ne_nil hne_nil
    simp only [List.head?_cons, Option.some.injEq] at hhead
    have ha_eq : a = nxt := hhead
    rw [ha_eq] at hlast hnd hlt htail hch hlen
    have htl_len : tl.length = steps := by simpa using hlen
    have htarget_mem : target ∈ nxt :: tl := List.mem_of_getLast? hlast
    have htarget_lt : target < k := hlt target htarget_mem
    refine ⟨htarget_lt, fun adj => ?_⟩
    have hu_not_mem : u ∉ nxt :: tl := by
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · exact hnxt_ne he.symm
      · have hf := htail u hm
        rw [hasBit_lor, hasBit_one_shl] at hf; simp at hf
    let ring := u :: nxt :: tl
    have hring_nd : ring.Nodup := List.nodup_cons.mpr ⟨hu_not_mem, hnd⟩
    have hring_lt : ∀ x ∈ ring, x < k := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hu
      · exact hlt x hm
    have hring_ch : ring.IsChain (fun a b => hasEdge E a b = true) :=
      List.isChain_cons_cons.mpr ⟨hnxt_edge, hch⟩
    have hring_len : (ring.map f).length ∈ [4, 8, 16] := by
      simpa [ring, htl_len] using hlen_ok
    have hring_map_nd : (ring.map f).Nodup :=
      hring_nd.map_on fun i hi j hj eq => r.inj (hring_lt i hi) (hring_lt j hj) eq
    have hring_map_ch : (ring.map f).IsChain G.Adj := by
      rw [List.isChain_map]
      have : ∀ (l' : List Nat), (∀ x ∈ l', x < k) →
          l'.IsChain (fun a b => hasEdge E a b = true) → l'.IsChain (fun a b => G.Adj (f a) (f b)) := by
        intro l'
        induction l' with
        | nil => intros; simp
        | cons x xs ih =>
          cases xs with
          | nil => intros; simp
          | cons y ys =>
            intro hlt' hch'
            obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hch'
            refine List.isChain_cons_cons.mpr ⟨r.edge (hlt' x (by simp)) (hlt' y (by simp)) hxy,
              ih (fun z hz => hlt' z (List.mem_cons_of_mem _ hz)) hrest⟩
      exact this ring hring_lt hring_ch
    apply ctx.forbiddenRing (ring.map f) hring_len hring_map_nd hring_map_ch
    intro hne
    have hgl : ring.getLast (by simp [ring]) = target := by
      have : ring.getLast? = some target := by simpa [ring] using hlast
      rw [List.getLast?_eq_some_getLast (by simp [ring])] at this
      exact Option.some.inj this
    rw [List.getLast_map, hgl]
    simpa [ring] using adj.symm
  · rw [if_neg hcond] at hfp; cases hfp

private theorem readWits_sound {k E X d1 d2 d3 n0 n1 n2 u : Nat}
    {f : Nat → V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (r : FastLabelling G k E X d1 d2 d3 f) (hu : u < k) :
    ∀ (wf acc : Nat) (ws : List Nat) (buf bits : Nat) (extra : Nat) (ws' : List Nat) (buf' bits' : Nat),
      (∀ v < k, hasBit acc v = true → ¬ G.Adj (f u) (f v)) →
      readWits E n0 n1 n2 k u wf acc ws buf bits = some (extra, ws', buf', bits') →
      ∀ v < k, hasBit extra v = true → ¬ G.Adj (f u) (f v)
  | 0, _, _, _, _, _, _, _, _, _, h => by change none = some _ at h; cases h
  | wf + 1, acc, ws, buf, bits, extra, ws', buf', bits', hacc, h => by
    dsimp only [readWits] at h
    cases h1 : readBits 1 ws buf bits with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨more, ws1, buf1, bits1⟩
      rw [h1] at h; dsimp only at h
      by_cases hm : more == 0
      · rw [if_pos hm] at h
        cases h
        exact hacc
      · rw [if_neg hm] at h
        cases h2 : readBits 1 ws1 buf1 bits1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨kind, ws2, buf2, bits2⟩
          rw [h2] at h; dsimp only at h
          cases h3 : readBits (if kind == 0 then 7 else 15) ws2 buf2 bits2 with
          | none =>
            have : (if kind == 0 then (7, 6) else (15, 14)).1 = if kind == 0 then 7 else 15 := by split <;> rfl
            rw [this, h3] at h; cases h
          | some p3 =>
            rcases p3 with ⟨code, ws3, buf3, bits3⟩
            have hfst : (if kind == 0 then (7, 6) else (15, 14)).1 = if kind == 0 then 7 else 15 := by split <;> rfl
            have hsnd : (if kind == 0 then (7, 6) else (15, 14)).2 = if kind == 0 then 6 else 14 := by split <;> rfl
            rw [hfst, hsnd, h3] at h; dsimp only at h
            cases h4 : followPath E n0 n1 n2 k u (if kind == 0 then 6 else 14) code with
            | none => rw [h4] at h; cases h
            | some tgt =>
              rw [h4] at h; dsimp only at h
              have hlen_ok : (if kind == 0 then 6 else 14) + 2 ∈ [4, 8, 16] := by
                split <;> decide
              have ⟨_, hnadj⟩ := followPath_sound ctx r hu hlen_ok h4
              apply readWits_sound ctx r hu wf (acc ||| (1 <<< tgt)) ws3 buf3 bits3 extra ws' buf' bits' _ h
              intro v hv hb
              rw [hasBit_lor, hasBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hb
              rcases hb with hb | rfl
              · exact hacc v hv hb
              · exact hnadj

private theorem blocked_sound {k E X d1 d2 d3 u extra v : Nat}
    {f : Nat → V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (r : FastLabelling G k E X d1 d2 d3 f)
    (hu : u < k) (hv : v < k) (hno : hasEdge E u v = false)
    (hextra : ∀ w < k, hasBit extra w = true → ¬ G.Adj (f u) (f w)) :
    let ru := row E u
    let rn2 := orNeighborsSkip E ru u k 0
    let rn3 := orNeighborsSkip E rn2 u k 0
    let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
    hasBit blocked v = true → ¬ G.Adj (f u) (f v) := by
  classical
  intro ru rn2 rn3 blocked hb adj
  have hk := r.hk
  simp only [blocked, hasBit_lor, Bool.or_eq_true] at hb
  rcases hb with ((((hself | hx) | hd3) | h3) | hex)
  · rw [hasBit_one_shl, decide_eq_true_eq] at hself
    subst hself; exact G.irrefl adj
  · rw [hasBit_row (by omega)] at hx
    exact r.missing hu hv hx adj
  · obtain ⟨_, hcard⟩ := r.deg3 hd3
    have hno' : hasEdge E v u = false := by rw [r.symm (by omega) (by omega)]; exact hno
    let S := ((Finset.range k).filter (fun j => hasEdge E v j)).image f
    have hScard : S.card = ((Finset.range k).filter (fun j => hasEdge E v j)).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb' eq
      exact r.inj (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb').1) eq
    have hSsub : S ⊆ G.neighborFinset (f v) := by
      intro x hx'
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx'
      obtain ⟨hjlt, hjadj⟩ := mem_filter.mp hj
      exact (G.mem_neighborFinset _ _).mpr (r.edge hv (mem_range.mp hjlt) hjadj)
    have hfu_not : f u ∉ S := by
      intro hm
      obtain ⟨j, hj, eq⟩ := mem_image.mp hm
      obtain ⟨hjlt, hjadj⟩ := mem_filter.mp hj
      have : j = u := r.inj (mem_range.mp hjlt) hu eq
      subst this; rw [hno'] at hjadj; cases hjadj
    have hsub' : insert (f u) S ⊆ G.neighborFinset (f v) := by
      intro x hx'
      rcases mem_insert.mp hx' with rfl | hm
      · exact (G.mem_neighborFinset _ _).mpr adj.symm
      · exact hSsub hm
    have hle := Finset.card_le_card hsub'
    rw [Finset.card_insert_of_notMem hfu_not, hScard, G.card_neighborFinset_eq_degree, ctx.cubic] at hle
    omega
  · rcases orNeighborsSkip_sound E rn2 u k 0 v (by omega) h3 with h0 | ⟨x, hx, hxu, hrn2x, hxv⟩
    · rw [hasBit_zero] at h0; cases h0
    · rcases orNeighborsSkip_sound E ru u k 0 x (by omega) hrn2x with h0 | ⟨w, hw, hwu, hruw, hwx⟩
      · rw [hasBit_zero] at h0; cases h0
      · rw [hasBit_row (by omega)] at hruw
        have hne_uv : u ≠ v := fun e => G.irrefl (e ▸ adj)
        have hne_wx : w ≠ x := fun e => G.irrefl (e ▸ r.edge hw hx hwx)
        have hne_xv : x ≠ v := fun e => G.irrefl (e ▸ r.edge hx hv hxv)
        have hne_wv : w ≠ v := by rintro rfl; rw [hno] at hruw; cases hruw
        have hnd : ([u, w, x, v].map f).Nodup := by
          apply List.Nodup.map_on (fun i hi j hj eq => ?_)
          · simp [hwu.symm, hxu.symm, hne_uv, hne_wx, hne_wv, hne_xv]
          · have hi' : i < k := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl <;> assumption
            have hj' : j < k := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl | rfl <;> assumption
            exact r.inj hi' hj' eq
        apply ctx.forbiddenRing ([u, w, x, v].map f) (by simp) hnd
        · simp [r.edge hu hw hruw, r.edge hw hx hwx, r.edge hx hv hxv]
        · intro _; simpa using adj.symm
  · exact hextra v hv hex adj

private theorem countAvail_eq (ru blocked : Nat) :
    ∀ (m acc : Nat), countAvail ru blocked m acc =
      acc + ((Finset.range m).filter (fun i => hasBit ru i || !hasBit blocked i)).card
  | 0, acc => by change acc = _; simp
  | m + 1, acc => by
    change countAvail ru blocked m (if hasBit ru m || !hasBit blocked m then acc + 1 else acc) = _
    rw [countAvail_eq ru blocked m, Finset.range_add_one, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · rfl

private theorem inside_count {k E X d1 d2 d3 u extra : Nat} {f : Nat → V}
    [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (r : FastLabelling G k E X d1 d2 d3 f) (hu : u < k)
    (hextra : ∀ w < k, hasBit extra w = true → ¬ G.Adj (f u) (f w))
    (s : Finset V) (hs : ∀ x ∈ s, G.Adj (f u) x ∧ ∃ i < k, f i = x) :
    let ru := row E u
    let rn2 := orNeighborsSkip E ru u k 0
    let rn3 := orNeighborsSkip E rn2 u k 0
    let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
    s.card ≤ countAvail ru blocked k 0 := by
  classical
  intro ru rn2 rn3 blocked
  rw [countAvail_eq, Nat.zero_add]
  have hk := r.hk
  have hsub : s ⊆ ((Finset.range k).filter (fun i => hasBit ru i || !hasBit blocked i)).image f := by
    intro x hx
    obtain ⟨adj, i, hi, rfl⟩ := hs x hx
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, ?_⟩, rfl⟩
    by_cases he : hasEdge E u i = true
    · rw [Bool.or_eq_true, hasBit_row (by omega)]; exact Or.inl he
    · have hno : hasEdge E u i = false := by revert he; cases hasEdge E u i <;> simp
      rw [Bool.or_eq_true, Bool.not_eq_true']
      right
      cases hb : hasBit blocked i with
      | false => rfl
      | true => exact (blocked_sound ctx r hu hi hno hextra hb adj).elim
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem need_fresh {k E X d1 d2 d3 u extra : Nat} {f : Nat → V}
    [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (r : FastLabelling G k E X d1 d2 d3 f) (hu : u < k) (hk' : k < 64)
    (hextra : ∀ w < k, hasBit extra w = true → ¬ G.Adj (f u) (f w))
    (few :
      let ru := row E u
      let rn2 := orNeighborsSkip E ru u k 0
      let rn3 := orNeighborsSkip E rn2 u k 0
      let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
      countAvail ru blocked k 0 < 3) :
    let b := (1 <<< u) ||| (1 <<< k)
    ∃ g, FastLabelling G (k + 1) (setEdge E u k) X (d1 ||| b) (d2 ||| (d1 &&& b)) (d3 ||| (d2 &&& b)) g := by
  classical
  by_cases has : ∃ v, G.Adj (f u) v ∧ ∀ i < k, f i ≠ v
  · obtain ⟨v, adj, hv⟩ := has
    exact r.grow hu hk' v adj hv
  · push Not at has
    have hcnt := inside_count ctx r hu hextra (G.neighborFinset (f u)) (fun x hx => by
      have e := (G.mem_neighborFinset _ _).mp hx
      exact ⟨e, has x e⟩)
    rw [G.card_neighborFinset_eq_degree, ctx.cubic] at hcnt
    omega

private theorem room {k E X d1 d2 d3 u extra N : Nat} {f : Nat → V}
    [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (r : FastLabelling G k E X d1 d2 d3 f) (hu : u < k)
    (hextra : ∀ w < k, hasBit extra w = true → ¬ G.Adj (f u) (f w))
    (hn : Fintype.card V ≤ N) :
    let ru := row E u
    let rn2 := orNeighborsSkip E ru u k 0
    let rn3 := orNeighborsSkip E rn2 u k 0
    let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
    3 ≤ countAvail ru blocked k 0 + (N - k) := by
  classical
  let s := (Finset.range k).image f
  let t := G.neighborFinset (f u)
  have hcnt := inside_count ctx r hu hextra (t ∩ s) (fun x hx => by
    rcases mem_inter.mp hx with ⟨e, h⟩
    rcases mem_image.mp h with ⟨i, hi, rfl⟩
    exact ⟨(G.mem_neighborFinset _ _).mp e, i, mem_range.mp hi, rfl⟩)
  have hscard : s.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj eq
    exact r.inj (mem_range.mp hi) (mem_range.mp hj) eq
  have hsub : t \ s ⊆ Finset.univ \ s :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl s)
  have houter := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hscard] at houter
  have hdecomp := Finset.card_sdiff_add_card_inter t s
  have hct : t.card = 3 := (G.card_neighborFinset_eq_degree _).trans (ctx.cubic _)
  omega

/- ### Main stream verifier soundness -/

private theorem verifyStream_succ (N fuel k E X d1 d2 d3 n0 n1 n2 : Nat)
    (ws : List Nat) (buf bits : Nat) :
    verifyStream N (fuel + 1) k E X d1 d2 d3 n0 n1 n2 ws buf bits =
      match readBits 2 ws buf bits with
      | none => none
      | some (tag, ws1, buf1, bits1) =>
        if tag == 0 then
          match readBits 12 ws1 buf1 bits1 with
          | none => none
          | some (uv, ws2, buf2, bits2) =>
            let u := uv &&& 63
            let v := uv >>> 6
            if u < k && v < k && u != v && !hasEdge E u v then
              let E' := setEdge E u v
              let b := (1 <<< u) ||| (1 <<< v)
              let d3' := d3 ||| (d2 &&& b)
              let d2' := d2 ||| (d1 &&& b)
              let d1' := d1 ||| b
              let (n0a, n1a, n2a) := addNb d1 d2 n0 n1 n2 u v
              let (n0b, n1b, n2b) := addNb d1 d2 n0a n1a n2a v u
              match verifyStream N fuel k E' X d1' d2' d3' n0b n1b n2b ws2 buf2 bits2 with
              | none => none
              | some (ws3, buf3, bits3) =>
                let X' := setEdge X u v
                verifyStream N fuel k E X' d1 d2 d3 n0 n1 n2 ws3 buf3 bits3
            else none
        else if tag == 1 then
          match readBits 6 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k && k < 64 then
              match readWits E n0 n1 n2 k u 64 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
                if countAvail ru blocked k 0 < 3 then
                  let E' := setEdge E u k
                  let b := (1 <<< u) ||| (1 <<< k)
                  let d3' := d3 ||| (d2 &&& b)
                  let d2' := d2 ||| (d1 &&& b)
                  let d1' := d1 ||| b
                  let (n0a, n1a, n2a) := addNb d1 d2 n0 n1 n2 u k
                  let (n0b, n1b, n2b) := addNb d1 d2 n0a n1a n2a k u
                  verifyStream N fuel (k + 1) E' X d1' d2' d3' n0b n1b n2b ws3 buf3 bits3
                else none
            else none
        else if tag == 2 then
          match readBits 6 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k then
              match readWits E n0 n1 n2 k u 64 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
                if countAvail ru blocked k 0 + (N - k) < 3 then
                  some (ws3, buf3, bits3)
                else none
            else none
        else none := rfl

theorem verifyStream_sound [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {N : Nat} (hn : Fintype.card V ≤ N) :
    ∀ (fuel k E X d1 d2 d3 n0 n1 n2 : Nat) (ws : List Nat) (buf bits : Nat) (f : Nat → V),
      FastLabelling G k E X d1 d2 d3 f →
      (verifyStream N fuel k E X d1 d2 d3 n0 n1 n2 ws buf bits).isSome = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by change Option.isSome none = true at h; cases h
  | fuel + 1, k, E, X, d1, d2, d3, n0, n1, n2, ws, buf, bits, f, r, h => by
    rw [verifyStream_succ] at h
    cases hr : readBits 2 ws buf bits with
    | none => rw [hr] at h; simp at h
    | some p =>
      rcases p with ⟨tag, ws1, buf1, bits1⟩
      rw [hr] at h; dsimp only at h
      by_cases ht0 : tag == 0
      · rw [if_pos ht0] at h
        cases h2 : readBits 12 ws1 buf1 bits1 with
        | none => rw [h2] at h; simp at h
        | some p2 =>
          rcases p2 with ⟨uv, ws2, buf2, bits2⟩
          rw [h2] at h; dsimp only at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
            obtain ⟨⟨⟨hu, hv⟩, hne⟩, hno⟩ := hcond
            cases h3 : verifyStream N fuel k (setEdge E (uv &&& 63) (uv >>> 6)) X _ _ _ _ _ _ ws2 buf2 bits2 with
            | none => rw [h3] at h; simp at h
            | some p3 =>
              rcases p3 with ⟨ws3, buf3, bits3⟩
              rw [h3] at h; dsimp only at h
              by_cases hadj : G.Adj (f (uv &&& 63)) (f (uv >>> 6))
              · exact verifyStream_sound ctx hn fuel k _ X _ _ _ _ _ _ ws2 buf2 bits2 f
                  (r.withEdge hu hv hne hno hadj) (by rw [h3]; rfl)
              · exact verifyStream_sound ctx hn fuel k E _ d1 d2 d3 n0 n1 n2 ws3 buf3 bits3 f
                  (r.withoutEdge hu hv hadj) h
          · simp at h
      · rw [if_neg ht0] at h
        by_cases ht1 : tag == 1
        · rw [if_pos ht1] at h
          cases h2 : readBits 6 ws1 buf1 bits1 with
          | none => rw [h2] at h; simp at h
          | some p2 =>
            rcases p2 with ⟨u, ws2, buf2, bits2⟩
            rw [h2] at h; dsimp only at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨hu, hk'⟩ := hcond
              cases h3 : readWits E n0 n1 n2 k u 64 0 ws2 buf2 bits2 with
              | none => rw [h3] at h; simp at h
              | some p3 =>
                rcases p3 with ⟨extra, ws3, buf3, bits3⟩
                rw [h3] at h; dsimp only at h
                split at h
                · rename_i hfew
                  have hextra := readWits_sound ctx r hu 64 0 ws2 buf2 bits2 extra ws3 buf3 bits3
                    (fun v _ hb => by rw [hasBit_zero] at hb; cases hb) h3
                  obtain ⟨g, rg⟩ := need_fresh ctx r hu hk' hextra (by simpa using hfew)
                  exact verifyStream_sound ctx hn fuel (k + 1) _ X _ _ _ _ _ _ ws3 buf3 bits3 g rg h
                · simp at h
            · simp at h
        · rw [if_neg ht1] at h
          by_cases ht2 : tag == 2
          · rw [if_pos ht2] at h
            cases h2 : readBits 6 ws1 buf1 bits1 with
            | none => rw [h2] at h; simp at h
            | some p2 =>
              rcases p2 with ⟨u, ws2, buf2, bits2⟩
              rw [h2] at h; dsimp only at h
              split at h
              · rename_i hu
                cases h3 : readWits E n0 n1 n2 k u 64 0 ws2 buf2 bits2 with
                | none => rw [h3] at h; simp at h
                | some p3 =>
                  rcases p3 with ⟨extra, ws3, buf3, bits3⟩
                  rw [h3] at h; dsimp only at h
                  split at h
                  · rename_i hbad
                    have hextra := readWits_sound ctx r hu 64 0 ws2 buf2 bits2 extra ws3 buf3 bits3
                      (fun v _ hb => by rw [hasBit_zero] at hb; cases hb) h3
                    have hrm := room ctx r hu hextra hn
                    omega
                  · simp at h
              · simp at h
          · rw [if_neg ht2] at h; simp at h


/- ### Cover tree verifier with edges and non-edges -/

def addEdgeState (k E d1 d2 d3 n0 n1 n2 u v : Nat) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  if u < k && v < k && u != v && !hasEdge E u v then
    let E' := setEdge E u v
    let b := (1 <<< u) ||| (1 <<< v)
    let d3' := d3 ||| (d2 &&& b)
    let d2' := d2 ||| (d1 &&& b)
    let d1' := d1 ||| b
    let (n0a, n1a, n2a) := addNb d1 d2 n0 n1 n2 u v
    let (n0b, n1b, n2b) := addNb d1 d2 n0a n1a n2a v u
    some (E', d1', d2', d3', n0b, n1b, n2b)
  else none

def buildEdges (k : Nat) : List (Nat × Nat) →
    Nat × Nat × Nat × Nat × Nat × Nat × Nat →
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  | [], st => some st
  | (u, v) :: rest, (E, d1, d2, d3, n0, n1, n2) =>
    match addEdgeState k E d1 d2 d3 n0 n1 n2 u v with
    | none => none
    | some st' => buildEdges k rest st'

def buildNonEdges (k : Nat) : List (Nat × Nat) → Nat → Option Nat
  | [], X => some X
  | (u, v) :: rest, X =>
    if u < k && v < k then buildNonEdges k rest (setEdge X u v) else none

def buildInit (k : Nat) (edges nonEdges : List (Nat × Nat)) :=
  match buildEdges k edges (0, 0, 0, 0, 0, 0, 0), buildNonEdges k nonEdges 0 with
  | some (E, d1, d2, d3, n0, n1, n2), some X => some (E, X, d1, d2, d3, n0, n1, n2)
  | _, _ => none

def readPerm (k : Nat) (cnt : Nat) :
    Nat → List Nat → Nat → Nat → Option (List Nat × List Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List Nat → Nat → Nat → Option (List Nat × List Nat × Nat × Nat))
    (fun _ ws buf bits => some ([], ws, buf, bits))
    (fun _ ih seen ws buf bits =>
      match readBits 6 ws buf bits with
      | none => none
      | some (x, ws1, buf1, bits1) =>
        if x < k && !hasBit seen x then
          match ih (seen ||| (1 <<< x)) ws1 buf1 bits1 with
          | none => none
          | some (rest, ws2, buf2, bits2) => some (x :: rest, ws2, buf2, bits2)
        else none)
    cnt

def checkIncluded (E X : Nat) (perm : List Nat) (edges nonEdges : List (Nat × Nat)) : Bool :=
  (edges.all fun e => e.1 < perm.length && e.2 < perm.length &&
    hasEdge E (perm[e.1]?.getD 0) (perm[e.2]?.getD 0)) &&
  (nonEdges.all fun e => e.1 < perm.length && e.2 < perm.length &&
    hasEdge X (perm[e.1]?.getD 0) (perm[e.2]?.getD 0))

abbrev AtlasEntry := Nat × List (Nat × Nat) × List (Nat × Nat)

def verifyCover (atlas : List AtlasEntry) (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    List Nat → Nat → Nat → Option (List Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
      List Nat → Nat → Nat → Option (List Nat × Nat × Nat))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => none)
    (fun _ ih k E X d1 d2 d3 n0 n1 n2 ws buf bits =>
      match readBits 2 ws buf bits with
      | none => none
      | some (tag, ws1, buf1, bits1) =>
        if tag == 0 then
          match readBits 12 ws1 buf1 bits1 with
          | none => none
          | some (uv, ws2, buf2, bits2) =>
            let u := uv &&& 63
            let v := uv >>> 6
            if u < k && v < k && u != v && !hasEdge E u v then
              let E' := setEdge E u v
              let b := (1 <<< u) ||| (1 <<< v)
              let d3' := d3 ||| (d2 &&& b)
              let d2' := d2 ||| (d1 &&& b)
              let d1' := d1 ||| b
              let (n0a, n1a, n2a) := addNb d1 d2 n0 n1 n2 u v
              let (n0b, n1b, n2b) := addNb d1 d2 n0a n1a n2a v u
              match ih k E' X d1' d2' d3' n0b n1b n2b ws2 buf2 bits2 with
              | none => none
              | some (ws3, buf3, bits3) =>
                let X' := setEdge X u v
                ih k E X' d1 d2 d3 n0 n1 n2 ws3 buf3 bits3
            else none
        else if tag == 1 then
          match readBits 6 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k && k < 64 then
              match readWits E n0 n1 n2 k u 64 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
                if countAvail ru blocked k 0 < 3 then
                  let E' := setEdge E u k
                  let b := (1 <<< u) ||| (1 <<< k)
                  let d3' := d3 ||| (d2 &&& b)
                  let d2' := d2 ||| (d1 &&& b)
                  let d1' := d1 ||| b
                  let (n0a, n1a, n2a) := addNb d1 d2 n0 n1 n2 u k
                  let (n0b, n1b, n2b) := addNb d1 d2 n0a n1a n2a k u
                  ih (k + 1) E' X d1' d2' d3' n0b n1b n2b ws3 buf3 bits3
                else none
            else none
        else if tag == 3 then
          match readBits 6 ws1 buf1 bits1 with
          | none => none
          | some (pidx, ws2, buf2, bits2) =>
            match atlas[pidx]? with
            | none => none
            | some (pk, pEdges, pNonEdges) =>
              match readPerm k pk 0 ws2 buf2 bits2 with
              | none => none
              | some (perm, ws3, buf3, bits3) =>
                if checkIncluded E X perm pEdges pNonEdges then some (ws3, buf3, bits3) else none
        else none)
    fuel

private theorem emptyLabelling {V : Type*} {G : SimpleGraph V} {k : Nat} {g : Nat → V}
    (hk : k ≤ 64) (hinj : ∀ ⦃i j⦄, i < k → j < k → g i = g j → i = j) :
    FastLabelling G k 0 0 0 0 0 g := by
  refine ⟨hk, hinj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro i; try intro j
  all_goals simp [hasEdge, hasBit_zero] at *

private theorem buildEdges_sound {V : Type*} {G : SimpleGraph V} {k : Nat} {g : Nat → V} :
    ∀ (edges : List (Nat × Nat)) (E d1 d2 d3 n0 n1 n2 E' d1' d2' d3' n0' n1' n2' : Nat),
      FastLabelling G k E 0 d1 d2 d3 g →
      (∀ e ∈ edges, G.Adj (g e.1) (g e.2)) →
      buildEdges k edges (E, d1, d2, d3, n0, n1, n2) = some (E', d1', d2', d3', n0', n1', n2') →
      FastLabelling G k E' 0 d1' d2' d3' g
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, r, _, h => by cases h; exact r
  | (u, v) :: rest, E, d1, d2, d3, n0, n1, n2, E', d1', d2', d3', n0', n1', n2', r, hadj, h => by
    unfold buildEdges at h
    cases hstep : addEdgeState k E d1 d2 d3 n0 n1 n2 u v with
    | none => rw [hstep] at h; cases h
    | some st' =>
      rw [hstep] at h
      unfold addEdgeState at hstep
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
        obtain ⟨⟨⟨hu, hv⟩, hne⟩, hno⟩ := hcond
        cases hstep
        have huv : G.Adj (g u) (g v) := hadj (u, v) (List.mem_cons_self ..)
        have r' := r.withEdge hu hv hne hno huv
        exact buildEdges_sound rest _ _ _ _ _ _ _ E' d1' d2' d3' n0' n1' n2' r'
          (fun e he => hadj e (List.mem_cons_of_mem _ he)) h
      · cases hstep

private theorem buildNonEdges_sound {V : Type*} {G : SimpleGraph V} {k E d1 d2 d3 : Nat} {g : Nat → V} :
    ∀ (nonEdges : List (Nat × Nat)) (X X' : Nat),
      FastLabelling G k E X d1 d2 d3 g →
      (∀ e ∈ nonEdges, ¬ G.Adj (g e.1) (g e.2)) →
      buildNonEdges k nonEdges X = some X' →
      FastLabelling G k E X' d1 d2 d3 g
  | [], _, _, r, _, h => by cases h; exact r
  | (u, v) :: rest, X, X', r, hnadj, h => by
    unfold buildNonEdges at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hu, hv⟩ := hcond
      have huv : ¬ G.Adj (g u) (g v) := hnadj (u, v) (List.mem_cons_self ..)
      exact buildNonEdges_sound rest (setEdge X u v) X' (r.withoutEdge hu hv huv)
        (fun e he => hnadj e (List.mem_cons_of_mem _ he)) h
    · cases h

private theorem buildInit_sound {V : Type*} {G : SimpleGraph V} {k : Nat} {g : Nat → V}
    {edges nonEdges : List (Nat × Nat)} {E X d1 d2 d3 n0 n1 n2 : Nat}
    (hk : k ≤ 64) (hinj : ∀ ⦃i j⦄, i < k → j < k → g i = g j → i = j)
    (hadj : ∀ e ∈ edges, G.Adj (g e.1) (g e.2))
    (hnadj : ∀ e ∈ nonEdges, ¬ G.Adj (g e.1) (g e.2))
    (hb : buildInit k edges nonEdges = some (E, X, d1, d2, d3, n0, n1, n2)) :
    FastLabelling G k E X d1 d2 d3 g := by
  unfold buildInit at hb
  cases h1 : buildEdges k edges (0, 0, 0, 0, 0, 0, 0) with
  | none => rw [h1] at hb; cases hb
  | some st =>
    rcases st with ⟨E1, d11, d21, d31, n01, n11, n21⟩
    cases h2 : buildNonEdges k nonEdges 0 with
    | none => rw [h1, h2] at hb; cases hb
    | some X1 =>
      rw [h1, h2] at hb; cases hb
      have r1 := buildEdges_sound edges 0 0 0 0 0 0 0 E d1 d2 d3 n0 n1 n2 (emptyLabelling hk hinj) hadj h1
      exact buildNonEdges_sound nonEdges 0 X r1 hnadj h2

private theorem readPerm_succ (k cnt seen : Nat) (ws : List Nat) (buf bits : Nat) :
    readPerm k (cnt + 1) seen ws buf bits =
      match readBits 6 ws buf bits with
      | none => none
      | some (x, ws1, buf1, bits1) =>
        if x < k && !hasBit seen x then
          match readPerm k cnt (seen ||| (1 <<< x)) ws1 buf1 bits1 with
          | none => none
          | some (rest, ws2, buf2, bits2) => some (x :: rest, ws2, buf2, bits2)
        else none := rfl

private theorem readPerm_sound (k : Nat) :
    ∀ (cnt seen : Nat) (ws : List Nat) (buf bits : Nat) (perm ws' : List Nat) (buf' bits' : Nat),
      readPerm k cnt seen ws buf bits = some (perm, ws', buf', bits') →
      perm.length = cnt ∧ (∀ x ∈ perm, x < k ∧ hasBit seen x = false) ∧ perm.Nodup
  | 0, _, _, _, _, _, _, _, _, h => by change some ([], _, _, _) = some _ at h; cases h; exact ⟨rfl, by simp, List.nodup_nil⟩
  | cnt + 1, seen, ws, buf, bits, perm, ws', buf', bits', h => by
    rw [readPerm_succ] at h
    cases hr : readBits 6 ws buf bits with
    | none => rw [hr] at h; cases h
    | some p =>
      rcases p with ⟨x, ws1, buf1, bits1⟩
      rw [hr] at h; dsimp only at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        obtain ⟨hx_lt, hx_unseen⟩ := hcond
        cases h2 : readPerm k cnt (seen ||| (1 <<< x)) ws1 buf1 bits1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨rest, ws2, buf2, bits2⟩
          rw [h2] at h; cases h
          obtain ⟨hlen, hmem, hnd⟩ := readPerm_sound k cnt (seen ||| (1 <<< x)) ws1 buf1 bits1 rest ws' buf' bits' h2
          have hx_not : x ∉ rest := by
            intro hm
            have hf := (hmem x hm).2
            rw [hasBit_lor, hasBit_one_shl] at hf; simp at hf
          refine ⟨by simp [hlen], ?_, List.nodup_cons.mpr ⟨hx_not, hnd⟩⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hm
          · exact ⟨hx_lt, hx_unseen⟩
          · obtain ⟨ylt, yns⟩ := hmem y hm
            rw [hasBit_lor, Bool.or_eq_false_iff] at yns
            exact ⟨ylt, yns.1⟩
      · cases h

private theorem verifyCover_succ (atlas : List AtlasEntry) (fuel k E X d1 d2 d3 n0 n1 n2 : Nat)
    (ws : List Nat) (buf bits : Nat) :
    verifyCover atlas (fuel + 1) k E X d1 d2 d3 n0 n1 n2 ws buf bits =
      match readBits 2 ws buf bits with
      | none => none
      | some (tag, ws1, buf1, bits1) =>
        if tag == 0 then
          match readBits 12 ws1 buf1 bits1 with
          | none => none
          | some (uv, ws2, buf2, bits2) =>
            let u := uv &&& 63
            let v := uv >>> 6
            if u < k && v < k && u != v && !hasEdge E u v then
              let E' := setEdge E u v
              let b := (1 <<< u) ||| (1 <<< v)
              let d3' := d3 ||| (d2 &&& b)
              let d2' := d2 ||| (d1 &&& b)
              let d1' := d1 ||| b
              let (n0a, n1a, n2a) := addNb d1 d2 n0 n1 n2 u v
              let (n0b, n1b, n2b) := addNb d1 d2 n0a n1a n2a v u
              match verifyCover atlas fuel k E' X d1' d2' d3' n0b n1b n2b ws2 buf2 bits2 with
              | none => none
              | some (ws3, buf3, bits3) =>
                let X' := setEdge X u v
                verifyCover atlas fuel k E X' d1 d2 d3 n0 n1 n2 ws3 buf3 bits3
            else none
        else if tag == 1 then
          match readBits 6 ws1 buf1 bits1 with
          | none => none
          | some (u, ws2, buf2, bits2) =>
            if u < k && k < 64 then
              match readWits E n0 n1 n2 k u 64 0 ws2 buf2 bits2 with
              | none => none
              | some (extra, ws3, buf3, bits3) =>
                let ru := row E u
                let rn2 := orNeighborsSkip E ru u k 0
                let rn3 := orNeighborsSkip E rn2 u k 0
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn3 ||| extra
                if countAvail ru blocked k 0 < 3 then
                  let E' := setEdge E u k
                  let b := (1 <<< u) ||| (1 <<< k)
                  let d3' := d3 ||| (d2 &&& b)
                  let d2' := d2 ||| (d1 &&& b)
                  let d1' := d1 ||| b
                  let (n0a, n1a, n2a) := addNb d1 d2 n0 n1 n2 u k
                  let (n0b, n1b, n2b) := addNb d1 d2 n0a n1a n2a k u
                  verifyCover atlas fuel (k + 1) E' X d1' d2' d3' n0b n1b n2b ws3 buf3 bits3
                else none
            else none
        else if tag == 3 then
          match readBits 6 ws1 buf1 bits1 with
          | none => none
          | some (pidx, ws2, buf2, bits2) =>
            match atlas[pidx]? with
            | none => none
            | some (pk, pEdges, pNonEdges) =>
              match readPerm k pk 0 ws2 buf2 bits2 with
              | none => none
              | some (perm, ws3, buf3, bits3) =>
                if checkIncluded E X perm pEdges pNonEdges then some (ws3, buf3, bits3) else none
        else none := rfl

private theorem verifyCover_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (atlas : List AtlasEntry) :
    ∀ (fuel k E X d1 d2 d3 n0 n1 n2 : Nat) (ws : List Nat) (buf bits : Nat) (f : Nat → V),
      FastLabelling G k E X d1 d2 d3 f →
      (verifyCover atlas fuel k E X d1 d2 d3 n0 n1 n2 ws buf bits).isSome = true →
      ∃ pat ∈ atlas, ∃ g : Nat → V,
        (∀ ⦃i j⦄, i < pat.1 → j < pat.1 → g i = g j → i = j) ∧
        (∀ e ∈ pat.2.1, G.Adj (g e.1) (g e.2)) ∧
        (∀ e ∈ pat.2.2, ¬ G.Adj (g e.1) (g e.2))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by change Option.isSome none = true at h; cases h
  | fuel + 1, k, E, X, d1, d2, d3, n0, n1, n2, ws, buf, bits, f, r, h => by
    rw [verifyCover_succ] at h
    cases hr : readBits 2 ws buf bits with
    | none => rw [hr] at h; simp at h
    | some p =>
      rcases p with ⟨tag, ws1, buf1, bits1⟩
      rw [hr] at h; dsimp only at h
      by_cases ht0 : tag == 0
      · rw [if_pos ht0] at h
        cases h2 : readBits 12 ws1 buf1 bits1 with
        | none => rw [h2] at h; simp at h
        | some p2 =>
          rcases p2 with ⟨uv, ws2, buf2, bits2⟩
          rw [h2] at h; dsimp only at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
            obtain ⟨⟨⟨hu, hv⟩, hne⟩, hno⟩ := hcond
            cases h3 : verifyCover atlas fuel k (setEdge E (uv &&& 63) (uv >>> 6)) X _ _ _ _ _ _ ws2 buf2 bits2 with
            | none => rw [h3] at h; simp at h
            | some p3 =>
              rcases p3 with ⟨ws3, buf3, bits3⟩
              rw [h3] at h; dsimp only at h
              by_cases hadj : G.Adj (f (uv &&& 63)) (f (uv >>> 6))
              · exact verifyCover_sound ctx atlas fuel k _ X _ _ _ _ _ _ ws2 buf2 bits2 f
                  (r.withEdge hu hv hne hno hadj) (by rw [h3]; rfl)
              · exact verifyCover_sound ctx atlas fuel k E _ d1 d2 d3 n0 n1 n2 ws3 buf3 bits3 f
                  (r.withoutEdge hu hv hadj) h
          · simp at h
      · rw [if_neg ht0] at h
        by_cases ht1 : tag == 1
        · rw [if_pos ht1] at h
          cases h2 : readBits 6 ws1 buf1 bits1 with
          | none => rw [h2] at h; simp at h
          | some p2 =>
            rcases p2 with ⟨u, ws2, buf2, bits2⟩
            rw [h2] at h; dsimp only at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨hu, hk'⟩ := hcond
              cases h3 : readWits E n0 n1 n2 k u 64 0 ws2 buf2 bits2 with
              | none => rw [h3] at h; simp at h
              | some p3 =>
                rcases p3 with ⟨extra, ws3, buf3, bits3⟩
                rw [h3] at h; dsimp only at h
                split at h
                · rename_i hfew
                  have hextra := readWits_sound ctx r hu 64 0 ws2 buf2 bits2 extra ws3 buf3 bits3
                    (fun v _ hb => by rw [hasBit_zero] at hb; cases hb) h3
                  obtain ⟨g, rg⟩ := need_fresh ctx r hu hk' hextra (by simpa using hfew)
                  exact verifyCover_sound ctx atlas fuel (k + 1) _ X _ _ _ _ _ _ ws3 buf3 bits3 g rg h
                · simp at h
            · simp at h
        · rw [if_neg ht1] at h
          by_cases ht3 : tag == 3
          · rw [if_pos ht3] at h
            cases h2 : readBits 6 ws1 buf1 bits1 with
            | none => rw [h2] at h; simp at h
            | some p2 =>
              rcases p2 with ⟨pidx, ws2, buf2, bits2⟩
              rw [h2] at h; dsimp only at h
              cases h3 : atlas[pidx]? with
              | none => rw [h3] at h; simp at h
              | some pat =>
                rcases pat with ⟨pk, pEdges, pNonEdges⟩
                rw [h3] at h; dsimp only at h
                cases h4 : readPerm k pk 0 ws2 buf2 bits2 with
                | none => rw [h4] at h; simp at h
                | some p4 =>
                  rcases p4 with ⟨perm, ws3, buf3, bits3⟩
                  rw [h4] at h; dsimp only at h
                  split at h
                  · rename_i hinc
                    obtain ⟨hlen, hmem, hnd⟩ := readPerm_sound k pk 0 ws2 buf2 bits2 perm ws3 buf3 bits3 h4
                    unfold checkIncluded at hinc
                    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hinc
                    refine ⟨(pk, pEdges, pNonEdges), List.mem_of_getElem? h3, fun i => f (perm[i]?.getD 0), ?_, ?_, ?_⟩
                    · intro i j hi hj eq
                      dsimp only at eq
                      have hi' : i < perm.length := by omega
                      have hj' : j < perm.length := by omega
                      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at eq
                      dsimp only [Option.getD_some] at eq
                      have heq := r.inj (hmem _ (List.getElem_mem hi')).1 (hmem _ (List.getElem_mem hj')).1 eq
                      exact (List.Nodup.getElem_inj_iff hnd).mp heq
                    · intro e he
                      obtain ⟨⟨h1, h2'⟩, hedge⟩ := hinc.1 e he
                      have hm1 : perm[e.1]?.getD 0 < k := by
                        rw [List.getElem?_eq_getElem h1]; exact (hmem _ (List.getElem_mem h1)).1
                      have hm2 : perm[e.2]?.getD 0 < k := by
                        rw [List.getElem?_eq_getElem h2']; exact (hmem _ (List.getElem_mem h2')).1
                      exact r.edge hm1 hm2 hedge
                    · intro e he
                      obtain ⟨⟨h1, h2'⟩, hmiss⟩ := hinc.2 e he
                      have hm1 : perm[e.1]?.getD 0 < k := by
                        rw [List.getElem?_eq_getElem h1]; exact (hmem _ (List.getElem_mem h1)).1
                      have hm2 : perm[e.2]?.getD 0 < k := by
                        rw [List.getElem?_eq_getElem h2']; exact (hmem _ (List.getElem_mem h2')).1
                      exact r.missing hm1 hm2 hmiss
                  · simp at h
          · rw [if_neg ht3] at h; simp at h



def verifyLeaf (N fuel : Nat) (pat : AtlasEntry) (ws : List Nat) : Bool :=
  match buildInit pat.1 pat.2.1 pat.2.2 with
  | none => false
  | some (E, X, d1, d2, d3, n0, n1, n2) =>
    (verifyStream N fuel pat.1 E X d1 d2 d3 n0 n1 n2 ws 0 0).isSome

def verifyCoverRoot (atlas : List AtlasEntry) (fuel : Nat) (root : AtlasEntry) (ws : List Nat) : Bool :=
  match buildInit root.1 root.2.1 root.2.2 with
  | none => false
  | some (E, X, d1, d2, d3, n0, n1, n2) =>
    (verifyCover atlas fuel root.1 E X d1 d2 d3 n0 n1 n2 ws 0 0).isSome

theorem verifyLeaf_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {N : Nat} (hn : Fintype.card V ≤ N)
    {fuel : Nat} {pat : AtlasEntry} {ws : List Nat} {f : Nat → V}
    (hk : pat.1 ≤ 64)
    (hinj : ∀ ⦃i j⦄, i < pat.1 → j < pat.1 → f i = f j → i = j)
    (hadj : ∀ e ∈ pat.2.1, G.Adj (f e.1) (f e.2))
    (hnadj : ∀ e ∈ pat.2.2, ¬ G.Adj (f e.1) (f e.2))
    (hok : verifyLeaf N fuel pat ws = true) : False := by
  unfold verifyLeaf at hok
  cases h : buildInit pat.1 pat.2.1 pat.2.2 with
  | none => rw [h] at hok; cases hok
  | some st =>
    rcases st with ⟨E, X, d1, d2, d3, n0, n1, n2⟩
    rw [h] at hok
    exact verifyStream_sound ctx hn fuel pat.1 E X d1 d2 d3 n0 n1 n2 ws 0 0 f
      (buildInit_sound hk hinj hadj hnadj h) hok

theorem verifyCoverRoot_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) {atlas : List AtlasEntry} {fuel : Nat} {root : AtlasEntry} {ws : List Nat}
    {f : Nat → V}
    (hk : root.1 ≤ 64)
    (hinj : ∀ ⦃i j⦄, i < root.1 → j < root.1 → f i = f j → i = j)
    (hadj : ∀ e ∈ root.2.1, G.Adj (f e.1) (f e.2))
    (hnadj : ∀ e ∈ root.2.2, ¬ G.Adj (f e.1) (f e.2))
    (hok : verifyCoverRoot atlas fuel root ws = true) :
    ∃ pat ∈ atlas, ∃ g : Nat → V,
      (∀ ⦃i j⦄, i < pat.1 → j < pat.1 → g i = g j → i = j) ∧
      (∀ e ∈ pat.2.1, G.Adj (g e.1) (g e.2)) ∧
      (∀ e ∈ pat.2.2, ¬ G.Adj (g e.1) (g e.2)) := by
  unfold verifyCoverRoot at hok
  cases h : buildInit root.1 root.2.1 root.2.2 with
  | none => rw [h] at hok; cases hok
  | some st =>
    rcases st with ⟨E, X, d1, d2, d3, n0, n1, n2⟩
    rw [h] at hok
    exact verifyCover_sound ctx atlas fuel root.1 E X d1 d2 d3 n0 n1 n2 ws 0 0 f
      (buildInit_sound hk hinj hadj hnadj h) hok

end W3TriFast

namespace W3Cert
def MatchesPat {V : Type*} (G : SimpleGraph V) (k : Nat)
    (edges non_edges : List (Nat × Nat)) : Prop :=
  ∃ f : Nat → V,
    (∀ ⦃i j⦄, i < k → j < k → f i = f j → i = j) ∧
    (∀ e ∈ edges, G.Adj (f e.1) (f e.2)) ∧
    (∀ e ∈ non_edges, ¬ G.Adj (f e.1) (f e.2))
end W3Cert

namespace W3Cert
open W3TriFast
def e0 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(5,6)]
def x0 : List (Nat × Nat) := [(6,7),(6,8)]
def r0 : AtlasEntry := (9, e0, x0)
def p0_0 : AtlasEntry := (19, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,13)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 28 19 p0_0 [0xa85cd02ee8166a1b64b097417740bf405da02fc29a5d03dd43e681f740ff09a9740770139a09dd04cd026e190b32e077343bba1d9a0ef52c25d05dd02fd017680b92f8534ba1fba0ffa07ed03fe5394cd149038c81d482fc2a2aa51fc6e35168a2aa90fe572d55aa82aa41f85c351689e9c50f0b8782c12d,0xe5d0d2e87680bae81a7193cf84a7c653a329f174e8ba7baa4993c784a3c651a328f17468ba3b8a2b19968ccba485fa5d2bac643a321fabe572b55055743f0b8742a271e3c2e1d0a8545e170f058252ea53b529d494f54a7fadd6aa94e485b242d5697490b8c85c45597482e80eea17340bba059a86d92c2b,0x19a0cdd06761e49caa6874903ada1da40fc2e1594d408c87aaf57cae56aa0bc2276113c9a1ae82ed0169343f405d340d398ca774f3c129d194f89a744d3fd5258ca374f1c128d194789a344d1fc514ba1bb40dd4d0fc2e15139008cc38c81d240e6417e170ac9190751e8f85c2d13d7804ec0269a0bf405,0xf4b0ae88d809e5c0fd026b0134b81dd02eba87e14e39118cc34661d240e6417e170acae147340b5d01dba0f8147c9649d31947aca3e4a3a328f3b464da3453561e81b5d0dda06fc2e1516d00e6806b4033031b818ea2d4dd05fa02d741611b2f85c2f1364da1b4039a01ad00cc0c6e063a8b4b740734335d,0xd905e320d64168c83a4a1cca2db9ba03f051ae80e5c07c9649d1ad8c651a328fe3d168a295d178ccbaea5a332e9216387b9c3dfa5897513c741c902d1d0749839901c904d75a4424c2f1d07240bba89a3a0e930732039209b52ba978ccb4665d242c7077383b] = true := by decide +kernel
def p0_1 : AtlasEntry := (20, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,19),(15,14)], x0 ++ [(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 28 13 p0_1 [0xeb207f5baf158a842e01cd40d74077503ee81f40cdba06ca9a81ae80eea07dd03e819b740d945d03f8d1aea0ee347da03340db680d34e341170eb30706031289a2c0e2d065983591169eb20704a745d3c599eeae5491160eb207094345a1c5d0cb206aa22d1d641e09468ba38b31dc5c28aae81f85c3a135,0xba073513ba89b483fe41e7259428b8645c3acc1c180c4a2716832cc1aca8b8645c3acc1c180c4a2716832cc1b528b064583ac81c250c4a5f17432c81aaa8ba645d3acc9c184c4a0716932cc9b528b16458bac85c252c4a0f174b2c85aeb0a8bac0ba87e0135c09d804eba07a1355599cacce5c1f580fe240,0x1660b2ea1cd02ee816660bd0b72b80f64072e039901fe371e0d44a55d47b3079751e681f740f3307e95395d032e81cd42eea174924e94e53285740ec8165d039a89dd44cc8169cae81f483c] = true := by decide +kernel
def p0_2 : AtlasEntry := (20, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,19),(15,19)], x0 ++ [(12,13),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 28 13 p0_2 [0xeb207f5baf158a842e01cd40d74077503ee81f40cdba06ca9a81ae80eea07dd03e819b740d945d03f8d1aea0ee347da03340db680ce53341170e4a272603acc1a2c0e2d065983591169e494f590345d3c599eeae5491160e9287590345a1c5d0cb206aa22d1c928eb20e8ba38b31dc5c28aae81f85c3a135,0xba073513ba899902ee8267259428b8645c39289c980eb30716832cc1aca8b8645c39289c980eb30716832cc1b528b0645839297d250eb20717432c81aaa8ba645d39281c984eb32716932cc9b528b16458b9283d252eb217174b2c85aeb0a8bac0ba87e0535c29d814eba07a1355599cacce5c1f580ff240,0x2cc365d439a0ddd06ccc37a16e5703ec81e5c0f3207fc6e351e094aba065d039a85dd42e9249d2a72ba8f661f2ea3cd07ee83e661fd29c9c50ae81f483cba073513ba89b483de41e9cae81d902c] = true := by decide +kernel
def p0_3 : AtlasEntry := (21, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,19),(15,20),(16,14)], x0 ++ [(12,13),(15,14),(15,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 28 11 p0_3 [0x31281a3e0e3c064d036170c0e9206252f47a1c4d0c9206aae1c9d264c4a068f138f499264fe2cce1c3d261c4a2e8f078f439261d85c30ba4858941d1e97134b2485aeb0a8bac3870749831289a3c0e3d064983594129e920689a78933fd5ca92e181d240d1e8713432481aaa0947490744d1c498fe2e145,0x896c84be4b52b84e5c27f8dc6a3d1295742cba17309bb84db326e32dce427d751cba8f344fba27b213f9a9aae459722fe371a8f44b5328190aeba065d039a89dd44ee8273413d215a72ba865d43f089d844e9a0719352ca1c383a4c18944d1e071e8324c1acb870749831289a3c0e3d06498358b320e0725,0x15d432ea1cd12ee] = true := by decide +kernel
def p0_4 : AtlasEntry := (21, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,19),(15,20),(16,19)], x0 ++ [(12,13),(15,14),(15,19),(16,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 28 11 p0_4 [0x31281a3e0e3c064d036174c0e4a5f490347a1c4d0c9206aae9c9c940e93268f138f499264fe2cce9c3c945e930e8f078f439261d85d30b9283d242d1e97134b2485aeb0a8bac3a7072513a4c1a3c0e3d064983594929e920689a78933fd5ca92e981d240d1e8713432481aaa4947490744d1c498fe2e145,0x8b6c85becb52b85e5c2ff8dc6a3d1295742cba1730bbb85db32ee72dce42fd751cba8f345fba2fb217fba72ae55972afe371a8f44b4e28190aeba065d039a89dd44ee8273413d2159d2ba865d43f0a9d854e9a0739352ca1d3839289d260d1e071e8324c1acba7072513a4c1a3c0e3d06498358b324e0725,0x15d432ea1cd16ee] = true := by decide +kernel
def p0_5 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,19),(15,20),(16,21),(17,14)], x0 ++ [(12,13),(15,14),(15,19),(16,14),(16,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 28 11 p0_5 [0xa0aae0ba06b013f409da04eba87e1355591cac8e581f5c0fe250eb287f5baf95ca942e81ad00fb8073403ba019a0cdb806ca5a01f700e680774033419b700d945a035d01f740fc34761a3350db740d34e341170eba0706831209a2e0e2c065d035d1170eba8709034581c5c0cba86a2f409da04eba87e135,0x8174924e94e53285680eca165a033285cd04ee8269cad01f4a3cb406d28f9a09dd04fe51e7259428b8645c3ae81c1a0c482716032e81aea8b8645c3ae81c1a0c482716032e81b528b8645c3aea1c240c485f17032ea1a8a8ba645d3ae89c1a4c480716132e89b528b9645cbaea5c242c480f170b2ea5aab0,0x1640b2e819902e4c17660bf0b72ba0f65072e839941fa351f0dc4a55d07b2079741cc81f260fb307f95395a032d01cd02ee] = true := by decide +kernel
def p0_6 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,19),(15,20),(16,21),(17,19)], x0 ++ [(12,13),(15,14),(15,19),(16,14),(16,19),(17,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 28 11 p0_6 [0xa0aae0ba06b053f429da14eba87e1355591cac8e581f5c0ff250eb287f5baf95ca942e81ad00fb8073403ba019a0cdb806ca5a01f700e680774033419b700d945a035d01f740fc34761a3350db740ce53341170e48272683ae81a2e0e2c065d035d1170e92075d434581c5c0cba86a2f429da14eba87e135,0x61ff29c9c50ad01f4a3cb406d28f9a09dd04de51e9cad01d942cb406650b9a09dd04eea267259428b8645c39209c9a0eba0716032e81aea8b8645c39209c9a0eba0716032e81b528b8645c39217d240eba8717032ea1a8a8ba645d39201c9a4eba2716132e89b528b9645cb9203d242eba97170b2ea5aab0,0x2c8365d03320dc986ecc37e16e5743eca1e5d0f3287f46a371f094ab4065a039a05dd02e9249d2a72ba0f641f2e839907e4c3f6] = true := by decide +kernel
def p0_7 : AtlasEntry := (23, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,19),(15,20),(16,21),(17,22),(18,14)], x0 ++ [(12,13),(15,14),(15,19),(16,14),(16,19),(17,14),(17,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 28 9 p0_7 [0xc780c9a06bae181d340c48268f838f019340d62cc8301c900c48068f838f819300d85c343a6a1890bd1e07130326a1a8b86274d131201a3e4e3c264d13f8b33860f4d07120ba3e1e3c0e4d076170d2e9a9624074785c4c2c9a96aac282ab8e181d340c48268f838f019340d75c343a6a1a3c0e26064d4351,0x5740cba07264bb325b292f92d4ae939749ee3d1a8fc4a55a0b2d05cd26ee936c89b8cb73949f5d072e83c993ecc9eca4fe6a6ab116588bb8f46a3f12d4ca0652bad019680eea273413ba09cd44f4a569cae819740fd2276913a6a1c64d4b2870c0e9a06241347c1] = true := by decide +kernel
def p0_8 : AtlasEntry := (23, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,19),(15,20),(16,21),(17,22),(18,19)], x0 ++ [(12,13),(15,14),(15,19),(16,14),(16,19),(17,14),(17,19),(18,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 28 9 p0_8 [0xc780c9a06bae981c904e9a068f838f019340d62cc9301c900c48068f838f819300d85d3439217d350d1e07130326a1a8ba6272403a689a3e4e3c264d13f8b33a60f2417a683a3e1e3c0e4d076174d2e480f4d4b4785c4c2c9a96aac282ab8e981c904e9a068f838f019340d75d343a6a1a3c0e26064d4351,0x5740cba07265bb32db296fb2d4ae97974bee3d1a8fc4a55a0b2d05cd2eee976c8bb9cb7394bf5d072e83c997eccbeca5fee9cab15658abb8f46a3f12d38a0652bad019680eea273413ba09cd44f4a5674ae819740fd2a76953a6a1ce4d4b2874c0e48274d0347c1] = true := by decide +kernel
def p0_9 : AtlasEntry := (23, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,18),(12,19),(15,20),(16,21),(17,22)], x0 ++ [(12,13),(15,14),(15,19),(16,14),(16,19),(17,14),(17,19),(18,14),(18,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 28 24 p0_9 [0x3ba01b0a6a2775139a09dd04ce53513ba89cd04ee827753a9d26a2775139a09dd04ee2716260e13503ba81cd00ee80741655d40e68077403a0b2a6a2775139a09dd04d353503ba81cd00ee806e1a0b32ea273413ba09e85853513ba89cd04ee8269a99c26a0f75079a03dd01cd4d382ca1f5bab57cae549,0x4d44eea273413ba099ca6a0f75079a03dd01d02d49a01dd00fd007680340b2b4709a01dd00fd007680340b526a0f75079a03dd01d02cac9c268077403f401da00d02d49a01dd00fd007680340b2a6709a81dd40e68077403614d42eea17340bba05d2502cc9a89dd44e6827741390d34e4d604d40eea0734,0x1cd00ee807c1a0b334c09a0fdd07fd03f681f0a974e53403ba01fa00ed007b16a60e13503ba81cd00ee8074120b2a602770139a09dd04d85340bba05fa02ed0166a982ddc16e68b7745b70fa59970139a09dd04f42c29a17dd0bfd05f682f4d4d02ee817e80bb4059a9a709961c509a81dd40e680774036e,0x967314d54e1a94354a1ead0f2387128b55a1ad398673033b819b30cf629a9819dc0cd9867b14d50e13507ba83cd01ee80f51289b26857742bf415da0aea251b2b130689a81dd40e68077403b0a459575039a01dd00ec291654c0cee0673433ba19a69a70f8dc7a3512d4c04ee0273413ba09c85893503ba8,0xa073403ba01e46c2ca9819dc0ce686774334d60e1a9035481ebc0e2417d1835781a93916734b3ba59b22ce629a9a59dd2cd9167314d5ce1a9035481eac0f2307120b5581a9390673433ba19b20cf629a9a19dd0cd9067b14d58e1a94354a1ebd0e2517d1c357a1ad3996730b3b859b32ce629a9859dc2cd9,0x9a01dd00f22916a4d42eea17340bba05eb5393503ba81cd00ee8078542b33698cb426a0775039a01dd00f2291694d42eea17340bba05a6a6017700b9a05dd02f638958b126a17750b9a05dd02d34d4c1ca6857742bf415da0aea251364d0aee857e82bb415d44a3653635813503ba81cd00ee80791b0b2ae,0xe8d44b53503ba81cd00ee80641664d02ee817e80bb405a4723053669913503ba81cd00ee80641654c04ee0273413ba09c8585350bba85cd02ee816729a05dd02fd017680b354c06ee037341bba0daa7d2ccb809cd04ee827a1614d03ee81fe80fb407f8535340bba05fa02ed0166a69c1c5899426a077503,0x86b4e659cc2cee166ccb3989ca616770b36659cc4e554c6a50d5287ab43cce1e4a2d5686b4e619cc0cee066cc33d89ca606770336619ec4e544c4d41eea0f3407ba03c44226c9a15dd0afd057682b88846cac4c1a26a0775039a01dd00ec291655d40e68077403b0a45953033b819cd0cee866726a63e371,0x8d94d8d604d40eea073403ba01e46c2caba81cd00ee80791b0b2a606770339a19dd0cce584c6a40d5207af03c905f660d5e06a4e459cd2cee966c8b3989ca696774b36459cc4e574c6a40d5207ab03ccc1e482d5606a4e419cd0cee866c833d89ca686774336419ec4e564c6a50d5287af43c945f670d5e,0x2fd017680b6138b1f1b8f46a2529a81dd40e68077403c8a45a9350bba85cd02ee817ad3a4d40eea073403ba01e150accd9c32d09a81dd40e68077403c8a45a5350bba85cd02ee816729805dc02e6817740bd8e2562c49a85dd42e6817740b3934e09a9a15dd0afd057682b88844d9342bba15fa0aed05711,0x40bba05f25929cba05fa02ed01791cca64d8e4c4d42eea17340bba05f25929a9a85dd42e6817740be4b2539300fb807cd03ee81f8d469c9a989a05dd02fd017680b614d40eea073403ba01d45a9340fba07fa03ed01e5590bd4e8d684d40eea073403ba01d45a53033b819cd0cee86721e4a69ac09a05dd0,0x5f473299364ce1350bba85cd02ee817c9649ca601f700f9a07dd03f1a8d4e4d42eea17340bba05f25927269c26837741bf40dda06d853503ba81cd00ee807516a4c0cee0673433ba19e86434d3a35a13503ba81cd00ee80751694c0cee0673433ba19c8792726b026837741bf40dda06d8532c4d42eea173,0xc834641acaec066c1ca40f2707320bcb81a5c0d1606a494a5cc0eee0778c8b4645aeacc076e1ca50e6517d3c3c9a1a4d0d1e86b49481f80cec0678cc34661a8aac066e1ca50f2787328bcba1a5d0d1686b49485f80eec0778ccb4665aaa8c06b03e371e8d44b5350bba85cd02ee817c9649d2e817e80bb40,0xa941f2e96974b45a5af36b0bb431606b203c5c1a944f2d0696834581b4b1686b20bc581e5d0d2e868b43595181350bba85cd02ee8174924b526017700b9a05dd02f12893665a1350bba85cd02ee8174924b4a6817740bf405da02f32996635a0c276c1ca40e6417d383c981a4c0d1e06a494a1cc0cee0678,0x580d2c068b836962c0f168797034b81a2c0d456601750d752f3507ba83b1172674d03f099d84cfd017680bc9a1a4d0cd996063c0d2406a513e5c1e7a0d3d068f036963d0d2417cb03c9a1a4d0d1e86b2ab031606b203c5c1a944f2d0696834581b531686b20bc581a94bf2e86974345a1ad31696b203c585,0x5e2512ca6b432c0611740d642ec45899d350e6817740bf499da4cf260693033665818f834d41a904f96079e034f01a3e0da58f03e5a1e4c0d26068f03515d818b835d41e2c0d482796034b01a2e0da98b03c5a1a90bf2e0697034581a9316178b4b5203e5c2d2e168b0b566d4156862e0d75078b035209e,0x1dce0ec7076e03bc8ab2ca05305f202e6817740b5d01b202f12749a814c17c80b9a05dd02d7406c80bc4a71ca0e2c1b160e59878703a2c19160d6416b46a8185350bba85cd02ee8174924b52e817e80bb405fc732993665a1350bba85cd02ee8174924b4a602f70179a0bdd05f2a956a4c02ee017340bba,0x148a4d2834c16a60b9a05dd02e4c16260bc49b32a0dc9dae4efc277393b1c9db84ee22acba837076b83bf] = true := by decide +kernel
def p0_10 : AtlasEntry := (20, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,19),(15,14)], x0 ++ [(9,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 28 11 p0_10 [0x68b435905a5268899098c84de0e7c0733839b01cde427a403f201ae86426f073e0399c1cd80e6f213d201f900d749a037811cd04f804670236011dd04d7406b27811cd04f804670236011dd04d7406b26901b80ecc077e974e4544e0133009e67c2e1352ca184a345d1c598ee25170a6bca7572b578ac541,0x9661e0c0d1686b20b4a4d10ea03f401f010cd406c043b401ae80f0281697a08dc0473403e8119808da04774037411ad00d95cc137409f504cd026d4136609e4585c80b75059a82d901789f0b8564f1e8f84e2e1a8969e3d1f09c5c351295838cc1c765a332d1e128d17477128a30c387694334a1e3f0de51,0xa518968c97469663c5d1cb20f09468ba3b894518148314a192d0d2e878b43] = true := by decide +kernel
def p0_11 : AtlasEntry := (21, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,19),(15,20),(16,14)], x0 ++ [(9,18),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 28 10 p0_11 [0xd2866943e7e1bca2f2686920b4a4d1132031901bc18f80c670636031bc80f4827e4135d0c80de0c7c0633831b018de407a413f209ae97406f223ba09f088ce446c2239a09a680d64f223ba09f088ce446c2239a09a680d64d20b7019980cfc2e1cca89c22661138cf85c26a5942094689a38931fc4a2e14d,0x94327a1a4d0f1e8724c3e181a3d0d2416949a21d4076803e1219a80d8487e8034d01e0502d2f491b848ee807d1233091b448e6806e9237a01b2b9926e893ea499a24da926cc9388b0b9096ea4b3525b212f93e170ac9e351f09c5c3d12d3c6a3e138b87a252b8719c38ecf4667a38251a268fe251461070e,0x14a313d19268d24c789a39241c128d1347f128a3029062] = true := by decide +kernel
def p0_12 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,19),(15,20),(16,21),(10,11)], x0 ++ [(9,18),(15,14),(16,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 28 26 p0_12 [0xda8b5134a2e60677033cca4bd0276813cc9a9c989a201a068303690190c0d3e071f039f41bc80f2c07e4136a2cc0dc04665039201d900fa0462503d281f940d748f83658193e0d3e871f438481bc82d1606a227c1a128fe37168945341a8bf409da04d33e1889aa68277413ea09e4565e80bb405a2524e44,0xa07dd03eea1e62da85cd02ee817750b74d25993413ba09dd44f42c2da8bcd05ee82f7517596d41e680f7407ba839aac6069c0f28ff1b8b44a29a9a09dd04eea26721941ec80d6406d283f031bca0f4a27e5135e2e80d7507e023ba89ed44db506b220c1b3c0d1f06f20bcd81b6a2d44cf0347c1bc82f3606,0xa01dd40d9026c2da81cd00eea06c8135950c089030481de40f3f067903f905a0c0d49b5039a01dd00d9426c2da81cd00ee806ca135948c1b5139a09dd04eea2672da81cd00ee8077503f4ba569340bba05dd42fd2e9663561b5139a09dd04eea26b1614d04ee827751358b0b6a073403ba01dd40d65b50f9,0x5268077403ba81b284d853403ba01dd40d9426b2b9836807e803b401dd00d02d4da01fa00ed007740340b2b6a073403ba01dd40d12c29a01dd00eea06896158c0894304a1de50cf287f28befe1e4d0d29b503ba01dd40d90a6c2da81dd00eea06c8535954c0894304a1de50cf2879fc3f945a2d0d29b5039,0x944a946a436a273413ba09dd44d95b5039a01dd00eea076934b536a073403ba01dd40fc2b46b436a073403ba01dd40ed269693591b5139a09dd04eea26ca316d00fd0076803ba01a05a9b403f401da00ee80681656d40e68077403ba81a25653403ba01dd40d12b2c18112860943bca19e50e60677033cca,0x2e81acc0ec0472403b2019808c4a07a503f281b5086069f039f41e0c0d0606f203cf01f904d84b203b409cd04ee8266813c8b2974176a0bf405da02cd416895d4240f1f068f837905a3c0d44e4c7c6e2d128a6be3716894515f9437ca1de50cf28694fc85be42ef216790bdc1de45594484d05ee82fa552c,0x879a0bb261fa82dd416895a2680f3406ba03f40bba05f4a167472c34a8cfc5a7e2e9217f2037901a0c2d552cc39261a682fd416ea0b44ad33407ba034d01fa05dd02fa50b3a39619f8b4fc5d242fe406f2034185aab2a8cfc1a7e0e9207f20b7905a0c0d449f83a481fc82de41683035148c1f1b8b44a29a,0xd240de4168b035158c0ba033215fa82dd4176a0b9a09dd04cd417a42b3a780cdc06760333019bc82f32a2f0a9b854ec2a66153a681ce4d55302680cc817ea2b7515da8ae682774133515e902ce9e03b701dd80ecc076f203c8aabc0a6e053b0299814eba07b93550c19f8b4fc5d242fe406f2034185ab2d9,0xe605242fe4079f8b4fc5bc80d0e16aacaa29207f20bcfc1a7e0de4168703517c82f3f069f837905a1c0d457302c80fd026e8139a09bca0f22dcdd05ae82fd416ea0bf405a25257943da03ad01fd44eea279a03b285d29ba035d01fa05dd02f3413d2859c9c90cfc1a7e0fe41749037905a2c0d449f83f905,0x5bc80d1e16aacaa3e4174903cfc1a7e0de4168f03515240f3f069f837905a3c0d458305242fe4079f8b4fc5bc80d0e16acb661e682ec9876a0b3505a25889a03cd01ae80ed02e6817d2859d1cc0d2a29217f203cfc5a7e2de406870b554b30e49869a0bb5059a82d12c4cd01ee80d34076817340be942ce8,0x42670737909e900da9f203f01db80eec076603b7901aa9aa0317c80e92179f8b4fc5bc80d1e16acb661e682ec9876a0b3505a25789a03cd01ae80ed02e6817d2859d1cb8d2a3e407490bcfc5a7e2de4068f0b554b30e49869a0bb5059a82d12bccd01ee80d34076817340be942ce8e5c7c80e92179f8b4fc,0x35d05e2e0f0e068b833538d1f20b7905a8aea09281f808dc046b3039201d900c4a07a5036e7ca0fd026e8137941ed04f22d2fd05fa82dd416fa0b6405e25256504940fc046e0239201d900d66062503d281b73e507e8137409bca0f682791697e82fd416ea0b7d05b202f12b29283e427f0737839dc1cda,0x416da0bc4af30b85d05ee82eda079b83c781a6e0cd4e346141f20b7905a8b74172d035d05e2e0f0e068b83366e80e5d06ba03c581e380d160674dd01cba0d74078b03c701a2c0ce993864d1ba0b9681ae82f1707870345c19aa12871943b5059a82db41789624250e32876a0b3505b682f12c4bb0374172d,0x386e02d7017e80b7405cd02cf287895a48e1ba0b5d05fa89dd44f6a279a039a89cd8d387c82de416a25d05ee82eda079b83c781a6e0cd8ba03dd01dba0f36079e034d819d17407ba03b741e6c0f3c069b033a64e19342e82f74176d03cdc1e3c0d37066a84a1c650ed4166a0b6d05e257909438ca1da82cd,0x6e80d740734133a6e80d7407f2879a099d3070dd01ae80fe50f34133a5ce1b80b5c05fa02dd01679439a05e25296] = true := by decide +kernel
def p0_13 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,19),(15,20),(16,21),(10,14)], x0 ++ [(9,18),(15,14),(16,14),(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 28 29 p0_13 [0x405da02fe817d168ad268277413f809fe5f2cc72c36a17340bba05fd42d92c29a05dd02fea16c9616d02fd017680bfa05acb6a1f340fba07fd43cd5b0139a09dd04fe026e190b326877743bf81dea585b40bf405da02fe81725596d07fd03f681ffa0f9cac686982688e8fc6e3516894535d1a8f84e2e12d,0x1a4b1e87528beae1a3d0d25b45fe42ffd17d90bfdd3954c1fa8b7d45ec0ef9876cc3bdcb132e878b43cae1d4a2d168692c5a1e570ea5168b43496d07f903ff41f640fe74e54306e82d7417c83b9a1db20ef72c4cf81a560f0607520b4181a892b078303a905a0c0d45ca1f930fd987d943e9d3948c1b40bf,0xff40fda07fe83e152e9cb6807e803b401fd00f62d4c1c36a073403ba01fd40e8241656c04e68277413f809b0b6817e80bb405fd02cd5b0539a29dd14fe0a6e9f0b3268277413f809e8585b42bf415da0afe856b2da05fa02ed017f40b3534e16307ea2df517b0bbe65db32ee72c4c9a1e3d0ea517d5c347a,0xbf415da0afe8575128d95696346d40e68077403fa81d8522ca9a01dd00fea076148b2b60673433ba19fc0cd84d3818b7416ba0be41dcd0ed9077b96266c0ea41787034ac1a1c0d45520bc381a560d0e06a2e50fc987ecc3eca1f4e9cae60d809cd04ee827f01390b136a073403ba01fd40f8341666981b41,0x1bea0f6167ccb36659cc589d343d7a1c4a2fa386af43496bd0e2517d1c357a1a4aa70fd41bea0f6067cc336619ec589d743d5a1e470e2516ab43496ad0f2387128b55a1a4a870dd01ae80f906734336419ec589df0348c1e8c0e2416a303512460f4607120b5181a8a470da83cd01ee80ff507a8944d9b42,0xa05dd02fe017b1c4ac569b50b9a05dd02fea16c26b00e5ba035d01f20ce6866c833d8b13b607120bd381a460d4e06a28905e9c0d2306a703515ce1b42bf415da0afe85751289b36857e82bb415fd0aea251b29b1ab0da81cd00ee807f503c8d85953403ba01fd40f2361656c0ce68677433f819b0ac70fd4,0x87dd43fe81fb40f9a87ce5e853b429ba14e68a774533429b53d4576a2b7515fa0aed0566a2b3558e0d30747e371a8b44a29ae8fc6e3516894515b5039a01dd00fea079148b536a17340bba05fd42f5ac4da81cd00ee807f503c2a1599b6065a1b5039a01dd00fea079148b4b6a17340bba05fd42d85b00b9,0xdd077cc3b341db30ef72d4f50fda87dd43fc81f350fb207f3a72a183743eba1fe50fc987d943f9d4e9d3740eba07e41bcd0dd906f9d4ea53070cac1d240d2b078303a905c350d0606a2a481a560f0607520b86a1a0c0d45230581cdc0e73413ba09981cee2816e7a0eed076e83b9a1ddd0ecd076d2f50fda,0x95838ea1a1c0d457307808ec046e0239a01dd00cc0474120b73d02768137409cd04ee8266813697a82ed416ea0bf405da02cd4166af409da04dd0273413ba099a04da9ea0bb505ba82fd017680b35059a9a70b183d17768bb745df32ecd176ccbb9cb53d4bf6a5f752ff217cd4bec85fee9caa60f41dda0e,0xa868f035164c1ba1f5d0ff287e4c3eca1fcea74e9ba0f5d07f20fe687ec83fcaa55292386560ea4169583c581d240e5a868b03515482d2b078b03a481cb50d1606a2c183743eba1fe50fc987d943f9d4e9d3740eba07e41bcd0dd906f9d4eaf3270a481e560ea41787034ac1c750d0e06a2cac1d482f0e06,0xd06768337419f30ccd066cc33d8b52870e341e460ed2069183d181c482d4606a491c2c0c6e0639a01dd00cc0c76148b73d06768337419cd0cee86668336934e062dd0fae87f943f261f650fe753a74dd07ae83f907f343f641fe552abcb9c2a4179583a481e3c0d2b073d434781a8b2b074903c781a560e7,0x4928224075203f01dd80edc076603b9cab1aa03977a0e24179183b481ebc0d2306af035264e1d683c8c1c482d2307ab03b481aac0d4983873a0ed20791838905e9c0d2306a703525ce160637031cd00ee8066063c8d85b9e833b419ba0ce686774333419b4ac70f459da2cdd167ccb33459b32ce62d4a9c3,0x1120ba905a9234175a0bf505ba82f9016c80bc4a530a08d05d682ed417c80b3505b202f12ccba8234175a0bf505da82dd4166a0bc49b2ca08d05d682fd416ea0be405b202f12c] = true := by decide +kernel
def p0_14 : AtlasEntry := (23, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,19),(15,20),(16,21),(10,22),(11,14)], x0 ++ [(9,18),(15,14),(16,14),(10,11),(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 28 15 p0_14 [0x19ce40cc06709035154c197434ba1a682dc0a7e80bb4059814eba066c4d05bc2cfd01670b3aba1ac9e167e80b3859d5d0d64e03b9c85980ee1216aaa181b0179f034f81ed02fd0a76853fa05df50cd99c834e41cc04ee02709435d6d02fc16760b3af81acbc16760b3af81aca4609a22a3f1b8f45a2514d,0xfea0641656c04e68277413f809c8585b50b9a05dd02fea1672da05fa02ed017f40b356c04e68277413f809a87c2cc9a09dd04fe027a1616d02fd017680bfa05f9565b40bf405da02fe8166a69c2c60c9a1a4d0d7416e153f405da02cc2a74d03362e82de567680b3959d4d0d64f2b3b4059cacea686b27,0x7e80bb405fd02f2365489b1cd0da81cd00ee807f503a8b4b60273413ba09fc04ec249613560627c05e6c0d3607b40bf429da14fe8176d43366720d39073013b809c250d25e0b3b059fd02eb606b2b9836817e80bb405fd02d65b5039a01dd00fea0641666d02fd017680bfa05a472305366991b5039a01dd,0xa04da9ea0bb505ba82fd017680b350598ac6871a2a3f1b8f45a2514d547e371e8b44a28ada85cd02ee817f50be4b2599e80bb405fd02f23994c9b1cc8da85cd02ee817f50be4b2595b50b9a05dd02fea17c964b33601f340fba07fc03f1a8d393591b40bf405da02fe816b2da81cd00ee807f503a8b53681,0xf34079d2cd062c3d4176a0b7505fa02ed0166a0b357a04ed026e8139a09dd04cd0272164b53d43f6a1f750ffa07ed03e6a1f3958d1ea0bb505ba82fd017680b35059aac046e0239a01dd00cc0472158b73d02768137409cd04ee8266813697a82ed416ea0bf405da02cd4166af409da04dd0273413ba099,0xf505da82dd417e80bb4059a82d69e80fb407ba03e681f740f34079d34b0f409da04dd0273413ba099a04da9e80fb407ba03e681f74] = true := by decide +kernel
def p0_15 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,19),(15,20),(16,21),(10,22),(11,23),(17,14)], x0 ++ [(9,18),(15,14),(16,14),(10,11),(10,14),(11,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 28 8 p0_15 [0xf505ba82fd017680bc4a25254b03c1a1a0d0f16072d439481a2c0e9a86a4b243d416ea0bf405da02f1289496d01d680fea0b7505cd01f12894a6d1ad68d7c86b9a35b21af1289325921918348c1e2c0e0d070903458186a2d449183c581c1a0e12068b030d45a89c90e8d47e371689453551f8dc5a2514d,0x6130d0987834341a1e2c0e5a868b03526ae0d570795834ac1cb40f56076813ae819b18a] = true := by decide +kernel
def p0_16 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,19),(15,20),(16,21),(10,22),(11,23),(17,19)], x0 ++ [(9,18),(15,14),(16,14),(10,11),(10,14),(11,14),(17,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 28 26 p0_16 [0x39a01dd00eea0751696c0ce68677433b819d879272bac36837e81bb40ddd06d64d30746a3f1b8b44a29a2e81ad00fc0473403ba01dd40f6a06e0236d01b50a4069e03c7c1cd80d0606241347c1b6a0d84ba03e409cd04ee826c813c8b297417ca0b9305d982d9416895963c0e6d0683434781b6a2d44e4c,0x261bb30db286f32b2e50dc986ecc36ca1bccacb268783039741d750d0606a291836a17340bba05dd42f92c93a6c02e6817740bb805e25126cb9c36a17340bba05dd42f92c9396d02fd017680bba05e6532bc69c36837e81bb40ddd06d65b5039a01dd00eea07516a6d02fd017680bba05846caf1365da1b5,0x4a27d383a4c1a3c0d98b85bda2df216ee8b6c85becacb68b7c85bba2db216fb2b2c7a1c930fa607490347a1a4aa60cb41a5a0f160793839289d660d1606cc5c0ded06f9037741b640de6565b41be40ddd06d9037995962d0e59879303ac81a2d0d254306180d0c079303c1c1c904eba068383662e86f9437,0xdc0cd9867b139730cee066cc33d89ca8b0d481aa40f33078303c905a0c0d49c8339a19dd0cd9067b1394d0cee866c833d89ca4b0da87cd03ee81f750f88844d9b40bf405da02ee8171108d95797346d40e68077403ba81d8522ca9a01dd00eea076148b2b60673433ba19dc0cce4d5858c19e834f41e3c0e,0xcd9067b1396161b40bf405da02ee81711089b36817e80bb405dd02e2211b29b1ab8da81cd00ee8077503c8d85953403ba01dd40f2361656c0ce68677433b8199caeb0d4a1aa50f1e87928bece1a3d0d29b0b3e659dc2cd99673139732cee166ccb3989caab0d4a1aa50f168799c3c945a2d0d29b033e619,0xed037741b595cc1b5039a01dd00eea079148b536a17340bba05dd42f1a74da85cd02ee817750bc2a1599b3865a1b5039a01dd00eea079148b4b6a17340bba05dd42ce5b00b9a05dd02ee017b1c4ac579b50b9a05dd02eea167269c165a9035481e482f1e0699834781a9390673433ba19b20cf62729a19dd,0xbba85f259274f405da02ee817d1cca64d97386d42e6817740bba85f259272d805cd02ee817700bc4a2579b50b9a05dd02eea17c9649c9a70da0dfa06ed037741b596d40e68077403ba81d45a9b0339a19dd0cee067a190d34e8d686d40e68077403ba81d45a5b0339a19dd0cee06721e49c9ab0da0dfa06,0x370f2e872943c9e1cca2d2e868b434a6332fc077290b301da332d554583360f2e0793839481cc82d2e068303526320e52873013b809a320d85258356062cf01a780e48278f834981db40d1f06cc5d0df286e4c37661b650da6565ca1b930dd986d9436995963c0e6d069343b6a1a3c0d458306d42e681774,0x51697034181a8a4b0da85cd02ee817750ba4925a9b00b9a05dd02ee01789449b2ed0da85cd02ee817750ba4925a5b40bf405da02ee817994caf1ad0591360f3607320b9481a4e0d36068f03526320e52873033b819a320d258583b70f268729439945f4f0d26868f434a6330fc06729033019a330d455583,0x1ac82f1606a5074ba1a2d0d89b4861a19683c581ac80f1706a5134b41a2c0da59743c5a1e2c0d2e868b434951618603c581e0e0d7506a4134301a0e0da99703c5a1e0c0d7516a42f4b81a0c0d49970bc5a5e0c2d7506a4074b85a0c2d59b5055a18603c581e0e0d7506a4134301a0e0da59703c5a1e0c0d7,0x3da05db50fd0e76873ba05a6c0cd99c839819dc0cd390729434961617581750d752fb5075a0e4cf2687e133a681fa02ed016613349a19b2eb0cf41e3c0d2406a513e5c1a7a0d1e06d2c9a1e3d0f9606934347a1a4aab0cb41e2c0d64078b835289a5a0d1606d4cba1e2d0f1606a50f4ba1a2d0d299743c5a,0xe487070d838741c3c3a1cba0c8386ba8b523520b2b681e780f48278f834d81a780d1f06dcb6a1e6c0f1e069b434d81a3c0d458582cb6a17340bba05dd42e92496a7a02ed017740bd8e65326cbb436a17340bba05dd42e9249696c05e682f7417b80be552ad4d805cd02ee817700bc4a2574d682c970179b0,0x4a2534905205aea0f9417260bb305b282f1274ca434816a40b9205c982ecc16240bc49b2e905c19ce0cfc06638337019e65495486e0ed7077383bf01d8e0edc0779156512083039741e060f0386120b5d45a070d48] = true := by decide +kernel
def p0_17 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,16),(9,19),(15,20),(16,21),(10,22),(11,23)], x0 ++ [(9,18),(15,14),(16,14),(10,11),(10,14),(11,14),(17,14),(17,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 28 24 p0_17 [0xda90903c1a1e3c0e7a8683431217a3c0d49090bc1a5e3c2e7a96834b1203a3c2dea0eacda82ad084c1e0c0f1f073d0341818904d1f06f513694240f06878f039ea1a0d0d1e06a24f45c242f06978f0b9ea5a0d2fc0768f0b566560f9417af034ac1b282d64c503931d1a8fc6e2d128a6ba351f8dc5a25145,0x50dba86ed437c81b350db206f32b4a1810d07934349a1d240f06070d438d45a0c0d49ca1b930dd986d9437994caca460f50dba86ed437e81bb40d9a86d69e8337419da0ce686774333419d879274bac3d436ea1bb50dfa06ed0366a1b5934c1d1a8fc6e2d128a6a13078303c7c1cf40d0606241347c1bd44,0x31e46c2dcf419ba0ced0673433ba199a0cce57587a2cdd16768b3e6599a2cd9967313a5561e8337419da0cf986668336619ec4e94586660d33076903c181e482d0d068303524960e063b031cd00ee8066063b0a45b9e8337419da0ce6867743334199c9ab0b183d4b6ea5bb52df216cd4b6c85becad2a60f,0xa41685c35260e0e80bb405cd02ee816680bc4ac4d97386060d03072b43c0e1aa40ea41681c35248e0e80bb405cd02ee816680bc4ac578d382cb24176903ccc1e3c0d33069e834781a934b0b481e482f330787034cc1a3a0d0e06a4cac333069983c905e2c0ed20696834581a930b07031d818e6807740330,0x5a1c0d49ca1b930dd986d9437994cacb2604b41e4d0d26878b0396a1d240eb5168b03527286e4c37661b650de6532b2c183d436ea1bb50dfa06ed0366a1b5a7a0cdd06768339a19dd0ccd06721e49d1ab0f50dba86ed437e81bb40d9a86d657304d02ee816749a05dd02ce99386060d0306a903c2e1cad0e,0x4341a0c0d498683c5c1a2e0e5a079303b419a1a0cd92504961e8137409da04e6827741334099d3d026e813b409cd04ee8266813ca9d2e70f405ba02ed017340bba059a02d68d383560624f41d240f26878f039ea1a4d0ef5168f03527286e4c37661b650de6532b2d1811d074903c9a1e1c0e3a8693439d4,0x2cd4166cf409ba04ed0273413ba099a04ce97347a04dd02768139a09dd04cd027953a38d17587a24dd1276893e6499a24d9927113a4901fd126e893b449f324cd126cc93889d2a70aac3d026e813b409f304cd026cc13c89d2482fe8137409da04f982668136609e44e943851618683c5a1a2d0e52078303,0x5a63a0e52078b43c381a2d0d1d0687035265619683c5a1a2d0f160729034b41a2c0d498587a82dd4176a0bf405da0] = true := by decide +kernel
def p0_18 : AtlasEntry := (20, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,18),(17,14)], x0 ++ [(8,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 28 11 p0_18 [0x68b035d45a1267899498ca4dc0e7d0733039b41cde527a503f281ae86526e073e839981cda0e6f293d281f940d749a837011cd44fa04660236811dd44d7506b27011cd44fa04660236811dd44d7506b26941ba0ecd077e974e4544e8133409e6742a1352ca1848345c1c5d0ee25160a6b8a7562b57cae549,0x9741e0d0d1606ba8b424cf0e8039a01f410cd006d043ba01ae00f0281697808dd0473503cc119a08d304775037011ae80d95c8136609e404c982690136409e4585ca0b64059202d941789d0a8564d1f8f04a2c1b8969a3f1e09458371295830cc187658332c1e120d170771289f0c30769033481e3e0de41,0xa418960c97069743c5c1cba8f09068b83b8944f814c3148192c0d2e078b03] = true := by decide +kernel
def p0_19 : AtlasEntry := (21, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,18),(17,20),(18,14)], x0 ++ [(8,16),(17,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 28 10 p0_19 [0xd2066903e7c1bc82f26069a8b424cf132831941b818fa0c660636831bca0f4a27e5135d0ca0dc0c7d0633031b418de507a513f289ae97506e223ba89f488cc446d2239a89a6a0d64e223ba89f488cc446d2239a89a6a0d64d28b74199a0cfc2e1cca89d22669138ce85426a59420906898389a1fc4a2c14d,0x9032781a4c0f1e072683e1a1a3c0d35168499e1d0077403e9219a00da48734034c01e0502d2f091ba48eea0799233491a648e6a06e1234d01b2b9126cc93c8499324d2126c89388b0b9496c84b2425b292f93a150ac9a371e094583f12d346e3c128b07e252b8619c30ecf0667838241a260fe2513e1060e,0x148313c19260d268789839351c120d1307f1289f029862] = true := by decide +kernel
def p0_20 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,18),(17,20),(18,21),(10,11)], x0 ++ [(8,16),(17,14),(18,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 28 26 p0_20 [0xd20b513482fc0676033cca0bc0276013cc9a9c9899e013068383694190e0d3f071f839f01bca0f2d07e5136a2e80dd04664039a81dd40fb0462403d201f900d748fc365a193f0d3e071f0384a1bca2d1686a227d1a120fe37168945341a0bf009d804d33a1889aa60277013e809e4565340bba05a2504e3c,0xa87dd43ee81e62da05cd42eea17740b74d25993513ba89dd04f42c2da0bcd45eea2f7417596d01e6a0f7507ba039aac6069c0f20ff1b8b44a29a9a89dd44ee826721901eea0d7506d203f831bc80f4827e4135e2ea0d7407f023ba09ed04db406b220e1b3d0d1f86f28bcda1b482d44cf4347e1bca2f3686,0xa81dd00d9426c2da01cd40ee806ca135950c0894304a1de50f3f867943f945a0d0d49b4039a81dd40d9026c2da01cd40eea06c8135940c1b4139a89dd44ee82672da01cd40eea077403f4ba569350bba85dd02fd2e9663561b4139a89dd44ee826b1614d44eea27741358b0b68073503ba81dd00d65b40f9,0x126a077503ba01b204d853503ba81dd00d9026b2b983d0073403ba019a00d02d4f401cd00ee806680340b2b68073503ba81dd00d12c29a81dd40ee806896158c089030481de40cf207f20befc1e4c0d09b403ba81dd00d94a6c2da01dd40ee806ca535954c089030481de40cf2079f83f905a2c0d09b4039,0x944a846a0368273513ba89dd04d95b4039a81dd40ee8076934b5368073503ba81dd00fc2b46b4368073503ba81dd00ed269693591b4139a89dd44ee826ca317a00e680774033401a05a9e8039a01dd00cd00681656d00e6a077503ba01a25653503ba81dd00d12b2c18112060903bc819e40fc0676033cca,0x2e01ae80ed0473503ba819a08c4807a403f201b5087069f839f01e0e0d0706f283cf41f944d84ba83b609cc04ee0266c13c8b297017680b9a05dd02cd016895d4250f1f868fc37945a3d0d44e4c7c6e2d128a6be37168944f5f9037c81de40cf20684fca5be52ef296794bd81de45594404d45eea2fa552c,0x7980bb341fa02dd016895a5b80f35076603f60bbb05f48167472c34a8cfe5a7f2e9297f2837941a0d2d552e839341a602fd016e80b44ad25c0726034d41fb05dd82fa40b3a39619fcb4fe5d252fe506f28341a5aab2a8cfe1a7f0e9287f28b7945a0d0d449fc3a4a1fca2de51683435140c1f1b8b44a29a,0xd250de5168b435158c0ba833295f202d9017480b9a89dd44c9017a52b3a7a0cdd06768333419bca2f32a2f4a9ba54ed2a66953a6a1ce4d553026a0cca17c82b6415d20ae6a2775132415e942ce9e83b741dda0ecd076f283c8aabd0a6e853b4299a14eba87b93550c19fcb4fe5d252fe506f28341a5ab2dd,0xe605252fe5079fcb4fe5bca0d0e96aacaa29287f28bcfe1a7f0de5168743517ca2f3f869fc37945a1d0d457302ea0fd826ec139809bc80f22dcdc05ae02fd016e80b9a05a25057903dd03ae81fd04ee8279a83b205d09ba835d41fb05dd82f3513d2059c9c80cfe1a7f0fe51749437945a2d0d449fc3f945,0x5bca0d1e96aacaa3e5174943cfe1a7f0de5168f43515250f3f869fc37945a3d0d458305252fe5079fcb4fe5bca0d0e96acb741e602ecd07680b3405a25896e03cd41d980ed82e6c17d2059d1cc0d2a29297f283cfe5a7f2de506874b554ba0e4d06980bb4059a02d12c49701c980d35076c17360be902ce8,0x52660737949e940da9f283f41dba0eed076683b7941aa9aa0317ca0e92979fcb4fe5bca0d1e96acb741e602ecd07680b3405a25796e03cd41d980ed82e6c17d2059d1cb8d2a3e507494bcfe5a7f2de5068f4b554ba0e4d06980bb4059a02d12bc9701c980d35076c17360be902ce8e5c7ca0e92979fcb4fe,0x835d45e2c0f0e868b033538d1f28b7945a8aea09201fa08dd046ba039a81dd40c4807a4036e7c80f9826cc137901ec04f22d2fc05f202d9016f80b6505e25056504900fd046e8239a81dd40d74062403d201b73e407cc136609bc80f602791697e02f9016c80b7c05b282f12b28283e527e0737039d81cda,0x16d80bc4af30b8bd05eea2edd079b03c7a1a6c0cd4e346141f28b7945a8a74172e835d45e2c0f0e868b03364e80e5c06ba83c5c1e1c0d1706749d01cb80d75078b83c381a2e0ce993864d13a0b9741aea2f1607874345819aa12071903a4059202db01789624240e3207480b2405b602f12c4bb0274172e,0x386c02d6017ec0b7605cc02cf207895a40e1ba8b5d45fa09dd04f68279a839a09cd8d387ca2de516a2bd05eea2edd079b03c7a1a6c0cd97a03dd41db80f37078f034dc19d2f407ba83b701e6e0f1e069b833a64e19345e82f75176e83cd81e3d0d36066a8481c640e9016480b6c05e257909038c81d202c9,0x6ea0d750735133a6ea0d7507f2079a899d3070dd41aea0fe40f35133a5ce1b00b5805fb02dd81679039805e25096] = true := by decide +kernel
def p0_21 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,18),(17,20),(18,21),(10,14)], x0 ++ [(8,16),(17,14),(18,14),(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 28 29 p0_21 [0xa05dd02cd017d168ad260277013fa09fe5f2cc72c36817350bba85fd02d92c29a85dd42fe816c9613a02e6817740b3405acb681f350fba87fd03cd5b4139809dc04fe826e190b326077703bfa1dea584e80b9a05dd02cd01725593a07e683f741f340f9cac686982678e8fc6e3516894535f1b8f04a2c12d,0x1a0b1e07520beac1a3c0d05a65fe52ff997d94bfdd3954c1fa0b7d05ed0ef9076c83bdcb132e078b03cac1d482d160682c581e560ea4168b03416987f943fe61f650fe74e54306ea2d7517cc3b981db30ef72c4cfa1a570f0687528b41a1a892b878343a945a0d0d45c81f9a0fdd07d903e9d3940c0e80b9,0xf9a0fdd07cd03e152e9c9d0073403ba019a00f62d4c1c368073503ba81fd00e8241656d04e60277013fa09b09d017340bba059a02cd5b4539829dc14fe8a6e9f0b3260277013fa09e8584e82b9a15dd0acd056b27405cd02ee816680b3534e16307e82df417b4bbe45db22ee72c4c981e3c0ea417d583478,0xb9a15dd0acd0575128d95696346d00e6a077503fa01d8522ca9a81dd40fe8076148b2b68673033b819fd0cd84d3818b7516ba8be61dcc0ed9877b96266d0ea51787434ae1a1d0d45528bc3a1a570d0e86a2e40fcd07ee83ec81f4e9cae60da09cc04ee027f41390b1368073503ba81fd00f8341666980e81,0x1be80f6967c8b36459cc589d303d781c482fa306af03416bc0e2417d1835781a0aa70fd01be80f6867c8336419ec589d703d581e460e2416ab03416ac0f2307120b5581a0a870dd41aea0f986730336619ec589df4348e1e8d0e2516a343512470f4687128b51a1a8a070da03cd41eea0ff407a8944d8e82,0x805dc02fe817b1c4ac569b40b9a85dd42fe816c26b00e5ba835d41f30ce6066cc33d8b13b687128bd3a1a470d4e86a28945e9d0d2386a743515ce0e82b9a15dd0acd05751289b1d057342bba159a0aea251b29b1ab0da01cd40eea07f403c8d85953503ba81fd00f2361656d0ce60677033fa19b0ac70fd0,0x7dd03f341fba0f9a07ce5ec53b629bb14e60a770533629b53d057682b7415cd0aee856682b3558e0d30747e371a8b44a29ae8fc6e35168944f5b4039a81dd40fe8079148b536817350bba85fd02f5ac4da01cd40eea07f403c2a1599b6065a1b4039a81dd40fe8079148b4b6817350bba85fd02d85b40b9,0xd9877c83b261db20ef72d4e40fd207d903fca1f240fb287f3a72a183703eb81fe40fcd07d903f9d4e9d3750eba87e61bcc0dd986f9d4ea13070cae1d250d2b878343a945c240d0686a2a4a1a570f0687528b8481a0d0d450305a1cdd0e73513ba899a1cee2816e7b0eed876ec3b981ddc0ecd876d2f40fda,0x95c38c81a1d0d457307a08ed046e8239a81dd40cd0474120b73d8276c137609cc04ee0266c13697a02ed016e80b9a05dd02cd0166af609db04dd8273013b8099b04da9e80bb405ba02e6817740b34059a9a70b18399774cbb665df22ec9976c8bb9cb5390bf485f642ff297c90beca5fee9caa60e61dd30e,0x2068f435164c1b81f5c0ff207e683ec81fcea74e9ba8f5d47f30fe607ecc3fcaa55090386570ea51695c3c5a1d250e52068b435154a2d2b878b43a4a1ca40d1686a2c183703eb81fe40fcd07d903f9d4e9d3750eba87e61bcc0dd986f9d4eaf3270a4a1e570ea51787434ae1c640d0e86a2cae1d4a2f0e86,0x98674c336619f20cc9866c833d8b52870e261e470ed28691c3d1a1c4a2d4686a481c2d0c6e8639a81dd40cd0c76148b73d8676c337619cc0cee0666c336934e062dc0fae07f903f341f640fe753a74dd47aea3f987f303f661fe552abcb9c2a51795c3a4a1e3d0d2b87390347a1a8b2b874943c7a1a570e7,0x4828225075283f41dda0edd076683b9cab1aa0397730e251791c3b4a1ebd0d2386af435264e1d4c3c8e1c4a2d2387ab43b4a1aad0d498387330ed28791c38945e9d0d2386a743525ce168637431cd40eea066863c8d85b9ec33b619bb0ce606770333619b4ac70e659d32cd9967c8b32659b22ce62d4a9c3,0x1128ba945a923017580be405b202f9416ca0bc4a130a08c05d602e9017ca0b2405b282f12ccba823017580be405d202d9016480bc49b2ca08c05d602f9016c80be505b282f12c] = true := by decide +kernel
def p0_22 : AtlasEntry := (23, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,18),(17,20),(18,21),(10,22),(11,14)], x0 ++ [(8,16),(17,14),(18,14),(10,11),(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 28 15 p0_22 [0x819ce50fe06709435154c197034b81a602dd0a7340bba059a14eba866c4c05b82ce681660b3ab81ac9c167340b3059d5c0d65b03b9ca5fc0ee1296aaa181b4179f434fa1ba02fc0a760533405df40cd99cc34e61f804ec02709035d3a02fe16770b3afa1acbe16770b3afa1aca06099e2a3f1b8f45a2514d,0x40fe80641656d04e60277013fa09c8585b40b9a85dd42fe816727405cd02ee816680b356d04e60277013fa09a87c2cc9809dc04fe827a1613a02e6817740b3405f9564e80b9a05dd02cd0166a69c2c60c981a4c0d7016e9539a05dd02cd2a74d43362e02dc567740b3159d4c0d64e2b3ba0598acea606b2d,0x7340bba059a02f2365489b1cd0da01cd40eea07f403a8b4b68273013b809fd04ec249613560627d05e6d0d3686e80bf029d814cd0176d03366730d3987e013b009c240d05f0b3b8599a02eb686b2b981d017340bba059a02d65b4039a81dd40fe80641663a02e6817740b3405a472305366991b4039a81dd,0xb04da9e80bb405ba02e6817740b340598ac6871a2a3f1b8f45a2514d547e371e8b44a27ada05cd42eea17f40be4b2599340bba059a02f23994c9b1cc8da05cd42eea17f40be4b2595b40b9a85dd42fe817c964b33681f300fb807fd03f1a8d393590e80b9a05dd02cd016b2da01cd40eea07f403a8b51d01,0xf36079d2cd062c3d017680b7405cd02ee816680b357b04ed826ec139809dc04cd8272164b53d03f681f740fcd07ee83e681f3958d1e80bb405ba02e6817740b34059aad046e8239a81dd40cd0472158b73d8276c137609cc04ee0266c13697a02ed016e80b9a05dd02cd0166af609db04dd8273013b8099,0xf405da02dd017340bba059a02d69ec0fb607bb03e601f700f36079d34b0f609db04dd8273013b8099b04da9ec0fb607bb03e601f70] = true := by decide +kernel
def p0_23 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,18),(17,20),(18,21),(10,22),(11,23),(15,14)], x0 ++ [(8,16),(17,14),(18,14),(10,11),(10,14),(11,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 28 8 p0_23 [0xf405ba02e6817740bc4a25054b43c181a0c0f1687290394a1a2d0e9206a4b203d016e80b9a05dd02f1289416e81d740fe80b7405cd41f1289426c1ad60d7cc6b9835b31af128932590191c348e1e2d0e0987094345a18482d4491c3c5a1c130e12868b430905a89c80e8d47e371689453551f8dc5a2514d,0x6120d090783034181e2d0e52068b43526ac0d560795c34ae1cb40f2b076013aea19b18a] = true := by decide +kernel
def p0_24 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,18),(17,20),(18,21),(10,22),(11,23),(15,19)], x0 ++ [(8,16),(17,14),(18,14),(10,11),(10,14),(11,14),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 28 26 p0_24 [0x39a81dd40ee80751696d0ce60677033ba19d879272bac3d037341bba0d9a06d64d30746a3f1b8b44a29a2e01ae80fd0473503ba81dd00f6806e8237a01b50a5069e83c781cda0d070625134781b480d84ba83e609cc04ee026cc13c8b297017c80b9a05dd02d9016895963d0e6986830347a1b482d44e4c,0x341bba0db206f32b2e40dcd06ee836c81bccacb260783439661d640d0686a281836817350bba85dd02f92c93a6d02e6017700bba05e25126cb9c36817350bba85dd02f92c9397a02e6817740b3405e6532bc69c3d037341bba0d9a06d65b4039a81dd40ee807516a7a02e6817740b3405846caf1365da1b4,0x4827d303a681a3e0d98ba5bd32df296eccb6ca5becacb4cb7ca5bb32db296fb2b2c781c9a0fa6874d434781a0aa60cb01a580f170793039209d740d1706cc5d0de986f9437661b650de6565a61be50dd986d9437995962c0e5d079343aea1a2c0d0543061a0d0d079383c181c944eb3068303662e06f9037,0xdd0cd9067b139720cee866c833d89ca8b0d4a1aa50f33878343c945a0d0d49cc339819dc0cd9867b1394c0cee066cc33d89ca0b0da07cd43eea1f740f88844d9e80b9a05dd02cd0171108d95797346d00e6a077503ba01d8522ca9a81dd40ee8076148b2b68673033b819dd0cce4d5858c19e034f01e3e0e,0xcd9867b1396161e80b9a05dd02cd01711089b3d017340bba059a02e2211b29b1ab8da01cd40eea077403c8d85953503ba81dd00f2361656d0ce60677033ba199caeb0d481aa40f1e07920becc1a3c0d09b4b3e459dd2cd91673139722cee966c8b3989caab0d481aa40f16079983c905a2c0d09b433e419,0xee836681b595cc1b4039a81dd40ee8079148b536817350bba85dd02f1a74da05cd42eea17740bc2a1599b3865a1b4039a81dd40ee8079148b4b6817350bba85dd02ce5b40b9805dc02ee817b1c4ac579b40b9a85dd42ee8167269c165a94354a1e4a2f1e8699c347a1a9398673033b819b30cf62729819dc,0xbba05f2592749a05dd02cd017d1cca64d97386d02e6a17750bba05f259272da05cc02ee017740bc4a2579b40b9a85dd42ee817c9649c9a70f40dcd06ee836681b596d00e6a077503ba01d45a9b4339819dc0cee867a190d34e8d686d00e6a077503ba01d45a5b4339819dc0cee86721e49c9ab0f40dcd06,0x360f2e072903c9c1cc82d2e068b03426322f6077294bb81da322d554583370f2e8793c394a1cca2d2e868343526330e5207e013b009a330d85058356062cf41a7a0e4a278f0349c1da60d1e06cc5c0df206e6837741b640da6565c81b9a0ddd06d9036995963d0e69869303b481a3d0d458306d02e6a1775,0x416974341a1a8a0b0da05cd42eea17740ba4925a9b40b9805dc02ee81789449b2ed0da05cd42eea17740ba4925a5e80b9a05dd02cd017994caf1ad0591370f3687328b94a1a4f0d36868f43526330e5207e033b019a330d058583b60f260729039905f4e0d26068f03426320f60672943b819a320d455583,0x1aea2f1686a4074b81a2c0d89b4061a19603c5c1aea0f1606a4134b01a2e0da59703c581e2d0d2e068b034151618683c5c1e0c0d6406a5134341a0c0da99743c581e0d0d6416a52f4ba1a0d0d49974bc585e0d2d6406a5074ba5a0d2d59b5055a18683c5c1e0c0d6406a5134341a0c0da59743c581e0d0d6,0x3f405db40fc0e760733405a6d0cd99cc3f019d80cd398729034161617581740d642fa4075a0c4cf2607e933a6a1cd02ee816693349819b2eb0cf01e3e0d3506a413e581a780d1f06d2c981e3c0f968693034781a0aab0cb01e2e0d75078b035209a580d1706d4cb81e2c0f1686a40f4b81a2c0d099703c58,0xe407060d83074183c381cb30c8306b20b523500b2b4c1e7a0f4a278f034dc1a7a0d1e06dcb481e6d0f1e869b034da1a3d0d458582cb6817350bba85dd02e92496a4d02ee816680bd8e65326cbb436817350bba85dd02e9249696d05e602f7017ba0be552ad4da05cc02ee017740bc4a2574d682c974179b4,0x422134805305ae80f9017340bba05b202f1274ca034c16a60b9305cd02ee816260bc49b2e805819cc0cfd06630337419e65495406c0ed6077303bf41d8c0edd0779156510083439661e070f0306128b5905a060d48] = true := by decide +kernel
def p0_25 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,18),(17,20),(18,21),(10,22),(11,23)], x0 ++ [(8,16),(17,14),(18,14),(10,11),(10,14),(11,14),(15,14),(15,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 28 24 p0_25 [0xda90943c181e3d0e720683031297a3d0d49094bc185e3d2e7216830b1283a3d2dc80eacda82ad08481e0e0f1e07398341c18944d1e06e413694250f06078f439c81a0c0d1e86a24e65c252f06178f4b9c85a0c2fd0768f4b566570f901797834ae1b202d64c503931d1a8fc6e2d128a6ba351f8dc5a2513d,0x40db206e9037ca1b240db286f32b4a181098793034981d250f068709038905a0d0d49c81b9a0ddd06d9037994caca060f40dba06ed037341bba0d9a06d69ec337619db0ce606770333619d879274bac3d036e81bb40dcd06ee836681b5934c1d1a8fc6e2d128a6a12078383c781ce60d070625134781b904,0x31e46c2dcf619bb0ced8673033b8199b0cce5758732cd99674cb3e459932cd9167313a5561cc336619d30cf90664c336419ec4e94586670d33876943c1a1e4a2d09868343524160e863b431cd40eea066863b0a45b9ec337619db0ce6067703336199c9ab0b18390b6c85ba42df296c90b6ca5becad2a60e,0xa51685835260e0ec0bb605cc02ee0166c0bc4ac4d97386070d03872b03c0c1aa50ea51681835240e0ec0bb605cc02ee0166c0bc4ac578d382cb25176943cce1e3d0d33869cc347a1a934b0b4a1e4a2f338787434ce1a330d0e86a4cac3338699c3c945e2d0ed28694c345a1a930b07431da18e6a07750334,0x5a1d0d49c81b9a0ddd06d9037994cacb2604a61e4c0d26078b439481d250ea4168b43527206e6837741b640de6532b2c183d036e81bb40dcd06ee836681b5a7b0cdd8676c339819dc0ccd86721e49d1ab0f40dba06ed037341bba0d9a06d657304d42eea16749a85dd42ce99386070d0386a943c2c1cac0e,0x4261a0d0d49ab03c581a2c0e5d079343b019aac0cd90504161ec137609db04e6027701336099d3d826ec13b609cc04ee0266c13ca9d2e70f605bb02ed817300bb8059b02d68d383560624e61d250f26078f439c81a4c0ee4168f43527206e6837741b640de6532b2d18119874943c981e1d0e32069303990,0x2cd0166cf609bb04ed8273013b8099b04ce97347b04dd8276c139809dc04cd827953a38d17587324d99274c93e4499324d9127113a4941f9926cc93a649f224c9926c893889d2a70aac39826cc13a609f204c9826c813c89d24a2fcc136609d304f90264c136409e44e9438516184c3c581a2c0e52878343,0x5a6330e52878b03c3a1a2c0d1986874352656194c3c581a2c0f168729434a61a2d0d498587a02dd017680b9a05dd0] = true := by decide +kernel
def p0_26 : AtlasEntry := (21, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,11),(12,16)], x0 ++ [(8,16),(9,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 28 14 p0_26 [0x519c28d814774138d01dc555c34361a1d250eb2069299e0c0a71a0bf0e85c2a1353a06f1b068d839c518e28f8147d05b6051ab3d906ec8398058c02ff907e170a6a714638a3cd01f028fa0b6c0a3390e28f3407c0a3e82db028ce5c9439d81ba50fb286929d81ba50fb2869281a0c0a71a0bf0e85c2a135,0xee29aa2c19160e09073c83b8a6a9287c34361a1cfc0cd0169272228a45f09c5c27a9a8b8d45fa416d20b79058d54a25f0b8508194374a19a50f8686c343a4a1d640d259a03b2059902e6e0726034d018c542213a49003503f0a1da08ce286e143ba01d740d8438a3e0519c28d814774138d01dc56438a3e,0xf94741a320d1c928ce28abf01f4a0da5073f83f941bca0d897f03b2819940e4e0725031281b532c0bf01f4a0da5073f83f941bca0d957e03e941b4a0e7f07f2837941b0a9287c34361a1cfc0fe516f28b4970d0d86873f03f945bca2d2544467e0d3f0684a3be51d068c834671522120e8b0645838241cf2,0x901b480fa02668137901b73d416ea0bb5059a82f92c95d7a05dd02f6817b2059902fa02e68173a7a83dd41f6a0fed07b683cd41e8272e2f94741a320d1c928ce2a2cbe1a5f0e8d079143af01a450ef5071a03564f20f1f47478323c1a3e8fe29ac7d1d1e0c8f068fa3f8a69ca0be51d068c834724a338a8a,0x1d0276813e] = true := by decide +kernel
def p0_27 : AtlasEntry := (21, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,11),(12,18)], x0 ++ [(8,16),(9,18),(12,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 28 14 p0_27 [0x851dd44cc146d0a3ae81dc555c3036181d240eba8682a220d0a71a8bf0e85c2a1353a86f1a068d039c518e28fa8b7d0a36851ab3d946eca39a058d02ff947c160a8a714638a3cd41f516fa146d0a3390e28f3507d45be851b428ce5c9039da1ba40fb206829da1ba40fb2068291a0d0a71a8bf0e85c2a135,0xce29abe41d060c8307248338a6a9207c3036181cfd0cd4168271e28a45e09c5828a9a0b8d05fa516d28b79458d54a25f0b8528190374819a40f8606c303a481d750d05dd03ed0db686e4d0726036e818c542213a49003403b511f050eea06714360a1d700d8438a3e851dd44cc146d0a3ae81dc56438a3e,0xf907418320c1c920ce27abf41f480da4073f03f901bc80d897e03b2019900e4c0724031201b532c0bf41f480da4073f03f901bc80d957e83e901b480e7e07f2037901b0a9207c3036181cfd0fe416f20b4170c0d86073f43f905bc82d0533c63e0d1f0684a3a2d19168e794771522120ef907418320c1c92,0x941b4a0fa8266c137941b73d016e80bb4059a02f92c95d7b05dd82f6c17b2859942fa82e6c173a7203d901f480fec07b603c901e9272e2f907418320c1c920ce29acba1a5d0e8c0791c3af41de80d23871a83564f28f1f0747a323d1a3e0fe2a2c7c1d1e8c8f468f83f8a89c98be41d060c8307248338a6a,0x1d8276c13e] = true := by decide +kernel
def p0_28 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,11),(12,21),(15,14)], x0 ++ [(8,16),(9,18),(12,16),(12,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 28 12 p0_28 [0x68383f941cf80de50796836163f0d1f87f28b84a1bca2d16869247e1fca2e1286f28b45a1a4a888f09c5c2d14d15e0d5e8738131c09d5b0eb4175ec3bd05f85c26c1c31dfa0fe407c0636031e459538331c19d240fd017e170a25054943c7e1c250f3f868b434963f0e12879fc345a1a4aa98f09c5c2d14d,0x3c0d0555063e0d1f073ca34531dc514ab03cac1a560f2b8695c3b009d5b0ead0768533667e0d3f07e80b7405da82e92068b034163e0d1f073ca34531dc54554463e0d1f073ca34531dc545838341c1fca0e7c06f283cb41b13050682839281cfc0c4a07a5036a6581838341c1fca0e7c06f283cb41b2b070,0x5a04dd027ec137609fc80cd027916e7a82ed416ea0bf405ba02cd41689417a86ed436ea1b350de902f32995639018f8347c1cf28d14c771512bc0f2b0756c3cbe1a5f0fc0269583af41da14cd99f83a481fa02dd017ea0b4fc1a] = true := by decide +kernel
def p0_29 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,11),(12,21),(15,19)], x0 ++ [(8,16),(9,18),(12,16),(12,18),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 28 24 p0_29 [0x9410e14cc0a76d03f0b87726a4fe1da40f368692aa62640632031c31fc80f80c670636031bc80f4826c4dd01ae80c70477a03e0119c08d8047b4135d2e80c70477a03e0119c08d8047b4135d3482c7067f20b3019f85c399410e0cfe4166033f0b8732821c09db40cc027e170e64d5690347e1e6d0d24e4c,0xd416894955408f83f905c7d0e1206f20b4581a0be4171f438481bc82d160682f89c5a2a27223c27170b4535320319018e18fe407c0633831b018de407a413626e80d740638a3da09f028ce146c0a3bd01ae9740638a3da09f028ce146c0a3bd01ae9a41638333019bc82fc2e1cca08706660337905f85c39,0x2d5830336945ec0cfe517994933c0eda868f837905e6c0d056d4347c1bc82f360682f409db50cd027993539414446c80d6406e813da09fca0f22dcf505ee82d7416ea0bf405a2525ba035d01ed04f4a17994cab1c90dc0dae06fe2d1512bc0e60263013ab41fa04eb5175e83bd459b260663033a4a1ec0cf,0xd40ee806e1a0b3368277513ba09e8585b513da09dd44ee826aaa9c36a0fb407ba83dd01cd4d387c4e2d1512ea0f7406ba033285ed04f6a277513d2859d06066d28bd819bca2f32926781fc82d3f076d43cd81a0be4169f83b6a1e6c0d05e8533429db50f726aaa817507ba035d019942f68277513da89e94,0x6680340b2aa70da81ed00eea077403616d42f6817750bba05d2502ccda89ed04eea27741390d34e4d606d40f68077503ba01b0b6a27b413ba89dd04ce5b513da09dd44ee827753a9d36a27b413ba89dd04ee2716260e1b503da01dd40ee80741656d00eea077403a0b2b6a27b413ba89dd04d55b503da01d,0x505a2524e5027e0fe4173f43a481bc82d160682f905cfd0e9206f20b4581a0be27168a8aa88da81ed00eea0774036e6d44f68277513ba099cb6a0fb407ba83dd01d02d4da01fa00ee806680340b2b470da01fa00ee806680340b536a0fb407ba83dd01d02cac9c36807e803ba019a00d02d4da01fa00ee80,0x7905a1c0d058f83f905a3e0de4168703417c4e2d1513941f138b4515b2035901ba04f6826f283c8b73d417ba0b5d05ba82fd01689495e50fd44f34071a03ba89f680eca174a7a05f7406ba03740bed04f4a167272437036b81bf8b4544af0398098c04ead07e813bd45d7a0eb5166c98198c0ce1287b033f,0x7e0fe4169f837905a3c0d055507c4e2d1514240f1f07f20b47c1bc82d0e06b4b661f682ee9876a0b3505a2589da035d01e942f3299563981a584240f1f07f20b47c1bc82d0e06b29661cd30db4176a0b3505a2589ba036d01e942f32995639810903c7c1fc82d1f06f20b4381acb2b08481e3e0fe4168f83,0x4e2d1515240f3f07f20b4fc1bc82d1e06b4b661f682ee9876a0b3505a2588da03ed01ae80ed02e6817d2859d1cc0d2c292079f83f905a7e0de4168f03594b30e6986da0bb5059a82d12c4ed01ee80db4076817340be942ce8e605240f3f07f20b4fc1bc82d1e06b2cac292079f83f905a7e0de4168f03416,0x3d201c940ec8062503d281b73d026e813f941bca0f682791697a82dd417fa0b7d05b202f1292ba03c046e023d201c940d660764031281e940db9e8137409fca0de507b413c8b4bd416ea0bfd05be82d9017895d4901f0237811dc08fe40670236901bc80f4826d4f009b804ec027f20b3009bc82d64d407c,0xc82d05ba0b8681ae82f1707870345c19b374072e835d01e0c0f1c0683033a6e80e5d06ba03c181e380d060674a9c2a68dd05c340d74178b83c381a2e0cd5ba039741ae80f06078e034181ab374072e835d01e0c0f1c068303563951ba0b8681ae82f1707870345c19a9c68f905bc82d058407808dc046b30,0x1cd44e6c69c3e416f20b412e82f74174d03cdc1e3c0d37066c5d01ee80edd079303cf01a4c0ce8ba03dd01dba0f26079e0349819d2a70a9a17417ba0ba681e6e0f1e069b83352e80f74076e83c981e780d2606ac5d01ee80edd079303cf01a4c0d58e542e82f74174d03cdc1e3c0d37066a71a3280f905b,0x6e80d7407b4133a6e80d7407b4133a60e1b80b5c05fa02dd0167943da05e25297386e80d7407ea277513da89f682674a9c37406ba03da098d44d94178944ab2470dd05ae82fd44eea27b513ed] = true := by decide +kernel
def p0_30 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,11),(12,21)], x0 ++ [(8,16),(9,18),(12,16),(12,18),(15,14),(15,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 28 24 p0_30 [0x62128f3f069f83be51a298ee2a2cfc1a7e0ef9468a63b8a8b3f869fc3b405d250d1686927223c27170b4534578357a1ce04c702756c3bd05d7b0eb417e1709b070c73e83e031b018de40791654e0cc70670903f405f85c289414250f1f874943cfe1a2d0d258fc3a4a1e7f0d1686927263c27170b453553c,0x1a298ee2a2cfc1a7e0ef9468a63b8a2b27069383f941df80de50796836264a0d25072503bf818940f4a06d4cb0327069383f941df80de50796836564e0d2707f283bf01bca0f2d06c2cfe1a7f0fe51749437945a2d0d249fc3f945d250de5168b4349511195834ac1aad0f2b8695c3b409d5b0ead0760533,0xa04ed027ec1376099a04de407916e7a82dd4176a0bf405ba02cd41689415e40fd44eea27b513fa09dd04e6a27640ba13d02ee817b40bfb05dd82e6817d2059c9c80cfc1a7e0ef9468a63b8a895e0756c3cac1e5f0d2f8768134ac1d7a0fc0a66c8481e3e0fd016e80b47c1fa82d1e068272833f069f83be5,0x4af03f409d5a0dd0276813ad45d7a0cd0277a8b367a0ce9286e833b419fa82cd066894955408fa38241cf20d1687714d2bd0f2f069783ab41e570fd0275ec34ae1d814cd9ea0b7505d250f3f87e80b4fe1a3d0d257ca3cfc1a7e0d1cc7f1515530f1b8f04e2d1514120e79068b43b8a69c88f09c5c2d13d3,0xaaa0dd41aea0dc0476023b681f408cc047b5136234a2dd0676833f9459a0cfc399493a0ced067f28b3419f8732927409da04eda866813d0e64d5848346c1fc534e505111ec137409bb04ed827f2833609e45b9ea0bf405ba82dd017680b3405a2525c81b640dd206c9037a50bcca6558e487c5e37138b454,0xe604250f1f87f28b47e1bca2d0e86bacae212878fc3f945a3f0de51687434963f0fe5168fc37945a1d0d25f138b4534e4c5c7827168a88128679436945ba0ced06668337945f873294b411e414eea066823650990594650b6415d20af6a2775132415e942ce4e853b4299a14eda87a1dc9ab49068d83f8a6,0xfca2d3f86f28b47a1aeb2b8a4a1e7f0fe5169fc37945a3d0d259fc3f945a7f0de5168f43495531f138b45350943c7e1fca2d1f86f28b43a1af2dd07d80bbb41da02cd016896276a0eec07a40bcca6558e6069710943c7e1fca2d1f86f28b43a1aea5d0736836c05da02cd01689624d80db507a40bcca6558,0x4a0cc046f283d289b53d026e813b409fca2cd026f28b5d3521f138b45354943cfe1fca2d3f86f28b47a1af2dd07d80bbb41da02cd01689625b80fb5077603b60b9b05f48167473034b8a4a1e7f0fe5169fc37945a3d0d752e839b41b602ed016680b44b125c0736036d41db05cd82fa40b3a39814943cfe1,0xd06ba8bc3a1e0c0d06066a71a3e516f28b496121e8237411ed40d74072403ba818900f4806dce609b304fe406f203d809e45a5c80b6405fe02df016ca0bc4a0ac90f411ba08f6a072403ba81ae80c4807a4036e7304d9827f2037901ec04f22d2e405b202ff016f80b6505e25650487808dc0476023f941b,0x693835639517a0bdd45dba0f1e87930349819a9c68ca43e516f28b494e82e5d06ba8bc3a1e0c0d06066c9d01cb80d75078703c1c1a0e0ce93a039701aea0f0e07838341c19d2a70a9a274172e835d45e1d0f06068303354e80e5c06ba83c381e0e0d0706ac9d01cb80d75078703c1c1a0e0d58e544e82e5,0x1aea0f6a2634136405e2512ac81c37516ba8bf413ba09f6a0f682734139b1a70f945bca2d257a0bdd45dba0f1e87930349819b2f407ba83b701e3c0f270693833a5e80f75076e03c781e4e0d270674a9c2a68bd05eea2edd078f43c981a4c0cd57a03dd41db80f1e07938349c1ab2f407ba83b701e3c0f27,0xd0ee29a57a1e5e0d2f075683cae1d804ebd8695c3f4299b3d416ea0b84a1e3f0d1f87e80b47a1a4a79478f8347c1a398fe2a27261e371e09c5a2a29241df20d1687714d5511ba835d41ed44ce9ba835d41ed44ce98384c02c6017ec0b7605ec02cf207894258e1ba835d41fa09dd04fb513b4139d2a70dd4,0xe2d1457b04dd026ec13b6099b04de507916e7a82fd016ea0b7405da02cd01689495e50fd44fe8277513ba09ed04e6827650ba53d02fec17740bbb05ed82e6c17d2859c9c90f8bc6e27168a895e07e813ab41ba04ed0277a8baf419a04eb5166cf419c250dd06768333419fa82d129272813f472483be41a2,0x3e138b4534e813b409db04fe40668133609e45b9ea0b7505da82ed0166a0b3405a2585ea1b750dda86cd437a40bcca6558e604f28f1f068f834331bc544af03a761d7a0f270797c3f009a4e0d2f86e853365240f3f07680bf505a7e0cd0168f036155413ca3c7c1a3e0d0cc6f1515c7c27168a69c98b8f04,0x3b6099a04cd826f203c8b73d416ea0bb505da02cd416680b44b0bd416ea0bb5059a82d90178944ab3d02ee817b40bdb05cd02e6c17d2059c9cc0be51e7e0d3f068e63f8a895e075ec3af41e5e0f2f87e8134bc1a5f0fc0a66c8481e3e0ed0168f833405fa82d1e06c27282f9479f834fc1a398fe2a2aa62e,0x6e7a02dd0176a0bb4059a82cd01689697202d9017480b2405b282f1289567b05dd82f6817b60b9a05cd82fa50b3939a15507c5e37138b4544ec13b409db04fe50668133609e45b9e80b7405da82ed0166a0b3405a25a5c81b640dd206c9037a50bcca6558e687c5e37138b4544e505c7c27168a69d027681,0x17680b3405f259294b9a3d416ea0bf405ba02ed4166a0be4b25096347a89dd44fe8277413da89ed04e6ca9a3d416ea0bf405ba02ed016680be4b25792347a82dd417e80b7405da82cd417c964ad2068f513ba89fd04ee827b513da09cd44e68273638d1f178dc4e2d1513b04ed0276c1334099b04de50791,0x1b0d9a347a82dd4176a0bb4059a82cd017c964b13268f505ba82ed417680b35059a02f92c96660d1ea0b7505fa02dd0] = true := by decide +kernel
def p0_31 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,14),(11,21),(19,22),(20,23),(15,19)], x0 ++ [(8,16),(9,18),(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 28 27 p0_31 [0xa0ff207fe83ec81f4e9ca060da05ba02fe816680be8b4559b413f809fd04ff2f9663951b50bda05fd42fe816c9616d02fea17f40b64b0b6816e80bfa059a02d55b50fda07fd43fe81e6ad809ed04fe027f41370c8599b43bf81dfd0ef52c2da05ba02fe816680b92aab683ee81ffa0f9a07ce553434c1444,0x829fd14dd3e1666d04fe027f413d0b0b6856e82bfa159a0ad55b40b7405fd02cd0166a69c2a60fd05be82f6877c83b641dee5899f034ac1e0c0ea4168303412560f0607520b4181a0b4c3fca1ff30fb287d3a729183f516fa8bd81df30ed9877b96267d0d2b878343a945a0d0d2495c3c1a1d4a2d068692d,0x2c4cda1d4a2f0e8695c343a1a4aa51787434ae1a1d0d25b41fe40ffd07d903e9d3958c1b013da09fc04fe82721626d40f6807f503fa01f0682ccd303683ee81ffa0f9a07c2a5d396d00dd007f4033401ec5a98386d40f6807f503fa01d0482cad809ed04fe027f413616d02dd017f40b34059ab60a7b453f,0x386d41f680ff507fa03d44a26cda15ba0afe856682ba8946caaca9a36a07b403fa81fd00ec291656d00fea07f403b0a4595b033da19fc0cfe866c269c0c5fa0b7d05ed0ef9076c83bdcb133607520bc381a560d0e0682a905e1c0d2b068703416987f943fe61f650fa74e57307ea2df517b03be61db30ef7,0x4d9b42b7415fd0acd0575128d94d8d546d40f6807f503fa01e46c2cada01fd40fe80791b0b2b6067b433f819fd0cd855387e80df407b433e419b20cf62c4ef81a460f4607120b5181a092307a3038905a8c0d052387ea0df507b033e619b30cf62c4efa1a470f4687128b51a1a492387a3438945a8d0d250,0xa45a5b50bda05fd42fe816c2d805ed02fe017f40bd8e2562acda85ed02fea17f40b61358072fd01be80f6867c8336419ec589db038905e9c0d2306a703414482f4e0691835381a0ae70fd41bea0f6067cc336619ec589db438945e9d0d2386a7434944a2f4e8691c353a1a4ac70da15ba0afe856682ba894,0x683b741ded0ecd077f43b697a87ed43eea1f740f9a87cd03e72f429da14dd0a7b4533429fd14da9ea2bb515ba8add0566a2b34159aaa706981e3d138d45a251513c7a271a8b44a28ada81ed00fea07f403c8a45a9b50bda05fd42fe817ad626d40f6807f503fa01e150accdb032d0da81ed00fea07f403c8,0xa02cd416680b3534e15307e87df43fa61fe50fb287f3a9d3a7e81df40fb437e41bb20df3a9d4a60e19583a481a560f0607520b86a1a0c0d0549034ac1e0c0ea4170d434181a0a460f41dda0edd077cc3b341db30ef72d4f50fda87dd43fc81f350fb207d3a728182c0e6e073da09981cfe8277140b73d077,0x1a560e3a868703416560ea41787034ac1c750d0e0682b983d077683b741df30ecd076cc3bdcb53d43f6a1f750ff207cd43ec81f4e9cac60f011d808dc047b4033011fd00e82416e7a04ed026e813da099a04fe826d2f505da82dd416e80b35059a02cd5e813b409ba04f68266813fa09b53d4176a0b7505b,0x9ea1a3c0d059583a481e3c0d2b073d434781a0b260fd0fbe87f4c3fca1f650fe753a74fd07be83f687fc83f641fe552a9491c32b07520b4ac1e2c0e92072d434581a0aa4169583c581d240e5a868b034160c1fa1f7d0fe987f943eca1fcea74e9fa077d03ed0df906ec837cea75799385240f2b07520bc38,0x6768337419ed0ccd067f4336954e1c683c8c1da40d2307a3038905a8c0d092387a0ced066e833e6199a0cd9867b16a40e160637031ed00cc0c7f403b0a45b9e833b419ba0cf68666833fa19b49a70317e87df43fa61fe50fb287f3a9d3a7e83df41fb43fe41fb20ff2a955e5ce1520bcac1d240f1e069583,0x4682eb417ea0b7505f202d9016896249011a0bad05fa82ed416ea0b3505a2558d401cbbd07120bc8c1da40f5e0691835781a13270eb41e460e24169183d581da40d560684c1c39d076903c8c1c482f4e0691835381a12e70f419da0cdd067cc333419b30cf62d4b1c2c0c6e063da019818fe80791b0b73d0,0x8905d482d091a0bad05fa82dd417c80b6405a25298404682eb4176a0be4059a82d901689665d011a0bad05fa82ed416ea0b3505a24d9540] = true := by decide +kernel
def p0_32 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,14),(11,21),(19,22),(20,23)], x0 ++ [(8,16),(9,18),(10,11),(15,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_32 : verifyLeaf 28 27 p0_32 [0x8343a945c240d068692a4a1a570f0687528b8481a0d0d250305a1cf6a26e873fa899a1cee2816e7b0eed877b03b761dfc0ecd876d2f40fda07f683ee81ffa0f9a07ce5ec53b629ec14dd8a7f0533629b53d057682bda15ba0afe856682b3554e0d305110f1e8f84e2e1a8b44a29a78f47c27170d45a2513d,0xc13f8099b04da5e80bb405ed02dd017f40b34059abd8276c13d809bb04fe0266c136a7a02ed017b40b7405fd02cd0166a69c2a60e61dd30ed9877c83b261db20ef72d4e40fd207d903fca1f240fb287d3a729183f03ef81fda0ff207d903f9d4e9d3f50efa87d81bf30dd986f9d4ea13070cae1d250d2b87,0x8692c18398774c3b661df20ec9876c83bdcb53903f481f640ff287c903eca1f4e9cae60fc0fbe07f683fc81f640fe753a74fd43bea1f606fcc37661be753ab4c9c2928795c3a945e1d0d2b87190343a1a4b2b87528bc3a1a570e320687434958c1e823b411ed40dd047f5033411d0482dcf609db04f6026e,0x62fc0fbe07f683fc81f640fe753a74fd47bea3f607fcc3f661fe552ab4b1c2a51795c3a4a1e3d0d2b87390347a1a4b2b874943c7a1a570e72068f434964c1f81f7c0fed07f903ec81fcea74e9fa8f7d47ec0ff987ecc3fcaa55090386570ea51695c3c5a1d250e52068b434954a2d2b878b43a4a1ca40d16,0x930cd9067b16a5ce1ccc3b4a1e470e2517a74348e1a9d0d296385a18f6a06e863fa819a18f23616e7b0ced867b0337619fc0ccd866d2a9c398674c336619f20cc9866c833d8b52470e261e470ed28691c3d1a1c4a2d46869481c2d0c7b5037431fd40cd0c76148b73d8676c33d819bb0cfe0666c336934e0,0x9416ca0b44a130908c05d602e9017ca0b2405b282d12ccb2423017580be405d202d9016480b449b2a908c05d602f9016c80be505b282d12c482423017580be405d202d9016480b44ab1a90397730e251791c3b4a1ebd0d2386af434a64e1d4c3c8e1c4a2d2387ab43b4a1aad0d29838730ce9866cc33e419,0x1bb20df3a9d4a68e12307a87ed43eea1fe40f9a87d903f9d4e9d3d06f6837741bf30dcd06ecc37cea750983840c1ea1fb50ffa07ed03eea1f740f9a87cd03e74f515da8afd057682b7515ba0acd456682b3654e0d307c6e2f1e89c6a2d128a8be37178f44e3516894515128ba945a523017580be405b202f,0x86f4c37661bf20dc986ec837cea7579b385cc1ea1fb50fba87f903e6a1f640fe753a74f41bda0ddd06fcc37341bb30df3a9d5a64e16307a82ed417e80bb405ba82dd0166a0b34059b3d4176a0bf405da02dd416e80b35059a02cd8d3854c1c81fa40fb207f943e481f650fe753a74e61bd30dd986fc83726,0xb207f943e481f650fe753a74e61fd30fd987fc83f261fb20ff2a954a48e1a307a87ed43eea1fe40f9a87d903f9d4e9d3d07f683f741ff30fcd07ecc3fcaa556963864c1ea1fb50fba87f903e6a1f640fe753a74f41fda0fdd07fcc3f341fb30ff2a954240e18307207e903ec81fe50f9207d943f9d4e9d39,0x327207e903ec81fe50f9207d943f9d4e9d3987f4c3f661ff20fc987ec83fcaa55797386cc1c81fa40f] = true := by decide +kernel
def p0_33 : AtlasEntry := (22, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,21),(11,14)], x0 ++ [(8,16),(9,18),(10,11),(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_33 : verifyLeaf 28 17 p0_33 [0x6c05e7c0d3e07b40b7429fd02cd0a77d43366720d3907b013f809c250d75b40b7059982cebe06aa7059982cebe06aa9181b4179f434fa1b814dd01660533405df40cd99cc34e61b804cc0270903593c2cdd01670b3afa1aa9d01670b3afa1aaa060a22267878d47827160f45a25151547c27170f45a2514d,0x6816e80bfa059a02d55b503da01fd40fe80641666d02dd017f40b3405a472305366991b503da01fd40fe80641656c04f6827f013fa09c8585b50bda05fd42fe81672da05ba02fe816680b356c04f6827f013fa09a87c2ccda09fc04fe827a1616d02dd017f40b3405f9555b40b7405fd02cd0166a69c2a60,0xba14fe8166853b6a19b339069c83d809fc04e128692b981f4179b434da1b814dd01660533405db40cd99cc34e61b804cc02709034158c1b40b7405fd02cd016aada81ed00fea07f403a8b536816e80bfa059a02f2365489b1cd0da81ed00fea07f403a8b4b6027b413f809fd04ec249616d06dd036626aa3,0xb357a04ed026e813da099a04fe826d4f505da82dd416e80b35059a02cc553438d0f1a89c7a2d128a89e35138f45a251456d42f6817f50bfa05f2592d47405fd02cd01791cca64d8e686d42f6817f50bfa05f2592d2da85ed02fea17f40be4b25a9b00fda07fc03fe81f8d469c9ad0313e02f36069b03da05,0xe826d4f407da03dd01fb40f3407fd03ce95683151ea0bb505ba82dd0166a0b34059abd02768137409ed04cd027f41390b25a9ea1fb50fba87dd03e6a1f340f9caa68f505da82dd416e80b35059a02cd560237011ed00cc047f40390ac5b9e813b409ba04f68266813fa09b4bd4176a0b7505ba02cd416680,0x4ed827b0137609fc04cd826d2f405da02f6816e80bfa059a02cd5ec13b609ec04dd827f0133609b53d017680bda05ba02fe816680b3154d0e345110f1a8f84e2e1e8b44a29a78d47c27170f45a2513d7a82ed416ea0b74059a82cd016acf407da03dd01fb40f3407fd03ce9a547a04ed026e813da099a04f,0xf6c0fd807bb03fe01e6c0f3a6951ec13b609ec04dd827f0133609b53d81f6c0fd807bb03fe01e6c0f3a55a0c547a02ed017b40b7405fd02cd0166af609db04f6026ec13f8099b04e42c96a7a07ed03fb41f740ffd07cd03e72a9a3d017680bda05ba02fe816680b355a08f6a06e823fa819a08e42b16e7b0,0x3d4176a0bf405da02dd416e80b35059a02cd9ea0bb505fa02ed016ea0b74059a82cd0166cf505da82fd017680b7505ba02cd416680b3254d0e347c6e2f1a89c7a2d128a8be37178d44e3d16894515e80bb405ed02dd017f40b3405ab3d81] = true := by decide +kernel
def p0_34 : AtlasEntry := (23, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,21),(11,22),(15,14)], x0 ++ [(8,16),(9,18),(10,11),(10,14),(11,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_34 : verifyLeaf 28 10 p0_34 [0x1e2d0e5207294345a1d240d295406d02fd016e80bfa05e251282fd03be81f6a0fe80b7405e25128498358c1af60d7cc6b6635e251264aa03238691c3c5a1c130e12868b430905a4923878b438261c250d1686120b4939014446090d04878a634531d44e37128a8ba351f09c5c2d128a6aa3e138b85a2514d,0x51284f505da82dd417e80b74059a82f1289427a1aed0d6e86be6359a1ad98d78944992a80720304868243c531a298ea271b89454582434121e298d14c75138dc4a28ac241a120f06068303c5a1ca40d168694d181a8c0d2b0791c348e1cb40cc0277d43363121b40bf405ba02fe8178944a0a96878303418,0x1ea0bb505ba82fd016e80b3505e2] = true := by decide +kernel
def p0_35 : AtlasEntry := (23, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,21),(11,22),(15,19),(19,14)], x0 ++ [(8,16),(9,18),(10,11),(10,14),(11,14),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_35 : verifyLeaf 28 7 p0_35 [0x4a313d19368d34c78da39a41e128d1b47f128a302906294327a1a6d0f1e8734c34181a3d0da41694a221d407c0433501b010cd007e8036d01e0502d27011fa08fa04660236811dd00f6806e8237a01b29d027cc13ea099a04da826cc13c8b09d417c80b3505b202fc2e144aab1b473483c251a368fe25151,0x1] = true := by decide +kernel
def p0_36 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,21),(11,22),(15,19),(19,23),(17,14)], x0 ++ [(8,16),(9,18),(10,11),(10,14),(11,14),(15,14),(19,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_36 : verifyLeaf 28 8 p0_36 [0x136a60d0d06878b0396a1c240c481e8b034260d0d06878b0396a1c240c480e8b035a83af3680bb4306068303c5c1cb40e1306241345c1ad44da5834341a1e2c0e5a8709034581a092e87ea0b7505e4c0f06872cc33405d640d06869448c1eac0f941757436505aa9880f8f46a2716894545d1a89c5a25151,0xc181a0c0f17072d0384c18904d1706b5] = true := by decide +kernel
def p0_37 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,21),(11,22),(15,19),(19,23),(17,20)], x0 ++ [(8,16),(9,18),(10,11),(10,14),(11,14),(15,14),(19,14),(17,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_37 : verifyLeaf 28 26 p0_37 [0x3da01dd40ee80751696c0cf68677033ba19d879272b2a36837e81bba0d9a06d54d307c7a35138b44a2a22e818d00f6807e023ba81dd00f6a06e0236d01b50a4069e03c7c1cd80d0606241347c1b6a0d84ba03da09f204ee826c813c8b297417a60be505d982d9416895563c0e6d0683434781b6a2d04e50,0xc81bba0db206f32aada0df206ee836c81bccaab260783439661d640d06869281836a17b40bba85dd02f92c93a6c02f6817700bba05e25126cb1c36a17b40bba85dd02f92c9396d02fd017740b3405e6532b469c36837e81bba0d9a06d55b503da01dd40ee807516a6d02fd017740b3405846caf13659a1b5,0x2ee816680b88846cab4b1a36a07b403ba81dd00ec291656d00eea077403b0a4595b033da19dc0cee866726aa2a60c301a180f260783839209d740d0706cc5d0de986f9437661b650de6555a61be50dd986d9437995564d0f06072e83aea1a0c0d0523061a0d0d079383c181c944eb3068303662e06f6837,0x8d586d40f68077503ba01e46c2cada01dd40ee80791b0b2b6067b433b819dd0cce56546a40d52079983c181e482d060684da19f20cee866c833d89cb906774336419ec4e52546a50d528799c3c1a1e4a2d068694d819f30cee066cc33d89cb986770336619ec4e50546d43f681f750fba07c44226cda05fa,0xd805ed02ee017740bd8e2562b4da85ed02eea17740b3934e0aad481aa40f24178f034cc1a3c0d09b433e419dd0cd9067b139720cee866c833d89cb0a8d4a1aa50f25178f434ce1a3d0d29b033e619dc0cd9867b139730cee066cc33d89caea8da05fa02ee816680b88844d9b40bf405dd02cd0171108d94d,0xa07b403ba81dd00ea2d4d819ed0cee0677433d0c869a746b436a07b403ba81dd00ea2d2d819ed0cee067743390f24e4d546d06fd037741b340daaac60da81ed00eea077403c8a45a9b50bda05dd42ee8178d3a6d42f6817750bba05e150accd9c32d0da81ed00eea077403c8a45a5b50bda05dd42ee81672,0x13c781a4e0ed3068f03662e06f6837c81bba0db206d32aada0df206ee836c81b4caab1e8734c34981da40d1e8692b9836a17b40bba85dd02f92c93a7a02ee816680be8e65326cb1c36a17b40bba85dd02f92c9396c02f6817700bba05e2512b4da85ed02eea17740be4b24e4d386d06fd037741b340daab6,0x360f2e0793839481cc82d2e068303426320f60272943b809a320d852543370f2e8793c394a1cca2d2e8683434a6330fc02729033009a330d75054355062cf01a780e48278f834981db40d1f06cc5d0de986f9437661b650da6555a61be50dd986d9436995563c0e6d069343b6a1a3c0d0583067a0d3d0725,0x416974341a1a4a0a8da85ed02eea17740ba4925a9b00bda05dc02ee81789449b2cd0da85ed02eea17740ba4925a5b40bf405dd02cd017994cad1ad0551360f3607320b9481a4e0d36068f03426320f60672943b819a320d258541370f3687328b94a1a4f0d36868f434a6330fc06729033019a330d057543,0x1e0c0d7516a4074b81a0c0d79b405da18603c581e0e0d7506a4134301a0e0da59703c5a1e0c0d2e0683034149518683c5c1e0c0d6406a5134341a0c0da99743c581e0d0d6416a50f4ba1a0d0d299743c581e0d0d6416a5074ba1a0d0d89b4861a18683c5c1e0c0d6406a5134341a0c0da59743c581e0d0d6,0x5ee82f954ab536017b40bb805dd02f12895935a0aa5c05e6c0f6817e873b6a1dd02cd0e69b03366720f606770334e41ca50d258542e82f3687e073f405db40cc0e6680b4da19b33987e0333019a730e520682baa2ca8c301e2c0f0706ba835209a180d0706d4cb81e2d0f0606a40f4b81a0c0d099703c5a,0x396619060d6416946a01556d03cf01e904f1f069b034f01a3e0db96d43cd81e3c0d36869b034781a0b0a8555a60f3d06a513c781a2e0d3d068f036e5a40f36878f434581a6d0d1e8692da8baaaea8da85ed02eea17740ba4925a9e80bba059a02f63994c9b2cd0da85ed02eea17740ba4925a5b017da0bdc,0x10884d2014c16ba03da05f202ee816c80bc49d3280d28ba945e4a2e84c2034c16a60b9305ed02ee816260bc49b2c80dc09ae04e7027e0131c09b804f32bc920106872cc3c0e1e060c2516b20b40c1a51c80e0c1b060e8307870] = true := by decide +kernel
def p0_38 : AtlasEntry := (24, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,21),(11,22),(15,19),(19,23)], x0 ++ [(8,16),(9,18),(10,11),(10,14),(11,14),(15,14),(19,14),(17,14),(17,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_38 : verifyLeaf 28 23 p0_38 [0xda90903c1a1e3c0e7a8683431207a3c0d090903c1a1e3c0e7a8683431203a3c0dea0ebcda02ed084c1e0c0f1f073d0341818904d1f06f513694240f06878f039ea1a0d0d1e06824f41c240f06878f039ea1a0d0fc0268f035e6460f5e07ca0b48c1b282d54c403941f1e8d44e2d128a8be3d1a89c5a25145,0x341e4d0d26874903c181c350e35168303426986f9437661b650de6532aa9183d436ea1bb50df206cd436c81bccab2060f50dba86ed437e81b350d9a06d59e8337419da0cf68666833ba19d879274b2a3d436ea1bb50dfa06cd436681b5534c1f1e8d44e2d128a8a13078303c7c1cf40d0606241347c1bd44,0xa5a0d160684c2a3d066e833b419f30ccd066cc33d89d2ea87031d818f68066063ba01e46c2dcf419ba0ced067b4333419dd0cce56546660d33076903c181e482d0d068303424951e8337419da0cf986668336619ec4e90543818ec0c7b4033031dd00ec2916e7a0cdd0676833da199a0cee866726aa2a604,0x17740b3a64e1818340c1aa40f0b872b43a905a170d098383a02ed017b40b3405dd02f12b13658e1818340c1cad0f0386a903a905a070d092383a02ed017b40b3405dd02f12b15a34e0aac905da40f33078f034cc1a7a0d1e0684d2a2d207920bccc1e1c0d33068e834381a132a8ccc1a660f24178b03b481,0x5a1c0d09a61be50dd986d9437994caab2604b41e4d0d26878b0396a1d240eb5168b03426986f9437661b650de6532aac183d436ea1bb50df206cd436c81b4cab2e60f50dba86ed437e81b350d9a06d59e8337419da0cf68666833ba19c8792746aa3d436ea1bb50dfa06cd436681b5558c1b40bba059d368,0xcc13c89d2482fe8137409da04f982668136609e44e90384151e8137409da04f68266813ba099d3d026e813b409ed04cd0277413ca9d2c70f405ba02ed017b40b3405dd02d58d383550624f41d240f26878f039ea1a4d0ef5168f03426986f9437661b650de6532aad1811d074903c9a1e1c0e3a8693439d4,0xd2d068b03426151e8137409da04f982668136609e44e92417f409ba04ed027cc133409b304f2274b9c2ea8f505ba82ed417e80b35059a02cd9e8137409da04f68266813ba099d2c68f409ba04ed027b4133409dd04f2a7471a2ca8c341e2d0d16872903c181a1a0d06068492a3d026e813b409f304cd026,0x1598e839481e2d0f0e068b434741a1c0d0995465a0f16868b43c581ca4] = true := by decide +kernel
def p0_39 : AtlasEntry := (23, e0 ++ [(5,9),(7,10),(7,11),(10,12),(11,13),(12,14),(8,15),(15,16),(9,17),(17,18),(8,19),(9,20),(10,21),(11,22)], x0 ++ [(8,16),(9,18),(10,11),(10,14),(11,14),(15,14),(15,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_39 : verifyLeaf 28 27 p0_39 [0x6078f439c81a0c0c4a0e8f437203b33690cb4212078383c781ce60d070625134781b904da50943c181e3d0e7206830347a1a493e069343b405e0c0e7d07f40b3405df50d0606c4af81e470f901691c36405aa9890a22304878e634121a398de351f894544e4c746a3e138b85a2514d746a3e138b85a2513d,0x894535ea0bb505ba82f90166a0b6405e2512acf505da82dd417c80b3505b202f1289567a0ced066e833e6199a0cd9867994c9d30a862a304878e634121a398de351f8945458243c731a090d1cc6f1a8fc4a28a8481e0e0f1e07398341c18944d1e06e4136a4250f06078f439c81a0c0c4a1e8f434a4250f0,0xed40dc046da036e7304d98274c13e4099304d902791697202d9017480be5059202d9416895539414447a82dd417e80b7405da02cd0178944a53d416ea0bf405ba02ed016680bc4a2529cc6b6635d31af90d64c6b6435e251264aa41c90f8bc6e3d1a89c5a251513c6e3d1a89c5a251513911d1a8f84e2e16,0x4c1c81b640dd206f9436481b650de65592302130f26069303a4a1e0d0e1207120b41a1a536837c81bba0db206f32995540c1b41bf40dba06ed037741b340dab36067ec337619db0cee0666c33b0f24e96546d06fd036e81bb40ddd06cd036aa6983e2f1b8f46a2716894545e8237411da08fc04775033411,0xc34661a1d0d298546670d3387928bc5a1da50d29868b434a5d51e8637431da18eea066863c8d85b9b033f619bb0ced867703336199caca8e619b30ce9867c8332619b20cf627492a3338699c3b4a1e0d0f251684c341a1a520a8f431ba18ed0c775033431d8522dcd819fb0cdd8676c33b8199b0cce4d545,0xa6d42eea1674c1c3038681c354a1e160e5607528b42c1a52e70f605bb02ed817700b3605e25626cb1c3038681c39581e060d5287528b40c1a52070f605bb02ed817700b3605e2562b469c155cc336619d30cf90664c336419ec4e9a5464a2ed28799c3c7a1a670d39868f434a65516943c945e670f0e8699,0x2995564c08cc3a4a1e4c0f0e8719034981cc82d0e8694da0df206ee836c81bcca65558302530f26069303c5a1ca40e9287520b45a1a536837c81bba0db206f3299555cc1b41bf40dba06ed037741b340dab36067ec337619db0cee0666c3390f24e8d546d06fd036e81bb40ddd06cd036aab1836a17750b3,0x68684c341a1a5346079343c181a0c0e5d06603351819b209082a36027ec137609db04ee0266c133a6c04fd826ec13b609dc04cd827953a58e1b00bf605bb02ed817700b3605ab1a706aa0c5c81b640dd206f9436481b650da6559a302730e92879303c7a1ce40d2607720b47a1a536837c81bba0db206f3,0x1a2c0d198687434a615194c3c581a2c0f168729434a61a2d0d297546d02fd016e80bb405dd02cd0166cd809fb04dd8276c13b8099b04ce96346c04fd826ec13b609dc04cd827953a38d16547304d98274c13e4099304d9027913a4945f9826cc13a609f204c9826c813c89d247092a309878b034581ca50f,0x3e2f1b8f46a2716894549c80b6405d202f9416480b6505e2512ace405b202e9017ca0b2405b282f128956730cd98674c33e419930cd9067994c9d36a862a1ca0f8bc6e3d1a89c5a251517c5e371e8d44e2d128a29599cc394a1e2c0f1e868b034e61a3d0d299546330e52878b03c3a] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31,p0_32,p0_33,p0_34,p0_35,p0_36,p0_37,p0_38,p0_39]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 26 r0 [0xf3901e170b4782c13d4d24503ce34c2ca2481c61440c20400b4cf1349140f38d30b289207185103081001ce3c785c3a15098a48a079c69859449038c2881840800669824488100e2c168947c2e1d0a29a229789c782c198929a251e0b07027a70987a2d1d090b838131607425ac0e84a5a1d88eb623a15,0xce34c2ca2481c61440c2040234d2165544d24503ce34c2ca2481c61440c20401f3921f1b8b47c2e1455544d24503ce34c2ca2481c61440c20401b4d11551349140f38d30b289207185103081005ce44795cad5e2b150544d24503ce34c2ca2481c61440c2040134d0144d24503ce34c2ca2481c61440c204,0x8d30b28920718510308100dce285544d24503ce34c2ca2481c61440c2040332ca1e53ab95aa55e2b150544d24503ce34c2ca2481c61440c20402f3901e138b85a251e0b04f5349140f38d30b28920718510308100ace3c745a229789c782c12559551349140f38d30b289207185103081009d65544d24503,0xe30a2061020259c889120e2c114b84c3d168e8485759551349140f38d30b289207185103081011d759551349140f38d30b289207185103081010d3445d65544d24503ce34c2ca2481c61440c20403f3911d1a8f84e2e12d59551349140f38d30b28920718510308100ece2c746a3e138b84a5551349140f3,0xe71e3e371e0945825ab2aa2692281e71a61651240e30a20610202d9c58f8dc782516094aaa2692281e71a61651240e30a20610202b9c50aa89a48a079c69859449038c288184080a659438a7562b54abe572a4a89a48a079c69859449038c2881840809e7243827160b44a3e170a2a692281e71a61651240,0x288184080e671e3c3a170a84c544d24503ce34c2ca2481c61440c20406f48c144d24503ce34c2ca2481c61440c20406b40c0b28744c2d114bc4e3c16092aeb2aa2692281e71a61651240e30a206102033aeb2aa2692281e71a61651240e30a206102031a678bacaa89a48a079c69859449038c288184080b,0x16094aeb2aa2692281e71a61651240e30a206102041aeb2aa2692281e71a61651240e30a20610203fa67878f47827160d45a25151747c27170d45a2514d787827170945825a7142aa2692281e71a61651240e30a20610203daaa2692281e71a61651240e30a20610203ba678aa89a48a079c69859449038c,0x8a079c69859449038c2881840812ea222eb2aa2692281e71a61651240e30a2061020499c88e8d47c27170b44a29ab2aa2692281e71a61651240e30a2061020479c9899e2caa89a48a079c69859449038c2881840811671e3c3c138b84a2c12d5544d24503ce34c2ca2481c61440c20408738b1e1e09c5c25,0x2caa89a48a079c69859449038c2881840813ebacaa89a48a079c69859449038c28818408136bacaa89a4] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 9 e0 x0) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_0
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_1
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_2
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_3
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_4
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_5
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_6
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_7
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_8
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_9
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_10
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_11
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_12
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_13
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_14
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_15
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_16
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_17
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_18
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_19
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_20
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_21
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_22
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_23
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_24
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_25
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_26
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_27
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_28
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_29
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_30
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_31
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_32
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_33
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_34
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_35
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_36
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_37
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_38
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_39
end W3Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro V G _ _ hcub hcyc hpat
  by_contra hlt
  have heven : 2 ∣ Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hcub, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hdiv : 2 ∣ Fintype.card V * 3 := ⟨G.edgeFinset.card, hsum⟩
    exact (Nat.Coprime.dvd_mul_right (by decide : Nat.Coprime 2 3)).mp hdiv
  have hn28 : Fintype.card V ≤ 28 := by
    rcases heven with ⟨m, hm⟩
    omega
  have hno := W3TriGlue.ring_of_walk_no4816 hcyc
  let ctx : W3TriFast.Context G := ⟨hcub, hno⟩
  exact W3Cert.ref0 ctx hn28 hpat
