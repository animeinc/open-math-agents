import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-! Proof of Erdos64.erdos_64.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2:
    Every finite cubic graph containing a 7-cycle and avoiding C3, C4, C5, C6, C8, C16
    has at least 38 vertices. Verified via chunked bitmask search certificates.
    Credit: @animeinc -/


/- Fast bitmask-based bounded-search certificate verifier for cubic graphs
avoiding 3-, 4-, 8-, and 16-cycles. -/

namespace W3Fast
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
      let bits' := bits + 240
      if nbits ≤ bits' then
        let mask := (1 <<< nbits) - 1
        some (buf' &&& mask, ws', buf' >>> nbits, bits' - nbits)
      else none

def witNb (kind : Nat) : Nat :=
  if kind == 0 then 4 else if kind == 1 then 5 else if kind == 2 then 7 else 15

def witSt (kind : Nat) : Nat :=
  if kind == 0 then 3 else if kind == 1 then 4 else if kind == 2 then 6 else 14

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
          match readBits 2 ws1 buf1 bits1 with
          | none => none
          | some (kind, ws2, buf2, bits2) =>
            match readBits (witNb kind) ws2 buf2 bits2 with
            | none => none
            | some (code, ws3, buf3, bits3) =>
              match followPath E n0 n1 n2 k u (witSt kind) code with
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
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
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
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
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
  forbiddenRing : ∀ l : List V, l.length ∈ [3, 4, 5, 6, 8, 16] → l.Nodup → l.IsChain G.Adj →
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
    (hu : u < k) (hlen_ok : steps + 2 ∈ [3, 4, 5, 6, 8, 16])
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
    have hring_len : (ring.map f).length ∈ [3, 4, 5, 6, 8, 16] := by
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
        cases h2 : readBits 2 ws1 buf1 bits1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨kind, ws2, buf2, bits2⟩
          rw [h2] at h; dsimp only at h
          cases h3 : readBits (witNb kind) ws2 buf2 bits2 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rcases p3 with ⟨code, ws3, buf3, bits3⟩
            rw [h3] at h; dsimp only at h
            cases h4 : followPath E n0 n1 n2 k u (witSt kind) code with
            | none => rw [h4] at h; cases h
            | some tgt =>
              rw [h4] at h; dsimp only at h
              have hlen_ok : witSt kind + 2 ∈ [3, 4, 5, 6, 8, 16] := by
                unfold witSt; split <;> (try split) <;> (try split) <;> decide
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
    let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
    hasBit blocked v = true → ¬ G.Adj (f u) (f v) := by
  classical
  intro ru rn2 rn3 blocked hb adj
  have hk := r.hk
  simp only [blocked, hasBit_lor, Bool.or_eq_true] at hb
  rcases hb with (((((hself | hx) | hd3) | h2) | h3) | hex)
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
  · rcases orNeighborsSkip_sound E ru u k 0 v (by omega) h2 with h0 | ⟨w, hw, hwu, hruw, hwv⟩
    · rw [hasBit_zero] at h0; cases h0
    · rw [hasBit_row (by omega)] at hruw
      have hne_uv : u ≠ v := fun e => G.irrefl (e ▸ adj)
      have hne_wv : w ≠ v := fun e => G.irrefl (e ▸ r.edge hw hv hwv)
      have hnd : ([u, w, v].map f).Nodup := by
        apply List.Nodup.map_on (fun i hi j hj eq => ?_)
        · simp [hwu.symm, hne_uv, hne_wv]
        · have hi' : i < k := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> assumption
          have hj' : j < k := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl <;> assumption
          exact r.inj hi' hj' eq
      apply ctx.forbiddenRing ([u, w, v].map f) (by simp) hnd
      · simp [r.edge hu hw hruw, r.edge hw hv hwv]
      · intro _; simpa using adj.symm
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
    let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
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
      let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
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
    let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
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
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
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
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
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
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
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
                let blocked := (1 <<< u) ||| row X u ||| d3 ||| rn2 ||| rn3 ||| extra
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


/- ### Chunked C7 certificate for N = 36 -/
def initSevenEdges : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)]
theorem initSeven_ok : buildInit 7 initSevenEdges [] = some (0x21000000000000005000000000000000280000000000000014000000000000000a00000000000000050000000000000042, 0, 0x7f, 0x7f, 0x0, 0x5103081001, 0x185103086, 0x0) := rfl
def pat7_0 : AtlasEntry := (29, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,24),(10,28),(24,20)], [])
theorem init7_0 : buildInit pat7_0.1 pat7_0.2.1 pat7_0.2.2 = some (0x4000000000000800000000000000080000000000000004000000000000000500400000000000c0001000000000003000100000000000000100000000000010010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x0, 0x1fffffff, 0x1d01fff, 0x1c01fff, 0xa5d759620830c2cb2491c7185103081005103081001, 0xa698018000000000014498416380185103086, 0x146d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_0 : List Nat := [0x7c6c78686e2e1585a170541605b3e363c3437161a86e0a82e5a5e1a1e151,0x1357082ec20be094e8253f2acad4b92a4b85b5a3454bc2b0b42e0a82c0b6,0x7e221d88879021f85617054158f0d0d54c20bc4bc2b0b82a0b478687878b,0x92fd213b484f9213a484f5113b044f4113cca8f82a0ba6a6c6ccc415e442,0xe8253f2acad4b92a4a82e1696cd112f0ac2e0a82d1e1a1e1e2c4d5824ba0,0xa991b333057b109f98876621ec087e1585c1505e3c343557082ec20be094,0x7878b1356192e864bf48ced233e48ce9233d44cec133d04cf72a3a0b82e9,0xe8aa2f9b9bb31545785617054164f8d8f0d0d54e5444bc2b0b82a0b47868,0x50593e363c343557086ec21bd044fc213b084f8213a084f8813a204f2083,0xcfc233b08cf8233a08cf8833a20cf6083e8aa2f9b9bb1ea8c5515e1585c1,0x52e4a92e5a5f1b19d1cc8c5515e1585c150593e363c343557186ec61bd04,0x9f48275209f15456a5c9525e3633a3d919207a481fd053b414fa413a904f,0x28f80a3a028fc603e180e8603c880f92a4aa2f1b19d44c84125fa0a7682,0x1cab2b8aa2b82a0ba6a7c70a1663]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_0 : (verifyStream 36 17 29 0x4000000000000800000000000000080000000000000004000000000000000500400000000000c0001000000000003000100000000000000100000000000010010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x0 0x1fffffff 0x1d01fff 0x1c01fff 0xa5d759620830c2cb2491c7185103081005103081001 0xa698018000000000014498416380185103086 0x146d90000000000000154dc4573cd30b289207 cert36_0 0 0).isSome = true := by decide +kernel
def pat7_1 : AtlasEntry := (29, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,24),(10,28),(24,21)], [(24,20)])
theorem init7_1 : buildInit pat7_1.1 pat7_1.2.1 pat7_1.2.2 = some (0x4000000000000800000000000000080000000000000004000000000000000600400000000000c0001000000000003000100000000000100100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffffff, 0x1e01fff, 0x1c01fff, 0xa5d759620830c2cb2491c7185103081005103081001, 0xa698600000000000014498416380185103086, 0x156d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_1 : List Nat := [0x7c6c78686e2e1585a170541605b3e363c3437161a86e0a82e5a5e1a1e155,0x1357082ec20be094e8253f2acad4b92a4b85b5a3474bc2b0b42e0a82c0b6,0x7e221d88879021f85617054158f0d0d44c60bccbc2b0b82a0bc78686878b,0x92fd613b584f9613a584f5113f044e4113cca8f82a0ba6a6c6ccc415e442,0xe8253f2acad4b92a4a82e1696cd132f0ac2e0a82f1e1a1a1e2c4d5824ba0,0xa991b333057b109f98876621ec087e1585c1505e3c343517082ec20be094,0x6878b1356192e864bf58ced633e58ce9633d44cfc133904cf72a3a0b82e9,0xe8aa2f9b9bb31545785617054164f8d8f0d0d44e504cbc2b0b82a0bc7868,0x50593e363c343517086ec21bd044fc213b084f8213a084f8813a204f2083,0xcfc233b08cf8233a08cf8833a20cf6083e8aa2f9b9bb1ea0c5515e1585c1,0xd2e4a92e5a5f1b19d1cc8c5515e1585c150593e363c343517186ec61bd04,0x9f48275209f15457a5c9525e3633a3d919607a581fd0d3b434fa413a904f,0x28f80a3a028f2603f080f8203a080f92a4aa2f1b19d44c84125fa1a7686,0x1cab2b8aa2b82a0ba6a7c70a1663]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_1 : (verifyStream 36 17 29 0x4000000000000800000000000000080000000000000004000000000000000600400000000000c0001000000000003000100000000000100100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffffff 0x1e01fff 0x1c01fff 0xa5d759620830c2cb2491c7185103081005103081001 0xa698600000000000014498416380185103086 0x156d90000000000000154dc4573cd30b289207 cert36_1 0 0).isSome = true := by decide +kernel
def pat7_2 : AtlasEntry := (30, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,24),(10,28),(24,29),(28,20)], [(24,20),(24,21)])
theorem init7_2 : buildInit pat7_2.1 pat7_2.2.1 pat7_2.2.2 = some (0x100000000000000001004000000000000800000000000000080000000000000004000000000000020400400000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x300000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffffff, 0x11d01fff, 0x1c01fff, 0x60a5d759620830c2cb2491c7185103081005103081001, 0x1400000a69801c000000000014498416380185103086, 0x1d6d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_2 : List Nat := [0xa6101f04074101f054175555655c343e2eae1585a170541605e363c34371,0x1ea407c1505c343c2aa728384076101f04074101f054175555655c343e2e,0x129f2087a881fa4076901ea407c1505c343c2aa6129f2087a881fa407690,0xea0c881d2207a901f2137484df1037440dea857c1505cd70d0d89b384a76,0x7ab01f054170d0f0aa985a7d821ea207eb01dac07ab01f054170d0f0aa9,0xdd2177c41dd1077aa15f0541775c343e26ce169d85a7d821ea207eb01dac,0x3ecab2ccb92c4a8292032d4b705417adaeaf0d0f0a8b22074881eac07c85,0x44475111f22074881f6559665c96259346480cf4413e888ea223e440e910,0x5b3464d012033d104fa223a888f9103a440fb2acb32e4b12a0a4067a209f,0x3a440fb2acb32e4b12a0a4067a209f44475111f22074881f6559665c962,0x209f44475111f22074881f6559665c96254649112033d104fa223a888f91,0x12033d104fa223a888f9103a440fb2acb32e4b12a324067a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_2 : (verifyStream 36 14 30 0x100000000000000001004000000000000800000000000000080000000000000004000000000000020400400000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x300000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffffff 0x11d01fff 0x1c01fff 0x60a5d759620830c2cb2491c7185103081005103081001 0x1400000a69801c000000000014498416380185103086 0x1d6d90000000000000154dc4573cd30b289207 cert36_2 0 0).isSome = true := by decide +kernel
def pat7_3 : AtlasEntry := (31, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,24),(10,28),(24,29),(28,30),(28,21)], [(24,20),(24,21),(28,20)])
theorem init7_3 : buildInit pat7_3.1 pat7_3.2.1 pat7_3.2.2 = some (0x10000000000000000100000000000000402004000000000000800000000000000080000000000000004000000000000020400400000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x1000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000001000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffffff, 0x11e01fff, 0x11c01fff, 0x1c60a5d759620830c2cb2491c7185103081005103081001, 0x1e00000a698700000000000014498416380185103086, 0x1500001d6d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_3 : List Nat := [0x3a180f82a0baaaab2ae1a1b1753180f8603a180f82a0baaaab2ae1a1b175,0xe1513094f9043dc40fd203b480f5203e0a82e1a1e1513951c603b180f860,0x742be0a82e6b8686c4d9c253b094f9043dc40fd203b480f5203e0a82e1a1,0x80ed603d580f82a0b86878544f546c40eb103d480f909ba426f881ba206f,0x70b4ec2d3ec10f7103f580ed603d580f82a0b86878544c2d3ec10f7103f5,0x786878555b103ac40f5603e42ee90bbe20ee883bdd0af82a0bbae1a1f136,0xc067e209f4c475311f26074981f65596654962541490196a5b82a0bd6d75,0x7d956599525895056033f104fa623a988f9303a4c0fb2acb32a4b12c9a32,0xa988f9303a4c0fb2acb32a4b12d9a32680b019f8827d311d4c47c981d260,0x32488b019f8827d311d4c47c981d2607d956599525895056033f104fa623,0xd2607d956599525895196033f104fa623a988f9303a4c0fb2acb32a4b12a,0xb019f8827d311d4c47c981]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_3 : (verifyStream 36 13 31 0x10000000000000000100000000000000402004000000000000800000000000000080000000000000004000000000000020400400000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x1000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000001000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffffff 0x11e01fff 0x11c01fff 0x1c60a5d759620830c2cb2491c7185103081005103081001 0x1e00000a698700000000000014498416380185103086 0x1500001d6d90000000000000154dc4573cd30b289207 cert36_3 0 0).isSome = true := by decide +kernel
def pat7_4 : AtlasEntry := (32, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,24),(10,28),(24,29),(28,30),(28,31),(29,18)], [(24,20),(24,21),(28,20),(28,21)])
theorem init7_4 : buildInit pat7_4.1 pat7_4.2.1 pat7_4.2.2 = some (0x100000000000000010000000000000000104000000000000c00004000000000000800000000000000080000000000000004000000000000020400400000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000002000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x3000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000011000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffff, 0x31c41fff, 0x11c01fff, 0x71c60a5d759620830c2cb2491c7185103081005103081001, 0x49e00000a69800001d000000014498416380185103086, 0x1f00001d6d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_4 : List Nat := [0xd504f92a4ba2c8bc6c7469ad243104f4413f054175555655e358dc350d75,0x5342ccc005d0017e989da627aa09f25497459178d8e8d34800bf4c4ed313,0xc8bc6c7469ada428617c549d1527c009d0027aa01f28074a01f1545725d3,0x17eb89dae27aa09f25497459178d8e8d34800bf5c4ed713d504f92a4ba2,0xa4a8e17c559d1567c019d0067aa01f28074a01f1545765d353c2ccc005d0,0x891d2247c101d0407d9665a97254962541790196a5b92a4b22f5b5f1b1d1,0x6a5c9525895052413e448e9123e080e8203ecb32d4b92a4b12c9a324827c,0x3e080e8203ecb32d4b92a4b12d9a33e809209f22474891f04074101f6599,0x12a33c889209f22474891f04074101f65996a5c9525895052413e448e912,0x4074101f65996a5c9525895192413e448e9123e080e8203ecb32d4b92a4b,0x9209f22474891f0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_4 : (verifyStream 36 12 32 0x100000000000000010000000000000000104000000000000c00004000000000000800000000000000080000000000000004000000000000020400400000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000002000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x3000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000011000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffffff 0x31c41fff 0x11c01fff 0x71c60a5d759620830c2cb2491c7185103081005103081001 0x49e00000a69800001d000000014498416380185103086 0x1f00001d6d90000000000000154dc4573cd30b289207 cert36_4 0 0).isSome = true := by decide +kernel
def pat7_5 : AtlasEntry := (32, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,24),(10,28),(24,29),(28,30),(28,31)], [(24,20),(24,21),(28,20),(28,21),(29,18)])
theorem init7_5 : buildInit pat7_5.1 pat7_5.2.1 pat7_5.2.2 = some (0x100000000000000010000000000000000100000000000000c00004000000000000800000000000000080000000000000004000000000000020400400000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x4000000000000003000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000011000000000000001100000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffff, 0x11c01fff, 0x11c01fff, 0x71c60a5d759620830c2cb2491c7185103081005103081001, 0x1e00000a698000000000000014498416380185103086, 0x1f00001d6d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_5 : List Nat := [0x313dd04f92a4aa2c8bc6c74692d2626e8e1585c1505d55559570d0f8b175,0x5d35342ccc005d0017e989da627ba09f25495459178d8e8d24800bf4c4ed,0xaa2c8bc6c74692da628617c549d1527c009d0027ba01f68075a01f154572,0x5d0017eb89dae27ba09f25495459178d8e8d24800bf5c4ed713dd04f92a4,0x1d1a6a8e17c559d1567c019d0067ba01f68075a01f1545765d353c2ccc00,0x27c991d2647c301d0c0759665e97254962541790196a5b92a4b22f5b5f1b,0x5997a5c9525895056413e4c8e9323e180e8603acb32f4b92a4b12c9a32c8,0x9323e180e8603acb32f4b92a4b12d9a33e80b209f26474991f0c074301d6,0xa4b12a33c88b209f26474991f0c074301d65997a5c9525895056413e4c8e,0x1f0c074301d65997a5c9525895196413e4c8e9323e180e8603acb32f4b92,0xcb4bc343c2878b13564d1c2b0b82a0baaaab2ae1a1f162eab209f2647499,0x54978d8e0928872acaf5ad6e5a96e9a9e5a5f5b5f162cae1585c1505eb6b,0x513e4a92f1b1c12710e301d8c07c401fa1a76869f04a74129f0a274289f2,0x76301f2549545e3634a8221c603b180f9803f474ed1d3e094e8253e144e8,0x8b13568d1aaaabd2b4b92a4b8687c6c7146851f21474851e6047c301f8c0,0x3e818ea063c818f2423e4a92e0a82c9a31c80d354de1585c1505c343c287,0x467c889d2227d031d40c79031e4847c9525c150541608ce8233e444e911,0x5b346118e8463e888ea223e440e9103e200e8803e8aa2d0b82a0b1cc119d,0x3a838f20e3c908f92a4b82a0b268c72034d53785617054170d0f0a1e2c4d,0x22274889f41c75071e41c79211f2549705415058633a18cf9113a444fa0e,0x8c63a318fa223a888f9103a440f8803a200fa2a8b42e0a82c730c674319f,0x474ad2f5ad6d5b96a5bc6c79697d6d702e1585c1505c343c2878b13580d1,0xe142cca8a1f84876121e4087e281ec4074201f88076201f054170d0d48e6,0x2b0b82a0b8687850f1626ac151d0547e211d8847d441d5107c5515c16cf8,0xcc03b300f82a0b8686a47323a5697ad6b6adcb52de363cb4beb6b8584d1c,0x23ea60ea983e2a8aa0be6c70a16654d0fc243b090f6043b140fe203a300f,0x9bc6b1b86a1bc58b31cc8e1585c1505c343c2878b13561a8e86a3f308ecc,0x413f95657054174d5378d6370d4378b1663d918827a209fcab2b82a0ba6a,0x54174d4f8b1c2859986a1bc2b0b82a0bd6d79697c6c78686a4a323104f4,0x39565715457]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_5 : (verifyStream 36 16 32 0x100000000000000010000000000000000100000000000000c00004000000000000800000000000000080000000000000004000000000000020400400000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001100000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x4000000000000003000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000011000000000000001100000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffffff 0x11c01fff 0x11c01fff 0x71c60a5d759620830c2cb2491c7185103081005103081001 0x1e00000a698000000000000014498416380185103086 0x1f00001d6d90000000000000154dc4573cd30b289207 cert36_5 0 0).isSome = true := by decide +kernel
def pat7_6 : AtlasEntry := (29, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,25),(10,28),(25,20)], [(10,24)])
theorem init7_6 : buildInit pat7_6.1 pat7_6.2.1 pat7_6.2.2 = some (0x4000000000000800000000000000080000000000000005004000000000000400000000000000c0001000000000003000100000000000000100000000000020010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffffff, 0x2d01fff, 0x2c01fff, 0xa5d759620830c2cb2491c7185103081005103081001, 0x280698019000000000014499416380185103086, 0x5006d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_6 : List Nat := [0x7c6c78686e2e15852170541605b3e363c3437161a86e0a82e5a5e1a1e151,0x1357082ec20be09ce8273f2acadcbb2aca85b5a3454bc2b0a42e0a82c0b6,0x7e221d88879021f85617054158f0d0d54c20bc4bc2b0b82a0b478687878b,0x92fd213b484f9213a484f5113b044f4113cca8f82a0ba6a6c6c44415e442,0xe8273f2acadcbb2aca82a1696cd112f0ac2e0a82d1e1a1e1e2c4d5824ba0,0xa991b113057b109f98876621ec087e1585c1505e3c343557082ec20be09c,0x7878b1356192e864bf48ced233e48ce9233d44cec133d04cf72a3a0b82e9,0xe8aa2f9b9bb31545785617054164f8d8f0d0d54e5444bc2b0b82a0b47868,0x50593e363c343557086ec21b9044fca13b284f8a13a284f8813a204f2083,0xcfca33b28cf8a33a28cf8833a20cf6083e8aa2f9b9bb1ea8c5515e1585c1,0x52e4a92e5a5f1b19d1cc0c5515e1585c150593e363c343557186ec61b904,0x9f68275a09f15456a5c9525e3633a3d819207a481fd053b414fb413ad04f,0x8f8023a008fc603e180e8603c880f92a4a22f1b19d44c04125fa0a7682,0x1cab2b8aa2b82a0ba6a7c70a1623]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_6 : (verifyStream 36 17 29 0x4000000000000800000000000000080000000000000005004000000000000400000000000000c0001000000000003000100000000000000100000000000020010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffffff 0x2d01fff 0x2c01fff 0xa5d759620830c2cb2491c7185103081005103081001 0x280698019000000000014499416380185103086 0x5006d90000000000000154dc4573cd30b289207 cert36_6 0 0).isSome = true := by decide +kernel
def pat7_7 : AtlasEntry := (29, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,25),(10,28),(25,21)], [(10,24),(25,20)])
theorem init7_7 : buildInit pat7_7.1 pat7_7.2.1 pat7_7.2.2 = some (0x4000000000000800000000000000080000000000000006004000000000000400000000000000c0001000000000003000100000000000200100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x1000000000000000000400000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffffff, 0x2e01fff, 0x2c01fff, 0xa5d759620830c2cb2491c7185103081005103081001, 0x280698640000000000014499416380185103086, 0x5406d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_7 : List Nat := [0x7c6c78686e2e15852170541605b3e363c3437161a86e0a82e5a5e1a1e155,0x1357082ec20be09ce8273f2acadcbb2aca85b5a3474bc2b0a42e0a82c0b6,0x7e221d88879021f85617054158f0d0d44c60bccbc2b0b82a0bc78686878b,0x92fd613b584f9613a584f5113f044e4113cca8f82a0ba6a6c6c44415e442,0xe8273f2acadcbb2aca82a1696cd132f0ac2e0a82f1e1a1a1e2c4d5824ba0,0xa991b113057b109f98876621ec087e1585c1505e3c343517082ec20be09c,0x6878b1356192e864bf58ced633e58ce9633d44cfc133904cf72a3a0b82e9,0xe8aa2f9b9bb31545785617054164f8d8f0d0d44e504cbc2b0b82a0bc7868,0x50593e363c343517086ec21b9044fca13b284f8a13a284f8813a204f2083,0xcfca33b28cf8a33a28cf8833a20cf6083e8aa2f9b9bb1ea0c5515e1585c1,0xd2e4a92e5a5f1b19d1cc0c5515e1585c150593e363c343517186ec61b904,0x9f68275a09f15457a5c9525e3633a3d819607a581fd0d3b434fb413ad04f,0x8f8023a008f2603f080f8203a080f92a4a22f1b19d44c04125fa1a7686,0x1cab2b8aa2b82a0ba6a7c70a1623]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_7 : (verifyStream 36 17 29 0x4000000000000800000000000000080000000000000006004000000000000400000000000000c0001000000000003000100000000000200100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x1000000000000000000400000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffffff 0x2e01fff 0x2c01fff 0xa5d759620830c2cb2491c7185103081005103081001 0x280698640000000000014499416380185103086 0x5406d90000000000000154dc4573cd30b289207 cert36_7 0 0).isSome = true := by decide +kernel
def pat7_8 : AtlasEntry := (30, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,25),(10,28),(25,29),(28,20)], [(10,24),(25,20),(25,21)])
theorem init7_8 : buildInit pat7_8.1 pat7_8.2.1 pat7_8.2.2 = some (0x200000000000000001004000000000000800000000000000080000000000000204004000000000000400000000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x3000000000000000000400000000000000000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffffff, 0x12d01fff, 0x2c01fff, 0x64a5d759620830c2cb2491c7185103081005103081001, 0x1400028069801c000000000014499416380185103086, 0x7406d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_8 : List Nat := [0xa6101f04074101f054175555655c343e2eae15852170541605e363c34371,0x1ea407c1505c343c2aa728384076101f04074101f054175555655c343e2e,0x129f2087aa81fa4076901ea407c1505c343c2aa6129f2087aa81fa407690,0xea0ca81d2a07a901fa137684df1037440dea957c1505cd70d0d89b384a76,0x7ab01f054170d0f0aa985a7d821eaa07eb01dac07ab01f054170d0f0aa9,0xdda177c41dd1077aa55f0541775c343e26ce169d85a7d821eaa07eb01dac,0x3ecab2ccb92c4a8292032d4b705417adaeaf0d0f0a8b2a074a81eac07e85,0x45475151f22074881f6559665c96259346480cf5413e8a8ea2a3e440e910,0x5b3464d012033d504fa2a3a8a8f9103a440fb2acb32e4b12a0a4067aa09f,0x3a440fb2acb32e4b12a0a4067aa09f45475151f22074881f6559665c962,0xa09f45475151f22074881f6559665c96254649112033d504fa2a3a8a8f91,0x12033d504fa2a3a8a8f9103a440fb2acb32e4b12a324067a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_8 : (verifyStream 36 14 30 0x200000000000000001004000000000000800000000000000080000000000000204004000000000000400000000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x3000000000000000000400000000000000000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffffff 0x12d01fff 0x2c01fff 0x64a5d759620830c2cb2491c7185103081005103081001 0x1400028069801c000000000014499416380185103086 0x7406d90000000000000154dc4573cd30b289207 cert36_8 0 0).isSome = true := by decide +kernel
def pat7_9 : AtlasEntry := (31, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,25),(10,28),(25,29),(28,30),(28,21)], [(10,24),(25,20),(25,21),(28,20)])
theorem init7_9 : buildInit pat7_9.1 pat7_9.2.1 pat7_9.2.2 = some (0x10000000000000000200000000000000402004000000000000800000000000000080000000000000204004000000000000400000000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x1000000000000000000000000000000000000000000000003000000000000000000400000000000000000000000000000000000000000002000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffffff, 0x12e01fff, 0x12c01fff, 0x1c64a5d759620830c2cb2491c7185103081005103081001, 0x1e000280698700000000000014499416380185103086, 0x150007406d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_9 : List Nat := [0x3a180f82a0baaaab2ae1a1b1753180f8603a180f82a0baaaab2ae1a1b175,0xe1513094f9043dd40fd203b480f5203e0a82e1a1e1513951c603b180f860,0x74abe0a82e6b8686c4d9c253b094f9043dd40fd203b480f5203e0a82e1a1,0x80ed603d580f82a0b86878544f546d40eb503d480fd09bb426f881ba206f,0x70b4ec2d3ec10f7503f580ed603d580f82a0b86878544c2d3ec10f7503f5,0x786878555b503ad40f5603f42eed0bbe20ee883bdd2af82a0bbae1a1f136,0xc067ea09f4d475351f26074981f65596654962541490196a5b82a0bd6d75,0x7d956599525895056033f504fa6a3a9a8f9303a4c0fb2acb32a4b12c9a32,0xa9a8f9303a4c0fb2acb32a4b12d9a32680b019fa827d351d4d47c981d260,0x32488b019fa827d351d4d47c981d2607d956599525895056033f504fa6a3,0xd2607d956599525895196033f504fa6a3a9a8f9303a4c0fb2acb32a4b12a,0xb019fa827d351d4d47c981]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_9 : (verifyStream 36 13 31 0x10000000000000000200000000000000402004000000000000800000000000000080000000000000204004000000000000400000000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x1000000000000000000000000000000000000000000000003000000000000000000400000000000000000000000000000000000000000002000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffffff 0x12e01fff 0x12c01fff 0x1c64a5d759620830c2cb2491c7185103081005103081001 0x1e000280698700000000000014499416380185103086 0x150007406d90000000000000154dc4573cd30b289207 cert36_9 0 0).isSome = true := by decide +kernel
def pat7_10 : AtlasEntry := (32, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,25),(10,28),(25,29),(28,30),(28,31),(29,18)], [(10,24),(25,20),(25,21),(28,20),(28,21)])
theorem init7_10 : buildInit pat7_10.1 pat7_10.2.1 pat7_10.2.2 = some (0x100000000000000010000000000000000204000000000000c00004000000000000800000000000000080000000000000204004000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000002000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x3000000000000000000000000000000000000000000000003000000000000000000400000000000000000000000000000000000000000012000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffff, 0x32c41fff, 0x12c01fff, 0x71c64a5d759620830c2cb2491c7185103081005103081001, 0x49e00028069800001d000000014499416380185103086, 0x1f0007406d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_10 : List Nat := [0xd504f92a4ba2c8bc6c7469ad243104f4413f054175555655e358dc350d75,0x5342c4c005d0017e989da627aa09f25497459178d8e8d34800bf4c4ed313,0xc8bc6c7469ada428617c549d1527c009d0027aa01f28074a01f1545725d3,0x17eb89dae27aa09f25497459178d8e8d34800bf5c4ed713d504f92a4ba2,0xa4a8e17c559d1567c019d0067aa01f28074a01f1545765d353c2c4c005d0,0x8d1d2347c101d0407d9665a97254962541790196a5b92a4b22f5b5f1b1d1,0x6a5c9525895053413e468e91a3e080e8203ecb32d4b92a4b12c9a326827c,0x3e080e8203ecb32d4b92a4b12d9a33e809a09f234748d1f04074101f6599,0x12a33c889a09f234748d1f04074101f65996a5c9525895053413e468e91a,0x4074101f65996a5c9525895193413e468e91a3e080e8203ecb32d4b92a4b,0x9a09f234748d1f0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_10 : (verifyStream 36 12 32 0x100000000000000010000000000000000204000000000000c00004000000000000800000000000000080000000000000204004000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000002000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x3000000000000000000000000000000000000000000000003000000000000000000400000000000000000000000000000000000000000012000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffffff 0x32c41fff 0x12c01fff 0x71c64a5d759620830c2cb2491c7185103081005103081001 0x49e00028069800001d000000014499416380185103086 0x1f0007406d90000000000000154dc4573cd30b289207 cert36_10 0 0).isSome = true := by decide +kernel
def pat7_11 : AtlasEntry := (32, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,25),(10,28),(25,29),(28,30),(28,31)], [(10,24),(25,20),(25,21),(28,20),(28,21),(29,18)])
theorem init7_11 : buildInit pat7_11.1 pat7_11.2.1 pat7_11.2.2 = some (0x100000000000000010000000000000000200000000000000c00004000000000000800000000000000080000000000000204004000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x4000000000000003000000000000000000000000000000000000000000000003000000000000000000400000000000000000000000000000000000000000012000000000000001200000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffff, 0x12c01fff, 0x12c01fff, 0x71c64a5d759620830c2cb2491c7185103081005103081001, 0x1e000280698000000000000014499416380185103086, 0x1f0007406d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_11 : List Nat := [0x313dd04f92a4aa2c8bc6c74692d2626e8e1585c1505d55559570d0f8b175,0x5d35342c4c005d0017e989da627ba09f25495459178d8e8d24800bf4c4ed,0xaa2c8bc6c74692da628617c549d1527c009d0027ba01f68075a01f154572,0x5d0017eb89dae27ba09f25495459178d8e8d24800bf5c4ed713dd04f92a4,0x1d1a6a8e17c559d1567c019d0067ba01f68075a01f1545765d353c2c4c00,0x27c9d1d2747c301d0c0759665e97254962541790196a5b92a4b22f5b5f1b,0x5997a5c9525895057413e4e8e93a3e180e8603acb32f4b92a4b12c9a32e8,0x93a3e180e8603acb32f4b92a4b12d9a33e80ba09f274749d1f0c074301d6,0xa4b12a33c88ba09f274749d1f0c074301d65997a5c9525895057413e4e8e,0x1f0c074301d65997a5c9525895197413e4e8e93a3e180e8603acb32f4b92,0xcb4bc343c2878b13560d1c2b0b82a0baaaab2ae1a1f162eaba09f274749d,0x54978d8e0928872acaf5ad6e5a96e9a9e5a5f5b5f162c2e1585c1505eb6b,0x113e4a92f1b1c12710e301d8c07c401fa1a76869f04a74129f02274089f2,0x76301f2549545e3634a8221c603b180f9803f474ed1d3e094e8253e044e8,0x8b13568d1aaaabd2b4b92a4b8687c6c7146851f21474851e6047c301f8c0,0x3e818ea063c818f24a3e4a92e0a82c9a31c80f35cde1585c1505c343c287,0x467d889d6227d031d40c79031e4947c9525c150541608ce8233ec44eb11,0x5b346118e8463f888ee223ec40eb103e200e8803e8aa290b82a0b1cc119d,0x3a838f20e3c928f92a4b82a0b268c7203cd73785617054170d0f0a1e2c4d,0x62275889f41c75071e41c79251f2549705415058633a18cfb113ac44fa0e,0x8c63a318fe223b888fb103ac40f8803a200fa2a8a42e0a82c730c674319f,0x74ad2f5ad695b96a5bc6c79697d6d702e1585c1505c343c2878b13580d1,0xe142c428a1f84876121e4087e081ec4074201f88076201f054170d0d48e6,0x2b0b82a0b8687850f1626ac151d0547e211d8847d441d5107c5515c16cf8,0xcc03b300f82a0b8686a47303a5697ad6b4adcb52de363cb4beb6b8584d1c,0x23ea60ea983e2a8aa0be6c70a16214d0fc243b090f6043b040fe203a300f,0x9bc6b1b86a1bc58b11cc0e1585c1505c343c2878b13561a8e86a3f308ecc,0x413f95657054174d5378d6370d4378b1623d81a827aa09fcab2b82a0ba6a,0x54174d4f8b1c2858986a1bc2b0b82a0bd6d79697c6c78686a4a303504f5,0x39565715457]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_11 : (verifyStream 36 16 32 0x100000000000000010000000000000000200000000000000c00004000000000000800000000000000080000000000000204004000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001200000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x4000000000000003000000000000000000000000000000000000000000000003000000000000000000400000000000000000000000000000000000000000012000000000000001200000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffffff 0x12c01fff 0x12c01fff 0x71c64a5d759620830c2cb2491c7185103081005103081001 0x1e000280698000000000000014499416380185103086 0x1f0007406d90000000000000154dc4573cd30b289207 cert36_11 0 0).isSome = true := by decide +kernel
def pat7_12 : AtlasEntry := (29, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,26),(10,28),(26,20)], [(10,24),(10,25)])
theorem init7_12 : buildInit pat7_12.1 pat7_12.2.1 pat7_12.2.2 = some (0x4000000000000800000000000000090040000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000040010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x4000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffffff, 0x4d01fff, 0x4c01fff, 0xa5d759620830c2cb2491c7185103081005103081001, 0xa00069801a00000000001449a416380185103086, 0x140006d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_12 : List Nat := [0x7c6c78686e2e16852170541605b3e363c3437161a86e0a82e5a5e1a1e151,0x1357082ec20be094e8253f2acad4b92a4b859583454bc2d0a42e0a82c0b6,0x7e221d88879021f85617054158f0d0d54c20bc4bc2b0b82a0b478687878b,0x92fd213b484f9213a484f5113b044f4113cca8f82a0ba6a6c6dcc415e442,0xe8253f2acad4b92a4a82e16164d112f0ac2e0a82d1e1a1e1e2c4d5824ba0,0xa991b733057b109f98876621ec087e1585c1505e3c343557082ec20be094,0x7878b1356192e864bf48ced233e48ce9233d44cec133d04cf72a3a0b82e9,0xe8aa2f9b9bb31545785617054164f8d8f0d0d54e5444bc2b0b82a0b47868,0x50593e363c343557086ec21bf044fc613b184f8613a184f8813a204f2083,0xcfc633b18cf8633a18cf8833a20cf6083e8aa2f9b9bb1ea8c5515e1585c1,0x52e4a92e5a5f1b19d1cd8c5515e1585c150593e363c343557186ec61bf04,0x9f58275609f15456a5c9525e3633a3db19207a481fd053b414fac13ab04f,0x38f80e3a038fc603e180e8603c880f92a4ae2f1b19d44d84125fa0a7682,0x1cab2b8aa2b82a0ba6a7c70a16e3]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_12 : (verifyStream 36 17 29 0x4000000000000800000000000000090040000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000040010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x4000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffffff 0x4d01fff 0x4c01fff 0xa5d759620830c2cb2491c7185103081005103081001 0xa00069801a00000000001449a416380185103086 0x140006d90000000000000154dc4573cd30b289207 cert36_12 0 0).isSome = true := by decide +kernel
def pat7_13 : AtlasEntry := (29, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,26),(10,28),(26,21)], [(10,24),(10,25),(26,20)])
theorem init7_13 : buildInit pat7_13.1 pat7_13.2.1 pat7_13.2.2 = some (0x40000000000008000000000000000a0040000000000004000000000000000400000000000000c0001000000000003000100000000000400100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x10000000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffffff, 0x4e01fff, 0x4c01fff, 0xa5d759620830c2cb2491c7185103081005103081001, 0xa00069868000000000001449a416380185103086, 0x150006d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_13 : List Nat := [0x7c6c78686e2e16852170541605b3e363c3437161a86e0a82e5a5e1a1e155,0x1357082ec20be094e8253f2acad4b92a4b859583474bc2d0a42e0a82c0b6,0x7e221d88879021f85617054158f0d0d44c60bccbc2b0b82a0bc78686878b,0x92fd613b584f9613a584f5113f044e4113cca8f82a0ba6a6c6dcc415e442,0xe8253f2acad4b92a4a82e16164d132f0ac2e0a82f1e1a1a1e2c4d5824ba0,0xa991b733057b109f98876621ec087e1585c1505e3c343517082ec20be094,0x6878b1356192e864bf58ced633e58ce9633d44cfc133904cf72a3a0b82e9,0xe8aa2f9b9bb31545785617054164f8d8f0d0d44e504cbc2b0b82a0bc7868,0x50593e363c343517086ec21bf044fc613b184f8613a184f8813a204f2083,0xcfc633b18cf8633a18cf8833a20cf6083e8aa2f9b9bb1ea0c5515e1585c1,0xd2e4a92e5a5f1b19d1cd8c5515e1585c150593e363c343517186ec61bf04,0x9f58275609f15457a5c9525e3633a3db19607a581fd0d3b434fac13ab04f,0x38f80e3a038f2603f080f8203a080f92a4ae2f1b19d44d84125fa1a7686,0x1cab2b8aa2b82a0ba6a7c70a16e3]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_13 : (verifyStream 36 17 29 0x40000000000008000000000000000a0040000000000004000000000000000400000000000000c0001000000000003000100000000000400100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x10000000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffffff 0x4e01fff 0x4c01fff 0xa5d759620830c2cb2491c7185103081005103081001 0xa00069868000000000001449a416380185103086 0x150006d90000000000000154dc4573cd30b289207 cert36_13 0 0).isSome = true := by decide +kernel
def pat7_14 : AtlasEntry := (30, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,26),(10,28),(26,29),(28,20)], [(10,24),(10,25),(26,20),(26,21)])
theorem init7_14 : buildInit pat7_14.1 pat7_14.2.1 pat7_14.2.2 = some (0x400000000000000001004000000000000800000000000002080040000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x30000000000000000004000000000000000400000000000000000000000000000000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffffff, 0x14d01fff, 0x4c01fff, 0x68a5d759620830c2cb2491c7185103081005103081001, 0x1400a00069801c00000000001449a416380185103086, 0x1d0006d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_14 : List Nat := [0xa6101f04074101f054175555655c343e2eae16852170541605e363c34371,0x1ea407c1505c343c2aa728384076101f04074101f054175555655c343e2e,0x129f2087a981fa4076901ea407c1505c343c2aa2129f2087a981fa407690,0xea0c981d2607a901f6137584df1037440dea8d7c1505cd70d0d89b284a72,0x7ab01f054170d0f0aa885a7d821ea607eb01dac07ab01f054170d0f0aa9,0xdd6177c41dd1077aa35f0541775c343e26ca169c85a7d821ea607eb01dac,0x3ecab2ccb92c4a8292032d4b705417adaeaf0d0f0a8b26074981eac07d85,0x44c75131f22074881f6559665c96259346480cf4c13e898ea263e440e910,0x5b3464d012033d304fa263a898f9103a440fb2acb32e4b12a0a4067a609f,0x3a440fb2acb32e4b12a0a4067a609f44c75131f22074881f6559665c962,0x609f44c75131f22074881f6559665c96254649112033d304fa263a898f91,0x12033d304fa263a898f9103a440fb2acb32e4b12a324067a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_14 : (verifyStream 36 14 30 0x400000000000000001004000000000000800000000000002080040000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x30000000000000000004000000000000000400000000000000000000000000000000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffffff 0x14d01fff 0x4c01fff 0x68a5d759620830c2cb2491c7185103081005103081001 0x1400a00069801c00000000001449a416380185103086 0x1d0006d90000000000000154dc4573cd30b289207 cert36_14 0 0).isSome = true := by decide +kernel
def pat7_15 : AtlasEntry := (31, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,26),(10,28),(26,29),(28,30),(28,21)], [(10,24),(10,25),(26,20),(26,21),(28,20)])
theorem init7_15 : buildInit pat7_15.1 pat7_15.2.1 pat7_15.2.2 = some (0x10000000000000000400000000000000402004000000000000800000000000002080040000000000004000000000000000400000000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x1000000000000000000000000000000030000000000000000004000000000000000400000000000000000000000000000000000000000004000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffffff, 0x14e01fff, 0x14c01fff, 0x1c68a5d759620830c2cb2491c7185103081005103081001, 0x1e00a00069870000000000001449a416380185103086, 0x1501d0006d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_15 : List Nat := [0x3a180f82a0baaaab2ae1a1b1753180f8603a180f82a0baaaab2ae1a1b175,0xe1511094f9043dcc0fd203b480f5203e0a82e1a1e1513951c603b180f860,0x746be0a82e6b8686c4d942539094f9043dcc0fd203b480f5203e0a82e1a1,0x80ed603d580f82a0b86878544f546cc0eb303d480fb09bac26f881ba206f,0x50b4e42d3ec10f7303f580ed603d580f82a0b8687854442d3ec10f7303f5,0x786878555b303acc0f5603ec2eeb0bbe20ee883bdd1af82a0bbae1a1f136,0xc067e609f4cc75331f26074981f65596654962541490196a5b82a0bd6d75,0x7d956599525895056033f304fa663a998f9303a4c0fb2acb32a4b12c9a32,0xa998f9303a4c0fb2acb32a4b12d9a32680b019f9827d331d4cc7c981d260,0x32488b019f9827d331d4cc7c981d2607d956599525895056033f304fa663,0xd2607d956599525895196033f304fa663a998f9303a4c0fb2acb32a4b12a,0xb019f9827d331d4cc7c981]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_15 : (verifyStream 36 13 31 0x10000000000000000400000000000000402004000000000000800000000000002080040000000000004000000000000000400000000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x1000000000000000000000000000000030000000000000000004000000000000000400000000000000000000000000000000000000000004000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffffff 0x14e01fff 0x14c01fff 0x1c68a5d759620830c2cb2491c7185103081005103081001 0x1e00a00069870000000000001449a416380185103086 0x1501d0006d90000000000000154dc4573cd30b289207 cert36_15 0 0).isSome = true := by decide +kernel
def pat7_16 : AtlasEntry := (32, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,26),(10,28),(26,29),(28,30),(28,31),(29,18)], [(10,24),(10,25),(26,20),(26,21),(28,20),(28,21)])
theorem init7_16 : buildInit pat7_16.1 pat7_16.2.1 pat7_16.2.2 = some (0x100000000000000010000000000000000404000000000000c00004000000000000800000000000002080040000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000002000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x3000000000000000000000000000000030000000000000000004000000000000000400000000000000000000000000000000000000000014000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffff, 0x34c41fff, 0x14c01fff, 0x71c68a5d759620830c2cb2491c7185103081005103081001, 0x49e00a00069800001d00000001449a416380185103086, 0x1f01d0006d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_16 : List Nat := [0xd504f92a4ba2c8bc6c7469ac243104f4413f054175555655e358dc350d75,0x5342dcc005d0017e889da227aa09f25497459178d8e8d34800bf444ed113,0xc8bc6c7469aca428217c549d1527c009d0027aa01f28074a01f1545725d3,0x17ea89daa27aa09f25497459178d8e8d34800bf544ed513d504f92a4ba2,0xa4a8a17c559d1567c019d0067aa01f28074a01f1545765d353c2dcc005d0,0x8b1d22c7c101d0407d9665a97254962541790196a5b92a4b22f5b5f1b1d1,0x6a5c9525895052c13e458e9163e080e8203ecb32d4b92a4b12c9a325827c,0x3e080e8203ecb32d4b92a4b12d9a33e809609f22c748b1f04074101f6599,0x12a33c889609f22c748b1f04074101f65996a5c9525895052c13e458e916,0x4074101f65996a5c9525895192c13e458e9163e080e8203ecb32d4b92a4b,0x9609f22c748b1f0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_16 : (verifyStream 36 12 32 0x100000000000000010000000000000000404000000000000c00004000000000000800000000000002080040000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000002000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x3000000000000000000000000000000030000000000000000004000000000000000400000000000000000000000000000000000000000014000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffffff 0x34c41fff 0x14c01fff 0x71c68a5d759620830c2cb2491c7185103081005103081001 0x49e00a00069800001d00000001449a416380185103086 0x1f01d0006d90000000000000154dc4573cd30b289207 cert36_16 0 0).isSome = true := by decide +kernel
def pat7_17 : AtlasEntry := (32, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,26),(10,28),(26,29),(28,30),(28,31)], [(10,24),(10,25),(26,20),(26,21),(28,20),(28,21),(29,18)])
theorem init7_17 : buildInit pat7_17.1 pat7_17.2.1 pat7_17.2.2 = some (0x100000000000000010000000000000000400000000000000c00004000000000000800000000000002080040000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x4000000000000003000000000000000000000000000000030000000000000000004000000000000000400000000000000000000000000000000000000000014000000000000001400000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffff, 0x14c01fff, 0x14c01fff, 0x71c68a5d759620830c2cb2491c7185103081005103081001, 0x1e00a00069800000000000001449a416380185103086, 0x1f01d0006d90000000000000154dc4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_17 : List Nat := [0x113dd04f92a4aa2c8bc6c74692c2626e8e1585c1505d55559570d0f8b175,0x5d35342dcc005d0017e889da227ba09f25495459178d8e8d24800bf444ed,0xaa2c8bc6c74692ca628217c549d1527c009d0027ba01f68075a01f154572,0x5d0017ea89daa27ba09f25495459178d8e8d24800bf544ed513dd04f92a4,0x1d1a6a8a17c559d1567c019d0067ba01f68075a01f1545765d353c2dcc00,0x27c9b1d26c7c301d0c0759665e97254962541790196a5b92a4b22f5b5f1b,0x5997a5c9525895056c13e4d8e9363e180e8603acb32f4b92a4b12c9a32d8,0x9363e180e8603acb32f4b92a4b12d9a33e80b609f26c749b1f0c074301d6,0xa4b12a33c88b609f26c749b1f0c074301d65997a5c9525895056c13e4d8e,0x1f0c074301d65997a5c9525895196c13e4d8e9363e180e8603acb32f4b92,0x5cbc343c2878b13560d1c2b0b82a0baaaab2ae1a1f162eab609f26c749b,0x33e444e9113c918fa023a808f2023e4a92e0a82c9a31c80d354de1585c15,0xa0b1cc119d0467c889d22279231f40475011e4047c9525c150541608ce82,0xf0a1e2c4d59346118e8463e888ea223e440e9103e200e8803e8aa2f0b82,0xa444f2463e828ea0a3c828f92a4b82a0b268c72034d53785617054172f0d,0xc674319f22274889e48c7d051d41479051f2549705415058633a18cf9113,0xb1356cd18c63a318fa223a888f9103a440f8803a200fa2a8bc2e0a82c730,0x928872acad5a56e5a96e9a9e5a5f5b5f162dae1585c1505eb6bc343c2878,0x1b1c12710e301d8c07c401ea1a72869f04a74129f0e274389f254978d8e0,0x9545e3634a8221c603b180f9803d474e51d3e094e8253e1c4e8713e4a92f,0xaaaab5294b92a4b8687c6c7142851f21474851e6047c301f8c076301f254,0xc74ad2f5b5695b96a5bc6c79697d6d702e1585c1505c343c2878b13580d1,0xe142dce8a1e84872121e4087e381ec4074201f88076201f054170d0d48e6,0x2b0b82a0b8687850f1626ac151d0547e211d8847d441d5107c5515c16cf8,0xcc03b300f82a0b8686a47363a5697adab4adcb52de363cb4beb6b8584d1c,0x23ea60ea983e2a8aa0be6c70a16e74d0f42439090f6043b1c0fe203a300f,0x9b4691b86a1bc58b71cd8e1585c1505c343c2878b13561a8e86a3f308ecc,0xc13f95657054174d5368d2370d4378b16e3db19827a609fcab2b82a0ba6a,0x54174d4f8b1c285b986a1bc2b0b82a0bd6d79697c6c78686a4a363304f4,0x39565715457]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_17 : (verifyStream 36 16 32 0x100000000000000010000000000000000400000000000000c00004000000000000800000000000002080040000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001400000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x4000000000000003000000000000000000000000000000030000000000000000004000000000000000400000000000000000000000000000000000000000014000000000000001400000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffffff 0x14c01fff 0x14c01fff 0x71c68a5d759620830c2cb2491c7185103081005103081001 0x1e00a00069800000000000001449a416380185103086 0x1f01d0006d90000000000000154dc4573cd30b289207 cert36_17 0 0).isSome = true := by decide +kernel
def pat7_18 : AtlasEntry := (29, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,27),(27,20)], [(10,24),(10,25),(10,26)])
theorem init7_18 : buildInit pat7_18.1 pat7_18.2.1 pat7_18.2.2 = some (0x4000000000000900400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000080010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x40000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffffff, 0x8d01fff, 0x8c01fff, 0xa5d759620830c2cb2491c7185103081005103081001, 0x28000069801b00000000001449c416380185103086, 0x5000006d90000000000000154db4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_18 : List Nat := [0x7c6c78686e2616852170541605b3e363c3437161a86e0a82e5a5e1a1e151,0x1357182ec60be09ce8273f2acadcbb2aca859583454ac2d0a42e0a82c0b6,0x7e261d89879061e85217054158f0d0d54c20bc4b4290b82a0b478687878b,0x92fd213b484f9213a484f7113b044f4113cce8f82a0ba6a6c6d44415e4c2,0xe8273f2acadcbb2aca82a16164d112d0a42e0a82d1e1a1e1e2c4d5824ba0,0xa991b513057b309f99876661ec187a1485c1505e3c343557182ec60be09c,0x7878b1356192e864bf48ced233e48ce9233dc4cec133d04cf73a3a0b82e9,0xe8aa2f9b9bb31545685217054164f8d8f0d0d54e5444b4290b82a0b47868,0x50593e363c343557086ec21bb044fce13b384f8e13a384f9813a604f2183,0xcfce33b38cf8e33a38cf9833a60cf6183e8aa2f9b9bb1ea8c5515a1485c1,0x52e4a92e5a5f1b19d1cd0c5515a1485c150593e363c343557186ec61bb04,0x9f78275e09f15456a5c9525e3633a3da19207a481f50539414fbc13af04f,0x18f8063a018fc603e180e8603c880f92a4a62f1b19d44d04125ea0a7282,0x1cab2b8aa2b82a0ba6a7c70a16a1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_18 : (verifyStream 36 17 29 0x4000000000000900400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000080010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x40000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffffff 0x8d01fff 0x8c01fff 0xa5d759620830c2cb2491c7185103081005103081001 0x28000069801b00000000001449c416380185103086 0x5000006d90000000000000154db4573cd30b289207 cert36_18 0 0).isSome = true := by decide +kernel
def pat7_19 : AtlasEntry := (29, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,27),(27,21)], [(10,24),(10,25),(10,26),(27,20)])
theorem init7_19 : buildInit pat7_19.1 pat7_19.2.1 pat7_19.2.2 = some (0x4000000000000a00400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000800100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x100000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffffff, 0x8e01fff, 0x8c01fff, 0xa5d759620830c2cb2491c7185103081005103081001, 0x2800006986c000000000001449c416380185103086, 0x5400006d90000000000000154db4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_19 : List Nat := [0x7c6c78686e2616852170541605b3e363c3437161a86e0a82e5a5e1a1e155,0x1357182ec60be09ce8273f2acadcbb2aca859583474ac2d0a42e0a82c0b6,0x7e261d89879061e85217054158f0d0d44c60bccb4290b82a0bc78686878b,0x92fd613b584f9613a584f7113f044e4113cce8f82a0ba6a6c6d44415e4c2,0xe8273f2acadcbb2aca82a16164d132d0a42e0a82f1e1a1a1e2c4d5824ba0,0xa991b513057b309f99876661ec187a1485c1505e3c343517182ec60be09c,0x6878b1356192e864bf58ced633e58ce9633dc4cfc133904cf73a3a0b82e9,0xe8aa2f9b9bb31545685217054164f8d8f0d0d44e504cb4290b82a0bc7868,0x50593e363c343517086ec21bb044fce13b384f8e13a384f9813a604f2183,0xcfce33b38cf8e33a38cf9833a60cf6183e8aa2f9b9bb1ea0c5515a1485c1,0xd2e4a92e5a5f1b19d1cd0c5515a1485c150593e363c343517186ec61bb04,0x9f78275e09f15457a5c9525e3633a3da19607a581f50d39434fbc13af04f,0x18f8063a018f2603f080f8203a080f92a4a62f1b19d44d04125ea1a7286,0x1cab2b8aa2b82a0ba6a7c70a16a1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_19 : (verifyStream 36 17 29 0x4000000000000a00400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000800100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x100000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffffff 0x8e01fff 0x8c01fff 0xa5d759620830c2cb2491c7185103081005103081001 0x2800006986c000000000001449c416380185103086 0x5400006d90000000000000154db4573cd30b289207 cert36_19 0 0).isSome = true := by decide +kernel
def pat7_20 : AtlasEntry := (30, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,27),(27,29),(28,20)], [(10,24),(10,25),(10,26),(27,20),(27,21)])
theorem init7_20 : buildInit pat7_20.1 pat7_20.2.1 pat7_20.2.2 = some (0x800000000000000001004000000000020800400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x300000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000008000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffffff, 0x18d01fff, 0x8c01fff, 0x6ca5d759620830c2cb2491c7185103081005103081001, 0x1428000069801c00000000001449c416380185103086, 0x7400006d90000000000000154db4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_20 : List Nat := [0xa6101f04074101f054175555655c343e2ea616852170541605e363c34371,0x1ea407c1505c343c2aa728384076101f04074101f054175555655c343e2e,0x129f2187ab81fa4076901ea407c1505c343c2aa2129f2187ab81fa407690,0xea0cb81d2e07a901fe137784df30374c0dea9d7c1505cd70d0d89b284a72,0x7ab01f054170d0f0aa885a7d861eae07eb01dac07ab01f054170d0f0aa9,0xdde177cc1dd3077aa75f0541775c343e26ca169c85a7d861eae07eb01dac,0x3fcaf2dcb92c4a8292032d4b705417adaeaf0d0f0a8b2e074b81eac07f85,0x45c75171f22074881fe5796e5c96259346481cf5c13e8b8ea2e3e440e910,0x5b3464d012073d704fa2e3a8b8f9103a440ff2bcb72e4b12a0a40e7ae09f,0x3a440ff2bcb72e4b12a0a40e7ae09f45c75171f22074881fe5796e5c962,0xe09f45c75171f22074881fe5796e5c96254649112073d704fa2e3a8b8f91,0x12073d704fa2e3a8b8f9103a440ff2bcb72e4b12a3240e7a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_20 : (verifyStream 36 14 30 0x800000000000000001004000000000020800400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x300000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000008000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffffff 0x18d01fff 0x8c01fff 0x6ca5d759620830c2cb2491c7185103081005103081001 0x1428000069801c00000000001449c416380185103086 0x7400006d90000000000000154db4573cd30b289207 cert36_20 0 0).isSome = true := by decide +kernel
def pat7_21 : AtlasEntry := (31, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,27),(27,29),(28,30),(28,21)], [(10,24),(10,25),(10,26),(27,20),(27,21),(28,20)])
theorem init7_21 : buildInit pat7_21.1 pat7_21.2.1 pat7_21.2.2 = some (0x10000000000000000800000000000000402004000000000020800400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x1000000000000000300000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000008000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffffff, 0x18e01fff, 0x18c01fff, 0x1c6ca5d759620830c2cb2491c7185103081005103081001, 0x1e28000069870000000000001449c416380185103086, 0x157400006d90000000000000154db4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_21 : List Nat := [0x3a180f82a0baaaab2ae1a1b1753180f8603a180f82a0baaaab2ae1a1b175,0xe1511094f90c3ddc0fd203b480f5203e0a82e1a1e1513951c603b180f860,0x74ebe0a82e6b8686c4d942539094f90c3ddc0fd203b480f5203e0a82e1a1,0x80ed603d580f82a0b86878544f546dc0eb703d480ff09bbc26f981ba606f,0x50b4e42d3ec30f7703f580ed603d580f82a0b8687854442d3ec30f7703f5,0x786878555b703adc0f5603fc2eef0bbe60ee983bdd3af82a0bbae1a1f136,0xc0e7ee09f4dc75371f26074981fe5796e54962541490196a5b82a0bd6d75,0x7f95e5b9525895056073f704fa6e3a9b8f9303a4c0ff2bcb72a4b12c9a32,0xa9b8f9303a4c0ff2bcb72a4b12d9a32680b039fb827d371d4dc7c981d260,0x32488b039fb827d371d4dc7c981d2607f95e5b9525895056073f704fa6e3,0xd2607f95e5b9525895196073f704fa6e3a9b8f9303a4c0ff2bcb72a4b12a,0xb039fb827d371d4dc7c981]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_21 : (verifyStream 36 13 31 0x10000000000000000800000000000000402004000000000020800400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x1000000000000000300000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000008000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffffff 0x18e01fff 0x18c01fff 0x1c6ca5d759620830c2cb2491c7185103081005103081001 0x1e28000069870000000000001449c416380185103086 0x157400006d90000000000000154db4573cd30b289207 cert36_21 0 0).isSome = true := by decide +kernel
def pat7_22 : AtlasEntry := (32, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,27),(27,29),(28,30),(28,31),(29,18)], [(10,24),(10,25),(10,26),(27,20),(27,21),(28,20),(28,21)])
theorem init7_22 : buildInit pat7_22.1 pat7_22.2.1 pat7_22.2.2 = some (0x100000000000000010000000000000000804000000000000c00004000000000020800400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000002000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x3000000000000000300000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000018000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffff, 0x38c41fff, 0x18c01fff, 0x71c6ca5d759620830c2cb2491c7185103081005103081001, 0x49e28000069800001d00000001449c416380185103086, 0x1f7400006d90000000000000154db4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_22 : List Nat := [0xd704f92a4be2d8bc6c7469ac243304f4c13f054175555655a348dc350d75,0x5342d4c005d0017e889da227ae09f25497c5b178d8e8d34800bf444ed113,0xd8bc6c7469aca428217c549d1527c009d0027ae01f38074e01f1545725d3,0x17ea89daa27ae09f25497c5b178d8e8d34800bf544ed513d704f92a4be2,0xa4a8a17c559d1567c019d0067ae01f38074e01f1545765d353c2d4c005d0,0x8f1d23c7c101d0407f96e5a97254962541790196a5b92a4b62f5b5f1b1d1,0x6a5c9525895053c13e478e91e3e080e8203fcb72d4b92a4b12c9a327827c,0x3e080e8203fcb72d4b92a4b12d9a33e809e09f23c748f1f04074101fe5b9,0x12a33c889e09f23c748f1f04074101fe5b96a5c9525895053c13e478e91e,0x4074101fe5b96a5c9525895193c13e478e91e3e080e8203fcb72d4b92a4b,0x9e09f23c748f1f0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_22 : (verifyStream 36 12 32 0x100000000000000010000000000000000804000000000000c00004000000000020800400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000002000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x3000000000000000300000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000018000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffffff 0x38c41fff 0x18c01fff 0x71c6ca5d759620830c2cb2491c7185103081005103081001 0x49e28000069800001d00000001449c416380185103086 0x1f7400006d90000000000000154db4573cd30b289207 cert36_22 0 0).isSome = true := by decide +kernel
def pat7_23 : AtlasEntry := (32, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,27),(27,29),(28,30),(28,31)], [(10,24),(10,25),(10,26),(27,20),(27,21),(28,20),(28,21),(29,18)])
theorem init7_23 : buildInit pat7_23.1 pat7_23.2.1 pat7_23.2.2 = some (0x100000000000000010000000000000000800000000000000c00004000000000020800400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x4000000000000003000000000000000300000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000018000000000000001800000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffff, 0x18c01fff, 0x18c01fff, 0x71c6ca5d759620830c2cb2491c7185103081005103081001, 0x1e28000069800000000000001449c416380185103086, 0x1f7400006d90000000000000154db4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_23 : List Nat := [0x113df04f92a4ae2d8bc6c74692c2626e8e1585c1505d55559570d0f8b175,0x5d35342d4c005d0017e889da227be09f25495c5b178d8e8d24800bf444ed,0xae2d8bc6c74692ca628217c549d1527c009d0027be01f78075e01f154572,0x5d0017ea89daa27be09f25495c5b178d8e8d24800bf544ed513df04f92a4,0x1d1a6a8a17c559d1567c019d0067be01f78075e01f1545765d353c2d4c00,0x27c9f1d27c7c301d0c07796e5e97254962541790196a5b92a4b62f5b5f1b,0x5b97a5c9525895057c13e4f8e93e3e180e8603bcb72f4b92a4b12c9a32f8,0x93e3e180e8603bcb72f4b92a4b12d9a33e80be09f27c749f1f0c074301de,0xa4b12a33c88be09f27c749f1f0c074301de5b97a5c9525895057c13e4f8e,0x1f0c074301de5b97a5c9525895197c13e4f8e93e3e180e8603bcb72f4b92,0x54bc343c2878b13560d1c2b0b82a0baaaab2ae1a1f162eabe09f27c749f,0x73ec44eb113c938fe023b808f6023e4a92e0a82c9a31c80f35cda1485c15,0xa0b1cc139d04e7d889d62279271fc0477011ec047c9525c150541609ce82,0xf0a1e2c4d59346138e84e3f888ee223ec40eb103e600e9803e8aa2b0b82,0xac44f24e3f828ee0a3d828f92a4b82a0b268c7203cd73685217054152f0d,0xce74339f62275889e49c7f051dc147b051f2549705415058673a19cfb113,0xb13568d18ce3a338fe223b888fb103ac40f9803a600fa2a8ac2e0a82c730,0x928872acad5a56e5a96e9a9e5a5f5b5f162d2a1485c1505eb6bc343c2878,0x1b1c12710e301d8c07c401ea1a72869f04a74129f06274189f254978d8e0,0x95c5e3634a8221c603b180f9803d474e51d3e094e8253e0c4e8313e4a92f,0xaaaab5294b92a4b8687c6c7142871f21c74871e60c7c301f8c076301f254,0x874ad2b5b5695b96a5bc6c79697d6d702a1485c1505c343c2878b13580d1,0xe142d468e1e85872161e4187e181ec4074201f88076201f054170d0d48e6,0x290b82a0b8687850f1626ac1d1d0747e211d8847d441d5107c5515c16cf8,0xcc03b300f82a0b8686a47343a5695adab4adcb52de363cb4beb6b8584d14,0x23ea60ea983e2a8aa0be6c70a16a34f0f42c390b0f60c3b0c0fe203a300f,0x9b4691b86a1bc58b51cd0a1485c1505c343c2878b13561e8e87a3f308ecc,0xc13f95657054174d5368d2370d4378b16a3da1b827ae09fcab2b82a0ba6a,0x54174d4f8b1c285a986a1b4290b82a0bd6d79697c6c78686a4a343704f5,0x39565715457]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_23 : (verifyStream 36 16 32 0x100000000000000010000000000000000800000000000000c00004000000000020800400000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000001800000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x4000000000000003000000000000000300000000000000000040000000000000004000000000000000400000000000000000000000000000000000000000018000000000000001800000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffffff 0x18c01fff 0x18c01fff 0x71c6ca5d759620830c2cb2491c7185103081005103081001 0x1e28000069800000000000001449c416380185103086 0x1f7400006d90000000000000154db4573cd30b289207 cert36_23 0 0).isSome = true := by decide +kernel
def pat7_24 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,20),(28,30),(29,31),(29,32),(20,14)], [(10,24),(10,25),(10,26),(10,27)])
theorem init7_24 : buildInit pat7_24.1 pat7_24.2.1 pat7_24.2.2 = some (0x2000000000000000200000000000000010000000000000018000040000000000401004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100050000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000001000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30d05fff, 0x30d01fff, 0x1d75c28a5d759620830c2cb2491c7185103081005103081001, 0x7d400000069801c00000001401449c416380185103086, 0x81e0000006d900e0000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_24 : List Nat := [0x4fc2b0b42e0a82d9e1a1e1553094f42539094fc2b0b42e0a82d9e1a1e155,0xc8857c215d08578825e22072081d15916cf0a17a4a11c253b094f4253909,0xc483b120f44839120f8483a120fa403a900fa2a8b47870ae215d8857a215,0x2d1e1c3389576255e89572255f09574255e6097a881f15916cf0a17a4e11,0x7120ec483d120e4483e120e8483e900ea403e8aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_24 : (verifyStream 36 8 33 0x2000000000000000200000000000000010000000000000018000040000000000401004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100050000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000001000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30d05fff 0x30d01fff 0x1d75c28a5d759620830c2cb2491c7185103081005103081001 0x7d400000069801c00000001401449c416380185103086 0x81e0000006d900e0000000000154dd4573cd30b289207 cert36_24 0 0).isSome = true := by decide +kernel
def pat7_25 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,20),(28,30),(29,31),(29,32),(20,15)], [(10,24),(10,25),(10,26),(10,27),(20,14)])
theorem init7_25 : buildInit pat7_25.1 pat7_25.2.1 pat7_25.2.2 = some (0x2000000000000000200000000000000010000000000000018000040000000000401004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100090000000000000000800000000000000080000000000000002000000000000000200000000000010008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30d09fff, 0x30d01fff, 0x1d75c28a5d759620830c2cb2491c7185103081005103081001, 0x7d400000069801c00000050001449c416380185103086, 0x81e0000006d900f0000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_25 : List Nat := [0x4fc2b0b42e0a82d9e1a1e15530b4f42d390b4fc2b0b42e0a82d9e1a1e155,0xc8857c215d08578825e26072181d15916cf0a17a4a11c2d3b0b4f42d390b,0xc483b120f44839120f8483a120fac03ab00fa2a8b47870ae215d8857a215,0x2d1e1c3389576255e89572255f09574255e6097a981f15916cf0a17a4e11,0x7120ec483d120e4483e120e8483eb00eac03e8aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_25 : (verifyStream 36 8 33 0x2000000000000000200000000000000010000000000000018000040000000000401004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100090000000000000000800000000000000080000000000000002000000000000000200000000000010008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30d09fff 0x30d01fff 0x1d75c28a5d759620830c2cb2491c7185103081005103081001 0x7d400000069801c00000050001449c416380185103086 0x81e0000006d900f0000000000154dd4573cd30b289207 cert36_25 0 0).isSome = true := by decide +kernel
def pat7_26 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,20),(28,30),(29,31),(29,32)], [(10,24),(10,25),(10,26),(10,27),(20,14),(20,15)])
theorem init7_26 : buildInit pat7_26.1 pat7_26.2.1 pat7_26.2.2 = some (0x2000000000000000200000000000000010000000000000018000040000000000401004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x400000000000000040000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30d01fff, 0x30c01fff, 0x1d75c28a5d759620830c2cb2491c7185103081005103081001, 0x7d400000069801c00000000001449c416380185103086, 0x81e0000006d90000000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_26 : List Nat := [0xe1585a170541655c343c3c589ab468e759dc751dd354ddb5bcbc28585850,0xa1e1e2c4d5c60bb182f9213e090e8243d100fc2b0b42e0a82d9e1a1ab2a5,0x4274121f0487a601f8561685c1505b3c343566cd152f0ac2d0b82a0b2ae1,0x85c1505b3c343e2ac72a2a5e1585a170541655c343c3c589ab9c176705d2,0xd2427c121d0487e1585a1705416cf0d0f8ab324274909f04874121f85616,0xb42e0a82eab8687878b13568d1ceb3b8ea3ba6a9bb6b797850b2b2a0c909,0xc589ab8c176305f2427c121d0487e201f8561685c1505b3c3435654bc2b0,0x243e090fcc03f0ac2d0b82a0b678686acd9a2a5e1585a170541755c343c3,0xa0b678687c558e5454bc2b0b42e0a82eab8687878b1357382ece0ba484e8,0xf8243a090fc2b0b42e0a82d9e1a1f1566484e9213e090e8243f0ac2d0b82,0x1505b570d0f0f1626ac1a39d6771d4774d5376d6f2f0a16969419213a484,0x57082ec20be484f8243a090f4403f0ac2d0b82a0b678686aca978561685c,0x121e9807e1585a1705416cf0d0d5993454bc2b0b42e0a82dab8687878b13,0xf0d0f8ab1ca8a978561685c1505b570d0f0f1626ae505d94174909d0487c,0x74121f8561685c1505b3c343e2acc909d2427c121d0487e1585a1705416c,0xeae1a1e1e2c4d583473acee3a8ee9aa6edade5e142dada8324274909f048,0x5d8417c909f04874121f8807e1585a1705416cf0d0d5952f0ac2d0b82a0b,0x300fc2b0b42e0a82d9e1a1ab3268a978561685c1505f570d0f0f1626ae10,0xf156395152f0ac2d0b82a0beae1a1e1e2c4d5ca0bb282e9213a090f8243f,0x3f0ac2d0b82a0b678687c5599213a484f8243a090fc2b0b42e0a82d9e1a1,0xa82e5a5d1e1a1e1e2c4d583470ac2e0a82e1a1e1516484e9213e090e824,0x1626ac9a384176105f10174405e65e1585a17054178d8f0d0d59c2b0b42e,0xf880ba202f32f0ac2d0b82a0bc6c78686ace1585a17054172d2e8f0d0f0f,0x8561685c1505e363c3435670ac2d0b82a0b478687878b13568d1ca0bb282,0x1f1e1a1ab3668e1585a17054168f0d0f0f1626ae305d8c17c405d1017997,0x70ac2d0b82a0b478687878b1357382ece0be602e980bdcbc2b0b42e0a82b,0xa8ac2e9a9c32710e031d80c7a031c80c7e5715454c5d15452174d4e19288,0x91d5407a101ea8079978d2a1887e21c063b018f40639018ecae2a8a98ba2,0x9018fcab2b8aa2a62e8aa2e9c3344c75131fa2476891ea2472891f224748,0x1ea2472891f22474891f5407a101ea8079978d2a1888221c063b018f4063,0x8e29c063b018f40639018fcab2b8aa2a62e8aa2a9c3345c75171fa247689,0x917a5696a5297254970f8d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_26 : (verifyStream 36 19 33 0x2000000000000000200000000000000010000000000000018000040000000000401004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000100010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x400000000000000040000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30d01fff 0x30c01fff 0x1d75c28a5d759620830c2cb2491c7185103081005103081001 0x7d400000069801c00000000001449c416380185103086 0x81e0000006d90000000000000154dd4573cd30b289207 cert36_26 0 0).isSome = true := by decide +kernel
def pat7_27 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,21),(29,31),(29,32),(21,14)], [(10,24),(10,25),(10,26),(10,27),(28,20)])
theorem init7_27 : buildInit pat7_27.1 pat7_27.2.1 pat7_27.2.2 = some (0x2000000000000000200000000000000010000000000000018000040000000000402004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000001000500000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000002000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x10000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30e05fff, 0x30e01fff, 0x1d75c28a5d759620830c2cb2491c7185103081005103081001, 0x7de00000069870000000001501449c416380185103086, 0x8150000006d93800000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_27 : List Nat := [0x4fc2b0a42e0a82d9e1a1e1513094f42539094fc2b0a42e0a82d9e1a1e151,0xc8857c215d08578825e22072081d15916cf0a17a4a11c253b094f4253909,0xc683b1a0f468391a0f8683a1a0fa403a900fa2a8b47870ae215d8857a215,0x2d1e1c3389576255e89572255f09574255e6097a881f15916cf0a17a4e11,0x71a0ec683d1a0e4683e1a0e8683e900ea403e8aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_27 : (verifyStream 36 8 33 0x2000000000000000200000000000000010000000000000018000040000000000402004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000001000500000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000002000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x10000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30e05fff 0x30e01fff 0x1d75c28a5d759620830c2cb2491c7185103081005103081001 0x7de00000069870000000001501449c416380185103086 0x8150000006d93800000000000154dd4573cd30b289207 cert36_27 0 0).isSome = true := by decide +kernel
def pat7_28 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,21),(29,31),(29,32),(21,15)], [(10,24),(10,25),(10,26),(10,27),(28,20),(21,14)])
theorem init7_28 : buildInit pat7_28.1 pat7_28.2.1 pat7_28.2.2 = some (0x2000000000000000200000000000000010000000000000018000040000000000402004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000001000900000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000020008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x10000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000040000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30e09fff, 0x30e01fff, 0x1d75c28a5d759620830c2cb2491c7185103081005103081001, 0x7de00000069870000000054001449c416380185103086, 0x8150000006d93c00000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_28 : List Nat := [0x4fc2b0a42e0a82d9e1a1e15130b4f42d390b4fc2b0a42e0a82d9e1a1e151,0xc8857c215d08578825e26072181d15916cf0a17a4a11c2d3b0b4f42d390b,0xc683b1a0f468391a0f8683a1a0fac03ab00fa2a8b47870ae215d8857a215,0x2d1e1c3389576255e89572255f09574255e6097a981f15916cf0a17a4e11,0x71a0ec683d1a0e4683e1a0e8683eb00eac03e8aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_28 : (verifyStream 36 8 33 0x2000000000000000200000000000000010000000000000018000040000000000402004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000001000900000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000020008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x10000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000040000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30e09fff 0x30e01fff 0x1d75c28a5d759620830c2cb2491c7185103081005103081001 0x7de00000069870000000054001449c416380185103086 0x8150000006d93c00000000000154dd4573cd30b289207 cert36_28 0 0).isSome = true := by decide +kernel
def pat7_29 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,21),(29,31),(29,32)], [(10,24),(10,25),(10,26),(10,27),(28,20),(21,14),(21,15)])
theorem init7_29 : buildInit pat7_29.1 pat7_29.2.1 pat7_29.2.2 = some (0x2000000000000000200000000000000010000000000000018000040000000000402004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x100000000000000000040000000000000004000000000000000400000000000000040000000000000000000000000000000000000000000000c0000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30e01fff, 0x30c01fff, 0x1d75c28a5d759620830c2cb2491c7185103081005103081001, 0x7de00000069870000000000001449c416380185103086, 0x8150000006d90000000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_29 : List Nat := [0xe15852170541655c34343c589ab468e759dc751dd354ddb5bcbc28585854,0xa1a1e2c4d5c60bb182f9a13e0d0e8343d100fc2b0a42e0a82d9e1a1a92e5,0x42741a1f0687a601f8561485c1505b3c343526cd172f0ac290b82a0b2ae1,0x85c1505b3c343e2a47282e5e15852170541655c34343c589ab9c176705d3,0xd3427c1a1d0687e158521705416cf0d0f8a9334274d09f068741a1f85614,0xa42e0a82eab8686878b13568d1ceb3b8ea3ba6a9bb6b797850b2b2a8cd09,0xc589ab8c176305f3427c1a1d0687e201f8561485c1505b3c343525cbc2b0,0x343e0d0fcc03f0ac290b82a0b678686a4d9a2e5e15852170541755c34343,0xa0b678687c548e505cbc2b0a42e0a82eab8686878b1357382ece0ba684e8,0xf8343a0d0fc2b0a42e0a82d9e1a1f1526684e9a13e0d0e8343f0ac290b82,0x1505b570d0d0f1626ac1a39d6771d4774d5376d6f2f0a16969519a13a684,0x57082ec20be684f8343a0d0f4403f0ac290b82a0b678686a4b978561485c,0x1a1e9807e158521705416cf0d0d499345cbc2b0a42e0a82dab8686878b13,0xf0d0f8a91ca0b978561485c1505b570d0d0f1626ae505d94174d09d0687c,0x741a1f8561485c1505b3c343e2a4cd09d3427c1a1d0687e158521705416c,0xeae1a1a1e2c4d583473acee3a8ee9aa6edade5e142dadaa334274d09f068,0x5d8417cd09f068741a1f8807e158521705416cf0d0d4972f0ac290b82a0b,0x300fc2b0a42e0a82d9e1a1a93268b978561485c1505f570d0d0f1626ae10,0xf152394172f0ac290b82a0beae1a1a1e2c4d5ca0bb282e9a13a0d0f8343f,0x3f0ac290b82a0b678687c5499a13a684f8343a0d0fc2b0a42e0a82d9e1a1,0xa82e5a5f1e1a1a1e2c4d583470ac2e0a82e1a1e1556684e9a13e0d0e834,0x1626ac9a384176105f10174405e65e1585217054178d8f0d0d49c2b0a42e,0xf880ba202f32f0ac290b82a0bc6c78686a4e1585217054172d2f8f0d0d0f,0x8561485c1505e363c3435270ac290b82a0bc78686878b13568d1ca0bb282,0x1f1e1a1a93668e1585217054178f0d0d0f1626ae305d8c17c405d1017997,0x70ac290b82a0bc78686878b1357382ece0be602e980bdcbc2b0a42e0a82b,0xa8ac2e9a9c32710e031d80c7a031c80c7e5715454c5d15452174d4e19288,0xd1d5407e101eb807b958d2a1887e21c063b018f40639018ecae2a8a98ba2,0x9018fcab2b8aa2a62e8aa2e9c3344c75131fa34768d1ea34728d1f234748,0x1ea34728d1f234748d1f5407e101eb807b958d2a1888221c063b018f4063,0x8e29c063b018f40639018fcab2b8aa2a62e8aa2a9c3345c75171fa34768d,0xb17a5696a5297254950f8d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_29 : (verifyStream 36 19 33 0x2000000000000000200000000000000010000000000000018000040000000000402004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000001000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x100000000000000000040000000000000004000000000000000400000000000000040000000000000000000000000000000000000000000000c0000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30e01fff 0x30c01fff 0x1d75c28a5d759620830c2cb2491c7185103081005103081001 0x7de00000069870000000000001449c416380185103086 0x8150000006d90000000000000154dd4573cd30b289207 cert36_29 0 0).isSome = true := by decide +kernel
def pat7_30 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,31),(29,20),(29,32),(20,14)], [(10,24),(10,25),(10,26),(10,27),(28,20),(28,21)])
theorem init7_30 : buildInit pat7_30.1 pat7_30.2.1 pat7_30.2.2 = some (0x2000000000000000100000000000000010000000000000010010040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000200050000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000001000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x30000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30d05fff, 0x30d01fff, 0x1d71c28a5d759620830c2cb2491c7185103081005103081001, 0x51e00000069801d00000001401449c416380185103086, 0x81f0000006d900e0000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_30 : List Nat := [0x4fc2d0a42e0a82d9e1a1e1553094f42539094fc2d0a42e0a82d9e1a1e155,0xc8857c215d08578825e22072081d15916cf0a1824a11c253b094f4253909,0xc583b160f45839160f8583a160fa403a900fa2a8b47870ae215d8857a215,0x2d1e1c3389576255e89572255f09574255e6097a881f15916cf0a1824e11,0x7160ec583d160e4583e160e8583e900ea403e8aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_30 : (verifyStream 36 8 33 0x2000000000000000100000000000000010000000000000010010040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000200050000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000001000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x30000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30d05fff 0x30d01fff 0x1d71c28a5d759620830c2cb2491c7185103081005103081001 0x51e00000069801d00000001401449c416380185103086 0x81f0000006d900e0000000000154dd4573cd30b289207 cert36_30 0 0).isSome = true := by decide +kernel
def pat7_31 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,31),(29,20),(29,32),(20,15)], [(10,24),(10,25),(10,26),(10,27),(28,20),(28,21),(20,14)])
theorem init7_31 : buildInit pat7_31.1 pat7_31.2.1 pat7_31.2.2 = some (0x2000000000000000100000000000000010000000000000010010040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000200090000000000000000800000000000000080000000000000002000000000000000200000000000010008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x30000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000100000000000000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30d09fff, 0x30d01fff, 0x1d71c28a5d759620830c2cb2491c7185103081005103081001, 0x51e00000069801d00000050001449c416380185103086, 0x81f0000006d900f0000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_31 : List Nat := [0x4fc2d0a42e0a82d9e1a1e15530b4f42d390b4fc2d0a42e0a82d9e1a1e155,0xc8857c215d08578825e26072181d15916cf0a1824a11c2d3b0b4f42d390b,0xc583b160f45839160f8583a160fac03ab00fa2a8b47870ae215d8857a215,0x2d1e1c3389576255e89572255f09574255e6097a981f15916cf0a1824e11,0x7160ec583d160e4583e160e8583eb00eac03e8aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_31 : (verifyStream 36 8 33 0x2000000000000000100000000000000010000000000000010010040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000200090000000000000000800000000000000080000000000000002000000000000000200000000000010008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x30000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000100000000000000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30d09fff 0x30d01fff 0x1d71c28a5d759620830c2cb2491c7185103081005103081001 0x51e00000069801d00000050001449c416380185103086 0x81f0000006d900f0000000000154dd4573cd30b289207 cert36_31 0 0).isSome = true := by decide +kernel
def pat7_32 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,31),(29,20),(29,32)], [(10,24),(10,25),(10,26),(10,27),(28,20),(28,21),(20,14),(20,15)])
theorem init7_32 : buildInit pat7_32.1 pat7_32.2.1 pat7_32.2.2 = some (0x2000000000000000100000000000000010000000000000010010040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000200010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x3000000000000000000400000000000000040000000000000004000000000000000400000000000000000000000000000000000000000010000000000000001000c000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30d01fff, 0x30c01fff, 0x1d71c28a5d759620830c2cb2491c7185103081005103081001, 0x51e00000069801d00000000001449c416380185103086, 0x81f0000006d90000000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_32 : List Nat := [0xe16852170541655c343c3c589ab468e759dc751dd354ddb5bcbc28585850,0xa1e1e2c4d5c60bb182f9613e0b0e82c3d100fc2d0a42e0a82d9e1a1ab2a5,0xc274161f0587a601f85a1485c1505b3c343566cd152f0b4290b82a0b2ae1,0x85c1505b3c343e2ac72a2a5e16852170541655c343c3c589ab9c176705d2,0xd2c27c161d0587e168521705416cf0d0f8ab32c274b09f05874161f85a14,0xa42e0a82eab8687878b13568d1ceb3b8ea3ba6a9bb6b797850b2b2a0cb09,0xc589ab8c176305f2c27c161d0587e201f85a1485c1505b3c3435654bc2d0,0x2c3e0b0fcc03f0b4290b82a0b678686acd9a2a5e16852170541755c343c3,0xa0b678687c558e5454bc2d0a42e0a82eab8687878b1357382ece0ba584e8,0xf82c3a0b0fc2d0a42e0a82d9e1a1f1566584e9613e0b0e82c3f0b4290b82,0x1505b570d0f0f1626ac1a39d6771d4774d5376d6f2f0a16969419613a584,0x57082ec20be584f82c3a0b0f4403f0b4290b82a0b678686aca9785a1485c,0x161e9807e168521705416cf0d0d5993454bc2d0a42e0a82dab8687878b13,0xf0d0f8ab1ca8a9785a1485c1505b570d0f0f1626ae505d94174b09d0587c,0x74161f85a1485c1505b3c343e2accb09d2c27c161d0587e168521705416c,0xeae1a1e1e2c4d583473acee3a8ee9aa6edade5e142dada832c274b09f058,0x5d8417cb09f05874161f8807e168521705416cf0d0d5952f0b4290b82a0b,0x300fc2d0a42e0a82d9e1a1ab3268a9785a1485c1505f570d0f0f1626ae10,0xf156395152f0b4290b82a0beae1a1e1e2c4d5ca0bb282e9613a0b0f82c3f,0x3f0b4290b82a0b678687c5599613a584f82c3a0b0fc2d0a42e0a82d9e1a1,0xa82e5a5d1e1a1e1e2c4d583450a42e0a82e1a1e1516584e9613e0b0e82c,0x1626ac9a384176105f10174405e65e1685217054178d8f0d0d59c2d0a42e,0xf880ba202f32f0b4290b82a0bc6c78686ace1685217054172d2e8f0d0f0f,0x85a1485c1505e363c3435670b4290b82a0b478687878b13568d1ca0bb282,0x1f1e1a1ab3668e1685217054168f0d0f0f1626ae305d8c17c405d1017997,0x70b4290b82a0b478687878b1357382ece0be602e980bdcbc2d0a42e0a82b,0xa8ac2e9a9c32710e031d80c7a031c80c7e5715454c5d15452174d4e19288,0x11d5407a101ea8079978d2a1887a21c063b018f40639018ecae2a8a98ba2,0x9018fcab2b8aa2a62e8aa2e9c33a2c768b1ea2c728b1f22c748b1f444751,0x1f22c748b1f45475151f5407a101ea8079978d2a1887e21c063b018f4063,0x8e29c063b018f40639018fcab2b8aa2a62e8aa2a9c33a2c768b1ea2c728b,0x917a5696a5297254970f8d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_32 : (verifyStream 36 19 33 0x2000000000000000100000000000000010000000000000010010040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000200010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x3000000000000000000400000000000000040000000000000004000000000000000400000000000000000000000000000000000000000010000000000000001000c000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30d01fff 0x30c01fff 0x1d71c28a5d759620830c2cb2491c7185103081005103081001 0x51e00000069801d00000000001449c416380185103086 0x81f0000006d90000000000000154dd4573cd30b289207 cert36_32 0 0).isSome = true := by decide +kernel
def pat7_33 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,31),(29,32),(29,21),(21,14)], [(10,24),(10,25),(10,26),(10,27),(28,20),(28,21),(29,20)])
theorem init7_33 : buildInit pat7_33.1 pat7_33.2.1 pat7_33.2.2 = some (0x2000000000000000100000000000000010000000000000010020040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000002000500000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000002000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x100000000000000030000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000100000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30e05fff, 0x30e01fff, 0x1d71c28a5d759620830c2cb2491c7185103081005103081001, 0x81e00000069874000000001501449c416380185103086, 0x55f0000006d93800000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_33 : List Nat := [0x4ec2d0a42e0a82d9e1a1e1513094f42539094ec2d0a42e0a82d9e1a1e151,0xc8857c215d08578825e22072081d15916cf0a1824a11c253b094f4253909,0xc783b1e0f478391e0f8783a1e0fa403a900fa2a8b47870ae215d8857a215,0x2d1e1c3389576255e89572255f09574255e6097a881f15916cf0a1824e11,0x71e0ec783d1e0e4783e1e0e8783e900ea403e8aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_33 : (verifyStream 36 8 33 0x2000000000000000100000000000000010000000000000010020040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000002000500000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000002000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x100000000000000030000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000100000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30e05fff 0x30e01fff 0x1d71c28a5d759620830c2cb2491c7185103081005103081001 0x81e00000069874000000001501449c416380185103086 0x55f0000006d93800000000000154dd4573cd30b289207 cert36_33 0 0).isSome = true := by decide +kernel
def pat7_34 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,31),(29,32),(29,21),(21,15)], [(10,24),(10,25),(10,26),(10,27),(28,20),(28,21),(29,20),(21,14)])
theorem init7_34 : buildInit pat7_34.1 pat7_34.2.1 pat7_34.2.2 = some (0x2000000000000000100000000000000010000000000000010020040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000002000900000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000020008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x100000000000000030000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000100040000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30e09fff, 0x30e01fff, 0x1d71c28a5d759620830c2cb2491c7185103081005103081001, 0x81e00000069874000000054001449c416380185103086, 0x55f0000006d93c00000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_34 : List Nat := [0x4ec2d0a42e0a82d9e1a1e15130b4f42d390b4ec2d0a42e0a82d9e1a1e151,0xc8857c215d08578825e26072181d15916cf0a1824a11c2d3b0b4f42d390b,0xc783b1e0f478391e0f8783a1e0fac03ab00fa2a8b47870ae215d8857a215,0x2d1e1c3389576255e89572255f09574255e6097a981f15916cf0a1824e11,0x71e0ec783d1e0e4783e1e0e8783eb00eac03e8aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_34 : (verifyStream 36 8 33 0x2000000000000000100000000000000010000000000000010020040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000002000900000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000020008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x100000000000000030000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000100040000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30e09fff 0x30e01fff 0x1d71c28a5d759620830c2cb2491c7185103081005103081001 0x81e00000069874000000054001449c416380185103086 0x55f0000006d93c00000000000154dd4573cd30b289207 cert36_34 0 0).isSome = true := by decide +kernel
def pat7_35 : AtlasEntry := (33, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,31),(29,32),(29,21)], [(10,24),(10,25),(10,26),(10,27),(28,20),(28,21),(29,20),(21,14),(21,15)])
theorem init7_35 : buildInit pat7_35.1 pat7_35.2.1 pat7_35.2.2 = some (0x2000000000000000100000000000000010000000000000010020040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000002000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x1000000000000000300000000000000000040000000000000004000000000000000400000000000000040000000000000000000000000000000000000000001000c0000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffffff, 0x30e01fff, 0x30c01fff, 0x1d71c28a5d759620830c2cb2491c7185103081005103081001, 0x81e00000069874000000000001449c416380185103086, 0x55f0000006d90000000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_35 : List Nat := [0x616852170541655c34343c589ab468e759dc751dd354ddb5bcbc28585854,0xa1a1e2c4d5c60bb182f9e13e0f0e83c3d100ec2d0a42e0a82d9e1a1a92e5,0xc2741e1f0787a601d85a1485c1505b3c343526cd172b0b4290b82a0b2ae1,0x85c1505b3c343e2a47282e5616852170541655c34343c589ab9c176705d3,0xd3c27c1e1d07876168521705416cf0d0f8a933c274f09f078741e1d85a14,0xa42e0a82eab8686878b13568d1ceb3b8ea3ba6a9bb6b797850b2b2a8cf09,0xc589ab8c176305f3c27c1e1d0787e201d85a1485c1505b3c343525cac2d0,0x3c3e0f0fcc03b0b4290b82a0b678686a4d9a2e5616852170541755c34343,0xa0b678687c548e505cac2d0a42e0a82eab8686878b1357382ece0ba784e8,0xf83c3a0f0ec2d0a42e0a82d9e1a1f1526784e9e13e0f0e83c3b0b4290b82,0x1505b570d0d0f1626ac1a39d6771d4774d5376d6f2f0a16969519e13a784,0x57082ec20be784f83c3a0f0f4403b0b4290b82a0b678686a4b9585a1485c,0x1e1e98076168521705416cf0d0d499345cac2d0a42e0a82dab8686878b13,0xf0d0f8a91ca0b9585a1485c1505b570d0d0f1626ae505d94174f09d0787c,0x741e1d85a1485c1505b3c343e2a4cf09d3c27c1e1d07876168521705416c,0xeae1a1a1e2c4d583473acee3a8ee9aa6edade5e142dadaa33c274f09f078,0x5d8417cf09f078741e1f88076168521705416cf0d0d4972b0b4290b82a0b,0x300ec2d0a42e0a82d9e1a1a93268b9585a1485c1505f570d0d0f1626ae10,0xf152394172b0b4290b82a0beae1a1a1e2c4d5ca0bb282e9e13a0f0f83c3f,0x3b0b4290b82a0b678687c5499e13a784f83c3a0f0ec2d0a42e0a82d9e1a1,0xa82e5a5f1e1a1a1e2c4d583450a42e0a82e1a1e1556784e9e13e0f0e83c,0x1626ac9a384176105f10174405e6561685217054178d8f0d0d48c2d0a42e,0xf880ba202f32b0b4290b82a0bc6c78686a461685217054172d2f8f0d0d0f,0x85a1485c1505e363c3435230b4290b82a0bc78686878b13568d1ca0bb282,0x1f1e1a1a9366861685217054178f0d0d0f1626ae305d8c17c405d1017995,0x30b4290b82a0bc78686878b1357382ece0be602e980bdcac2d0a42e0a82b,0xa8ac2e9a9c32710e031d80c7a031c80c7e5715454c5d15452174d4e19288,0x11d5407e101eb807b958d2a1887a21c063b018f40639018ecae2a8a98ba2,0x9018fcab2b8aa2a62e8aa2e9c33a3c768f1ea3c728f1f23c748f1f444751,0x1f23c748f1f45475151f5407e101eb807b958d2a1887e21c063b018f4063,0x8e29c063b018f40639018fcab2b8aa2a62e8aa2a9c33a3c768f1ea3c728f,0xb17a5696a5297254950f8d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_35 : (verifyStream 36 19 33 0x2000000000000000100000000000000010000000000000010020040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000002000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x1000000000000000300000000000000000040000000000000004000000000000000400000000000000040000000000000000000000000000000000000000001000c0000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffffff 0x30e01fff 0x30c01fff 0x1d71c28a5d759620830c2cb2491c7185103081005103081001 0x81e00000069874000000000001449c416380185103086 0x55f0000006d90000000000000154dd4573cd30b289207 cert36_35 0 0).isSome = true := by decide +kernel
def pat7_36 : AtlasEntry := (34, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,31),(29,32),(29,33),(13,24)], [(10,24),(10,25),(10,26),(10,27),(28,20),(28,21),(29,20),(29,21)])
theorem init7_36 : buildInit pat7_36.1 pat7_36.2.1 pat7_36.2.2 = some (0x20000000000000002000000000000000100000000000000010000000000000030000040000000000c00004000000000000800000000000000080000000000000004000000000000000402000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000001000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x300000000000000030000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffffff, 0x31c03fff, 0x30c01fff, 0x75d71c28a5d759620830c2cb2491c7185103081005103081001, 0x81e00000d69800000000000061449c416380185103086, 0x85f0000006d90000000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_36 : List Nat := [0xd2b4b52e4a92d9e1a1f1b1c524c0e1585a1485c1505cb4bc343c2878b135,0x6861ea1872861fa5696a5c9525b3c343e3638a4d81d043b410f50439410f,0x107ca01d28079964cf8e5068aa2f1ac6e1a86e3a8ee5a5e142f2f303a187,0xf9403a500fb2d0b82a0b8686a442c5f04174105e9017c891e4047c441d1,0xccb267c7283455178d6370d4371d4772d2f0a17d7d818043f510ed443d51,0x9485c1505c343522162f8a0ba282f480be448fa023e2a0e8a83e500e9403,0x2a8bc6b1b86a1b8ea3b9697850c0c0c0c0a1faa876aa1eaa87ca01d2807d,0x1a910b17c305d0c17a405f2247b011f130744c1f28074a01e65933e3941a,0xdc751dcb4bc286161606030fd4c3b530f54c3e500e9403ecbc2e0a82e1a,0xe8e0bd202f9123f808f8b83a2e0f9403a500f32c99f1ca0d1545e358dc35,0xa5f5b5b0b0387eae1dab87aae1f28074a01f65617054170d0d48858be382,0x86a47a83100f4403ecd9978561685217054178f0d0d48e5075ad6e5a96e5,0x1407a101ea8079978cea35069418807a201f66ccbc2b0b4290b82a0bc786,0xf0ac2d0a42e0a82f1e1a1a9314c74531f82476091e82472091f02474091d,0x571f82476091e82472091f02474091f1407a101ea8079978cea3506d4132,0x9978561685217054178f0d0d4932f0ac2d0a42e0a82f1e1a1a9315c74]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_36 : (verifyStream 36 16 34 0x20000000000000002000000000000000100000000000000010000000000000030000040000000000c00004000000000000800000000000000080000000000000004000000000000000402000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000001000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x300000000000000030000000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffffff 0x31c03fff 0x30c01fff 0x75d71c28a5d759620830c2cb2491c7185103081005103081001 0x81e00000d69800000000000061449c416380185103086 0x85f0000006d90000000000000154dd4573cd30b289207 cert36_36 0 0).isSome = true := by decide +kernel
def pat7_37 : AtlasEntry := (34, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,31),(29,32),(29,33),(13,25)], [(10,24),(10,25),(10,26),(10,27),(28,20),(28,21),(29,20),(29,21),(13,24)])
theorem init7_37 : buildInit pat7_37.1 pat7_37.2.1 pat7_37.2.2 = some (0x20000000000000002000000000000000100000000000000010000000000000030000040000000000c00004000000000000800000000000000080000000000000004020000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000002000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x300000000000000030000000000000000004000000000000000400000000000000040000000000000024000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffffff, 0x32c03fff, 0x30c01fff, 0x75d71c28a5d759620830c2cb2491c7185103081005103081001, 0x81e00034069800000000000065449c416380185103086, 0x85f0000006d90000000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_37 : List Nat := [0xd2b4a52e4a92d9e1a1f1b1c524c8e1585a1485c1505cb4bc343c2878b135,0x6861ea1872861fa5694a5c9525b3c343e3638a4d91d043b410f50439410f,0x107ca01d28079964cf8e5068aa2f1ac6e1a86e3a8ee5a5e142f2f323a187,0xf9403a500fb2d0b82a0b8686a442c5f04174105ed017c8d1e4147c441d1,0xccb267c7283455178d6370d4371d4772d2f0a17d7d918043f510ed443951,0x9485c1505c343522162f8a0ba282f680be468fa0a3e2a0e8a83e500e9403,0x2a8bc6b1b86a1b8ea3b9697850c0c0c8c0a1faa876aa1caa87ca01d2807d,0x1a910b17c305d0c17b405f2347b051f130744c1f28074a01e65933e3941a,0xdc751dcb4bc286161646030fd4c3b530e54c3e500e9403ecbc2e0a82e1a,0xe8e0bda02f91a3f828f8b83a2e0f9403a500f32c99f1ca0d1545e358dc35,0xa5f5b5b2b0387eae1dab872ae1f28074a01f65617054170d0d48858be382,0x86a47a83100f4403ecd9978561685217054178f0d0d48e5075ad6e5a96e5,0x1407e101ea8079978cea35069418807a201f66ccbc2b0b4290b82a0bc786,0xf0ac2d0a42e0a82f1e1a1a9314c74531f834760d1e834720d1f034740d1d,0x571f834760d1e834720d1f034740d1f1407e101ea8079978cea3506d4132,0x9978561685217054178f0d0d4932f0ac2d0a42e0a82f1e1a1a9315c74]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_37 : (verifyStream 36 16 34 0x20000000000000002000000000000000100000000000000010000000000000030000040000000000c00004000000000000800000000000000080000000000000004020000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000002000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x300000000000000030000000000000000004000000000000000400000000000000040000000000000024000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffffff 0x32c03fff 0x30c01fff 0x75d71c28a5d759620830c2cb2491c7185103081005103081001 0x81e00034069800000000000065449c416380185103086 0x85f0000006d90000000000000154dd4573cd30b289207 cert36_37 0 0).isSome = true := by decide +kernel
def pat7_38 : AtlasEntry := (34, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),(7,14),(7,15),(9,16),(9,17),(11,18),(11,19),(12,20),(12,21),(8,22),(8,23),(22,24),(22,25),(23,26),(23,27),(10,28),(10,29),(28,30),(28,31),(29,32),(29,33)], [(10,24),(10,25),(10,26),(10,27),(28,20),(28,21),(29,20),(29,21),(13,24),(13,25)])
theorem init7_38 : buildInit pat7_38.1 pat7_38.2.1 pat7_38.2.2 = some (0x20000000000000002000000000000000100000000000000010000000000000030000040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2, 0x300000000000000030000000000000000004000000000000000400000000000000240000000000000024000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffffff, 0x30c01fff, 0x30c01fff, 0x75d71c28a5d759620830c2cb2491c7185103081005103081001, 0x81e00000069800000000000001449c416380185103086, 0x85f0000006d90000000000000154dd4573cd30b289207) := rfl
set_option maxRecDepth 200000 in
def cert36_38 : List Nat := [0xf4b5294b92a4b678687c6c71493438561685217054170d0f0a1e2c4d5a34,0xda187a861ca187e96a529725496cf0d0f8d8e293687410ed043d410e5043,0x441f28074a01e65933e3941a2a8bc6b1b86a1b8ea3b9697850bcbcd0e861,0x43e500e9403ecb42e0a82e1a1a910b17c105d0417ac05f22c79031f11074,0xf32c99f1ca0d1545e358dc350dc751dcb4bc285f5f686010fd443d510e54,0x65217054170d0d48858be282e8a0bd602f9163e818f8a83a2a0f9403a500,0x8aa2f1ac6e1a86e3a8ee5a5e1430303430287eaa1eaa872aa1f28074a01f,0x86a442c5f0c174305eb017c8b1ec0c7c4c1d1307ca01d28079964cf8e506,0x4371d4772d2f0a18585a180c3f530f54c39530f9403a500fb2f0b82a0b86,0xba382f580be458fe063e2e0e8b83e500e9403ccb267c7283455178d6370d,0x697d6d6d2c0e1fab87aae1cab87ca01d2807d9585c1505c343522162f8e0,0xa1a91ea0c403d100fb3665e1585a1485c1505e3c3435239415695b96a5b9,0x4501e8407aa01e65e33a8d418506201e8807d9b32f0ac2d0a42e0a82f1e1,0xbc2b0b4290b82a0bc78686a4e0b1d82c7a0b1c82c7c0b1d02c7c511d1447,0x82c7a0b1c82c7c0b1d02c7c551d1547c501e8407aa01e65e33a8d419504c,0x89aa65e1585a1485c1505e3c343524cbc2b0b4290b82a0bc78686a4e0b1d,0x821da5a94a5c9525b3c343e3638a49b1b3470ac2d0a42e0a82e1a1e143c5,0x430ed0c3d430e50c3b4b5294b92a4b678687c6c7149b63a0876821ea0872,0x83a220f9c03a700f72c99f1ca0d1545e358dc350dc751dcb4bc285e5e6c7,0x72a21f38074e01fe5a17054170d0d48878be082e820bde02e91e3c838f88,0x3807b964cf8e5068aa2f1ac6e1a86e3a8ee5a5e142fafb6100876a21ea88,0xff290b82a0b8686a443c5f14174505ef01748f1f41c7c541d1507ce01d,0x283455178d6370d4371d4772d2f0a18181b08143b550f55439550f9c03a7,0x5c3435221e2f860ba182f780ba478f60e3e260e8983e700e9c03dcb267c7,0xb86a1b8ea3b9697850c2c2d84061da987aa61ca987ce01d3807f9785c150,0xc705d1c17bc05d23c7f071f170745c1f38074e01ee5933e3941a2a8bc6b1,0x2dcb4beb6b6d2070ed5c3d570e55c3e700e9c03fcac2e0a82e1a1a910f17,0x8f0d0d48f506601e9807f9b72f0ac2d0a42e0a82b1e1a1a91ca0ab4adcb5,0xa23a280fc203d700f72b19d46a0c283300f4c03fcdb97856168521705415,0x82e5e1585a1485c150563c343527078ec1e3d078e41e3e078e81e3e288e8,0x78ec1e3d078e41e3e078e81e3e2a8e8aa3e280fc203d700f72b19d46a0ca,0x1e2c4d572f0ac2d0a42e0a82b1e1a1a92e5e1585a1485c150563c3435270,0xc6b1b4691bc2b0b4290b82a0bc6c78686a472838561685217054170d0f0a,0xa82e5a5f1b1e1a1a930a0e358da348de1585a1485c1505e363c343523d41,0xbc6c78686a4d2838561685217054172d2f8d8f0d0d4995070ac2d0a42e0,0x38561685217054178d8f0d0d49c2b0b4290b82a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok36_38 : (verifyStream 36 18 34 0x20000000000000002000000000000000100000000000000010000000000000030000040000000000c00004000000000000800000000000000080000000000000004000000000000000400000000000000c0001000000000003000100000000000000100000000000000010000000000000000800000000000000080000000000000002000000000000000200000000000000008000000000000000800000000000000040000000000030002000000000000c0010000000003000000800000000000300040000000000c00002000000000000c0010000000000002021000000000000105000000000000008280000000000000414000000000000020a000000000000010500000000000000c2 0x300000000000000030000000000000000004000000000000000400000000000000240000000000000024000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffffff 0x30c01fff 0x30c01fff 0x75d71c28a5d759620830c2cb2491c7185103081005103081001 0x81e00000069800000000000001449c416380185103086 0x85f0000006d90000000000000154dd4573cd30b289207 cert36_38 0 0).isSome = true := by decide +kernel
def atlas7 : List AtlasEntry := [pat7_0, pat7_1, pat7_2, pat7_3, pat7_4, pat7_5, pat7_6, pat7_7, pat7_8, pat7_9, pat7_10, pat7_11, pat7_12, pat7_13, pat7_14, pat7_15, pat7_16, pat7_17, pat7_18, pat7_19, pat7_20, pat7_21, pat7_22, pat7_23, pat7_24, pat7_25, pat7_26, pat7_27, pat7_28, pat7_29, pat7_30, pat7_31, pat7_32, pat7_33, pat7_34, pat7_35, pat7_36, pat7_37, pat7_38]
set_option maxRecDepth 200000 in
def cov7Words : List Nat := [0xc95278687064a8164e0e08ea4e0e08ea2e48ca0e08aa0e088a0868240a01,0x182624574d4e4f0a18262c15058170d0e0cb482c0b8687065a8164f0d0e0,0xb2c5515c15058178b1c286090915c15058178b1c286090b154574d4e4f0a,0xbc6c747868706bac9525c1505e363a3c343835924b82a0bc6c747868706,0x6062a8ae5a5e9a9c9f16385094b050c9525c1505e363a3c343835d24b82a,0x103081001d56071b69961759551349140f38d30b289207185103081000d4,0x838d6370d4360deb6bcb4b6171b69961759551349140f38d30b289207185,0xbc6c78686e2eb8db4cb0bacaa89a48a079c69859449038c28818408016a3,0xa6585d65544d24503ce34c2ca2481c61440c20400f55c1c2b0b42e0a82c0,0x9c69859449038c2881840802693a38561685c15058178d8f0d0dc5e75c6d,0xaa89a48a079c69859449038c2881840802efbceb8db4cb0bacaa89a48a07,0x7185103081006d46462a8ae5a5e9a9c9f16385094b250fbceb8db4cb0bac,0x38d30b289207185103081007d56471b69961759551349140f38d30b28920,0x8c28818408046a3838d6370d4360deb6bcb4b6571b69961759551349140f,0x1c2b0a42e0a82c0bc6c78686e2eb8db4cb0bacaa89a48a079c6985944903,0xd8f0d0dc5e75c6da6585d65544d24503ce34c2ca2481c61440c20402755c,0xb0bacaa89a48a079c69859449038c2881840805693a38561485c15058178,0xfbceb8db4cb0bacaa89a48a079c69859449038c2881840805efbceb8db4c,0x1349140f38d30b28920718510308100cd46862a8ae9a9c9f16385094b450,0xb69961759551349140f38d30b28920718510308100dd56871b6996175955,0x9a48a079c69859449038c28818408076a3828d2370d4360deb6bcb4b6971,0x481c61440c20403f55c1c2d0a42e0a82c0bc6c78686e2eb8db4cb0bacaa8,0x3a385a1485c15058178d8f0d0dc5e75c6da6585d65544d24503ce34c2ca2,0x81840808efbceb8db4cb0bacaa89a48a079c69859449038c288184080869,0xaa2ba6a727c58e14252fbceb8db4cb0bacaa89a48a079c69859449038c28,0x13d56c71b69961759551349140f38d30b289207185103081012d46c6ca18,0xd4360deb6bcb4b6d71b69961759551349140f38d30b2892071851030810,0x86e2eb8db4cb0bacaa89a48a079c69859449038c288184080a6a3828d237,0x5544d24503ce34c2ca2481c61440c20405755c0c2d0a42e0a82c0bc6c786,0x449038c288184080b693a185a1485c15058178d8f0d0dc5e75c6da6585d6,0xa079c69859449038c288184080befbceb8db4cb0bacaa89a48a079c69859,0x1605e363c3437151c18aa2ba6a727c58e14252fbceb8db4cb0bacaa89a48,0x54160593e363c3437530b4290b82a0b02c9f1b1e1a1bab8561685217054,0xb8db4cb0bacaa89a48a079c69859449038c288184080c672838561685217,0xfbceb8db4cb0bacaa89a48a079c69859449038c288184080ce7a840fbce,0xc78686e303ef3ae36d32c2eb2aa2692281e71a61651240e30a206102035c,0x1b1e1a1ba985a1485c1505816cf8d8f0d0dd557070ac2d0a42e0a82c0bc6,0x65544d24503ce34c2ca2481c61440c20406f3951c2b0b4290b82a0b02d9f,0x6585d65544d24503ce34c2ca2481c61440c2040733d5207de75c6da6585d,0xf79d71b69961759551349140f38d30b28920718510308101de07de75c6da,0xac2d0a42e0a82c0bc6c78686eaa3a385616852170541605e363c3437181,0xcf5081f79d71b69961759551349140f38d30b28920718510308101ece507,0x40c20408381f79d71b69961759551349140f38d30b28920718510308101f,0xc15058178d8f0d0dd607de75c6da6585d65544d24503ce34c2ca2481c614,0xb4cb0bacaa89a48a079c69859449038c2881840810e72a2ae8e1585a1485,0xceb8db4cb0bacaa89a48a079c69859449038c288184081167aa40fbceb8d,0x686eb03ef3ae36d32c2eb2aa2692281e71a61651240e30a206102047c0fb,0x51349140f38d30b289207185103081024d83470ac2d0a42e0a82c0bc6c78,0xd65544d24503ce34c2ca2481c61440c20409764d2181f79d71b699617595,0x6da6585d65544d24503ce34c2ca2481c61440c20409b8607de75c6da6585,0x8607de75c]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_cov7 : (verifyCover atlas7 40 7 0x21000000000000005000000000000000280000000000000014000000000000000a00000000000000050000000000000042 0 0x7f 0x7f 0x0 0x5103081001 0x185103086 0x0 cov7Words 0 0).isSome = true := by decide +kernel

private theorem graph_context7 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v = 3)
    (no3 : ¬ cycleGraph 3 ⊑ G) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no5 : ¬ cycleGraph 5 ⊑ G) (no6 : ¬ cycleGraph 6 ⊑ G)
    (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G) : Context G := by
  refine ⟨cub, ?_⟩
  intro l len nd adj close
  simp only [List.mem_cons, List.not_mem_nil, or_false] at len
  have large : 3 ≤ l.length := by omega
  have cp := OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2.cycle_of_ring G l large nd adj close
  rcases len with h | h | h | h | h | h
  · exact no3 (h ▸ cp)
  · exact no4 (h ▸ cp)
  · exact no5 (h ▸ cp)
  · exact no6 (h ▸ cp)
  · exact no8 (h ▸ cp)
  · exact no16 (h ▸ cp)

private theorem even_order {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have h := G.even_card_odd_degree_vertices
  simpa only [cub, show Odd (3 : Nat) from ⟨1, rfl⟩, Finset.filter_true, Finset.card_univ] using h

theorem cubic_heptagon_lower38 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v = 3)
    (no3 : ¬ cycleGraph 3 ⊑ G) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no5 : ¬ cycleGraph 5 ⊑ G) (no6 : ¬ cycleGraph 6 ⊑ G)
    (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G)
    (has : cycleGraph 7 ⊑ G) : 38 ≤ Fintype.card V := by
  have hgt : 36 < Fintype.card V := by
    by_contra! hle
    have ctx := graph_context7 G cub no3 no4 no5 no6 no8 no16
    obtain ⟨copy⟩ := has
    let f0 (i : Nat) := copy ⟨i % 7, Nat.mod_lt _ (by decide)⟩
    have hf0_inj : ∀ ⦃i j⦄, i < 7 → j < 7 → f0 i = f0 j → i = j := by
      intro i j hi hj eq
      have val : i % 7 = j % 7 := congrArg Fin.val (copy.injective eq)
      simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using val
    have hf0_adj : ∀ e ∈ initSevenEdges, G.Adj (f0 e.1) (f0 e.2) := by
      intro e he
      simp only [initSevenEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact copy.toHom.map_adj (by decide)
    have r0 := buildInit_sound (by decide : 7 ≤ 64) hf0_inj hf0_adj (by simp) initSeven_ok
    obtain ⟨pat, hpat, g, ginj, gadj, gnadj⟩ :=
      verifyCover_sound ctx atlas7 _ _ _ _ _ _ _ _ _ _ _ _ _ f0 r0 ok_cov7
    simp only [atlas7, List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_0) ok36_0
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_1) ok36_1
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_2) ok36_2
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_3) ok36_3
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_4) ok36_4
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_5) ok36_5
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_6) ok36_6
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_7) ok36_7
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_8) ok36_8
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_9) ok36_9
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_10) ok36_10
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_11) ok36_11
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_12) ok36_12
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_13) ok36_13
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_14) ok36_14
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_15) ok36_15
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_16) ok36_16
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_17) ok36_17
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_18) ok36_18
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_19) ok36_19
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_20) ok36_20
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_21) ok36_21
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_22) ok36_22
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_23) ok36_23
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_24) ok36_24
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_25) ok36_25
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_26) ok36_26
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_27) ok36_27
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_28) ok36_28
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_29) ok36_29
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_30) ok36_30
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_31) ok36_31
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_32) ok36_32
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_33) ok36_33
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_34) ok36_34
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_35) ok36_35
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_36) ok36_36
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_37) ok36_37
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init7_38) ok36_38
  obtain ⟨m, hm⟩ := even_order G cub
  omega

end W3Fast

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1.H2 :=
  fun _ G _ _ cub no3 no4 no5 no6 no8 no16 has => W3Fast.cubic_heptagon_lower38 G cub no3 no4 no5 no6 no8 no16 has
