import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-! Proof of Erdos64.erdos_64.R1.H1.R1.H1.R2.H1.R1.H2.R1.H1:
    Every finite cubic graph containing a 6-cycle and avoiding C3, C4, C5, C8, C16
    has at least 32 vertices. Verified via chunked bitmask search certificates.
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
  if kind == 0 then 4 else if kind == 1 then 7 else 15

def witSt (kind : Nat) : Nat :=
  if kind == 0 then 3 else if kind == 1 then 6 else 14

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
  forbiddenRing : ∀ l : List V, l.length ∈ [3, 4, 5, 8, 16] → l.Nodup → l.IsChain G.Adj →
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
    (hu : u < k) (hlen_ok : steps + 2 ∈ [3, 4, 5, 8, 16])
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
    have hring_len : (ring.map f).length ∈ [3, 4, 5, 8, 16] := by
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
              have hlen_ok : witSt kind + 2 ∈ [3, 4, 5, 8, 16] := by
                unfold witSt; split <;> (try split) <;> decide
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


/- ### 9-pattern hexagon atlas and certificates for N = 30 -/
def pat_000_adj1 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14)], [])
def pat_000_adj2 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16)], [])
def pat_000_indep : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23)], [(12,14),(12,15),(12,16),(12,17),(12,20),(12,21),(12,22),(12,23),(13,14),(13,15),(13,16),(13,17),(13,20),(13,21),(13,22),(13,23),(14,16),(14,17),(14,18),(14,19),(14,22),(14,23),(15,16),(15,17),(15,18),(15,19),(15,22),(15,23),(16,18),(16,19),(16,20),(16,21),(17,18),(17,19),(17,20),(17,21),(18,20),(18,21),(18,22),(18,23),(19,20),(19,21),(19,22),(19,23),(20,22),(20,23),(21,22),(21,23)])
def pat_002 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(8,12),(11,12),(6,13),(6,14),(7,15),(7,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22)], [])
def pat_022 : AtlasEntry := (22, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(7,12),(10,12),(8,13),(11,13),(6,14),(6,15),(7,16),(8,17),(9,18),(9,19),(10,20),(11,21)], [])
def pat_222 : AtlasEntry := (21, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(9,12),(7,13),(10,13),(8,14),(11,14),(6,15),(7,16),(8,17),(9,18),(10,19),(11,20)], [])
def pat_100 : AtlasEntry := (22, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21)], [])
def pat_102 : AtlasEntry := (21, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(8,12),(11,12),(6,13),(7,14),(7,15),(8,16),(9,17),(10,18),(10,19),(11,20)], [])
def pat_122 : AtlasEntry := (20, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(7,12),(10,12),(8,13),(11,13),(6,14),(7,15),(8,16),(9,17),(10,18),(11,19)], [])
def fastAtlas : List AtlasEntry := [pat_000_adj1, pat_000_adj2, pat_000_indep, pat_002, pat_022, pat_222, pat_100, pat_102, pat_122]
def initSixEdges : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]
theorem initSix_ok : buildInit 6 initSixEdges [] = some (0x1100000000000000280000000000000014000000000000000a00000000000000050000000000000022, 0, 0x3f, 0x3f, 0x0, 0x103081001, 0x5103085, 0x0) := rfl
set_option maxRecDepth 200000 in
def coverWords : List Nat := [0x652ccd13a28484918227450c121514304754608ca48aa088a0868240a01,0x81008d81a0769e26c4b4e2c62689a0784a501c226c68e143049589a2711a,0x481c61440c2040233cb181a0769e26c4b534913cd30e40b2892071851030,0xe4525133101c824a2c60420c41401f60681da789b12d4d244e34c3d02ca2,0x69651240e30a206102011b0340e53c4d8969c58694363c0f8b1430474d3c,0x9a089c91879a59449038c2881840804679630340e53c4d896a68227a461c,0x4d8969c589142479c8a0a2661a39049458c0841882803ec0d0394f13625a,0x4679630340ed3c4d896a682279a61c91651240e30a206102011b0340ed3c,0x9458c0841882803ec0d03b4f13625a9a089c6987a459449038c288184080,0x30a20610200fb0340f13c2858969c58c4d1340f0949a79c8a0a266243904,0x9651240e30a20610200f9e58c0d03c4f0a1625aa268227a469871651240e,0x9a089e72469859449038c28818408036c0d03c4f0a1625aa268227246987,0x8b089f1a3850929848c4d13d8f03424244f0340e094943844e8a18232aa8,0x81e2689e1e25a7a682489a61c31651240e00a2061024640f1344f0f12d3,0xe00a2061023e40f1344f0f12d3d341238d31118b2892070051030812344b,0x18409190344f13c2c4b4e2c3c9089f1a3850929ea2682489c69831651240,0xca2481c01440c2048d12c20689e2785896989a092269e70c594490380288,0x289a092271a78c59449038028818408f90344f13c2c4b4c4d048e34f4462,0x50f30d38824a2c61c20c4140047c81e2689e1e2c4b4e2c227c68e1424a6,0x12d39349050f30d44824a2c61c20c4140047d12c20789a27878b12d45349,0x7089e0681c1293cc55441349138d18b2892070051030811b20789a27878b,0x1005103088d89a2761e068494c2460681da7078b12d2c8089e0681c12940,0xf1c62ca2480401440c2233c9189a2761e068494d3d245339030718b28920,0x84d3cc4915133901c62ca2480401440c21f62689d8781a12534c4914ce40,0x40c20401760681da789a27c4b4e2c62689d87470a125309189a2781a0684,0x207185103081005d22c60681da789a27c4b5445348d3ce40c2ca2481c614,0x239030718b289201005103084d81a0769e2689f12d5114ce34f49030b289,0x61440c20401760681da689e26c4b4e2c3c9189a2761d1c28494d3d55114d,0x289207185103081005d22c60681da689e26c4b5445348d30e40f2ca2481c,0x14d23903c718b289201005103084d81a0769a2789b12d5114ce34c4903cb,0x49038c28818408026c0d03b4f1344f8b12d38b189a2761d1c28494d31551,0x2ca2481c61440c20401348b181a0769e2689f1625aaa2a2691a798720594,0x89a472038c5944900802881841ec0d03b4f1344f8b12d55151338d3cc490,0xd89a2721e068494c2434a181a06860f1625a59018d1c28608e9a798b2a8a,0x401440c2233c9189a2721e06849513d241338d30718b289201005103088,0x1338d1c62ca2480401440c21f62689c8781a12544c4904ce34f1c62ca248,0x3d241339130718b289201005103088d89a2761e068494c2444a113cc4905,0xd8781a12534c4904ce44f1c62ca2480401440c2233c9189a2761e068494d,0x1628494c2422781a07c4a4d3cc4905133911c62ca2480401440c21f62689,0xf2462689e07c58a1255134123d134e30928b187203105001087d89a2781f,0x401440c21b62689e07c58a12551341231134e3c928b187203105001087c,0x2689c87470a1253090d2862689a07470a12144d3cc49341550e1c62ca248,0x27c4b544134913ce34c2ca2481c61440c20401760681ca789a27c4b4e2c6,0x729e2689f12d5104ce44f48d30b289207185103081005d22c60681ca789a,0x2c3c9189a2721d1c2849513d55104d238d30718b289201005103084d81a0,0x89e26c4b5441349130e34f2ca2481c61440c20401760681ca689e26c4b4e,0x1a0729a2789b12d5104ce44c48d3cb289207185103081005d22c60681ca6,0x8b12d38b189a2721d1c2849513155104d238d3c718b289201005103084d8,0x9e2689f1625aaa0a2692279871a59449038c28818408026c0d0394f1344f,0x394f1344f8b12d5505133913cc48d2ca2481c61440c20401348b181a072,0x344ec3a385092984889422798b2a8289a471a38c5944900802881841ec0d,0x3e25aa209a469e72261651240e30a20610200bb0340ed3c4d13e25a71631,0xb4f1344f896a882671a7a489859449038c2881840802e91630340ed3c4d1,0x61e48c4d13b0e8e1424a69eaa882691c89838c59449008028818426c0d03,0x4f13625aa209a469872279651240e30a20610200bb0340ed344f13625a71,0xd03b4d13c4d896a882671a62489e59449038c2881840802e91630340ed34,0x58969c58c4d13b0e8e1424a698aa882691c89e38c59449008028818426c0,0xf1344f8b12d55051348d3cc3912ca2481c61440c20401360681da789a27c,0x1da789a27c5896aa82899c69e62489651240e30a206102009a458c0d03b4,0x424a61231344f0340ca4d3cc5954144d23911c62ca2480401440c20f6068,0x489a61c31651240e00a20610226c0d03c4d13c2878969c58c4d13e2c68e1,0xa0a1c89a62431651240e00a2061022691630340f1344f0a1e25a7aa9a0a2,0x4a7acaa682891c89a60c594490380288184087b0340f1344f0a1e25a7aa9,0x70c594490380288184089b0340d13c4f0a1625a7161e48c4d13e2c68e142,0x269e90c594490380288184089a458c0d0344f13c28589698aa682892269e,0xa9a0a2472269e31651240e00a2061021ec0d0344f13c28589698aa682872,0x89207185103081003d81a0789a27850f1625a71631344f8b1a38509298b2,0x51240e30a206102007a458c0d03c4d13c2878b12d59341551244d3cc38b2,0xca2481c61440c20400334c181a0789a27850f1625ab2682aa1c89a798916,0x759341551238d44f30b289207185103081000d1305d64d055448e44d3cc2,0x7185103081000d13c5d64d055448e44d30f2ca2481c61440c20400334f1,0x64d055448e44d18b2892070051030810338d1759341551238d44c3cb2892,0x5103081033910f31759341550e4913462ca2481c01440c2040d2343cc5d,0x550e48d4462ca2481c01440c2040d2443cc5d64d055448e35118b2892070,0x3080d53844d3cc5d64d055448e1c62ca2480401440c20350e0f31759341,0x43921c62ca2480401440c2035121134f31759341455238718b2892010051,0x34141134f31759341454e48718b289201005103080d54844d3cc5d64d055,0x81c62ca2420401440c0d35048e44d3cc5d64d055420718b2890810051030,0x48e44d3cc5d64d051520718b289081005103034151239134f3175904d550,0x62ca0c2040144035901239134f3175904d45481c62ca2420401440c0d354,0x39134f3165d340920718b283081005100d74055448e44d3cc5d64d02481c,0x3081005100d74c55448e44d3cc5d64132481c62ca0c20401440359315512,0x44d3cc5d628920718b103081005033161551239134f3165d04c920718b28,0x1005033171341551239134c3d758a2481c62c40c2040140cf584d055448e,0x3d65ca2481c62c40c2040140cf5c4d055448e44d3cc59728920718b10308,0x1d2305d64d055448e44d3cc2ca2481c61440c20400738c1341551239134c,0x2ca2481c61440c20400738f1759341550e49134f30b28920718510308100,0x1759341550e49134c3cb289207185103081001d23c5d64d055448e44d30f,0x2481c01440c2041d5343cc5d64d055448e44d18b2892070051030810750d,0xd64d055448e35118b289207005103081075110f3175934145523913462ca,0x401440c20740e0f31759341455238d4462ca2481c01440c2041d5443cc5,0x904d551238718b289201005103081d33844d3cc5d64d055448e1c62ca248,0x103081d34844d3cc5d64d05543921c62ca2480401440c2074121134f3175,0xd055420718b289081005103075941134f3175904d550e48718b289201005,0x75951239134f3165d34155081c62ca2420401440c1d75048e44d3cc5d64,0x481c62ca2420401440c1d75448e44d3cc5d64d051520718b289081005103,0x55448e44d3cc5d64d02481c62ca0c2040144073101239134f3165d34145,0xc62ca0c2040144073131551239134c3d759340920718b283081005101cf4,0x239134c3d75904c920718b283081005101cf4c55448e44d3cc5d64132481,0xc40c2040141d1584d055448e44d3cc5d628920718b103081005073561551,0xe44d3cc59728920718b103081005073571341551238d44f31758a2481c62,0x5103081002d341551238d44f3165ca2481c62c40c2040141d15c4d055448,0x1759341551239134f30b28920718]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_cover : (verifyCover fastAtlas 79 6 0x1100000000000000280000000000000014000000000000000a00000000000000050000000000000022 0 0x3f 0x3f 0x0 0x103081001 0x5103085 0x0 coverWords 0 0).isSome = true := by decide +kernel

theorem init_000_adj1 : buildInit pat_000_adj1.1 pat_000_adj1.2.1 pat_000_adj1.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000001080000000000000004000000000000040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0xffffff, 0x5fff, 0xfff, 0x2cb28a2492081c71861440c2040103081001, 0xc00e59449038c005103085, 0x5d54d13cd2ca2481c6) := rfl
def pat_000_adj1_0 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,16),(14,22)], [])
theorem init_000_adj1_0 : buildInit pat_000_adj1_0.1 pat_000_adj1_0.2.1 pat_000_adj1_0.2.2 = some (0x800000000000000480000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000401080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0xffffff, 0x415fff, 0x5fff, 0x2cb28a2492081c71861440c2040103081001, 0xe00000000c00c00e59449038c005103085, 0x160105d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_0 : List Nat := [0x216e405c0d458926f37a5a96c1d0781a4b9ca5a09171c85b4f0340cf5240,0x368f235950d4b8c92d924ab212d410b7202e06aaa1a971925b24956425a8,0xb28b9322d4d0b4242dc80ab202b4651a33494d52536208569294a4a5d2e8,0x9bcde96a5b0741e069ae76968245c7216d3c0d033d4d018332a0ccb1932d,0x24be492ad84b5042dc80b81aaa86a5c6497c9255b096a085b90170351624,0x90b7602ad80ad19468cd2d354b4d88615a4a5292954be0da3c8d654352e3,0x50905e4f4350e83c0d85a5a9781d94160dca8372c65cb6ca2e4c8b5342f0,0x242e420a9082e240a8902e0705958922e120a8482f27a1a8741e06c2c241,0xa8502e840aa102d8685b55092e090b9082a420b8902a240b81c1695424b8,0x70a89c2e030b1102e280a8a02f080ac202d200b05d9c322d420b1082e140,0x62]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_0 : (verifyStream 30 11 24 0x800000000000000480000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000401080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0xffffff 0x415fff 0x5fff 0x2cb28a2492081c71861440c2040103081001 0xe00000000c00c00e59449038c005103085 0x160105d54d13cd2ca2481c6 cert30_000_adj1_0 0 0).isSome = true := by decide +kernel
def pat_000_adj1_1 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,16),(14,23)], [(14,22)])
theorem init_000_adj1_1 : buildInit pat_000_adj1_1.1 pat_000_adj1_1.2.1 pat_000_adj1_1.2.2 = some (0x4800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000801080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x815fff, 0x5fff, 0x2cb28a2492081c71861440c2040103081001, 0x38000000000c00c00e59449038c005103085, 0x170105d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_1 : List Nat := [0x216ec05c0d458b26b37a5a96c1d0781a4b9ca5a09171d85b4f0340cf5240,0x368f235950d4b8c92d924ab212d410b7602e06aaa1a971925b24956425a8,0x4c8a5342d090b7202ac80ad194781a334a1552856a01588215a4a5292968,0xa5a96c1d0781a6b9da5a09171d85b4f0340cf534060cca8332ce4cb6ca2e,0x24ab612d410b7602e06aaa1a971925f24956c25a8216ec05c0d458b26b37,0x80ad194781a334a1552856a01588615a4a5292978368f235950d4b8c92f9,0x350e83c0d85a5a9681d94160dca8372ce5cb6ca2e4c8a5342f090b7602ad,0x82e240a8902e0705958b22e120a8482b27a1a8741e06c2c2415090564f4,0xaa102d8685b55092e190b9082a420b8902a240b81c1695424b8642e420a9,0x30b1102e280a8a02f080ac202d600b05d9c722d420b1082e140a8502e840,0x6270a89c2e0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_1 : (verifyStream 30 11 24 0x4800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000801080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x815fff 0x5fff 0x2cb28a2492081c71861440c2040103081001 0x38000000000c00c00e59449038c005103085 0x170105d54d13cd2ca2481c6 cert30_000_adj1_1 0 0).isSome = true := by decide +kernel
def pat_000_adj1_2 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,16)], [(14,22),(14,23)])
theorem init_000_adj1_2 : buildInit pat_000_adj1_2.1 pat_000_adj1_2.2.1 pat_000_adj1_2.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000001080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x4000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x15fff, 0x1fff, 0x2cb28a2492081c71861440c2040103081001, 0xc00c00e59449038c005103085, 0x105d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_2 : List Nat := [0x8ba4a2a928ba1e0681d161736cde37a5a9741e069292039b66f0bc0d0339,0x5b28174a0552816a00588015b5ca12b284b6842e4a0a9282f0781c169521,0x34d4d0184c2f2c0acb02f0c0ac302f280b1002e800b41b934b0552c171a0,0x725054941783c0e0b4b90c5d2d154b4550f0340e8b0b9b66f1bd2d4ba0f0,0x4005a0dc9a582a960b8d02f940ba502a940b5002c400adae50959425b421,0x6a1d0781b2a4c8d2d4bc0d03b282c2617960565817860561815940598017,0x648ae902da40b819aa4815c8b1690c5c5a16a805c0d03615121c9b2789e8,0xbcb2ab2caac8b2e168bc482e820b81a06c4f9080ad402b4092e8c8aa322d,0xa8c8b5922bac0b6b02e066a9605722c5a43171685aa0170340d85548605a,0x21816af2caacb2ab22cb85a2f160ba182e0681b13e4202b500ad024ba322,0xe5488b8b42a2d0b4942f120ba082d500ac2c62178ca5632970ba8f235959,0xb0cbc652b194b3252d4791acbb2a5aca95d225ad0970b458821683c0d033,0x564a178885a22160b931205a08166805943178a4562916c44540db58c42c,0xc0d03615131364726c9e27a1a8741e06cac10170d85d8617218548617928,0xaf402b4192e9c8aa722de48ae902da40a819aa4815c9b1790c547a16e805,0x5ba0170340d8554c607abcf2ab3caac9b2e1e8ac482a820b81a06c4f9180,0x3e4602bd00ad064ba722a9c8b7922bac0b6b02a066a9605726c5e43151e8,0x9ca5672970ba8f2359593181eaf3caacf2ab26cb87a2b160aa182e0681b1,0x950f458821683c0d033e5488b8f42a3d0b4942b120aa082dd00ac2c6617,0x566916cc45c0db58cc2db0cbce52b394b7252d4791ac9b3a5ace95d225bd,0xd8558617218548617928564a179885a62160b931205a0816e805b43179a4,0x49cb9122a448be602b980b81a06c4f5160726c9e27a1a8741e06cac10171,0x374350f0340e8b0a8c0d12154485a6017a368ea370f4350f0340dc99272a,0x855606088a8222c608aa082ca2cb8132c90cbe212b884b6212ad3614d585,0x630c5504165165c0996c865f3095cc25b309569b0a6ac29ba1a8781a0745,0xaa20eb0a12e828aa0a2ca7a1a8781a066ad0d43c0d03a2c2d30304c54131,0x43c0d03a2c2c48d5883594457916564597824560916640558f0340cf9883,0x45b901763c0d033e621ea887ac684ba1a2a868b69a87a1e06819ab6c0d0d,0xba1a8781a066ca3834350f0340e8b0b1275621d6d115e4d959365e191586,0xf1815c605b18174350f0340cd95701426b802aa00ab1912f840ae102d840,0xea509ae00aa802ac144b1912e86a1e06819b34e0284d70055401563225,0x190c2a430b9282a4a0bc1e0705c9803aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_2 : (verifyStream 30 21 24 0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000001080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x4000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x15fff 0x1fff 0x2cb28a2492081c71861440c2040103081001 0xc00c00e59449038c005103085 0x105d54d13cd2ca2481c6 cert30_000_adj1_2 0 0).isSome = true := by decide +kernel
def pat_000_adj1_3 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,17),(14,22)], [(12,16)])
theorem init_000_adj1_3 : buildInit pat_000_adj1_3.1 pat_000_adj1_3.2.1 pat_000_adj1_3.2.2 = some (0x800000000000000480000000000000004000000000000000400000000000000020000000000000002000000000000001100000000000000010000000000000000800000000000401080000000000000004000000000000240400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x10000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x425fff, 0x5fff, 0x2cb28a2492081c71861440c2040103081001, 0xe00000030000c00e59449038c005103085, 0x160115d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_3 : List Nat := [0x616e405c0d458926f37a5a96c1d0781a4b9ca5e09151c85b4f0340cf5244,0x368d235950d4a8c92d924ab212d430b7202e06aaa1a951925b24956425a8,0xb28b9322d4d0b4242dc80ab202b4651a13494d52536208569294a4a5d2e8,0x9bcde96a5b0741e069ae7697824547216d3c0d033d4d118332a0ccb1932d,0x24be492ad84b50c2dc80b81aaa86a546497c9255b096a185b90170351624,0x90b7602ad80ad194684d2d354b4d88615a4a5292954be0da348d654352a3,0x50905e4f4350e83c0d85a5a9781d94560dca8372c65cb6ca2e4c8b5342f0,0x242e420a9082e240a8902e0705958922e120a8482f27a1a8741e06c2c241,0xa8502e840aa102d8685b55092e090b9082a420b8902a240b81c1695424b8,0x70a89c2a030b1102e280a8a02f080ac202d200b05d8c322d420b1082e140,0x62]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_3 : (verifyStream 30 11 24 0x800000000000000480000000000000004000000000000000400000000000000020000000000000002000000000000001100000000000000010000000000000000800000000000401080000000000000004000000000000240400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x10000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x425fff 0x5fff 0x2cb28a2492081c71861440c2040103081001 0xe00000030000c00e59449038c005103085 0x160115d54d13cd2ca2481c6 cert30_000_adj1_3 0 0).isSome = true := by decide +kernel
def pat_000_adj1_4 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,17),(14,23)], [(12,16),(14,22)])
theorem init_000_adj1_4 : buildInit pat_000_adj1_4.1 pat_000_adj1_4.2.1 pat_000_adj1_4.2.2 = some (0x4800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000001100000000000000010000000000000000800000000000801080000000000000004000000000000240400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000040000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x825fff, 0x5fff, 0x2cb28a2492081c71861440c2040103081001, 0x38000000030000c00e59449038c005103085, 0x170115d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_4 : List Nat := [0x616ec05c0d458b26b37a5a96c1d0781a4b9ca5e09151d85b4f0340cf5244,0x368d235950d4a8c92d924ab212d430b7602e06aaa1a951925b24956425a8,0x4c8a5342d090b7202ac80ad194781a134a1552856e01588215a4a5292968,0xa5a96c1d0781a6b9da5e09151d85b4f0340cf534460cca8332ce4cb6ca2e,0x24ab612d430b7602e06aaa1a951925f24956c25a8616ec05c0d458b26b37,0x80ad194781a134a1552856e01588615a4a5292978368d235950d4a8c92f9,0x350e83c0d85a5a9681d94560dca8372ce5cb6ca2e4c8a5342f090b7602ad,0x82e240a8902e0705958b22e120a8482b27a1a8741e06c2c2415090564f4,0xaa102d8685b55092e190b9082a420b8902a240b81c1695424b8642e420a9,0x30b1102e280a8a02f080ac202d600b05d8c722d420b1082e140a8502e840,0x6270a89c2a0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_4 : (verifyStream 30 11 24 0x4800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000001100000000000000010000000000000000800000000000801080000000000000004000000000000240400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000040000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x825fff 0x5fff 0x2cb28a2492081c71861440c2040103081001 0x38000000030000c00e59449038c005103085 0x170115d54d13cd2ca2481c6 cert30_000_adj1_4 0 0).isSome = true := by decide +kernel
def pat_000_adj1_5 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,17)], [(12,16),(14,22),(14,23)])
theorem init_000_adj1_5 : buildInit pat_000_adj1_5.1 pat_000_adj1_5.2.1 pat_000_adj1_5.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000001100000000000000010000000000000000800000000000001080000000000000004000000000000240400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x4000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000c0000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x25fff, 0x1fff, 0x2cb28a2492081c71861440c2040103081001, 0x30000c00e59449038c005103085, 0x115d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_5 : List Nat := [0x8ba4a2a928ba1e0681d161736cde37a5a9741e069292239b66d0bc0d0339,0x5b28174a0552816e00598015b5ce12b384b6842e4a0a9282b0781c169523,0x34d4d1184c2f3c0acf02f1c0ac702f280b1002f800b41b934f0553c151a0,0x725054941583c0e0b4b91c5d2d154b4550f0340e8b0b9b66f1bd2d4ba0f0,0xc005a0dc9a782a9e0a8d02f940ba502a940b7002cc00adae70959c25b421,0x6a1d0781b2a4c8d2d4bc0d03b28ac26179e05678178e0563815940598017,0x648ae902da40b819aa4815c8f1691c5c5a16b805c0d03615121c9b2789e8,0xbcb2ab2caac8f2a168bc482f820b81a06c4f9080adc02b4092e8c8aa322d,0xa8c8b5922bac0b6b02e066a9605723c5a47171685ae0170340d85548605a,0x21816af2caacb2ab23ca85a2f160be182e0681b13e4202b700ad024ba322,0xe5488b8b42a2d0b4942f120be082d700ac2c62178ca5632970ba8d235959,0xf0cbc652b194b3252d4691acbb2a5aca95d225ad0970b459821683c0d033,0x564a178885a22160b931605a18166805943178e4563916c44540db58c42c,0xc0d03615131364726c9e27a1a8741e06cac30150d85f8617218548617928,0xafc02b4192e9c8aa722de48ae902da40a819aa4815c9f1791c547a16f805,0x5be0170340d8554c607abcf2ab3caac9f2a1e8ac482b820b81a06c4f9180,0x3e4602bf00ad064ba722a9c8b7922bac0b6b02a066a9605727c5e47151e8,0x9ca5672970ba8d2359593181eaf3caacf2ab27ca87a2b160ae182e0681b1,0x950f459821683c0d033e5488b8f42a3d0b4942b120ae082df00ac2c6617,0x567916cc45c0db58cc2df0cbce52b394b7252d4691ac9b3a5ace95d225bd,0xd8578617218548617928564a179885a62160b931605a1816e805b43179e4,0x48cb9122a448be202b880b81a06c4f5060726c9e27a1a8741e06cac30151,0x374350f0340e8b0a8c0d12154485a2017a368ea330f4350f0340dc99232a,0x855606088a8222ce08aa182ca2cb8132c90cbe212b884b6212ad3e14d785,0x670c550c165165c0996c865f3095cc25b309569f0a6bc29ba1a8781a0745,0xaa20eb0a12e828aa0a2ca7a1a8781a066ad0d43c0d03a2c2d30304c54131,0x43c0d03a2c2448d588359c45791e5647978245609166c0578f0340cf9883,0x45bb017e3c0d033e621ea887ac684ba1a2a868b69a87a1e06819ab6c0d0d,0xba1a8781a066ca3834350f0340e8b091275621d6f115e4f9593e5e191586,0xf1815c605b18174350f0340cd95701426b802aa00ab1b12f840ae102d840,0xea509ae00aa802ac1c4b1b12e86a1e06819b34e0284d70055401563625,0x191c2a470b9282a4a0ac1e0705c9803aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_5 : (verifyStream 30 21 24 0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000001100000000000000010000000000000000800000000000001080000000000000004000000000000240400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x4000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000c0000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x25fff 0x1fff 0x2cb28a2492081c71861440c2040103081001 0x30000c00e59449038c005103085 0x115d54d13cd2ca2481c6 cert30_000_adj1_5 0 0).isSome = true := by decide +kernel
def pat_000_adj1_6 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,20),(14,24),(20,18)], [(12,16),(12,17)])
theorem init_000_adj1_6 : buildInit pat_000_adj1_6.1 pat_000_adj1_6.2.1 pat_000_adj1_6.2.2 = some (0x40000000000000000800000000000000080000000000000004000000000000041400000000000000020000000000001002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000001040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x145fff, 0x105fff, 0xe2cb28a2492081c71861440c2040103081001, 0xc01400000c00e59449038c005103085, 0x120000000180145d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_6 : List Nat := [0x685958332c50cb9322d508b51e0681a2b06658a1972645aa116a3c0d0341,0xf0340cd9a4a2b140ba1a8781a0745858405908ba682a9a0b6402e8741e0,0x1432e4c8b5422d4781a0682c329799258c5144245d09179a8566a1532052,0x40b45029140ba1a8781a0745896422e9a0aa682d900ba1d0781a17160ccb,0x1a4a2a850a2142b1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_6 : (verifyStream 30 9 25 0x40000000000000000800000000000000080000000000000004000000000000041400000000000000020000000000001002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000001040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x145fff 0x105fff 0xe2cb28a2492081c71861440c2040103081001 0xc01400000c00e59449038c005103085 0x120000000180145d54d13cd2ca2481c6 cert30_000_adj1_6 0 0).isSome = true := by decide +kernel
def pat_000_adj1_7 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,20),(14,24),(20,19)], [(12,16),(12,17),(20,18)])
theorem init_000_adj1_7 : buildInit pat_000_adj1_7.1 pat_000_adj1_7.2.1 pat_000_adj1_7.2.2 = some (0x40000000000000000800000000000000080000000000000004000000000000081400000000000010020000000000000002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000001040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x4000000000000000000000000000000100000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x185fff, 0x105fff, 0xe2cb28a2492081c71861440c2040103081001, 0xc50000000c00e59449038c005103085, 0x130000000180145d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_7 : List Nat := [0x685958372c51cb9322d508b51e0681a2b06e58a3972645aa116a3c0d0341,0xf0340cd9a5a2b140ba1a8781a0745858405908ba682a9a0b6c02e8741e0,0x1472e4c8b5422d4781a0682c32979b259c5144245d09179a8566a1532052,0x40b45029140ba1a8781a0745896422e9a0aa682db00ba1d0781a17160dcb,0x1a5a2a850a2142b1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_7 : (verifyStream 30 9 25 0x40000000000000000800000000000000080000000000000004000000000000081400000000000010020000000000000002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000001040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x4000000000000000000000000000000100000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x185fff 0x105fff 0xe2cb28a2492081c71861440c2040103081001 0xc50000000c00e59449038c005103085 0x130000000180145d54d13cd2ca2481c6 cert30_000_adj1_7 0 0).isSome = true := by decide +kernel
def pat_000_adj1_8 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,20),(14,24)], [(12,16),(12,17),(20,18),(20,19)])
theorem init_000_adj1_8 : buildInit pat_000_adj1_8.1 pat_000_adj1_8.2.1 pat_000_adj1_8.2.2 = some (0x40000000000000000800000000000000080000000000000004000000000000001400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000001040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0xc000000000000001000000000000000100000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x105fff, 0x5fff, 0xe2cb28a2492081c71861440c2040103081001, 0xc00000000c00e59449038c005103085, 0x180145d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_8 : List Nat := [0x3090b6842e1a0a8682e040a8102e0705958342a0d0ba1a8781a074585650,0x7433550cd79905c0d555604404ac242da10b8682a1a0b8102a040b81c165,0x681d1617202b8262a098b2d02ea80aaa02e0ccb91a46bcb4237020d4083,0x45857504404ac242da10b8682a1a0b8102a040b81c17260d0a8342e86a1e,0xb81c1657090b6842e1a0a8682e0c0a8302e0705958342a0d0ba1a8781a07,0x60d41837433550cd79905c0d555604c04bc242da10b8682a1a0b8302a0c0,0x2e86a1e0681d1617202b8262a098b2d02ea80aaa02e0ccb91a46b4b42370,0xa93230b42f03514c04bc242da10b8682a1a0b8302a0c0b81c17260d0a834,0x165405c0d03416921b846aa11aba5a97819e9e90d24370340f4b52f0be2c,0x12a844ac202bd612ec84ba322a8c8ba902ca40a419b34845e22175205948,0x450bc652e124bb092d4791a46ba88a178ca5c24976125a8f2348d6504861,0x1a46b28a421015c8056a4a5b4897464551916a245cc215c1053041703364,0x29820b819b22285e32970b25d8c96a3c8d235d4450bc652e164bb192d479,0x501c206b081b41e072525080aec02b5252dac4ba322a8c8b5122e630ae08,0x8222d208ad242ea10b2202d0781a72906599096a84592116c405c0d03453,0xb2282f100b4402b8a906599096a84592116c405c0d03412444b2212e088a,0x3230b4142f210ba482e420b4502c200b81c1766418b84a2a128b4842f1a0,0xb80b81a0682d243709d5427574b52f033d3d31364726c9e27a1e0681f165,0x508958c057ac25f90974e455391752059481483367908bc442ea40b2902c,0x179ca5424956125a8f2348d7511c2f394a8492ac24b51e4691aca098c225,0x8d6514c4602b900af494b6912e9c8aa722dc48b9842b860a6182a066c88e,0xc1503364470bce52a164ab192d4791a46ba88e179ca542c956325a8f234,0x3840d6103683c0e4a6a3015d8057a4a5b58974e4553916e245cc615c3053,0x45a4115a485542164405a0f034a521cb7212f508b6422d980b81a068a6a0,0x505e6016980571521cb7212f508b6422d980b81a0682488964425c111504,0xe168285642174905484178a058c0170382ecc87170945425179085e7416c,0x34a6242a890ad202ba432a90cb51e4691ae9ab0e4d93c4f43c0d03e2ca64,0xa5d4791a46b27ac34465e229588a548895a485c2217430550c164405a0f0,0xcf52586432b818aa062ba112a844b6122e86a1e074589a432a90cb55e96,0x4172105484178405610170340e0b530655419562015ec295b0a58c21483c,0xa0705a9832aa0cab100af634ad8d2c610a41e067a9ac30325c0615a105a8,0xab0d21954865a8f2348d658192e030ad182d460b9182a460bc202b080b81,0x2d058b84a2a128b81a07a1e1766056a815ae116ba432a90cb51e4691aea,0x170185406162205d0d4360e8b11ae0d21954865a8f2348d65d032b40cb54,0xa7070c8b61229848bc222b088b8082a020ba1a8781b12ae0b09174185506,0xb170945425170340f4372600eb088ac502b8032a00cb02028c781a0744d9,0xa0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_8 : (verifyStream 30 20 25 0x40000000000000000800000000000000080000000000000004000000000000001400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000001040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0xc000000000000001000000000000000100000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x105fff 0x5fff 0xe2cb28a2492081c71861440c2040103081001 0xc00000000c00e59449038c005103085 0x180145d54d13cd2ca2481c6 cert30_000_adj1_8 0 0).isSome = true := by decide +kernel
def pat_000_adj1_9 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,21),(14,24),(21,18)], [(12,16),(12,17),(12,20)])
theorem init_000_adj1_9 : buildInit pat_000_adj1_9.1 pat_000_adj1_9.2.1 pat_000_adj1_9.2.2 = some (0x40000000000000000800000000000000080000000000000414000000000000000400000000000000020000000000002002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000002040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x245fff, 0x205fff, 0xe2cb28a2492081c71861440c2040103081001, 0x30001500000c00e59449038c005103085, 0x4800000000180155d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_9 : List Nat := [0x685948332c50cb9322dd08bd1e0681a2906658a1972645ba117a3c0d0341,0xf0340cd8a4a2b1c0ba1a8781a0745858405908ba682a9a0b6402a8741e0,0x1432e4c8b7422f4781a0682c369799258c5144245d09179a8566a1536052,0xc0b470291c0ba1a8781a0745896422e9a0aa682d900aa1d0781a17120ccb,0xa4a2a850a2142b1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_9 : (verifyStream 30 9 25 0x40000000000000000800000000000000080000000000000414000000000000000400000000000000020000000000002002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000002040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x245fff 0x205fff 0xe2cb28a2492081c71861440c2040103081001 0x30001500000c00e59449038c005103085 0x4800000000180155d54d13cd2ca2481c6 cert30_000_adj1_9 0 0).isSome = true := by decide +kernel
def pat_000_adj1_10 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,21),(14,24),(21,19)], [(12,16),(12,17),(12,20),(21,18)])
theorem init_000_adj1_10 : buildInit pat_000_adj1_10.1 pat_000_adj1_10.2.1 pat_000_adj1_10.2.2 = some (0x40000000000000000800000000000000080000000000000814000000000000000400000000000020020000000000000002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000002040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x40000000000000000100000000000000000000000000000200000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x285fff, 0x205fff, 0xe2cb28a2492081c71861440c2040103081001, 0x30054000000c00e59449038c005103085, 0x4c00000000180155d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_10 : List Nat := [0x685948372c51cb9322dd08bd1e0681a2906e58a3972645ba117a3c0d0341,0xf0340cd8a5a2b1c0ba1a8781a0745858405908ba682a9a0b6c02a8741e0,0x1472e4c8b7422f4781a0682c36979b259c5144245d09179a8566a1536052,0xc0b470291c0ba1a8781a0745896422e9a0aa682db00aa1d0781a17120dcb,0xa5a2a850a2142b1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_10 : (verifyStream 30 9 25 0x40000000000000000800000000000000080000000000000814000000000000000400000000000020020000000000000002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000002040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x40000000000000000100000000000000000000000000000200000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x285fff 0x205fff 0xe2cb28a2492081c71861440c2040103081001 0x30054000000c00e59449038c005103085 0x4c00000000180155d54d13cd2ca2481c6 cert30_000_adj1_10 0 0).isSome = true := by decide +kernel
def pat_000_adj1_11 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,21),(14,24)], [(12,16),(12,17),(12,20),(21,18),(21,19)])
theorem init_000_adj1_11 : buildInit pat_000_adj1_11.1 pat_000_adj1_11.2.1 pat_000_adj1_11.2.2 = some (0x40000000000000000800000000000000080000000000000014000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000002040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0xc0000000000000000100000000000002000000000000000200000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x205fff, 0x5fff, 0xe2cb28a2492081c71861440c2040103081001, 0x30000000000c00e59449038c005103085, 0x180155d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_11 : List Nat := [0x3190b6842e1a0a8682e040a8102e0705958342a0d0ba1a8781a074585654,0x7433550cd79905c0d454604404ac642da10b8682a1a0b8102a040b81c165,0x681d1617202b8222a088b2d02ea80aaa02e0ccb91a46bcb4237020d4083,0x45857544404ac642da10b8682a1a0b8102a040b81c17260d0a8342e86a1e,0xb81c1657190b6842e1a0a8682e0c0a8302e0705958342a0d0ba1a8781a07,0x60d41837433550cd79905c0d454604c04bc642da10b8682a1a0b8302a0c0,0x2e86a1e0681d1617202b8222a088b2d02ea80aaa02e0ccb91a46b4b42370,0xa93230b42f03554c04bc642da10b8682a1a0b8302a0c0b81c17260d0a834,0x165405c0d03416921b846aa11aba5a96819e9e90d24370340f4b52f0be2c,0x12a844ac202bd612ec84ba322a8c8bab02cac0a419b34845622175605958,0x450ac652e124bf092d4791a46ba88a158ca5c2497e125a8f2348d6504861,0x1a46b28a421015c8056a5a5b4897464551916a245dc215c1053041703364,0x29820b819b22285632970b25f8c96a3c8d235d4450ac652e164bf192d479,0x501c206b081b41e072525080aec02b52d2dac4ba322a8c8b5122ee30ae08,0x8222d208ad242fa10b2602d0781a72906599096e84592116c405c0d03453,0xb2282f100b4402b8a906599096e84592116c405c0d03412444b2212e088a,0x3230b4342f210ba482e420b4502c200b81c1766418b85a2a168b4842b1a0,0xb80b81a0682d243709d5427574b52d033d3d31364726c9e27a1e0681f165,0x508958c057ac25f90974e455391756059581483367908ac442eac0b2b02c,0x159ca542495e125a8f2348d7511c2b394a8492bc24b51e4691aca098c225,0x8d6514c4602b900af4b4b6912e9c8aa722dc48bb842b860a6182a066c88e,0xc1503364470ace52a164af192d4791a46ba88e159ca542c95e325a8f234,0x3840d6103683c0e4a6a3015d8057a5a5b58974e4553916e245dc615c3053,0x45a4115a485742164c05a0f034a521cb7212fd08b6422d980b81a068a6a0,0x505e6016980571521cb7212fd08b6422d980b81a0682488964425c111504,0xe168685642174905484178a058c0170382ecc87170b4542d17908567416c,0x34a6242a890ad602be432b90cb51e4691ae9ab0e4d93c4f43c0d03e2ca64,0xa5d4791a46b27ac344e5e229588a548895a48542217c30570c164c05a0f0,0xcf52582432b818aa062be112b844b6322e86a1e074589e432b90cb55e96,0x4172105484178405610170340e0b530655419562015ec295b0a59c214834,0xa0705a9832aa0cab100af634ad8d2ce10a41a067a9ac30325c0615a105a8,0x8b0f2195c865a8f2348d658192e030ad182d460b9182a460bc202b080b81,0x2d058b84a2a128b81a07a1e1766056a815ae116be432b90cb51e4691aea,0x170185406162605d0d4360e8b11ae0f2195c865a8f2348d65d032b40cb54,0xa7058c8a6322f048bc222b088b8082a020ba1a8781b128e0b1917c185706,0xb170945425170340f4372600eb088ac702b8032a00cb02028c781a0744d9,0xa0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_11 : (verifyStream 30 20 25 0x40000000000000000800000000000000080000000000000014000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000001001080000000000000004000000000002040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0xc0000000000000000100000000000002000000000000000200000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x205fff 0x5fff 0xe2cb28a2492081c71861440c2040103081001 0x30000000000c00e59449038c005103085 0x180155d54d13cd2ca2481c6 cert30_000_adj1_11 0 0).isSome = true := by decide +kernel
def pat_000_adj1_12 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,18),(18,16)], [(12,16),(12,17),(12,20),(12,21)])
theorem init_000_adj1_12 : buildInit pat_000_adj1_12.1 pat_000_adj1_12.2.1 pat_000_adj1_12.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000142000000000000000100000000000004010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x55fff, 0x45fff, 0xc2cb28a2492081c71861440c2040103081001, 0xe01200c00e59449038c005103085, 0x100000120185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_12 : List Nat := [0x594c242da10ba682a9a0ba102a840b81c16564d0a9342e86a1e0681d161,0x420dd08d54235c6497034d4d811012b090b6842e9a0aa682e840aa102e07,0xa8781a074585c88ae09ca8272cb44baa12aa84b9322e0681a32d08dd0835,0x11012b090b6842e9a0aa682e840aa102e0705c99342a4d0ba1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_12 : (verifyStream 30 8 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000142000000000000000100000000000004010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x55fff 0x45fff 0xc2cb28a2492081c71861440c2040103081001 0xe01200c00e59449038c005103085 0x100000120185d54d13cd2ca2481c6 cert30_000_adj1_12 0 0).isSome = true := by decide +kernel
def pat_000_adj1_13 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,18),(18,17)], [(12,16),(12,17),(12,20),(12,21),(18,16)])
theorem init_000_adj1_13 : buildInit pat_000_adj1_13.1 pat_000_adj1_13.2.1 pat_000_adj1_13.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000242000000000000040100000000000000010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000000000000000000010000000000000000100000000000000410000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x65fff, 0x45fff, 0xc2cb28a2492081c71861440c2040103081001, 0xe48000c00e59449038c005103085, 0x110000120185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_13 : List Nat := [0x595c242da10ba682a9a0ba302a8c0b81c16564d0a9342e86a1e0681d161,0x460dd08d54235c6497034d4d813012f090b6842e9a0aa682e8c0aa302e07,0xa8781a074585c88ae09ca8272cb44baa12aa84b9322e0681a12d08dd1835,0x13012f090b6842e9a0aa682e8c0aa302e0705c99342a4d0ba1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_13 : (verifyStream 30 8 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000242000000000000040100000000000000010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000000000000000000010000000000000000100000000000000410000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x65fff 0x45fff 0xc2cb28a2492081c71861440c2040103081001 0xe48000c00e59449038c005103085 0x110000120185d54d13cd2ca2481c6 cert30_000_adj1_13 0 0).isSome = true := by decide +kernel
def pat_000_adj1_14 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,18),(18,20)], [(12,16),(12,17),(12,20),(12,21),(18,16),(18,17)])
theorem init_000_adj1_14 : buildInit pat_000_adj1_14.1 pat_000_adj1_14.2.1 pat_000_adj1_14.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000040400000000000000020000000000001042000000000000000100000000000000010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000000000000000000030000000000000004100000000000000410000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x145fff, 0x45fff, 0xc2cb28a2492081c71861440c2040103081001, 0x1200e00000c00e59449038c005103085, 0x140000120185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_14 : List Nat := [0xa3a8f03556191a8646f2a2aca8ada751e066a69e39b66f1bd2d4ba8f0351,0xd0781a068452116c485e22158885b30170340d0b2b841561057044541117,0x354cf1828aa0a2b5252f324acc92e0744f51422e908bccc2ac90ad1f06c1,0xa2aca8ad102b6e12e1b8a86e2d47819a99515a2056dc25c37150dc5a8f03,0x541456a4a5e64959925c0e89ea2845b21179885f30178360e83c0d034272,0xa86a2e4c0a9302d466caa638535614d6a685e64159905e0d83c0f8a6b051,0x8d4070a6ac29ad4d0bcc82b320bc1b0781f14d72a2aca8af494b5a12e1a8,0x94ac652e908bc642b190b41e0681a13951565457a4a5692978b62ed3a8cd,0x71]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_14 : (verifyStream 30 12 25 0x10000000000000000800000000000000080000000000000004000000000000040400000000000000020000000000001042000000000000000100000000000000010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000000000000000000030000000000000004100000000000000410000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x145fff 0x45fff 0xc2cb28a2492081c71861440c2040103081001 0x1200e00000c00e59449038c005103085 0x140000120185d54d13cd2ca2481c6 cert30_000_adj1_14 0 0).isSome = true := by decide +kernel
def pat_000_adj1_15 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,18),(18,21)], [(12,16),(12,17),(12,20),(12,21),(18,16),(18,17),(18,20)])
theorem init_000_adj1_15 : buildInit pat_000_adj1_15.1 pat_000_adj1_15.2.1 pat_000_adj1_15.2.2 = some (0x10000000000000000800000000000000080000000000000404000000000000000400000000000000020000000000002042000000000000000100000000000000010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000004100000000000000000000000000000130000000000000004100000000000000410000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x245fff, 0x45fff, 0xc2cb28a2492081c71861440c2040103081001, 0x48000e00000c00e59449038c005103085, 0x150000120185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_15 : List Nat := [0xa3a8f03516191a8646f2a2aca8ada7d1e066a69e39b66f1bd2d4ba8f0355,0xd0781a068452116c485e22158885b30170340d0b2b841561057044541117,0x354cf1868aa1a2bd252f364acd92a0744f53422e908accc2bc90a51f06c1,0xa2aca8ad302b6e12e1b8a86e2f47819a99515a6056dc25c37150dc5e8f03,0x543457a4a5e6c959b2540e89ea6845b21159885f30178360e83c0d034272,0xa86a2e440a9102f466ca2638535614d6a685e64159905e0d83c0f8a6b0d1,0x8d4070a6ac29ad4d0bcc82b320bc1b0781f14d72a2aca8af4b4b5a12e1a8,0xb4ac6d2e908bc642b190b41e0681a13951565457a5a5696978b62ed3e8cd,0x71]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_15 : (verifyStream 30 12 25 0x10000000000000000800000000000000080000000000000404000000000000000400000000000000020000000000002042000000000000000100000000000000010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000004100000000000000000000000000000130000000000000004100000000000000410000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x245fff 0x45fff 0xc2cb28a2492081c71861440c2040103081001 0x48000e00000c00e59449038c005103085 0x150000120185d54d13cd2ca2481c6 cert30_000_adj1_15 0 0).isSome = true := by decide +kernel
def pat_000_adj1_16 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,18)], [(12,16),(12,17),(12,20),(12,21),(18,16),(18,17),(18,20),(18,21)])
theorem init_000_adj1_16 : buildInit pat_000_adj1_16.1 pat_000_adj1_16.2.1 pat_000_adj1_16.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000042000000000000000100000000000000010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x41000000000000004100000000000000000000000000000330000000000000004100000000000000410000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x45fff, 0x5fff, 0xc2cb28a2492081c71861440c2040103081001, 0xe00000c00e59449038c005103085, 0x120185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_16 : List Nat := [0x16129b806aa01ab85a17819a9aa0e4d93c4f4350f03e2caa3230b42f0349,0x12ec84b8322a0c8a4082ea40b29029f22185d8817aa05aa8175405c0d034,0x82d0781a068a8ca970c85e24174105a0f0340d056506012a804ac202bd6,0xc8056a4a5b4897064541916b245c8215810520417033e4654b8642f120ba,0x5c32178b05d0c1683c0d03454654b8642f160ba182d0781a0682ba821015,0xe072545080aec02b5252dac4b8322a0c8b5922e430ac0829020b819f232a,0x2a088b6822ca10b21a7322cdc035500d5901565015a8f0335350185a1751,0xb6202b8b18a5c32166485a8e83c0d034168c2b8632a18cb2192c884b822,0x420b9082f100b4402ca00b4802c1766458b3422d250b2842d920ba482a92,0x2c253701d5407570b42f03353551564726c9e27a1a8781f16531a0b3282d,0x25f90970e45439148305d481652053e4430bb302b5c0b5702ee80b81a068,0x105a0f0340d1519d2e390ac482a820b41e0681a0aca8c025500958c057ac,0x900af494b6912e1c8a8722de48b9042b060a4182a067c8ce971c85624154,0xb8e42b160aa182d0781a068a8ce971c8562c154305a0f0340d057544602b,0xc0e4aaa3015d8057a4a5b58970e4543916f245c8615830520c15033e4674,0x541117d045b4216434e64d9b80eaa03ab602ada02bd1e066a6a030b42ea3,0x16cc05716334b8e42dc90bd1d0781a0682518570ce543396432591097044,0x84172105e60169805b4016900582ecc9b16e845a4a16d085f24174905524,0x48c574025500974350f0340e8b09a80e4d93c4f4350f03e2ca67416e505e,0x8bcd42b350b819b1e80c8657231548c574025500974350f0340e8b0b2315,0x80d25154945d21154845aaf4b52f0340d09c84eb213ba486a921bcc62b31,0xc1117888562216a3d0d43a0f03526929aa4a6e908aa422e9741e0681a09e,0x920ba1a8781a1716052a814ae112ba422a908b41e0681a2a680e22966245,0xd19c816b205bca32b28cba202e1781a06a4f8f447204ac812d250ba482a,0x8320f03356908aa422d0781a0682a203029540a570895d21154845a0f034,0x2b108ae942aa50ab4751e86a1d0781ab38455611562015e8295a0a588216,0x8aaca2ad402bd0d2b434b114290741e066aaa0348455211683c0d0341542,0x8f706908aa422d0781a0682a84562115d28554a1568ea3d0d4320f035272,0xd04154105d0d43c0d893705848bb0c2ac30b90c2a430b1102e86a1b07458,0x2a3092d044b08a2f010ac042d0641e066cd3830645b0914c245e11158445,0x29285d24154905d0d43c0dc8806ac2a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_16 : (verifyStream 30 18 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000042000000000000000100000000000000010000000000000000800000000000041080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x41000000000000004100000000000000000000000000000330000000000000004100000000000000410000000000000000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x45fff 0x5fff 0xc2cb28a2492081c71861440c2040103081001 0xe00000c00e59449038c005103085 0x120185d54d13cd2ca2481c6 cert30_000_adj1_16 0 0).isSome = true := by decide +kernel
def pat_000_adj1_17 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,19),(19,16)], [(12,16),(12,17),(12,20),(12,21),(14,18)])
theorem init_000_adj1_17 : buildInit pat_000_adj1_17.1 pat_000_adj1_17.2.1 pat_000_adj1_17.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000001420000000000000002000000000000000100000000000008010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000000000000000000004000000000000000100000000000000010000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x95fff, 0x85fff, 0xc2cb28a2492081c71861440c2040103081001, 0x38001300c00e59449038c005103085, 0x4000000130185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_17 : List Nat := [0x594c642da10ba682a9a0ba102a840b81c16564d0a9342e86a1e0681d161,0x420dd08d54235c6497034949811012b190b6842e9a0aa682e840aa102e07,0xa8781a074585c88ae08ca8232cb44baa12aa84b9322e0681a32d08dd0835,0x11012b190b6842e9a0aa682e840aa102e0705c99342a4d0ba1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_17 : (verifyStream 30 8 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000001420000000000000002000000000000000100000000000008010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000000000000000000004000000000000000100000000000000010000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x95fff 0x85fff 0xc2cb28a2492081c71861440c2040103081001 0x38001300c00e59449038c005103085 0x4000000130185d54d13cd2ca2481c6 cert30_000_adj1_17 0 0).isSome = true := by decide +kernel
def pat_000_adj1_18 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,19),(19,17)], [(12,16),(12,17),(12,20),(12,21),(14,18),(19,16)])
theorem init_000_adj1_18 : buildInit pat_000_adj1_18.1 pat_000_adj1_18.2.1 pat_000_adj1_18.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000002420000000000000002000000000000080100000000000000010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000100000000000000004000000000000000100000000000000810000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0xa5fff, 0x85fff, 0xc2cb28a2492081c71861440c2040103081001, 0x3804c000c00e59449038c005103085, 0x4400000130185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_18 : List Nat := [0x595c642da10ba682a9a0ba302a8c0b81c16564d0a9342e86a1e0681d161,0x460dd08d54235c6497034949813012f190b6842e9a0aa682e8c0aa302e07,0xa8781a074585c88ae08ca8232cb44baa12aa84b9322e0681a12d08dd1835,0x13012f190b6842e9a0aa682e8c0aa302e0705c99342a4d0ba1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_18 : (verifyStream 30 8 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000002420000000000000002000000000000080100000000000000010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000100000000000000004000000000000000100000000000000810000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0xa5fff 0x85fff 0xc2cb28a2492081c71861440c2040103081001 0x3804c000c00e59449038c005103085 0x4400000130185d54d13cd2ca2481c6 cert30_000_adj1_18 0 0).isSome = true := by decide +kernel
def pat_000_adj1_19 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,19),(19,20)], [(12,16),(12,17),(12,20),(12,21),(14,18),(19,16),(19,17)])
theorem init_000_adj1_19 : buildInit pat_000_adj1_19.1 pat_000_adj1_19.2.1 pat_000_adj1_19.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000080400000000000010420000000000000002000000000000000100000000000000010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000300000000000000004000000000000008100000000000000810000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x185fff, 0x85fff, 0xc2cb28a2492081c71861440c2040103081001, 0x1338000000c00e59449038c005103085, 0x5000000130185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_19 : List Nat := [0xa3a8f03556191a8646f3a2ace8ada751a066a69e39b66f1bd2d4ba8f0351,0xd0781a068456116c585e26158985b30170340d0b2b84156105704c541317,0x3548f1828aa0a2b52d2f324acc92e0744f51422f908bccc2ac90ad1f06c1,0xa2ace8ad102b6e12e1b8a86e2d46819a99d15a2056dc25c37150dc5a8d03,0x541456a5a5e64959925c0e89ea2845921179885f10178360e83c0d034273,0xa86a2e4c0a9302d466caa438535614d6a685e64159905e0d83c0f8a4b051,0x8d4070a6ac29ad4d0bcc82b320bc1b0781f14972a2aca8ad494b5a12e1a8,0x94ac652f908b46429190b41e0681a139d1567456a4a5292978b62ed3a8cd,0x71]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_19 : (verifyStream 30 12 25 0x10000000000000000800000000000000080000000000000004000000000000080400000000000010420000000000000002000000000000000100000000000000010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000300000000000000004000000000000008100000000000000810000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x185fff 0x85fff 0xc2cb28a2492081c71861440c2040103081001 0x1338000000c00e59449038c005103085 0x5000000130185d54d13cd2ca2481c6 cert30_000_adj1_19 0 0).isSome = true := by decide +kernel
def pat_000_adj1_20 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,19),(19,21)], [(12,16),(12,17),(12,20),(12,21),(14,18),(19,16),(19,17),(19,20)])
theorem init_000_adj1_20 : buildInit pat_000_adj1_20.1 pat_000_adj1_20.2.1 pat_000_adj1_20.2.2 = some (0x10000000000000000800000000000000080000000000000804000000000000000400000000000020420000000000000002000000000000000100000000000000010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000008100000000000001300000000000000004000000000000008100000000000000810000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x285fff, 0x85fff, 0xc2cb28a2492081c71861440c2040103081001, 0x4c038000000c00e59449038c005103085, 0x5400000130185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_20 : List Nat := [0xa3a8f03516191a8646f3a2ace8ada7d1a066a69e39b66f1bd2d4ba8f0355,0xd0781a068456116c585e26158985b30170340d0b2b84156105704c541317,0x3548f1868aa1a2bd2d2f364acd92a0744f53422f908accc2bc90a51f06c1,0xa2ace8ad302b6e12e1b8a86e2f46819a99d15a6056dc25c37150dc5e8d03,0x543457a5a5e6c959b2540e89ea6845921159885f10178360e83c0d034273,0xa86a2e440a9102f466ca2438535614d6a685e64159905e0d83c0f8a4b0d1,0x8d4070a6ac29ad4d0bcc82b320bc1b0781f14972a2aca8ad4b4b5a12e1a8,0xb4ac6d2f908b46429190b41e0681a139d1567456a5a5296978b62ed3e8cd,0x71]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_20 : (verifyStream 30 12 25 0x10000000000000000800000000000000080000000000000804000000000000000400000000000020420000000000000002000000000000000100000000000000010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000008100000000000001300000000000000004000000000000008100000000000000810000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x285fff 0x85fff 0xc2cb28a2492081c71861440c2040103081001 0x4c038000000c00e59449038c005103085 0x5400000130185d54d13cd2ca2481c6 cert30_000_adj1_20 0 0).isSome = true := by decide +kernel
def pat_000_adj1_21 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,19)], [(12,16),(12,17),(12,20),(12,21),(14,18),(19,16),(19,17),(19,20),(19,21)])
theorem init_000_adj1_21 : buildInit pat_000_adj1_21.1 pat_000_adj1_21.2.1 pat_000_adj1_21.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000000420000000000000002000000000000000100000000000000010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x81000000000000008100000000000003300000000000000004000000000000008100000000000000810000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x85fff, 0x5fff, 0xc2cb28a2492081c71861440c2040103081001, 0x38000000c00e59449038c005103085, 0x130185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_21 : List Nat := [0x16129b806aa01ab85a16819a9aa0e4d93c4f4350f03e2caa3230b42f034d,0x12ec84b8322a0c8a4082eac0b2b029f26185d8817aa05aa8175c05c0d034,0x82d0781a068a8ca950c85e2417c105a0f0340d056506012a804ac202bd6,0xc8056a5a5b4897064541916b245d8215810520417033e4654a8642f120be,0x5432178b05f0c1683c0d03454654a8642f160be182d0781a0682ba821015,0xe072545080aec02b52d2dac4b8322a0c8b5922ec30ac0829020b819f232a,0x2a088b6822ca10b21a5323cdc035500d5901567015a8d0335350185a1751,0xb6202b8b18a5432166485a8e83c0d034168c2b8632a18cb2192c884b822,0x420a9082f100b4402ce00b5802c1766478b3422d250b2842d920ba482a92,0x2c253701d5407570b42d03353551564726c9e27a1a8781f16531a0b3282d,0x25f90970e45439148305d581656053e4c30bb302b5c0b5702ef80b81a068,0x105a0f0340d1519d2a390ac482b820b41e0681a0aca8c025500958c057ac,0x900af4b4b6912e1c8a8722de48bb042b060a4182a067c8ce951c8562415c,0xa8e42b160ae182d0781a068a8ce951c8562c15c305a0f0340d057544602b,0xc0e4aaa3015d8057a5a5b58970e4543916f245d8615830520c15033e4674,0x541117d045b4216434a64f9b80eaa03ab602ade02bd1a066a6a030b42ea3,0x16cc05716334a8e42dc90bd1d0781a0682518570ce543396432591097044,0x84152105e60169805bc016b00582ecc9f16e845a4a16d085f24174905524,0x48c57c025700974350f0340e8b09a80e4d93c4f4350f03e2ca67416e505e,0x8bcd42b350a819b1e8048657231548c57c025700974350f0340e8b0b2315,0x80d25154945f2115c845aaf4b52f0340d09c84eb213ba486a921bdc62b71,0xc1317888562216a3f0dc3a0f03526969aa5a6f908ae422a9741e0681a09e,0x920ba1a8781a1716052a814ae112be422b908b41e0681a2a4806229662c5,0xd19c816b205bca32b28cba202e1781a06a4f8f447204ac812d250ba482a,0x8320d03357908ae422d0781a0682a203029540a570895f2115c845a0f034,0x2b108ae942aa50ab4751f86e1d0781ab38455611562015e8295a0a598216,0x8aaca2ad402bd0d2b434b314290741a066aaa03c8457211683c0d0341542,0x8f707908ae422d0781a0682a84562115d28554a1568ea3f0dc320f035272,0xd04154105d0d43c0d8927058c8bf0c2bc30b90c2a430b1302e86a1b07458,0x2a3192d044b08a2f010ac042d0641a066cd382c645319170245e11158445,0x29285d24154905d0d43c0dc8806ac3a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_21 : (verifyStream 30 18 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000000420000000000000002000000000000000100000000000000010000000000000000800000000000081080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x81000000000000008100000000000003300000000000000004000000000000008100000000000000810000000000000000000000000000004000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x85fff 0x5fff 0xc2cb28a2492081c71861440c2040103081001 0x38000000c00e59449038c005103085 0x130185d54d13cd2ca2481c6 cert30_000_adj1_21 0 0).isSome = true := by decide +kernel
def pat_000_adj1_22 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,22)], [(12,16),(12,17),(12,20),(12,21),(14,18),(14,19)])
theorem init_000_adj1_22 : buildInit pat_000_adj1_22.1 pat_000_adj1_22.2.1 pat_000_adj1_22.2.2 = some (0x10000000000000000800000000000000480000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000401080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000004000000000000000400000000000000010000000000000001000000000000000000000000000000c000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x405fff, 0x5fff, 0xc2cb28a2492081c71861440c2040103081001, 0xe00000000000c00e59449038c005103085, 0x160185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_22 : List Nat := [0x505e0f0382d2a431749455251743c0d03a2c2e6d9bc6f0b42ea3c0d45458,0x726160a8582f340b4502e140a8502d400b1002b6b142545096d085c14150,0x6cde3785a1751e06aaaac30185c58151605e18158605c50162005d001683,0xb58a12a284b6842e0a0a8282f0781c1697218ba5a2a968aa1e0681d16173,0xac302a280b3002e800b41b930b0542c179a05e28170a0542816a00588015,0x4cd41336ca0dd0f4bc2d0b655191a5a9791a47656580c2e2c0a8b02f0c0,0x9117968565a168285c24176105aa015858c52e190a8642e9741e06828283,0x170c85432164485a0f03417454b5152ba44b5a12e968b1842d0781a066ca,0x902f100b4402c1726248b4122cd08b2842e140a8502d880aa1b6b18a5961,0xe068282a2ac8e4d93c4f0340ec3d0d958242f1a0bb082e420a9082e240a8,0x781a066ca91179e8567a168285424156105ba015858cd2e390a8e42e9741,0x6b19a5b61171c8547216c485a0f03413474b51d2ba44b7a12a9e8b1842d0,0x82e240a8902f300b4c02c1726248b4122dd08b6842e340a8d02d980ba1b,0xae802aa00ad2781a6a4c0e4d93c4f0340ec3d0d958242f3a0ab082e420a9,0x63065504965945c8915848521217c40571016c4054270c2ac30ae282a8a0,0x15cc05b301509c30ab0c2b8a0aa282ba00aa802b49e06929b0304654119,0x7cc05730170340d89aaec0c139504e58c3954125965172245612148485f3,0x16169818242a090b4c02f46d1d46e1e86a1e0681b9324e54939702454091,0x781a067cc48d65115e45959165c091502459901563c0d0335686a1e0681d,0x8f0340cd5b60686a1e0681d161620ea883aa144b0a12e028a80a2ca7a1a8,0x684b81a2a068b69a87a1e06819f31275b4457936564d97064541916e405d,0xa8332c428ba122ec6b1e0681b13649c1a1a8781a074585887aa21ea8d12c,0x9c1c332b0ccb8332a0ccb30a2e848bb1ac781a06c4d937070ccac332e0cc,0x54141783c0e0b930075401d4a035c81552055828963225d0d43c0d033e6,0x321854861705]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_22 : (verifyStream 30 20 25 0x10000000000000000800000000000000480000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000401080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000004000000000000000400000000000000010000000000000001000000000000000000000000000000c000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x405fff 0x5fff 0xc2cb28a2492081c71861440c2040103081001 0xe00000000000c00e59449038c005103085 0x160185d54d13cd2ca2481c6 cert30_000_adj1_22 0 0).isSome = true := by decide +kernel
def pat_000_adj1_23 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,23)], [(12,16),(12,17),(12,20),(12,21),(14,18),(14,19),(14,22)])
theorem init_000_adj1_23 : buildInit pat_000_adj1_23.1 pat_000_adj1_23.2.1 pat_000_adj1_23.2.2 = some (0x10000000000000004800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000801080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x4000000000000000100000000000000010000000000000004000000000000000400000000000000010000000000000001000000000000000000000000000004c000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x805fff, 0x5fff, 0xc2cb28a2492081c71861440c2040103081001, 0x38000000000000c00e59449038c005103085, 0x170185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_23 : List Nat := [0x50560f0382d2a471749455251743c0d03a2c2e6d9bc6f0b42ea3c0d4545c,0x7261e0a8782b340b4502e140a8502dc00b3002b6b1c2547096d085c14150,0x6cde3785a1751e06aaaae30185c78151e05e38158e05c50162005f001683,0xb58e12a384b6842e0a0a8282b0781c1697238ba5a2a968aa1e0681d16173,0xac702a280b3002f800b41b930f0543c159a05e28170a0542816e00598015,0x5cd41736ca0dd0f4bc2d0b655191a5a9791a47657580c2e3c0a8f02f1c0,0x9117968565a168285c2417e105ae015858c52e190a8642e9741a06828283,0x170c85432164485a0d03417454b5152ba44b5a12e968b3842d0781a066ca,0x902f100b4402c17262c8b4322cd08b2842e1c0a8702d880aa1b6b18a59e1,0xa068282a2ac8e4d93c4f0340ec3d0d958642b1a0bf082e420a9082e240a8,0x781a066ca91179e8567a16828542415e105be015858cd2e390a8e42e9741,0x6b19a5be1171c8547216c485a0d03413474b51d2ba44b7a12a9e8b3842d0,0x82e240a8902f300b4c02c17262c8b4322dd08b6842e3c0a8f02d980ba1b,0xaf802ae00ad2781a6a4c0e4d93c4f0340ec3d0d958642b3a0af082e420a9,0x6706550c965945c8915848521217c40571016c4054271c2ac70ae282a8a0,0x15cc05b301509c70ab1c2b8a0aa282be00ab802b49e06929b0304654119,0x7c405710170340d89aacc0c139504e59c3954325965172245612148485f3,0x16169818242a090b4402f46d1d4661e86a1e0681b9324654919702454091,0x781a067c448d67115e479591e5c091502459b015e3c0d0335686a1e0681d,0x8f0340cd5b60686a1e0681d161620ea883aa1c4b0a12e028a80a2ca7a1a8,0x684b81a2a068b69a87a1e06819f11275bc45793e564f97064541916ec05f,0xa8372c428aa122fc6f1e0681b13649c1a1a8781a074585887aa21ea8f12c,0x9c1c372b0dcb8372a0dcb30a2a848bf1bc781a06c4d937070dcac372e0dc,0x54141583c0e0b930075401d4a035c81552055838963625d0d43c0d033e6,0x3238548e1705]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_23 : (verifyStream 30 20 25 0x10000000000000004800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000801080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x4000000000000000100000000000000010000000000000004000000000000000400000000000000010000000000000001000000000000000000000000000004c000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x805fff 0x5fff 0xc2cb28a2492081c71861440c2040103081001 0x38000000000000c00e59449038c005103085 0x170185d54d13cd2ca2481c6 cert30_000_adj1_23 0 0).isSome = true := by decide +kernel
def pat_000_adj1_24 : AtlasEntry := (26, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,25),(24,18)], [(12,16),(12,17),(12,20),(12,21),(14,18),(14,19),(14,22),(14,23)])
theorem init_000_adj1_24 : buildInit pat_000_adj1_24.1 pat_000_adj1_24.2.1 pat_000_adj1_24.2.2 = some (0x400000000000000410000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000010002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x4000000000000000400000000000000010000000000000001000000000000000400000000000000040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x1045fff, 0x5fff, 0x38c2cb28a2492081c71861440c2040103081001, 0x1200000001800000c00e59449038c005103085, 0x190185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_24 : List Nat := [0x27c1b0781d1c305a4a10ae2689f06c1e07470c169696a5e86a1e0681d161,0x7819b2a425c8915224598817d405750170340cf59404121a10aa842b89a,0x5411972245c2f0340fcb9416862aa18aaa44b5212e628a98a2e948aa522d,0xe4a8a92a2e06819f3431550c56a425d29154a45eadaba0f03a26c69e3046,0xca90972245489166205f7015dc05c0d033d6511148508abc88ab222b9132,0xc89170bc0d03f2e515a38aa8e2aab12d484b98a2a628ba522a948bc1e066,0x4a8b81a067cd1c554715a90974a4552917ab6af83c0e89b1a78c11950465,0xa5962965a1296a425c89162845c0d03425121c22af622ad88ae45cb92a2a,0x349608cbd4b2b52cb14b2d0b4b5212e448b3422e0681a12a9041197a9656,0xa232d054b8492a124a4222f880ae202d880b2202b46a46ac38b62f0ba0f0,0x880b81d1364d61844aa112bc892b224b9062a418a5122ca20b81d1363d61,0x145c8215208594ea3c0d033e5161809ae222bc20ab082bc892b224ba202a,0x650ca9432d0751e4691ad3031540c563]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_24 : (verifyStream 30 15 26 0x400000000000000410000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000010002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x4000000000000000400000000000000010000000000000001000000000000000400000000000000040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x1045fff 0x5fff 0x38c2cb28a2492081c71861440c2040103081001 0x1200000001800000c00e59449038c005103085 0x190185d54d13cd2ca2481c6 cert30_000_adj1_24 0 0).isSome = true := by decide +kernel
def pat_000_adj1_25 : AtlasEntry := (26, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,25),(24,19)], [(12,16),(12,17),(12,20),(12,21),(14,18),(14,19),(14,22),(14,23),(24,18)])
theorem init_000_adj1_25 : buildInit pat_000_adj1_25.1 pat_000_adj1_25.2.1 pat_000_adj1_25.2.2 = some (0x400000000000000810000000000000000800000000000000080000000000000004000000000000000400000000000100020000000000000002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x400000000000000004000000000000000400000000000000010000000000000001000000000000000400000000000010040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x1085fff, 0x5fff, 0x38c2cb28a2492081c71861440c2040103081001, 0x1300000060000000c00e59449038c005103085, 0x190185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_25 : List Nat := [0x27c1b0781d1c305a4a10ae2689f06c1e07470c169696a5e86a1e0681d161,0x6819b2a425c8915224599817d405750170340cf59404131a10aa842b89a,0x5413972245c2f0340fcb9416862aa18aaa44b5212ee28ab8a2e948aa522d,0xe4a8a92a2e06819f3431550c56a425d29154a45eadaba0d03a26c69e304e,0xca90972245489166605f7015dc05c0d033d651114c508abc88ab222a9132,0xc89170bc0d03f2e515a38aa8e2aab12d484bb8a2ae28ba522a948bc1a066,0x4a8b81a067cd1c554715a90974a4552917ab6af8340e89b1a78c139504e5,0xa79629e5a1296a425c89162845c0d03425131c22af622ad88aa45cb92a2a,0x34d609cbd4f2b53cb14f2d0b4b5212e448b3422e0681a12a9841397a9e56,0xa232d054b8492a124a4262f880ae202d880b2202b46a46ac38b62f0ba0f0,0x880a81d1364961844aa112bc992b264bb062ac18a5122ca60a81d1363d60,0x145d8215608594fa3c0d033e5161809ae222bc20ab082bc992b264ba202a,0x6d0cab432f0751e4691ad3031540c563]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_25 : (verifyStream 30 15 26 0x400000000000000810000000000000000800000000000000080000000000000004000000000000000400000000000100020000000000000002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x400000000000000004000000000000000400000000000000010000000000000001000000000000000400000000000010040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x1085fff 0x5fff 0x38c2cb28a2492081c71861440c2040103081001 0x1300000060000000c00e59449038c005103085 0x190185d54d13cd2ca2481c6 cert30_000_adj1_25 0 0).isSome = true := by decide +kernel
def pat_000_adj1_26 : AtlasEntry := (26, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,25),(24,22)], [(12,16),(12,17),(12,20),(12,21),(14,18),(14,19),(14,22),(14,23),(24,18),(24,19)])
theorem init_000_adj1_26 : buildInit pat_000_adj1_26.1 pat_000_adj1_26.2.1 pat_000_adj1_26.2.2 = some (0x400000000000004010000000000000000800000000000100080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0xc00000000000000004000000000000000400000000000000010000000000000001000000000000100400000000000010040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x1405fff, 0x5fff, 0x38c2cb28a2492081c71861440c2040103081001, 0x1601800000000000c00e59449038c005103085, 0x190185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_26 : List Nat := [0x12d2751e4691aeb095542556a01594f43a0f0340cf5258686a1e0681d161,0x15410576145aa1152845c0a15028550f03a285998a42e50cbca52b294aa9,0xe529594a55589693a8f2348d7584aaa12ab500aca7a1d0781a067a9ac304,0xd033d5161860aa182bb1a2d508a9422e050a8142e8781d142ccc56176865,0xad08aba18aa862bc482cc20aa202e06aac25550955c2c550b15e249743c0,0x6819eaab0e14d58535440572195c509514255401783c0f0c16a602aa80a,0x5568455d0c554315e24166105510170351612aa84aae162a858af164ba1e,0x51e4691c95970a6ac29aa202a90cae284a8a12aa00bc1e07860b53015540,0x6e1685aa729e8741e06819eb01554055700954025553c0d03d0db4f34617,0x3c0d03d344d5734648ca9232e048a8122d5785ac731e0681d1366091a824,0xc4d2e434b9112f890ae242e110a8442d260b41a532465491970245409166,0x485a2016c3d0d43a0f0340dc59232a48cb8122a048b31e0681d1357134a,0xcc781a0744d888aae232a88cad402b29987a1d0781a067cd9a24845c1215,0x648ca9232e048a8122]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_26 : (verifyStream 30 14 26 0x400000000000004010000000000000000800000000000100080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0xc00000000000000004000000000000000400000000000000010000000000000001000000000000100400000000000010040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x1405fff 0x5fff 0x38c2cb28a2492081c71861440c2040103081001 0x1601800000000000c00e59449038c005103085 0x190185d54d13cd2ca2481c6 cert30_000_adj1_26 0 0).isSome = true := by decide +kernel
def pat_000_adj1_27 : AtlasEntry := (27, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,25),(24,26),(24,23)], [(12,16),(12,17),(12,20),(12,21),(14,18),(14,19),(14,22),(14,23),(24,18),(24,19),(24,22)])
theorem init_000_adj1_27 : buildInit pat_000_adj1_27.1 pat_000_adj1_27.2.1 pat_000_adj1_27.2.2 = some (0x1000000000000000000400000000000048010000000000001000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x4c00000000000000004000000000000100400000000000000010000000000000001000000000000100400000000000010040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffff, 0x1805fff, 0x1005fff, 0x1838c2cb28a2492081c71861440c2040103081001, 0x1a60000000000000c00e59449038c005103085, 0x170000000000000190185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_27 : List Nat := [0xcbce52b394aa912d2751e4691acb09d542756e015b4d43e0f0340cf525c,0x781a067a9ae30415410556145ba1156845c1a15068550d03a285998a42e5,0x142ccc56176865e72959ca55589693a8f2348d6584eaa13ab700ada6a1f0,0x50f156249543c0d033d5171860aa182ab1a2dd08ab422e0d0a8342e8681d,0xf0c16a602aa80aad08aba18aa862bcc82dc20aa602e06aac275509d5c3c5,0x2a878ab164aa1e06819eaab8e14d58535440572195c70951c255c01583c0,0x7860b530155405568455d0c554315e6416e105530170351613aa84eae1e,0xd03d0db4f3461751e4691c95d70a6ac29aa202a90cae384a8e12ae00ac1e,0x81d1366191a8646e1685ba769a87c1e06819eb01554055700954025553c0,0x9397064541916e3c0d03d344d5634649ca9272e0c8a8322f5685bc771e06,0xe0681d1357114ac452a414b9112f990ae642e110a8442d260b41a5324e54,0xcd9a2c845c32150c85a6017c3d0d43a0f0340dc59272a49cb8322a0c8b71,0xa9272e0c8a8322dc781a0744d888eae232a88cadc02b69986a1f0781a067,0x649c]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_27 : (verifyStream 30 13 27 0x1000000000000000000400000000000048010000000000001000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x4c00000000000000004000000000000100400000000000000010000000000000001000000000000100400000000000010040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7ffffff 0x1805fff 0x1005fff 0x1838c2cb28a2492081c71861440c2040103081001 0x1a60000000000000c00e59449038c005103085 0x170000000000000190185d54d13cd2ca2481c6 cert30_000_adj1_27 0 0).isSome = true := by decide +kernel
def pat_000_adj1_28 : AtlasEntry := (27, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(14,25),(24,26)], [(12,16),(12,17),(12,20),(12,21),(14,18),(14,19),(14,22),(14,23),(24,18),(24,19),(24,22),(24,23)])
theorem init_000_adj1_28 : buildInit pat_000_adj1_28.1 pat_000_adj1_28.2.1 pat_000_adj1_28.2.2 = some (0x1000000000000000000400000000000040010000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0xcc00000000000001004000000000000100400000000000000010000000000000001000000000000100400000000000010040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffff, 0x1005fff, 0x5fff, 0x1838c2cb28a2492081c71861440c2040103081001, 0x1a00000000000000c00e59449038c005103085, 0x190185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj1_28 : List Nat := [0x3d0d43c0d03e2c4d4d3c696a5e86a1e0681f1634595064686a1e0681d161,0x340d89eb2465491972245489170b98f4350f0340d89f3448d512370b42e5,0x246e842aa10ae96a5d27a1e0681a32278c91952465c8915224598f4350f0,0x1a8781a07c58d16545919232a48cb9122a448b31e86a1e0681b13e6891aa,0x2ee3d0d43c0d03627cd1235448dc2d0b94f4350f0340f8b13534f1a5a97a,0x68481e324e549397224548916e3d0d43c0d03627ac939524e5c891522454,0x72e448a9122dc7a1a8781a06c4f9a246a891ba10aa842ba5a9749e8781a0,0xb38415610571344f8360f03a305c5a70686a1e0681f1634595464649ca92,0xae2689f06c1e07460b8b1235448d71035440d64815988165350f0340d89,0xf03a305c9893aa24eb883aa20eb640adc40b29a8781a07c4d9b707082ac2,0x9a27c1b0781d182e2d382ac8d0d43c0d03e2c68b2b8415610571344f8360,0xf03a305c5891aa246b881aa206b2c0accc0b69e8781a06c4d9c20ab082b8,0xd51275c41d51075b6056e605b4f43c0d03e26cdb838415610571344f8360,0xf924440d0f34686a1e0681f1634595c20ab082b89a27c1b0781d182e4c49,0xa908ae86a1b0781a068c406565c25d171545c5d1015440528f4350f0340c,0x1959709745c5517174c0553014a3d0d43c0d033e4901134602aa80aae422,0x195c2d0bd0d43c0f8b13e50d180aaa02ab908aa422ba1a86c1e0681a110,0xf8b1366132a84cae032a80cae1685e86a1a07c589f2a68c26550995c0655,0xa414b1922ea48aa922e088a8222e310a8c42a52c6881a30b42f4350f0340,0x189a5c869521a58c917524554917044541117188546215297343114b9052,0xcb1752c554b1704c5413171885462152963444d1a5a97a1a8781a07c589b,0x434a90d2c658ba962aa58b8262a098b8c42a310a94b9a188a5c829520a58,0x4ae012a804ae86a1e0681f1627c81e2868d2d4bd0d43c0d03e2c4d8c4d2e,0x8781a07c589f2078a9a30895422570095402574350f0340f8b13e6112a84,0xb2c68c22550895c02550095d0d43c0d03e2c4f9844aa112b804aa012ba1a,0xd0d43c0d03e2c4d9a1a8781a07c589]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj1_28 : (verifyStream 30 16 27 0x1000000000000000000400000000000040010000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000002001080000000000000004000000000010040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0xcc00000000000001004000000000000100400000000000000010000000000000001000000000000100400000000000010040000000000000001000000000000000100000000000000000000000000000cc000000000000000000000000000000330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7ffffff 0x1005fff 0x5fff 0x1838c2cb28a2492081c71861440c2040103081001 0x1a00000000000000c00e59449038c005103085 0x190185d54d13cd2ca2481c6 cert30_000_adj1_28 0 0).isSome = true := by decide +kernel
def subatlas_000_adj1 : List AtlasEntry := [pat_000_adj1_0, pat_000_adj1_1, pat_000_adj1_2, pat_000_adj1_3, pat_000_adj1_4, pat_000_adj1_5, pat_000_adj1_6, pat_000_adj1_7, pat_000_adj1_8, pat_000_adj1_9, pat_000_adj1_10, pat_000_adj1_11, pat_000_adj1_12, pat_000_adj1_13, pat_000_adj1_14, pat_000_adj1_15, pat_000_adj1_16, pat_000_adj1_17, pat_000_adj1_18, pat_000_adj1_19, pat_000_adj1_20, pat_000_adj1_21, pat_000_adj1_22, pat_000_adj1_23, pat_000_adj1_24, pat_000_adj1_25, pat_000_adj1_26, pat_000_adj1_27, pat_000_adj1_28]
set_option maxRecDepth 200000 in
def subcov_000_adj1 : List Nat := [0x85103081001d7385d65544d24503ce34c2ca2481c61440c20400358e1030,0x51349140f38d30b289207185103081002d759551349140f38d30b2892071,0xc2040135ce1759551349140f38d30b289207185103081003d63844c17595,0x4503ce34c2ca2481c61440c2040175d65544d24503ce34c2ca2481c61440,0x71a61651240e30a20610200da4a0e6d9bc6d1bc2d0bc0ce54305d65544d2,0x46c2eb2aa2692281e71a61651240e30a20610200fa6a0c2eb2aa2692281e,0x36cde368de1685a0672a9830bacaa89a48a079c69859449038c288184080,0x18510308100ad35461759551349140f38d30b289207185103081009d2547,0x44d24503ce34c2ca2481c61440c20402f61759551349140f38d30b289207,0xaa2692281e71a61651240e30a206102019a09091c30b42f0340cc585d655,0x610201da890c2eb2aa2692281e71a61651240e30a20610201ba290c2eb2,0xe71a61651240e30a20610201faa90c2eb2aa2692281e71a61651240e30a2,0x9899c30bacaa89a48a079c69859449038c28818408086c2eb2aa2692281,0x240e30a206102025a298c2eb2aa2692281e71a61651240e30a206102023a,0xa2692281e71a61651240e30a206102027a898c2eb2aa2692281e71a61651,0x288184080aec2eb2aa2692281e71a61651240e30a206102029aa98c2eb2a,0xa079c69859449038c288184080b6b1c30bacaa89a48a079c69859449038c,0x6819cb0bacaa89a48a079c69859449038c288184080beb9c30bacaa89a48,0x40674d81961759551349140f38d30b289207185103081018d26061685e0,0xb28920718510308101ad6606585d65544d24503ce34c2ca2481c61440c2,0x4c2ca2481c61440c20406f5d81a1a8781a074585961759551349140f38d3,0x61759551349140f38d30b28920718510308101cda6585d65544d24503ce3,0x699]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_000_adj1 : (verifyCover subatlas_000_adj1 18 24 0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000001080000000000000004000000000000040400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0xffffff 0x5fff 0xfff 0x2cb28a2492081c71861440c2040103081001 0xc00e59449038c005103085 0x5d54d13cd2ca2481c6 subcov_000_adj1 0 0).isSome = true := by decide +kernel
private theorem no30_000_adj1 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_000_adj1.1 → j < pat_000_adj1.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_000_adj1.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_000_adj1.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_000_adj1
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_000_adj1 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_000_adj1
  simp only [subatlas_000_adj1, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_0) ok30_000_adj1_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_1) ok30_000_adj1_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_2) ok30_000_adj1_2
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_3) ok30_000_adj1_3
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_4) ok30_000_adj1_4
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_5) ok30_000_adj1_5
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_6) ok30_000_adj1_6
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_7) ok30_000_adj1_7
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_8) ok30_000_adj1_8
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_9) ok30_000_adj1_9
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_10) ok30_000_adj1_10
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_11) ok30_000_adj1_11
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_12) ok30_000_adj1_12
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_13) ok30_000_adj1_13
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_14) ok30_000_adj1_14
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_15) ok30_000_adj1_15
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_16) ok30_000_adj1_16
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_17) ok30_000_adj1_17
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_18) ok30_000_adj1_18
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_19) ok30_000_adj1_19
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_20) ok30_000_adj1_20
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_21) ok30_000_adj1_21
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_22) ok30_000_adj1_22
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_23) ok30_000_adj1_23
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_24) ok30_000_adj1_24
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_25) ok30_000_adj1_25
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_26) ok30_000_adj1_26
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_27) ok30_000_adj1_27
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj1_28) ok30_000_adj1_28

theorem init_000_adj2 : buildInit pat_000_adj2.1 pat_000_adj2.2.1 pat_000_adj2.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000000080000000000000004000000000000100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0xffffff, 0x11fff, 0xfff, 0x2cb28a2492081c71861440c2040103081001, 0xc00001059449038c005103085, 0x5d54d13cd2ca2481c6) := rfl
def pat_000_adj2_0 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,14),(14,22)], [])
theorem init_000_adj2_0 : buildInit pat_000_adj2_0.1 pat_000_adj2_0.2.1 pat_000_adj2_0.2.2 = some (0x800000000000000480000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000401080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0xffffff, 0x415fff, 0x5fff, 0x2cb28a2492081c71861440c2040103081001, 0xe00000000c00c01059449038c005103085, 0x1600e5d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_0 : List Nat := [0x216e405c0d458926f37a5a96c1d0781a4b9ca5a0d171c85b4f0340cf5240,0x368f23595094b8c92d924ab212d410b7202e06aaa12971925b24956425a8,0x328b9322d490b4342dc80ab202b4651a33494d52536208569294a4a5d2e8,0x9bcde96a5b0741e069ae76968345c7216d3c0d033d4d018332a0ccb1932d,0x24be492ad84b5042dc80b81aaa84a5c6497c9255b096a085b90170351624,0xd0b7602ad80ad19468cd2d354b4d88615a4a5292954be0da3c8d654252e3,0x50d05e4f4350e83c0d85a5a9781d94160dca8372c65cb4ca2e4c8b5242f0,0x242e420a9082e340a8d02e0705958922e1a0a8682f27a1a8741e06c2c341,0xa8502e840aa102d8685b55092e090b9082a420b8d02a340b81c1695424b8,0x70a89c2e030b5102e280a8a02f080ac202d200b05d9c322d420b1082e140,0x62]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_0 : (verifyStream 30 11 24 0x800000000000000480000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000401080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0xffffff 0x415fff 0x5fff 0x2cb28a2492081c71861440c2040103081001 0xe00000000c00c01059449038c005103085 0x1600e5d54d13cd2ca2481c6 cert30_000_adj2_0 0 0).isSome = true := by decide +kernel
def pat_000_adj2_1 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,14),(14,23)], [(14,22)])
theorem init_000_adj2_1 : buildInit pat_000_adj2_1.1 pat_000_adj2_1.2.1 pat_000_adj2_1.2.2 = some (0x4800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000801080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x815fff, 0x5fff, 0x2cb28a2492081c71861440c2040103081001, 0x38000000000c00c01059449038c005103085, 0x1700e5d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_1 : List Nat := [0x216ec05c0d458b26b37a5a96c1d0781a4b9ca5a0d171d85b4f0340cf5240,0x368f23595094b8c92d924ab212d410b7602e06aaa12971925b24956425a8,0x4c8a5242d0d0b7202ac80ad194781a33421550856a01588215a4a5292968,0xa5a96c1d0781a6b9da5a0d171d85b4f0340cf534060cca8332ce4cb4ca2e,0x24ab612d410b7602e06aaa12971925f24956c25a8216ec05c0d458b26b37,0x80ad194781a33421550856a01588615a4a5292978368f23595094b8c92f9,0x350e83c0d85a5a9681d94160dca8372ce5cb4ca2e4c8a5242f0d0b7602ad,0x82e340a8d02e0705958b22e1a0a8682b27a1a8741e06c2c34150d0564f4,0xaa102d8685b55092e190b9082a420b8d02a340b81c1695424b8642e420a9,0x30b5102e280a8a02f080ac202d600b05d9c722d420b1082e140a8502e840,0x6270a89c2e0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_1 : (verifyStream 30 11 24 0x4800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000801080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x815fff 0x5fff 0x2cb28a2492081c71861440c2040103081001 0x38000000000c00c01059449038c005103085 0x1700e5d54d13cd2ca2481c6 cert30_000_adj2_1 0 0).isSome = true := by decide +kernel
def pat_000_adj2_2 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,14)], [(14,22),(14,23)])
theorem init_000_adj2_2 : buildInit pat_000_adj2_2.1 pat_000_adj2_2.2.1 pat_000_adj2_2.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000001080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x4000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x15fff, 0x1fff, 0x2cb28a2492081c71861440c2040103081001, 0xc00c01059449038c005103085, 0xe5d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_2 : List Nat := [0x8ba4a2a928ba1e0681d161736cde37a5a9741e069292039b66f0bc0d0339,0x5b0817420550816a00588015b5ca12b284b4842e420a9082f0781c169521,0x34d4d0184c2f2c0acb02f0c0ac302f080b1002e800b41b934b0552c17120,0x721054841783c0e0b4b90c5d2d154b4550f0340e8b0b9b66f1bd2d4ba0f0,0x4005a0dc9a582a960b8902f840ba102a840b5002c400adae50959425a421,0x6a1d0781b2a4c8d2d4bc0d03b282c2617960565817860561815840598017,0x648ae902da40b819aa4815c8b1690c5c5216a805c0d03615121c9b2789e8,0xbcb2ab2caac8b2e148bc482e820b81a06c4f9081ad406b4092e8c8aa322d,0xa8c8b5922bac0b6b02e066a9605722c5a43171485aa0170340d85548605a,0x21816af2caacb2ab22cb8522f160ba182e0681b13e4206b501ad024ba322,0xe5488b8a42a290b4842f120ba082d500ac2c62178ca5632970ba8f235959,0xb2cbc652b194b3252d4791acb32a58ca95d225a90970a458821683c0d033,0x564a178885a22160b931205a0816480594b178a4562916c44540db58c42c,0xc0d03615131364726c9e27a1a8741e06cac10170985d9617258549617928,0xaf406b4192e9c8aa722de48ae902da40a819aa4815c9b1790c547216e805,0x5ba0170340d8554c607abcf2ab3caac9b2e1c8ac482a820b81a06c4f9181,0x3e4606bd01ad064ba722a9c8b7922bac0b6b02a066a9605726c5e43151c8,0x9ca5672970ba8f2359593181eaf3caacf2ab26cb8722b160aa182e0681b1,0x950e458821683c0d033e5488b8e42a390b4842b120aa082dd00ac2c6617,0x566916cc45c0db58cc2db2cbce52b394b7252d4791ac933a58ce95d225b9,0x98559617258549617928564a179885a62160b931205a0816c805b4b179a4,0x49cb91a2a468be602b980b81a06c4f5160726c9e27a1a8741e06cac10171,0x374350f0340e8b0a8c0d1a154685a6017a368ea370f4350f0340dc99272a,0x855606088a8222c608aa082ca0cb81b2c92cbe212b884b6212ad3654d595,0x630c5504165065c0d96c965f3095cc25b309569b2a6aca9ba1a8781a0745,0xaa20ab0a12e828aa0a2ce7a1a8781a066ad0d43c0d03a2c2d30304c54131,0x43c0d03a2c2c48d5883594457916564597834560d16640558f0340cf9882,0x45b901763c0d033e621aa886ac684ba1a2a868b79a87a1e06819ab6c0d0d,0xba1a8781a066ca3834350f0340e8b0b1275621d6d115e4d959365e1d1587,0xf1815c605b18174350f0340cd95701422b803aa00eb1912f840ae102d840,0xaa508ae00ea803ac144b1912e86a1e06819b34e0284570075401d63225,0x190c2a430b9082a420bc1e0705c9802aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_2 : (verifyStream 30 21 24 0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000001080000000000000004000000000000140400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x4000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x15fff 0x1fff 0x2cb28a2492081c71861440c2040103081001 0xc00c01059449038c005103085 0xe5d54d13cd2ca2481c6 cert30_000_adj2_2 0 0).isSome = true := by decide +kernel
def pat_000_adj2_3 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,15),(15,22)], [(12,14)])
theorem init_000_adj2_3 : buildInit pat_000_adj2_3.1 pat_000_adj2_3.2.1 pat_000_adj2_3.2.2 = some (0x800000000000000880000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000004010800000000000000080000000000000004000000000000180400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x419fff, 0x9fff, 0x2cb28a2492081c71861440c2040103081001, 0xf00000000c30001059449038c005103085, 0x58000f5d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_3 : List Nat := [0x216e40540d448926f37a5a97c190781a4b9ca5a0d171c85b4f0340ce5240,0x328f23597094b8d92d964ab212dc10b7202a06aae12971b25b2c956425b8,0x338b9362d490b4342dc80ab202b4651a33494d52536608569694a5a5d2e8,0x9bcde96a5f0641e069ae76968345c7216d3c0d03394d018332a0ccb1932d,0x64be592ad84b7042dc80a81aab84a5c6c97cb255b096e085b90150351224,0xd0b7602ad80ad19468cd2d354b4d98615a5a5296954be0ca3c8d65c252e3,0x50d05e4f4350f83c0d85a5a9781d94160dca8372c65cb4ce2e4d8b5242f0,0x242e460a9182e340a8d02a0705948922e1a0a8682f27a1a87c1e06c2c341,0xa8702e8c0aa302d8685b57092e090b9182a460b8d02a340a81c1695c24b8,0x70a89c2e030b5102e380a8e02f180ac602d200b05d9c322dc20b3082e1c0,0x62]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_3 : (verifyStream 30 11 24 0x800000000000000880000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000004010800000000000000080000000000000004000000000000180400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x419fff 0x9fff 0x2cb28a2492081c71861440c2040103081001 0xf00000000c30001059449038c005103085 0x58000f5d54d13cd2ca2481c6 cert30_000_adj2_3 0 0).isSome = true := by decide +kernel
def pat_000_adj2_4 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,15),(15,23)], [(12,14),(15,22)])
theorem init_000_adj2_4 : buildInit pat_000_adj2_4.1 pat_000_adj2_4.2.1 pat_000_adj2_4.2.2 = some (0x8800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000008010800000000000000080000000000000004000000000000180400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x819fff, 0x9fff, 0x2cb28a2492081c71861440c2040103081001, 0x3c000000000c30001059449038c005103085, 0x5c000f5d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_4 : List Nat := [0x216ec0540d448b26b37a5a97c190781a4b9ca5a0d171d85b4f0340ce5240,0x328f23597094b8d92d964ab212dc10b7602a06aae12971b25b2c956425b8,0x4d8a5242d0d0b7202ac80ad194781a33421550856a01598215a5a5296968,0xa5a97c190781a6b9da5a0d171d85b4f0340ce534060cca8332ce4cb4ce2e,0x64ab612dc10b7602a06aae12971b25f2c956c25b8216ec0540d448b26b37,0x80ad194781a33421550856a01598615a5a5296978328f23597094b8d92f9,0x350f83c0d85a5a9681d94160dca8372ce5cb4ce2e4d8a5242f0d0b7602ad,0x182e340a8d02a0705948b22e1a0a8682b27a1a87c1e06c2c34150d0564f4,0xaa302d8685b57092e190b9182a460b8d02a340a81c1695c24b8642e460a9,0x30b5102e380a8e02f180ac602d600b05d9c722dc20b3082e1c0a8702e8c0,0x6270a89c2e0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_4 : (verifyStream 30 11 24 0x8800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000008010800000000000000080000000000000004000000000000180400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x819fff 0x9fff 0x2cb28a2492081c71861440c2040103081001 0x3c000000000c30001059449038c005103085 0x5c000f5d54d13cd2ca2481c6 cert30_000_adj2_4 0 0).isSome = true := by decide +kernel
def pat_000_adj2_5 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,15)], [(12,14),(15,22),(15,23)])
theorem init_000_adj2_5 : buildInit pat_000_adj2_5.1 pat_000_adj2_5.2.1 pat_000_adj2_5.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000010800000000000000080000000000000004000000000000180400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x800000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x19fff, 0x1fff, 0x2cb28a2492081c71861440c2040103081001, 0xc30001059449038c005103085, 0xf5d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_5 : List Nat := [0x8ba4a2a928ba1e0681d161736cda37a5a97c1e069292039b66f0bc0d033d,0x5b0817420550816a00588015b5ca12b284b4842e420a9082f0781c169521,0x34d4d0084c2f2c0acb02f0c0ac302f080b1002e800b41b934b0552c17120,0x721054841783c0e0b4b90c5d2d154b4550f0340e8b0b9b66d1bd2d4be0f0,0x4005a0dc9a582a960b8902f840ba102a840b5002c400adae50959425a421,0x6a1f0781b2a4c8d2d4bc0d03b28242617960565817860561815840598017,0x658ae902da40b819aa4815c8b1690c5c5216a805c0d03615121c9b2689e8,0xbcb2ab2caac8b2e148bc482e820b81a06c4e9081ad406bc092e8d8aa362d,0xa8d8b5962bac0b6b02e066a9605722c5a43171485aa0170340d85548605a,0x21816af2caacb2ab22cb8522f160ba182e0681b13a4206b501af024ba362,0xa5488b8a42a290b4842f120ba082d500ac2c62178da5636950be8f235959,0xb2cbc6d2b1b4b32d2f4791acb32a58ca95d225a90970a458821683c0d033,0x565a178885a22160b931205e0816480594b178a4562916c44540db58c42c,0xc0d03615131364726c9a27a1a87c1e06ca410170985d9617258549617968,0xaf406bc192e9d8aa762de58ae902da40a819aa4815c9b1790c547216e805,0x5ba0170340d8554c607abcf2ab3caac9b2e1c8ac482a820b81a06c4e9181,0x3a4606bd01af064ba762a9d8b7962bac0b6b02a066a9605726c5e43151c8,0x9da5676950be8f2359593181eaf3caacf2ab26cb8722b160aa182e0681b1,0x950e458821683c0d033a5488b8e42a390b4842b120aa082dd00ac2c6617,0x566916cc45c0db58cc2db2cbced2b3b4b72d2f4791ac933a58ce95d225b9,0x98559617258549617968565a179885a62160b931205e0816c805b4b179a4,0x49cb91a2a468be602b980b81a06c4e5160726c9a27a1a87c1e06ca410171,0x374350f0340e8b0a8c0d1a154685a6017a368ea370f4350f0340dc99272a,0x855606088a8222c608ae082ce0ca81b2c92cbe212b884b6212ad3654d595,0x630c570416706540d96c965f3095cc25b309569b2a6aca9ba1a8781a0745,0xaa20ab0e12e838aa0e2ce7e1b8781a066ad0d43c0d03a2c2d30304c54131,0x43c0d03a2c2c48d5883594457916564597834560d16640558f0340ce9882,0x45b901763c0d033a621aa886ac784ba1e2a878b79b87e1e06819ab6c0d0d,0xbe1b8781a066ca3834350f0340e8b0b1275621d6d115e4d959365e1d1587,0xf1815c605b1817c370f0340cd95701c22b803aa00eb1912f840ae102d840,0xaa708ae00ea803ac144b1912f86e1e06819b34e0384570075401d63225,0x190c2a430b9082a420bc1e0705c9802aa]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_5 : (verifyStream 30 21 24 0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000010800000000000000080000000000000004000000000000180400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x800000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x19fff 0x1fff 0x2cb28a2492081c71861440c2040103081001 0xc30001059449038c005103085 0xf5d54d13cd2ca2481c6 cert30_000_adj2_5 0 0).isSome = true := by decide +kernel
def pat_000_adj2_6 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,22),(22,24),(16,14)], [(12,14),(12,15)])
theorem init_000_adj2_6 : buildInit pat_000_adj2_6.1 pat_000_adj2_6.2.1 pat_000_adj2_6.2.2 = some (0x4000000000000000000800000000000100180000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000510000000000000000800000000000010080000000000000004000000000004100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x415fff, 0x411fff, 0x162cb28a2492081c71861440c2040103081001, 0xc00000000c01001059449038c005103085, 0x1800000000e0000165d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_6 : List Nat := [0x5948202d200ba4c2a930ba142a850bc1c1656498a9262e0681e86a1d161,0x428dc28d50a35c6497034545811092a080b4802e930aa4c2e850aa142f07,0xa07a1a874585e88ae49ca9272cb44ba212a884b93a2e06819f2900dd0a35,0x11092a080b4802e930aa4c2e850aa142f0705c99262a498b81]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_6 : (verifyStream 30 8 25 0x4000000000000000000800000000000100180000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000510000000000000000800000000000010080000000000000004000000000004100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x415fff 0x411fff 0x162cb28a2492081c71861440c2040103081001 0xc00000000c01001059449038c005103085 0x1800000000e0000165d54d13cd2ca2481c6 cert30_000_adj2_6 0 0).isSome = true := by decide +kernel
def pat_000_adj2_7 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,22),(22,24),(16,15)], [(12,14),(12,15),(16,14)])
theorem init_000_adj2_7 : buildInit pat_000_adj2_7.1 pat_000_adj2_7.2.1 pat_000_adj2_7.2.2 = some (0x4000000000000000000800000000000100180000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000910000000000000100800000000000000080000000000000004000000000004100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x4000000000000000100000000000000110000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x419fff, 0x411fff, 0x162cb28a2492081c71861440c2040103081001, 0xc00000000c40001059449038c005103085, 0x1800000000f0000165d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_7 : List Nat := [0x5958202d200ba4c2a930ba342a8d0bc1c1656498a9262e0681e86a1d161,0x468dc28d50a35c6497034545813092e080b4802e930aa4c2e8d0aa342f07,0xa07a1a874585e88ae49ca9272cb44ba212a884b93a2e06819d2900dd1a35,0x13092e080b4802e930aa4c2e8d0aa342f0705c99262a498b81]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_7 : (verifyStream 30 8 25 0x4000000000000000000800000000000100180000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000910000000000000100800000000000000080000000000000004000000000004100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x4000000000000000100000000000000110000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x419fff 0x411fff 0x162cb28a2492081c71861440c2040103081001 0xc00000000c40001059449038c005103085 0x1800000000f0000165d54d13cd2ca2481c6 cert30_000_adj2_7 0 0).isSome = true := by decide +kernel
def pat_000_adj2_8 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,22),(22,24),(16,18)], [(12,14),(12,15),(16,14),(16,15)])
theorem init_000_adj2_8 : buildInit pat_000_adj2_8.1 pat_000_adj2_8.2.1 pat_000_adj2_8.2.2 = some (0x4000000000000000000800000000000100180000000000000004000000000000000400000000000000020000000000000102000000000000000100000000000004110000000000000000800000000000000080000000000000004000000000004100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0xc000000000000001100000000000000110000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x451fff, 0x411fff, 0x162cb28a2492081c71861440c2040103081001, 0xc00001000c00001059449038c005103085, 0x180000000120000165d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_8 : List Nat := [0x19cac80dc10d50435a121719054641703e26a89a39bc6d1bd2d4ba8f0349,0x19f22145b05178885b30174c05a0f0340ce560a2f110b6602e980b41e068,0x456086a821ad090b8c82a320b81f1354428b60a2f110b6602e980b41e068,0xe1296a425d31154c4549816a34d5cd1829aa0a6b5242f320acc82b0781f1,0x20ac1e07c4d5e652c428ba0a2f130ac642d480ad1d0781a0674c50551415,0xd05178c85b9216a605c98152605a0f0340ce93446086a821ad090b8c82a3,0x2f190ac642e9741e06819d2670c14d50535a92179905664178360f03e28a,0x3cca5732974145e32158c85a0f0340ce9e652b994ba0a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_8 : (verifyStream 30 12 25 0x4000000000000000000800000000000100180000000000000004000000000000000400000000000000020000000000000102000000000000000100000000000004110000000000000000800000000000000080000000000000004000000000004100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0xc000000000000001100000000000000110000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x451fff 0x411fff 0x162cb28a2492081c71861440c2040103081001 0xc00001000c00001059449038c005103085 0x180000000120000165d54d13cd2ca2481c6 cert30_000_adj2_8 0 0).isSome = true := by decide +kernel
def pat_000_adj2_9 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,22),(22,24)], [(12,14),(12,15),(16,14),(16,15),(16,18)])
theorem init_000_adj2_9 : buildInit pat_000_adj2_9.1 pat_000_adj2_9.2.1 pat_000_adj2_9.2.2 = some (0x4000000000000000000800000000000100180000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000000080000000000000004000000000004100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000000000000000000004c000000000000001100000000000000110000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x411fff, 0x401fff, 0x162cb28a2492081c71861440c2040103081001, 0xc00000000c00001059449038c005103085, 0x180000000000000165d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_9 : List Nat := [0xb60370c35430d78485c6c151b0540f89aa268e6f1b46f4b52ea3c0d35340,0x98516c14562216cc05d301683c0d03395828ac442d980ba602d0781a0672,0x61aa186bc242e360a8d82a07c4d530a2d828ac442d980ba602d0781a067c,0x5a90974c45531152605a8d2573460a6a829ad490bcc82b320ac1e07c5158,0x681f13579b4b30a2e828ac4c2b190b520294741e06819d314154505784a,0x5e32166485a881722054881683c0d033a4911861aa186bc242e360a8d82b,0x42b190ba5d0781a067491c30535414d6a485e64159905e0d83c0f8a2b414,0x64696a5e0682f3695cda5d05178c856321683c0d033a79b4ae6d2e828bc6,0x1e06819ea32a5c32178905d041683c0d03395121c9e2689e86a1e07c5952,0x9950665ac995812520496a285a1216d20599014d91952e190bc482e820b4,0x2c174305a0f0340cf51952e190bc582e860b41e06819caa90844d72135c1,0x26bb09ae0cca8332d64cac0929024b5142d090b6b02cc80a6c8ca970c85e,0xd910c2ec40bd502d540baa02e06819cb094dc035500d5c2d0bc8d7574842,0x30b42ea3c0e4a4a1135c25550955c19950665204975225eb017640599014,0x25928969045a8a158485a12166405367314b8642cc90b51d0781a067a99c,0x4154905b1015c5cc52e190b3242d4741e06819ca1135c09550255d8c9581,0x624170905984178805a20165005a40160bb322c5921164285a4216c905d2,0xf519d2e390ac482a820b41e06819ca8989b2393c4d13d0d43c0f8b2b8905,0xde4cac1929064b5342f090b6902dc80a6c8ce971c85624154105a0f0340c,0x2d0781a067a8ce971c8562c154305a0f0340ce554c4626b909ae1cca8732,0x70e6543996f26560c948325a9a178485b5816e405364674b8e42b160aa18,0x66056b816ae05dd0170340ce584a6e03aa80eae1685e46baba623135d84d,0x1e072535189ae13aa84eae1cca87329064ba912f580bf202dc80a6c88617,0x4822d4d0bc2429090b72029b399a5c7216e485e8e83c0d033d48e185a175,0xd980ae2e66971c85b9217a3a0f0340ce5189ae05aa816ab064ab092cb44b,0x82dc20bcc02d300b6802d200b05d99362d908b6142d210be482e920aa482,0x315a445741455051683c0d033d34e1c9e2689e86a1e07c595cc82b320b8c,0x340cf51383094bc452ce48b8222e310a8c42a440b51e86a1e0694e4c559,0x39025640969085d24154905d0d43c0d0b8b129544a570095d05154145a0f,0x804ae828aa0a2d0781a067ce40b5902dd10971445451170bc0d03526c69e,0x8ae842aa10ad47a1a8741e069ad05154145d2e83c0d033948e1894aa252b,0x40ce533870a6ac29ae0a6b1932ec24ab092d208ac242e0681f1365422b10,0xb81a07c4d9508ac422ba10aa842b51e86a1d0781a4b4145505174ba0f03,0x8b12e70d05154145a0f0340ce5c29ab0a6b829ace4cbb192ac64b4822909,0x588d706828aa0a2d0781a0672c8e552395c14574025500948205c0d03d0e,0x5d05154145c0d03d0d891705040bb0e2ac38b90e2a438b1122e0681b874,0x358a4d710558109740455011443c0d03e26cd3830605a08148205e101584,0x5210ba482a920ba1a8781b9210]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_9 : (verifyStream 30 19 25 0x4000000000000000000800000000000100180000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000000080000000000000004000000000004100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000000000000000000004c000000000000001100000000000000110000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x411fff 0x401fff 0x162cb28a2492081c71861440c2040103081001 0xc00000000c00001059449038c005103085 0x180000000000000165d54d13cd2ca2481c6 cert30_000_adj2_9 0 0).isSome = true := by decide +kernel
def pat_000_adj2_10 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,23),(23,24),(16,14)], [(12,14),(12,15),(12,22)])
theorem init_000_adj2_10 : buildInit pat_000_adj2_10.1 pat_000_adj2_10.2.1 pat_000_adj2_10.2.2 = some (0x8000000000000001001800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000510000000000000000800000000000010080000000000000004000000000008100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x815fff, 0x811fff, 0x172cb28a2492081c71861440c2040103081001, 0x30000000000c01001059449038c005103085, 0x60000000000e0000175d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_10 : List Nat := [0x5948202d200ba4c2a930ba142a850bc1c1656498a9262e0681e86a1d161,0x428dc28d50a35c6c95034545811092a080b4802e930aa4c2e850aa142f07,0xa07a1a874585e88ae49ca9272cbc4ba212a884a93a2e06819f2900dd0a35,0x11092a080b4802e930aa4c2e850aa142f0705c99262a498b81]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_10 : (verifyStream 30 8 25 0x8000000000000001001800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000510000000000000000800000000000010080000000000000004000000000008100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x815fff 0x811fff 0x172cb28a2492081c71861440c2040103081001 0x30000000000c01001059449038c005103085 0x60000000000e0000175d54d13cd2ca2481c6 cert30_000_adj2_10 0 0).isSome = true := by decide +kernel
def pat_000_adj2_11 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,23),(23,24),(16,15)], [(12,14),(12,15),(12,22),(16,14)])
theorem init_000_adj2_11 : buildInit pat_000_adj2_11.1 pat_000_adj2_11.2.1 pat_000_adj2_11.2.2 = some (0x8000000000000001001800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000910000000000000100800000000000000080000000000000004000000000008100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000110000000000000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x819fff, 0x811fff, 0x172cb28a2492081c71861440c2040103081001, 0x30000000000c40001059449038c005103085, 0x60000000000f0000175d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_11 : List Nat := [0x5958202d200ba4c2a930ba342a8d0bc1c1656498a9262e0681e86a1d161,0x468dc28d50a35c6c95034545813092e080b4802e930aa4c2e8d0aa342f07,0xa07a1a874585e88ae49ca9272cbc4ba212a884a93a2e06819d2900dd1a35,0x13092e080b4802e930aa4c2e8d0aa342f0705c99262a498b81]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_11 : (verifyStream 30 8 25 0x8000000000000001001800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000910000000000000100800000000000000080000000000000004000000000008100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000110000000000000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x819fff 0x811fff 0x172cb28a2492081c71861440c2040103081001 0x30000000000c40001059449038c005103085 0x60000000000f0000175d54d13cd2ca2481c6 cert30_000_adj2_11 0 0).isSome = true := by decide +kernel
def pat_000_adj2_12 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,23),(23,24),(16,18)], [(12,14),(12,15),(12,22),(16,14),(16,15)])
theorem init_000_adj2_12 : buildInit pat_000_adj2_12.1 pat_000_adj2_12.2.1 pat_000_adj2_12.2.2 = some (0x8000000000000001001800000000000000080000000000000004000000000000000400000000000000020000000000000102000000000000000100000000000004110000000000000000800000000000000080000000000000004000000000008100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000001100000000000000110000000000000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x851fff, 0x811fff, 0x172cb28a2492081c71861440c2040103081001, 0x30000001000c00001059449038c005103085, 0x6000000000120000175d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_12 : List Nat := [0x19cac80dc10d50435a121719054641703e26a89a19bc6d1bd2d4be8f0349,0x19f22145b05178985b30174c05e0f0340ce560a2f130b6602e980bc1e068,0x456086a821ad090b8c82a320b81f1354428b60a2f130b6602e980bc1e068,0xe1696a425d31154c4548817a34d58d1869aa1a6bd242f360acd82b0681f1,0x20ac1e07c4d5e652c428ba0a2b1b0bc442d480ad1f0781a0674c50551415,0xd05178d85b9616a605c98152605e0f0340ce93446086a821ad090b8c82a3,0x2f1b0ac6c2a97c1e06819d2670c34d50d35e92179b0566c178360d03e28a,0x3cca5732974145e36158d85e0f0340ce9e652b994ba0a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_12 : (verifyStream 30 12 25 0x8000000000000001001800000000000000080000000000000004000000000000000400000000000000020000000000000102000000000000000100000000000004110000000000000000800000000000000080000000000000004000000000008100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000001100000000000000110000000000000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x851fff 0x811fff 0x172cb28a2492081c71861440c2040103081001 0x30000001000c00001059449038c005103085 0x6000000000120000175d54d13cd2ca2481c6 cert30_000_adj2_12 0 0).isSome = true := by decide +kernel
def pat_000_adj2_13 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,23),(23,24)], [(12,14),(12,15),(12,22),(16,14),(16,15),(16,18)])
theorem init_000_adj2_13 : buildInit pat_000_adj2_13.1 pat_000_adj2_13.2.1 pat_000_adj2_13.2.2 = some (0x8000000000000001001800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000000080000000000000004000000000008100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000004c000000000000001100000000000000110000000000000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x811fff, 0x801fff, 0x172cb28a2492081c71861440c2040103081001, 0x30000000000c00001059449038c005103085, 0x6000000000000000175d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_13 : List Nat := [0xb60370c35430d78485c6c151b0540f89aa26866f1b46f4b52fa3c0d35340,0x98516c14562616cc05d301783c0d03395828ac4c2d980ba602f0781a0672,0x61aa186bc242e360a8d82a07c4d530a2d828ac4c2d980ba602f0781a067c,0x5a90974c45531152205e8d2563461a6a869af490bcd82b360ac1a07c5158,0x681f13579b4b30a2e828ac6c2b110b5202947c1e06819d314154505785a,0x5e36166585a881722054881783c0d033a4911861aa186bc242e360a8d82b,0xc2b1b0aa5f0781a067491c30d35434d7a485e6c159b05e0d8340f8a2b414,0x64696a5a0682f3695cda5d05178d856361783c0d033a79b4ae6d2e828bc6,0x1e06819ea72a5c36178905d041783c0d03395120c9e2689e86a1e07c5952,0xb9506e5acb95812520497a285a1216d2059b014d93952e1b0bc482e820bc,0x2c174305e0f0340cf53952e1b0bc582e860bc1e06819caa90844d72135c1,0x26bb09ae0dca8372d65cac0929024bd142d090b6b02cd80a6c9ca970d85e,0xd91042ec40bd502d540baa02e06819cb0b4dc035500d5c2d0bc8d6564842,0x30b42fa3c0e4a4a1135c25550955c1b9506e5204975225db0166c05e9014,0x25928969045e8a158485a12166c05367314b86c2ccb0b51f0781a067a99c,0xc154b05b1015c5cc52e1b0b32c2d47c1e06819ca1135c09550255d8c9581,0x624170905984178805a20165005a40160bb322c5921164285e4216cb05d2,0xf539d2e3b0ac482a820bc1e06819ca8989b2193c4d13d0d43c0f8b2b8905,0xde5cac1929064bd342f090b6902dd80a6c9ce971d85624154105e0f0340c,0x2f0781a067a9ce971d8562c154305e0f0340ce554c4626b909ae1dca8772,0x70ee543b96f2e560c948325e9a178485b5816ec05364e74b8ec2b160aa18,0x66056b816ae05dd0170340ce585a6e03aa80eae1685e46b2b2623135d84d,0x1e072535189ae13aa84eae1dca87729064ba912fd80b7602f480a6c88217,0x4822f4d0bc2429090b76029b399a5c7616e585e8f83c0d033d48e185a17d,0xd980ae2e66971d85b9617a3e0f0340ce5189ae05aa816ab064ab092cb44b,0x82dc20bcc02d300b6802d200b05d99362d908b6142f210be582e960aa582,0x715a445741455051783c0d033d34e0c9e2689e86a1e07c595cc82b320b8c,0x340cf513830b4bc4d2ce48a8222e310a8c42a4c0bd1e86a1e0694e5c559,0x3b0256c0979085d2c154b05d0d4340d0b8b129544a550095d05154145e0f,0x804ae828aa0a2f0781a067cec0b5b02dd10971445451150bc0d03526c69e,0x8ae842aa10af47a1a8741e069ad0515414552f83c0d033948e1894aa252a,0x40ce533870a6ac29ae0a6b1972ec24ab092d208ac242e0681f1365422b10,0xb81a07c4d9508ac422ba10aa842bd1e86a1d0781a4b4145505154be0f03,0x8b12c70d05154145e0f0340ce5c29ab0a6b829ace5cbb192ac64b4822909,0x588d706828aa0a2f0781a0672c86552195c14574025500948205c0d03d0e,0x5d05154145c0d03d0d891705040bb0e2ac38b90e2a438b1122e0681b874,0x358a4d510558109740455011443c0d03e26cd3830605a08148205e101584,0x7210ba582a960ba1a8681b9210]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_13 : (verifyStream 30 19 25 0x8000000000000001001800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000000080000000000000004000000000008100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000004c000000000000001100000000000000110000000000000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x811fff 0x801fff 0x172cb28a2492081c71861440c2040103081001 0x30000000000c00001059449038c005103085 0x6000000000000000175d54d13cd2ca2481c6 cert30_000_adj2_13 0 0).isSome = true := by decide +kernel
def pat_000_adj2_14 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,24),(16,14)], [(12,14),(12,15),(12,22),(12,23)])
theorem init_000_adj2_14 : buildInit pat_000_adj2_14.1 pat_000_adj2_14.2.1 pat_000_adj2_14.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000510000000000000000800000000000010080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x15fff, 0x11fff, 0xc2cb28a2492081c71861440c2040103081001, 0xc01001059449038c005103085, 0xe0000185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_14 : List Nat := [0x705958922e9a0aa682f27a1a8741e06c2d34154d05e4f4350e83c0d85238,0x92f090b9082a420bcd02b340b81c1695424bc242e420a9082f340acd02e0,0x2f080ac202d200b05d98322d420b1082e940aa502e840aa102d8685b550,0x741e06c2d34154d0564f4350e83c0d853386070a81c2e130b5102f280aca,0x81c1695424bc642e420a9082f340acd02e0705958b22e9a0aa682b27a1a8,0x420b1082e940aa502e840aa102d8685b55092f190b9082a420bcd02b340b,0xf0bc0d03396070a81c2e130b5102f280aca02f080ac202d600b05d98722d,0x402b2b98a5c32150c85d2e83c0d25258726c9e27a1a8741e06c2b3039b66,0xa5b2217228588a15d205a90170340cf9ca62b298b9842f220b5202e900b2,0x64285c28150a05b1015436d7314b28a2e190a8642cc90b41e0692d299630,0xb0b0485c24150905e24166105e48159205e2016880582e4e491682459211,0x2f900b6402b2b99a5c72151c85d2e83c0d2525c5d81c9b2789e86a1d0781,0x5399630a5b2615238588e15d205b90170340cf9ce62b398b9842f260b520,0x245b2116c285c68151a05b3017436d7334b68a2e390a8e42dc90b41e0692,0xa1d0781b0b0485c64151905e6416e105e48159205e6016980582e4e49168,0x4350d83c0d0372646ca91b2e498a9262e86a1e0681b13d3591c9b2789e86,0xae202d880a94d1435450dd0d43c0d03a2caa3229845d26154985e8da3a8f,0xa1aa286e86a1e0681d16555918232a08cb1032a824b91a2c828b2822f880,0x340e8b2b4c8c139504e5883954125c8d16c14594117cc0573016cc054a68,0x73d0d43c0d03466246b288af06cac1b2f228ac8a2e86a1e06819eb4350f0,0x68ba1a8781a067adb234350f0340e8b2b0055401550a2585097414550516,0xd5468963425d0d154345bcd43d0f0340d19893ada22bc3b2b0ecbc9a2b2,0x8852c508bc342b0d0be102b840aa1e06819b28e0d0d43c0d03a2cac03550,0x8310d52845711a59a117868561a17c6057181543c0d033655c1886a9422b,0xa9082f0781c172600ea803ae00aa802a9422b0512c644ba1a8781a068cd3,0x6430a90c2e420]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_14 : (verifyStream 30 20 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000510000000000000000800000000000010080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x15fff 0x11fff 0xc2cb28a2492081c71861440c2040103081001 0xc01001059449038c005103085 0xe0000185d54d13cd2ca2481c6 cert30_000_adj2_14 0 0).isSome = true := by decide +kernel
def pat_000_adj2_15 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,24),(16,15)], [(12,14),(12,15),(12,22),(12,23),(16,14)])
theorem init_000_adj2_15 : buildInit pat_000_adj2_15.1 pat_000_adj2_15.2.1 pat_000_adj2_15.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000910000000000000100800000000000000080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000001100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x19fff, 0x11fff, 0xc2cb28a2492081c71861440c2040103081001, 0xc40001059449038c005103085, 0xf0000185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_15 : List Nat := [0x705948922e9a0aa682f27a1a87c1e06c2d34154d05e4f4350f83c0d8523c,0x92f090b9182a460bcd02b340a81c1695c24bc242e460a9182f340acd02a0,0x2f180ac602d200b05d98322dc20b3082e9c0aa702e8c0aa302d8685b570,0x7c1e06c2d34154d0564f4350f83c0d8533c6070a81c2e130b5102f380ace,0x81c1695c24bc642e460a9182f340acd02a0705948b22e9a0aa682b27a1a8,0xc20b3082e9c0aa702e8c0aa302d8685b57092f190b9182a460bcd02b340a,0xf0bc0d033d6070a81c2e130b5102f380ace02f180ac602d600b05d98722d,0x402b2b98a5c36150d8552f83c0d25258726c9a27a1a87c1e06c2b3039b66,0xa5b2217228588a15d205a90170340ce9ca62b298b9842f220b5202e900b2,0x64285c28150a05b1015436d7314b28a2e1b0a86c2ccb0bc1e0692d299630,0xb090485c24150905e24166105e58159605e2016880582e4e491782459211,0x2f900b6402b2b99a5c76151d8552f83c0d2525c5d81c9b2689e86a1f0781,0x5399630a5b2615238588e15d205b90170340ce9ce62b398b9842f260b520,0x245b2116c285c68151a05b3017436d7334b68a2e3b0a8ec2dcb0bc1e0692,0xa1f0781b090485c64151905e6416e105e58159605e6016980582e4e49178,0x4350d83c0d0372646ca91b2e498a9262e86a1e0681b1393591c9b2689e86,0xae202d880a94d1435450dd0d43c0d03a2caa3229845d26154985e8da3a8f,0xa1aa286e86a1e0681d16555918232a08cb1032b824a91a2c828b3822f880,0x340e8b2b4c8c139504e588395c12548d16c1459c117cc0573016cc054a68,0x73f0dc3c0d03466246b288af06cac1b2f228ac8a2e86a1e06819cb4350f0,0x68ba1a8781a0672db234350f0340e8b2b0055401550a258709741c550716,0xd5468963c25d0f1543c5bcdc3f0f0340d19893ada22bc3b2b0ecbc9a2b2,0x8852c518bc342b0d0be102b840ae1e06819b28e0d0d43c0d03a2cac03550,0x8310d53845511a59a317868561a17c60571815c3c0d033655c1886a9c22a,0xa9082f0781c172600ea803ae00aa802a9c22b0512c644be1b8781a068cd3,0x6430a90c2e420]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_15 : (verifyStream 30 20 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000910000000000000100800000000000000080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000001100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x19fff 0x11fff 0xc2cb28a2492081c71861440c2040103081001 0xc40001059449038c005103085 0xf0000185d54d13cd2ca2481c6 cert30_000_adj2_15 0 0).isSome = true := by decide +kernel
def pat_000_adj2_16 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,24),(16,18)], [(12,14),(12,15),(12,22),(12,23),(16,14),(16,15)])
theorem init_000_adj2_16 : buildInit pat_000_adj2_16.1 pat_000_adj2_16.2.1 pat_000_adj2_16.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000102000000000000000100000000000004110000000000000000800000000000000080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000011000000000000001100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x51fff, 0x11fff, 0xc2cb28a2492081c71861440c2040103081001, 0x1000c00001059449038c005103085, 0x120000185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_16 : List Nat := [0xa11aba5a9781a6a6b0e4f1344f4350f03e2c2b3039b66f1b46f4b52f0349,0x2ea50bca42b290b2a029b3c885b22162285d50165405c0d03396121b846a,0x32962845921162285d0a16a40540ce54584c02b8632a18ca42b2ea44b294,0x4948125a0a16a485b48166405467194b1422c908b1142e850b5202a067ae,0x7194b3422c908b1142e850b5202e0672aac21035c80d7466551996b26560,0x24a4092d050b5242dac0b3202a338ca59a116484588a174285a9017033d,0x71885b221683c0d033d4ce185a1741e472565081aec06ba332a8ccb5932b,0xa10ae18ca8632ec64a9512c884ba222a888b4822ca50b62029b38ca59211,0x28aa4a2d050b8142d210bc882c900ae2e32964845c6216c885a0f0340ce5,0x2689e86a1e07c58484c2cc30bc442d110b8282e420b4802e0705d92962e9,0x2d930b11c2ea80b2a02e06819cb090dc275509d5d2d4bc0d3535c5d81c9e,0x2a0672a2e26015c33950ce5217977225b4a17d285e72159c8597014d9e4c,0xa339ca58a116c84588e174385b9015033d7394b1422d908b11c2e870b720,0x1703395571181ae406ba732a9ccb7932b064a4192d0d0bd242da40b7202,0x1519ce52cd08b6422c470ba1c2dc80b819eb9ca59a116c84588e174385b9,0xd0ba0f2392ba8c0d76035d39954e65bc995832520c968685e9216d605b90,0x25d11154445e4116d285b3014d9ce52d908b8cc2d930bc1e06819ea670c2,0x6c805717394b6422e330b64c2f0781a0672508570ce54339763254a89644,0xe62169885c34152105e40170382ecb4b174945525168685c1a179085e4c1,0x6052a814ae012b51e86a1e06819e9a70e4f1344f4350f03e2c246616e185,0xa6e2e980ba1a8781a0644e91347204ac812d218ba4a2a928ba1e0681a171,0x56a3d0d43c0d033d44e14866e929aa4a6e168598781a9e2c4d96e12e9b8a,0x53383090b8442cc4cba232f314acc52a444b41ec6b1e46b4e4c559315a44,0x1c3039540e572115d08954225a09174350f03a2ccd2d4ba8f4350f0340ce,0xd4791af30455411562115cc29530a58c2168320f034d547a1a8781a0672b,0x194290741e069ab9c2a3d0d43c0d03396842aa10ad402b100ab0741ec6b1,0x72d08554215a8056201560e83d8d6328f235a628aa8a2ad422b98d2a634b,0xb838645a09148245e11158445d04154105d0d43c0d98d70547a1a8781a06,0xad47a1a8781a067cd3828245d06154185c06150185888174350d83a2cc8,0xa431749455251743c0d03726242b500ae002a80]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_16 : (verifyStream 30 18 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000102000000000000000100000000000004110000000000000000800000000000000080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000011000000000000001100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x51fff 0x11fff 0xc2cb28a2492081c71861440c2040103081001 0x1000c00001059449038c005103085 0x120000185d54d13cd2ca2481c6 cert30_000_adj2_16 0 0).isSome = true := by decide +kernel
def pat_000_adj2_17 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,24),(16,19)], [(12,14),(12,15),(12,22),(12,23),(16,14),(16,15),(16,18)])
theorem init_000_adj2_17 : buildInit pat_000_adj2_17.1 pat_000_adj2_17.2.1 pat_000_adj2_17.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000001020000000000000002000000000000000100000000000008110000000000000000800000000000000080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000004c0000000000000011000000000000001100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x91fff, 0x11fff, 0xc2cb28a2492081c71861440c2040103081001, 0x40000c00001059449038c005103085, 0x130000185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_17 : List Nat := [0xa11aba5a9781a4a4b064f1344f4350f03e2c2b3039b66f1b46f4b52f034d,0x2ea50bca42b290b2a029b3c885b22162285d50165405c0d03396161b846a,0x36962845921166285d0a16a40540ce54584402b8632a18ca42b2ea44b294,0x4948125e0a16a485b48166c054671b4b1422c908b3142e850b5202a067ae,0x71b4b3422c908b3142e850b5202e0672aac21035c80d746e551b96b2e560,0x24a4092f050b5242dac0b3602a338da59a116484598a174285a9017033d,0x71885f221683c0d033d48e185a17c1e472565081aec06ba372a8dcb5972b,0xa10ae18ca8632ec24a9512c884ba222a888b4822ca50b62029b38da59211,0x68aa5a2f050b8142d210ac882c900ae2e36964845c6217c885a0f0340ce5,0x2689e86a1e07c58484c2cc30bc442d110a8282e420b4802e0705d92962e9,0x2d930b11c2ea80b2a02e06819cb0b0dc275509d5d2d4bc0d2525c5d80c9e,0x2a0672a2e22015c33950ce5217977225b4a17d285e72159c8597014d9e4c,0xa339da58a116c84598e174385b9015033d73b4b1422d908b31c2e870b720,0x1703395571181ae406ba772a9dcb7972b064a4192f0d0bd242da40b7602,0x1519ced2cd08b6422cc70ba1c2dc80b819eb9da59a116c84598e174385b9,0xd0be0f2392ba8c0d76035d3b954ee5bcb95832520c978685e9216d605bb0,0x25d11154445e4116d285b3014d9ced2d908b8cc2f930bc1e06819ea470c2,0x6c8057173b4b6422e330be4c2f0781a0672508570ce54339761254a89644,0xe62169885434152105e40170382ecb4b174b4552d178685c1a17908564c1,0x6052a814aa012bd1e86a1e06819e9a7064f1344f4350f03e2c246616e185,0xa6e2e980ba1a8781a0644e91347604ad812f218ba5a2a968aa1e0681a171,0x57a3d0d43c0d033d44e1c866e969aa5a6e168598681a9e2c4d96e12e9b8a,0x523830b0b84c2cc4caa232f314acc52a4c4bc1ec6b1e46b4e5c559715a44,0x1c30195406572115d08954225a09174350f03a2ccd2d4be8f4350f0340ce,0xd4791af30455411562115cc29530a58c2168320f0349747a1a8781a0672b,0x194290741e0692b9c3a3d0d43c0d03396842aa10ad402b100af0641ec6b1,0x72d08554215a80562015e0c83d8d6328f235a628aa8a2ad422b98d2a634b,0xb838645a09148245e11158445d04154105d0d43c0d98d70747a1a8781a06,0xaf47a1a8781a067cd3828245d06154185c06150185888174350d83a2cc8,0xe43174b4552d1543c0d03726242b500ae002a80]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_17 : (verifyStream 30 18 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000001020000000000000002000000000000000100000000000008110000000000000000800000000000000080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000004c0000000000000011000000000000001100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x91fff 0x11fff 0xc2cb28a2492081c71861440c2040103081001 0x40000c00001059449038c005103085 0x130000185d54d13cd2ca2481c6 cert30_000_adj2_17 0 0).isSome = true := by decide +kernel
def pat_000_adj2_18 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,16),(12,24)], [(12,14),(12,15),(12,22),(12,23),(16,14),(16,15),(16,18),(16,19)])
theorem init_000_adj2_18 : buildInit pat_000_adj2_18.1 pat_000_adj2_18.2.1 pat_000_adj2_18.2.2 = some (0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000000080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000cc0000000000000011000000000000001100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x11fff, 0x1fff, 0xc2cb28a2492081c71861440c2040103081001, 0xc00001059449038c005103085, 0x185d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_adj2_18 : List Nat := [0xa0a8282f26c9e86a1e07c595c9b2789a27a1a8781b0acc0d2d4bc0d0341,0x414179344f63c8d78d6c6048a8122e0a0a8282f26c9e86a1e07c5948122e,0x40e0b530a05428170b42f4b52e0b6acd8c06550195d04554115288570505,0x3630a054281663e0d83c0d0382daa405708654219785856161628858cf03,0xe0d83c0d0382dc401d7255592057026540996aa2531016c405c0d03626cd,0x8682a1a0bc9b27a1a8781b1655d81c9b2789a27a1a8781b0b0a054281663,0x50505e4d1358f235a35b18322a0c8b8682a1a0bc9b27a1a8781b16520c8b,0xd0382d4c68151a05c2d0bd2d4b82dabb63019540657411550454a215c141,0x4d8c68151a05b8f8360f0340e0b6a9015c21950865e1e1587858a21633c0,0xf8360f0340e0b710035c95565815c0b9502e5aa894cc05b30170340f89b3,0xb439364f1344f4350f03e2c595264726c9e2689e86a1e06c2c68151a05b8,0xa9785a1705a52686032a80cae822aa08a9442b8292a0a4bc9a27a1e069c8,0xc502cc7c1b0781a0705a5c502b140b29cc7c1b0781a0705b9c502b140ba5,0x81a0705a9895aa256b815aa056b805aa016b4482da781a07c4d9c687140a,0xbc9a26a1e06948b426c8e4d93c4d13d0d43c0f8b1657140ac502cc7c1b07,0x5b9cd02b340ba5a9785a1705a53686032a80cae822aa08a9442b8292a0a4,0x7c4d9c687340acd02dc7c1b0781a0705a5cd02b340b29dc7c1b0781a070,0xacd02dc7c1b0781a0705a9895aa256b815aa056b805aa016b4582ca781a,0x222dd30954c25c2d0bc0d03526c89e1a70e4d93c4d13d0d43c0f8b165734,0x8d63d0d43c0d033e6012a804aec6b1e86a1e06819f2c78c04b5012dc88b5,0x78c04b5012dc88b5222dd10954425c2d0bc0d03526c69e2270c02550095d,0xd63d0d43c0d033e68c2aa30ae884aa212f130ac4c2f220ac882e06819b24,0x52f6358f4350f0340ce9338696a5ec6b1e86a1e06819d2470c02550095d8,0x36358f4350f0340ce9b1ac7a1a8781a0674b1c34b]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_adj2_18 : (verifyStream 30 17 25 0x10000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000000080000000000000004000000000010100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000cc0000000000000011000000000000001100000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x11fff 0x1fff 0xc2cb28a2492081c71861440c2040103081001 0xc00001059449038c005103085 0x185d54d13cd2ca2481c6 cert30_000_adj2_18 0 0).isSome = true := by decide +kernel
def subatlas_000_adj2 : List AtlasEntry := [pat_000_adj2_0, pat_000_adj2_1, pat_000_adj2_2, pat_000_adj2_3, pat_000_adj2_4, pat_000_adj2_5, pat_000_adj2_6, pat_000_adj2_7, pat_000_adj2_8, pat_000_adj2_9, pat_000_adj2_10, pat_000_adj2_11, pat_000_adj2_12, pat_000_adj2_13, pat_000_adj2_14, pat_000_adj2_15, pat_000_adj2_16, pat_000_adj2_17, pat_000_adj2_18]
set_option maxRecDepth 200000 in
def subcov_000_adj2 : List Nat := [0x85103081001d7385d65544d24503ce34c2ca2481c61440c20400358e0e30,0x51349140f38d30b289207185103081002d759551349140f38d30b2892071,0xc2040135cf1759551349140f38d30b289207185103081003d63c3cc17595,0x4503ce34c2ca2481c61440c2040175d65544d24503ce34c2ca2481c61440,0x71a61651240e30a20610200d9c80e6d9bc6d1bd2d4bc8d656305d65544d2,0x80c2eb2aa2692281e71a61651240e30a20610200f9e80c2eb2aa2692281e,0x9449038c2881840804ec2eb2aa2692281e71a61651240e30a206102011a4,0x18510308100ace40736cde368de96a5e46bab9830bacaa89a48a079c6985,0x9140f38d30b28920718510308100bcf4061759551349140f38d30b289207,0xc20403761759551349140f38d30b28920718510308100cd2406175955134,0xc2881840807672034b52f0340cc585d65544d24503ce34c2ca2481c61440,0x8a079c69859449038c2881840807e7a030bacaa89a48a079c69859449038,0x8e9a030bacaa89a48a079c69859449038c2881840808692030bacaa89a4,0x1a61651240e30a206102025b0bacaa89a48a079c69859449038c28818408,0xc2eb2aa2692281e7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_000_adj2 : (verifyCover subatlas_000_adj2 12 24 0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000110000000000000000800000000000000080000000000000004000000000000100400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0xffffff 0x11fff 0xfff 0x2cb28a2492081c71861440c2040103081001 0xc00001059449038c005103085 0x5d54d13cd2ca2481c6 subcov_000_adj2 0 0).isSome = true := by decide +kernel
private theorem no30_000_adj2 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_000_adj2.1 → j < pat_000_adj2.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_000_adj2.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_000_adj2.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_000_adj2
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_000_adj2 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_000_adj2
  simp only [subatlas_000_adj2, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_0) ok30_000_adj2_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_1) ok30_000_adj2_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_2) ok30_000_adj2_2
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_3) ok30_000_adj2_3
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_4) ok30_000_adj2_4
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_5) ok30_000_adj2_5
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_6) ok30_000_adj2_6
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_7) ok30_000_adj2_7
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_8) ok30_000_adj2_8
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_9) ok30_000_adj2_9
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_10) ok30_000_adj2_10
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_11) ok30_000_adj2_11
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_12) ok30_000_adj2_12
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_13) ok30_000_adj2_13
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_14) ok30_000_adj2_14
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_15) ok30_000_adj2_15
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_16) ok30_000_adj2_16
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_17) ok30_000_adj2_17
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_000_adj2_18) ok30_000_adj2_18

theorem init_000_indep : buildInit pat_000_indep.1 pat_000_indep.2.1 pat_000_indep.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000000400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x3cf00000000000003cf0000000000000cf30000000000000cf30000000000000f3c0000000000000f3c00000000000003cf00000000000003cf0000000000000cf30000000000000cf30000000000000f3c0000000000000f3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0xfff, 0xfff, 0x2cb28a2492081c71861440c2040103081001, 0x59449038c005103085, 0x5d54d13cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_000_indep : List Nat := [0x706c1d0641e0681a3183a0c83c0d0341606819a90335606819890331]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_000_indep : (verifyStream 30 8 24 0x800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000000400000000000c00020000000000030001000000000000c00080000000000030004000000000000c0020000000000003001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x3cf00000000000003cf0000000000000cf30000000000000cf30000000000000f3c0000000000000f3c00000000000003cf00000000000003cf0000000000000cf30000000000000cf30000000000000f3c0000000000000f3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0xfff 0xfff 0x2cb28a2492081c71861440c2040103081001 0x59449038c005103085 0x5d54d13cd2ca2481c6 cert30_000_indep 0 0).isSome = true := by decide +kernel
theorem init_002 : buildInit pat_002.1 pat_002.2.1 pat_002.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000000009000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0x7fffff, 0x1fff, 0xfff, 0xb28a2492071c61881440c2040103081001, 0xb31448c3cd005103085, 0x5954d140e2ca2481c6) := rfl
def pat_002_0 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(8,12),(11,12),(6,13),(6,14),(7,15),(7,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(12,13)], [])
theorem init_002_0 : buildInit pat_002_0.1 pat_002_0.2.1 pat_002_0.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000104000000000000029000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0x7fffff, 0x3fff, 0x1fff, 0xb28a2492071c61881440c2040103081001, 0x30b31448c3cd005103085, 0xd5954d140e2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_002_0 : List Nat := [0x2c39364f1344f4350f03e2ba64f1344f4350f03e2bad6d5bd2d4bc0d0335,0x4791acb89856261663d0d4360f0340d05c4c2b130b31e86a1b0781a067a7,0xaaa02ae930aa4c2b210b5402e86a1a16a44f1a5a97c9b2789a27b1ac6d19,0x4aee12e480a9202d2731e06819d2280e26158985d0d43e0d83c0d033d680,0x9b2789a27b1ac791aca8b0e26158985d0d43e0d83c0d0342644ca9132fb8,0x4960c8bc882b220ba1a87c1e0681a0b0645e44159105d0d43e0f0340cf5c,0x2b880b6202b46c19069cc31972245489164905f1015c405b1015a360c83,0xba1a86c1e06819eaab0e4d93c4d13d8d63c8d658632e448a9122c920be2,0x2b980b6602f46c190692c3917930564c174350d83c0d034161c8bc982b26,0xe5c99152645b2417cc0573016cc05e8d8320d398672e4c8a9322d920be60,0xd0382c4c10550415d0d43e0d83c0d034138f1c9b2789a27b1ac791acb0c,0xba212a884b31e06819ca278d1d9547654c497c225708970c45431164445c,0x5ca6152985ec615b1854c617c8855a81692054a40e19132a44cbe212b884,0x8360f0340d09240644ca9132f884ae212e884aa212cc781a0672e431590c,0x350f8360f0340cf523c7012ac04ae86a1f06c1e0681a138095602574350f,0x5a045a8116288598e43c0d49108ae882aa20af402ad00af46d1d0781a6b4,0x7a01568057a368c83c0d2533c686a1f06c1e06819e91165e41159045e811,0x340cf4a8b2f218ac862f418ad062d418b5442cc761e06a48845744155105,0x6bcc0ab302b980aa602b91caa472b8a62a298bc9b068c72034350f8360f0,0x781a068492012265f3095cc25d30954c25c9015240598f0340ce9140311,0x34350f8360f0340d09a1a87c1b]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_002_0 : (verifyStream 30 20 23 0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000104000000000000029000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0x7fffff 0x3fff 0x1fff 0xb28a2492071c61881440c2040103081001 0x30b31448c3cd005103085 0xd5954d140e2ca2481c6 cert30_002_0 0 0).isSome = true := by decide +kernel
def pat_002_1 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(8,12),(11,12),(6,13),(6,14),(7,15),(7,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(12,14)], [(12,13)])
theorem init_002_1 : buildInit pat_002_1.1 pat_002_1.2.1 pat_002_1.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000001040000000000000004000000000000049000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x10000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x5fff, 0x1fff, 0xb28a2492071c61881440c2040103081001, 0xc00b31448c3cd005103085, 0xe5954d140e2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_002_1 : List Nat := [0xac39364f1344f4350f03e2ba64f1344f4350f03e2bad6d5bd2d4bc0d0339,0x4791acb89856261663f0dc360f0340d05c4c2b130b31f86e1b0781a067a6,0xaae02ab230ba442a910b5402e86a1a16a44f1a5a97c9b2789a27f1bc6d19,0x4aee12e480a9202d2731e06819b2280e26158985f0dc3e0d83c0d033d780,0x9b2789a27f1bc791aca8b0e26158985f0dc3e0d83c0d0342644ca9132fb8,0x4960d8bc882b220be1b87c1e0681a0b06c5e44159105f0dc3e0f0340cf5c,0x2b880b6202b46c19069cc31972245489164b05f1015c405b1015a360c83,0xbe1b86c1e06819eaab0e4d93c4d13f8de3c8d658632e448a9122c960be2,0x2b980b6602f46c190692c3b17930564c17c370d83c0d034161d8bc982b26,0xe5c99152645b2c17cc0573016cc05e8d8320d398672e4c8a9322d960be60,0xd0382c4c10550415f0dc3e0d83c0d034134f1c9b2789a27f1bc791acb0c,0xba212a884b31e06819aa278d0d95436544497c225708970c45431164445c,0x5ca6152985ec615b1854c616c8855a81692054a40d19132a44cbe212b884,0x8360f0340d09240644ca9132f884ae212e884aa212cc781a066aec315b0c,0x370f8360f0340cf523c5012a404af86e1f06c1e0681a12809520257c370f,0x5a045a8116288598e43c0d49308ae882aa20af402ad00af46d1d0681a6bc,0x7a01568057a368c8340d2533c786e1f06c1e06819e91165ec115b045e811,0x340cf4a8b2f618ad862f418ad062d418b5442cc761e06a49845744155105,0x6bcc0ab302b880aa202b90caa432b8a62a298ac99068c6a03c370f8360f0,0x781a068492012265f3095cc25d30954c25c9015240598f0340cd9140311,0x3c370f8360f0340d09e1b87c1b]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_002_1 : (verifyStream 30 20 23 0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000001040000000000000004000000000000049000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x10000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x5fff 0x1fff 0xb28a2492071c61881440c2040103081001 0xc00b31448c3cd005103085 0xe5954d140e2ca2481c6 cert30_002_1 0 0).isSome = true := by decide +kernel
def pat_002_2 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(8,12),(11,12),(6,13),(6,14),(7,15),(7,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(12,15)], [(12,13),(12,14)])
theorem init_002_2 : buildInit pat_002_2.1 pat_002_2.2.1 pat_002_2.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000010800000000000000040000000000000004000000000000089000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x9fff, 0x1fff, 0xb28a2492071c61881440c2040103081001, 0x30000b31448c3cd005103085, 0xf5954d140e2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_002_2 : List Nat := [0x223334cfb36cf4350f03a2ba4cfb36cf4350f03a2bac6d1bc2d0bc0d033d,0x781a2b29854a61663d0d4360f0340ce594c2a530b31e86a1b0781a066a8,0xaaa12ae130a84c2b090b5402e86a1a16a58d1a5a9789a27c9b27a1a86c19,0x4aee12e480a9202da731e0681a12c70ca6152985d0d43e0d83c0d0335684,0x9a27c9b27a1a8781a2a488ca6152985d0d43e0d83c0d033a644ca9132fb8,0x516888b8882a220ba1a87c1e06819cb4445c44151105d0d43e0f0340cd58,0x229188b8622f06c1e06acc09950265f1095c425631148c45c31178360f03,0xba1a86c1e06819aa688c4d13e4d93d0d43c0d158132a04cbe212b884ac6,0x29198b8662b07c1e06a2d3117130544c174350d83c0d03396988b8982a26,0x6541997cc25730958cc5233170cc560f83c0d598332a0ccbe612b984ac66,0xd0382c4d10554415d0d43e0d83c0d033940d189a27c9b27a1a8781a2b06,0xbd00ab402bc1b0781aaa8684c197c36570d974625518978c45631164445c,0x1a069cc41951065e8195a065a819511458d21643c0d03496422b820aa082,0x57a015680578360f035154d18832a20cbd032b40cb5032a228b1a42c878,0xf0340d398872a21cbd072b41cb5072a228b1a42c8781a0692c8457041541,0x70585634686a1f06c1e06819ab10e544397a0e568396a0e544516348590,0xa12a284bca82b2a0b4802e070599c472b11cb8a12a284bca82b2a0b4802e,0x630b98c2a630b9502a540b21e069481c34350f8360f0340cd5c472b11cb8,0x1e06a4a9c3041541057a01568056a328f8360f035650e1a2a2a8a8bd8c2b,0xd0d43e0d83c0d033a6082a820af402ad00ad4651f06c]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_002_2 : (verifyStream 30 20 23 0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000010800000000000000040000000000000004000000000000089000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x9fff 0x1fff 0xb28a2492071c61881440c2040103081001 0x30000b31448c3cd005103085 0xf5954d140e2ca2481c6 cert30_002_2 0 0).isSome = true := by decide +kernel
def pat_002_3 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(8,12),(11,12),(6,13),(6,14),(7,15),(7,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(12,16)], [(12,13),(12,14),(12,15)])
theorem init_002_3 : buildInit pat_002_3.1 pat_002_3.2.1 pat_002_3.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000108000000000000000800000000000000040000000000000004000000000000109000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000001000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x11fff, 0x1fff, 0xb28a2492071c61881440c2040103081001, 0xc00000b31448c3cd005103085, 0x105954d140e2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_002_3 : List Nat := [0xa23334cfb36cf4350f03a2ba4cfb36cf4350f03a2bac6d1bc2d0bc0d0341,0x781a2b29854a61663f0dc360f0340ce594c2a530b31f86e1b0781a066a7,0xaae12ab0b0b8442a110b5402e86a1a16a58d1a5a9789a27c9b27e1b86c19,0x4aee12e480a9202da731e06819f2c70ca6152985f0dc3e0d83c0d0335784,0x9a27c9b27e1b8781a2a488ca6152985f0dc3e0d83c0d033a644ca9132fb8,0x516898b8882a220be1b87c1e06819cb44c5c44151105f0dc3e0f0340cd58,0x229188b8622f06c1a06acc09950265f1095c425631148c45c31178360d03,0xbe1b86c1e06819aa688c4d13e4d93f0dc3c0d158132a04cbe212b884ac6,0x29198b8662b07c1a06a2d3317130544c17c370d83c0d03396998b8982a26,0x6541997cc25730958cc5233170cc560f8340d598332a0ccbe612b984ac66,0xd0382c4d10554415f0dc3e0d83c0d03393cd189a27c9b27e1b8781a2b06,0xbd00ab402bc1b0681aaa86844197c36570d974225508978c45631164445c,0x1a069ccc1953065e8195a065a819511458d61643c0d03496c22b820aa082,0x57a015680578360d035154d19832a60cbd032b40cb5032a228b1ac2c878,0xf0340d399872a61cbd072b41cb5072a228b1ac2c8781a0692d8457041541,0x70585634786e1f06c1e06819ab30e54c397a0e568396a0e544516358590,0xa12a284bca82b2a0b4802e070599c472b11cb8a12a284bca82b2a0b4802e,0x610b9842a610b9502a540b21e069479c3c370f8360f0340cd5c472b11cb8,0x1a06a4a9c3041541057a01568056a328f8360d035650e1a2a2a8a8bd842b,0xf0dc3e0d83c0d033a6082a820af402ad00ad4651f06c]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_002_3 : (verifyStream 30 20 23 0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000108000000000000000800000000000000040000000000000004000000000000109000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000001000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x11fff 0x1fff 0xb28a2492071c61881440c2040103081001 0xc00000b31448c3cd005103085 0x105954d140e2ca2481c6 cert30_002_3 0 0).isSome = true := by decide +kernel
def pat_002_4 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(8,12),(11,12),(6,13),(6,14),(7,15),(7,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(12,18)], [(12,13),(12,14),(12,15),(12,16)])
theorem init_002_4 : buildInit pat_002_4.1 pat_002_4.2.1 pat_002_4.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000012000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000000409000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000010000000000000001000000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x41fff, 0x1fff, 0xb28a2492071c61881440c2040103081001, 0xc00000000b31448c3cd005103085, 0x125954d140e2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_002_4 : List Nat := [0xa23334cfb36cf43c0d03a2ba4cfb36cf43c0d03a2bad6d5bd2d4bc0d0349,0x8997c425710974c4598d83c0ce59132a44cbe212b884ba622cc6c1e066a7,0x4bc9e26898c791ad39885662170885cc2174105504164805c0d0b4b22654,0x3095cc25d33166360f03354110c22a908aba02aa80ab8442a110bcc52b31,0x82a820b2402e0685a59132a44cbe612b984ba662cc6c1e0672c89952265f,0x1554055c22150885e669599a5e4f1344c63c8d69ccc2b330b84c2e630ba0,0xab856ae174350d83e0f0340d4534462689f26c9ec6b1e068a611548455d0,0x5b2817d40575016c805d0f0340da96507570ad5c2e86a1b07c1e0681aab,0x577016d390f0340d396547570ad5c2e86a1b07c1e0681a8b159545655ca,0x364f6358f03457570ad5c2e86a1b07c1e0681ab3242549097224548917dc,0x8116288598f0340cf5908ae882aa20af402ad00af06c1e06726a831344f9,0x8822a208bd022b408b5022c510b31e0681a111965c41151045e8115a045a,0xb5062c510b31e06819eb2115d10554415e8055a015e0d83c0cd4e50232cb,0x9710c544317a0c568316a0c58a21663c0d0342232cb8862a218bd062b418,0xa0a5682978a85c8815220595016a3c0cd9a5e86a1f06c1e0681a8a6a0465,0xbca92b2a4b8ac2a2b0b4842f070585650686a1f06c1e0681a8b08a542297,0xf8360f0340d45c472b11cbca92b2a4b8ac2a2b0b4842f070599c472b11c,0x15a8ca3e0d83c0cd8e546882aa20af402ad00ad4651f06c1e06746aa3435,0x84d2f434ad0d2e544a9512f150b9302a4c0b819b26a8d10554415e8055a0,0x34350f8360f0340d58]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_002_4 : (verifyStream 30 20 23 0x80000000000000004000000000000000400000000000000020000000000000012000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000000409000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000010000000000000001000000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x41fff 0x1fff 0xb28a2492071c61881440c2040103081001 0xc00000000b31448c3cd005103085 0x125954d140e2ca2481c6 cert30_002_4 0 0).isSome = true := by decide +kernel
def pat_002_5 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(8,12),(11,12),(6,13),(6,14),(7,15),(7,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(12,19)], [(12,13),(12,14),(12,15),(12,16),(12,18)])
theorem init_002_5 : buildInit pat_002_5.1 pat_002_5.2.1 pat_002_5.2.2 = some (0x80000000000000004000000000000000400000000000000120000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000000809000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000005e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x81fff, 0x1fff, 0xb28a2492071c61881440c2040103081001, 0x30000000000b31448c3cd005103085, 0x135954d140e2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_002_5 : List Nat := [0xa23334cfb36cf43c0d03a2ba4cfb36cf43c0d03a2bad6d5bd2d4bc0d034d,0x8997c425710974c4598d8340ce59132a44cbe212b884ba622cc6c1a066a7,0x4ac9e26898c791ad39885662150885dc217c105704164805c0d0b4b22654,0x3095cc25d33166360d03354110c22a908abe02ab80ab84c2a130bcc52b31,0x82b820b2402e0685a59132a44cbe612b984ba662cc6c1a0672c89952265f,0x155c055c26150985e669599a564f1344c63c8d69ccc2b330a84c2ee30be0,0xab856ae17c370d83e0f0340d4524462689f26c9fc6f1e068a611548455f0,0x5b2817d40575016d805d0f0340da96507570ad5c2f86e1b07c1e0681aab,0x577016d390f0340d296547570ad5c2f86e1b07c1e0681a8b159545655ca,0x364fe378f03457570ad5c2f86e1b07c1e0681ab3242549097224548917dc,0x8116288598f0340cf5b08ae882aa20af402ad00af06c1a06726a831344f9,0x9822a608bd022b408b5022c510b31e0681a111965cc1153045e8115a045a,0xb5062c510b31e06819eb6115d10554415e8055a015e0d8340cd4e50232cb,0x9730c54c317a0c568316a0c58a21663c0d0342232cb9862a618bd062b418,0xa0a5682978a85c8815220595016a340cd9a5f86e1f06c1e0681a8a4a0465,0xbca92b2a4b8ac2a2b0b4842f070585650786e1f06c1e0681a8b08a542297,0xf8360f0340d45c472b11cbca92b2a4b8ac2a2b0b4842f070599c472b11c,0x15a8ca3e0d8340cd8e546882aa20af402ad00ad4651f06c1a06746aa3c37,0x84d2f434ad0d2e544a9512f150b9302a4c0a819b24a8d10554415e8055a0,0x3c370f8360f0340d58]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_002_5 : (verifyStream 30 20 23 0x80000000000000004000000000000000400000000000000120000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000000809000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000005e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x81fff 0x1fff 0xb28a2492071c61881440c2040103081001 0x30000000000b31448c3cd005103085 0x135954d140e2ca2481c6 cert30_002_5 0 0).isSome = true := by decide +kernel
def pat_002_6 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(8,12),(11,12),(6,13),(6,14),(7,15),(7,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(12,20)], [(12,13),(12,14),(12,15),(12,16),(12,18),(12,19)])
theorem init_002_6 : buildInit pat_002_6.1 pat_002_6.2.1 pat_002_6.2.2 = some (0x80000000000000004000000000000001400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000001009000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x101fff, 0x1fff, 0xb28a2492071c61881440c2040103081001, 0xc00000000000b31448c3cd005103085, 0x145954d140e2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_002_6 : List Nat := [0xac39364f1344f4350f03e2ba64f1344f4350f03e2bac6d1bc2d0bc0d0351,0x8997c425710970c4598d83c0d059132a44cbe212b884b8622cc6c1e067a6,0xb89f26c988781a331885462174885882175105544164805c0d0b4b22654,0x3095cc25c33166360f033d3960c22a908aba02aa80ab8652a194b8c42a31,0x82aa20b2402e0685a59132a44cbe612b984b8662cc6c1e0682c89952265f,0x1554055c32950ca5c66151985c4f9364c43c0d198cc2a330ba4c2c430ba8,0x49917cc0573015a3e8f0340d25558726c9e2689e86a1e46b2611548455d0,0x445751168845c0f4350da914864c8a9322f980ae602b47d1e0681a6b2645,0x340d5914c64c8a9322f980ae602b47d1e0681a4b9515654558a45a2917d,0x8a9322f980ae602b47d1e0681a73026540997dc25770972405490169398f,0xd5a50aa942ba10aa842b100af06c1e06827a439364f1344f4350f235964c,0x8b5422c410b31e06819d11165e61159845ea115a845aa116208598f0340c,0x19ab4a15528574215508562015e0d83c0cf5048222cbcc22b308bd422b50,0xa316a8c58821663c0d033a222cbcc62b318bd462b518b5462c410b31e068,0x82b220b4802e070585a5ec6b1f46d1e0681a4a2904459798c566317a8c56,0x258232a08cbc052b014bc882b220b4802e0705998232a08cbc052b014bc8,0x52b554bd952b654b8542f540ad502ca80a51e067caa436358fa368f0340d,0x904c2942ba10aa842b100ad4651f06c1e06847a636358fa368f0340d25d5,0x40d39a5ec6b1f46d1e0681a72298528574215508562015a8ca3e0d83c0cf,0x36358fa368f03]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_002_6 : (verifyStream 30 20 23 0x80000000000000004000000000000001400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000001009000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x101fff 0x1fff 0xb28a2492071c61881440c2040103081001 0xc00000000000b31448c3cd005103085 0x145954d140e2ca2481c6 cert30_002_6 0 0).isSome = true := by decide +kernel
def pat_002_7 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(8,12),(11,12),(6,13),(6,14),(7,15),(7,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22)], [(12,13),(12,14),(12,15),(12,16),(12,18),(12,19),(12,20)])
theorem init_002_7 : buildInit pat_002_7.1 pat_002_7.2.1 pat_002_7.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000000009000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000001de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x1fff, 0xfff, 0xb28a2492071c61881440c2040103081001, 0xb31448c3cd005103085, 0x5954d140e2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_002_7 : List Nat := [0x4d93c4d13d0d43c0f8ae993c4d13d0d43c0f8aeb1b46f0b42f0340d55530,0xf1095c425c31166360d0341644ca9132f884ae212e188b31b06819e9ab0e,0x7c9b2621e068cc62151885522166085f4415d105920170342d2c89952265,0x730970cc598d8340cf4e58308aa422af80aae02ae1b4a86d2e310a8c42a2,0x882c900b81a169644ca9132f984ae612e198b31b0681a0b226548997cc25,0x1570da54369719854661513e4d9310f03466330a8cc2a930b30c2fa20ae,0x5f1015c40568fa3c0d03495161c9b2789a27e1b8791ac9845521157c0557,0xd445a611703d0d436a45219322a4c8be202b880ad1f4781a069ac9915264,0x35245319322a4c8be202b880ad1f4781a0692e54559515629168a45f5115,0xc8be202b880ad1f4781a069cc09950265f7095dc25c90152405a4e63c0d0,0x42aa50af842ae10acc02bc1b0681a09e90e4d93c4d13f0dc3c8d659322a4,0x8b1042cc781a067444597b8456e117a8456a116a8458821663c0d033569,0xd28554a15f0855c215980578360d033d412088b2f708adc22f508ad422d5,0xaa316208598f0340ce888b2f718adc62f518ad462d518b1042cc781a066a,0x882d200b81c161297f1bc7d1b4781a06928a411165ee315b8c5ea315a8c5,0x8ca8232f014ac052f220ac882d200b81c166608ca8232f014ac052f220ac,0x552f654ad952e150bd502b540b2a02946819f2890f8de3e8da3c0d034960,0xa50af842ae10acc02b51947c1b0681a11e98f8de3e8da3c0d03497554ad,0xe297f1bc7d1b4781a069c8a614a15f0855c21598056a328f8360d033e413,0x89a27a9aa7a1a8781a06ba44f5354f4350f0340d7462f8de3e8da3c0d034,0xc0d03c3059591a47d1b47c1b0781a07860b0923e8da3e0d83c0d03c30585,0x970b98f0340cd90343d1191a47d1b47c1b0781a07860b2923e8da3e0d83,0xa9132f884ae212d884a6212cc6c1e06819b3226548997c42571096c42531,0xb0781a066cc89952265f3095cc25b3094cc25c2e63c0d03363cd1044644c,0x98598c171105490170340cd935049119132a44cbe612b984b66129984b31,0x2a04cbe212b884b62129884b31b0781a06a442297a0a568296a0a5282978,0xa442297a0a568296a0a5282978985c4c166105490170340cd92504d11813,0x37a5a9785a1765a9c4469118132a04cbe612b984b66129984b31b0781a06,0x346604ca8132e24ca8932e37a5a9785a1765a9d446044a8112e244a8912e,0x10882ae00aa802ae044a8112e244a8912d27850b53888da231344f9364f0,0x711189a27c9b2781a311055c01550055c09950265c49951265a4f0a16a75,0x189a27c9b2781a331344f9364f0346]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_002_7 : (verifyStream 30 21 23 0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000000009000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000001de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x1fff 0xfff 0xb28a2492071c61881440c2040103081001 0xb31448c3cd005103085 0x5954d140e2ca2481c6 cert30_002_7 0 0).isSome = true := by decide +kernel
def subatlas_002 : List AtlasEntry := [pat_002_0, pat_002_1, pat_002_2, pat_002_3, pat_002_4, pat_002_5, pat_002_6, pat_002_7]
set_option maxRecDepth 200000 in
def subcov_002 : List Nat := [0x9207185103081001ce3059551349140f38d30b289207185103081000cd30,0x59551349140f38d30b289207185103081002cf3059551349140f38d30b28,0x9207185103081004d23059551349140f38d30b289207185103081003d030,0x59551349140f38d30b289207185103081005d33059551349140f38d30b28,0x2ca2481c61440c20401f59551349140f38d30b289207185103081006d430,0x165544d24503ce34c]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_002 : (verifyCover subatlas_002 10 23 0x80000000000000004000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000800000000000000040000000000000004000000000000009000000000000401020000000000030001000000000000c0008000000000002100400000000000180020000000000006001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0x7fffff 0x1fff 0xfff 0xb28a2492071c61881440c2040103081001 0xb31448c3cd005103085 0x5954d140e2ca2481c6 subcov_002 0 0).isSome = true := by decide +kernel
private theorem no30_002 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_002.1 → j < pat_002.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_002.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_002.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_002
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_002 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_002
  simp only [subatlas_002, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_002_0) ok30_002_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_002_1) ok30_002_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_002_2) ok30_002_2
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_002_3) ok30_002_3
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_002_4) ok30_002_4
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_002_5) ok30_002_5
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_002_6) ok30_002_6
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_002_7) ok30_002_7

theorem init_022 : buildInit pat_022.1 pat_022.2.1 pat_022.2.2 = some (0x8000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000400000000000000040000000000000090000000000000004800000000000202020000000000010101000000000000c000800000000000220040000000000011002000000000000c001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0x3fffff, 0x3fff, 0xfff, 0x2ca2492071862071440c2040103081001, 0x2ca34c48d30e005103085, 0x5544d140f2ca2481c6) := rfl
def pat_022_0 : AtlasEntry := (22, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(7,12),(10,12),(8,13),(11,13),(6,14),(6,15),(7,16),(8,17),(9,18),(9,19),(10,20),(11,21),(12,13)], [])
theorem init_022_0 : buildInit pat_022_0.1 pat_022_0.2.1 pat_022_0.2.2 = some (0x8000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000400000000000000040000000000000190000000000000024800000000000202020000000000010101000000000000c000800000000000220040000000000011002000000000000c001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0x3fffff, 0x3fff, 0x3fff, 0x2ca2492071862071440c2040103081001, 0x2ca34c48d30e005103085, 0x30d5544d140f2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_022_0 : List Nat := [0x89cc781e95282912566390f0340cf531c8781a067ac2e6390f0340ce5038,0xd968bd8c2f220b9202a480bc1a4acb45ec6179105c90152405e0d2585e26,0x10ac442d110a4442f06c1d0781a32cb45ec6179105c90152405e0d353132,0x21a4a40b598e43c0d033d4c721e06819eaa7098e43c0d03396232b2292e7,0xb21a6ac165a86964245ce21538859141643495434b2122e710a9c42c8a0b,0xc781a12c165a86964245ce215388591416434d5434b2122e710a9c42c8a0,0x21e06819ea07898e43c0d033973a8acea2d3a8a4ea2e3a8b9202a480b79c,0x4901783495968bd8c2f260b9202a480bc1a4b0bc4d1398f03d2a50585cc7,0xe8320f03465968bd8c2f260b9202a480bc1a6a6265b2d17b185e4c172405,0x15388591c16434954f131c8781a067ac4e56c525ce6158985a26148985e0,0x215388591c16434d582cb50d2c848b9c42a710b2382c8692a86964245ce2,0x40549016f398f0342582cb50d2c848b9c42a710b2382c869aa86964245ce,0x29348a4dc4d1398f0341411131c8781a067ae77159dc5a77149dc5c77172,0x98572616c985326169885a481525a5a9721f06c1d0641e068ae29358a4da,0x60e8320f0345491165a2f730be4c2b930b64c29930b4c42d240a9cee617c,0x2a16988598c164105920170a1597149ac526d149a4526e9731c869290f83,0x243e0d83a0c83c0d15dc52f914ae452d914a6452d8d0b3282e2621e0684e,0x4e6a17988599c16c105b20170a1597149ac526d149a4526e9731c869a9a2,0x28243e0d83a0c83c0d15dcd2f934ae4d2d934a64d2f8d0b7282a2621e068,0x1056c415310572015480566390d39ed06bb41b6d069b41bb5ad731c86929,0xd98956625e4d9360c83563882b620a9882b900aa402b31c86929a83c4157,0xc159705bce63425541d1b4751947c1b0781a8b1985e26158985a26148985,0xbc28569058746d1d4651f06c1e06a2e8995a265a8994a265d98956625e5,0x15a4d61c962b258bc342b0d0ba5e142b492c392c564b17868561a174b52f,0x7258ac962f0d0ac342e142b4e4b1592c5e1a158685d2f0a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_022_0 : (verifyStream 30 24 22 0x8000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000400000000000000040000000000000190000000000000024800000000000202020000000000010101000000000000c000800000000000220040000000000011002000000000000c001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0x3fffff 0x3fff 0x3fff 0x2ca2492071862071440c2040103081001 0x2ca34c48d30e005103085 0x30d5544d140f2ca2481c6 cert30_022_0 0 0).isSome = true := by decide +kernel
def pat_022_1 : AtlasEntry := (22, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(7,12),(10,12),(8,13),(11,13),(6,14),(6,15),(7,16),(8,17),(9,18),(9,19),(10,20),(11,21)], [(12,13)])
theorem init_022_1 : buildInit pat_022_1.1 pat_022_1.2.1 pat_022_1.2.2 = some (0x8000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000400000000000000040000000000000090000000000000004800000000000202020000000000010101000000000000c000800000000000220040000000000011002000000000000c001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x10000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x3fff, 0xfff, 0x2ca2492071862071440c2040103081001, 0x2ca34c48d30e005103085, 0x5544d140f2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_022_1 : List Nat := [0x882966905d8e43c0d359052c414b3482ec721e0692c2d0b98f0340ce4e30,0x99568654a195e4e43a0f034520a2b84cab432a50caf2721d0781a2b20a5,0xa42ea20ba1a8781a06da480d6a88564f1344e6368ca3c0f8a0b051541457,0x63315c645319173185e52159485e24158905c0dc4e33298ccb8432e690a9,0x4961685cc781a067a79832035480d6a88564f1344e6368ca3c0f8a138cc5,0x8e559390f83c0d15b052cc14b3582ec721a069ad829660a59ac176390d03,0x4651e07c505828aa0a2b85cab472a51cab2721f0781a290515c2e55a3952,0x271994c665c219735854d6175105d0d43c0d036d2406b5442b2789a2731b,0x2731b4651e07c509c662b198ae32298c8bb8c2f290aca42f160ac582a06e,0x4b9042c410b3482e87819cb1b42e43c0d034948c1901aa406b5442b2789a,0x5454cae032b928aa4a2bc9c8741e46aa984972085882166905d0f033d4c2,0x5aa21593c4d1398da328f03e2a26a654a995c06572515494579390e83c8d,0x52178105604170371388ca6232e88cb9842a610ba882e86a1e0681b69213,0xd52135aa21593c4d1398da328f03e2a4e231588c571914c6458c61714854,0xb3582e86819ea6325d821660859ac174340ce58da1721e0681a6a660c84,0xaa4a2ac9c87c1e46aa2ae570395c9455251564e43e0f23554c64bb042cc1,0x74350f0340db4909ad510ac9e2689cc6d194781f1513572a55cae072b928,0x8a6322ce30b8a42a290bc182b060a81b89c465311974465cc6153185d441,0x1a06b29ae63316426a909ad510ac9e2689cc6d194781f1527118ac462b8c,0x40f0c15d64691f06c1e0681e182bad4d53c4f4350f0340d64a9e27a1a878,0xe8f2348f8360f0340f0c16164691f06c1e0681e182c2e8f2348f8360f03,0x64e4360f03463d0188caa232bd462b518b54629518bc9b272190781a31c8,0x42b510b54429510ac9e2689cc781a0b139544e57a8c56a316a8c52a31793,0xb2789a2731e0684f3095cc25b3094cc25a6216920590f83c0d034a4501d4,0x7510ad442d510a5442]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_022_1 : (verifyStream 30 18 22 0x8000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000400000000000000040000000000000090000000000000004800000000000202020000000000010101000000000000c000800000000000220040000000000011002000000000000c001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x10000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x3fff 0xfff 0x2ca2492071862071440c2040103081001 0x2ca34c48d30e005103085 0x5544d140f2ca2481c6 cert30_022_1 0 0).isSome = true := by decide +kernel
def subatlas_022 : List AtlasEntry := [pat_022_0, pat_022_1]
set_option maxRecDepth 200000 in
def subcov_022 : List Nat := [0x30b289207185103081001d551349140f38d30b289207185103081000cd30,0x1551349140f38d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_022 : (verifyCover subatlas_022 4 22 0x8000000000000000400000000000000020000000000000002000000000000000100000000000000008000000000000000400000000000000040000000000000090000000000000004800000000000202020000000000010101000000000000c000800000000000220040000000000011002000000000000c001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0x3fffff 0x3fff 0xfff 0x2ca2492071862071440c2040103081001 0x2ca34c48d30e005103085 0x5544d140f2ca2481c6 subcov_022 0 0).isSome = true := by decide +kernel
private theorem no30_022 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_022.1 → j < pat_022.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_022.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_022.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_022
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_022 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_022
  simp only [subatlas_022, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_022_0) ok30_022_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_022_1) ok30_022_1

theorem init_222 : buildInit pat_222.1 pat_222.2.1 pat_222.2.2 = some (0x80000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000090000000000000004800000000000000240000000000010402000000000000820100000000000041008000000000002400400000000000120020000000000009001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0x1fffff, 0x7fff, 0xfff, 0xb2892071881c61440c2040103081001, 0xb28938d30e34c005103085, 0x51349140f2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_222 : List Nat := [0x15965a0b2882cc40b860acb13d4f43c0d55a9e8781aaa4b9ae6390ce4d30,0x5cb4165105988170c15d65a0b2882cc40b860aeb0585cb4165105988170c,0x52ad145045e8216a0859b417033e4840b9a02e880bd002d400b850b0b058,0xc1596a789e8781aab13d0f03554d725cc7219a9c6099497ab456ad16ab4,0x2bac94165105988170c15d64b0b9282ca20b3102e182b2c9416510598817,0x9a0b21e067c908173405d1017a005a80170a16164b0b9282ca20b3102e18,0x589e86a1e0681aaa6b92e6390cc5d452d514bdb42b6d0b5b4296d0a2842c,0x4105908158340f0c1594c44b2082c840ac1a07860acb53c4f4350f0340d5,0x25988964105908158340f0c15d4c44b2082c840ac1a07860aea512598896,0x6920598e4360f0346204cbe612b984b66129984b4902cc721b067281e251,0xf0340dc5d8cab632b58ca9632ac9cc721e068240997cc2573096cc253309,0x10ad042d410a5042b2689cc721e067c98c966225ec415b105ac414b105d0,0x2422a4842f4]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_222 : (verifyStream 30 15 21 0x80000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000090000000000000004800000000000000240000000000010402000000000000820100000000000041008000000000002400400000000000120020000000000009001000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0x1fffff 0x7fff 0xfff 0xb2892071881c61440c2040103081001 0xb28938d30e34c005103085 0x51349140f2ca2481c6 cert30_222 0 0).isSome = true := by decide +kernel
theorem init_100 : buildInit pat_100.1 pat_100.2.1 pat_100.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000001000000000000000100000000000000008000000000000000800000000000000040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0x3fffff, 0xfff, 0xfff, 0x2cb28a2482071c61440c2040103081001, 0x51218f349005103085, 0x55345038c2ca2481c6) := rfl
def pat_100_0 : AtlasEntry := (22, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,15)], [])
theorem init_100_0 : buildInit pat_100_0.1 pat_100_0.2.1 pat_100_0.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000001000000000000001100000000000000008000000000000000800000000000008040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0x3fffff, 0x9fff, 0xfff, 0x2cb28a2482071c61440c2040103081001, 0x30000f51218f349005103085, 0x55345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_0 : List Nat := [0xe490b5402e86a1e15d60aca82b2f0741e0681a09a78d2d4bd4d53c4d1331,0x882e420bc902b240b5002b2948c5d031749055241783c0d03616a90aaa42,0xbc902b240b5002b6b48c55231740c5d24154905e0f0340d85c8c2b230b5,0xc868c89a30305c04150105d20154805d0017034205a5c8c2b230b5882e42,0x28940bcdb369585781a06a4d8e592a444a11128260b2d8b785a17a9aa789,0xb5585556172585aa0174350f0aeb05654159783a0f0340d04e3c0254b250,0x46159185ac4176105e58159605a801594a462e818ba582a960bc1e0681b0,0x85ac4176105e58159605a8015b5a462a918ba062e960aa582f0781a06c2e,0xbd4d53c4e434644e18182e020a8082e900aa402e800b81a102d2e461591,0xe812a5928144a05e6d9b4ac2bc0d03527472c95262509894130596c5bc2d,0x28a90a2f680b6202ec781a066a8ae39364f1344f4350d75a5a9741e06819,0x2b28a117428550a1783a0f0340d0b2b214548517b405b101763c0d033964,0xba422a908ba022a8781c16240d18322a0c8ba682a9a0ba1a86c190781b1c,0x60b12070c85152145ed016c405d8dc3c0d03353862b6152a624ba512a944,0x16c405d8dc3c0d03227410456c2a5cc4953125d38954e25d21154845d011,0x65c8d14814592116c485c0d03495161c9b2789a27a1a86bac85152145ed0,0x9a27a1a8781f1638565a032a80cb91a29028b2422d890b81a069ad019540,0x7c58e15968d0aa342e050a8142cc20bc402b100b4402e100a85a8c59178,0x990b71e0681a6b40e5503972745b2116cc85b8f0340d2555862689e86a1e,0x2a9d0b8142a050b7082f300acc02d300b8c02a16e681caa072e4e8b6422d,0x1b12270c02550095d8d63f0dc3c0d033940d189a27a1a8781f1638565a74,0x95d8d63f0dc3c0d03396908aa422d808be1c2b870bab82aae0a9802f068,0xd53d0d43e0d8320d19a132a84cba0e2a838b95f86a1e06819b3488c02550,0x70ba882aa20bc1e070585a5a97b1ac7e1b8781a066a89a388856221533d4,0xd033550d1a112a844be1c2b870ba882aa20bc1e070599a112a844be1c2b8,0x178360f036e5844bb0c2ac30b90c2a430b8082f06c1e06d2d8d63f0dc3c0,0x505e0d83c0da55346c6b1f86e1e06819aac225d86156185c86152185c04,0x5944bb1c2ac70b91c2a470b8282f06c1e06dcb2897638558e17238548e17,0x346684caa132e838aa0e2e57e1a8781a0674d222070d8d63f0dc3c0d0335,0xce9438696a5ec6b1f86e1e06819d2270e261589854cf5354f4350d83a0c8,0x6c6b1f86e1e06819d36358fc370f0340]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_0 : (verifyStream 30 23 22 0x800000000000000080000000000000004000000000000000400000000000000020000000000000001000000000000001100000000000000008000000000000000800000000000008040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0x3fffff 0x9fff 0xfff 0x2cb28a2482071c61440c2040103081001 0x30000f51218f349005103085 0x55345038c2ca2481c6 cert30_100_0 0 0).isSome = true := by decide +kernel
def pat_100_1 : AtlasEntry := (22, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,16)], [(12,15)])
theorem init_100_1 : buildInit pat_100_1.1 pat_100_1.2.1 pat_100_1.2.2 = some (0x800000000000000080000000000000004000000000000000400000000000000020000000000000011000000000000000100000000000000008000000000000000800000000000010040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x11fff, 0xfff, 0x2cb28a2482071c61440c2040103081001, 0xc00001051218f349005103085, 0x55345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_1 : List Nat := [0xe490b5402e86a1e15d60aca82b2f0741e06819e9a80d2d4bd4d53c4d1331,0x882e420bc902b240b5002b2948c5d031749055241783c0d03616a90aaa42,0xbc902b240b5002b6b48c55231740c5d24154905e0f0340d85c8c2b230b5,0xd868c89a30305c04150105d20154805d0017034205a5c8c2b230b5882e42,0x28940bcdb369585781a06a4d86592a444a11128260b2d8b785a17a9aa689,0xb5585556172585aa0174350f0aeb05654159783a0f0340cf4e400254b250,0x46159185ac4176105e58159605a801594a462e818ba582a960bc1e0681b0,0x85ac4176105e58159605a8015b5a462a918ba062e960aa582f0781a06c2e,0xbd4d5344ec34644e18182e020a8082e900aa402e800b81a102d2e461591,0x812a5928144a05e6d9b4ac2bc0d03527432c95262509894130596c5bc2d,0x28a90a2f780b6602fc781a066a8ae39364f1344f4350d75a5a9741e0681a,0x2b28a117428550a1783a0f0340d0b2b214548517bc05b3017e3c0d033964,0xba422a908ba022a8781c1623cd18322a0c8ba782a9e0ba1a86c190681b1c,0x60b11e70c85152145ef016cc05f8dc3c0d03353822b2152a224ba512a944,0x16cc05f8dc3c0d0322747045642a5c44951125d38954e25d21154845d011,0x6548d14814596116c585c0d03495161c9b2789a27a1a86bac85152145ef0,0x9a27a1a8681f1638565e032b80ca91a29028b2c22d8b0b81a069af0195c0,0x7c58e15968d0aa342e050a8142cc60bc402b100b4402e100a85a8c59178,0x9b0b71e0681a6bc0e5703952745b6116cd85b8f0340d2555862689e86a1a,0x2a9d0b8142a050b7182f300acc02d300b8c02a16e781cae072a4e8b6c22d,0x1b12270c02550095f8de3f0dc3c0d03393cd189a27a1a8681f1638565a74,0x95f8de3f0dc3c0d03396908aa422d808be1c2b870bab82aae0a9802f068,0xd53f0dc3e0d8320d19a172a85cbe0e2b838b95f86a1e06819b3488c02550,0x70ba882aa20bc1e070585a5a97f1bc7e1b8781a066a89a388856221533d4,0xd033550d1a112a844be1c2b870ba882aa20bc1e070599a112a844be1c2b8,0x178360f036e5844bf0c2bc30b90c2a430a8082f06c1e06d2f8de3f0dc3c0,0x505e0d83c0da55347c6f1f86e1e06819aac225f8615e185c86152185404,0x5944bf1c2bc70b91c2a470a8282f06c1e06dcb2897e38578e17238548e15,0x346685caa172f838ae0e2e57e1a8781a0674d221e70f8de3f0dc3c0d0335,0xce9438696a5fc6f1f86e1e06819d2270e261589854cf5354fc370d83a0c8,0x7c6f1f86e1e06819d3e378fc370f0340]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_1 : (verifyStream 30 23 22 0x800000000000000080000000000000004000000000000000400000000000000020000000000000011000000000000000100000000000000008000000000000000800000000000010040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x11fff 0xfff 0x2cb28a2482071c61440c2040103081001 0xc00001051218f349005103085 0x55345038c2ca2481c6 cert30_100_1 0 0).isSome = true := by decide +kernel
def pat_100_2 : AtlasEntry := (22, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,18)], [(12,15),(12,16)])
theorem init_100_2 : buildInit pat_100_2.1 pat_100_2.2.1 pat_100_2.2.2 = some (0x800000000000000080000000000000004000000000000001400000000000000020000000000000001000000000000000100000000000000008000000000000000800000000000040040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x10000000000000001000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x41fff, 0xfff, 0x2cb28a2482071c61440c2040103081001, 0xc00000001251218f349005103085, 0x55345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_2 : List Nat := [0xba542a950ba402e0681e15d64a8a92a2d47a1e0681a6a890d4d53c4d1331,0x330b8982a260b5082d600b9002b290cc5d13170985426178360f03615508,0x82a260b5082d600b9002b6b0cc54331744c5c26150985e0d83c0d858cc2a,0xe2689cc68c8a831305c44151105c28150a05d0817034205a58cc2a330b89,0xb25128944b8da369585791a46a548c5828260a91028440b2d8b7a5a97a9,0x781b0aa845d2a154a85d60170340f0aeb254549516a3d0f0340d35548025,0x6c2c66151985c5c151705a8416b005d8015948662e898b85c2a170bc1b0,0x6151985c5c151705a8416b005d8015b58662a198ba262e170a85c2f06c1e,0x5bd2d4bd4f1344e634645518982e220a8882e140a8502e840b81a102d2c6,0x681a481285928944a25c6d1b4ac2bc8d2352ac62c14130549814260596c,0x355602ca80b2f684b6212e8791a46a28ae39364f1344f0340d7585a1751e,0x81b1c2b28a01702c540b17c3b0f4350d0b2b016540597b425b109743c8d2,0x54c15e3056a8154c05793c4d13624d4186a2a1a8bc302b0c0ae1987a1e06,0x4f1344d89354602ca80b2f684b6212e86f1e4691a8ac0a5d135544d578e5,0x40597b425b10974378f2348c8ab344d551355e39518656b815cc0553015e,0x81a0b0365d411550459321783a0f0340cf4d58726c9e2689e0681aeb0165,0xb3402a16a39665f26c9e8781a07c58e159606cba822aa08b2642f0741e06,0xd3961c9b27a1e0681f16385649162c828bc422b108b4422ea10aa842e410,0x983b2ea18aa862d990b61d0781a0682c1d9750c554316cc85b0e83c0d033,0x9e8781a07c58e1596458b60a2f308acc22d308ba8c2aa30b90c2dd00a85b,0xa020bc1b0781a06d288457864561917e10578416a3c0d03e2c534d50726c,0x325c86174105504170105404178360f0340db94192e430ba082a820b8082,0xc150305e0d83c0d03694c22bc322b0c8bf182bc60b51e0681f1629a72828,0x14192e430ba182a860b8182a060bc1b0781a06dca0c972185d0c154305c0,0x33032540c97e30578c17230548c1783c0e0b0a6bd0d43f8de3c8d2351454,0x50dc9350686a1fc6f1e4691a8b032540c97e30578c17230548c1783c0e0b,0xe8320f033a3551a1a87f1bc791a46a2c29550a55d42555095d4d53b0f43,0x5460e2a838aea22aa88af86e1d0641e066c72a3071541c57511554457c37,0x1a1a87f1bc791a46ac9af4350fe378f2348d591]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_2 : (verifyStream 30 23 22 0x800000000000000080000000000000004000000000000001400000000000000020000000000000001000000000000000100000000000000008000000000000000800000000000040040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x10000000000000001000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x41fff 0xfff 0x2cb28a2482071c61440c2040103081001 0xc00000001251218f349005103085 0x55345038c2ca2481c6 cert30_100_2 0 0).isSome = true := by decide +kernel
def pat_100_3 : AtlasEntry := (23, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,19)], [(12,15),(12,16),(12,18)])
theorem init_100_3 : buildInit pat_100_3.1 pat_100_3.2.1 pat_100_3.2.2 = some (0x10000000000000000800000000000000080000000000000014000000000000000400000000000000020000000000000001000000000000000100000000000000008000000000000000800000000000480040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x1000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000058000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x81fff, 0x1fff, 0xc2cb28a2482071c61440c2040103081001, 0x30000000001651218f349005103085, 0x1355345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_3 : List Nat := [0x1b0781b0ae845d3a154e85d20170340f0aeb274549d16a350f0340d2544c,0xc1e06c2c66151985c4c151305e8416f005c8015948662a898b84c2a130bc,0x2c66151985c4c151305e8416f005c8015b58662a198aa262e130a84c2f06,0x96c5bd2d4b54f1344ee34645418982e220a8882e140a8502a840b81a102d,0x1a0692aa601685968945a25c6d1b4ac2bc8d2352a423c141705488142205,0x2e150b85e0d83c0d857422e9d0aa742eb00b81a07857593a2a4e8b51a878,0x8542e178360f03616330a8cc2e2e0a8b82f420b7802ec00aca4331544c5c,0x5c0d081696330a8cc2e2e0a8b82f420b7802ec00adac33150cc5513170b,0xa4c0a1302cb62de96a5aa789a2771a322a8c4c171105444170a054281542,0x6bac2d0ba8f0340d340b42cb44a2d12e368da5615e4691a95611e0a0b82,0x2d984be1e4691aab016540595bc25b3097c3c8d23514571c9b2789a2781a,0x570cc350f0340d8e1594500b8162a058ae1d87a1a86859580b2a02cade1,0x8baaa2ea9c32aae0af382b540aa202ac9e2689b124a0c3d150f45e181586,0xae202a880ab2789a26c492a3016540595bc25b3097c338f2348d452052e,0xf0340d7580b2a02cade12d984be19c791a464559a2eaa8baa31ca9c32b5c,0x9721583a0f0340d0480b2fa08ae822cb90ac1d0781a067a6ac39364f1344,0x50855421720858a0150b51cb32f9364d43c0d03e2c70ac90165f4115d045,0x2d8741e06819e9cb0e4d9350f0340f8b1c2b249b164345e21158845a2117,0xc8616a80542dc41597d0c574316dc85b0e83c0d034120acbe862ba18b6e4,0x162926a839364d43c0d03e2c70acb26c5b0d179845661169845d46155185,0x415c105c04150105e0d83c0d03694422bc322b0c8b70829c20b51e0681f,0xf8b14939414192a430be082b820b8082a020bc1b0781a06dca0c952185f,0x2f860ae182e060a8182f06c1e0681b4a6115e19158645b8c14e305a8f034,0x71e4691a8a2a0a0c952185f0c15c305c0c150305e0d83c0d036e5064a90c,0xa460bc1e0705998192a064b71829c60b9182a460bc1e07058575f86e1dc6,0x4aea6a9d87a1a86e49283c370ee338f2348d458192a064b71829c60b9182,0xe88aba22b6198741906819d1aa8f0dc3b8ce3c8d2351614aa852afa12ae8,0x19c791a46ac8aa30f1543c57d11574456c330e8320d03363951878aa1e2b,0xf0dc3b8ce3c8d23565d7e1b877]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_3 : (verifyStream 30 22 23 0x10000000000000000800000000000000080000000000000014000000000000000400000000000000020000000000000001000000000000000100000000000000008000000000000000800000000000480040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x1000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000058000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x81fff 0x1fff 0xc2cb28a2482071c61440c2040103081001 0x30000000001651218f349005103085 0x1355345038c2ca2481c6 cert30_100_3 0 0).isSome = true := by decide +kernel
def pat_100_4 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,13),(15,18)], [(12,15),(12,16),(12,18),(12,19)])
theorem init_100_4 : buildInit pat_100_4.1 pat_100_4.2.1 pat_100_4.2.2 = some (0x100000000000000010000000000000000800000000000000080000000000000004000000000000008400000000000000020000000000000001000000000000042100000000000000008000000000000080800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x4bfff, 0x9fff, 0x30c2cb28a2482071c61440c2040103081001, 0xf0003403d651218f349005103085, 0x48001755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_4 : List Nat := [0x5174350e83c0d6514a2f06c1d0781a06c2e51159445d84156105c6f0335,0x350e83c0d75c912b244b4812e928aa0a2e86a1d0781ac99225a409749455,0x3a4d81c912b244b4812e928aa0a2e86a1d0781ae99225a40974945505174,0x458b51629458b14a2d0781a06c4652979445651179305f0dc3b0cc3c0d03,0x1d162b]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_4 : (verifyStream 30 10 24 0x100000000000000010000000000000000800000000000000080000000000000004000000000000008400000000000000020000000000000001000000000000042100000000000000008000000000000080800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x4bfff 0x9fff 0x30c2cb28a2482071c61440c2040103081001 0xf0003403d651218f349005103085 0x48001755345038c2ca2481c6 cert30_100_4 0 0).isSome = true := by decide +kernel
def pat_100_5 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,13)], [(12,15),(12,16),(12,18),(12,19),(15,18)])
theorem init_100_5 : buildInit pat_100_5.1 pat_100_5.2.1 pat_100_5.2.2 = some (0x100000000000000010000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000001000000000000002100000000000000008000000000000080800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000090000000000000000000000000000000100000000000000410000000000000000000000000000000000000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0xbfff, 0x1fff, 0x30c2cb28a2482071c61440c2040103081001, 0x3403d651218f349005103085, 0x1755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_5 : List Nat := [0xd0d43a0f03594d28bc1b0741e0681b0b944565117630558c171b40cd533c,0xa0f035d7244ac912d604ba5a2a868ba1a8741e06b264896b025d2d154345,0x607244ac912d604ba5a2a868ba1a8741e06ba64896b025d2d154345d0d43,0xd458a5162cd28b41e0681b11b4a5e51159445e4417c370ec330f0340ce92,0xf1628ac95152545e9015a405c0d03a27289a38360e83c0d033d7458ad162,0x20ba1a86c1e06bac5916c645d24154905d0d4360f035961685ea6a9e26c1,0x72c0c95032568094a025e4a159285f0f4350d836240e18b22d8c8ba482a9,0xae4a29928b64a2f0781a0684d2c3254549517a40569015c330f43c0d03a2,0x850b1482e86a1b0a868b19174905524174350f8360f035a2ac4ba1a2a868,0xb8482a900ba1a8741e06b2e65159945652178360e83c0d03415048ba142a,0xd47a1a8741b4a90a5d24968285c24154805d0d43a0f035d5214ba492d050,0x115404566615e5053941783c0dd8d0129404b4122e850aa142e520b1482,0x60e83c0d034150c8ba142a850b3482e86a1b0aa68c25150945d21154845d,0x43a0f035d5214ba492d050b8482ab00ba1a8741e06b2e651599456d21783,0x4322e850aa142ed20b3482d47a1a8741b4a90a5d24968285c24155805d0d,0xc68c25150945d21154845d011540456e615e5053941783c0dd8d0129404b,0x22858a0174350f8a161602ca80b2e87c1d0781a0682c2d0bd0d43c0f0aca,0x4505d0f83c0dc55012ea50aa942e450b9402c500b51e86a1b4b528554a17,0x842e620b1882d420a9082f140ac502d400aecd21154845d01159885d1415,0xa1a87c50b0b036540d974360e83c0d034161685e86a1e0785757347210ac,0xe06e2e8097528554a172285da0166805a8f4350da5a942aa50b9142cd00b,0xc416a105484178a0562817a005766908aa422a808adc42e8a0aa282e87c1,0x350f8360e83c0d0341706c1d0781a074595264606819ab90856421771059,0x70905510174350f035e5050b2842f120ac482e120aa202e86a1e06b294f4,0x7a1f06c1d0781a06829b238360e83c0d03a2cac451682859421789056241,0xe320aa602e86a1e06bca1a16d085e64159905c64154c05d0d43c0d6569a8,0x761055841703394900e40706c1d0781a07459589a2d0d0b6842f320acc82,0x2f310acc42d480ba202a880ba9aa7c1a328195c52974645519179c456711,0x6a9f068ca065734a5d39154e45e71159c45d8c15630540ce534074b0ad2c,0x1a4a890d0d43e0d83a0f0340d05d2c2b4b0bcc42b310b5602e980aa602ea,0x1f0741e0692e61159845a8f4350f83a0f034e7308acc22d47a1a87c1d078,0xe86a1f0741e0694e61159845a8f4350f83a0f034e5521cc22b308b51e86a,0xf188ac622ec20ab082e06819d34350f8360e83c0d03414901cc22b308b51,0x60ab182e06819d2680d0d43e0d83a0f0340d05404acc82b8a52e8c8aa322,0x1a52890d0d43e0d83a0f0340d0540cadc82b9a52e9c8aa722f388ace22ec,0x243210d48436a3d0d43e0d83a0f034a55219086a421b51e86a1f06c1d078,0x2a3d0d43e0d83a0f034a547a1a87c1b0741e0694d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_5 : (verifyStream 30 23 24 0x100000000000000010000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000001000000000000002100000000000000008000000000000080800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000090000000000000000000000000000000100000000000000410000000000000000000000000000000000000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0xbfff 0x1fff 0x30c2cb28a2482071c61440c2040103081001 0x3403d651218f349005103085 0x1755345038c2ca2481c6 cert30_100_5 0 0).isSome = true := by decide +kernel
def pat_100_6 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,14),(15,18)], [(12,15),(12,16),(12,18),(12,19),(15,13)])
theorem init_100_6 : buildInit pat_100_6.1 pat_100_6.2.1 pat_100_6.2.2 = some (0x100000000000000010000000000000000800000000000000080000000000000004000000000000008400000000000000020000000000000001000000000000044100000000000000808000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000100000000000000030000000000000000000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x4dfff, 0x9fff, 0x30c2cb28a2482071c61440c2040103081001, 0xf00038f01651218f349005103085, 0x48001755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_6 : List Nat := [0x5174350f83c0d6514a2f06c1d0781a06c2e51159445d84156105c6f0339,0x350f83c0d75cb12b2c4b4812e928ae0a2e86a1f0781ac99625a409749457,0x364d81cb12b2c4b4812e928ae0a2e86a1f0781ae99625a40974945705174,0x458b51629458b14a2d0781a06c4652979445651179305f0dc3b0cc3c0d03,0x1d162b]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_6 : (verifyStream 30 10 24 0x100000000000000010000000000000000800000000000000080000000000000004000000000000008400000000000000020000000000000001000000000000044100000000000000808000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000100000000000000030000000000000000000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x4dfff 0x9fff 0x30c2cb28a2482071c61440c2040103081001 0xf00038f01651218f349005103085 0x48001755345038c2ca2481c6 cert30_100_6 0 0).isSome = true := by decide +kernel
def pat_100_7 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,14)], [(12,15),(12,16),(12,18),(12,19),(15,13),(15,18)])
theorem init_100_7 : buildInit pat_100_7.1 pat_100_7.2.1 pat_100_7.2.2 = some (0x100000000000000010000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000001000000000000004100000000000000808000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000090000000000000000000000000000000100000000000000430000000000000000000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0xdfff, 0x1fff, 0x30c2cb28a2482071c61440c2040103081001, 0x38f01651218f349005103085, 0x1755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_7 : List Nat := [0xd0d43e0f03594d28bc1b0741e0681b0b944565117630558c171b40ce533c,0xe0f035d72c4acb12d604ba5a2b868ba1a87c1e06b265896b025d2d15c345,0x6072c4acb12d604ba5a2b868ba1a87c1e06ba65896b025d2d15c345d0d43,0xd458a5162cd28b41e0681b11b4a5e51159445e4417c370ec330f0340cd92,0xf1628ac95152545e9015a405c0d03a26a89c38360e83c0d033d7458ad162,0x20ba1a8641e06ba45916c645d24154905d0d4320f035961685ea6a9e2641,0x6ac0c95032568094a025e4e159385f0f4350c836240d08b22d8c8ba482a9,0xae4e29938b64e2f0781a0684d2c3254549517a40569015c330f43c0d03a2,0x870b1482e86a1b0a870b19174905524174350e8320f035a2ac4ba1e2a878,0xb8482a900ba1a87c1e06b2e671599c5652178360e83c0d03415048ba1c2a,0xd47a1a87c1b4a90a5524968385c24154805d0d43e0f035d5214aa492d070,0x115404566615e70539c178340dd8d0129404b4122e870aa1c2e520b1482,0x60e83c0d034150c8ba1c2a870b3482e86a1b0aa70c25150945d21154845d,0x43e0f035d5214aa492d070b8482ab00ba1a87c1e06b2e671599c56d21783,0x4322e870aa1c2ed20b3482d47a1a87c1b4a90a5524968385c24155805d0d,0xc70c25150945d21154845d011540456e615e70539c178340dd8d0129404b,0x23858a0174350f8a161602ca80b2f87c1d0781a0682c2d0bd0d43c0f0aca,0x4705d0f8340dc55012ea70aa9c2e470b9402c500b51e86a1b4b538554e17,0x842e620b1882dc20ab082f1c0ac702d400aecd21154845d01159885d1c15,0xa1a87c50b0b036540d97c360e83c0d034161685e86a1e0785757387210ac,0xa06e2e8097538554e172385da0166805a8f4350da5a9c2aa70b91c2cd00b,0xc416e105584178e0563817a005766908aa422a808adc42e8e0aa382e87c1,0x370f8360e83c0d0341706c1d0781a074595264606819cb90856421771059,0x70905510174350f035e5070b28c2f120ac482e120aa202e86a1e06b294fc,0x7e1f06c1d0781a06829b238360e83c0d03a2ca4451683859461789056241,0xe320aa602e86a1e06bca1e16d185e64159905c64154c05d0d43c0d6569b8,0x761055841703354900d40706c1d0781a07459489a2d0f0b68c2f320acc82,0x2f490ad242d480ba202a880ba9aa741a328195c52974645519179c456711,0x6a9d068ca065734a5d39154e45e71159c45d8c15630540cd53407330accc,0x1a4a890f0dc3e0d83a0f0340d05ccc2b330bd242b490b5602e980aa602ea,0x1f0741a0692e61159845a8f4350f83a0d034e7308acc22d47a1a87c1d068,0xe86a1f0741a0694e61159845a8f4350f83a0d034e5521cc22b308b51e86a,0xf188ac622ec20ab082e06819b3c370f8360e83c0d03414901cc22b308b51,0x60ab182e06819b2680f0dc3e0d83a0f0340d05404acc82b8a52e8c8aa322,0x1a52890f0dc3e0d83a0f0340d0540cadc82b9a52e9c8aa722f388ace22ec,0x243210d48436a3d0d43e0d83a0d034a55219086a421b51e86a1f06c1d068,0x2a3d0d43e0d83a0d034a547a1a87c1b0741a0694d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_7 : (verifyStream 30 23 24 0x100000000000000010000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000001000000000000004100000000000000808000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000090000000000000000000000000000000100000000000000430000000000000000000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0xdfff 0x1fff 0x30c2cb28a2482071c61440c2040103081001 0x38f01651218f349005103085 0x1755345038c2ca2481c6 cert30_100_7 0 0).isSome = true := by decide +kernel
def pat_100_8 : AtlasEntry := (24, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,18)], [(12,15),(12,16),(12,18),(12,19),(15,13),(15,14)])
theorem init_100_8 : buildInit pat_100_8.1 pat_100_8.2.1 pat_100_8.2.2 = some (0x100000000000000010000000000000000800000000000000080000000000000004000000000000008400000000000000020000000000000001000000000000040100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000100000000000000070000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x49fff, 0x1fff, 0x30c2cb28a2482071c61440c2040103081001, 0xf00048001651218f349005103085, 0x1755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_8 : List Nat := [0x484974350f03c2bac069501a5c84952125d0d43c0f0acb8360e83c0d033d,0x428b1022f06c1e0681d142cac2d0be4d93c4f4352c2c2c301a5406972125,0xd0d43c0f0ac85065d41970ac5499178445611176105aa817140530d03364,0x16ba05c5015c340cd985a17c9b2789e87a54b0b0b8c069501a5c84952125,0xd2068c069501a5c84952125d0d43c0f0aebd065c2f172645499178445611,0xc845b2114c845a0f0340d051345012b320af088ac222f86e1d8661e06819,0xf0dc3b0cc3c0d03352294bc222b088b45f86e1d8661e06819b25015f2115,0x1d062b418b50629418b14a2d8661d0781a06ece11158445]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_8 : (verifyStream 30 13 24 0x100000000000000010000000000000000800000000000000080000000000000004000000000000008400000000000000020000000000000001000000000000040100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000100000000000000070000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x49fff 0x1fff 0x30c2cb28a2482071c61440c2040103081001 0xf00048001651218f349005103085 0x1755345038c2ca2481c6 cert30_100_8 0 0).isSome = true := by decide +kernel
def pat_100_9 : AtlasEntry := (25, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,24),(15,19)], [(12,15),(12,16),(12,18),(12,19),(15,13),(15,14),(15,18)])
theorem init_100_9 : buildInit pat_100_9.1 pat_100_9.2.1 pat_100_9.2.2 = some (0x8000000000000000100000000000000010000000000000000800000000000000080000000000000084000000000000000400000000000000020000000000000001000000000001080100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000090000000000000000000000000000000100000000000000470000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x89fff, 0x9fff, 0xf30c2cb28a2482071c61440c2040103081001, 0x3c000060001651218f349005103085, 0x4c001755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_9 : List Nat := [0x86074a81d2e4a4a9292e86a1e07857581d2a074b9292a4a4ba1a8781e159,0x2e080a61e066ca85166045e0d83c0d03a2859585a17c9b2789a86a58585,0x2a074b9292a4a4ba1a8781e1590a2cba8b2e158a9722f288aca22ec60b55,0xc8a9722f288aca22d740b8202b87819b30b42f9364f1350f4a961617181d,0xdc3b0cc3c0d033a40d181d2a074b9292a4a4ba1a8781e15d7a2cb85e2e5,0xd03364a06be422b908b64229908b41e0681a0a268a0656e415e51159445f,0x340dd9ca22b288be1b876198781a066a4d2979445651148bf0dc3b0cc3c0,0x3a2c568b16a2c528b16694530ec3a0f0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_9 : (verifyStream 30 12 25 0x8000000000000000100000000000000010000000000000000800000000000000080000000000000084000000000000000400000000000000020000000000000001000000000001080100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000090000000000000000000000000000000100000000000000470000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x89fff 0x9fff 0xf30c2cb28a2482071c61440c2040103081001 0x3c000060001651218f349005103085 0x4c001755345038c2ca2481c6 cert30_100_9 0 0).isSome = true := by decide +kernel
def pat_100_10 : AtlasEntry := (26, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,24),(15,25),(18,16)], [(12,15),(12,16),(12,18),(12,19),(15,13),(15,14),(15,18),(15,19)])
theorem init_100_10 : buildInit pat_100_10.1 pat_100_10.2.1 pat_100_10.2.2 = some (0x80000000000000008000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000010400000000000000020000000000000401000000000003000100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x900000000000000090000000000000000000000000000000100000000000000c70000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x59fff, 0x9fff, 0x3cf30c2cb28a2482071c61440c2040103081001, 0x1001260001651218f349005103085, 0x64001755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_10 : List Nat := [0x2a464b8812a204ba1a8781e1592034b9192a464b8812a204ba1a8781e159,0x12e86a1e07857480d2e464a9192e204a8812e86a1e07857580d2a034b919,0x5452978c45631171bf0dc3b0cc3c0cd90346034a80d2e464a9192e204a88,0x6294a8a52f188ac622f86e1d8661e06819b314a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_10 : (verifyStream 30 8 26 0x80000000000000008000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000010400000000000000020000000000000401000000000003000100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x900000000000000090000000000000000000000000000000100000000000000c70000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x59fff 0x9fff 0x3cf30c2cb28a2482071c61440c2040103081001 0x1001260001651218f349005103085 0x64001755345038c2ca2481c6 cert30_100_10 0 0).isSome = true := by decide +kernel
def pat_100_11 : AtlasEntry := (26, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,24),(15,25),(18,20)], [(12,15),(12,16),(12,18),(12,19),(15,13),(15,14),(15,18),(15,19),(18,16)])
theorem init_100_11 : buildInit pat_100_11.1 pat_100_11.2.1 pat_100_11.2.2 = some (0x80000000000000008000000000000000100000000000000010000000000000000800000000000004080000000000000004000000000000100400000000000000020000000000000001000000000003000100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x900000000000000190000000000000000000000000000004100000000000000c70000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x149fff, 0x9fff, 0x3cf30c2cb28a2482071c61440c2040103081001, 0x1201400060001651218f349005103085, 0x64001755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_11 : List Nat := [0x58892e144a8512e844aa112c804b1482a46c28262a3d0d43a0c83c0d0349,0x818a2062c988b3182e8781ad31125c28950a25d0895422590096290548d9,0x681a09a80aa62a3d0d43a0c83c0d034d2614b9812a604bc462e118a8462a,0x5a545a95172545495176085eb015ac053a44d19a42a290ba082a820b41e0,0xe95347bc8bb342acd0b5342eee0abb82f320bb602d580a74a1a354255509,0xb51429450b41a32c68f1917678559e15a785e7c1771055c4156c05ab014,0xc72568a17a285a8a14a285a0d19734550cb8992f864b61929864ad142f45,0xb7142f450ad142ecc0b3302ea80aaa02d068cd1a2a865c5c97c725b1c94,0x526a928948a8598a17a28568a172205888174c055301683466cd16512f15,0x90a8a42e820aa082d0781a06824521741055041681052041683c0d037669,0x80a6ca1c3542555095a545a95172545495176085ef015bc053644e0e4066,0x1055c4157c05af014d95387bc8bb342acd0b5342eee0abb82f320bbe02d7,0xb61929864ad1c2f470b51c29470bc1a32c70f1917678559e15a785e7c177,0x86545c95c725b1c94c72568e17a385a8e14a385e0d197385d0ca8992b864,0x1783466ce16712f170b71c2f470ad1c2ecc0b3302ea80aaa02f068cd1c2e,0x52041683c0d0376695272938948b8598e17a38568e172205888174c05530,0x8bf2dcbb2cd8d506690a8a42e820aa082d0781a068245217410550416810,0x12ac04ad012bc20ab082b420a9082ba9d266c7283842d610b6842d210b5,0x2d140b419b2ca0b9517b7056dc178905624168905224172605a0cd91507,0xa4a149285cdc175a05a681683365d416942f250ac942d250a4942e6e0ba5,0x506c50ab142d450b9b82a6e0bc482e880b4202d066cc282d285e4a159285,0xba602d180b419b38a0d8a156285a8a1737054dc178905d50169405a0cd99,0x285cdc153705e24175c05a701683367541b142ac50b5142e6e0a9b82f120,0x5d04154105a8e83c0d0341350151e86a1d0641e0681a6a8a93628558a16a,0x3a50d0aa12f4a8ad2a2d4a8b92a2a4a8bb042f580ad6029d2268c5215148,0xea20aa882d580a74a9a394a5da9156a45d9a156685a9a179905db0156c05,0x262e498a9262e940aa502e580b44e963468c8bb2c2acb0bd2c2b4b0a52c2,0x4e9a3474b8ad2e2d4b8b92e2a4b8bad02ab40b9602d13a5cd1d262b498b5,0x40ba602a980b41a33668d0b9542e5d59155645d29179505ab0172c054b01,0x5a285d88166205d70155c05a0d19c344944a9612cc50bd142b450b9102c4,0x2707203148545217410550416a3a0f0340d05a549b24a254b0966285e8a1,0x5df0157c053650e0aa12f4a8ad2a2d4a8b92a2a4a8bb042f780ade029b2,0xc2b4b0a52c2ea20aa882d780a6ca9c394a5da9156a45d9a156685a9a1799,0x1d262b498b5262e498a9262e940aa502e780b44d963868c8bb2c2acb0bd2,0x173c054f014d9a3874b8ad2e2d4b8b92e2a4b8bad02ab40b9e02d1365ce,0xb470b9102c440ba602a980bc1a33670d0f9543e5d59155645d29179505af,0x966385e8e15a385d88166205d70155c05e0d19c3849c4a9e12cc70bd1c2,0x3148545217410550416a3a0f0340d09a549d24e254f]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_11 : (verifyStream 30 20 26 0x80000000000000008000000000000000100000000000000010000000000000000800000000000004080000000000000004000000000000100400000000000000020000000000000001000000000003000100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x900000000000000190000000000000000000000000000004100000000000000c70000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x149fff 0x9fff 0x3cf30c2cb28a2482071c61440c2040103081001 0x1201400060001651218f349005103085 0x64001755345038c2ca2481c6 cert30_100_11 0 0).isSome = true := by decide +kernel
def pat_100_12 : AtlasEntry := (27, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,24),(15,25),(18,26),(18,21)], [(12,15),(12,16),(12,18),(12,19),(15,13),(15,14),(15,18),(15,19),(18,16),(18,20)])
theorem init_100_12 : buildInit pat_100_12.1 pat_100_12.2.1 pat_100_12.2.2 = some (0x4000000000000000080000000000000008000000000000000100000000000000010000000000000040800000000000000080000000000000004000000000004200400000000000000020000000000000001000000000003000100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x40000000000000000900000000000001190000000000000000000000000000004100000000000000c70000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffff, 0x249fff, 0x49fff, 0x123cf30c2cb28a2482071c61440c2040103081001, 0x48001a00060001651218f349005103085, 0x1500064001755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_12 : List Nat := [0x12a844b6012cd20b91b2b1325c28950a25d08954225b00966905c8d8504c,0x54c09789c5c271509c55071441c5b3116e305d0f035a6264b8512a144ba1,0x854521741055041683c0d0341350144c547a1a874190781a069acc297302,0x5ab014e94346a84aaa12b4a8a52a2e4a8a92a2ec10bd602b580a7489a134,0x2aee0bce82ed80b56029d2a68f5917668559a15a685e7c1775055d4176c0,0xc96c32530c95a285e8a14a285a8a16834658d1ef22ecf0ab3c294f0bbb8,0x4552cb8b92f8e4b639298e4ad142f450a5142d450b41a32e68aa5971325f,0xa602d068cd9a2ca25e2a166285e8a15a285c88162205d10154405a0d19a3,0x20a4082d0781a06ecd2a4d56512d150b7142f450ad142e4c0b1302e980a,0xde02b780a6c89c1c804d2151485d04154105a0f0340d048a42e820aa082d,0xe7c1775055d4177c05af014d94386a84aaa12b4a8a52a2e4a8a92a2ec10b,0xecf0ab3c294f0bbb82aee0bce82ef80b5e029b2a70f5917668559a15a685,0x1a32e70ba595132570c96c32530c95a385e8e14a385a8e17834658e1ef22,0x5d10154405e0d19a385d2ca8b92b8e4b639298e4ad1c2f470a51c2d470bc,0x1c2e4c0b1302e980aa602f068cd9c2ce25e2e166385e8e15a385c8816220,0xd048a42e820aa082d020a4082d0781a06ecd2a4e56712d170b71c2f470ad,0x7085ac216d085a4216917e5b97659b1aa04d2151485d04154105a0f0340,0xada82a4c0b419b22a0e02558095a025784156105684152105753a4cd8e5,0x9285a4a149285cd4174a05a28168336594172a2f1e0ac782d1e0a4782f6a,0xcd98503a50bc942b250b49429250b9a82eb40b4d02d066cba81d285e4a15,0xa6a0baa02d280b419b32a0d8a15628568a178f05cd4153505d10168405a0,0xa15a285e3c1735054d4174c05a301683367141b142ac50ad142f1e0b9a82,0xd034d51526c50ab142b450bc782e6a0a9a82eb80b4e02d066cea83628558,0x15ac053a44d19a42a690ba182a860a51d0781a06826a02a3d0d43a0c83c0,0xb5242eaa0aaa82d580a74a1a15425e9515a545295172545495176185eb0,0x455e917678559e14a785e74176c055b014e95346ac8bb242ac90bd242b49,0x5a274b9a3a4c569314a4c5c931524c5d28154a05cb01689d2c68f52977a,0x22f220b5602e580a96029d3468e9715a5c52971725c5497175a05568172c,0xb8a17a28568a172605898174c055301683466cd1a172a85cba322a8c8bad,0x365944b9612dc50bd142b450bb302ccc0bae02ab80b41a33868b28972c25,0x95176185ef015bc053644e0e406690a9a42e860aa18294741e0681a0b4a9,0xc90bd242b490b5242eaa0aaa82d780a6ca1c15425e9515a5452951725454,0x2c70f52977a455e917678559e14a785e74177c055f014d95386ac8bb242a,0x5a05568173c05a26cb9c3a4c569314a4c5c931524c5d28154a05cf01689b,0xa322a8c8bad22f220b5e02e780a9e029b3470e9715a5c52971725c549717,0x70b38973c25b8e17a38568e172605898174c055301783466ce1a1f2a87cb,0xe0681a134a93a59c4b9e12dc70bd1c2b470bb302ccc0bae02ab80bc1a338,0x6690a9a42e860aa18294741]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_12 : (verifyStream 30 19 27 0x4000000000000000080000000000000008000000000000000100000000000000010000000000000040800000000000000080000000000000004000000000004200400000000000000020000000000000001000000000003000100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x40000000000000000900000000000001190000000000000000000000000000004100000000000000c70000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7ffffff 0x249fff 0x49fff 0x123cf30c2cb28a2482071c61440c2040103081001 0x48001a00060001651218f349005103085 0x1500064001755345038c2ca2481c6 cert30_100_12 0 0).isSome = true := by decide +kernel
def pat_100_13 : AtlasEntry := (27, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(15,24),(15,25),(18,26)], [(12,15),(12,16),(12,18),(12,19),(15,13),(15,14),(15,18),(15,19),(18,16),(18,20),(18,21)])
theorem init_100_13 : buildInit pat_100_13.1 pat_100_13.2.1 pat_100_13.2.2 = some (0x4000000000000000080000000000000008000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000004000400000000000000020000000000000001000000000003000100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x400000000000000040000000000000000900000000000003190000000000000000000000000000004100000000000000c70000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffff, 0x49fff, 0x9fff, 0x123cf30c2cb28a2482071c61440c2040103081001, 0x1a00060001651218f349005103085, 0x64001755345038c2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_100_13 : List Nat := [0xa5094ba412a904ba012a804b51e4691b4a6806a02a3d0d43a0c83c0d0349,0x741e0681a092725e48959225ac0974b45d21154845a1214848514217435,0xa2a4a8bb042f580ad6029d2268a8f4350f83a0c83c0d034d513151947c1b,0x9156a45d9a156685e9a179b05db0156c053a50d0aa12f4a8b52a294a8b92,0x44e963469c8bb2c2acb0ad2c2d4b0a52c2ea60aa982d580a74a9a3b4a5da,0xb8bad02ab40b9602d13a5cd1d262d498a5262e498a9262e940aa502e580b,0x66285e8a15a285c88162205d10154405a0d19a3474b8b52e294b8b92e2a4,0x4d12512a584b3142f450ad142ec40b3102ea80aaa02d068cd9a24a254b09,0x320f0340d35a549b342e550b975e45579174a45e5c16ac05cb0152c053a7,0xa12b4a8b52a294a8b92a2a4a8bb0c2f580ad6029d2268aa62a3d0d43e0e8,0x2ad80a74a9a35e45d92156485e9216a48529217570555c16ac053a50d0a,0xa9262e940aa502e580b44e96347e94bbd22af48bb3c2acf0ad3c2f3e0bb6,0x4b8b52e294b8b92e2a4b8bad02ab40b9602d13a5cd0d262d498a5262e498,0x2d068cd9a2ca25cb096e285e8a15a285c98162605d10154405a0d19a343,0xc16ac05cb0152c053a74d16512e584b7142f450ad142ecc0b3302ea80aaa,0xa6807202a3d0d43e0e8320f0340d39a549b342e550b974e45539175a45e4,0x5d61155845a1614858514617435a5094ba412a904ba012a804b51e4691b4,0xf83a0c83c0d034d513151947c1b0741e0681a0b2725e58959625ac0974b4,0x53650e0aa12f4a8b52a294a8b92a2a4a8bb042f580ad6029b2270a8f4350,0x2ea60aa982d580a6ca9c3b4a5da9156a45d9a156685e9a179b05db0156c0,0x5262e498a9262e940aa502e580b44d963869c8bb2c2acb0ad2c2d4b0a52c,0xd19a3874b8b52e294b8b92e2a4b8bad02ab40b9602d1365ce1d262d498a,0x2ea80aaa02f068cd9c24e254b0966385e8e15a385c88162205d10154405e,0x174a45e5c16ac05cb0152c053674e12712a584b31c2f470ad1c2ec40b310,0xad6029b2270aa62a3d0d43e0e8320f0340d35a549d342e550b975e45579,0x8529217570555c16ac053650e0aa12b4a8b52a294a8b92a2a4a8bb0c2f58,0x22af48bb3c2acf0ad3c2f3e0bb602ad80a6ca9c35e45d92156485e9216a4,0x2d1365ce0d262d498a5262e498a9262e940aa502e580b44d96387e94bbd,0xc98162605d10154405e0d19a3834b8b52e294b8b92e2a4b8bad02ab40b96,0xc2f470ad1c2ecc0b3302ea80aaa02f068cd9c2ce25cb096e385e8e15a385,0x9d342e550b974e45539175a45e4c16ac05cb0152c053674e16712e584b71,0xa604ba1e1594d0151947c1b0741e0681a0aa3d0d43e0e8320f0340d39a54,0xb852e4e4a9392e604a9812e87857981d2a074bb852ae14b9392a4e4b9812,0x7a1a87c1b074190781a069ca262a328f8360e83c0d03416074a81d2ee14a,0x2a3d0d43e0d83a0c83c0d034e54]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_100_13 : (verifyStream 30 19 27 0x4000000000000000080000000000000008000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000004000400000000000000020000000000000001000000000003000100000000000000008000000000000000800000000000c00040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x400000000000000040000000000000000900000000000003190000000000000000000000000000004100000000000000c70000000000000008000000000000000800000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7ffffff 0x49fff 0x9fff 0x123cf30c2cb28a2482071c61440c2040103081001 0x1a00060001651218f349005103085 0x64001755345038c2ca2481c6 cert30_100_13 0 0).isSome = true := by decide +kernel
def subatlas_100 : List AtlasEntry := [pat_100_0, pat_100_1, pat_100_2, pat_100_3, pat_100_4, pat_100_5, pat_100_6, pat_100_7, pat_100_8, pat_100_9, pat_100_10, pat_100_11, pat_100_12, pat_100_13]
set_option maxRecDepth 200000 in
def subcov_100 : List Nat := [0xa2481c61440c20400740c1551349140f38d30b289207185103081000cf30,0x44cc5551349140f38d30b289207185103081002d2305544d24503ce34c2c,0x6a6a9e268998acaa89a48a079c69859449038c2881840801e99835354f13,0x81c61440c2040175d65544d24503ce34c2ca2481c61440c20401348f0d3c,0x24503ce34c2ca2481c61440c20401b48f0e3c5d65544d24503ce34c2ca24,0x5103081008d23c5d65544d24503ce34c2ca2481c61440c20401f5d65544d,0xe30a206102013a678e0d83a0f0340cf5759551349140f38d30b28920718,0x920718510308100ad048706c1d0781a067ac2eb2aa2692281e71a6165124,0x4d24503ce34c2ca2481c61440c20402f5121961759551349140f38d30b28,0xa079c69859449038c28818408066aa42a3d0d43a0c83c0d03496585d6554,0xd32c2eb2aa2692281e71a61651240e30a20610201bb4cb0bacaa89a48]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_100 : (verifyCover subatlas_100 19 22 0x800000000000000080000000000000004000000000000000400000000000000020000000000000001000000000000000100000000000000008000000000000000800000000000000040000000000030002000000000000c00100000000000020048000000000001800400000000000060020000000000001201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0x3fffff 0xfff 0xfff 0x2cb28a2482071c61440c2040103081001 0x51218f349005103085 0x55345038c2ca2481c6 subcov_100 0 0).isSome = true := by decide +kernel
private theorem no30_100 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_100.1 → j < pat_100.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_100.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_100.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_100
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_100 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_100
  simp only [subatlas_100, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_0) ok30_100_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_1) ok30_100_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_2) ok30_100_2
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_3) ok30_100_3
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_4) ok30_100_4
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_5) ok30_100_5
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_6) ok30_100_6
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_7) ok30_100_7
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_8) ok30_100_8
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_9) ok30_100_9
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_10) ok30_100_10
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_11) ok30_100_11
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_12) ok30_100_12
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_100_13) ok30_100_13

theorem init_102 : buildInit pat_102.1 pat_102.2.1 pat_102.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000001000000000000000080000000000000008000000000000000400000000000000900000000000010102000000000000c001000000000000200480000000000011004000000000000c0020000000000002201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0x1fffff, 0x1fff, 0xfff, 0xb28a2481c71881440c2040103081001, 0xb31218c389005103085, 0x5134503cd2ca2481c6) := rfl
def pat_102_0 : AtlasEntry := (21, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(8,12),(11,12),(6,13),(7,14),(7,15),(8,16),(9,17),(10,18),(10,19),(11,20),(12,14)], [])
theorem init_102_0 : buildInit pat_102_0.1 pat_102_0.2.1 pat_102_0.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000001000000000000000080000000000000108000000000000000400000000000004900000000000010102000000000000c001000000000000200480000000000011004000000000000c0020000000000002201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0x1fffff, 0x5fff, 0x1fff, 0xb28a2481c71881440c2040103081001, 0xc00b31218c389005103085, 0xe5134503cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_102_0 : List Nat := [0x9a8741e07c5058442a110bd9d0781d1556a6a9e2721d068ab6ea3c0d0339,0xa350f0340d89e9e80a2915a905aa415c3d0d43a0f036128a4bcd22b348bc,0x4c1769055a4155405d901583495502ad902ea6a998721f0741a2a8a4d98e,0x81b13d7098ac262f848b95c2a570aaa02ec80ba9946a1b066ce1915b845e,0x360e83c0db4a292f348acd22aa90bc9a8741e07c504c22a9c731d46a1e06,0x92e0b8ad0e2d0c8bd142ad20bad02f06c1a52278a2915a905aa415c3d0d4,0xa05c68151a05e0d834a5d11c22ab08aaf19c731d46a1e0681b13d38e4a63,0x1c24ab092ba9aa6e198721f06c1d068c78714e1c568a1769055a4179]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_102_0 : (verifyStream 30 15 21 0x80000000000000004000000000000000400000000000000020000000000000001000000000000000080000000000000108000000000000000400000000000004900000000000010102000000000000c001000000000000200480000000000011004000000000000c0020000000000002201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0x1fffff 0x5fff 0x1fff 0xb28a2481c71881440c2040103081001 0xc00b31218c389005103085 0xe5134503cd2ca2481c6 cert30_102_0 0 0).isSome = true := by decide +kernel
def pat_102_1 : AtlasEntry := (21, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(8,12),(11,12),(6,13),(7,14),(7,15),(8,16),(9,17),(10,18),(10,19),(11,20),(12,15)], [(12,14)])
theorem init_102_1 : buildInit pat_102_1.1 pat_102_1.2.1 pat_102_1.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000001000000000000001080000000000000008000000000000000400000000000008900000000000010102000000000000c001000000000000200480000000000011004000000000000c0020000000000002201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffff, 0x9fff, 0x1fff, 0xb28a2481c71881440c2040103081001, 0x30000b31218c389005103085, 0xf5134503cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_102_1 : List Nat := [0x9b8741e07c5058442a110bd9d0781d1556a6a9e2721f068ab6ea3c0d033d,0xa350f0340d89c9c80a2915a905aa415c3d0d43e0f036128a4bcd62b358bc,0xac156b05e44155405d901583495502ad902ea6a998721f0741a2a8a4d98e,0x81b1397858bc222b088b95c2a570aaa02ec80ba9946e1b066ca1915b845d,0x3e0c83c0db4a292f358acd62aa90bc9b8741e07c504c22a9c731d46a1e06,0x92e0b8ad0e2f0c8bd142ad60bad02f06c1a52270a2915a905aa415c3d0d4,0xa05c68151a05e0d834a5d11c22ab08aaf19c731d46a1e0681b13938a4a62,0x1c2cab0b2ba9aa6e198721f07419068c78714e1c568a176b055ac179]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_102_1 : (verifyStream 30 15 21 0x80000000000000004000000000000000400000000000000020000000000000001000000000000001080000000000000008000000000000000400000000000008900000000000010102000000000000c001000000000000200480000000000011004000000000000c0020000000000002201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffff 0x9fff 0x1fff 0xb28a2481c71881440c2040103081001 0x30000b31218c389005103085 0xf5134503cd2ca2481c6 cert30_102_1 0 0).isSome = true := by decide +kernel
def pat_102_2 : AtlasEntry := (21, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,9),(8,12),(11,12),(6,13),(7,14),(7,15),(8,16),(9,17),(10,18),(10,19),(11,20)], [(12,14),(12,15)])
theorem init_102_2 : buildInit pat_102_2.1 pat_102_2.2.1 pat_102_2.2.2 = some (0x80000000000000004000000000000000400000000000000020000000000000001000000000000000080000000000000008000000000000000400000000000000900000000000010102000000000000c001000000000000200480000000000011004000000000000c0020000000000002201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x100000000000000010000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffff, 0x1fff, 0xfff, 0xb28a2481c71881440c2040103081001, 0xb31218c389005103085, 0x5134503cd2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_102_2 : List Nat := [0xd0791f1516190a8642f2741e07c555a9e2689cc7519ab0ba8f0340d25230,0x3c0d03629a9a81a105a84168a45a0dc3b0f4350d858332a0ccaa292f26a1,0x5610555017640560ce5542ab644b2e02aa80b89a27d1d466aa293663a8d4,0x32aa84bd322b4c8b9322a4c8ae602e26d1e8641a31ba45e11179305d841,0x36d2a10b8332a0ccaa292f26a1d0791f1513482a71cc751a8781a06c535e,0x438b4222f450ab082cb40bc1b06746a61a105a84168a4560e8370ec3d0d4,0x468178360ce97347482ad20abc671cc751a8781a06c534f3929ce4b8ae2b,0xaac06ae2689bc671cc7d1b47519b1e1c538715a285d84156105a68171a05,0x91f1516190a8642f2741e07c555a9e2689cc7d19ab0ba8f0340d35330701,0xd0362929281a105a84168a45e0dc3b0f4350d858732a1ccaa292f26e1d07,0x555017640560ce5542ab644b2e02aa80b89a27d1d466aa293663a8d43c0,0xaa84bd322b4c8b9322a4c8ae202e26d1e8641a31ba45a1117630558c1791,0x2a10b8732a1ccaa292f26e1d0791f1513482a71cc751a8781a06c525e072,0xbc222f450ab182cb40bc1b06746a41a105a84168a45e0c8370ec3d0d436d,0x178360ce97347482ad20abc671cc751a8781a06c524f2929ca4b8ae2b438,0xeae2689bc671cc7d1d46519b1e1c538715a285d8c156305a68171a05468,0x47c1e0681e182b2b4f5354f4350f03556a6a9e86a1e06aaa2e8331703aac,0x23e8f83c0d03c3057491f47c1e0681e182bac8d23e8f83c0d03c3056491f,0x85c4ca360e83c0d093092f418ad062d418a50629088b31e06819ca468c8d,0x418b50629418ac222cc781a067299a3039540e549165ec615b185ac614b1,0xb068c0e55039524597b1856c616b1852c6151368d83a0f03424c64bd062b,0xc2897142545097828598d43c0d034d6144b8a12a284bc142cc6a1e0681a4,0x350f0340d25934638ca8e32e218ac2229088b2c42e140b0502d4781a0674,0x6a3c0d033a6544b8a12a284bc542cc6a1e0681a6b2a25c50951425e2a166,0x89c86c519a9e2689cc66ad1a31c654719710c5611148445962170a058281,0x4e43e28cd9a353c4d1398cd5340ae0d4a8352cc14ba1a2a868b8e22a388b,0xc0d033a5121a9e2689cc66aba0570ea543a96e0a5d1d154745cf1153c45c,0x28a90a51f06c1d0781a13090d09954265f1915c645b1914c645211179105,0x2d65665c32150c8555214a3e0d83a0f03426521881aa206b0b32e190a864,0x3c0d034a620ea883ac6ccb8642a190a6a42947c1b0741e0684d24310b544,0x98ea3d0d4]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_102_2 : (verifyStream 30 24 21 0x80000000000000004000000000000000400000000000000020000000000000001000000000000000080000000000000008000000000000000400000000000000900000000000010102000000000000c001000000000000200480000000000011004000000000000c0020000000000002201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x100000000000000010000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffff 0x1fff 0xfff 0xb28a2481c71881440c2040103081001 0xb31218c389005103085 0x5134503cd2ca2481c6 cert30_102_2 0 0).isSome = true := by decide +kernel
def subatlas_102 : List AtlasEntry := [pat_102_0, pat_102_1, pat_102_2]
set_option maxRecDepth 200000 in
def subcov_102 : List Nat := [0xb289207185103081001cf3051349140f38d30b289207185103081000ce30,0x144d24503ce34c2ca2481c61440c20400b51349140f38d30]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_102 : (verifyCover subatlas_102 5 21 0x80000000000000004000000000000000400000000000000020000000000000001000000000000000080000000000000008000000000000000400000000000000900000000000010102000000000000c001000000000000200480000000000011004000000000000c0020000000000002201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0x1fffff 0x1fff 0xfff 0xb28a2481c71881440c2040103081001 0xb31218c389005103085 0x5134503cd2ca2481c6 subcov_102 0 0).isSome = true := by decide +kernel
private theorem no30_102 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_102.1 → j < pat_102.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_102.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_102.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_102
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_102 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_102
  simp only [subatlas_102, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_102_0) ok30_102_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_102_1) ok30_102_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_102_2) ok30_102_2

theorem init_122 : buildInit pat_122.1 pat_122.2.1 pat_122.2.2 = some (0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000009000000000000000480000000000008202000000000000410100000000000020048000000000001200400000000000090020000000000004201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062, 0x0, 0xfffff, 0x3fff, 0xfff, 0x2ca2481c62071440c2040103081001, 0x2ca34c18d309005103085, 0x4d24503ce2ca2481c6) := rfl
set_option maxRecDepth 200000 in
def cert30_122 : List Nat := [0x60d8a29864564f1398ea350f03496a6a9e2689cc7219c993c4e63a8f033d,0x49592c54841743c0f0aa99695d4f1398da390d89c9a60d4d53c4d1398e43,0x90416420560815d005540150b2b05a5cb49592c54841743c0f0b0b05a5cb,0x940b41e06a454415ca0598817b405610170405e8016a00582dac96170d05,0xaa6baad4b98ea350cc431328718b54a2ba90b8442e9a0aa682b620a5882b,0xd86c1d0781b142c2a4f13b0d83a0f0362858525d16b5b56d1d4721b07419,0x102f4791f0781e182da58895a22558815a205e8f23e0f03c305a4c9d2789,0xb2122b888b6222e888ad282ca40ae202d880ba202a1722c44ad112ac40ad,0x30a8]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_122 : (verifyStream 30 14 20 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000009000000000000000480000000000008202000000000000410100000000000020048000000000001200400000000000090020000000000004201000000000000081100000000000004280000000000000214000000000000010a00000000000000850000000000000062 0x0 0xfffff 0x3fff 0xfff 0x2ca2481c62071440c2040103081001 0x2ca34c18d309005103085 0x4d24503ce2ca2481c6 cert30_122 0 0).isSome = true := by decide +kernel

private theorem graph_context6 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v = 3)
    (no3 : ¬ cycleGraph 3 ⊑ G) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no5 : ¬ cycleGraph 5 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G) : Context G := by
  refine ⟨cub, ?_⟩
  intro l len nd adj close
  simp only [List.mem_cons, List.not_mem_nil, or_false] at len
  have large : 3 ≤ l.length := by omega
  have cp := OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2.cycle_of_ring G l large nd adj close
  rcases len with h | h | h | h | h
  · exact no3 (h ▸ cp)
  · exact no4 (h ▸ cp)
  · exact no5 (h ▸ cp)
  · exact no8 (h ▸ cp)
  · exact no16 (h ▸ cp)

private theorem even_order {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have h := G.even_card_odd_degree_vertices
  simpa only [cub, show Odd (3 : Nat) from ⟨1, rfl⟩, Finset.filter_true, Finset.card_univ] using h

theorem cubic_hexagon_lower32 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v = 3)
    (no3 : ¬ cycleGraph 3 ⊑ G) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no5 : ¬ cycleGraph 5 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G)
    (has : cycleGraph 6 ⊑ G) : 32 ≤ Fintype.card V := by
  have hgt : 30 < Fintype.card V := by
    by_contra! hle
    have ctx := graph_context6 G cub no3 no4 no5 no8 no16
    obtain ⟨copy⟩ := has
    let f0 (i : Nat) := copy ⟨i % 6, Nat.mod_lt _ (by decide)⟩
    have hf0_inj : ∀ ⦃i j⦄, i < 6 → j < 6 → f0 i = f0 j → i = j := by
      intro i j hi hj eq
      have val : i % 6 = j % 6 := congrArg Fin.val (copy.injective eq)
      simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using val
    have hf0_adj : ∀ e ∈ initSixEdges, G.Adj (f0 e.1) (f0 e.2) := by
      intro e he
      simp only [initSixEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact copy.toHom.map_adj (by decide)
    have r0 := buildInit_sound (by decide : 6 ≤ 64) hf0_inj hf0_adj (by simp) initSix_ok
    obtain ⟨pat, hpat, g, ginj, gadj, gnadj⟩ :=
      verifyCover_sound ctx fastAtlas _ _ _ _ _ _ _ _ _ _ _ _ _ f0 r0 ok_cover
    simp only [fastAtlas, List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no30_000_adj1 ctx hle g ginj gadj gnadj
    · exact no30_000_adj2 ctx hle g ginj gadj gnadj
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_000_indep) ok30_000_indep
    · exact no30_002 ctx hle g ginj gadj gnadj
    · exact no30_022 ctx hle g ginj gadj gnadj
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_222) ok30_222
    · exact no30_100 ctx hle g ginj gadj gnadj
    · exact no30_102 ctx hle g ginj gadj gnadj
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_122) ok30_122
  obtain ⟨m, hm⟩ := even_order G cub
  omega

end W3Fast

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1.H1 :=
  fun _ G _ _ cub no3 no4 no5 no8 no16 has => W3Fast.cubic_hexagon_lower32 G cub no3 no4 no5 no8 no16 has
