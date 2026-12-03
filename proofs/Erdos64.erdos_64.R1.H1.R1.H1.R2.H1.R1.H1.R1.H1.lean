import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-! Proof of Erdos64.erdos_64.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1:
    Every finite cubic graph containing a pentagon and avoiding C3, C4, C8, C16
    has at least 32 vertices. Verified via compact bitmask search certificates.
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
  forbiddenRing : ∀ l : List V, l.length ∈ [3, 4, 8, 16] → l.Nodup → l.IsChain G.Adj →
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
    (hu : u < k) (hlen_ok : steps + 2 ∈ [3, 4, 8, 16])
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
    have hring_len : (ring.map f).length ∈ [3, 4, 8, 16] := by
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
              have hlen_ok : (if kind == 0 then 6 else 14) + 2 ∈ [3, 4, 8, 16] := by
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

/- ### 15-pattern atlas and certificates for N = 30 -/

def pat_00000_adj1 : AtlasEntry := (20, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12)], [])
def pat_00000_adj2 : AtlasEntry := (20, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14)], [])
def pat_00000_indep : AtlasEntry := (20, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19)], [(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(10,19),(11,12),(11,13),(11,14),(11,15),(11,16),(11,17),(11,18),(11,19),(12,14),(12,15),(12,16),(12,17),(12,18),(12,19),(13,14),(13,15),(13,16),(13,17),(13,18),(13,19),(14,16),(14,17),(14,18),(14,19),(15,16),(15,17),(15,18),(15,19),(16,18),(16,19),(17,18),(17,19)])
def pat_00001 : AtlasEntry := (18, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17)], [])
def pat_00002 : AtlasEntry := (19, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18)], [])
def pat_00012 : AtlasEntry := (17, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,8),(5,11),(6,10),(6,12),(7,13),(7,14),(8,15),(9,10),(9,16)], [])
def pat_00022 : AtlasEntry := (18, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,12),(6,11),(6,13),(7,14),(7,15),(8,10),(8,16),(9,11),(9,17)], [])
def pat_00102 : AtlasEntry := (17, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,9),(7,14),(8,15),(8,16),(9,10)], [])
def pat_00122 : AtlasEntry := (16, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,12),(6,11),(6,13),(7,9),(7,14),(8,10),(8,15),(9,11)], [])
def pat_00202 : AtlasEntry := (18, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,12),(5,13),(6,11),(6,14),(7,10),(7,15),(8,16),(8,17),(9,10),(9,11)], [])
def pat_00212 : AtlasEntry := (16, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,8),(5,12),(6,11),(6,13),(7,10),(7,14),(8,15),(9,10),(9,11)], [])
def pat_00222 : AtlasEntry := (17, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,13),(6,12),(6,14),(7,10),(7,15),(8,11),(8,16),(9,10),(9,12)], [])
def pat_02022 : AtlasEntry := (17, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,13),(6,10),(6,12),(7,14),(7,15),(8,10),(8,11),(9,12),(9,16)], [])
def pat_02222 : AtlasEntry := (16, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,12),(5,14),(6,10),(6,13),(7,11),(7,15),(8,10),(8,12),(9,11),(9,13)], [])
def pat_22222 : AtlasEntry := (15, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,13),(6,11),(6,14),(7,10),(7,12),(8,11),(8,13),(9,12),(9,14)], [])
def fastAtlas : List AtlasEntry := [pat_00000_adj1, pat_00000_adj2, pat_00000_indep, pat_00001, pat_00002, pat_00012, pat_00022, pat_00102, pat_00122, pat_00202, pat_00212, pat_00222, pat_02022, pat_02222, pat_22222]
def initFiveEdges : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(4,0)]
theorem initFive_ok : buildInit 5 initFiveEdges [] = some (0x90000000000000014000000000000000a00000000000000050000000000000012, 0, 0x1f, 0x1f, 0x0, 0x3081001, 0x103084, 0x0) := rfl
set_option maxRecDepth 200000 in
def coverWords : List Nat := [0x929a30ace67138119288119a4a249511a090a0a3a828a8e2811068240a01,0x209001083108ce245673389c08c9c59879468a30e412002106211b6289c4,0x420c41f6c513892538b30d28f1461c82400420c4233c90f2cc34a385187,0x1852480810040c8d89a8e0464c182c9111a0a0484f38b31034a1461c8240,0x1f626a381193ca34c2ce1c614920204010323386189a8e0464f28d38b307,0xc29240e0802061159a3060c23349c4a249503ca34e30b1c6149202040103,0x2481c10040c217627023251a71661e30a4903820081845678c1479c59868,0x62002ec4e0464a3cc2ce34614920704010308ace183461028f34e2cc185,0x89c08c9469859c78c29240e0802061159e3070c2059c61e51a30e4122821,0x1a51e30e4122821062002e78c313811940a3cd30b386149207040103085d,0x65154490b323a40a054a3cd38c2d14052481c60040c2043d89c08ca059c6,0xe51a71859048a30e18800211190379c4929648cca2763811d3061b1a0a04,0xc3862000843e40de7124a79469661c41228c3862000844671210379c4929,0x468a49038c008184091aa281c4929a4850e36341408ca079469c59841228,0x61023ea8a07124a79859a51c29240e300206102467122a281c4929e61671,0x34b2481c61440c20402b3490b246671289c08ea079859c69429240e30020,0x648a30e4080021062e40e2494c3cd28e2c920718510308100ace2430f38a,0x5103081005c81c4929859c51a79240e30a2061020159e486922051c69e61,0xb903892530b34a38f2481c61440c20402b3c90e2440c3cb38a34920718,0xa38d2cc3c91461c81000420c5cf24207124a81879669471240e30a206102,0x1c0a049505c4a24648180a9879671a52281038c292184080207903892540,0x9c4e0474f38d2cc2861c82450420c4008d59c4e0474a1c7359a812130919,0x28c1872091410831001f56713811d3ce34a30b187209141083100232c715,0x74f30b38a3481c61490c2040108d89a8e0474d1c288191c0a049503ce34b,0x1852430810041f626a3811d3cc2cd28e20718524308100423387189a8e04,0xe0474f30a38b3481c61490c2040108d89a8e0474d1c2c8103cc2ce34a207,0x2071852430810041f626a3811d3cc28d2ce20718524308100423387189a8,0x81959c3861671e69438c2924040802065668e1438c0a048503cc28e34b,0x470b1c40f38d2cc287209146083100045d89c08e9859a79c50e30a490102,0x474c28d3ce2c71852480810040cace1c30a38f34b1c61492020401032b3,0xcd1c614920204010317627023a68e2079c69461639048a3041880022ec4e,0x40c20f627023a81859469e70e30a49010200818b9c38c4e0475030b28e3,0x381212c81c5a08e943882e05024a48c312891930b28e34f4501852481c10,0x86149207040103088cc2062513812134f38c28b1492071801030812b5971,0x9440e2d0474b1c2cd40f38c2852481c60040c2045d8944e0484b34f38c2,0x4903820081844661031289c0909a79c61650a49038c008184095acb89c09,0x5101a38a08e946a079c61629240e3002061022ec4a27024251a79c61630a,0x390200084191964044ec7024259871e69448a30e4080021064644ec70242,0x425102823a59461c81e69228c39020008418f913b1c0909461c79a59228c,0x210620bacb8944e0484b202cc3ce40d285187209001083105d65c4a2702,0x25946a079c60c29240e08020610f9840c4a27024251879c81a58a30e4120,0x6351b8125287091c62512326a281e71859449038c2881840801ec4a27024,0x20c400123348159c4e0484f38b34a307209146083100048d59c4e0484c20,0x1252c7103ce2cd30a1c82451820c40011f5671381213ce2cc28d1c824518,0x123348159c4e0484f38a34b307209146083100048d59c4e0484c206351a8,0x503ce28d30b1c82451820c40011f5671381213ce28c2cd1c82451820c400,0x640c4d47024279c69661449038c28818408046c4d4702425101848c4a247,0x71a59461240e30a20610200fb1351c0909e71a51859240e30a2061020119,0x119640c4d47024279c61669449038c28818408046c4d4702425101a4881e,0x81e71859469240e30a20610200fb1351c0909e71851a59240e30a2061020,0x81c61490c204010acd2038d2cf28c2071852430810042b3080a20605024a,0x18408021598405902071a61679440e30a4861020082ec4e0484e30b3ca34,0x8100417627024271851e59a40e30a486102008566901c69479661038c292,0x4281e59469c61048a30e18800210bb1381213081038d30a3cb2071852430,0xe30a490102008187b13812140f2ca30e3482451870c4001085cd2062702,0xd2ce30a2481c61440c20403b3890d243080b20625123a50e1c6985947a28,0x8c29218408021b9c4840e25124a79c61469630a4903820081846e40a2494,0xd9c486121a406a079c61458c29240e0802061199038944929a7967185103,0x89253ce34a30b1852481c10040c237205124a61671a51240e30a20610201,0x614920704010308cc81c4a2494c3cb38d2881c61490c204010dce2420712,0x4bc81c4a2494f34a30b3852481c60040c204dce24309189213103ce34a2c,0x253cc28d2ce149207180103081373890d2440f38d28c2c52481c60040c20,0x8524308100433389081c4a249503ce30a34b1492071801030812f2071289,0x89213081140f38d30a2c52481c60040c2049c81c4a2494f34c40b38a2071,0x29240e080206117b0281c4929679c61468e30a49010200819b9c48692312,0x4a2494d2d03ce30a1c61492020401032f38918140e25124a5a079c61468c,0x40103373890c2434818944909a5a281e71850c29240e08020610db0281c,0x4e2494b40f38d28c1852481c10040c22f6050289252cf38d28c1c6149202,0x81c10040c21b6050289c492985a079c69438c2924040802065e712302814,0x4a5a079a51870a49038c0081840999c48612312892130b4503ce34a18524,0x481c60040c204cce243490b4503ce34a3052481c60040c2046d8140e2512,0xe25124a5a281e71851a29240e30020610236c0a071289252d03cc28d3852,0xe30020610226c0a0712892534c2d140f38a1c61492020401032738918140,0x2481c61440c20403b3890d243080a202c7189448e9692281e71a61429240,0x408021b9c48c0e25124a79c61669430a4903820081846ec0a2494d28e30b,0x21a406a079c61650c29240e080206119b038944929a79471859038c29218,0x34b30a1852481c10040c237605124a61471a59240e30a20610201d9c4861,0x4010308cd81c4a2494c3ca38d2c81c61490c204010dce246071289253ce,0xa2494f34b30a3852481c60040c204dce24309089213103ce34b286149207,0xd28e149207180103081373890d2440f38d2cc2852481c60040c204bd81c4,0x100433389181c4a249503ce30b34a1492071801030812f6071289253cc2c,0x1140f38d30b2852481c60040c2049d81c4a2494f34c40a38b20718524308,0x80206117b0281c4929479c61668e30a49010200819b9c486921138921308,0x2903ce30b1c61492020401032f38918140e25124a52079c61668c29240e0,0x73890c24348089c4909a52281e71858c29240e08020610db0281c4a2494d,0x40f38d2cc1852481c10040c22f60502892528f38d2cc1c61492020401033,0xc21b6050289c4929852079c69638c2924040802065e7123028144e2494a,0xa59870a49038c0081840999c48612113892130a4503ce34b1852481c1004,0x40c204cce243490a4503ce34b3052481c60040c2046d8140e25124a52079,0x52281e71859a29240e30020610236c0a071289252903cc2cd3852481c600,0x10226c0a0712892534c29140f38b1c61492020401032738918140e25124a,0x718510308100dce243490c20288189448e9492281e71a61629240e300206,0xa206102019b02892538b34a3cc2481c61440c2040373c90f2cd28e30920,0x124a79a5a051c61038c292184080217b038944929c4881e71669461240e3,0xe30a4861020084ec0e25124a71a5a051e61038c2921840802179e48c0e25,0x40806e7921e59851c69240e30a20610201b9c486121a4079c6968a051840,0x25389103ce2cc28d2481c61440c204033605124a71661479a49038c28818,0x852430810042f3c9181c4a2494f30b40a38d2071852430810042f6071289,0x8c4a2484f38c2d140a3481c61490c2040109d81c4a2494e30b40a3cd2071,0x59851e49038c2881840805e7922079a59851c49038c2881840805e712184,0xa2061020179c486922281e71a59851240e30a20610200db03894492a071a,0x36c0e25124a81c61669479240e30a2061020179e4881e61669471240e30,0x89471038c29218408020db038944929c488a079c61669449038c28818408,0x26c0e25124a81c6985a251e40e30a48610200836792303894492a079a616,0x1240e30a20610201b9c4869218405902079c6985a489440e30a486102008,0x81c61440c204033205124a71469679849038c2881840806e7921e51a59c6,0x1c4a2494f34a40b38c2071852430810042f207128925389103ce28d2cc24,0x3081c61490c2040109c81c4a2494e34a40b3cc2071852430810042f3c908,0x10308100dcf243ca30b38d2481c61440c2040373890c243480f38d29140b,0x25124a7122079c51859a49038c2881840806640a2494e28c2cf349207185,0x40e30a4861020085e7921038944929e61481671a40e30a4861020085e40e,0x430918944909e71852281669038c2921840802139038944929c61481679a,0xe34a30b3c920718510308100bcf2440f34a30b38920718510308100bce2,0x1c61440c20402f3890d244503ce34a30b2481c61440c20401b2071289254,0x81006c81c4a2495038c28d2cf2481c61440c20402f3c9103cc28d2ce248,0x4c2912ce2071852430810041b2071289253891140f38c28d2c9207185103,0x40104c81c4a2495038d30a44b3c81c61490c2040106cf2420712892540f3,0xa38c292404080206667121a48c4a2484c2040f38d30a4912c81c61490c20,0xe080206113b0281c4929c59481e61a38c292404080206667921e59481c61,0x4b29140e3071852480810040c6d8140e25124a7121652281e71868c29240,0x84d8140e25124a71a5948a079838c2924040802063679230281c4a2494f3,0xc292404080206667121848690312892134b2924503ce3061492070401030,0x206113b028144929c59481e69838c292404080206667921e59481c69838,0x9140e3471852480810040c6d8140a27124a7121652281e71a60c29240e08,0x8140a27124a7185948a079a38c292404080206367923028144e2494f30b2,0x40e30a2061020139c48612312892130b2924503ce346149207040103084d,0x4d8140e25124a8a071a59461e49038c2881840804e7922281e696518712,0xcc2ca34e2481c61440c2040273890d2449140f38d2ca3092071851030810,0x30a206102009b0281c4a2495140e30b28d3c9207185103081009cf244503,0xc2ca49140e1c614920204010313605038944929c4892281e71859469240e,0x605038944929c69859492281e38c2924040802062679230281c4a2494f34,0xd2ca2481c61440c20400334a1349140f38d30b289207185103081000cc28,0x440c20400334b1349140f38d30a2c9207185103081000cc2c4d24503ce30,0xcc0b29349140f38d3052481c60040c2040ce304d24503ce30d28b2481c61,0xf38c3452481c60040c2040ce342ca4d245038f34c149207180103081033,0x207040103080d0382ca4d245038f30d149207180103081033cd0b2934914,0xd03c34c2ca4d24113ce1852481c10040c20344e0d30b29349140f386149,0x4d241138f1852481c10040c20344f0d30b29349140e3c614920704010308,0x6149202040103034d00f38d30b2934914071852480810040c0d24034c2ca,0x3034d10f38d30b2934904471852480810040c0d2443ce34c2ca4934501c,0xf38d30b2934881c61490c2040100ca483ce34c2ca4934111c61492020401,0xc81c61490c2040100ca4c4503ce34c28b4d2207185243081004032d21140,0x81001ce284503ce34c28b493207185243081004032d31140f38d30b2924,0xd245038f34c2ca2481c61440c2040073ca1349140f38d30b289207185103,0x28b2481c61440c2040073cb1349140f38d30a2c9207185103081001ce2c4,0x1030810744c0b29349140f38d3052481c60040c2041d0304d245038f34c,0xd0b29349140f38c3452481c60040c2041d0342ca4d24113ce34c14920718,0x140f386149207040103081d2382ca4d24113ce30d1492071801030810744,0x7040103081d23c34c2ca4934503ce1852481c10040c2074ce0d30b29349,0xca4034c2ca49345038f1852481c10040c2074cf0d30b29349140e3c61492,0x8b4d24501c6149202040103072d00f38d30b2934914071852480810040c1,0x149202040103072d10f38d30b2934904471852480810040c1ca443ce34c2,0x4073521140f38d30b2934881c61490c2040101cc483ce34c28b4d24111c6,0x38d30b2924c81c61490c2040101cc4c4503ce30d2ca4d220718524308100,0x2ca2481c61440c20400b4503ce30d2ca493207185243081004073531140f,0x4d24503ce34c]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_cover : (verifyCover fastAtlas 73 5 0x90000000000000014000000000000000a00000000000000050000000000000012 0 0x1f 0x1f 0x0 0x3081001 0x103084 0x0 coverWords 0 0).isSome = true := by decide +kernel

theorem init_00000_adj1 : buildInit pat_00000_adj1.1 pat_00000_adj1.2.1 pat_00000_adj1.2.2 = some (0x20000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000004400000000000000020000000000000102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0xfffff, 0x17ff, 0x3ff, 0x2492081c7186145103081000081001, 0xa00c49038c283103084, 0x4d13cd2c9207185) := rfl
def pat_00000_adj1_0 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,13),(20,22),(13,11)], [])
theorem init_00000_adj1_0 : buildInit pat_00000_adj1_0.1 pat_00000_adj1_0.2.1 pat_00000_adj1_0.2.2 = some (0x10000000000000000010000000000000402400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000010084000000000002004400000000000002020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x7fffff, 0x103fff, 0x1037ff, 0x1430a2492081c7186145103081000081001, 0xd00000000050a34c49038c283103084, 0x160000000002d50144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_0 : List Nat := [0x50b99c8a458241c0a04b5a5235291e46c381409eb4a46a523c8d87028139,0xe0e56332b1e958d4ac7a1a0e05029a72b19958f4ac6a563d0d0702814961,0x2069f290f28869443d141a8a0ed2b472919948f4a46a523b0f0702813d54,0xa0d4507695a54f0e5233291e948d4a4761e0e050272a02df122d8916c0d3,0x9948f4a46a523b0f0702813d7016f8916c48b60699034f9c8794434a21e8,0x66563d2b1a958f43414a7958dcac7656332b1e958d4ac7a1a0a732907291,0xf2b1b958ecac]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_0 : (verifyStream 30 13 23 0x10000000000000000010000000000000402400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000010084000000000002004400000000000002020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x7fffff 0x103fff 0x1037ff 0x1430a2492081c7186145103081000081001 0xd00000000050a34c49038c283103084 0x160000000002d50144d13cd2c9207185 cert30_00000_adj1_0 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_1 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,13),(20,22),(13,14)], [(13,11)])
theorem init_00000_adj1_1 : buildInit pat_00000_adj1_1.1 pat_00000_adj1_1.2.1 pat_00000_adj1_1.2.2 = some (0x10000000000000000010000000000000402400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000002080000000000010404000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x8000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x1077ff, 0x1037ff, 0x1430a2492081c7186145103081000081001, 0xd00000000d50a00c49038c283103084, 0x160000000003950144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_1 : List Nat := [0x99034f9389e0b05659853c291a148f8341c0a2b30a785234291f06838141,0xc43cc21b440d42d273119988d9847ca436521e86838140a4b4236a11b606,0x58a5373119988d9847ca436521e86838140a4ac447454368a19450f9886c,0x3d541ac46291b0e04b8f405888e8a86d14328a1f310d988798436881a85c,0x36889e148ec446622358618c30f8341c0a12c5c662e372919948eca47a52,0x1985]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_1 : (verifyStream 30 11 23 0x10000000000000000010000000000000402400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000002080000000000010404000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x8000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x1077ff 0x1037ff 0x1430a2492081c7186145103081000081001 0xd00000000d50a00c49038c283103084 0x160000000003950144d13cd2c9207185 cert30_00000_adj1_1 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_2 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,13),(20,22)], [(13,11),(13,14)])
theorem init_00000_adj1_2 : buildInit pat_00000_adj1_2.1 pat_00000_adj1_2.2.1 pat_00000_adj1_2.2.2 = some (0x10000000000000000010000000000000402400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000010004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x200000000000000048000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x1037ff, 0x1017ff, 0x1430a2492081c7186145103081000081001, 0xd00000000050a00c49038c283103084, 0x160000000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_2 : List Nat := [0xd364e2782c1596e14f0ac68563e0d07028adc29e158d0ac7c1a0e0504f34,0x7086d303d0b49cc4666236e11f290d9487a1a0e050292d08da846d81a640,0x4dcc4666236e11f290d9487a1a0e050292b111d150da2865143e621b310f,0x6b118e46c3812e39016223a2a1b450ca287cc436621ee10da607a17162b,0x278563b1319898d618630c3e0d070284b17198b8dca466523b291e948f55,0x220f2381409eb88c6c463cc41d220f2381409ca458c8a470281356e14da6,0x4a3a1e0d070281495828e4447c4436221e440d4341c0b0b88c6c463cc41d,0x68d44a3a1e0d07029cd489f118d88c79883a441f070272b960406fa552b4,0x5162033d0a878341c0a05c43147cce4523616090702812d604ad0256202b,0x883a8f0702745489f118d88c69863cc41d220ea3c1c09f2e70a225b8a2cc,0x4c1e4702813d7118d88c79983a4c1e470281394cb1c4636231a618f31074,0x94743c1a0e05029ab0d1c888f8886c443c981e868381617118d88c79983a,0xd1a894743c1a0e0529a913e231b118f33074983e0a04e572c080df4aa568,0xa2c4067a150f06838140b88628f99c8a46c2c120e05025ac095a04ac4056,0x307d1e0a04e8a913e231b118d70c79983a4c1f4782813e5ce1444b714598,0x503860503a552d170a855d5cb199c8a46c3814096b88c6c4635c31e660e9,0x146d128f874341c0a052518a368947c3a1a0e050292ca05f86c2c1c0a04f,0x8140a4b2817e1b0b0702813d44e088338c51b44a3e1d0d0702814e220ce3,0xd128f874341c0a053888738c51b44a3e1d0d070281494628da251f0e8683,0x9bf0d858381409e90137e1b0b0702813d54e1e1b0b07028139221ce3146,0x2c1c0a04e5c66363319018e80c7ca43ca21a510f4506a283b281ad301368,0xb6185eb90d1887c443d0c1e9c0f12e4e711f188ea447a150d05a5068786c,0x2d8617ae434621f110d4307a703c4b922d0e711f188ea447a150d05a5c30,0x5b9c20b6105f102e8816d190886828c83639c47c623a911e8543416970c,0xa052545d0a8782c1c0a0574e5c6672291b0e05025ae711f188ea447a150d,0x81627188d8c478c23c841a420e838140a6b8c46c623c611e420d210741c0,0x52545d0a8782c1c0a0574f5c480cf03268193d091b470ca387a150d0702,0x1627188d8c479c23c8c1a460e838140a6b8c46c623ce11e460d230741c0a,0x50272aae342a1e0b0702815d580cf03268193d191b470ca387a150d07028,0x7c361e0b0702813e6978d4bc6e1f0d8782c1c0a04e4a5e370f86c3c160e0,0x70281626502fc2e1b0f058381409ea070d0a8782c1c0a0575a5e352f1b8,0xb132817e170d8782c1c0a04f513870c4d86268813f051b828ec147a150d,0x27ca9c3c2e1b0f058381409cb8626c3134c09f868dc34761a3d0a8683814,0xf93d168f0582b481e3c2e1b0f058381409cb0136809bf0b86c3c160e050,0x2b9915f472da3974343e4f45a3c160ad2278c515a28ae6457d1cb68e5d05,0x3c2e1b0f058381409f334569a]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_2 : (verifyStream 30 22 23 0x10000000000000000010000000000000402400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000010004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x200000000000000048000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x1037ff 0x1017ff 0x1430a2492081c7186145103081000081001 0xd00000000050a00c49038c283103084 0x160000000000150144d13cd2c9207185 cert30_00000_adj1_2 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_3 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,18),(20,22),(18,11)], [(20,13)])
theorem init_00000_adj1_3 : buildInit pat_00000_adj1_3.1 pat_00000_adj1_3.2.1 pat_00000_adj1_3.2.2 = some (0x1000000000000000001000000000000044040000000000000002000000000000100a000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000040020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x141fff, 0x1417ff, 0x1430a2492081c7186145103081000081001, 0x1201400000000a48c49038c283103084, 0x1600b0000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_3 : List Nat := [0x3e521cc72341c0a2b95a6cad3e521cc72341c0a0995a7ca4398e46838141,0xac9c62763133189e8c4d462759e0e0565cad36569f290e6391a0e0514cad,0x7e2237111d888cc44791c09f1a70f189b8c4ec6266313d189a8c4eb3c1c0,0xec5066283a0e05d9d1136889f888dc44762233111e470272aa45f444da22,0x7290f30869843f141b8a0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_3 : (verifyStream 30 11 23 0x1000000000000000001000000000000044040000000000000002000000000000100a000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000040020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x141fff 0x1417ff 0x1430a2492081c7186145103081000081001 0x1201400000000a48c49038c283103084 0x1600b0000000150144d13cd2c9207185 cert30_00000_adj1_3 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_4 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,18),(20,22),(18,16)], [(20,13),(18,11)])
theorem init_00000_adj1_4 : buildInit pat_00000_adj1_4.1 pat_00000_adj1_4.2.1 pat_00000_adj1_4.2.2 = some (0x10000000000000000010000000000000440400000000000000020000000000001102000000000000000100000000000004010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x200000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x1517ff, 0x1417ff, 0x1430a2492081c7186145103081000081001, 0x1201401200000a00c49038c283103084, 0x160100000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_4 : List Nat := [0x509a284e8587c9e0e05658293c509a284e8587c9e0e0565a552e46838141,0x6e6647d3036981a880e8406bae829b414f0a85a8e47026a59a2a1178293c,0x8436c21ca60ea207c1a0a33202e90179053ac48f0b51c8a47025ac04da02,0xbe405d202f20a7d291e970272e829b414ea391c09a9c68e219b10cf30869,0x35529ea24e512794634a31d440f23812e2610eb087ca83b141d0702daa02,0x5b54053c589a2c4f202690139051e8702d2e829b414ea391c09aa646788b,0x4c9e538d29c65103c8a47025c79a39446ca23aa21f2a0ec507a2835141e0,0x51862883d481d240f02745b43a0a6d053a8e47026ab919e62cc54a7a9939,0x5014f16268b13c809a404e4147a1c0b5332c69963acb1e948f]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_4 : (verifyStream 30 14 23 0x10000000000000000010000000000000440400000000000000020000000000001102000000000000000100000000000004010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x200000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x1517ff 0x1417ff 0x1430a2492081c7186145103081000081001 0x1201401200000a00c49038c283103084 0x160100000000150144d13cd2c9207185 cert30_00000_adj1_4 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_5 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,18),(20,22),(18,17)], [(20,13),(18,11),(18,16)])
theorem init_00000_adj1_5 : buildInit pat_00000_adj1_5.1 pat_00000_adj1_5.2.1 pat_00000_adj1_5.2.2 = some (0x10000000000000000010000000000000440400000000000000020000000000001202000000000000040100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x200000000000000000000000000000010800000000000000000000000000000400000000000000000000000000000000000000000000001000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x1617ff, 0x1417ff, 0x1430a2492081c7186145103081000081001, 0x1201448000000a00c49038c283103084, 0x160110000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_5 : List Nat := [0x509a284e8586c9e0e05658693c509a284e8586c9e0e0565a552e46838145,0x6e6647d3036981a880e8406bae869b434f0a85e8e45026a59a3a1178693c,0x8436c21ca60ea207c1a0a13202e901790d3bc48f0bd1c8a45025ac04da02,0xbe405d202f21a7d291a970272e869b434fa391409a9c68e219b10cf30869,0x35569ea24e512794634a31d440f22812e2610eb087ca83f141d0702dae02,0x5b5c053c589a2c4f2026901390d1a8702d2e869b434fa391409aa646788b,0x4c9e538d29c65103c8a45025c79a3b446da23aa21f2a0fc507a2835141e0,0x51862883d581d2c0f02745b43a1a6d0d3e8e45026ab919e62cc55a7a9939,0x7014f16268b13c809a404e4346a1c0b5332c69963acb1e948f]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_5 : (verifyStream 30 14 23 0x10000000000000000010000000000000440400000000000000020000000000001202000000000000040100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x200000000000000000000000000000010800000000000000000000000000000400000000000000000000000000000000000000000000001000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x1617ff 0x1417ff 0x1430a2492081c7186145103081000081001 0x1201448000000a00c49038c283103084 0x160110000000150144d13cd2c9207185 cert30_00000_adj1_5 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_6 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,18),(20,22)], [(20,13),(18,11),(18,16),(18,17)])
theorem init_00000_adj1_6 : buildInit pat_00000_adj1_6.1 pat_00000_adj1_6.2.1 pat_00000_adj1_6.2.2 = some (0x10000000000000000010000000000000440400000000000000020000000000001002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x200000000000000000000000000000030800000000000004000000000000000400000000000000000000000000000000000000000000001000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x1417ff, 0x1017ff, 0x1430a2492081c7186145103081000081001, 0x1201400000000a00c49038c283103084, 0x160000000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_6 : List Nat := [0xeb8cc6c663b091e420ea391c09cb0a85c8e868381409a9668c8d07028149,0xc1a0e05029a40a5b44a3a1e0b06838140a6b8cc6c663b091e420ea391c09,0x38c4cc62781134089db88f4c47ca436521f05b552c6052d0296d128e8782,0x94ccc722916090702812d180be405ee4673233e489d244f65d2a970a8556,0xd4a857591d0d0702813538d0e4633231e488d244761d0a86838140bb2ab9,0xe301b180da58153c489cc44e6107a2039101f0582ca9051c888f8886c443,0x914be305b182ca8a6a883d0f06838140a6b45478823d141e0a0f11068883,0xe68c8e868381409aa60662a237111d888d504728232c21cc782c1a0e0509,0x1b4b06a79913b889dc20f4c072603e0b059521a3b111f310d9886a9d0ae9,0xb67059534d5307a160d0702814d69a8f3047a683c341a220f1107ce03670,0xd070281355c0cc54c6e263b131aa18e50c6584398b078341c0a132697ce0,0x227c6236311eb08f25069283e09cae58d2a9743c160d0702814d2d3191d0,0x79893a449f090f560793034981a136227c6236311eb08f25069283e09eb6,0x261f090d84875683395571c62b6315ea55349d0a8574e2733139f12cd896,0x89cf0b6685b3a449d250f66075303c981a4c0f02849289f730ec987a4c35,0x9a8c4e4027b3235991d848f23a150f055982c718ad8c57a954d2742a15d1,0x158cc72291c0a04b5a3335199c80cf6646b323b091ec742a1e0ab3258d18,0x110368d44e5a1e0b06838140a6a098d101a880f62b1d0a86838140bb32bb,0x42a162620cd1067903398a1e440e2206d1a89eb10668833c819cc50f2207,0x728a6343c160d0702814d61c4d0e278813d051cc50da2865143c881c440f,0xe68873c839dc50f26071303e8d44f588734439e41cee28793038981f46a2,0xb06838140a6b1e268f13cc09e868ee286d14328a1e4c0e2607a150b1310,0x847cac365619d3288e9447e467b233f18968c4bd0c5a862d6565454b1a1e,0x963244e9227d103a881ecba552e150aaad2c9a964ec34798a3d511aa88e9,0xb3c059a02cea886b4c1632a269513d889f188d8c47ac23c941a4a0f8274b,0xb50c5e9c2f9166c8b3c059a02cea886b4c9611897a18b50c5e8c2f9166c8,0xae58c911a488f4406a203b0e85438140bb3329998e4523814096b1897a18,0xc2236111e4a0d2507d168e45827ac889f088d844792834941f45a391609c,0x639148e05025ac161c8ce6467c913a489f440ea207d2a968b8542af32227,0x4e4247994ce8543c160ab3015680ab9895f212d9097a150f0582bacca66,0x911e880d440761d0a86838140b8b329998e4523814096b4626a3135009c8,0x53331c8a4702812e68ccd46672033b091e6532b1d0a8583c15664b192234,0x66]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_6 : (verifyStream 30 21 23 0x10000000000000000010000000000000440400000000000000020000000000001002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x200000000000000000000000000000030800000000000004000000000000000400000000000000000000000000000000000000000000001000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x1417ff 0x1017ff 0x1430a2492081c7186145103081000081001 0x1201400000000a00c49038c283103084 0x160000000000150144d13cd2c9207185 cert30_00000_adj1_6 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_7 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,19),(19,11)], [(20,13),(20,18)])
theorem init_00000_adj1_7 : buildInit pat_00000_adj1_7.1 pat_00000_adj1_7.2.1 pat_00000_adj1_7.2.2 = some (0x100000000000000000100000000000004804000000000000100a0000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000080020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4200000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x181fff, 0x1817ff, 0x1430a2492081c7186145103081000081001, 0x1650000000000a4cc49038c283103084, 0x132c00000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_7 : List Nat := [0x36721dc72341c0a2b95a6cad36721dc72341c0a0995a6ce43b8e46838141,0xac9c62763133189e8c4d46275960e0565cad36569b390ee391a0e0514cad,0x7e2237111d888cc44791409f1a70f189b8c4ec6266313d189a8c4eb2c1c0,0xecd066683a0e05d9d1136889f888dc44762233111e450272ae45f444da22,0x3390f7086b843f341b9a0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_7 : (verifyStream 30 11 23 0x100000000000000000100000000000004804000000000000100a0000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000080020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4200000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x181fff 0x1817ff 0x1430a2492081c7186145103081000081001 0x1650000000000a4cc49038c283103084 0x132c00000000150144d13cd2c9207185 cert30_00000_adj1_7 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_8 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,19),(19,16)], [(20,13),(20,18),(19,11)])
theorem init_00000_adj1_8 : buildInit pat_00000_adj1_8.1 pat_00000_adj1_8.2.1 pat_00000_adj1_8.2.2 = some (0x10000000000000000010000000000000480400000000000011020000000000000002000000000000000100000000000008010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4200000000000000008000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x1917ff, 0x1817ff, 0x1430a2492081c7186145103081000081001, 0x1650001300000a00c49038c283103084, 0x134000000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_8 : List Nat := [0x709a384e8787c960e05658293c709a384e8787c960e0565a552e46838141,0x6ee64753032981a980e8c06baa8299414f0a85a8a47026a59a2a1178293c,0x8437c21da60ea607c1a0a33602eb0179053acc8d0b51c8a47025ac04da02,0xbec05d602f20a7d391e950272a8299414ea291c09a9c68e239b11cf7086b,0x35529fa24ed127b4635a31d4c0f23812e2e10ef086ce83b341d0702daa06,0x5b540d3c789a3c4f6026b0139051e8502d2a8299414ea291c09aa64e788f,0x4c9ed38d69c65303c8a47025c79a39446ca23ba21b3a0ecd07a6835341e0,0xd1862983d481d240d02745b42a0a65053a8a47026ab939e63cc54a7e993b,0x5034f1e268f13d809ac04e4147a140b5372c6b963bcb1e9c8f]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_8 : (verifyStream 30 14 23 0x10000000000000000010000000000000480400000000000011020000000000000002000000000000000100000000000008010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4200000000000000008000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x1917ff 0x1817ff 0x1430a2492081c7186145103081000081001 0x1650001300000a00c49038c283103084 0x134000000000150144d13cd2c9207185 cert30_00000_adj1_8 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_9 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,19),(19,17)], [(20,13),(20,18),(19,11),(19,16)])
theorem init_00000_adj1_9 : buildInit pat_00000_adj1_9.1 pat_00000_adj1_9.2.1 pat_00000_adj1_9.2.2 = some (0x10000000000000000010000000000000480400000000000012020000000000000002000000000000080100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4200000000000000108000000000000100000000000000000000000000000000800000000000000000000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x1a17ff, 0x1817ff, 0x1430a2492081c7186145103081000081001, 0x165004c000000a00c49038c283103084, 0x134400000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_9 : List Nat := [0x709a384e8786c960e05658693c709a384e8786c960e0565a552e46838145,0x6ee64753032981a980e8c06baa8699434f0a85e8a45026a59a3a1178693c,0x8437c21da60ea607c1a0a13602eb01790d3bcc8d0bd1c8a45025ac04da02,0xbec05d602f21a7d391a950272a8699434fa291409a9c68e239b11cf7086b,0x35569fa24ed127b4635a31d4c0f22812e2e10ef086ce83f341d0702dae06,0x5b5c0d3c789a3c4f6026b01390d1a8502d2a8699434fa291409aa64e788f,0x4c9ed38d69c65303c8a45025c79a3b446da23ba21b3a0fcd07a6835341e0,0xd1862983d581d2c0d02745b42a1a650d3e8a45026ab939e63cc55a7e993b,0x7034f1e268f13d809ac04e4346a140b5372c6b963bcb1e9c8f]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_9 : (verifyStream 30 14 23 0x10000000000000000010000000000000480400000000000012020000000000000002000000000000080100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4200000000000000108000000000000100000000000000000000000000000000800000000000000000000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x1a17ff 0x1817ff 0x1430a2492081c7186145103081000081001 0x165004c000000a00c49038c283103084 0x134400000000150144d13cd2c9207185 cert30_00000_adj1_9 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_10 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,19)], [(20,13),(20,18),(19,11),(19,16),(19,17)])
theorem init_00000_adj1_10 : buildInit pat_00000_adj1_10.1 pat_00000_adj1_10.2.1 pat_00000_adj1_10.2.2 = some (0x10000000000000000010000000000000480400000000000010020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4200000000000000308000000000000100000000000000008000000000000000800000000000000000000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x1817ff, 0x1017ff, 0x1430a2492081c7186145103081000081001, 0x1650000000000a00c49038c283103084, 0x130000000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_10 : List Nat := [0xeb9cc6ce63b191e460fa391409cb0a8548a878381409a9668c8d0702814d,0xc1a0e05029240a5b44a2a1e0b06838140a4b9cc6ce63b191e460fa391409,0x38c4cc62781134089fb88d4c47ca436521f05b552c6052d0296d128a8782,0x95cdc722916090702812d580bc405ee4e73273ec89d644fe5d2a970a8556,0xd4a85749150f0702813538d0e4e33271ec88d6447e1d0a86838140bb3abb,0xe301b180da48153c489cc44e6106a2039101f0582ca9051c888f8886c443,0x914be305b182ce8a6e88350f06838140a49454788235141e0a0f11068883,0xe6848a878381409aa60e63a23f1119888dd04768233c21dc782c1a0e0509,0x1b4906a79913b889dc20d4c072603e0b059521a3b111f310d9886a9d0ae9,0xb67059d34dd306a160d0702814929a8f3046a683c341a220f1107ce03670,0xf070281355c1cc74c7e2633131ba18ed0c67843b8b078341c0a132697ce0,0x227c6236311ef08f27069383e09cae58d2a9543c160d070281492d209150,0x79893a449f190f520791034881a136227c6236311ef08f27069383e09eb6,0x261f090d84875783395571c62b6315ea55349d0a8575c4f36279b88ccc46,0x17cd0be66233a449d250fe2075103c881a440f02849289b730ec987a4c35,0x9a9c4ec0276323f891bc48f23a150f055982c718ad8c57a954d2742a15d6,0x178dc72291c0a04b5a7335399d80cec647f1237891ec742a1e0ab3258d38,0x1103e8944e4a1e0b06838140a4a090d301a980fe2f1d0a86838140bb32bf,0x42a162620cd1066903399a1e440e2207d1289eb106688334819ccd0f2207,0x728a4143c160d0702814960c4d062788135051ccd0da6865343c881c440f,0xe688734839dcd0f26071303e8d44f588734439a41cee68793038981f46a2,0xb06838140a4b16268b13cc09a868ee686d34329a1e4c0e2607a150b1310,0x847cac365619d3688eb447e4e7b273f18968c4bd0c5a862d6565454b0a1e,0x963644eb227d303a981fcba552e150aaad2c9a964fc347b8a3d511aa88eb,0xb3c059a02cea886b4c1632a269513d889f188d8c47bc23c9c1a4e0f8274b,0xb50c5e9c2e916648b3c059a02cea886b4c9611897a18b50c5e8c2e916648,0xae58d911ac88f4c06a603f0e85438140bb372b9b8e4523814096b1897a18,0xc2236111e4e0d27075128e45827ac889f088d8447938349c1d44a391609c,0xe39148e05025ac161c9ce64e7d913ac89f4c0ea607d2a968b8542af32227,0x4e4647b95ce8543c160ab3015680ab9895d212c9097a150f0582badcae6,0x911e980d4c07e1d0a86838140b8b72b9b8e4523814096b4e26a7137009d8,0x57371c8a4702812e69ccd4e676033b191ee572b1d0a8583c15664b1b2235,0x6e]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_10 : (verifyStream 30 21 23 0x10000000000000000010000000000000480400000000000010020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4200000000000000308000000000000100000000000000008000000000000000800000000000000000000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x1817ff 0x1017ff 0x1430a2492081c7186145103081000081001 0x1650000000000a00c49038c283103084 0x130000000000150144d13cd2c9207185 cert30_00000_adj1_10 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_11 : AtlasEntry := (24, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,23),(13,11)], [(20,13),(20,18),(20,19)])
theorem init_00000_adj1_11 : buildInit pat_00000_adj1_11.1 pat_00000_adj1_11.2.1 pat_00000_adj1_11.2.2 = some (0x100000000000000010000000000000000010000000000000c00400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000084000000000002004400000000000002020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0xc200000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x103fff, 0x1017ff, 0x51430a2492081c7186145103081000081001, 0x160000000002ca34c49038c283103084, 0x170000000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_11 : List Nat := [0x7a150f06838140a494a47a150f06838140a4aa58c2a172291d0a87028135,0x2e150aaad291a948f42a1e0d0702814d2948f42a1e0d0702814d6948d4a4,0x74b9c3510fe56372b1d958ccac7a56352b1e84e96386b55be572d94cba55,0x6372b1d958ccac7a56352b1e84e9a887f2b1b958ecac66563d2b1a958f42,0x407254d92a7c2436121f478341457254d92a7c2436121f4783414158b1e5,0xa52856796234b11d510e8a07c1c0a04e5c95364a9f090d8487d1e0d05157,0xc95364a9f090d8487d1e0d050558933251d508f39869cc3a281e86838140,0x23ce61a730e8e07a1a0e050294a179e588d2c475443a381f070281395d11,0x2045dc42f13c1c0a04f8e547254d92a7c2436121f478341455624cc94774,0x8950f0702813a3d51c0536029d014c80a799a8f070281557022d8117408b,0xd1e0d050572c7014d80a740532029e66a3c1c0a0558c08ba0459022ee217,0x6321f478341455901cb5365a9f190d8c87d1e0d0515cb5365a9f190d8c87,0xe8a06a1a0e050294a159e588d2c475443a281f0702813972d4d96a7c643,0x7c1c0a04e564472d4d96a7c6436321f478341415624ccb475423c661a33,0x515589332d1dd08f19868cc3a381a86838140a5285e796234b11d510e8e,0x55c08b6045d022c8117710bc4f0702813e3951cb5365a9f190d8c87d1e0d,0x2e8116408bb885e2543c1c0a04e8f547014d80a740532029ee6a3c1c0a05,0x38140b2a4c8c2a172291c0a04b5c0536029d014c80a7b9a8f07028156302,0x835441e420f02813d4858f8c46c623d441aa20f210781409cb52a9d0a868,0x742a1a0e0502cac0a5a052da251f0e8543c1a0e05029c90b1f188d8c47a8,0x7a98354c1e460f02813d48d8f9c46ce23d4c1aa60f230781409ca6c8d4aa,0x4aa742a1a0e0502cac0a5a052da25170e8543c1a0e05029491b1f388d9c4,0x9d2270f0b8742a1e0d070281496989d4c4fa2275113e954bc1a0a0a090d,0x419ec0cd606790334819d4702749843e60cf1067b0335819e40cd206751c,0xe1a6275313e889d444fa552f06828a8a43c2e1d0a878341c0a05259833c,0x839ac1cf20e6907328e04e9b087cc39e21cf60e6b073c839a41cca3813a4,0x66b033c819a40cda35128e04e904c785c3a150f06838140a4b30e78873d,0x1e170e8543c1a0e05029ccc19e20cf6]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_11 : (verifyStream 30 17 24 0x100000000000000010000000000000000010000000000000c00400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000084000000000002004400000000000002020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0xc200000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x103fff 0x1017ff 0x51430a2492081c7186145103081000081001 0x160000000002ca34c49038c283103084 0x170000000000150144d13cd2c9207185 cert30_00000_adj1_11 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_12 : AtlasEntry := (24, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,23),(13,14)], [(20,13),(20,18),(20,19),(13,11)])
theorem init_00000_adj1_12 : buildInit pat_00000_adj1_12.1 pat_00000_adj1_12.2.1 pat_00000_adj1_12.2.2 = some (0x100000000000000010000000000000000010000000000000c00400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000002080000000000000404000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0xc200000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001008000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x1077ff, 0x1017ff, 0x51430a2492081c7186145103081000081001, 0x1600000000d38a00c49038c283103084, 0x170000000000150144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_12 : List Nat := [0x1a948f42a1e0d07029ad291a948f42a1e0d070292a9c32291d0a87028135,0xf8e56332b1f65b35998e85438140b09a316518bd6ab70ba150e0502aad29,0x614f8586c2c3e0d070282b1c1cac66563d2b1a958fb2d9cce45c3a1c0a04,0x4466223e121b090f42a1e0d070292e4a9d614f8586c2c3e0d07028ae4a9d,0xb090f42a1e0d0702925051f250dc2866143a0a1f110d88875843d281b69c,0x70282b9c312a6e2233111f090d8487a150f0683814e6254dc4466223e121,0x42a1e0d070292e5a9d614f8586c2c3e0d07028ae5a9d614f8586c2c3e0d0,0x92d051f2d0dc6866343a1a1f110d88875843d281b69c4466223e321b190f,0x33111f190d8c87a150f0683814e6254dc4466223e321b190f42a1e0d0702,0x2c2398e8543c1a0e0525a954e854341c0b2a0c8d2a972381409cb12a6e22,0x10be105b082dc4466223d0f06838146440ce584731d0a878341c0a6a2067,0xa0e05351073b611dc742a1e0d0702928b2352a9d0a868381656452f22169,0x2b2297910b4885f082d8416e2233111a878341c0a1220e76c23b8e8543c1,0x140b08a117c5136289ea38d51c728e3d0a870281613d01a954e854341c0b,0x241a920fc2e1e0e05025ca9e22456508be289b144f51c6a8e39471e85438,0x150f068381414901b0a75853e889d444f91f0b8702813e244af20a69053d,0x702829a0228a74053c149e084f4186a0c3e061d030f82c15a6829d414fa,0x6404d14e80a78293c309e870d4387c1c3a0e1f0582b4d053a829f42a1e0d,0xe0505890b9885ec28d614730a3d111c888f8886c4437268543c1a0e0505,0x68381416242e6217b0a35851cc28d44472223e221b110dc974068543c1a,0x8d44472223e221b110dc9910b4885f082d8417a150f068381463dc1a150f,0x36146b0a39851e88]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_12 : (verifyStream 30 20 24 0x100000000000000010000000000000000010000000000000c00400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000002080000000000000404000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0xc200000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001008000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x1077ff 0x1017ff 0x51430a2492081c7186145103081000081001 0x1600000000d38a00c49038c283103084 0x170000000000150144d13cd2c9207185 cert30_00000_adj1_12 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_13 : AtlasEntry := (25, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,23),(13,24),(13,15)], [(20,13),(20,18),(20,19),(13,11),(13,14)])
theorem init_00000_adj1_13 : buildInit pat_00000_adj1_13.1 pat_00000_adj1_13.2.1 pat_00000_adj1_13.2.2 = some (0x20000000000000100000000000000010000000000000000010000000000000c00400000000000000020000000000000002000000000000000100000000000000010000000000000020800000000000000080000000000100804000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0xc200000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000200000000000001048000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0x10b7ff, 0x1037ff, 0xd51430a2492081c7186145103081000081001, 0x1600000034060a00c49038c283103084, 0x170000000003d50144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_13 : List Nat := [0x1742a1c0a0555a5235291e8542c1a0a0535a5235291e8542c1a0a052553c,0xb299c89874381409d1cbc665e3ecb66b331d0a8702816134e2ca717ad56e,0x86c1a0e0514c953bc29f0f0d8786c1a0e050563c3978ccbc7a5e352f1f65,0x310ef086a7036d3988ccc47c2436121e8542c1a0a0524c953bc29f0f0d87,0x4e9b988ccc47c2436121e8542c1a0a0524a1a364a1b850cc2874143e621b,0xc29f0f0d8786c1a0e050573c6274dcc466623e121b090f42a160d05029cc,0x88ccc47c6436321e8542c1a0a0524cb53bc29f0f0d8786c1a0e0514cb53b,0x6321e8542c1a0a0525a1a365a1b8d0cc6874343e621b310ef086a7036d39,0x4702813d6274dcc466623e321b190f42a160d05029cc4e9b988ccc47c643,0x50b0682814d440ce784731d0a85834140a4b52a9d0a868381654191a552e,0x702ca48a5e442d2217c20b6105b898cc4c7e160d07028c8819cf08e63a1,0x1cef84771d0a85834140a6a20e77c23b8e8542c1a0a05251646a553a150d,0x352a9d0a868381652452f2216910be105b082dc4c6626370b0683814244,0x8d50c72863d0a870281611422f8a26c513d431aa18e50c7a150e0502c272,0x744895e414d20a7e4837241d84c341c0a04b9538448aca117c5136289ea1,0x582b4d0d3a869fc2e160d0702829203e14ef0a7d313a989f236130e0502,0xa1a750d3f85c2c1a0e05053404534e81a782934109f830dc186c0c3a061f,0xe4f0b858341c0a0ac809a69d034f05268613f0e1b870d838741c3e0b0569,0x61b92e80f0b858341c0a0b3217710bf851bc28ee147a6239311f130d8986,0xd07028c7383c2e160d070282cc85dc42fe146f0a3b851a988e4c47c4c362,0x7c28de14770a3d311a988e4c47c4c36261b932216910be105b082fc2e160]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_13 : (verifyStream 30 19 25 0x20000000000000100000000000000010000000000000000010000000000000c00400000000000000020000000000000002000000000000000100000000000000010000000000000020800000000000000080000000000100804000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0xc200000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000200000000000001048000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0x10b7ff 0x1037ff 0xd51430a2492081c7186145103081000081001 0x1600000034060a00c49038c283103084 0x170000000003d50144d13cd2c9207185 cert30_00000_adj1_13 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_14 : AtlasEntry := (26, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,23),(13,24),(13,25),(18,11)], [(20,13),(20,18),(20,19),(13,11),(13,14),(13,15)])
theorem init_00000_adj1_14 : buildInit pat_00000_adj1_14.1 pat_00000_adj1_14.2.1 pat_00000_adj1_14.2.2 = some (0x200000000000000020000000000000100000000000000010000000000000000010000000000000c0040000000000000002000000000000000a000000000000000100000000000000010000000000000000800000000000000080000000000300004000000000002004400000000000040020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0xc2000000000000010000000000000001000000000000000000000000000000000000000000000000020000000000000002000000000000010c8000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x143fff, 0x1037ff, 0x34d51430a2492081c7186145103081000081001, 0x1600b00000060a48c49038c283103084, 0x170000000006550144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_14 : List Nat := [0x4a793b0d1a8a8f9486ca43b441e04e565454b1a552e8543c160d07028149,0x153a349f0d0f30879103488188509ca23e1a1f110d88879843c881a440db,0x8791034881b694f2761a3d151f290d94876883c09caea83119da0cf82a6c,0x33b419f0d4d86a74693e1a1e610f2206910310a119447c343e221b110f30,0xf0583814e68a8d4547ca436521d4743813960e181d2a978ac5c2a155462,0x79843c881a440dc5a2a35151f290d948751d0e04e52713e111b088fc3a15,0xa21d8a0f4506a283e901b480f24069203d101bb39446ca239111f110d888,0x9286c943d241a920f83813d5848e9847c94364a1e920d4907c1c09cac58a,0xd4907c1c09cae5872719938f49c6a4e3d0a8782c1a0e05029cb091d308f,0xe05029cb191d308f9686cb43d241a920f83813d58c8e9847cb4365a1e92,0x2814d708ad8457c964d2742a1c0b2b05872719938f49c6a4e3d0a8782c1a,0xc883e09d34c8c095a04ad53a150f058341c0a0534812b54e8543c160d070,0xc9638456c22bd4aa792c9a4e8542cc52f1c898f4886a443d241a920d9107,0x60d0702814d204ad53a150f058341c0a0535c22b6115f259349d0a8702c2,0x14ac72163ca21a510f4906a4832441d220f8274d3030256812b54e8543c1,0x3e8543c160d0702814d41319148e05025ae115b08af52a9e4b2693a150b1,0x838140a6a2989015f072d839760a3d051a828e4c4784c34261a8782ac984,0xd580af8396c1cbb0d1e868d43472623c261a130f43c1564c21f42a1e0b06,0xe6414d20a7c6236311ef08e9847938349c1f04e5b4c68543c160d0702814,0xe59b1a150f058341c0a053590534829f188d8c47bc23a611e4e0d2707c13,0x785c3a150f058341c0a05b9e170e8543c160d0702816]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_14 : (verifyStream 30 16 26 0x200000000000000020000000000000100000000000000010000000000000000010000000000000c0040000000000000002000000000000000a000000000000000100000000000000010000000000000000800000000000000080000000000300004000000000002004400000000000040020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0xc2000000000000010000000000000001000000000000000000000000000000000000000000000000020000000000000002000000000000010c8000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x143fff 0x1037ff 0x34d51430a2492081c7186145103081000081001 0x1600b00000060a48c49038c283103084 0x170000000006550144d13cd2c9207185 cert30_00000_adj1_14 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_15 : AtlasEntry := (26, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,23),(13,24),(13,25),(18,16)], [(20,13),(20,18),(20,19),(13,11),(13,14),(13,15),(18,11)])
theorem init_00000_adj1_15 : buildInit pat_00000_adj1_15.1 pat_00000_adj1_15.2.1 pat_00000_adj1_15.2.2 = some (0x200000000000000020000000000000100000000000000010000000000000000010000000000000c00400000000000000020000000000000102000000000000000100000000000004010000000000000000800000000000000080000000000300004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0xc2000000000000010000000000000001008000000000000000000000000000000000000000000000020000000000000002000000000000010c8000000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x1537ff, 0x1037ff, 0x34d51430a2492081c7186145103081000081001, 0x1601001200060a00c49038c283103084, 0x170000000006550144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_15 : List Nat := [0xa503d8e04e582134109f030d818740c3e0e956564068543c160d07028149,0x2814e6848ea847c943b0a1e940d4a07b1c09eb42475423e4a1d850f4a06,0x72c109a084f8186c0c3a061f074ababa0312575423d281a940f62d128d07,0x475423e5a1d8d0f4a06a503d8e04f5a323aa11f2d0ec687a5035281ec702,0x140a6a270d2a9782c1a0e0505892baa11e940d4a07b168946838140a7346,0xc4f122744134409e118f4146a0a39051c880f42c4c61194742a1e0b06838,0x3a061a510ec507a2835a4812f10668833c819a40cea391c09eaa70c189a0,0x39b38620cd106790334819d47238139440ce40678293c109a084f8186c0c,0xf2ce0c419a20cf20669033a8e4702728859cb08ea84751d0a8782c1a0e05,0x118439421d8743c160d0702e4a085d102f10668833c819a40cea391c09]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_15 : (verifyStream 30 13 26 0x200000000000000020000000000000100000000000000010000000000000000010000000000000c00400000000000000020000000000000102000000000000000100000000000004010000000000000000800000000000000080000000000300004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0xc2000000000000010000000000000001008000000000000000000000000000000000000000000000020000000000000002000000000000010c8000000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x1537ff 0x1037ff 0x34d51430a2492081c7186145103081000081001 0x1601001200060a00c49038c283103084 0x170000000006550144d13cd2c9207185 cert30_00000_adj1_15 0 0).isSome = true := by decide +kernel
def pat_00000_adj1_16 : AtlasEntry := (26, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,12),(10,20),(12,21),(20,22),(20,23),(13,24),(13,25)], [(20,13),(20,18),(20,19),(13,11),(13,14),(13,15),(18,11),(18,16)])
theorem init_00000_adj1_16 : buildInit pat_00000_adj1_16.1 pat_00000_adj1_16.2.1 pat_00000_adj1_16.2.2 = some (0x200000000000000020000000000000100000000000000010000000000000000010000000000000c00400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000300004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0xc2000000000000010000000000000001108000000000000000000000000000004000000000000000020000000000000002000000000000010c8000000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x1037ff, 0x1037ff, 0x34d51430a2492081c7186145103081000081001, 0x1600000000060a00c49038c283103084, 0x170000000006550144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj1_16 : List Nat := [0xfe381396284d1427c2c36161d0b0f83a559591114868543c160d07028149,0x539a123ba11b250cc287a7035381fc7027ad091dd08d92866143d381a9c0,0x4268a13e161b0b0e8587c1d2aeae88c49ddd08f4e06a703f8b44a341c0a0,0x8d96866343d381a9c0fe3813d68c8ee846cb4331a1e9c0d4e07f1c09cb1,0x9a81c34aa5e0b06838145624eee847a7035381fc5a251a0e05029cd191dd,0x489d104d30278463d0d1a868e4347220350b13184651d0a8782c1a0e0502,0x869443f141e8a0d69a04bc439a21cf20e6907328e47027aa9c316268b13c,0xe188734439e41cd20e651c8e04e55033b019e1a4f14268a13e161b0b0e85,0x8310e68873c839a41cca391c09ca21e72c23ba11d4742a1e0b0683814e6c,0x610ed087e1d0f058341c0b938217440bc439a21cf20e6907328e47027cb3,0x6ca835a60e152c6954ba150f058341c0a0534b4c68543c160d070281495,0xa2a35151f290d9487d1e09cb90a7c053cc49a624c80c71023e2e1b170f95,0xd4b07c13958b1aa235511f288d9447c4436221e4c0d260741766444d2227,0x66123ae11f250d9287a58352c1f04f9e123b0919848eb847c94364a1e960,0xd4b07c13e78c8ec6466323ae11f2d0d9687a58352c1f04e572c7848ec24,0x91c22b6115ea553c964d2742a16560b1e323b19198c8eb847cb4365a1e96,0x57a954f259349d0a8598a5e39131e910d4887a58352c1b260f9307c13a71,0x60d4b064983a4c1f04e9c60708ad8457a954f259349d0a858592c708ad84,0x20d2107c13968b1c22b6115ea553c964d2742a1622958e42c794434a21e9,0x1a7c6236311d708f184790834841f04f990d34869f188d8c475c23c611e4,0x4a0d2507c13e6434d21a7c6236311d708f584792834941f04e5b2c6434d2,0x1d0a8782c1a0e0502ecb3a32291c0a04b590d34869f188d8c475c23d611e,0x48e05025c89c342a1e0b06838140a6a098b098742a1e0b06838140bb2c26,0x6790334819f45a35128e44e5e18bb0c59862f84e6c273a139e434d21a791,0xcd2067d168d44a3913a620cd106790334819f45a35128e44f9538620cd10,0x42f3c829a414f2291c0a04b90384531a150f058341c0a053588334419e40,0xc89f2a70c439a21cf20e6907368f46a251c89c9c317618b30c5f0bcd85e7,0xa6b10e68873c839a41cda3d1a89472274c439a21cf20e6907368f46a251,0x2e60b1cc0b6605e302d1817d168d44a2a1609f2a5881c342a1e0b0683814,0x2cc31790534829e45238140973c316e18bb0c59862f20a69053c8a470281,0x140973058e605b302f18168c0be8b46a25150b04f952c44e1e18b70c5d86,0xec316618bc869a434f2291c0a04b9e18b70c5d862cc31790d34869e45238,0xf8e38bb1c598e2f9106c883c441a220f22a120e05025c81e2a70f0c5b862,0xbd168d44a3913a5ce1a552f45a35128e44e9638725938944f45a35128e44,0x1d168d44a3913a745a35128e44e98386954]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj1_16 : (verifyStream 30 17 26 0x200000000000000020000000000000100000000000000010000000000000000010000000000000c00400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000300004000000000002004400000000000000020000000000010102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0xc2000000000000010000000000000001108000000000000000000000000000004000000000000000020000000000000002000000000000010c8000000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x1037ff 0x1037ff 0x34d51430a2492081c7186145103081000081001 0x1600000000060a00c49038c283103084 0x170000000006550144d13cd2c9207185 cert30_00000_adj1_16 0 0).isSome = true := by decide +kernel
def subatlas_00000_adj1 : List AtlasEntry := [pat_00000_adj1_0, pat_00000_adj1_1, pat_00000_adj1_2, pat_00000_adj1_3, pat_00000_adj1_4, pat_00000_adj1_5, pat_00000_adj1_6, pat_00000_adj1_7, pat_00000_adj1_8, pat_00000_adj1_9, pat_00000_adj1_10, pat_00000_adj1_11, pat_00000_adj1_12, pat_00000_adj1_13, pat_00000_adj1_14, pat_00000_adj1_15, pat_00000_adj1_16]
set_option maxRecDepth 200000 in
def subcov_00000_adj1 : List Nat := [0x40800659a30a85d0a8702815135418542e4523814098b0a85c8a47028129,0x79c69859449038c2881840800e71a2caa89a48a079c69859449038c28818,0x5438140a8a4a0b2aa2692281e71a61651240e30a206102005acaa89a48a0,0x7185103081004d04859551349140f38d30b289207185103081003cb4868,0x551349140f38d30b289207185103081005d14859551349140f38d30b2892,0xf96989a8342a1c0a054565544d24503ce34c2ca2481c61440c20401b59,0x1a61651240e30a206102011a098b2aa2692281e71a61651240e30a206102,0x8408056b2aa2692281e71a61651240e30a206102013a298b2aa2692281e7,0x20718510308100bcb34685438140a8acaa89a48a079c69859449038c2881,0x544d24503ce34c2ca2481c61440c20403338d1759551349140f38d30b289,0xacaa89a48a079c69859449038c2881840806e79a32291d0a870281355d65,0x5d65544d24503ce34c2ca2481c61440c20403b2d219148e854381409ab0b,0x185103081010d961759551349140f38d30b28920718510308100fd048658,0x1961759551349140f38d30b289207]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_00000_adj1 : (verifyCover subatlas_00000_adj1 17 20 0x20000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000004400000000000000020000000000000102000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0xfffff 0x17ff 0x3ff 0x2492081c7186145103081000081001 0xa00c49038c283103084 0x4d13cd2c9207185 subcov_00000_adj1 0 0).isSome = true := by decide +kernel
private theorem no30_00000_adj1 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_00000_adj1.1 → j < pat_00000_adj1.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_00000_adj1.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_00000_adj1.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_00000_adj1
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_00000_adj1 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_00000_adj1
  simp only [subatlas_00000_adj1, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_0) ok30_00000_adj1_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_1) ok30_00000_adj1_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_2) ok30_00000_adj1_2
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_3) ok30_00000_adj1_3
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_4) ok30_00000_adj1_4
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_5) ok30_00000_adj1_5
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_6) ok30_00000_adj1_6
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_7) ok30_00000_adj1_7
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_8) ok30_00000_adj1_8
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_9) ok30_00000_adj1_9
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_10) ok30_00000_adj1_10
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_11) ok30_00000_adj1_11
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_12) ok30_00000_adj1_12
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_13) ok30_00000_adj1_13
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_14) ok30_00000_adj1_14
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_15) ok30_00000_adj1_15
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj1_16) ok30_00000_adj1_16

theorem init_00000_adj2 : buildInit pat_00000_adj2.1 pat_00000_adj2.2.1 pat_00000_adj2.2.2 = some (0x20000000000000002000000000000000100000000000000010000000000000000800000000000000480000000000000004000000000000000400000000000000020000000000000402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0xfffff, 0x47ff, 0x3ff, 0x2492081c7186145103081000081001, 0xa00000e49038c283103084, 0x4d13cd2c9207185) := rfl
def pat_00000_adj2_0 : AtlasEntry := (21, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,12),(12,20),(14,13)], [])
theorem init_00000_adj2_0 : buildInit pat_00000_adj2_0.1 pat_00000_adj2_0.2.1 pat_00000_adj2_0.2.2 = some (0x1000000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000002480000000000000404000000000001004400000000000000020000000000000502000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x1fffff, 0x77ff, 0x57ff, 0xc2492081c7186145103081000081001, 0xa38a00e49038c283103084, 0xd01400c4d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_0 : List Nat := [0x3c0aeb8b51d0a85838140a8b2676933b50b0702812d3d4185c8a47028135,0x35081a200fc2c2d0c1a860f4206a1034401f8584ac4bd2c5a962f4626a31,0x1b080e2006cae181b0c0f22071103e101b080e2006caac49e860d4307a10,0x339a19ceea4752239d418ea0f42a1e0e0568c883e181b0c0f22071103e10,0x753b489f270d9387c1c0a0ad227c9c364e1f070282aa82a3a150e0502a2c,0x98a8ed947c1c0a4b8ea76913e4e1b270f8381455a44f9386c9c3e0e0515c,0x32d1e968d43a12e60d4fc546e2a3b15198a8ed947c1c0a4bc546e2a3b151,0x5a9c8e854381409ea078a8e85438140a8a82f6417bb389f968dcb4765a3,0x6534b0fa2d1d0a8783816172c2d9617d20b6905f07028aeab574aa5e0e05,0x6291a648fb106d883d441d4783812e3ca8f65472a23e2a1b150fa286d143,0x814572c2d9617d20b6905f07028289e35391d0a8702813d24c4d5227c523,0x7b2a39511f150d8a87d14368a1b48a587d168e8543c1c0b0baad5d2a9783,0xc8e854381409e96626e913e691b348d7247d9836cc1ea60fa2c140970e54,0x8543c1c0b29a587d168e8543c1c0b0ba316d18be105b082f8381454181a9,0xe8543c1c0b0b50a7c2636131a318fa106d083a4b47838140971a587d168e,0x812e7462da317c20b6105b2a0c9507c1c0a0ba2d1d0a878381654581d168,0x702ca8323a2d1d0a878381616a34f94c6ca634e31f460da3064928f0702,0xe8543c1c0b2b50a7c6636331e318d18c7d0836841f2702812e745a3a150f,0x68e8543c1c0b2b51a7ce636731e718d38c7d18368c1b2702812e4591d168,0x15368a9e954bc14e4cb1d2276913d489ca44fd15368a9e954bc14a48b1d1,0x392c9a492742a1c0a04b9d2276913d489ca44fd]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_0 : (verifyStream 30 22 21 0x1000000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000002480000000000000404000000000001004400000000000000020000000000000502000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x1fffff 0x77ff 0x57ff 0xc2492081c7186145103081000081001 0xa38a00e49038c283103084 0xd01400c4d13cd2c9207185 cert30_00000_adj2_0 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_1 : AtlasEntry := (21, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,12),(12,20)], [(14,13)])
theorem init_00000_adj2_1 : buildInit pat_00000_adj2_1.1 pat_00000_adj2_1.2.1 pat_00000_adj2_1.2.2 = some (0x1000000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000480000000000000004000000000001004400000000000000020000000000000502000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x200000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffff, 0x57ff, 0x17ff, 0xc2492081c7186145103081000081001, 0xa00a00e49038c283103084, 0x1400c4d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_1 : List Nat := [0xe43c160d070292a8d8742a1c0a056585c8a464381409a9668d2a97028139,0x5c9136489b420f4c4f9107d2aeae90e261b130e43c160d07029ae261b130,0xf027c6945f082d8417100bd311e440f42c2e105b082e2017a623c881e858,0x7130d898721e0b068381492912f35269a93a889f0b0d85868d43e941c8a0,0x467a623d4419440f220731d0b0ae98e489b244da10750832841f4743c15d,0xf058341c0a69c89657132889f2b0d9587ad4356a1f4e0e4706d13e688cd4,0x751033e4151c9136489f420da10750832841f4743c15d1c14f8986c4c390,0x6405bac4d9626f8341c0ab3303751132889cd30fc486e243b1219890d620,0x60f068381457170d8b86c1e0d07028279a3229190e05026ae02db016e80b,0x888dcd4666a390b0683814d6888d4446e6a33351c858341c0a4b8b86c5c3,0x4766a3b4c1ad40f6a0741493898cc4c7c5c362e1b078341c0a2aa80d111a,0x282a54dda64f32269913e371b8c8ec6466323c941e46825c8859f9a8dcd,0xec782e269c594e2dc36130e8542c1a0e0554e2633131f170d8b86c1e0d07,0x39199c8df2479383c8972a8860d9906cf4e26a713d111b420ea106508358,0x331319218f8b86c5c36d41b078341c0a329d37e993dc89ae44f9dc6cee37,0xca70e8543c160d0702aae105b082f82c1a0e05150546452321c0a04d4e26,0x278913e089b044e8227c2136109e840da5414bc245a122da10789d8ac782,0xd881ac40ea207c1c0a04f9c117608bd045f8b36c59b4c89e47025a5b2395,0xc213d081b8a8297848b4245b420f13b158f0595837b9895920ad3227d903,0xd32273923cc91a250f830791c0a04b986872a4f1227c1136089d044f8426,0xf058341c0aab95278913e089b044e8227c2136109e840da8c16be2cdb166,0xd2a0a5e122d09165083c4ec562c1617082d8416a1e0b068381414551a150,0x22fcd9b66cdae44f22812d2d81ca93c489f044d82274113e109b084d4206,0xac582c241adcc4acb056b913ed81ecc0d66075303e0e05027ce08bb045e8,0xb4395278913e089b044e8227c2136109a840dc5414bc245a122ca10789d8,0x3e109b084d4206d46095f366d9b36b913dc91c648d1687c083c8e05025cc,0x745a38140e954b45c2ac96b0d0a8782c1a0e0555ca93c489f044d8227411,0x135189f85c36130e05027ae4f45a351d0a8702815d745a351d0a8702815d,0xc36130e05027cc833a419f978ecbc7f0b8583c1c0a04b943c602ad0157a3,0x5d168d4742a1c0a0575458745a351d0a87028159602ad0157a3135189f85,0xacbd626eb13d2b1a958f23e170986c381409f22037d168d4742a1c0a057,0x26a713f0b86c261c0a04f5d168e0503a552d170aba5ae3a2d1a8e8543814,0x86c261c0a04f990674833f2f1d978f6130b07838140972878c0d5a06af4e,0xf22e1f0d84c381409f28b8e8b46a3a150e0502bac0d5a06af4e26a713f0b,0x82da417520b2905d07029c9163a2d1a8e85438140aebde26ef13d2f1a978,0x78a1619117c90b6485f482da417520b2905d07029499619117c90b6485f4,0x82c6944d4a27e170d84c2a160e05027ce20db106f23e170d84c381409720,0x191f0b86c261c0a04b991f0b86c261c0a04b9]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_1 : (verifyStream 30 24 21 0x1000000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000480000000000000004000000000001004400000000000000020000000000000502000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x200000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffff 0x57ff 0x17ff 0xc2492081c7186145103081000081001 0xa00a00e49038c283103084 0x1400c4d13cd2c9207185 cert30_00000_adj2_1 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_2 : AtlasEntry := (21, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,13),(13,20),(14,12)], [(10,12)])
theorem init_00000_adj2_2 : buildInit pat_00000_adj2_2.1 pat_00000_adj2_2.2.1 pat_00000_adj2_2.2.2 = some (0x2000000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000001480000000000010044000000000000040400000000000000020000000000000602000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x400000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffff, 0x77ff, 0x67ff, 0xd2492081c7186145103081000081001, 0xa28e00e49038c283103084, 0xc50000d4d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_2 : List Nat := [0x3c0aea8b51d0a85838140a8b2676933b70b0702812d3d4185c8a47028131,0x35081a200fc2c2d0c1a860f4206a1034401f8584a44bd245a922f4226a11,0x1b080e2006cae181b0c0f22071103e101b080e2006caa449e860d4307a10,0x339a19ceea4756239d418ea0f42a1a0e0568c883e181b0c0f22071103e10,0x753b489f250d928741c0a0ad227c94364a1d070282aa82a3a150e0502a2c,0x98a8ed94741c0a4b8ea76913e4a1b250e8381455a44f9286c943a0e0515c,0x32f1e978dc3e12e60d4fc546e2a3b15198a8ed94741c0a4bc546e2a3b151,0x5a9c8f85c381409ea078a8e85438140a8a82f6417bb289f978dcbc765e3,0x653490fa2d1d0a868381617242d9217d20b6905d07028aeab574aa5a0e05,0x62b1a658fb106d883d441d4783812e3ca8f65472a23e2a1b150fa286d143,0x81457242d9217d20b6905d07028289e35391f0b8702813d2ac4d2227c563,0x7b2a39511f150d8a87d14368a1b48a487d168e854341c0b0baad5d2a9683,0xc8f85c381409e9d626b113e6b1b358d72c7d9836cc1ea60fa2c140970e54,0x854341c0b29a487d168e854341c0b0ba316d18be305b182e8381454181a9,0xe854341c0b0b50a7c2236111a308fa106d083a4b47838140971a487d168e,0x812e7462da317c60b6305b2a0c950741c0a0ba2d1d0a868381654581d168,0x702ca8323a2d1d0a868381616a34f9446ca234e11f460da3064928f0702,0xe854341c0b2b50a7c6236311e308d1847d0836841f2702812e745a3a150d,0x68e854341c0b2b51a7ce236711e708d3847d18368c1b2702812e4591d168,0x15368a9e954b414e4cb1d6276b13d589cac4fd15368a9e954b414a48b1d1,0x392c9a4927c2e1c0a04b9d6276b13d589cac4fd]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_2 : (verifyStream 30 22 21 0x2000000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000001480000000000010044000000000000040400000000000000020000000000000602000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x400000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffff 0x77ff 0x67ff 0xd2492081c7186145103081000081001 0xa28e00e49038c283103084 0xc50000d4d13cd2c9207185 cert30_00000_adj2_2 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_3 : AtlasEntry := (21, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,13),(13,20)], [(10,12),(14,12)])
theorem init_00000_adj2_3 : buildInit pat_00000_adj2_3.1 pat_00000_adj2_3.2.1 pat_00000_adj2_3.2.2 = some (0x2000000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000480000000000010044000000000000000400000000000000020000000000000602000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x100000000000000000000000000000004400000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffff, 0x67ff, 0x27ff, 0xd2492081c7186145103081000081001, 0xa28000e49038c283103084, 0x50000d4d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_3 : List Nat := [0xe43c1a09070292a8d8742a1c0a056585c8a46438140989660d2a97028139,0x5cb136589b420f4c4f9107d2aeae90e221b110e43c1a0907029ae221b110,0xf027c6945f082d8417100bd311e440f42c2e105b082e2017a623c881e858,0x7110d888721e0d048381492912f35269a93a989f0b0d85868d43e941c8a0,0x467a623d4c19440f220731d0b0ae98e589b2c4da10750832841f4743c15d,0xf068241c0a69c89653132a89f2b0d9587ad4356a1f4e0e4706d13e688cd4,0x751033e4151cb136589f420da10750832841f4743c15d1414f8886c44390,0x6405bac4d9626f8341c0ab3303753132989cd30fc486e243b1219890d620,0xe09068381457150d8a87c120d0702827983229190e050262e02db016e80b,0x888dcd4666a390f0483814d6888d4446e6a33351c878241c0a4b8a86c543,0x4766a3b4c1ad40f6a07c1493898cc4c7c54362a1f048341c0a2aa80d111a,0x282a54dda64f36269b1371b1d8d8cc6c7c6a3c941e46825c9859f9a8dcd,0xec782e2694594a2dc36130e8543c120e0554e2633131f150d8a87c120d07,0xcb1f3a8d9d479383c8972a8860d9906cf4a26a513d111b460ea306518358,0x331319218f8a86c5436d41f048341c0a329d37e993dd89aec4dcec667637,0xca70e8543c1a090702aae305b182f834120e05150546452321c0a04c4e26,0x278913e089d044c8227c6136309e8c0da5c14bc245a122da30789d8ac782,0xd881ac40ea207c1c0a04f9c117a08b9045f8b36c59b4d89e47025a5b2395,0xc613d181b8b8297848b4245b460f13b158f0595837b9895920ad3627d903,0xd36273963ccb1a250f830791c0a04b986872a4f1227c113a0899044f8c26,0xf068241c0aab95278913e089d044c8227c6136309e8c0da8416be2cdb166,0xd2e0a5e122d09165183c4ec562c1617182d8c16a1e0d048381414551a150,0x22fcd9b66cdaec4f22812d2d81ca93c489f044e82264113e309b184d4606,0xac582c241adcc4acb056bb13ed81ecc0d66075303e0e05027ce08bd045c8,0xb4395278913e089d044c8227c6136309a8c0dc5c14bc245a122ca30789d8,0x3e309b184d4606d42095f366d9b36bb13dcb1c658d1687c083c8e05025cc,0x745a38140e954bc5c2ac96b0d0a87834120e0555ca93c489f044e8226411,0x135089e85432110e05027ae4f45a351d0a8702815d745a351d0a8702815d,0x432110e05027cc833a419f978ecbc7d0a8583c1c0a04b943c602ad0157a1,0x5d168d4742a1c0a0575458745a351d0a87028159602ad0157a1135089e85,0xacbd226e913d291a948f23a1508864381409f22037d168d4742a1c0a057,0x26a513d0a864221c0a04f5d168e0503a552f170aba5ae3a2d1a8e8543814,0x864221c0a04f990674833f2f1d978f2110b07838140972878c0d5a06af4a,0xf22a1d0c844381409f28b8e8b46a3a150e0502bac0d5a06af4a26a513d0a,0x82da417520b2905f07029c9163a2d1a8e85438140aebda26ed13d2d1a968,0x78a161b117cb0b6585f482da417520b2905f0702949961b117cb0b6585f4,0x82c69c4d4e26e1d0a86422160e05027ce20db106f23a150c844381409720,0x191d0a864221c0a04b991d0a864221c0a04b9]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_3 : (verifyStream 30 24 21 0x2000000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000000480000000000010044000000000000000400000000000000020000000000000602000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x100000000000000000000000000000004400000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffff 0x67ff 0x27ff 0xd2492081c7186145103081000081001 0xa28000e49038c283103084 0x50000d4d13cd2c9207185 cert30_00000_adj2_3 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_4 : AtlasEntry := (21, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,20),(14,12)], [(10,12),(10,13)])
theorem init_00000_adj2_4 : buildInit pat_00000_adj2_4.1 pat_00000_adj2_4.2.1 pat_00000_adj2_4.2.2 = some (0x400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000001480000000000000004000000000000040400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4000000000000000400000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffff, 0x57ff, 0x47ff, 0xa2492081c7186145103081000081001, 0xa00e00e49038c283103084, 0xc0000144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_4 : List Nat := [0x1a0e051582234111c878341c0a0b0b31c8a470281352cd185c8a47028131,0xe261b130f82c1a0e0534e2633131f130d8987c160d070292c111a088e43c,0xa718f6a06b503a0e0524e2a33151e088d044721e0d07028a7a01c4c66263,0x8e43c1a0e0505d18b68c59462f8887b50370d84c341c0a9331666263ce31,0x61a0e054998f37131e718d38c7b7035b81d0702927a21c54662a3c111a08,0x3e5120e2a33151e088d044721e0d07028a68c5d462ca317c443db81b86c2,0x8ec4c66263e0b068381495a64d3227e3237191d8c8cc6479283a4e468381,0x1593cd131c8a470281357462da317518b28c5b86c261e0d0702a4f131b89,0xba038b86c5c390b078341c0a2b8b86c5c390b078341c0a0aa3a150d07028,0x9103d0b0b8616c30b8885e988f2207a1617244d9226d0c3d313e441f4aba,0xc549a2a4ea227c2c36161a150fa5072283c0971a517c30b6185c442f4c47,0x2288a7c9136489b430ea18650c3d0e0575c5c362e1c8583c1a0e0504a04b,0x6561e950d4a87d38391c1b44b9a2335119e988f51065103c881cc742c2ba,0xea18650c3d0e05743053e2e1b170e42c1e0d07028a702594c4ca227cac3,0xca22734c3f121b890ec4866243d881d440cb92505114f9226c913e861b43,0xa4a098e452381409ab81b6c0dba06d9036eb036581b60d0702a4cc0dd444,0x48b5245b420f13b158f0594e1d0a8782c1a0e0545c20b6105f058341c0a6,0x8a369913c8e04f4f6462a4f9227c1136089d044f8426c213d081b4a8297a,0x26f6b02b9815a644fb207b1035881d440f838140973822ec117a08bf146d,0x244f8226c113a089f084d8427a103715052f4916a48b6841e2762b1e0b2b,0xd081b5118172c935c89a644f464734238921ec40d620781409730d0c549f,0x5981d0702829a8342a1e0b0683815162a4f9227c1136089d044f8426c213,0xc21789d8ac582c28839da28ee487b3035981d07028a8839da28ee487b303,0xdae489f044d82274113e109b084dc20661035081b6a8297a48b5245b842c,0x606b303b8e04b934062a4f9227c1136089d044f8426c21370819840d4206,0x768a3ae119708ee487b3035981d070284ac95964af4e46ce4373219990f6,0x8b46a3a150e0502baa2f45a351d0a870281593d61a150f058341c0a8a20e,0x2a58c055a02af4626a313f0b86c261c0a04b5444be8b46a3a150e0502bae,0x2af4626a313f0b86c261c0a04b990674833f2e1d970fe170b078381409f,0xd1a8e85438140aeba2d1a8e85438140aeaab0e8b46a3a150e0502b2c055a,0x745a351d0a870281597ac4dd627a56352b1e47c2e130d8702812e4446fa2,0x54b181ab40d5e9c4d4e27e170d84c3814096a8bd168d4742a1c0a0574f5c,0xd5e9c4d4e27e170d84c3814097320ce9067e5c3b2e1ec26160f0702813e,0xc4dde27a5e352f1e45c3e1b098702812e5571d168d4742a1c0a057581ab4,0xb1c49b624df148d8a4791f0b86c261c0a04f922c745a351d0a8702815d7b,0x3b0d19868e838142412152c7326d9937c5236291e47c2e1b098702813e4c,0xe05025cc163c4c6e263b1319898f42a1a0e05292527e689b344fc346e1a,0xc8f85c36130e05025cc8f85c3613]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_4 : (verifyStream 30 24 21 0x400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000001480000000000000004000000000000040400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4000000000000000400000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffff 0x57ff 0x47ff 0xa2492081c7186145103081000081001 0xa00e00e49038c283103084 0xc0000144d13cd2c9207185 cert30_00000_adj2_4 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_5 : AtlasEntry := (21, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,20),(14,13)], [(10,12),(10,13),(14,12)])
theorem init_00000_adj2_5 : buildInit pat_00000_adj2_5.1 pat_00000_adj2_5.2.1 pat_00000_adj2_5.2.2 = some (0x400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000002480000000000000404000000000000000400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x100000000000000004000000000000004400000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffff, 0x67ff, 0x47ff, 0xa2492081c7186145103081000081001, 0xa38000e49038c283103084, 0xd0000144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_5 : List Nat := [0x1a0e051582234111c878341c0a0b0b31c8a470281312cc185c8a47028135,0xe221b110f834120e0534e2633131f110d8887c1a09070292c111a088e43c,0xa718f6a06b503e0e0524e2a33151e088d044721e0d07028a7a01c4c66263,0x8e43c1a0e0505d08b68459422f8987b50370d84c3c1c0a9311666263ce31,0x61e0e054988f37131e718d38c7b7035b81f0702927a21c54662a3c111a08,0x3e5120e2a33151e088d044721e0d07028a6845d422ca117c4c3db81b86c2,0x8ec4c66263e0d048381495a64d3627e36371b1d8d8cc6c79283a4e468381,0x1593cc131c8a470281317422da117508b2845b86c261e0d0702a4f131b89,0xba038a86c54390f048341c0a2b8a86c54390f048341c0a0aa3a150d07028,0x9103d0b0b8616c30b8885e988f2207a16172c4d9626d0c3d313e441f4aba,0xc549a2a4ea627c2c36161a150fa5072283c0971a517c30b6185c442f4c47,0x2388a7cb136589b430ea18650c3d0e0575c54362a1c878241a0e0504a04b,0x6561e950d4a87d38391c1b44b9a2335119e988f53065103c881cc742c2ba,0xea18650c3d0e05741053e2a1b150e43c120d07028a702594c4ca227cac3,0xca62734c3f121b890ec4866243d881d440cb92507114f9626cb13e861b43,0xa4a098e4523814098b81b6c0dba06d9036eb036581be090702a4cc0dd4c4,0x48b5245b460f13b158f0594e1d0a87834120e0545c60b6305f068241c0a6,0x8a369b13c8e04f4f6462a4f9227c113a0899044f8c26c613d181b4b8297a,0x26f6b02b9815a6c4fb207b1035881d440f838140973822f4117208bf146d,0x244f822741132089f184d8c27a303717052f4916a48b68c1e2762b1e0b2b,0xd181b5118172c935d89a6c4f46c734638921ec40d620781409730d0c549f,0x5981f0702829a8342a1e0d0483815162a4f9227c113a0899044f8c26c613,0xc61789d8ac582c29839da28ee587b3035981f07028a9839da28ee587b303,0xdae489f044e82264113e309b184dc60663035181b6b8297a48b5245b8c2c,0x606b303b8e04b934062a4f9227c113a0899044f8c26c613718198c0d4606,0x768a3ae119708ee587b3035981f070284ac95964af4ec6ce4373219990f6,0x8b46a3a150e0502bae2f45a351d0a870281593d61a150f068241c0a8a60e,0x2a58c055a02af4226a113d0a864221c0a04b5c44be8b46a3a150e0502bae,0x2af4226a113d0a864221c0a04b990674833f2e1d970fa150b078381409f,0xd1a8e85438140aeba2d1a8e85438140aeaab0e8b46a3a150e0502b2c055a,0x745a351d0a870281597a44dd227a5235291e4742a110c8702812e4446fa2,0x54b181ab40d5e944d4a27a150c8443814096b8bd168d4742a1c0a0574f5c,0xd5e944d4a27a150c8443814097320ce9067e5c3b2e1e422160f0702813e,0x44dda27a5a352d1e4543a19088702812e5571d168d4742a1c0a057581ab4,0xb1c49b624df158d8ac791d0a864221c0a04f922c745a351d0a8702815d7b,0x390d18868f838142412152c7326d9937c56362b1e4742a19088702813e4c,0xe05025cc16344c6a26391318898f42a1e0e05292727e689b344f4346a1a,0xc8e85432110e05025cc8e8543211]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_5 : (verifyStream 30 24 21 0x400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000002480000000000000404000000000000000400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x100000000000000004000000000000004400000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1fffff 0x67ff 0x47ff 0xa2492081c7186145103081000081001 0xa38000e49038c283103084 0xd0000144d13cd2c9207185 cert30_00000_adj2_5 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_6 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,20),(14,21),(12,11)], [(10,12),(10,13),(14,12),(14,13)])
theorem init_00000_adj2_6 : buildInit pat_00000_adj2_6.1 pat_00000_adj2_6.2.1 pat_00000_adj2_6.2.2 = some (0x40000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000200480000000000000004000000000000008400000000000001020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x300000000000000044000000000000004400000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x5fff, 0x47ff, 0x38a2492081c7186145103081000081001, 0xa00b30e49038c283103084, 0x150000144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_6 : List Nat := [0x4341c0a057561d0a86838140aeb0b31c8a4643814098b0a85c8d0702812d,0xc3d2c1d260f9106c883a441a0b068d2a9742a1e0d0702813d34f129b0e85,0x60299014f9286c943e0a938986c4c3d2c1d260f9106c883a441a2b8986c4,0x3457130d8987ad83a4c1f220d910748834164d1664bce25e512f04a68253,0x5e0b4d05a6c0d32069f2d0d9687c1527130d8987ad83a4c1f220d9107488,0x702816d2880ec3a150f06838140b6b2b31c8a464381409aacc979c4bda2,0x57e261b130f4886a443a4c1f220d91074883425501a2035101d8742a1e0d,0x5168543c1a0e05027a81e38986c4c3d221a910e9307c8836441d220d09c0,0x5248a7a1135089e288f42a1e0b0702dae389b1c4f4146a0a39051e2742a1,0x4f1a150f068381409eb1067b0335819e088f8886c4432881e440fa2a190a,0x9a7a1135089e688f42a1e0b0702dae789b3c4f4346a1a390d1e2742a1514,0xa150f068381409eb10e7b0735839e188f8886c4432981e4c0da2a190a524,0x4497c4436221e27a2d1c8e86429cd053a829f224e9127e2e2742a1515121,0x1b110f92c9c4f45a39190a73444ea227e221b110fa2d1c8c85256486892d,0x103c8a124017c4436221e27a2d1c8c8535c4436221f45a39190a4b090e22,0x6b290e221b110fa2d1c8c852594334a19c80cd144782239411f050e3087a,0x39059a688f04476823e1a1d610f4a0791424806f8886c443ccf45a39190a,0xbd105a882f8886c443e8b4723214e41c1c4436221f45a39190a4b296694b,0x51e448d2247c1a0e05c9890bd105a882f8886c443e8b4723214e45c1890,0x1a0a35]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_6 : (verifyStream 30 20 22 0x40000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000000800000000000200480000000000000004000000000000008400000000000001020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x300000000000000044000000000000004400000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x5fff 0x47ff 0x38a2492081c7186145103081000081001 0xa00b30e49038c283103084 0x150000144d13cd2c9207185 cert30_00000_adj2_6 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_7 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,20),(14,21),(12,22),(12,15)], [(10,12),(10,13),(14,12),(14,13),(12,11)])
theorem init_00000_adj2_7 : buildInit pat_00000_adj2_7.1 pat_00000_adj2_7.2.1 pat_00000_adj2_7.2.2 = some (0x100000000000000040000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000010800000000000200480000000000000004000000000004080400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x300000000000000044000000000000004c00000000000000100000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0xd7ff, 0x57ff, 0xc38a2492081c7186145103081000081001, 0x30a01600e49038c283103084, 0x1500f0144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_7 : List Nat := [0x7028294d8742a1a0e0502b2b9e25361d0a86838140aca639148c87028135,0x4381409aa98a64c53e2a1b150dc32160e05154c532629f150d8a86e190b0,0xa2056c0b32059e888d444761d0a86838140b92444e222792cc5a251c8a46,0x9186c8c354e2582a2d231a918c4321e0d0702812d5d61a552e468381409e,0x1d4702c49829d464da226a8c39461f230d9187d190b052591ab48d5e312f,0x502ba94d8742a1a0e0502b25265c932f4316a18bc445e842d4216880b284,0x5c5812b4095c88ac4457a22baa25f2592da5ae34446a223f0d8742a1a0e0,0x2f1117e88bca20731c8a464381409b31107a2535129ea24f4a26a513a090,0x684aa030a85908878341c0a04b4b346888d4447e1b0e854341c0a057522,0x62a1d660e91064883e441a1380afa5c352e1f150d8a875983a4419220f91,0x833d819ac0cf0447c54362a1d220c9107910390e050922c6970d4b87c543,0xe78623e2a1b150e91064883c981b4642849962c261908878341c0a04b5a,0xb09864221e0d0702812e6c1cd6]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_7 : (verifyStream 30 16 23 0x100000000000000040000000000000000400000000000000020000000000000002000000000000000100000000000000010000000000000010800000000000200480000000000000004000000000004080400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x300000000000000044000000000000004c00000000000000100000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0xd7ff 0x57ff 0xc38a2492081c7186145103081000081001 0x30a01600e49038c283103084 0x1500f0144d13cd2c9207185 cert30_00000_adj2_7 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_8 : AtlasEntry := (24, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,20),(14,21),(12,22),(12,23),(13,11)], [(10,12),(10,13),(14,12),(14,13),(12,11),(12,15)])
theorem init_00000_adj2_8 : buildInit pat_00000_adj2_8.1 pat_00000_adj2_8.2.1 pat_00000_adj2_8.2.2 = some (0x100000000000000010000000000000004000000000000000040000000000000002000000000000000200000000000000010000000000000001000000000000000080000000000020048000000000000008400000000000c000400000000000002020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x100000000000000030000000000000004400000000000000cc00000000000000100000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffff, 0x7fff, 0x57ff, 0x30c38a2492081c7186145103081000081001, 0xa2d634e49038c283103084, 0x150170144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_8 : List Nat := [0x61c8782c1a0907029ae261b130e43c160d04838149616639148c87028135,0x8e44f9c4c36261e8643c160d0483814d38742a1e0d048381515121c4c362,0x20e0545c4c36261c8782c1a09070292d225f198d8cc792834941d27a2d12,0x7029af225f398d9cc7938349c1d25a35128e44f944c386c261d0a878341,0x1e170d84c3a150f068241c0a938986c4c350c8782c1a09]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_8 : (verifyStream 30 11 24 0x100000000000000010000000000000004000000000000000040000000000000002000000000000000200000000000000010000000000000001000000000000000080000000000020048000000000000008400000000000c000400000000000002020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x100000000000000030000000000000004400000000000000cc00000000000000100000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xffffff 0x7fff 0x57ff 0x30c38a2492081c7186145103081000081001 0xa2d634e49038c283103084 0x150170144d13cd2c9207185 cert30_00000_adj2_8 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_9 : AtlasEntry := (25, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,20),(14,21),(12,22),(12,23),(13,24),(13,15)], [(10,12),(10,13),(14,12),(14,13),(12,11),(12,15),(13,11)])
theorem init_00000_adj2_9 : buildInit pat_00000_adj2_9.1 pat_00000_adj2_9.2.1 pat_00000_adj2_9.2.2 = some (0x2000000000000000100000000000000010000000000000004000000000000000040000000000000002000000000000000200000000000000010000000000000001000000000000002080000000000020048000000000010080400000000000c000400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x100000000000000030000000000000004c00000000000000cc00000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1ffffff, 0xf7ff, 0x77ff, 0xd30c38a2492081c7186145103081000081001, 0x34a61600e49038c283103084, 0x153d70144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_9 : List Nat := [0x48381555501c5c362e1c8583c1a0907028ae2e1b170e42c1e0d04838141,0xc792834941d27a2d128e44b9c5c362e1e8642c1e0d0483814538742a160d,0x44386c261d0a85834120e0555c5c362e1c8583c1a09070282d025f1b8d8d,0x86c5c350c8583c1a0907028af025f3b8d9dc7938349c1d25a35128e44b95,0x1e170d84c3a150b068241c0ab38b]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_9 : (verifyStream 30 10 25 0x2000000000000000100000000000000010000000000000004000000000000000040000000000000002000000000000000200000000000000010000000000000001000000000000002080000000000020048000000000010080400000000000c000400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x100000000000000030000000000000004c00000000000000cc00000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1ffffff 0xf7ff 0x77ff 0xd30c38a2492081c7186145103081000081001 0x34a61600e49038c283103084 0x153d70144d13cd2c9207185 cert30_00000_adj2_9 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_10 : AtlasEntry := (26, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,20),(14,21),(12,22),(12,23),(13,24),(13,25),(20,18)], [(10,12),(10,13),(14,12),(14,13),(12,11),(12,15),(13,11),(13,15)])
theorem init_00000_adj2_10 : buildInit pat_00000_adj2_10.1 pat_00000_adj2_10.2.1 pat_00000_adj2_10.2.2 = some (0x20000000000000002000000000000000100000000000000010000000000000004000000000000004040000000000000002000000000000100200000000000000010000000000000001000000000000000080000000000020048000000000030000400000000000c000400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x30000000000000003000000000000000cc00000000000000cc00000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x1477ff, 0x77ff, 0x34d30c38a2492081c7186145103081000081001, 0x1201400000a61600e49038c283103084, 0x156570144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_10 : List Nat := [0x27a7b438296c14ba0a59052f8c26c613acf05a4b4868543c160d04838151,0x4898e91075103ca81f05834120e050980b7405bf12ad895744ab2255e470,0x8a3c621cd10c8087c60350b71e80e0a5b052e8296414be309b184eb3c169,0x1c0a0a4a466283d101a880d33c160d048381564d018193e451b228e91464,0xa6a0906231d118c88c7ca43f501ba80e5407a1a0bb3a226d113e0b06824,0x21d260e634140972a40fa998f05834120e051514c614cf4321e0b068241c,0xc1a0907028c82a30a67a190f05834120e0535c99b64cdd266c93375493f1,0x1f140d8a072403767898dc4c759e0b068241c0aab2836941bc2d9e8a8f82,0x4141318573d0c8782c1a0907029a8a438166c0b3d061f030d818740c3206,0xd7266d9337499b24cdd524ec487488398d07025cab03ea663c160d048381,0x702aaca0da506f0b67a2a3e0b068241c0a122a8c2b9e8643c160d0483814,0xb02cf4387c1c360e1d070c8387c5036281cb00dd9e2e37171d6782c1a090,0xd04838155604ad0257a190f05834120e0534f6848782c1a09070292e059,0x822f4117208be0cad0656c99368d47227c5a638996c4cb6009d004f43c16,0x296414be4b2713c1697092d8497424b2125b240d339160d0702812e7045d,0xc280d7898639d11e488ea287c8836441d280e1406b2c2c2ad0e0a5b052e8,0x4479223a8a1f220d91074a038501ac930c73a23c911d450f9106c883a501,0x91074a038501ad130c73a23c911d450f9106c883a501c280d799582618e7,0x25ce261698e0a5b052e8296414be4b2713c1692618e74479223a8a1f220d,0xe49d924e8e0741c0a04b9d4c7125d892f4497224be324ec9274703a0e050,0x3a441d0702812e4131c4876243c8782c1a0907029ce24bb125e892e4497c,0x36489be439b21ce90e74983a0e05025c8a619137489b244df21cd90e7487,0x82c1a0907029ce435b21ae90d6486be1a1b0d0da351c8e04f9c4c3226e91,0x487]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_10 : (verifyStream 30 16 26 0x20000000000000002000000000000000100000000000000010000000000000004000000000000004040000000000000002000000000000100200000000000000010000000000000001000000000000000080000000000020048000000000030000400000000000c000400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x30000000000000003000000000000000cc00000000000000cc00000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x1477ff 0x77ff 0x34d30c38a2492081c7186145103081000081001 0x1201400000a61600e49038c283103084 0x156570144d13cd2c9207185 cert30_00000_adj2_10 0 0).isSome = true := by decide +kernel
def pat_00000_adj2_11 : AtlasEntry := (26, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,14),(10,20),(14,21),(12,22),(12,23),(13,24),(13,25)], [(10,12),(10,13),(14,12),(14,13),(12,11),(12,15),(13,11),(13,15),(20,18)])
theorem init_00000_adj2_11 : buildInit pat_00000_adj2_11.1 pat_00000_adj2_11.2.1 pat_00000_adj2_11.2.2 = some (0x20000000000000002000000000000000100000000000000010000000000000004000000000000000040000000000000002000000000000000200000000000000010000000000000001000000000000000080000000000020048000000000030000400000000000c000400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x40000000000000000000000000000001000000000000000000000000000000000000000000000000030000000000000003000000000000000cc00000000000000cc00000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x77ff, 0x77ff, 0x34d30c38a2492081c7186145103081000081001, 0xa61600e49038c283103084, 0x156570144d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_adj2_11 : List Nat := [0xed0e0a5b052e8296414be309b184eb2c1692d3135068543c160d04838151,0x3a441d4c0f2e07c160d04838142602dd016fc4eb6275d13ac89d791409e9,0x188734432021b180d42dc7a038296c14ba0a59052f8c26c613acb05a5226,0x82969199a0f4406a2035cf05834120e05592406064f9146c8a3a4519228f,0x826189c744e32271b390edc066e039701e8682ece889b444f82c1a090702,0x983b8d05025ca903ea6e3c160d048381454521853350c8782c1a09070292,0x241c0a320a8c299a8643c160d04838149726ed937749bb24ddd724fcc874,0x36681c900dd962633131de782c1a090702aada0dad06f0be6a2a3e0b068,0x48615cd4321e0b068241c0a4a298a079903cd4187c0c36061d030c8187cd,0xbb64ddd26ec93775c93b321d220ee341c0972ac0fa9b8f05834120e05050,0xab6836b41bc2f9a8a8f82c1a090702848aa30ae6a190f05834120e0525c9,0x350e1f070d838741c320e1f340d9a072c037658b8cc5c779e0b068241c0a,0x20e0555812b4095a8643c160d048381493da121e0b068241c0a6a81e640f,0xd045c822f836b41b5b264fa251c89f1690e2e5b172f8026401350f058341,0x52f92c9c4b05a5c24b6125d092c8496cb035ce458341c0a04b9c117608b,0x35e2e18e54479223a9a1f260d93074a038501acb0b0ab438296c14ba0a59,0x488ea687c98364c1d280e1406b25c31ca88f24475343e4c1b260e94070a0,0xd280e1406b45c31ca88f24475343e4c1b260e94070a035e6560b8639511e,0x8905a438296c14ba0a59052f92c9c4b05a4b8639511e488ea687c98364c1,0x6c93a281d0702812e7521c497624bd125c892f8493b649d140e838140973,0x741c0a04b90487321d990f21e0b068241c0a53892ec497a24b9125f2927,0x2ee90664833e419d260e838140972290645dd22ec917748332419f20ce91,0x68241c0a539056c82ba415920af8286c143e894722813e7120c8bba45d92,0x29a82634aa5d0a8643c160d048381492d21a150f05834120e054521e0b0,0xae0a5b052e8296414ba225f102d8817440bc049e85d9a150c8782c1a0907,0x14ba0a59052e8897c40b6205d102d0127a1764531a150c8782c1a0907029,0x907029a5a6342a190f05834120e05250486854321e0b068241c0a738296c,0x35c14b60a5d052c8297444be605b302e98178093d0b934ba150c8782c1a0,0xcf42e4a205e878d43c7e1e0b068241c0ab22e08a6342a190f05834120e05,0x48381496854321e0b068241c0a724457c14b60a5d052c829791334899c44,0xb302e98168093d0b914ba150c8782c1a0907029a5a62290d0a8643c160d0,0x241c0ab20e0826342a190f05834120e0535c14b60a5d052c8297444be605,0x24457c14b60a5d052c829791334899c44cf42e4aa05e858d42c761e0b068,0x321e0b068241c0a71698d0a8643c160d048381496854321e0b068241c0a7,0x1a150c8782c1a0907029cd0a8643c160d0483814e4131a552e854]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_adj2_11 : (verifyStream 30 17 26 0x20000000000000002000000000000000100000000000000010000000000000004000000000000000040000000000000002000000000000000200000000000000010000000000000001000000000000000080000000000020048000000000030000400000000000c000400000000000000020000000000010402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x40000000000000000000000000000001000000000000000000000000000000000000000000000000030000000000000003000000000000000cc00000000000000cc00000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x77ff 0x77ff 0x34d30c38a2492081c7186145103081000081001 0xa61600e49038c283103084 0x156570144d13cd2c9207185 cert30_00000_adj2_11 0 0).isSome = true := by decide +kernel
def subatlas_00000_adj2 : List AtlasEntry := [pat_00000_adj2_0, pat_00000_adj2_1, pat_00000_adj2_2, pat_00000_adj2_3, pat_00000_adj2_4, pat_00000_adj2_5, pat_00000_adj2_6, pat_00000_adj2_7, pat_00000_adj2_8, pat_00000_adj2_9, pat_00000_adj2_10, pat_00000_adj2_11]
set_option maxRecDepth 200000 in
def subcov_00000_adj2 : List Nat := [0x20400751349140f38d30b289207185103081000cd386172291c0a04c4c28,0x61440c20400b30e185c8a4702813534a144d24503ce34c2ca2481c61440c,0x2812951349140f38d30b289207185103081003d44d24503ce34c2ca2481c,0xe30a20610200b9a70a2692281e71a61651240e30a2061020099870d2a970,0xce34c2ca2481c61440c20401b2cc1a552e050272a2692281e71a61651240,0xa48a079c69859449038c2881840803e7982639148c870281315544d24503,0x5544d24503ce34c2ca2481c61440c2040232cd131c8a4643814098acaa89,0xbacaa89a48a079c69859449038c2881840804e79a2639148c870281355d6,0x85d65544d24503ce34c2ca2481c61440c20402b494131c8a464381409ab0,0x6585d65544d24503ce34c2ca2481c61440c20402f65]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_00000_adj2 : (verifyCover subatlas_00000_adj2 18 20 0x20000000000000002000000000000000100000000000000010000000000000000800000000000000480000000000000004000000000000000400000000000000020000000000000402000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0xfffff 0x47ff 0x3ff 0x2492081c7186145103081000081001 0xa00000e49038c283103084 0x4d13cd2c9207185 subcov_00000_adj2 0 0).isSome = true := by decide +kernel
private theorem no30_00000_adj2 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_00000_adj2.1 → j < pat_00000_adj2.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_00000_adj2.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_00000_adj2.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_00000_adj2
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_00000_adj2 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_00000_adj2
  simp only [subatlas_00000_adj2, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_0) ok30_00000_adj2_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_1) ok30_00000_adj2_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_2) ok30_00000_adj2_2
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_3) ok30_00000_adj2_3
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_4) ok30_00000_adj2_4
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_5) ok30_00000_adj2_5
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_6) ok30_00000_adj2_6
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_7) ok30_00000_adj2_7
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_8) ok30_00000_adj2_8
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_9) ok30_00000_adj2_9
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_10) ok30_00000_adj2_10
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00000_adj2_11) ok30_00000_adj2_11

theorem init_00000_indep : buildInit pat_00000_indep.1 pat_00000_indep.2.1 pat_00000_indep.2.2 = some (0x20000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x3fc00000000000003fc0000000000000cfc0000000000000cfc0000000000000f3c0000000000000f3c0000000000000fcc0000000000000fcc0000000000000ff00000000000000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xfffff, 0x3ff, 0x3ff, 0x2492081c7186145103081000081001, 0x49038c283103084, 0x4d13cd2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00000_indep : List Nat := [0x6a251456101c160d04827a60d04827ae0b06824139306824139168b45229,0x334469a23cdc1a6e0e62d1e8d44c946066533d168d44a282ca231289e8b4,0x1a698f37069b8398b47a3513259819aa34d51e6e0d37073168f46a264ab0,0x6a251457158b8542b8742a16266b8d35c79b834dc1cc5a3d1a8992ec0cd3,0xe63d168d45295606208d104799834cc1cc7a2d1a8a528c0d2031289e8b4,0xf45a3514a5d8188634431e660d330731e8b46a294b303114688a3ccc1a66,0xd370731e8b46a294a303680e2e150be170e8542c4c471a238f3306998398,0x1cc7a2d1a8a52cc0cc51a628f37069b8398f45a3514a558198234c11e6e0,0x2f85c3a150b1331c698e3cdc1a6e0e63d168d45297606618d30c79b834dc,0x25181994cf45a35128a0b088c4a27a2d1a894515940745a35128a118b854,0x62a8d154798834c41cc5a35128992ac0c511a288f3106988398b46a2513,0xe34571e620d31073168d44a264bb0314c68a63cc41a620e62d1a8944c966,0xd330731e8b44a294a323480c4a27a2d1a894515c562e150b61d0a85898a,0xc1cc7a2d128a52cc8c451a228f3306998398f45a2514a559188234411e66,0x42f85c3a150b3311c688e3ccc1a660e63d168945297646218d10c799834c,0x1a6e0e63d168945295646608d30479b834dc1cc7a2d128a528c8da038b85,0x8398f45a2514a5d9198634c31e6e0d370731e8b44a294b323314698a3cdc,0xae8b46a251416901d168d44a28462e150be170e8542cccc71a638f37069b,0xd1a8992ad0cd11a688f37069b83b8b47a3513251a1b4462513d168d44a28,0x264bb4334c69a63cdc1a6e0ee2d1e8d44c966866a8d35479b834dc1dc5a3,0x2c4a27a2d1a8945194522e150ae1d0a85a99ae34d71e6e0d37077168f46a,0x34479a834d41dc5a251a89928d0d2233299e8b46a251456d01d168d44a28,0xe6a0d35077168946a264b34335469aa3cd41a6a0ee2d128d44c95686688d,0x8ca29170a8530e8542d4cd71a6b8f35069a83b8b44a351325da19a634d31,0xd104799834cc1dc7a2d1a8a528c0d223088e8b46a2514166533d168d44a2,0x1e660d330771e8b46a294b303114688a3ccc1a660ee3d168d45295606208,0x688e2e150b6130e8542c4c471a238f33069983b8f45a3514a5d818863443,0xa628f37069b83b8f45a3514a558198234c11e6e0d370771e8b46a294a303,0x3cdc1a6e0ee3d168d45297606618d30c79b834dc1dc7a2d1a8a52cc0cc51,0xee3d168945294646911944745a35128a318b8542d84c3a150b1331c698e,0xf45a2514a599188a34451e660d330771e8b44a294ab2310468823ccc1a66,0x98742a1666238d11c799834cc1dc7a2d128a52ec8c431a218f33069983b8,0x1dc7a2d128a52ac8cc11a608f37069b83b8f45a2514a5191b447170a85b0,0xe8b44a294bb2330c69863cdc1a6e0ee3d168945296646628d31479b834dc,0x8d44a28cd223a2d1a894518c5c2a16c261d0a859998e34c71e6e0d370771,0x3a2d1a894519d16]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00000_indep : (verifyStream 30 25 20 0x20000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000000400000000000000020000000000000002000000000000c00100000000000030008000000000000c00400000000000030020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x3fc00000000000003fc0000000000000cfc0000000000000cfc0000000000000f3c0000000000000f3c0000000000000fcc0000000000000fcc0000000000000ff00000000000000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xfffff 0x3ff 0x3ff 0x2492081c7186145103081000081001 0x49038c283103084 0x4d13cd2c9207185 cert30_00000_indep 0 0).isSome = true := by decide +kernel
theorem init_00001 : buildInit pat_00001.1 pat_00001.2.1 pat_00001.2.2 = some (0x200000000000000010000000000000001000000000000000080000000000000008000000000000000400000000000000020000000000000002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x3ffff, 0x3ff, 0x3ff, 0x2482071c6145103081000081001, 0x18f349283103084, 0x45038c2c9207185) := rfl
def pat_00001_0 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,12),(11,18),(10,19),(12,20),(19,21),(17,22),(17,11)], [])
theorem init_00001_0 : buildInit pat_00001_0.1 pat_00001_0.2.1 pat_00001_0.2.2 = some (0x2000000000000000800000000000000001000000000000020040000000000000008000000000000400a00000000000000010000000000000001000000000000000080000000000000008000000000001004400000000000060020000000000008102000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x7fffff, 0xa1fff, 0x21fff, 0x114cc28b2482071c6145103081000081001, 0x54058000000a48c18f349283103084, 0x2c000001445345038c2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00001_0 : List Nat := [0x4575a7135389e845d422ed1eaaa9c3a150e05029aaa42d3a150f07028149,0x5f0692cad1a5a8d2e4497a71353899d10da2c2c3a5a1d2fc497a1135089f,0xf02f03e681f35629adc8e6e478a234dc1e8542a4e115b08af0496824b6c4,0x89b57a2bad1a5a8d2e4497a7135389b455574c5a742a1e0e050292fa25d,0x341219620f93416961d2d0e97e24bd089a844ca807d16169c5d4e2fa1135,0x84c5d12e781780f34079a314dee477723cd11aee0f42a1527088d8447824,0x4ca807d15d69c5d4e2fa1135089b57a2c2d1a5a8d2e4497a7135389b4555,0x1aee0f42a1527088d8447824341219620f93416961d2d0e97e24bd089a84,0x4d63a6a1393cd0e1d0a8702814d7d12ef81781f340f9ab14dee477723cd1,0xdf186e883e0b49c617dc0b6e05b8bcff186f8c3e0a0ac416620bee05ec7,0x27c5e362f19c28f6e06b703a5019280f9406c16e7688db447ccc36661fe3,0xc2fb816dc0b7179fe30df187c13d5882cc417dc0bd8e9ac74d427281a3b8,0xc0d6e074a032501f280d82dced11b688f9986ccc3fc61be30cd107c16938,0x705ec74d63a6a1397a25dd12fb1d358e9a84d54347704f8bc6c5e33851ed,0x211fe30df1875703e09f2c516628be705b382f63a6b1d3509c8c517ce0b6,0xa60b5305e802f63a6b1d3509cb63a6b1d3509aae68cee9a774fc847a4235,0xf8c37c61c310d1e06a503e09f1c617dc0b6e05b844ec227a1135089f4585,0xda236d11f330d9987f8c37c61f05a5b1d358e9a84d53c53da11ad08d4047,0xe701b380fb806dc03ae01b8b8e87b7035b81f440da2074a032501f280db5,0xa23e661b330ff186f8c3e0b52991fb1d358e99310cd96687a20dd106e303,0x3b446d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00001_0 : (verifyStream 30 18 23 0x2000000000000000800000000000000001000000000000020040000000000000008000000000000400a00000000000000010000000000000001000000000000000080000000000000008000000000001004400000000000060020000000000008102000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x7fffff 0xa1fff 0x21fff 0x114cc28b2482071c6145103081000081001 0x54058000000a48c18f349283103084 0x2c000001445345038c2c9207185 cert30_00001_0 0 0).isSome = true := by decide +kernel
def pat_00001_1 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,12),(11,18),(10,19),(12,20),(19,21),(17,22)], [(17,11)])
theorem init_00001_1 : buildInit pat_00001_1.1 pat_00001_1.2.1 pat_00001_1.2.2 = some (0x2000000000000000800000000000000001000000000000020040000000000000008000000000000400200000000000000010000000000000001000000000000000080000000000000008000000000001004400000000000040020000000000008102000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0xa1fff, 0x17ff, 0x114cc28b2482071c6145103081000081001, 0x54058000000a48c18f349283103084, 0x1401345038c2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00001_1 : List Nat := [0x3d0b1a858f42a1e0b04d5e170e85438140a6aa58d4aa5934950f07028145,0xa0136d3482ca417e170e8543c1c0a05259c53d0b1a858f42a1e0b04e59c5,0x514c9447697098742a1e0b0548e6133309e984d4c27a2135109e904d4827,0x3d1b1a8d8f42a1e0b04d524c6c72291d0a8702812d6886d4437a41b520da,0xa0136d3482ca417e170e8543c1c0a05858c53d1b1a8d8f42a1e0b04e58c5,0xd14cb447297098742a1e0b0548e6133309e984d4c27a2135109e904d4827,0x565e170e8543c1c0a0585548785c3a150f07028149688ed4477a43b521da,0x61a0b35059e588d1446b1d0a8783415d682cd416796234511ac742a1e0d0,0xd0a87834159605cd02e74a334519c310f83069283ac41c540d4a07713e65,0x3e061b030d78873c4363c1d1e0d15071283366571a0b35059e588d1446b1,0xb098f0b8742a1e0e050292d059a82cf2c468a2358e8543c1a0af30c46862,0x6503417274d93a79c43e9c1b4e0f6a06b503b2819ebc2e1d0a87838140b0,0x643bd21da90ef68a6b453b4e8542a4e4e9b274f3887d38369c1ed40d6a07,0xcf3c478a234511ac742a1a0acaac0f0b8742a1e0e0502c2d11da88edc876,0x83c541a2a0e65066cdac34166a0b3cf11e288d1446b1d0a8682bad059a82,0xa0b35059e788f14468a2358e8543415a2388f8386c1c3e9e1ab10d8b0745,0x8579a1b350d9c4c8f0c479a234d11ec742a1596531e170e8543c1c0a0585,0x5323cb11e688d3447b1d0a8565a4c686cd43671323c311e688d3447b1d0a,0x4d11ec742a1596d31a1b350d9d4c8f2c479a234d11ec742a15e686cd4367,0x5c4c686cd43673323c711e688d3447b1d0a8579a1b350d9ccc8f1c479a23,0xdcc8f3c479a234d11ec742a15e686cd43677323cf11e688d3447b1d0a856,0xd90ccc867a4335219c90ce38c7a1509b1eb0f0b8742a1c0a0535a1b350d9,0x426ca2c3c8e6e473b239991cf48e6a4739239c718f42a1364161e4337219,0xf060d83074183d0a84d99586838d41c7c2436121f460da307518328c1e85,0x289c718f8586c2c3e0c1b060e8307a1509b34b0c289a144e38c7c0c36061,0xc563a150ad30a2685138e31f070d8387c18360c1d060f42a1366d6185134,0x6]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00001_1 : (verifyStream 30 25 23 0x2000000000000000800000000000000001000000000000020040000000000000008000000000000400200000000000000010000000000000001000000000000000080000000000000008000000000001004400000000000040020000000000008102000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0xa1fff 0x17ff 0x114cc28b2482071c6145103081000081001 0x54058000000a48c18f349283103084 0x1401345038c2c9207185 cert30_00001_1 0 0).isSome = true := by decide +kernel
def pat_00001_2 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(12,19),(18,20),(18,21),(10,17),(17,22),(12,11)], [(10,12)])
theorem init_00001_2 : buildInit pat_00001_2.1 pat_00001_2.2.1 pat_00001_2.2.2 = some (0x2000000000000000400000000000000040000000000000000100000000000003004000000000000400600000000000000010000000000000001000000000000000080000000000000008000000000000808400000000000001020000000000006002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x400000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x61fff, 0x617ff, 0x1149230a2482071c6145103081000081001, 0x1428000001331218f349283103084, 0x1558000000b01145038c2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00001_2 : List Nat := [0xab4a2ea517d189a8c4faad15178742a1c0a057545c6d56b9148e8702812d,0x4d0595a74b53a5d892f4a26a5136a21f4585834b41a5e892f4626a31368a,0x5e02cd016684535991ccc8f1c469983d0a8539c6236311e090d0486f883e,0x189f55a2aac1a5a0d2f4497a3135189b454555c78742a1c0a0575544b960,0x341219e20f93416969d2d4e97624bd289a944ca887d1616945d4a2fa3135,0x15d7512ed81781b340d9a914de6477323cf11ae60f42a14e7188d8c47824,0x605b89cf7386b9c360a0a4416220b6a05fc34de1a7a1393cd1e1d0a87028,0xd019680fb406c16e7288d9447cdc366e1ee70d7386e98360b4bce17cc0b6,0xc13d4882c4416d40bf869bc34f427281a1a827c4e362719c68fea06f503a,0xe511b288f9b86cdc3dce1ae70cd306c16979c2f9816cc0b7139ee70d7386,0xff0d37869e84d53343504f89c6c4e338d1fd40dea075a032d01f680d82dc,0x6228be505b282fe1a6f0d3d09c84517ca0b6505fc34de1a7a1396a25d512,0xcbe1a6f0d3d09aa868c6a9a354fc846e423d211ee70d73875303609f2451,0xf3ce17cc0b6605b8c4ec627a3135189b4555a60b5305a802fe1a6f0d3d09,0x1b05a5f0d37869e84d52cd3fa11bd08f4047b9c35ce1c110d1606ad03609,0x8687d3036981fd40dea075a032d01f680db5ca236511f370d9b87b9c35ce,0x2b91ff0d378699730cd96686a20d5107e703e501b280f9806cc03a601b89,0x39446ca23e6e1b370f7386b9c360b5]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00001_2 : (verifyStream 30 17 23 0x2000000000000000400000000000000040000000000000000100000000000003004000000000000400600000000000000010000000000000001000000000000000080000000000000008000000000000808400000000000001020000000000006002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x400000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x61fff 0x617ff 0x1149230a2482071c6145103081000081001 0x1428000001331218f349283103084 0x1558000000b01145038c2c9207185 cert30_00001_2 0 0).isSome = true := by decide +kernel
def pat_00001_3 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(12,19),(18,20),(18,21),(10,17),(17,22)], [(10,12),(12,11)])
theorem init_00001_3 : buildInit pat_00001_3.1 pat_00001_3.2.1 pat_00001_3.2.2 = some (0x2000000000000000400000000000000040000000000000000100000000000003004000000000000400600000000000000010000000000000001000000000000000080000000000000008000000000000800400000000000000020000000000006002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0xc00000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x617ff, 0x607ff, 0x1149230a2482071c6145103081000081001, 0x1428000001301218f349283103084, 0x1558000000001145038c2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00001_3 : List Nat := [0x9e310fa306d183e8b44f5b158e4523a1c0a04b542c6a5532110f07028131,0xc2ca617e1d0a8782c1c0a0585817340b9e310fa306d183e8b4505817340b,0xf230d9187b1e0b0539a6135309e884dc8266413d209a904f4026a0136d34,0xc1b47a27aa96362b1c8a47438140969a16650b3c859a42cf18a684532111,0x43c160e0502c2c1b9a0dcf3887d38369c1b47a282c1b9a0dcf3887d38369,0x7829cd309a984f4426e4133209e904d4827a0135009b69a616530bf0e85,0x1b158e4523a1c0a04b4d1b328d9e46cd23679c5352299488f9386c9c358b,0x8f0c46822358e8543c14d78742a1e0b0702816578742a1e0b07028161518,0x2d4394c1d84d9a4c602cd01671323c311a088d63a150f057580b34059c4c,0x6680b38991e188d0446b1d0a87829cad49e858d42c69623c311d088d0447,0x88d2447b1d0a87829af0e8543c160e0502caab03c3a150f05838140b0b01,0x70983b09b3498c0d9a06cea64796234911ec742a1e0aeb036681b3a991e5,0x3675323cb11a488f63a150f05395a93d0b1a858d0c479623a911a488e5a8,0x8d0446b1d0a8535e1d0a8782c1c0a059546478742a1e0b07028161606cd0,0xa059580b34059ccc8f1c4782234111ac742a15e602cd01673323c711e08,0x7b1d0a857981b340d9dcc8f3c4792234911ec742a14d5591e1d0a8782c1c,0x74c0b2605e84e8d4c78742a1e0b07028165606cd03677323cf11e488d244,0x17ca0b6505f302d98174c0b2605e84d8e4c48a2c4517ca0b6505f302d981,0x281b04f9a4c6918d48c7e0637031d818cc0c720631031e84d964c48a2c45,0xe2c1c6a0f0a068503609f3698e069b034e832641938621f060e350785034,0x3a0c99064e3887c3838d41e140d0a06c13e7131c2d36169d064c83272c43,0x6c563a150a7383a6c1d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00001_3 : (verifyStream 30 22 23 0x2000000000000000400000000000000040000000000000000100000000000003004000000000000400600000000000000010000000000000001000000000000000080000000000000008000000000000800400000000000000020000000000006002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0xc00000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x617ff 0x607ff 0x1149230a2482071c6145103081000081001 0x1428000001301218f349283103084 0x1558000000001145038c2c9207185 cert30_00001_3 0 0).isSome = true := by decide +kernel
def pat_00001_4 : AtlasEntry := (26, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(12,19),(18,20),(18,21),(10,22),(22,23),(22,24),(17,25),(12,11)], [(10,12),(10,17)])
theorem init_00001_4 : buildInit pat_00001_4.1 pat_00001_4.2.1 pat_00001_4.2.2 = some (0x2000000000000004000000000000000400000000000000180040000000000000400000000000000040000000000000000100000000000003004000000000002000200000000000000010000000000000001000000000000000080000000000000008000000000000808400000000000001020000000000044002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x461fff, 0x4417ff, 0x45658a49230a2482071c6145103081000081001, 0x1700001464000001331218f349283103084, 0x1800001500000000b01645038c2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00001_4 : List Nat := [0xe59c534e29e114f43c6a1e3d0a87826aa16352a9d0a86422160f07028145,0x10de906d48379c534e29b84c3a150a6b38a69c53c229e878d43c7a150f04,0xc13554b0e6133309e984d4c27a2135109e904d4826a013ba01a8579a21b5,0x85359c534e29e914f43c6a1e3d0a878272ce29a714f48a7a1e350f1e8543,0x9a88cf4866a4335019dd00d42bcd10da886f4836a41bce29a714dc261d0a,0x43c1396714d38a79453d0f1a878f42a1e09aae587319998cf4c66a633d11,0x886d4437a41b520de714d38a6e130e85429ace29a714f28a7a1e350f1e85,0xa150f04d582c3984ccc27a6135309e884d4427a4135209a804ee806a1526,0x8742a14d6714d38a7b453d0f1a878f42a1e09cb38a69c53da29e878d43c7,0xcf4466a233d219a90cd4067740350a934436a21bd20da906f38a69c53709,0x9e388d1c47822378e8543c16551b19148e85438140969cc666633d319a98,0x78e834741d5a0cd9564683cd41e78e234711e088de3a150f05a5a0f3507,0x41e6a0f3c711a388f0446f1d0a8782cc4911f890f8486c243e821b160e8b,0x1c468e23c911bc742a1e0b4b41e6a0f3c711a388f2446f1d0a8782caab63,0x5988223e921f810f8086c04362c1d160f1d068e838b419b28c8d079a83cf,0x2378e8542caf0b8742a1c0a05b576c683cd41e78e234711e488de3a150f0,0xdad079a83ce6e478e234711e288de3a150b5341e6a0f39b91e388d1c478a,0xc742a16a687cd43e77723cf11a788f3447f1d0a859586c785c3a150e0502,0x90ce39c7a1509b1ec8f0b8742a1c0a05b5a1f350f9ddc8f3c469e23cd11f,0x39e91cd48e724731239c738f42a1364191e4337219d90cf4866a43392198,0xd94647818dc0c7c2c36161f460da307518328c1e85426c9b23c8e6e473b2,0xc1b060e8307a1509b2ac8c289a144e39c7c0436021f060d83074183d0a84,0x38e71f050d8287c18360c1d060f42a1365d9185134289c738f8486c243e0,0x7c5e3a150b330a26851]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00001_4 : (verifyStream 30 21 26 0x2000000000000004000000000000000400000000000000180040000000000000400000000000000040000000000000000100000000000003004000000000002000200000000000000010000000000000001000000000000000080000000000000008000000000000808400000000000001020000000000044002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x461fff 0x4417ff 0x45658a49230a2482071c6145103081000081001 0x1700001464000001331218f349283103084 0x1800001500000000b01645038c2c9207185 cert30_00001_4 0 0).isSome = true := by decide +kernel
def pat_00001_5 : AtlasEntry := (27, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(12,19),(18,20),(18,21),(10,22),(22,23),(22,24),(17,25),(12,26),(17,11)], [(10,12),(10,17),(12,11)])
theorem init_00001_5 : buildInit pat_00001_5.1 pat_00001_5.2.1 pat_00001_5.2.2 = some (0x1000000000000002000000000000004000000000000000400000000000000180040000000000000400000000000000040000000000000000100000000000003004000000000002000a00000000000000010000000000000001000000000000000080000000000000008000000000040800400000000000020020000000000044002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000100000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffff, 0x461fff, 0x4617ff, 0xc45658a49230a2482071c6145103081000081001, 0x1700001464000001345218f349283103084, 0x180000152c000001a01645038c2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00001_5 : List Nat := [0x79d134e89f210d9086a1e09cba126d093ce89a744f9086c84350f04d542c,0x2464123ba21af321e690f3ce29a714f08a7c8436421b84c3c14d7424da12,0x4d3a27ca436521a87826aa9634c26a6133109a884f4826a413d009a804d8,0x521b290dc261e0a6ba926d493ce89a744f9486ca4350f04e5d4936a49e74,0xcd4467a4335219e80cd4066c1232091dd10d7990f34879e714d38a7a453e,0x4364a1a878272e949b4a4f3a269d13e4a1b250d43c1355cb1a6335319988,0xa4c879a43cf38a69c53ca29f250d9286e130f0535d2936949e744d3a27c9,0x686a1e09ab058d309a984cc426a213d209a904f4026a01360919048ee886,0x7829aeb49b5a4f3a269d13e5a1b2d0d43c13975a4dad279d134e89f2d0d9,0x867a0335019b048c8247744352643cd21e79c534e29ed14f9686cb437098,0x88f0446f1d0a87829aa36362b1c8a4702812d698cd4c6662335119e90cd4,0x78a83b09b2a98c079a03cf1c468e23c111bc742a1e0b4b01e680f3c711a3,0x1e78e234711e088de3a150f0539a16350b1d388f1c468e234911e088e570,0xc47922378e8543c169603cd01e78e234711e488de3a150f053556c603cd0,0x42c6a163a711e388d1c4792234111c2e0f15076136513180f34079e388d1,0x1d0a8535a150f05838140b6aed8c079a03cf1c468e23c911bc742a1e0a73,0xf34079cdc8f1c468e23c511bc742a16a603cd01e73723c711a388f1446f,0x542d4c0f9a07ceee479e234f11e688fe3a150a6b0d8d0a8782c1c0a05b58,0x2cb816a13a3531a150f05838140b6b03e681f3bb91e788d3c479a23f8e8,0x182d8c17dc0b6e05d702cb816a1363931e28b7145f182d8c17dc0b6e05d7,0xcaa6380a6c053e0c9b064e088719836041e140d0a06c13e5131e28b7145f,0x785034281b04f974c7094d84a7c19360c9c910e3306c483c281a140d827,0x32734438cc1b1a0f0a068503609f3098e0a9b054f8326c1938a21c660d85,0x3e2f1d0a8539c35361a9f064d8]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00001_5 : (verifyStream 30 20 27 0x1000000000000002000000000000004000000000000000400000000000000180040000000000000400000000000000040000000000000000100000000000003004000000000002000a00000000000000010000000000000001000000000000000080000000000000008000000000040800400000000000020020000000000044002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000100000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7ffffff 0x461fff 0x4617ff 0xc45658a49230a2482071c6145103081000081001 0x1700001464000001345218f349283103084 0x180000152c000001a01645038c2c9207185 cert30_00001_5 0 0).isSome = true := by decide +kernel
def pat_00001_6 : AtlasEntry := (27, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,11),(6,9),(6,12),(7,13),(7,14),(8,15),(8,16),(9,17),(10,18),(12,19),(18,20),(18,21),(10,22),(22,23),(22,24),(17,25),(12,26)], [(10,12),(10,17),(12,11),(17,11)])
theorem init_00001_6 : buildInit pat_00001_6.1 pat_00001_6.2.1 pat_00001_6.2.2 = some (0x1000000000000002000000000000004000000000000000400000000000000180040000000000000400000000000000040000000000000000100000000000003004000000000002000200000000000000010000000000000001000000000000000080000000000000008000000000040800400000000000000020000000000044002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000002100000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffff, 0x4617ff, 0x4417ff, 0xc45658a49230a2482071c6145103081000081001, 0x1700001464000001301218f349283103084, 0x1800001500000001a01645038c2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00001_6 : List Nat := [0x26c2acb0f95cba552f158b8542a8ae58a16352a9d0a864221e0b07028145,0x4427a4135209e804d4027215d6984d4c27a2135109e904d4827a0135009b,0xaeb99a6ccd3e269b134f91a6c8d3e069b034f93a1565171a6135309e884d,0x433d019a80cf52a9e4ab16c0d309a984f4426a213d209a904f4026a01390,0x52c6984d4c27a2135109e904d4827a0135009c8588a633d119a88cf4866a,0x4f4426a213d209a904f4026a01364d854961f2b974aa5e2b170a85555cb1,0x6069f2742a4aae34c66a633d119a88cf4866a433d019a80ce42bad309a98,0xe88cd4467a4335219e80cd4067215d7334d99a7c4d36269f234d91a7c0d3,0x6a03390b114c67a2335119e90cd4867a0335019ea553c9522d81a6335319,0x45897506c5639148e8543814096ae58d319a98cf4466a233d219a90cf406,0x4f4826a413d009a804e42a2e649b324f8926c493e449b224f8126c093a4e,0xa934c26a613d109a884f4826a413d009a804e42ace2834c26a613d109a88,0x60b1b158e4523a150e05025ad309a984f4426a213d209a904f4026a01390,0x433d019a80cec2a2e649b324f8926c493e449b224f8126c093a4e4579850,0xa633d119a88cf4866a433d019a80cec2ace2834c66a633d119a88cf4866a,0x8e4523a150e05025ad319a98cf4466a233d219a90cf4066a033b0a934c66,0x62513e170e8543c160e0502ecab831289f0b8742a1e0b0702817651c1b15,0x785c3a150f05838140b93c2e1d0a8782c1c0a05c9770]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00001_6 : (verifyStream 30 13 27 0x1000000000000002000000000000004000000000000000400000000000000180040000000000000400000000000000040000000000000000100000000000003004000000000002000200000000000000010000000000000001000000000000000080000000000000008000000000040800400000000000000020000000000044002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000002100000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7ffffff 0x4617ff 0x4417ff 0xc45658a49230a2482071c6145103081000081001 0x1700001464000001301218f349283103084 0x1800001500000001a01645038c2c9207185 cert30_00001_6 0 0).isSome = true := by decide +kernel
def subatlas_00001 : List AtlasEntry := [pat_00001_0, pat_00001_1, pat_00001_2, pat_00001_3, pat_00001_4, pat_00001_5, pat_00001_6]
set_option maxRecDepth 200000 in
def subcov_00001 : List Nat := [0x5028ad0a86838140a6b52a964e050262c2e4523814094b2291c0a04b4c28,0x1001d65544d24503ce34c2ca2481c61440c2040032d11a954b2692a1e0e0,0xa4b52a924e050262c8a4702812959551349140f38d30b28920718510308,0x40c20400b2cc1a954b0702814544a161d0a858341c0a0525a150b0683814,0x1349140f38d30b289207185103081003d65544d24503ce34c2ca2481c614,0x60e05028ab0e8542c1a0e0502b2d0a858341c0a0564b1c8a470281295955,0x62cb0bacaa89a48a079c69859449038c28818408026598352a9d0a864221,0xcaa89a48a079c69859449038c2881840802e5a2352a9d0a86422160e0502,0xd32c2eb2aa2692281e71a61651240e30a20610200db4cb0ba]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_00001 : (verifyCover subatlas_00001 16 18 0x200000000000000010000000000000001000000000000000080000000000000008000000000000000400000000000000020000000000000002000000000000200500000000000018008000000000000600400000000000012020000000000000c0100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x3ffff 0x3ff 0x3ff 0x2482071c6145103081000081001 0x18f349283103084 0x45038c2c9207185 subcov_00001 0 0).isSome = true := by decide +kernel
private theorem no30_00001 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_00001.1 → j < pat_00001.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_00001.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_00001.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_00001
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_00001 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_00001
  simp only [subatlas_00001, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00001_0) ok30_00001_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00001_1) ok30_00001_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00001_2) ok30_00001_2
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00001_3) ok30_00001_3
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00001_4) ok30_00001_4
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00001_5) ok30_00001_5
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00001_6) ok30_00001_6

theorem init_00002 : buildInit pat_00002.1 pat_00002.2.1 pat_00002.2.2 = some (0x2000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000000200000000000000020000000000000024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x7ffff, 0x7ff, 0x3ff, 0x92081c7185146103081000081001, 0x929038a2c3103084, 0x4913cd309207185) := rfl
def pat_00002_0 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,10),(12,21),(14,13)], [])
theorem init_00002_0 : buildInit pat_00002_0.1 pat_00002_0.2.1 pat_00002_0.2.2 = some (0x100000000000000010000000000000000800000000000000020000000000000001000000000000000100000000000000008000000000000020800000000000004040000000000030002000000000000804200000000000000a4000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x3fffff, 0x7fff, 0x1fff, 0x30c2c92081c7185146103081000081001, 0xd3944c929038a2c3103084, 0x1528b4913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_0 : List Nat := [0x30f9106c883ad01aaac6c7a8c3e441b220eb406a299a34aa5e0b04838139,0xdc4466223c421e640d3207c1417710fb706db839441ed00e4806bab1b1ea,0xca38799034c81e856544339091b888cc4478843cc81a640f828aa219c848,0x42c4e26c423e421b210d99064c83e0b0483813e28c6d9c464e231511b470,0x10749c0aa9568fa8c3e441b220f0b815168c6d46369903d0aca86876859b,0xc36461b2a0fc3c120e04f5c8c36461b2a0fc3c120e04f4a4cbd461f220d9,0x4352a1e540d3206a1464848dc4476223d2a1a950f2a06990350a09a917c8,0xf5187c8836441d2702a2d18da8c6d3207a15954d1b1139091b888ec447a5,0x8241c09eb9386c9c36d41f858241c09e9568fa8c3e441b220f0b81552932,0xd428c9091f888cc447ad4356a1ed40d3206a1411522f9386c9c36d41f85,0x585a150f058241c0aeb2381409a962272123f1119888f5a86ad43da81a64,0x903a481a0bb42eda17e0b0483813d3d704293d449aa24fb426da13ab41f0,0x6662cd72a7c4636231f418f40c7b903a481a0972a7c4636231f418f40c7b,0xead07c16968543c16090702bacc59ae54f88c6c463e831e818f720749034,0xe04f84293d449aa24fb426da13ab41f05a526010a4f5126a893ed09b684,0x26810a4f5126a893ed09b684ead07c16160aad05567153ce51a728f82c12,0x4f5126a893ed09b684ead07c16960bad05d6f153ce51a728f82c120e04f9,0x4de2a7715338a9f058241c09f3e2a6f153b8a99c54f82c120e04f903c10a,0x7c5]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_0 : (verifyStream 30 18 22 0x100000000000000010000000000000000800000000000000020000000000000001000000000000000100000000000000008000000000000020800000000000004040000000000030002000000000000804200000000000000a4000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x3fffff 0x7fff 0x1fff 0x30c2c92081c7185146103081000081001 0xd3944c929038a2c3103084 0x1528b4913cd309207185 cert30_00002_0 0 0).isSome = true := by decide +kernel
def pat_00002_1 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,10),(12,21),(14,16)], [(14,13)])
theorem init_00002_1 : buildInit pat_00002_1.1 pat_00002_1.2.1 pat_00002_1.2.2 = some (0x100000000000000010000000000000000800000000000000020000000000000001000000000000004100000000000000008000000000000100800000000000000040000000000030002000000000000804200000000000000a4000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x200000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x15fff, 0x1fff, 0x30c2c92081c7185146103081000081001, 0xe0100144c929038a2c3103084, 0x1528b4913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_1 : List Nat := [0x989acc4ca391454ad1f4bc160907027a79a34bd1689472282e0b04838139,0xd0be261b130fa187a0c3e0e0575c4c36261f430f4187c1c0aeaa91798b3d,0xa21a510f93073083c901a735126a893ed09f950dca876543e621d310da4e,0x782c120e058440cbd619ab0cea391c09aba196d0cb4631f130cb1878c43c,0x47a0a3d0a2b4bc5629170ab2b1a236872b43b0e8782c120e05852b43b0e8,0x409bad49e988d4c479b435641f240e9207c1609f0a91738b3e251b128fa1,0xa1d8743c16090702da95a1d8743c16090702da2065eb0cd586751c8e04d5,0x3c2e1b098782c120e04f932a7f0b86c261e0b0483813e44f11b4395]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_1 : (verifyStream 30 14 22 0x100000000000000010000000000000000800000000000000020000000000000001000000000000004100000000000000008000000000000100800000000000000040000000000030002000000000000804200000000000000a4000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x200000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x15fff 0x1fff 0x30c2c92081c7185146103081000081001 0xe0100144c929038a2c3103084 0x1528b4913cd309207185 cert30_00002_1 0 0).isSome = true := by decide +kernel
def pat_00002_2 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,10),(12,21),(14,22),(14,17)], [(14,13),(14,16)])
theorem init_00002_2 : buildInit pat_00002_2.1 pat_00002_2.2.1 pat_00002_2.2.2 = some (0x4000000000000000100000000000000010000000000000000800000000000000020000000000000041000000000000000100000000000000008000000000004200800000000000000040000000000030002000000000000804200000000000000a4000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x40000000000000000000000000000001200000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x25fff, 0x5fff, 0xe30c2c92081c7185146103081000081001, 0x3800160144c929038a2c3103084, 0x1101528b4913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_2 : List Nat := [0x75548b4c59ecc4d662651c8a0b568ea5e0b0483813d3cd1a5e8b44a39145,0x310e9886d23685f130d8987d0c3d061f0702bae261b130fa187a0c3e0e05,0x8678c3ce21f510da886c9839941a480d39a8935449b684fca86e54332a1f,0x2c2d5a198543c16090702c220e5eb2cd5967d1c8a04d5d2cb6965ab18f99,0xf108d8847d023d011c8504a5e2b148b855958d13b43d5a198543c1609070,0xb3e8e45026ae045d6a4f5c46ae23dda1ab20f96074b03e0b04f8548b9c59,0xf20789da1ead0cc2a1e0b0483816d6ad0cc2a1e0b0483816d1072f5966ac,0x1e170d84c3c160907027cd953f85c36130f058241c09]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_2 : (verifyStream 30 13 23 0x4000000000000000100000000000000010000000000000000800000000000000020000000000000041000000000000000100000000000000008000000000004200800000000000000040000000000030002000000000000804200000000000000a4000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x40000000000000000000000000000001200000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x25fff 0x5fff 0xe30c2c92081c7185146103081000081001 0x3800160144c929038a2c3103084 0x1101528b4913cd309207185 cert30_00002_2 0 0).isSome = true := by decide +kernel
def pat_00002_3 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,10),(12,21),(14,22)], [(14,13),(14,16),(14,17)])
theorem init_00002_3 : buildInit pat_00002_3.1 pat_00002_3.2.1 pat_00002_3.2.2 = some (0x4000000000000000100000000000000010000000000000000800000000000000020000000000000001000000000000000100000000000000008000000000004000800000000000000040000000000030002000000000000804200000000000000a4000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x400000000000000040000000000000000000000000000003200000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x5fff, 0x1fff, 0xe30c2c92081c7185146103081000081001, 0x160144c929038a2c3103084, 0x1528b4913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_3 : List Nat := [0x4493d489aa44fb426da13b151e8565a552f058241c09e9a78e0b04838139,0xf5226a913ed09b684ec547a15d35604493d489aa44fb426da13b151e8574,0x7a123cc81f240d92064903463148fa247a123cc81f240d92064903411124,0x920749032481a09ab82249ea44d5227da136d09d8a8f42b2e291b148fa24,0x47a15d7168d8b47d1a3d0d1e640d920749032481a318b47d1a3d0d1e640d,0xf6626b313e481b240e9206490328e45192401124f5226a913ed09b684ec5,0xf130d8987d0c3d061f0702ecd989acc4f9206c903a4819240ca391417942,0x55520a3c621a310e6887b18398c1a8545c160907027a81e1654732a31951,0x65eb1cd58e78da346d1e45c261c0a04d520a3c621a310e6887b18398c1a8,0x38fc36130e8543c16090702da28e5ea0cd5067d168d44a39170985829220,0x9b1a91e548f3153a9c4f89c6c4e3e871e838f3206990360a1306874719a,0x38399c1e854513c7058241c09e88197ac735639e368d1b47917098583814,0x5c261c0a04d521a3ce21a710ee887b38399c1e855521a3ce21a710ee887b,0x2da29e5ea1cd50e6d1e8d44a39170985829220e5eb3cd59e79da34ed1e4,0x8d88c7d063d031e640d3206c1e0a1306874f19a78dc36130e8543c160907,0x241c09e88397acf35679e768d3b4791709858381409b1a816540b5189f11,0xbca16e50bb2859942fa2d128e4514e50bb2859942fa2d128e45152407058,0xc8a124d02249ea44d5227c160d0483816d1124f5226a913e0b068241c0b4,0x4559004493d489aa44f82c1a090702d474a3f02ad815740ab2055f45a251,0x84f82c1a090702d25509e884e4427c160d048381697282f1289e8b44a391,0x50f82e4d411aa08f40472023f2a1b950eca866543e0b6b5426aa13d109c8,0x702d2e505e2513d168947228aba035046a823d011c808fca86e543b2a199,0xca87c16d6a84d5427a2139109f05834120e05a4aa13d109c884f82c1a090,0xa0239011f950dca87654332a1f05c9a8235411e808e4047e54372a1d950c,0x1388b86c261d0acb94178944f45a251c8a2ba2d128e45058406a08d5047,0x391416b08d5847a4239211c620dda076d033681f0702e4d409aa04f40272,0xd419aa0cf4067203398b84c361d0acb9437994cf45a251c8a2b280e8b44a,0xc8a2a4d0e8b44a391416b18d58c7a4639231d620dda066d03b681f0702e4,0xf8878c434e4910e5e2b148bc160d048381697022d8117408b2045f45a251,0x22d8117408b2045dc7a2d128e4519c74b63a5fd18f8c86c643a3219190e,0xe045b022e8116408b9105a10cfa2d128e45198944f05834120e05b53687,0xfc1066ce223ae16d70bab8595c2e4417d168947228ae0b068241c0b4a8d,0x5c2cae17220be8b44a391467098d84c742632131ec18e7b470da342a1e15,0x475cadae57572b2b95c88afa2d128e4515568705834120e05a5d70b6b85d,0x57d168947228ce171b0b8e85c642e3d871cf68e9b468d43c6a1f920cd9c4,0x269d13d941aca0f22c1c09b24d8e0b068241c0b4bae56d72bab9595cae44,0x3026e8136409b910de10cd0867d168947228c9b638856c42ba215910af3a,0x382c1a090702dc6b8dd5c6cae37221bc549a2a4fa2d128e451946c]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_3 : (verifyStream 30 25 23 0x4000000000000000100000000000000010000000000000000800000000000000020000000000000001000000000000000100000000000000008000000000004000800000000000000040000000000030002000000000000804200000000000000a4000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x400000000000000040000000000000000000000000000003200000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x5fff 0x1fff 0xe30c2c92081c7185146103081000081001 0x160144c929038a2c3103084 0x1528b4913cd309207185 cert30_00002_3 0 0).isSome = true := by decide +kernel
def pat_00002_4 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,10),(14,13)], [(11,10)])
theorem init_00002_4 : buildInit pat_00002_4.1 pat_00002_4.2.1 pat_00002_4.2.2 = some (0x8000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000002080000000000000404000000000001004200000000000280020000000000000124000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x40000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x7fff, 0x1fff, 0x2cc2c92081c7185146103081000081001, 0xd3944c929038a2c3103084, 0xa54c4913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_4 : List Nat := [0x55e3ea30f9106c883c2e0535a31b518da640f42b299a34aa560d04838139,0x3f0b0683813d7210d9086ca83f0b0683813d2932f5187c8836441d2702aa,0x34c81a851921235111c888f4a86a543ca81a640d42826a45f210d9086ca8,0x35558d8f5187c8836441d680d354346c44e4246a2239111e950d4a87950,0xcc81a640f8282ee21f6e0db7072883da01c900d756363d461f220d91075a,0xd0aca9867212351118888f308799034c81f05154c339091a888c44479843,0xc36461b320c9906c1a0907027c518db388c9c462a2368e19470f32069903,0xf5187c8836441d27029ad18da8c6d3207a15954d0ef0b378589c4d9847c8,0x8241c09eb9286c9436d41f858241c09e9578fa8c3e441b220f0b81552932,0xd428c9091e888c4447ad4356a1ed40d3206a1411522f9286c9436d41f85,0x585a150b068241c0aeb2381409a962272123d1118888f5a86ad43da81a64,0x903a481a0bbc2ede1760d0483813d3d70c293d449aa24fbc26de13abc1f0,0x6662cd73a744632231fc18f40c7b903a481a0973a744632231fc18f40c7b,0xeaf07c16968542c1a090702bacc59ae74e88c64463f831e818f720749034,0xe04f8c293d449aa24fbc26de13abc1f05a526030a4f5126a893ef09b784,0x26830a4f5126a893ef09b784eaf07c16160aad05567153ce51a728d83412,0x4f5126a893ef09b784eaf07c16960bad05d6f153ce51a728d834120e04f9,0x4de2a7715338a9b068241c09f3e2a6f153b8a99c54d834120e04f903c30a,0x7c5]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_4 : (verifyStream 30 18 22 0x8000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000002080000000000000404000000000001004200000000000280020000000000000124000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x40000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x7fff 0x1fff 0x2cc2c92081c7185146103081000081001 0xd3944c929038a2c3103084 0xa54c4913cd309207185 cert30_00002_4 0 0).isSome = true := by decide +kernel
def pat_00002_5 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,10),(14,16)], [(11,10),(14,13)])
theorem init_00002_5 : buildInit pat_00002_5.1 pat_00002_5.2.1 pat_00002_5.2.2 = some (0x8000000000000001000000000000000080000000000000002000000000000000100000000000000410000000000000000800000000000010080000000000000004000000000001004200000000000280020000000000000124000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x200000000000000040000000000000000000000000000000040000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x15fff, 0x1fff, 0x2cc2c92081c7185146103081000081001, 0xe0100144c929038a2c3103084, 0xa54c4913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_5 : List Nat := [0x989acc4da391454af1f4ac1a0907027a79a34ad1a8947228260d04838139,0xf0ba2619130fe187a0c3e0e057544c32261fc30f4187c1c0aeab91798b3d,0xa21f260f61073083c901a735126a893ef09f9d0dce876743e621d310da4e,0xd8742c1a090702c26065eb0cd586751c8e04d48c63e2619630f188794434,0x47f0a3d051e8515a562d148b855958d11bc395e1d8742c1a090702c295e1,0x26aa04dd6e4f4c46a623cde1ab20f92074903a0904f85c8b9c59d128c89,0xe1caf0ec3a160d0483816d4af0ec3a160d0483816d3032f5866ac33a8e47,0x1e170d84c2c1a0907027c99d3f85c36130b068241c09f22788d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_5 : (verifyStream 30 14 22 0x8000000000000001000000000000000080000000000000002000000000000000100000000000000410000000000000000800000000000010080000000000000004000000000001004200000000000280020000000000000124000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x200000000000000040000000000000000000000000000000040000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x15fff 0x1fff 0x2cc2c92081c7185146103081000081001 0xe0100144c929038a2c3103084 0xa54c4913cd309207185 cert30_00002_5 0 0).isSome = true := by decide +kernel
def pat_00002_6 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,10),(14,22),(14,17)], [(11,10),(14,13),(14,16)])
theorem init_00002_6 : buildInit pat_00002_6.1 pat_00002_6.2.1 pat_00002_6.2.2 = some (0x400000000000000008000000000000001000000000000000080000000000000002000000000000004100000000000000010000000000000000800000000000420080000000000000004000000000001004200000000000280020000000000000124000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x40000000000000000000000000000001200000000000000040000000000000000000000000000000040000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x25fff, 0x5fff, 0xe2cc2c92081c7185146103081000081001, 0x3800160144c929038a2c3103084, 0x1100a54c4913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_6 : List Nat := [0x755c8b4c59ecc4d6626d1c8a0b578ea560d0483813d3cd1a568d44a39145,0x310e9886d23785d130c8987f0c3d061f0702baa2619130fe187a0c3e0e05,0x879c43ea21b510d9307b2839941a480d39a8935449b784fce86e74333a1f,0x48381616af0cc2a160d048381613072f5966acb3e8e45026a5631f330cf1,0xce2ce88464423f811e808e428252b168a45c2acac689de1eaf0cc2a160d0,0xb35659f472281357022eb727ae235711eef0d5907cb03a581d04827c2e45,0xe04f903c4ef0f57866150b068241c0b6b57866150b068241c0b698397ac,0xf0b86c26160d0483813e6ce9fc2e1b098583412]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_6 : (verifyStream 30 13 23 0x400000000000000008000000000000001000000000000000080000000000000002000000000000004100000000000000010000000000000000800000000000420080000000000000004000000000001004200000000000280020000000000000124000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x40000000000000000000000000000001200000000000000040000000000000000000000000000000040000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x25fff 0x5fff 0xe2cc2c92081c7185146103081000081001 0x3800160144c929038a2c3103084 0x1100a54c4913cd309207185 cert30_00002_6 0 0).isSome = true := by decide +kernel
def pat_00002_7 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,10),(14,22)], [(11,10),(14,13),(14,16),(14,17)])
theorem init_00002_7 : buildInit pat_00002_7.1 pat_00002_7.2.1 pat_00002_7.2.2 = some (0x400000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000400080000000000000004000000000001004200000000000280020000000000000124000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x400000000000000040000000000000000000000000000003200000000000000040000000000000000000000000000000040000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x5fff, 0x1fff, 0xe2cc2c92081c7185146103081000081001, 0x160144c929038a2c3103084, 0xa54c4913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_7 : List Nat := [0xc493d489aa44fbc26de13b151e8565a552b068241c09e9a7860d04838139,0xf5226a913ef09b784ec547a15d3560c493d489aa44fbc26de13b151e8574,0x7a123cc81f240d92064903461148fe247a123cc81f240d92064903413124,0x920749032481a09ab86249ea44d5227de136f09d8a8f42b2a2919148fe24,0x47a15d5168c8b47f1a3d0d1e640d920749032481a308b47f1a3d0d1e640d,0xf6626b313e481b240e9206490368e45192403124f5226a913ef09b784ec5,0xd130c8987f0c3d061f0702ecd989acc4f9206c903a4819240da3914179c2,0x55520a3c621a310e6887b18398c1a8534c1a0907027a81e1674733a319d1,0x65eb1cd58e78de346f1e454221c0a04d520a3c621a310e6887b18398c1a8,0x38fc36130e8542c1a090702da68e5ea0cd5067d168d44a39150885829260,0x9b1a91e548f3153a9c4e89c644e3f871e838f3206990360a1306854718a,0x38399c1e853513c3068241c09e98197ac735639e378d1bc7915088583814,0x54221c0a04d521a3ce21a710ee887b38399c1e855521a3ce21a710ee887b,0x2da69e5ea1cd50e6d1e8d44a39150885829260e5eb3cd59e79de34ef1e4,0x8c88c7f063d031e640d3206c1e0a1306854f18a78dc36130e8542c1a0907,0x241c09e98397acf35679e778d3bc791508858381409b1a816540b5189d11,0xbce16e70bb38599c2da35128e4514e70bb38599c2da35128e45152403068,0xc8a124d06249ea44d5227c160d0483816d3124f5226a913e0b068241c0b4,0x455900c493d489aa44f82c1a090702d474e3f02ad815740ab2055b46a251,0x84f82c1a090702d25509e884e4427c160d048381697282f128968d44a391,0xd0f82e4d411aa08f40472023f3a1b9d0ece866743e0b6b5426aa13d109c8,0x702d2e505e2512d1a8947228aba035046a823d011c808fce86e743b3a199,0xce87c16d6a84d5427a2139109f05834120e05a4aa13d109c884f82c1a090,0xa0239011f9d0dce87674333a1f05c9a8235411e808e4047e74373a1d9d0c,0x1388b86c261d0acb94178944b46a251c8a29a35128e45058406a08d5047,0x391416b08d5847a4239211c620dde076f033781f0702e4d409aa04f40272,0xd419aa0cf4067203398b84c361d0acb9437994cb46a251c8a2b28068d44a,0xc8a2a4d068d44a391416b18d58c7a4639231d620dde066f03b781f0702e4,0xf8878c434e4910e562d148bc160d048381697022d8117408b2045b46a251,0x9b438116c08ba0459022ee2d1a8947228cd0f1fd18f8c86c643a3219190e,0x5c2dae17570b2b85c882da35128e4514d70bab8595c2e4416d1a8947228a,0x45a35128e4528c12ba095904ac4057b023c2a1a150fc1075110b04d95487,0x8b9105a30cda35128e45198944f05834120e05b5468680cf0a86854318f,0x6d72bab9595cae4456d1a8947228aab4382c1a090702d2e045b022e81164,0x44a391464f78e9bc7c2a36151d0a8c8547b0a346a1e350fc9066ce223ae5,0x9eca0d65079160e04d926c705834120e05a5d72b6b95d5cacae57222b68d,0x571b2b8dc886f15268a9368d44a391464db1c42b6215d10ac88579f134f8,0x1c160d0483816e3026e8136409b910de30cd1866d1a8947228ca361ae37]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_7 : (verifyStream 30 25 23 0x400000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000400080000000000000004000000000001004200000000000280020000000000000124000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x400000000000000040000000000000000000000000000003200000000000000040000000000000000000000000000000040000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x5fff 0x1fff 0xe2cc2c92081c7185146103081000081001 0x160144c929038a2c3103084 0xa54c4913cd309207185 cert30_00002_7 0 0).isSome = true := by decide +kernel
def pat_00002_8 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,22),(10,19)], [(11,10),(12,10)])
theorem init_00002_8 : buildInit pat_00002_8.1 pat_00002_8.2.1 pat_00002_8.2.2 = some (0x1000000000000000080000000000000010000000000000000c0000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000005000200000000000280020000000000008024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x400000000000000040000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x81fff, 0x1fff, 0xc2cc2c92081c7185146103081000081001, 0x2800000000144c929038a2c3103084, 0x165534913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_8 : List Nat := [0x92d0497804b4025d278381617170ba150e0502aaaa835aadd2a978ac54d,0x3c09cb2d27d513d6b1ab58dc687a1c0a04d4d407e0e07b2d9e4b25757506,0x9e944fb586dac3cb41f1a0d2507813e2aa4f4a27dac36d61e5a0f8d06928,0xa4e864341656712ec3c1c0f65b3c964aeacc0c8c4742a1c0a05458353554,0xc8eda476d252792936389e8c4f3286494390e05026c5189e884d4426d013,0x813e64a4d2527a313ccd864381409a9c68c125a092f0096804ba4f0702c2,0xa325269293d189e66c321c0a04d5d10b6885d282f23278c23c941a4a0f83,0x2527a313ccd864381409aba216d10ba505a464f184792834941f07027479,0xc321e0b0702814a3464f232691939c51e308f25069283e0e04e904864a4d,0xb0f43c1a0e04e59188e85438140acaea0c8c4742a1c0a054592934949e66,0x8f22e130c8702814960d4e90a7dac36d61e878341c09eb06a74853ed61b6,0x625c912dcac66563d2b1a958f22e130c870281494912dcac66563d2b1a95,0x3ed61b6b0f43c1a09d2652689235511c650e8a06e130f058381409b32709,0x36309f104d8827a013e0e058555864623a150e0502a2c1a9d214fc346e1a,0xca25a512d4221e0e07b2d9e4b2575c6136309f104d8827a013e0e0595c61,0xe0e07b2d9e4b25758753f289e508d2847dbc36de1b2a0c950741c09d2cb8,0xe058890db6549eca4f4e27d3136989d650d4381409b2ac0ca25a512d4221,0x69a03d0a870281555d619188e85438140acb8c26c613e209b104f42a1e0,0x70d84c2a190b0702814a6b78d5bc79170d84c2a190e05026a910dc806f34,0xca0b6505d282c9417a1a0e04f4e3464623a150e0502b29e25e978d4bc791,0xd07027279a26167e2237111d888cc4472223c411d408d21079160a11a217,0xb898ec4c662639131e218ea0c69083c8b0508d10be505b282e94164a0bd0,0x43e641b320e99064c83d0d070272a9a323e170d84c321c0a04d530b3f131,0x1f0b86c26190e05026ae4a1b250f9906cc83a6419320f4341c09f39286c9,0x94164a0bd8d4782c1424520c10be505b282e94164a0bd8d4782c14641219,0x785c36130c8782c1c0a0528c10be505b282e]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_8 : (verifyStream 30 19 23 0x1000000000000000080000000000000010000000000000000c0000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000005000200000000000280020000000000008024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x400000000000000040000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x81fff 0x1fff 0xc2cc2c92081c7185146103081000081001 0x2800000000144c929038a2c3103084 0x165534913cd309207185 cert30_00002_8 0 0).isSome = true := by decide +kernel
def pat_00002_9 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,22),(10,20)], [(11,10),(12,10),(10,19)])
theorem init_00002_9 : buildInit pat_00002_9.1 pat_00002_9.2.1 pat_00002_9.2.2 = some (0x100000000000000008000000000000001400000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000005000200000000000280020000000000010024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x101fff, 0x1fff, 0xc2cc2c92081c7185146103081000081001, 0xa0000000000144c929038a2c3103084, 0x165544913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_9 : List Nat := [0x4d8c27c4136209e804f83816164623a150e0502aab2635aadd2a968a4551,0xb4079188e85438140a6aea8ca91e448f04868243c021a010d50074165718,0x18950d43a110e05026c91298894f2a479123c121a090f00868043652d01c,0x90d048780434021d059566064623a150e0502aad089eb68d5b47634392a,0x413d009f0702c2c86da436f4227c94364a1d250dc361c0a04d99523c891e,0x8702813659919523c891e090d048780434021aa00e82e2e309b184f8826c,0x8f224782434121e010d0086a803a0b3101b7a11352a18950f32874943b0e,0x14fb486da43d0f0683813964623a150e0502aaba632311d0a8702814d654,0x8f4a46a523c8a844321c0a05258353ac29f690db487a1e0d07027ac1a9d6,0x26cc9c25897244b72919948f4a46a523c8a844321c0a0525244b7291994,0x3f0d1b868fb486da43d0f0682749949a258d54c71943a281a8443c160e05,0x381657184d8c27c4136209e804f83816159519188e85438140a6b06a7585,0x70274aae338969c4b508878381ecb6792c95d7184d8c27c4136209e804f8,0x9c4b508878381ecb6792c95d61d4fca279c234e11f6d0db686ca832541f0,0x13d0a878381622436d9527b293d289f444da227594370e05026cb3033896,0x37201bcd01a680f42a1c0a056575464623a150e0502aae309b184f8826c4,0xa352d1e45c2a1d0c8442c1c0a0529ada356d1e45c2a1d0c844381409aa44,0x82846985f282d94174a0b2505e8783813d38d19188e85438140aaa6897a5,0x59282f43c1c09c9e689859d888f4446a22391118888f3047502348c1e45,0x4c2cec4c7a2635131c898c44c79863a831a460f22c14234c2f9416ca0ba5,0x7ce4e1b270f9906cc83a6419320f43c1c09cac68c8d8742a190887028135,0x519048646c3a150c844381409ab9386c9c3e641b320e99064c83d0f0702,0x9416ca0ba5059282f63d1e0b050914830c2f9416ca0ba5059282f63d1e0b,0x161d0a864221e0b0702814a30c2f]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_9 : (verifyStream 30 19 23 0x100000000000000008000000000000001400000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000005000200000000000280020000000000010024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x101fff 0x1fff 0xc2cc2c92081c7185146103081000081001 0xa0000000000144c929038a2c3103084 0x165544913cd309207185 cert30_00002_9 0 0).isSome = true := by decide +kernel
def pat_00002_10 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,22),(10,21)], [(11,10),(12,10),(10,19),(10,20)])
theorem init_00002_10 : buildInit pat_00002_10.1 pat_00002_10.2.1 pat_00002_10.2.2 = some (0x10000000000000000c000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000005000200000000000280020000000000020024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x40000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000001818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x201fff, 0x1fff, 0xc2cc2c92081c7185146103081000081001, 0x2800000000000144c929038a2c3103084, 0x165554913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_10 : List Nat := [0xb2d059780cb4065f278381617170ba150e05029a9a835aadd2a978ac555,0x3c09cb2d27d113d6b1ab58d468721c0a04d4d407ecb6792c9e2e15757506,0x9e944fb586dac3cb41d1a0d2507813e2a24f4a27dac36d61e5a0e8d06928,0xe4e864341656712ec3c1c0f65b3c964aeacc0d8cc742a1c0a05458353544,0xc8eda476d252792936389e8c4f32864943d0e05026c5189e884d4426d013,0x813e64a4d2527a313ccd874381409a9c68c165a0b2f019680cbe4f0702c2,0xa325269293d189e66c3a1c0a04d5d50b6a85d282f23278c23c941a4a0f83,0x2527a313ccd874381409abaa16d50ba505a464f184792834941f07027479,0xc3a1e0b0702814a3464f232691939c51e308f25069283e0e04e904864a4d,0xb0f43c120e04e5b198e85438140acaea0d8cc742a1c0a054592934949e66,0x8f22e130e8702814960d4ed0a7dac36d61e878241c09eb06a76853ed61b6,0x625cd12dcac66563d2b1a958f22e130e870281494d12dcac66563d2b1a95,0x3ed61b6b0f43c1209d2652689a35551c650f8a06e130f058381409b32709,0x36309f104d8827a013e0e05853586c663a150e0502a2c1a9da14fc346e1a,0xc225a112d4221e0e07b2d9e4b2575c6136309f104d8827a013e0e0595c61,0xe0e07b2d9e4b25758753f289e108d0847dbc36de1b2a0c950641c09d2cb8,0xe058890db6549eca4f4e27d3136989d650c4381409b26c0c225a112d4221,0x69a03d0a8702814d5d61b198e85438140acb8c26c613e209b104fc2e1e0,0x70d84c3a110b0702814a6b78d5bc79170d84c3a110e05026a910dc806f34,0xca0b6505d282c9417a120e04f4e346c663a150e0502b29e25e978d4bc791,0x907027279a26167e2237111d888cc447a223d411d408d25079160a11aa17,0xb898ec4c66263d131ea18ea0c69283c8b0508d50be505b282e94164a0bd0,0x43e641b320e99064c83d0907027299a323e170d84c3a1c0a04d530b3f131,0x1f0b86c261d0e05026ae421b210f9906cc83a6419320f4241c09f39086c8,0x94164a0bd894782c1424520c50be505b282e94164a0bd894782c14641219,0x785c36130e8782c1c0a0528c50be505b282e]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_10 : (verifyStream 30 19 23 0x10000000000000000c000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000005000200000000000280020000000000020024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x40000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000001818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x201fff 0x1fff 0xc2cc2c92081c7185146103081000081001 0x2800000000000144c929038a2c3103084 0x165554913cd309207185 cert30_00002_10 0 0).isSome = true := by decide +kernel
def pat_00002_11 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,22),(10,22)], [(11,10),(12,10),(10,19),(10,20),(10,21)])
theorem init_00002_11 : buildInit pat_00002_11.1 pat_00002_11.2.1 pat_00002_11.2.2 = some (0x140000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000005000200000000000280020000000000040024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000003818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0x401fff, 0x1fff, 0xc2cc2c92081c7185146103081000081001, 0xa0000000000000144c929038a2c3103084, 0x165564913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_11 : List Nat := [0xb2d059780cb4065f278381617170ba150e0502a2a2635aadd2a968a4559,0x3c09cb2d27a113d691ab48d468761c0a04d4d407ecb6792c9e2e157574c6,0x9e944fb486da43cb41d1a0d2507813e2424f4a27da436d21e5a0e8d06928,0xe4e864341656512ec3c1c0f65b3c964aeaac0d8cc742a1c0a05358353484,0xc8eda476d252792936289e844f32864943f0e05026c5189e884d4426d013,0x813e64a4d2527a113ccf864381409a9c68c165a0b2f019680cbe4f0702c2,0xa325269293d089e67c321c0a04d5d70b6b85d282f21278423c941a4a0e83,0x2527a113ccf864381409abae16d70ba505a424f084792834941d07027479,0xc321e0b0702814a3424f212690939c51e108f25069283a0e04e904864a4d,0x90f42c1a0e04e5b198e85438140aaae98d8cc742a1c0a053592934949e67,0x8f22a110c8702814960d4ef0a7da436d21e858341c09eb06a77853ed21b6,0xe25c912dca466523d291a948f22a110c870281494912dca466523d291a94,0x3ed21b690f42c1a09d2652689e35571c650f8a06a110f058381409b32709,0x36309f104d8827a013e0e05854546c663a150e05029ac1a9de14fc346e1a,0xc625a312d4221e0e07b2d9e4b2575c6136309f104d8827a013e0e0595c61,0xe0e07b2d9e4b25758753f289e308d1847db436da1b2a0c9506c1c09d2ab8,0xe058890db6549eca4f4a27d1136889d650cc381409b28c0c625a312d4221,0x69a03d0a870281515d51b198e85438140aab8c26c613e209b104fc2e1e0,0x30a87432110b0702814a6b68d5b479130a87432110e05026a910dc806f34,0xca0b6505d282c9417a160e04f4e346c663a150e0502aa9a25e968d4b4791,0xb07027279a26167e223d111a888e44462223dc11d408d27079160a11ae17,0xe898d44c722631131ee18ea0c69383c8b0508d70be505b282e94164a0bd0,0xc3e641b320e99064c83d0b070272a1a323e1d0a864221c0a04d530b3f131,0x1f0e85432110e05026ae461b230f9906cc83a6419320f42c1c09f39186c8,0x94164a0bd8b4782c1424520c70be505b282e94164a0bd8b4782c14641219,0x78742a19088782c1c0a0528c70be505b282e]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_11 : (verifyStream 30 19 23 0x140000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000005000200000000000280020000000000040024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000003818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0x401fff 0x1fff 0xc2cc2c92081c7185146103081000081001 0xa0000000000000144c929038a2c3103084 0x165564913cd309207185 cert30_00002_11 0 0).isSome = true := by decide +kernel
def pat_00002_12 : AtlasEntry := (26, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,22),(10,23),(23,24),(23,25),(14,13)], [(11,10),(12,10),(10,19),(10,20),(10,21),(10,22)])
theorem init_00002_12 : buildInit pat_00002_12.1 pat_00002_12.2.1 pat_00002_12.2.2 = some (0x80000000000000008000000000000003000400000000000000100000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000002080000000000000404000000000005000200000000000280020000000000080024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000007818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x807fff, 0x801fff, 0x5d728c2cc2c92081c7185146103081000081001, 0x60000000000000d3944c929038a2c3103084, 0x6400000000000000165574913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_12 : List Nat := [0x815168c6d4637b1c358e1e640d3207a1694cd1a552e8543c160d04838139,0x1b210c9907a150f05834120e04f941135009d318f5186a8c3e441b220f83,0xa8c3e441b220f83814d68c6d4637b1c358e1e640d3207a16950d0c423e42,0xa16954d0cc23e461b230c9907a150f05834120e04f941135009d318f5186,0x335019d318f5186a8c3e441b220f83815168c6d4637b1c358e1e640d3207,0xc358e1e640d3207a16958d0d423e4a1b250c9907a150f05834120e04f941,0x5834120e04f941335019d318f5186a8c3e441b220f83814d68c6d4637b1,0x2a749e8b4782cae0e954bc562d148b856160d0dc23e4e1b270c9907a150f,0xb0b2689129f124d892744932249f188d8c4751e0d05c9c15360a9d054c8,0x46c623a8f0682dce0e954bc562d148b85657054d82a7415320a9d27a2d1e,0xe8e1b470ea38651c368f058503c6470281354894f8926c493a2499124f8c,0x834120e05b960d39329d104fa386d1c3a8e19470da3c1655834e4ca74413,0x9329d304fa386d1c3a8e19470fa3c16144f1a02b5015b638cb1c7a150f05,0x1e8543c160d0483816e5874e4ca74c13e8e1b470ea38651c3e8f059561d3,0x20a1b0c0f86074303624901b3c68543c160d0483813d680ad4056d8e32c7,0x7138d89c744e32271e838d41c79903e0a098e2640639811f050d82874143,0x61b1a150f05834120e04f5c4436221d110c8887a0435021a480f24074176,0xf0b8742a1e0b068241c0b724c67a2935149e244d63d168d44a3c142]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_12 : (verifyStream 30 17 26 0x80000000000000008000000000000003000400000000000000100000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000000002080000000000000404000000000005000200000000000280020000000000080024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000007818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x807fff 0x801fff 0x5d728c2cc2c92081c7185146103081000081001 0x60000000000000d3944c929038a2c3103084 0x6400000000000000165574913cd309207185 cert30_00002_12 0 0).isSome = true := by decide +kernel
def pat_00002_13 : AtlasEntry := (26, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,22),(10,23),(23,24),(23,25),(14,16)], [(11,10),(12,10),(10,19),(10,20),(10,21),(10,22),(14,13)])
theorem init_00002_13 : buildInit pat_00002_13.1 pat_00002_13.2.1 pat_00002_13.2.2 = some (0x80000000000000008000000000000003000400000000000000100000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000410000000000000000800000000000010080000000000000004000000000005000200000000000280020000000000080024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000040000000000000000400000000000000040000000000007818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffff, 0x815fff, 0x801fff, 0x5d728c2cc2c92081c7185146103081000081001, 0x60000000000e0100144c929038a2c3103084, 0x6400000000000000165574913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_13 : List Nat := [0x17a18b90c5f4adad9e1a78d2ec563d168d44a3914168543c160d04838139,0x4187816d7148d8a4745232291e148f5207b158e47c28cd867ac33f862ec3,0x1b640f23813649b1a558e8543c160d0483813d7130d898744c32261e830d,0x130d898744c32261e830d4187c1c0b72922f442be065b032e819640cbec8,0xc4e86264313d4cc742d4d117a88bf862ec317a18b90c5f03a56d6cf113c7,0x8426c213a1099084f83816d68543c160d0483813d680cd40672033e189b0,0xe0e05b9c0cb6065d032c81977333c8c9f640db20791c09b24d8d015a80af,0x339019cc742d2d9e342a1e0b068241c09eb4056a02be109b084e84264213,0x6109d084c8427a4635231c918eb107c1c0bb38436c21ba10d9086f4066a0,0xcc0b6605f124d892744932249f0583816e4911a150f05834120e04f5c213,0x6c563d168d44a391467110c31ba18d90c6f4426a2139109f0583816e6911,0x6c563d168d44a39146]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_13 : (verifyStream 30 13 26 0x80000000000000008000000000000003000400000000000000100000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000410000000000000000800000000000010080000000000000004000000000005000200000000000280020000000000080024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000040000000000000000400000000000000040000000000007818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3ffffff 0x815fff 0x801fff 0x5d728c2cc2c92081c7185146103081000081001 0x60000000000e0100144c929038a2c3103084 0x6400000000000000165574913cd309207185 cert30_00002_13 0 0).isSome = true := by decide +kernel
def pat_00002_14 : AtlasEntry := (27, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,22),(10,23),(23,24),(23,25),(14,26),(14,17)], [(11,10),(12,10),(10,19),(10,20),(10,21),(10,22),(14,13),(14,16)])
theorem init_00002_14 : buildInit pat_00002_14.1 pat_00002_14.2.1 pat_00002_14.2.2 = some (0x4000000000000080000000000000008000000000000003000400000000000000100000000000000008000000000000001000000000000000080000000000000002000000000000004100000000000000010000000000000000800000000004020080000000000000004000000000005000200000000000280020000000000080024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000040000000000000000000000000000001200000000000000040000000000000000400000000000000040000000000007818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffff, 0x825fff, 0x805fff, 0xe5d728c2cc2c92081c7185146103081000081001, 0x60000000038001a0144c929038a2c3103084, 0x6400000000000110165574913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_14 : List Nat := [0x284d967acb3f866ec337a19b90cdf4adad9e1a78d2ec563d168d44a39145,0xd898744c32261e830d4187816d7168d8b4745a322d1e168f5207b158e47c,0xe5b072e839641cbee81b740f22813649b0a578e8543c160d0483813d7130,0xcdf03a56d6cf103c7130d898744c32261e830d4187c1c0b72926e442be0,0x80cd40672033e189b0c4e86264313d4cc742d4d117a88bf866ec337a19b9,0x1409b24d8d015a80af8426c213a1099084f83816d68543c160d0483813d6,0xbe109b084e84264213e0e05b9c0cb6065d032c819733b348c9f740dba079,0x21ba10d9086f4066a0339019cc742d2d9e342a1e0b068241c09eb4056a02,0xf05834120e04f5c2136109d084c8427a4635231c918ef106c1c0bb38436c,0x39109f0583816e6901c40b6205f124d892744932249f0583816e4901a150,0x6c563d168d44a391426c563d168d44a391427100c31ba18d90c6f4426a21]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_14 : (verifyStream 30 12 27 0x4000000000000080000000000000008000000000000003000400000000000000100000000000000008000000000000001000000000000000080000000000000002000000000000004100000000000000010000000000000000800000000004020080000000000000004000000000005000200000000000280020000000000080024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000040000000000000000000000000000001200000000000000040000000000000000400000000000000040000000000007818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7ffffff 0x825fff 0x805fff 0xe5d728c2cc2c92081c7185146103081000081001 0x60000000038001a0144c929038a2c3103084 0x6400000000000110165574913cd309207185 cert30_00002_14 0 0).isSome = true := by decide +kernel
def pat_00002_15 : AtlasEntry := (27, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,14),(7,15),(8,16),(8,17),(9,10),(9,18),(11,19),(12,20),(11,21),(12,22),(10,23),(23,24),(23,25),(14,26)], [(11,10),(12,10),(10,19),(10,20),(10,21),(10,22),(14,13),(14,16),(14,17)])
theorem init_00002_15 : buildInit pat_00002_15.1 pat_00002_15.2.1 pat_00002_15.2.2 = some (0x4000000000000080000000000000008000000000000003000400000000000000100000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000004000080000000000000004000000000005000200000000000280020000000000080024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000400000000000000040000000000000000000000000000003200000000000000040000000000000000400000000000000040000000000007818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffff, 0x805fff, 0x801fff, 0xe5d728c2cc2c92081c7185146103081000081001, 0x60000000000001a0144c929038a2c3103084, 0x6400000000000000165574913cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00002_15 : List Nat := [0xc8836441d85893346954ba150f05834120e04f4d3c68543c160d04838139,0x796134b09f170f9306c983b0b1286821a9f824ec1266093cb09a584f8b87,0xa7e293b14998a4f2c269613e2e1f2a0d9507616254d0c353f0c9d864cc32,0x3d8f050583470d4fc727639331c9e584d2c27c5c3e5c1b2e0ec2c4b1a286,0x4e1b270e938649c3d281a940f63c1466058f9386c9c3a4e19270f4a06a50,0x5a06ad0358f05198163e4e1b270e938649c3d681ab40d63c14164d18163e,0x50d8287414320a1f0c0e86064303624901a346058f9386c9c3a4e19270f,0x480d2407c1767108d884744232211e808d40479903e0a098e2640639811f,0xa1d050c8287c303a18190c0d892406cd1c4c36261d130c8987a0c35061e,0x901f05d9c4a36251d128c8947a0a35051e640f828263899018e6047c1436,0x358f45a35128f05098746470281357130d898744c32261e830d418792034,0xd0a8782c1a0907027a81e2c261d0a8782c1a090702ec9719e8a4d45278b1,0xd48472423ac41f0702ece10db086e8436421bd009a804e402711d0b8b480,0x86d8437421b210de80cd4067203398e85c5b407084d842742132109e908,0x762b1e8b46a251c8a0b8426c213a1099084f48c6a4639231d620f8381767,0xc4c862749b0e85b9a447302d9817c4936249d124c89274120e05d924469,0x91462812e4097c3136189d0c4c862749b0e85a9b442812e4097c3136189d,0x37a0135009c804e23a171691113c68543c160d0483813d6c563d168d44a3,0xb688e109b084e84264213d211a908e4847788360e05d9c21b610dd086c84,0xe918d48c72463bc41b0702ece10db086e8436421bd019a80ce406731d0b8,0x93a2499124e8241c0bb2480d2ec563d168d44a391457084d842742132109,0xb536805025c812f8666c333a19990cce93e1d0b73480e205b102f8926c4,0xc1a0907027ad8ac7a2d1a894722845025c812f8666c333a19990cce93e1d,0x2c4e01bb00de806e4037e461b230e918648c3d8e4582846b02480d0a8782,0x8190c0d0806d1624911a407050d8287414320a1f0c0d860743032181f45a,0x446d018944ec563d168d44a391463830f8686c343a1a190d0f8606c303a1,0x5a35128e4518e2c3e1a1b0d0e86864343e181b0c0e860643034a01b45892,0x1b158f45a35128e4509b158f45a35128e4509c4062513b158f4]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00002_15 : (verifyStream 30 16 27 0x4000000000000080000000000000008000000000000003000400000000000000100000000000000008000000000000001000000000000000080000000000000002000000000000000100000000000000010000000000000000800000000004000080000000000000004000000000005000200000000000280020000000000080024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4000000000000000400000000000000040000000000000004000000000000000000000000000000400000000000000040000000000000000000000000000003200000000000000040000000000000000400000000000000040000000000007818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7ffffff 0x805fff 0x801fff 0xe5d728c2cc2c92081c7185146103081000081001 0x60000000000001a0144c929038a2c3103084 0x6400000000000000165574913cd309207185 cert30_00002_15 0 0).isSome = true := by decide +kernel
def subatlas_00002 : List AtlasEntry := [pat_00002_0, pat_00002_1, pat_00002_2, pat_00002_3, pat_00002_4, pat_00002_5, pat_00002_6, pat_00002_7, pat_00002_8, pat_00002_9, pat_00002_10, pat_00002_11, pat_00002_12, pat_00002_13, pat_00002_14, pat_00002_15]
set_option maxRecDepth 200000 in
def subcov_00002 : List Nat := [0x40800669c2639148c8702813128b131c8a4643814098a639148c8702812d,0x81e71a61651240e30a206102003a070aa89a48a079c69859449038c28818,0xf59551349140f38d30b289207185103081002d1387058241c09caaa26922,0x2669c146098e452321c0a04b565544d24503ce34c2ca2481c61440c20400,0x1a61651240e30a20610200ba070aa89a48a079c69859449038c288184080,0x51349140f38d30b289207185103081006d1383068241c09caaa2692281e7,0x1a65098e452321c0a04c565544d24503ce34c2ca2481c61440c20401f595,0x61651240e30a206102013a850b2aa2692281e71a61651240e30a20610201,0x7ac50b2aa2692281e71a61651240e30a206102015aa50b2aa2692281e71a,0xa8782c1a0905758542e050252b2aa2692281e71a61651240e30a20610201,0x9a48a079c69859449038c2881840806669c352a9d0a8782c1a090574a9d0,0x41c09cb2c2eb2aa2692281e71a61651240e30a20610201ba070cb0bacaa8,0x1fb4cb0bacaa89a48a079c69859449038c2881840807689c342a1e0b0682,0xd32c2eb2aa2692281e71a61651240e30a2061020]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_00002 : (verifyCover subatlas_00002 20 19 0x2000000000000000100000000000000010000000000000000800000000000000080000000000000004000000000000000200000000000000020000000000000024000000000000404100000000000030008000000000000c0040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x7ffff 0x7ff 0x3ff 0x92081c7185146103081000081001 0x929038a2c3103084 0x4913cd309207185 subcov_00002 0 0).isSome = true := by decide +kernel
private theorem no30_00002 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_00002.1 → j < pat_00002.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_00002.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_00002.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_00002
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_00002 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_00002
  simp only [subatlas_00002, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_0) ok30_00002_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_1) ok30_00002_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_2) ok30_00002_2
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_3) ok30_00002_3
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_4) ok30_00002_4
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_5) ok30_00002_5
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_6) ok30_00002_6
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_7) ok30_00002_7
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_8) ok30_00002_8
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_9) ok30_00002_9
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_10) ok30_00002_10
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_11) ok30_00002_11
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_12) ok30_00002_12
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_13) ok30_00002_13
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_14) ok30_00002_14
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00002_15) ok30_00002_15

theorem init_00012 : buildInit pat_00012.1 pat_00012.2.1 pat_00012.2.2 = some (0x2000000000000000100000000000000008000000000000000800000000000000040000000000000002000000000000002400000000000010410000000000000802800000000000060040000000000001402000000000000090100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x1ffff, 0x7ff, 0x3ff, 0x92071c6146103081000081001, 0x928534a203103084, 0x40f38c2c9207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00012 : List Nat := [0x52e130d05158968947238140a0aa391a0e04e551c8d07026ac2a16a38129,0xc1a0e04e4c343a6d331c8a45432160904b56998e4522a190b04825ab4ea5,0x6c4b3a259b94cf6466b233a641e8534e413f0b84c3c160d0514d1a8a8782,0xd3087b18358c1d46838151712cd896744b37299ec8cd64674c83d0b0b896,0x198c64c63ea21b510f30869843d8c1ac60ea341c0a8898c7d4436a21e610,0x89b240c9207b158f45a3913e6482d2416c9032481d5762b1e8b47227c7a0,0x8524e41370d84c3c160d0514c38346a2a1e0b068381356482d241755132a,0x896744b37299ec8cd64674c83d0b0b8966c4b3a259b94cf6466b233a641e,0x8c1ac60ea341c0a8898c7dc436e21e610d3087b18358c1d46838151712cd,0x2d2416c9032481d5762b1e8b47227c7a0198c64c63ee21b710f30869843d,0x346a2a1e0b068381396482d241757132b89b240c9207b158f45a3913e648,0xfc1c6e0e3b0719838fa2e1d0aea1827e0e37071d838cc1c7d170e8565444,0xe130a85838132783adc1d760eb3075b81ccc0e7c34361a1ac763913d4304,0xdc3a1593d01e170d84c3c160d0515c43b621dd10ec8877a03b501dca722,0x3161a1e350f1f190d8c8746432321b8742bad0f1a878f8c86c643a321919,0x436321d190c8c86e1d0acbcac6e563b2b19958fac46d6234c21d47838152,0x742bce0bdb05ee82f6417bc905a482f6186b0c3aae44f8c5c6878d43c7c6,0xae1a5b0d2e8696434be0b068381515501a1e350f1f190d8c8746432321b8,0xf4036a01b4b2992c8ed3c160e04c9a0935049f104d882744132209c4782d,0x6441388f05b5c34b61a5d0d2c8697c160d0702a2d2038836c41ba20d9106,0x877443b221de80ed4076b6532d91da782c1c09934126a093e209b104e882,0xb082f18168c0bda19ad0cd43c160e04c523c6c563d168d44a39141710ed8,0x39a8782c1c098a6789449e838d41c78a234511b050dc3c160d0702a4e105,0x93d071a838f14468a2360a1b8782c1a0e0549c60b6305e302d1817b4735a,0xc14370f058341c0a939416ca0bc605a302f6966b4b350f0583813160f128,0x688dc3e1e0b0702a4c9e3d2e9d8ac7a2d1c89ea5127a0e35071e288d1446,0xbe149b0a4f42a1e0b04c95707a5d3b158f45a3913d5a24f43c6a1e3cd11a,0xa08b5045c822fc616e30bb18598c2fc2e15e59c1c41b620dd106c8837144,0x1e170f05834120e05c9a08b5045c822fc616e30bb18598c2fc2e15a5dc1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00012 : (verifyStream 30 29 17 0x2000000000000000100000000000000008000000000000000800000000000000040000000000000002000000000000002400000000000010410000000000000802800000000000060040000000000001402000000000000090100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x1ffff 0x7ff 0x3ff 0x92071c6146103081000081001 0x928534a203103084 0x40f38c2c9207185 cert30_00012 0 0).isSome = true := by decide +kernel
theorem init_00022 : buildInit pat_00022.1 pat_00022.2.1 pat_00022.2.2 = some (0x200000000000000010000000000000000800000000000000080000000000000004000000000000000200000000000000240000000000000012000000000000208100000000000010408000000000000c0040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x3ffff, 0xfff, 0x3ff, 0x2481c7185185103081000081001, 0x2482ca38b283103084, 0x4503cd309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00022 : List Nat := [0xa48898e454321c0a051535c2a16a2a1c096b1289c0a05249598e45232129,0x35c863e851ec88eb40741c0acb5647a32358b46a27ad591e8c8d62d1a89c,0x4c0bb205db912f96a6cb53f8e444341c0a098456422b1441f27139148e05,0xc8932841f420ec3a16090702d240b98c64f91265083e841d8742c120e05a,0x921071b8c8cc64743c32861f430e6486a103ad01e0502dcc0b9a05cc6327,0xe8b46a3913962742a1e0b07026a71a26391d0a86438140a2b12e1a0e0502,0x5c08b6045d022f6266b133c8b068381314892f62b1e8b46a3913d69762b1,0xcc10f6306b18398c1d4582aa9825ec62d6317318bf189b8c4dc361d0b054,0x9aa422698639051e210e6087b18358c1cc60ea2c15e4844d30c720a3c421,0x3813169762b1e8b46a3913d4892f62b1e8b46a391393cd189d0a8782c1c0,0xece2d6717338bf199b8ccfc261d0b0545c18b60c5d062f6666b33348f048,0x59c1cce0fa2c15e5844d70c721a3cc21dc10f6706b38399c1f4582aab825,0x81b840ec206914d40e189d0a8782c1c09aac226b86390d1e610ee087b383,0x54e85458433e1a1b0d0e7107e1037081d840d22b2c219f0d0d86873883f0,0x44798434c21e4522a1324131c24b6125f918dc8c7a8635431b880cc407a9,0x233c219f0d0d86873883f081b840ec206914d5136f3196ba33c869a434e9,0x101ea553a1523885ec42e6217e319e434d21a798434c21e452381323140a,0x105d8742cad8ac7a2d1a8e44e58387092d8497e4637231ea18dc40762033,0x1c0b4b4096a04bf145b8a2d98c79883a0e05a5310bd085a842fc416e20bb,0xa11b508df886dc437621bd0b11ec89125e812d4097e28b7145b318f31074,0x86c563d168d4722729885e842d4217e20b7105d882f4226a113d0b326237,0x97e28b71459318d310741c0b4a6217a10b5085f882dc417620b30e858593,0xb886ec437a1663d81224bd025a812fc516e28b2631a620e8381696812d40,0xe44e5310bd085a842fc416e20bb105c844c4227a1624c46f4236a11bf10d,0x90f42bad1c9e838d41c792234911f090d84874243d0aaa078d8ac7a2d1a8,0x4869e630d3186f138e468241c09934727a0e35071e488d2447c2436121d0,0xa10bf105b882ec417e1b098742ccd8ac7a2d1a8e44f583c738cd9c6790d3,0x4216a10bf105b882ec416e1b098742c4c9e362b1e8b46a3913d4c42f4216,0x649b032496924bd885ac42fc2e1b098742cc630362b1e8b46a3913d4c42f,0x2f68c6b46330f05834120e04c94607a18dd0c768638b1198782c1a090702,0xc160d048381325981864b8925ec18d60c661e0b068241c0992ac0e325b19,0xf0b86c261d0b13d0c6e863b431cd88cc3]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00022 : (verifyStream 30 29 18 0x200000000000000010000000000000000800000000000000080000000000000004000000000000000200000000000000240000000000000012000000000000208100000000000010408000000000000c0040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x3ffff 0xfff 0x3ff 0x2481c7185185103081000081001 0x2482ca38b283103084 0x4503cd309207185 cert30_00022 0 0).isSome = true := by decide +kernel
theorem init_00102 : buildInit pat_00102.1 pat_00102.2.1 pat_00102.2.2 = some (0x1000000000000000100000000000000008000000000000000400000000000000020000000000000002000000000000002400000000000000490000000000001800800000000000042040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x1ffff, 0x7ff, 0x3ff, 0x8207185146103081000081001, 0x91cf24a2c3103084, 0x29038d309207185) := rfl
def pat_00102_0 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,9),(7,14),(8,15),(8,16),(9,10),(10,17),(11,18),(12,19),(15,20),(16,21),(11,17)], [])
theorem init_00102_0 : buildInit pat_00102_0.1 pat_00102_0.2.1 pat_00102_0.2.2 = some (0x100000000000000008000000000000000100000000000000008000000000000000c0000000000002001000000000000100100000000000000008000000000000000400000000000080020000000000006002000000000000202400000000000000490000000000001800800000000000042040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x3fffff, 0x39fff, 0xfff, 0x40f30b288207185146103081000081001, 0x2d55000134891cf24a2c3103084, 0x45129038d309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00102_0 : List Nat := [0x4f5234315d269d4e8543c160a2b3299689468381409aae2d128e47028131,0xa3e681d340f814960dcfe3879b034d81b078282c1b9fc70f36069b0360f0,0xb1ea30f6a075c0372798cdcc6766333319ed80d83814d7b51dda8f6d4736,0x469423f894782c14138f1994cb44a3a1a0e05026ac111f058d82c7416320,0xa34bcd11a688f288694435421a8b81d6c0ebce71a738f6a06b503c0a4b28,0xa3c1609eac0679ce34e71aea8d6887f183ba81ed40d6a07814e703ad81d7,0xe510d2886a84355703ad81d79ce34e71edc0d6e078149390194234a11fc4,0xf39c69ce35dd1ad10fe3077703db81adc0f029ca075903af46979a234d11,0xb0529d14b68a5d452ca297a1e0b048272b9c328469423f894782c141580c,0xdda876d4336a1e680d3406415d4c5af9096c84bf461ba30ed18668c39a21,0x6e9c3b4e19a70ee887c14a64e1d14b68a5d452ca29661d0f058241397b50,0x7452da297514b28a598743c160904e9c8cb6465af38fd38]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00102_0 : (verifyStream 30 16 22 0x100000000000000008000000000000000100000000000000008000000000000000c0000000000002001000000000000100100000000000000008000000000000000400000000000080020000000000006002000000000000202400000000000000490000000000001800800000000000042040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x3fffff 0x39fff 0xfff 0x40f30b288207185146103081000081001 0x2d55000134891cf24a2c3103084 0x45129038d309207185 cert30_00102_0 0 0).isSome = true := by decide +kernel
def pat_00102_1 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,11),(5,12),(6,10),(6,13),(7,9),(7,14),(8,15),(8,16),(9,10),(10,17),(11,18),(12,19),(15,20),(16,21)], [(11,17)])
theorem init_00102_1 : buildInit pat_00102_1.1 pat_00102_1.2.1 pat_00102_1.2.2 = some (0x10000000000000000800000000000000010000000000000000800000000000000040000000000002001000000000000100100000000000000008000000000000000400000000000080020000000000004002000000000000202400000000000000490000000000001800800000000000042040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x19fff, 0x7ff, 0x40f30b288207185146103081000081001, 0x155000134891cf24a2c3103084, 0x1129038d309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00102_1 : List Nat := [0x372b968947c341c0a04d51303a4d3a9d0a85834120a2ae2d128e4702812d,0xeba07c0a6b06e6f1c3cd81a6c0d83c14160dcde3879b034d81b07827a99a,0x7b503be01b93cc66e633b319998cf6c06c1c0a4bdb8eedc7b6e39b71f740,0xbc5a3c160a09c78dcae5a251f0d070281356088f82c6c163a0b19058fd18,0x88d74479c434e21ba10d4540eb2075e738d39c7b5035a81e0535b4235a11,0x4f56033ce71a738df546b44378c1fd40f6a06b503c0a5383d6c1ebf1a5ee,0xc437421aaa81d640ebce71a738f6e06b703c0a69c80da11ad08de2d1e0b0,0xe71bee8d6886f183fb81edc0d6e07814a507ac83d7e34bdd11ae88f38869,0x8e5b472ea39651cb50b0682413960e1b4235a11bc5a3c160a0ac0679ce34,0x6e19b70f7406ba0360b0a62d7484b2425fa30dd18768c33461cd10d829ce,0xa70cd3877443e0a53270e8e5b472ea39651cb30a858341209cbdb86edc3b,0x3814098ba396d1cba8e59472cc2a160d048274b959af38fce47e9c374e1d,0x1209cbe2f1e8b46a251c8a09c78749a753a150f05834120a2ae2d128e454,0xe5086e9526c81f8596c2cba16590b2fa2d1289aae68f4ba713a150f05834,0x3f0b2d859742cb2165f45a2513564d1d0eb6875f078d83c741e320f1ca88,0xba16590b2fa2d1289aba3d6d1ebe1f1b0f8e87c643e39511da10fd2a4d90,0xb2fa2d1289ab86c6c363a1b190d8f9c46ce23db01dc782acd9a38596c2c,0x34e5121b487b443e738d39c7f18378c1ed40d6a06949a438596c2cba1659,0x4e71fc60de307b5035a81a53090e209e738d39c7f18378c1ed40d6a072a0,0x904e5f178f45a35128e44f59ce34e71fc60de307b5035a81a53690f9ce3,0xa559f207e1e5b0f2e879643cb68d44a26ab9a207074da4d389d0a8782c1a,0x61e5d0f2c8796d1a8944d5934543aca1d7c1e360f1d078c83c72a239421b,0x43cb68d44a26aa8f5947af87c6c3e3a1f190f8e54476843f4ab3e40fc3cb,0xd44a26ae0b1b058e82c64163e311b188f6c077160a93668e1e5b0f2e8796,0x87d21fd10fbce35e71fce0de707b7035b81a52690e1e5b0f2e879643cb68,0x38379c1edc0d6e0694c2418827bce35e71fce0de707b7035b81ce80d3954,0xbc563d168d44a391416f38d79c7f38379c1edc0d6e0694fa43ef38d79c7f,0xb19058f8c46c623e0b0702a4aa81ad8f4ba6d269c4e8543c160d048272f8,0x5f259294b1a24d8e0b1b058e82c64163e311b188f82c1c0a9382c6c163a0,0x2d0c17f0737839fa08dd047682334119c4d98c474623f052d8297414b20a,0x338e71cc53966c7804dc0276013e009b004e802640138e71c452936c618,0x9b21ce90e648738c9c7a2d1a8944d976c780cdc0676033e019b00ce80664,0x1e170d84c2dcf019b80cec067c0336019d00cc80671ce398a530d8e43]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00102_1 : (verifyStream 30 20 22 0x10000000000000000800000000000000010000000000000000800000000000000040000000000002001000000000000100100000000000000008000000000000000400000000000080020000000000004002000000000000202400000000000000490000000000001800800000000000042040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x19fff 0x7ff 0x40f30b288207185146103081000081001 0x155000134891cf24a2c3103084 0x1129038d309207185 cert30_00102_1 0 0).isSome = true := by decide +kernel
def subatlas_00102 : List AtlasEntry := [pat_00102_0, pat_00102_1]
set_option maxRecDepth 200000 in
def subcov_00102 : List Nat := [0x2341c0a0504d128e468381409eae391c0a04c571c8e05025ac6a37028129,0x240e30a206102003aaa2692281e71a61651240e30a206102001a25868947,0x2aa2692281e71a61651]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_00102 : (verifyCover subatlas_00102 9 17 0x1000000000000000100000000000000008000000000000000400000000000000020000000000000002000000000000002400000000000000490000000000001800800000000000042040000000000002402000000000000180100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x1ffff 0x7ff 0x3ff 0x8207185146103081000081001 0x91cf24a2c3103084 0x29038d309207185 subcov_00102 0 0).isSome = true := by decide +kernel
private theorem no30_00102 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_00102.1 → j < pat_00102.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_00102.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_00102.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_00102
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_00102 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_00102
  simp only [subatlas_00102, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00102_0) ok30_00102_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00102_1) ok30_00102_1

theorem init_00122 : buildInit pat_00122.1 pat_00122.2.1 pat_00122.2.2 = some (0x100000000000000008000000000000000400000000000000020000000000000024000000000000001200000000000000890000000000000840800000000000042040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0xffff, 0xfff, 0x3ff, 0x207185185103081000081001, 0x2481ca24b283103084, 0x2cf38d309207185) := rfl
def pat_00122_0 : AtlasEntry := (21, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,12),(6,11),(6,13),(7,9),(7,14),(8,10),(8,15),(9,11),(10,16),(11,17),(12,18),(16,19),(13,20),(13,18)], [])
theorem init_00122_0 : buildInit pat_00122_0.1 pat_00122_0.2.1 pat_00122_0.2.2 = some (0x200000000000000100000000000000003000000000000000080000000000000804000000000000000100000000000000008000000000001400400000000000040020000000000002024000000000000101200000000000000890000000000000840800000000000042040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x1fffff, 0x53fff, 0x2fff, 0xd40c2ca207185185103081000081001, 0xd0130005122481ca24b283103084, 0x4804502cf38d309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00122_0 : List Nat := [0x828f8381596492f4497b20b5905e8545a24bd905ac82f42a260f06838141,0x7c1c0aeba427a0a35051f0702bae049f484f4146a0a3e0e0565d213d051a,0x3813e7360d9b074d83e481b240e92064903c481b04e5c093e909e828d414,0x60dcf9c66ce33e619b30ce98664c3368c1f068]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00122_0 : (verifyStream 30 11 21 0x200000000000000100000000000000003000000000000000080000000000000804000000000000000100000000000000008000000000001400400000000000040020000000000002024000000000000101200000000000000890000000000000840800000000000042040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x1fffff 0x53fff 0x2fff 0xd40c2ca207185185103081000081001 0xd0130005122481ca24b283103084 0x4804502cf38d309207185 cert30_00122_0 0 0).isSome = true := by decide +kernel
def pat_00122_1 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,12),(6,11),(6,13),(7,9),(7,14),(8,10),(8,15),(9,11),(10,16),(11,17),(12,18),(16,19),(13,20),(13,21),(16,18)], [(13,18)])
theorem init_00122_1 : buildInit pat_00122_1.1 pat_00122_1.2.1 pat_00122_1.2.2 = some (0x2000000000000000200000000000000100000000000000011000000000000000080000000000000c04000000000000000100000000000000008000000000003000400000000000040020000000000002024000000000000101200000000000000890000000000000840800000000000042040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x53fff, 0x12fff, 0x34d40c2ca207185185103081000081001, 0x100130005122481ca24b283103084, 0x120005404502cf38d309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00122_1 : List Nat := [0x451aa28e82bae325b192f449749c8a698c97a24ba4e4535a1e0b06838149,0x1f480f4407b0035801b2b8127d213d109ea28d514741617024fa427a213d,0x1e8549c36b61b5e634d31a78c230a11fa30d92064903c89cac4874243c22,0xd053cc49a624c4c47e8c3b461b230e9906c903248]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00122_1 : (verifyStream 30 10 22 0x2000000000000000200000000000000100000000000000011000000000000000080000000000000c04000000000000000100000000000000008000000000003000400000000000040020000000000002024000000000000101200000000000000890000000000000840800000000000042040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x53fff 0x12fff 0x34d40c2ca207185185103081000081001 0x100130005122481ca24b283103084 0x120005404502cf38d309207185 cert30_00122_1 0 0).isSome = true := by decide +kernel
def pat_00122_2 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,10),(5,12),(6,11),(6,13),(7,9),(7,14),(8,10),(8,15),(9,11),(10,16),(11,17),(12,18),(16,19),(13,20),(13,21)], [(13,18),(16,18)])
theorem init_00122_2 : buildInit pat_00122_2.1 pat_00122_2.2.1 pat_00122_2.2.2 = some (0x2000000000000000200000000000000100000000000000001000000000000000080000000000000804000000000000000100000000000000008000000000003000400000000000040020000000000002024000000000000101200000000000000890000000000000840800000000000042040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x12000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0x13fff, 0x2fff, 0x34d40c2ca207185185103081000081001, 0x130005122481ca24b283103084, 0x5404502cf38d309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00122_2 : List Nat := [0xaeb87a6c3d3a849f318f22b2e1e9b0f4ea127cc63c8a6a260e0b06838141,0x44cca27b5c35ae18ce0f3206990360f04e5c223e561b2b0f058780c3a8c1,0x865a431641e8782c1c0a4b9a26cd1358a18a10dce06670368f0583413d39,0x672376e1ed70d6b86d5c3b4218b20c9907d903d0f0548b10bd905ac82db4,0x97192d8c97a24b3089d2722b2d2f158b45c2a6b43c160d0702929981ce46,0x694335c21ca10ed2b1e0b06827ae0b5b05ad71a76623ce11a508fd386c13,0x72c83e6419320f42acb331b388fd38769c364e1cb20f99064c83d0a8b9c3,0x6b20bd0f068381492c82f43c1a0e05254302e24eccc6ce23f4e1da70d938,0x4836148c4ec4274223d811ed20d6906bab109d088f6047b4835a41aeb641,0x3a2c1e640f82749189d884e8447b023da41ad20d856213a111ec08f6906b,0xbd0b068381492c82f42c1a0e05255305988f4c46a62393118988f8b06c58,0x148c4ec42742235811ed20d6906bab109d088d6047b4835a41aeb6416b20,0x1e640f82749189d884e8446b023da41ad20d856213a111ac08f6906b4836,0x2b168b855968782c1a0e05256305988f4c46a62393118988f9b06cd83a6c,0x36b61b5ae34ecc479c235a11fa70d8272e325b192f44966113a4e4535a5e,0x70ed386c9c3b641f320c9907a151738ed6866b843b421da563c160d04f5c,0x64702625c49d998d9c47e9c3b4e1b270ed907cc832641e855966636711fa,0x1893c311e430d99074c832641f0545a1e0b0683815d68782c1a0e0525348,0xb00b5805b514ca8a6e113b089e45651893c311e430d99074c832641f0555,0x292c315a282f8166c0b38c69ca34db8865c434481ac7a3c13a7022fa417,0xa8b8117d20bd805ac02dc2266113c8a6b43c160d0702bab24343c160d07,0x588f2586cc832641d320d5207c1555624f2c4792c366419320e9906a903e,0x1a0e0525962b4d05f06cd836758d3b469b710cb886a903d8f478274ac49e,0xc83554e24f1c4791c3e641b320e99064c835168782c1a0e057535c68782c,0xbe059b02ce71a728d36e219710d63d13a4e24f1c4791c3e641b320e99064,0xe24f3c4793c36641f320e99064c83515971a1e0b0683815d638af14168a0,0x6cef1a768d36e219710f63d13a5e24f3c4793c36641f320e99064c83555,0x9f9906cc83a6419320f53a1454d11a1e0b0683815d678af34169a0be0d9b,0x83d4e85154447450e7887c38361c1d0e0c870785034281e854274d453aa2,0xf231b918ec8c66463d231a918e48c73c43d0a84e9a0a7e641b320e99064c,0xcc9c7a4e35271c938e7887a1509d3414fcc836641d320c9907a9d0a2aa88,0x323c1e340d1a06a1d09d2c88e641b320e99064c83d4e8515e4e37271d938,0x18a563c1609f1cc0e641b320e99064c83d4e8515d343be21f1e0d8f07478,0xc711a388c4c472423e181b0c0f42a13a3d818c934649f0c4d8627e18370c,0x36891ec08d6047b4835a41b13a246d123d811ac08f6906b483626980c0eb,0x1d12]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00122_2 : (verifyStream 30 27 22 0x2000000000000000200000000000000100000000000000001000000000000000080000000000000804000000000000000100000000000000008000000000003000400000000000040020000000000002024000000000000101200000000000000890000000000000840800000000000042040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x12000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0x13fff 0x2fff 0x34d40c2ca207185185103081000081001 0x130005122481ca24b283103084 0x5404502cf38d309207185 cert30_00122_2 0 0).isSome = true := by decide +kernel
def subatlas_00122 : List AtlasEntry := [pat_00122_0, pat_00122_1, pat_00122_2]
set_option maxRecDepth 200000 in
def subcov_00122 : List Nat := [0xc20400348d189a8a868381356268381415c72381314d6a3812d5c7234129,0x9207185103081001d240626a2a1a0e04d544d24503ce34c2ca2481c61440,0x1551349140f38d30b289207185103081002d551349140f38d30b28]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_00122 : (verifyCover subatlas_00122 11 16 0x100000000000000008000000000000000400000000000000020000000000000024000000000000001200000000000000890000000000000840800000000000042040000000000002802000000000000140100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0xffff 0xfff 0x3ff 0x207185185103081000081001 0x2481ca24b283103084 0x2cf38d309207185 subcov_00122 0 0).isSome = true := by decide +kernel
private theorem no30_00122 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_00122.1 → j < pat_00122.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_00122.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_00122.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_00122
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_00122 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_00122
  simp only [subatlas_00122, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00122_0) ok30_00122_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00122_1) ok30_00122_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00122_2) ok30_00122_2

theorem init_00202 : buildInit pat_00202.1 pat_00202.2.1 pat_00202.2.2 = some (0x10000000000000001000000000000000080000000000000004000000000000000200000000000000020000000000000024000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x3ffff, 0xfff, 0x3ff, 0x2081c6145187103081000081001, 0x24929028b303103084, 0x2d13ce349207185) := rfl
def pat_00202_0 : AtlasEntry := (21, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,12),(5,13),(6,11),(6,14),(7,10),(7,15),(8,16),(8,17),(9,10),(9,11),(12,18),(13,19),(15,20),(12,11)], [])
theorem init_00202_0 : buildInit pat_00202_0.1 pat_00202_0.2.1 pat_00202_0.2.2 = some (0x800000000000000020000000000000001000000000000000010000000000000001000000000000100080000000000000004000000000000800200000000000040820000000000000124000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x1fffff, 0xbfff, 0x1bff, 0xf34c2081c6145187103081000081001, 0x5004d224929028b303103084, 0xb3002d13ce349207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00202_0 : List Nat := [0x8234ca1cc4a39130e0514a8234ca1cc4a39130e0505a5135289f46a38151,0x1a2ae0c7a0639031dc48ce247a8235411a0b4a26a513e8d45c2615154d0a,0xb088947e337719bd8cdcc66f8142aaae0c7a0639031dc48ce247a823541,0x9d00cc806752235a21cd10e24078140a508946a923f681bb40eda066d03c,0x74191a0d5107da036d01b088946a92376819b40f82c1c0aaac067c033601,0x35911d650cc2a2520052261a23b8b44a39190b070281353050c82875243c,0x9418480f029cd491aa48ec886ed033681fd00ee806aae3b1b1d8ea6c7a36,0x3d411aa08d32862e839894722614118ccd644752239a218d10ea887f283b,0x463443f941dca0c2407814e71f8d8fc753e3d1f1ec88d6446e1512910149,0x589d14a80a49ea08d504699431741cc4a39130a29c667b2235911d488ca4,0xbb40eda066d03c0aab90d6c86b1ad1b568cab47e14370a1d850cc287f303,0xe0a1b050e82864143c74191a0f5106a883761128f5246a923f681]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00202_0 : (verifyStream 30 16 21 0x800000000000000020000000000000001000000000000000010000000000000001000000000000100080000000000000004000000000000800200000000000040820000000000000124000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x1fffff 0xbfff 0x1bff 0xf34c2081c6145187103081000081001 0x5004d224929028b303103084 0xb3002d13ce349207185 cert30_00202_0 0 0).isSome = true := by decide +kernel
def pat_00202_1 : AtlasEntry := (22, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,12),(5,13),(6,11),(6,14),(7,10),(7,15),(8,16),(8,17),(9,10),(9,11),(12,18),(13,19),(15,20),(12,21),(13,11)], [(12,11)])
theorem init_00202_1 : buildInit pat_00202_1.1 pat_00202_1.2.1 pat_00202_1.2.2 = some (0x1000000000000000800000000000000020000000000000001000000000000000010000000000000001000000000000100080000000000000004000000000000808200000000000240020000000000000224000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x800000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3fffff, 0xbfff, 0x3bff, 0x30f34c2081c6145187103081000081001, 0x5004d224929028b303103084, 0x2d53402d13ce349207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00202_1 : List Nat := [0xe1f870d83815938f1a8235411a650e62d1c8a2b5046a8234ca1cc5a39141,0x6cb835cee5029a23adb930cc9863243e5c1b2e0d73b940a6a8b8645c3f8,0x5f0e37871d130c8986d9434ca1e650d14a4051d6c8eb6e4c332618c90f97,0xec7b22359119de0c6f07fa037d019854945c322e1fa60dd307b28360e057,0xb8645c3f8e1fa60dd306c1c0b6be1c6f0e3a2619130d328799434151d8c8,0xb378dac463412094a8fc647e3d911ac88d6f063783ff01bf80dc2a489428,0x27a31d5ee4cd7267de33b1d1ade0c6f078970d84c2ecb12d9896dde376f1,0xc43f941dca0d25a8235411e650d3286d1c8a2948069c594e2f92c960d048,0x3d621ab10fe5077283496910d4887e4837241ea20f02d2d911ac88f5886a,0x1c8a098597bcb309a9efc4d7e27ade356f1d640cb206513a18ccf6446b22,0x7a883c0b4b6446b223de21af10fe5077283492911a8235411e650d3286d,0x59032c81b44e8e333d911ac88f7886bc43f941dca0d25a4435221d920cc9,0x5256286a08d504799434ca1b47228a61e5ef2cc27a7bf135f89ef78d7bc7,0x54991f3c299a14cf28669433aa21d855591f3c299a14cf28669433aa21d8,0x50cd28675443b0a4ae50d419aa0cd48c62463aca1e7e0d3f07e203b10198,0x7e0fcc07660370a9323e78d334699e50cd28675443b0aab23e78d334699e,0x647cf2a669533ca19a50cea887614964a1a8335419a938c49c75943cfc1a,0x8958eb2879f834fc1fa80ed4076152647cf2a669533ca19a50cea8876155,0x34a19d510ec2aac8f9e74cd3a6794334a19d510ec292d1435066a83352b1,0x96a0cd5066a5e312f1d650f3f069f83f701db80fc2a4c8f9e74cd3a67943,0x640d63413a7858dc2c7616330b1f8c8ec64732232911a4a8d8cab0682412,0xd30d864d249389f0b86c2616d521ac90d73f13f0a1b850ec2866143f1819,0x34924e27c2e1b0985b548eb2475dfc4eebc7e34371a1d8d0cc687e703d89,0xb6619b30d829499c37c4ebe27d5e3aaf1fc666e333b19998ccd8a9491c19,0x352a9d8ac7a2d1a8944e8a013f1f1b8f8fd986ecc3]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00202_1 : (verifyStream 30 22 22 0x1000000000000000800000000000000020000000000000001000000000000000010000000000000001000000000000100080000000000000004000000000000808200000000000240020000000000000224000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x800000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3fffff 0xbfff 0x3bff 0x30f34c2081c6145187103081000081001 0x5004d224929028b303103084 0x2d53402d13ce349207185 cert30_00202_1 0 0).isSome = true := by decide +kernel
def pat_00202_2 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,12),(5,13),(6,11),(6,14),(7,10),(7,15),(8,16),(8,17),(9,10),(9,11),(12,18),(13,19),(15,20),(12,21),(13,22),(15,14)], [(12,11),(13,11)])
theorem init_00202_2 : buildInit pat_00202_2.1 pat_00202_2.2.1 pat_00202_2.2.2 = some (0x20000000000000001000000000000000800000000000000020000000000000001000000000000000010000000000000001000000000000104080000000000000804000000000004800200000000000240020000000000000024000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x8000000000000000800000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0xffff, 0xb3ff, 0xd30f34c2081c6145187103081000081001, 0x50f4d224929028b303103084, 0x3805950002d13ce349207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00202_2 : List Nat := [0x30f8341457032d819740cb2065e050272e4c5b262e9316498b6ae04b5028,0x61d130c89875de0d0505c5c362e1d170c8b87b20360b2b8986c4c3a26191,0x6e1d0f05834120af34887c383e241b120e89064483b041b48e31fc4c362,0x170c8b86c1c0a0575c4c36261d130c89879190a0a812655135409f8a0c54,0xc4c3a2619130d560791b0c8515c5c762e3d171c8b8fa1515101c5c362e1d,0xa1019080e9006dac149b884f8906c483a2419120f58072c03b201b0b8986,0xe251b128e894644a310518620ea3c140b2b88474883c381a1c0f8406c203,0x9190a0a44662623e2e1b170e8b8645c3d821b580eac069203c0a05a8e213,0x22e1b070281652971c5c362e1d170c8b86c1c0a0595c4c36261d130c8987,0xb2239911d0549c0cb6065d032c8197a04b5025b5763812d7170d8b8745c3,0xe04b4a647170d8b8745c322e1b0702815d746ada35751ab28d58c42f6446,0xd46aca356b10bd911ac88e644741527032d819740cb2065c812c4096d5d8,0xdc6c6e3a37191b8f53a15244a1c5c362e1d170c8b86c1c0a0595d1ab68d5,0x66c4b3a259912ceb389766c5633118f0583412094ba816d40baa059502f8,0x36316b18b98c58c62f89]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00202_2 : (verifyStream 30 15 23 0x20000000000000001000000000000000800000000000000020000000000000001000000000000000010000000000000001000000000000104080000000000000804000000000004800200000000000240020000000000000024000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x8000000000000000800000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0xffff 0xb3ff 0xd30f34c2081c6145187103081000081001 0x50f4d224929028b303103084 0x3805950002d13ce349207185 cert30_00202_2 0 0).isSome = true := by decide +kernel
def pat_00202_3 : AtlasEntry := (23, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,12),(5,13),(6,11),(6,14),(7,10),(7,15),(8,16),(8,17),(9,10),(9,11),(12,18),(13,19),(15,20),(12,21),(13,22)], [(12,11),(13,11),(15,14)])
theorem init_00202_3 : buildInit pat_00202_3.1 pat_00202_3.2.1 pat_00202_3.2.2 = some (0x20000000000000001000000000000000800000000000000020000000000000001000000000000000010000000000000001000000000000100080000000000000004000000000004800200000000000240020000000000000024000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x4000000000000000800000000000000008000000000000000800000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7fffff, 0xbfff, 0x33ff, 0xd30f34c2081c6145187103081000081001, 0x5004d224929028b303103084, 0x5950002d13ce349207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00202_3 : List Nat := [0x32f52a9c0a04e4c0cba0659032f52a9c0a04e502872593c160d0483813d,0x6824165785c3a150f05834120b09c3a150f05834120b0b8196c0cba0659,0xb86cec36661b3e8b46a25190a320a0f0b8742a1e0b0682416538742a1e0b,0x397a954e05027289438cc6c663a3319198fc4c6e263b1319898f42a4f0d9,0x584e1d0a8782c1a090585c1cb60e5d072c8397a954e05027260e5d072c8,0xb9050785c3a150f05834120b29c3a150f05834120b2bc2e1d0a8782c1a09,0x8dc5c762e33171e8549c85f642fd217c90bfe42f7217d90bcc85fd528a04,0x4d622799034c81d0702813948b195e0b0682412971b8d8dc746e32371f8b,0x15554e1cc436621f510da8875443e0b0682ca60f95cb65d2a978ac5496c4,0x4e562f3d411ed70d6b87f1c35421e6c0d3606c1427511da88fc562d8742a,0x9a647310d9887d4436a21d510f82c1a0b8b6226b113cc81a640e4341c0a0,0x10fa886d443aa21f058341666894f32269913dd61aeb0e90872b03f8f050,0x6484d242711b0e8542c1a0a4b6626b313cc81a640e8381409ca658e621b3,0x41426d70d6b87d5c36ae1d8583c1a0a4ac70c909a484e2361d0a85834155,0xcc4f32069903508868381409cac5e6cd23a6919348f6b86b5c3cd81b0783,0xa4b8176c0bbc05da02ec94474a239c21d210f290694834b81b12c90d989a,0x41566911d488f218b10c5d8742a1e0b05696546484d242761d0a8782c1a0,0x8542c1a0a6b6a26b513cc81a640e8381409caa58c909a484ec3a150f0583,0x5c36ae1d8583c1a0a6a470c919a48ce6361d0a85834159648cd246731b0e,0x9868381409cac5e6cd23a6919348f6b86b5c3cd81b078341426d70d6b87d,0xda02ec94474a23ac21c210f2b0695834b81b12498da89ad44f3206990370,0x18b30c5d8742a1e0b0529258648cd246761d0a8782c1a0a6b8176c0bbc05,0x6b713cc81a640e8381409cac58c919a48cec3a150f0583415a6911d488f6,0xa0a4a670c919a48ce6361d0a85834155648cd246731b0e8542c1a0a4b6e2,0xe6cd23a6919348f6b86b5c3cd81b078341426d70d6b87d5c36ae1d8583c1,0x8c21d210f290694834b81b12690db89adc4f32069903508868381409cac5,0xe0b0539354648cd246761d0a8782c1a0a4b8176c0bbc05da02ec94474a23,0x5d56ae05025ac919a48cec3a150f058341566911d488f218b10c5d8742a1,0x1e8b46a251c8a2a880f0b86c3a150f05834120b29c361d0a8782c1a09059,0x1c8a2ae80e855b42aea15650ab8815f420da106d128d0702813a6442fe2f,0xe8d5b46aea35651ab8815f420da106d128d0702813a6442fe2f1e8b46a25,0xbc7a2d1a89472282cca67e2f1e8b46a251c8a33080f8bc7a2d1a89472282,0x35128d070274ba21a15750ab2855cc0afa306d18368d44a341c09d2888f8,0xf8bc7a2d1a8947228c68d5d46aca357302be8c1b460da]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00202_3 : (verifyStream 30 21 23 0x20000000000000001000000000000000800000000000000020000000000000001000000000000000010000000000000001000000000000100080000000000000004000000000004800200000000000240020000000000000024000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x4000000000000000800000000000000008000000000000000800000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7fffff 0xbfff 0x33ff 0xd30f34c2081c6145187103081000081001 0x5004d224929028b303103084 0x5950002d13ce349207185 cert30_00202_3 0 0).isSome = true := by decide +kernel
def subatlas_00202 : List AtlasEntry := [pat_00202_0, pat_00202_1, pat_00202_2, pat_00202_3]
set_option maxRecDepth 200000 in
def subcov_00202 : List Nat := [0x85103081000cb30725939148b0483813d5c72321c0a04d571c8c87028131,0x9449038c2881840800e59a2e39190b0702813151349140f38d30b2892071,0x38d30b289207185103081002ce3c5c7232160e05026aaa89a48a079c6985,0x165544d24503ce34c2ca2481c61440c20400f59551349140f]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok_subcov_00202 : (verifyCover subatlas_00202 11 18 0x10000000000000001000000000000000080000000000000004000000000000000200000000000000020000000000000024000000000000002800000000000000c10000000000003000800000000000084040000000000004802000000000000300100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x3ffff 0xfff 0x3ff 0x2081c6145187103081000081001 0x24929028b303103084 0x2d13ce349207185 subcov_00202 0 0).isSome = true := by decide +kernel
private theorem no30_00202 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G) (hle : Fintype.card V ≤ 30) (g : Nat → V)
    (ginj : ∀ ⦃i j⦄, i < pat_00202.1 → j < pat_00202.1 → g i = g j → i = j)
    (gadj : ∀ e ∈ pat_00202.2.1, G.Adj (g e.1) (g e.2))
    (gnadj : ∀ e ∈ pat_00202.2.2, ¬ G.Adj (g e.1) (g e.2)) : False := by
  have r := buildInit_sound (by decide) ginj gadj gnadj init_00202
  obtain ⟨sp, hsp, g', ginj', gadj', gnadj'⟩ :=
    verifyCover_sound ctx subatlas_00202 _ _ _ _ _ _ _ _ _ _ _ _ _ g r ok_subcov_00202
  simp only [subatlas_00202, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00202_0) ok30_00202_0
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00202_1) ok30_00202_1
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00202_2) ok30_00202_2
  · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g' (buildInit_sound (by decide) ginj' gadj' gnadj' init_00202_3) ok30_00202_3

theorem init_00212 : buildInit pat_00212.1 pat_00212.2.1 pat_00212.2.2 = some (0x100000000000000008000000000000000400000000000000020000000000000024000000000000002800000000000000c10000000000000802800000000000044040000000000002802000000000000110100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0xffff, 0xfff, 0x3ff, 0x207185187103081000081001, 0x24928528b203103084, 0x2cf38d309207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00212 : List Nat := [0x22c1a09e953d1c8b068272f4dc7234131546838135616a3812d657234129,0x14d38dae5cc6d0c3c581e680f12c14148c0c9a4e25c2c1a0e05056998b47,0xe580d2c06c1c0aab6516b28b4c85b882f4341c0a696516990b7105e86838,0x360e05b4a9d3cc11a608fa706d383a9c1e4583413d74e8da74753a3f0c1,0xe8e5b472f4026a0139009d620cb106e1e0a33a746d3a3a9d1f860f2c0696,0x381b07029ab009f2592e1f0b068282a1e3d37158b4722c1a0989c656632b,0x36701c900f02cad039a81cea7473443d381b0702bad039a81cea7473443d,0x1466c42d6217a8935449b890cc4863083f0e0554c123d3a1f920de207ce0,0x5a39150b06827a4c35b0d2f61c6b0e31631c990db1065883e301b180f52e,0x41d420fa954f4782c1393432f68e6b4739329f8d0dc687b13551016998f4,0xd8dc6c772239a21ec60d6307415d78d8dc6c772239a21ec60d6307414d68,0x9389f0b85834141711ed88f7e8e37471db28e4c86d8832c41b8782c14678,0x9aa115e8d2d4697a19350c9f058292d1a5a8d2f4326a193e0b0524e34725,0xb3335999f990dcc86588370f05828cf2e1b970f5386a9c3fa21bd10f6406,0xee087e3839841b0585d1a368d1d468ee087e3839841b0555334702cd8167,0x8e20dc3c160a3390c7c8a36451b448d89073083b601e05a5d1a368d1d468,0x1d4e8ee087e383b841b055573439cacce57d0cb6865e80cd406720339631,0x1b448f89077083b601e05a5d3a369d1d4e8ee087e383b841b0585d3a369d,0x539cacce57d1cb68e5e80cd40672033b6318e20dc3c160a3391c7c8a3645,0x39c41e8c0f82c15d680cd406774439c41e8c0f82c14d54e0a9d8ac742a13,0x87052d8297b1e358f1d990e7106d8832c41f380d9c07e146680cd4067744,0x6370b1cc88ee887b38359c1d0575e16370b1cc88ee887b38359c1d053563,0xe9c0f82c14d60e1c43b621dfa78dd3c72ca3b321b620cb107e1e0b0519e1,0x41f380d9c07e146681cd40e77443bc41e9c0f82c15d681cd40e77443bc41,0x1b1dc88ee887b38359c1d053593870d2d8697b1e358f1d990ef106d8832c,0xca3b321b620cb107e1e0b0519e36371b1dc88ee887b38359c1d0575e3637,0x3444ea227f4ba7c2e1e0b05151486a553d1e0b04e5c47b623dfa78dd3c76,0x9a19350c9f85c3c160a4aa90f189b8c4fc3c6e1e39491fa30dd187c160a7,0x6b103716864d4327e170f058292d109a884e38c7388374c47c2e1e0b051,0xd941aca0f32069903c881f880dc406ece051b028f4446a223cca1a650f62,0x36306b183]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00212 : (verifyStream 30 29 16 0x100000000000000008000000000000000400000000000000020000000000000024000000000000002800000000000000c10000000000000802800000000000044040000000000002802000000000000110100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0xffff 0xfff 0x3ff 0x207185187103081000081001 0x24928528b203103084 0x2cf38d309207185 cert30_00212 0 0).isSome = true := by decide +kernel
theorem init_00222 : buildInit pat_00222.1 pat_00222.2.1 pat_00222.2.2 = some (0x1000000000000000080000000000000004000000000000000200000000000000240000000000000012000000000000002800000000000001410000000000001080800000000000084040000000000005002000000000000280100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x1ffff, 0x1fff, 0x3ff, 0x81c6146147103081000081001, 0x920928b28c2c3103084, 0x3103ce349207185) := rfl
set_option maxRecDepth 200000 in
def cert30_00222 : List Nat := [0x6b8558d454381316251361c0a6a4b7158e46825ac4e05028acac97229129,0xe628790835881cc40d74a0539029a844ea361d0d05658958d454341c09ca,0x6a103b101b0a494740a3a111ac50e628790835881cc40d7540a3a111ac50,0x3654c60d43072183f141d8a0e6206a103b101b0943072183f141d8a0e620,0x860e4307e283b141cc40d42076203652860e4307e283b141cc40d4207620,0x858341c0a7166a794934a49c524c29272a23b341ac72341c09b249898c1a,0xcb01a580e2c061603c4d]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_00222 : (verifyStream 30 17 17 0x1000000000000000080000000000000004000000000000000200000000000000240000000000000012000000000000002800000000000001410000000000001080800000000000084040000000000005002000000000000280100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x1ffff 0x1fff 0x3ff 0x81c6146147103081000081001 0x920928b28c2c3103084 0x3103ce349207185 cert30_00222 0 0).isSome = true := by decide +kernel
theorem init_02022 : buildInit pat_02022.1 pat_02022.2.1 pat_02022.2.2 = some (0x20000000000000000800000000000000080000000000000002000000000000002400000000000000120000000000000014000000000000110100000000000000c08000000000000c0040000000000001402000000000000280100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x1ffff, 0x1fff, 0x3ff, 0x91c7146146103081000081001, 0x920830a38a2c3103084, 0x40b3cc349207185) := rfl
set_option maxRecDepth 200000 in
def cert30_02022 : List Nat := [0x14c924f070281455472341c09eaa391a0e04e575c4a27a262cae4523612d,0xe170e04f4a386a553d168d45c261492a7a2d1a8b84c292acb2493c1c0a05,0x8aa487b1035881f480da4075203692898f9187b2435921e8702a2f8bc723,0x133fb19bd8ceb2065903f0b86c3c1209b344c6a263e461ec90d6487a1c0a,0x7d2036901d480da4a263e461ec90d6487a1c0a69478f8bc723e170e04e43,0x819640fc2e1b0b06826cd131a898f9187b2435921e87029aa921ec40d620,0x31a898f6486b243cc41e8702a29943e2f1c8f85c3813d044cffc66fe33ac,0xc1e460f6206b103e901b480ea406dad131a898f6486b243cc41e8702d2d1,0x1c0a6a8502261f090d848794434a218c20fa206ca032501d900d595243ac,0x203a901b6b44c6a263d921ac90f3107a1c0b2b44c6a263d921ac90f3107a,0x1e510d28861083e981b280c94076403565490eb3079183d881ac40fa406d,0x86b243cc41e8702d2d131a898f6486b243cc41e8702a2c9418987c643632,0x32501d900d595243acc1e460f6206b103e901b480ea406dad131a898f64,0x6a263d921ac90f3107a1c0a6b450a261f290d948794434a218c20faa06ca,0x79183d881ac40fa406d203a901b6b44c6a263d921ac90f3107a1c0b2b44c,0x3a15094b8987ce436721e510d28861083eb81b280c94076403565490eb30,0xafc1e6e0f3e8b46a251d0a868284a8f85c361e0b0682413554d1b55ae272,0x4d5682bf0f9b87cfa2d1a894742a1a0a12c68a8f85c361e0b068241354a0,0xe8539a2635131ec90d64879883d481aa40f429ca262a3e170d8782c1a090,0x344c6a263d921ac90f3107a9035481]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_02022 : (verifyStream 30 25 17 0x20000000000000000800000000000000080000000000000002000000000000002400000000000000120000000000000014000000000000110100000000000000c08000000000000c0040000000000001402000000000000280100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x1ffff 0x1fff 0x3ff 0x91c7146146103081000081001 0x920830a38a2c3103084 0x40b3cc349207185 cert30_02022 0 0).isSome = true := by decide +kernel
theorem init_02222 : buildInit pat_02222.1 pat_02222.2.1 pat_02222.2.2 = some (0x80000000000000002000000000000002400000000000000120000000000000028000000000000001400000000000002810000000000000140800000000000088040000000000002402000000000000500100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0xffff, 0x3fff, 0x3ff, 0x1c51851c6103081000081001, 0x2482482ca2ca303103084, 0x34c3cd389207185) := rfl
set_option maxRecDepth 200000 in
def cert30_02222 : List Nat := [0x7ac815d472341395472341395d713d13549723413151723212d4d7129129,0xf5206a903b0d05459883d481aa40ec34151644afa3c160d04f5d1e0b0682,0x83f0f0565a923cc41ea40d520761a0aab3107a9035481d8682aad491e620,0xee31b718eb8c65c63ccd1a668c9887e9b0d0509dcc36e61d730cb987b8]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_02222 : (verifyStream 30 16 16 0x80000000000000002000000000000002400000000000000120000000000000028000000000000001400000000000002810000000000000140800000000000088040000000000002402000000000000500100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0xffff 0x3fff 0x3ff 0x1c51851c6103081000081001 0x2482482ca2ca303103084 0x34c3cd389207185 cert30_02222 0 0).isSome = true := by decide +kernel
theorem init_22222 : buildInit pat_22222.1 pat_22222.2.1 pat_22222.2.2 = some (0x24000000000000001200000000000000280000000000000014000000000000000a00000000000005010000000000000280800000000000014040000000000004802000000000000240100000000000002090000000000000114000000000000008a00000000000000450000000000000032, 0x0, 0x7fff, 0x7fff, 0x3ff, 0x6147185103081000081001, 0x920920730b28b283103084, 0x38d30e349207185) := rfl
set_option maxRecDepth 200000 in
def cert30_22222 : List Nat := [0x30761a09eb330761a09eb2057d139627826ad815c84c5b02b9096b928129,0x806aab2c1ec20f5806aae2e1d960f6107ac03515960f6107ac03516ac8f3,0x94ea4a65253d581f8782826929d494ca4a7ab03f0f0505c5c3b2c1ec20f5,0x30fa886d443aa219510fc3c1466c60fa306d183a8c19460fc906d2e929b4,0x5253ec61b6]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem ok30_22222 : (verifyStream 30 17 15 0x24000000000000001200000000000000280000000000000014000000000000000a00000000000005010000000000000280800000000000014040000000000004802000000000000240100000000000002090000000000000114000000000000008a00000000000000450000000000000032 0x0 0x7fff 0x7fff 0x3ff 0x6147185103081000081001 0x920920730b28b283103084 0x38d30e349207185 cert30_22222 0 0).isSome = true := by decide +kernel

private theorem graph_context {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v = 3)
    (no3 : ¬ cycleGraph 3 ⊑ G) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G) : Context G := by
  refine ⟨cub, ?_⟩
  intro l len nd adj close
  simp only [List.mem_cons, List.not_mem_nil, or_false] at len
  have large : 3 ≤ l.length := by omega
  have cp := W3PentFlat.cycle_of_ring G l large nd adj close
  rcases len with h | h | h | h
  · exact no3 (h ▸ cp)
  · exact no4 (h ▸ cp)
  · exact no8 (h ▸ cp)
  · exact no16 (h ▸ cp)

private theorem even_order {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have h := G.even_card_odd_degree_vertices
  simpa only [cub, show Odd (3 : Nat) from ⟨1, rfl⟩, Finset.filter_true, Finset.card_univ] using h

theorem cubic_pentagon_lower32 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v, G.degree v = 3)
    (no3 : ¬ cycleGraph 3 ⊑ G) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G)
    (has : cycleGraph 5 ⊑ G) : 32 ≤ Fintype.card V := by
  have hgt : 30 < Fintype.card V := by
    by_contra! hle
    have ctx := graph_context G cub no3 no4 no8 no16
    obtain ⟨copy⟩ := has
    let f0 (i : Nat) := copy ⟨i % 5, Nat.mod_lt _ (by decide)⟩
    have hf0_inj : ∀ ⦃i j⦄, i < 5 → j < 5 → f0 i = f0 j → i = j := by
      intro i j hi hj eq
      have val : i % 5 = j % 5 := congrArg Fin.val (copy.injective eq)
      simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using val
    have hf0_adj : ∀ e ∈ initFiveEdges, G.Adj (f0 e.1) (f0 e.2) := by
      intro e he
      simp only [initFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> exact copy.toHom.map_adj (by decide)
    have r0 := buildInit_sound (by decide : 5 ≤ 64) hf0_inj hf0_adj (by simp) initFive_ok
    obtain ⟨pat, hpat, g, ginj, gadj, gnadj⟩ :=
      verifyCover_sound ctx fastAtlas _ _ _ _ _ _ _ _ _ _ _ _ _ f0 r0 ok_cover
    simp only [fastAtlas, List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no30_00000_adj1 ctx hle g ginj gadj gnadj
    · exact no30_00000_adj2 ctx hle g ginj gadj gnadj
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_00000_indep) ok30_00000_indep
    · exact no30_00001 ctx hle g ginj gadj gnadj
    · exact no30_00002 ctx hle g ginj gadj gnadj
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_00012) ok30_00012
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_00022) ok30_00022
    · exact no30_00102 ctx hle g ginj gadj gnadj
    · exact no30_00122 ctx hle g ginj gadj gnadj
    · exact no30_00202 ctx hle g ginj gadj gnadj
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_00212) ok30_00212
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_00222) ok30_00222
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_02022) ok30_02022
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_02222) ok30_02222
    · exact verifyStream_sound ctx hle _ _ _ _ _ _ _ _ _ _ _ _ _ g (buildInit_sound (by decide) ginj gadj gnadj init_22222) ok30_22222
  obtain ⟨m, hm⟩ := even_order G cub
  omega

end W3Fast

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 :=
  fun _ G _ _ cub no3 no4 no8 no16 has => W3Fast.cubic_pentagon_lower32 G cub no3 no4 no8 no16 has
