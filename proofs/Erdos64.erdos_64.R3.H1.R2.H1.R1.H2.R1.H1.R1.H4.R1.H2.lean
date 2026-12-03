import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H4.R1.H2`

Closes all even cubic orders up to `N = 28` avoiding `C4, C8, C16` using 960-bit
bitmask certificate streams (355 words across 44 chunked leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,7)]
def x0 : List (Nat × Nat) := [(6,7),(6,8),(5,6)]
def r0 : AtlasEntry := (10, e0, x0)
def p0_0 : AtlasEntry := (18, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,14)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 28 31 p0_0 [0xdf24a82818140e5507ca836541d640ed097614a3491c04bd345b012df417e68ba825aeb4d16c04b7d05f9a2ea096bad221bcd0fc887c160e05554587010f4d06c0437d01f9a0ea086b2d221bcd0fc887c160e0555b4135a09e404f22a2da25ad12f2096893d30b08e5378fc4c3d168d4504e1c0b47a34131,0xa529f470ca3065193e8f3946c9a3e4d1e068d149346d04d68279013c8a8b0d279fa388618430c9f47c4c34941b130c997f433fa1fe44f6896b44bc825a24f57f473fa3ed0bd685f902fd69c9aa0e021e9a0d8086fa03f341d410d64050390c1f060d1a06c18386918c5c2dce861b430ea187c7c363e1cfa4,0xa836445b2a0eb206a249a3c2e168f468262f0b85a3d1a096b5026a8139425c2c8c1646284bf209b904e2294a7d1c430c21864fa3e3e1b1f0e7d26f92553e0e1c160e0b27c1f060d1a06c18386918c5c2d491229f4710c3086193e8f8f86c7c39f49be4945953aaa1c2c8c16465543e541b2a0eb207684bb0,0x22eb646c88ba5a1e270d455b236445d2d0f1386a289a284c64263ce51a728fd7c6ebe364d1f268f03469ca1319098f39469ca3f5f1baf8d9347c9a3c0d1a2b68a6b453c541f830d1506e0c3c809b0968a78a83f061a2a0dc1879013616c4ad6257e92be031ba4ad80c7613d7222f9506c88b6541d640d45c,0x2f19a68cd3a489ed0ad6857902b449eb96c6cb63e4e1b270e9d27719c92ab647c0936049a846ea126a2e049b024d423750935148d142632131e728d39478e434721a842f421781a3b8a731c868e43c301d268d0c06b413c1c1b091c878603a4d1a180d68278383616308d18478723a489a1c8f0607313d72,0x9478e434721a842f421781a3b8a333c869e43c701ed04d1c0749a3c3c1b093c878e03da09a380e93478783616708d38478f234791d244f0e07713d7222d91175b23ada1e2f0d44c88bad91d6d0f1786a299a0a706a743c711a388f1a07c1834681b060e1a46316263a0d1d0749a3da09ad04f2026c165320,0xa09ad04f82c1c4a25a8e3c7202d9017b42b5a15b84c389449e9a836541bf431ed06dd0c6b41be4b25a9c80f6407ed0bd685ee532e351a727a831a07c1834681b060e1a473118aeb1a07c1834681b060e1a473118acb2d07cac34b41b2b0ead2771ac92b958696836561d5a4ee3592550d142632131e728d3,0x41ed04e9346b413c809b0594c80bce69a734f685749135a15e40af127ae5b1b2d8f9786cbc3af49dc6f24ae059d6c8d8166a11ba859a8ab646c0b3508dd42cd455346ad0d56878d03e0c1a340d83073118ad156078d83e565a360d95975a43b0b12eb0e405b202f6856b42b7098712893d3504ca827245bd,0xd7e260e4b57168344c1b068c996600b2ce62678503b499ed04d0a06b4138911985753133c281da4cf682685035a09c488cc2ba4261e150e728685438481e1f0d8484839bf1fbe0edf06ef836461e068d15349bc2a1f818d0a86e0633d24e06a2bc1abd0f3c469e23c681f060d1a06c18386918c5899e834f,0x3a269a0c0f03867a920de0c0e184744d34181e070cf5c88bba11b222d945793035144e18a034501c280f8046c023a811b0642d45409ed08d68473423f209b904ea127114960a0f918682836461e653319257226d9137c964e2564c89be4b2712b279c286864343c2a1ce50d0a870903c3e1b12a9c654e3a4,0x49ed08d68477423f249b222dc927902bc8a915027b4235a11cd08fc826e413c805c4555a76353b1d1a4e1d27c1a360d1c64957643e091b048d42375123597048d8246a11ba891aca4707061e1a4d0d26b0f3f479da3cf8346e8f360d1dc49984834241a728f1c8748ab4721e068ee29a4391c906f06070c2,0xb1c7a4f8347469360d1c6495c163bb21b058d42375163595d90d82c6a11ba8b1acaa703061e1a4d0d26b0f3f479da3cf8346e8f360d1dc49984834241a728f1c8748ab4721e068ee28a4791c906f0e071c234381d134f07867a920de1c0e38468703a269e0f0cf5c88b6445dd08d94579703514ce0bb2354,0x54132a09c488fd057b4137415ad04f2027315e5340eaa078d03e9a1f060d1a06c1836150f0d343c681f060d1a06c1838691f85848693c741f530d1d06d4c3d349dc495b41b5a0de406f12893d58e0bb235459ed08d6847c88bf259dd08dc967902bd8a915027b4235a11cd08fc826e413c805c4525a76353,0xd13e109b344d8426b643612d04f9a27b01b6689ac06f3037195d7344f6036cd13580de606e32bac591f222f8436c88b610dad08d44f581c93a07d34369a1e340f83068d0360c1f8589c88be12db222d84b7d930b6545d3036981c690f1b073a03f215a360dc85789665180c80bda0dad06f203661c4a24f5,0x4f4763e3ce41e390f37c76483a731e068d151cd3d835d934d60d7986bc49eaab0e4b2712b23061a8e8e46c78e939349e2d8f8346c1a3a389a6498a3a391f1e320e49078be34721d198f03468a9269c334f6056b02bcc15a24f5c964e256525814d4d48a72453b411a4d4f03d140b4722cce381b1c0ed087c,0x847e4137209c4525b4235a11cd08fc826e413a813c9622acdb21ad90e6c87c0236011d408e42d2da11ad08e6847e4137209c962292aa40c027b4235a11c622e6847e4135409b904e22acd151a8a8e45478e43c549b0f8d874781a3452521c964e256460c353d1d8d8f3d279b63e0d1d9a4d83474f13cc931,0x6d90d6c873643e011b008ea047216a6a70d5387a7138861e0a0f9386c9c391b1931ed0db21ad90e6c87c0236011d408e42d2da11ad08e6] = true := by decide +kernel
def p0_1 : AtlasEntry := (19, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,14)], x0 ++ [(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 28 23 p0_1 [0x35109f204d9027968b70986229c6a8086069f034701cfa0df487c160985844f834fa1a364f83070d2360c1e87e2b227c1a7d0d1b27c1838691b060f43f1557304d9827b2135909e4544b3021a4d1b57c1a360d1b87c2d1e0b04948dabe0d1b068dc3e168f05824ad085a842d13c160d8515d170b47c34131,0x32c21f0582e16510d0f1607c3c361e1a134d1606b150a4886878b03e1e1b0f0d09a68b0358a84f5c80b6405e842d42178944a89c88d485aa42d13d170b47c262a18190c0d1c073e837d21f0582616253e0c9f068d93e0c1c348d8307a1f8ad32c01409b504ca827cc136609ec84d642791510b04f6d17a21,0x5e9137489f169d8b4fc13954b14603a701e380d0d068e034b41f0582d4a391d3c8f1e47c3c361e1a134d1e4694d33d7204d9027ca136509f058272a1634216a10bc4f45a28960a285016d90b2c85f202d9017a10b5085e2512a41c35b91acc8d7c86bd4b5aa5ad90d7ca6b65359b16a02181e380d0d068e0,0xa5a0f82c16a55c8f09a78f23e1e1b0f0e9e468f234a699eb9026c813e509b284f82c13960b15a83c341e380e70874e034341a380dc2d4f871e5a0f1e47c3c361e1a5a0d1e46f0e33d7a44dd227c5a762d3b04e562c52a0f0d078e03a701ce10d0d068e0370b53e0c79283c791f0f0d878692834791bc18cf,0x6834701a780f82c16a67c8f09a78f23e1e1b0f0d09a68f234f919ea6708f01fa18f8386c1c37431c480e8d0672836a4720f0f87cc136609a1f0f642744c32699a8a4708701fa18f8186c0c37431d1a0e240632836a4320f0787cc136609a0f0e8986b2132699a89e70e8b47c25aab01e1a0f1c074e034701,0xe1e1b0f0d09a68f236d05a532788913ce11f09a78f23e1e1b0f0d09a68f2372a52244f3847c269e3c8f8786c3c34269a3c8cf523c7682e905784d3c791f0f0d878684d34791dc528d3c7058272cf01e1a0f1c0686834701a780f82c16a67c8f09a78f23e1e1b0f0d09a68f234f919eae70cf01e1a0f1c068,0x4e10f0d078e034341a380f82c170b7309a78f23e1e1b0f0d09a68f233d7682f09a78f23] = true := by decide +kernel
def p0_2 : AtlasEntry := (21, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(11,12),(12,20),(13,9)], x0 ++ [(10,14),(16,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 28 14 p0_2 [0x1b268d35dca36e51ecf8f9346c9a3457340d9a07e9649c99a07e9649ca4481669bc18ce0c759132c89ed22f80c6c063ec898c5282d5379199c8cf6927c233b981b08cf9046aaac819640fc7877743ec81aeb9946cca3d8f1f268d93469ae651b328f63c7c9a364d1a2b9a06cd03f4f24e4cd03f4f24e4f24,0x1351e2a4f9346c9a318a2ada066d03c541f830dc186ba934189a0fb227c0636031a4a4d062683ec89f018d80c67ada2dad16f92c9392d16f92c93950902cd378319c18eb2265913da45f018fb226c063189f05aa6f2333919ed24f8467c8236119dcc0d5559032c81f9f0fb20777435d7728db947b3e3e4d,0x5a13ac89c690ed4db234b0da29ad14d7487e1e0b05759606d20f6847b2235a11ac88c6906c2da29ad14d7487e1e0b0575b4535a29ae90fc3c160acb4256a12bd8e8542aa5095ec742a155785c2b9250b43cb45e2c8fae939749f425ea12f729974aa5525b50cda87d903e4c1b260dc261693930cc98726a3,0x9cc18e60de407e4137209fa792c93a4e60c7306f203f209b904fd3c9649d2270da41ed08f6446b42359118d20d85b4535a29ae90fc3c160ad36907b423d911ad08d64463483666d21f684fb227] = true := by decide +kernel
def p0_3 : AtlasEntry := (21, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(11,12),(12,20),(13,15)], x0 ++ [(10,14),(16,14),(13,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 28 10 p0_3 [0xa0e059564133209f028d81472843a851dc585e4537229ca12ec261a8a89c0c66063f209d904cc827b263d031ac98d40c674e1c1ec78d63c776a363d19344d35c383d8f1ac78eed46c7a32689a2b930f4d2764c3cd46aa2a1230a07c983a691b260e6231557260e9a46c983988c555cdc3b749b370f733125,0x5980ccc07b443d081ad10d42072803c821b52c8066403f0a1e848dc2872c83a0e05998685980ccc07b443d081ad10d42072803c821b4ac8066403f0a1e848dc2872c83] = true := by decide +kernel
def p0_4 : AtlasEntry := (21, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(11,12),(12,20),(13,17)], x0 ++ [(10,14),(16,14),(13,9),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 28 11 p0_4 [0x80edd07ba435d21f0582d4c301dba0f7486ba43e0b05858603b741ee90d748725e0b05a98607b743ee91d748fc562b2b4c0caa30b274d23e4c1b260d42315961718603b741ee90d7487c160aeb0b274d23e4c1b260d4231596164e9a47c98364c1a8462aac2d5f370d9b87e170ae495cdc366e1f85c2b925,0x30637231e180edd07b2235911f0582dc99198c8cf8386c1c3c611db34dc3313d4c80c6406e413d34dc590ead07c1609d2278c301dba0f7486ba43e0b05758603b741ee90d7487c160b730b274d23e4c1b260d42315561] = true := by decide +kernel
def p0_5 : AtlasEntry := (21, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(11,12),(12,20),(13,18)], x0 ++ [(10,14),(16,14),(13,9),(13,15),(13,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 28 10 p0_5 [0xa0e059564133209f028d81476843a851dc585e4537229da12ec261a8a89c0c66063f209d904cc827b263d031ac98d40c674e3c1ecf8d67c7c7a3bb519344d35c783d9f1acf8f8f4776a32689a2b930ec987a693cd46aa2a1231a07c98364c1d348e6231557260d93074d23988c555cdc366e1dba4f737125,0x5980ccc07b443d081ad10d42076803c821b52c8066403f0a1b850d42476c83a0e05998685980ccc07b443d081ad10d42076803c821b4ac8066403f0a1b850d42476c83] = true := by decide +kernel
def p0_6 : AtlasEntry := (21, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(11,12),(12,20)], x0 ++ [(10,14),(16,14),(13,9),(13,15),(13,17),(13,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 28 23 p0_6 [0xd21dba0d7487c160b531c07ba43b741ae90f82c1616380f74876e835d21c9782c16a6381f748f6e875d23f158acad3032a8c6c9f260e9a46c983d08c56585c6380f74876e835d21f0582bac6c9f260e9a46c983d08c5658d93e4c1d348d9307a118aab1b57cdc366e1f85c2b9257370d9b87e170ae495334,0xcc80d8a06c1395090f241aa64e63273e1e1b0f0f38476cd370dc52932731939f0f0d87879c23b669b86e27a99398c9cf8786c3c3ce11ec89ed9a6e1b8a5264e63273e1e1b0f0f3847b227b669b86e27a91e31c07ba43b741ae90f82c15d6380f74876e835d21f0582dcc6c9f260e9a46c983d08c5558e03d,0xcadd21f08cd8466ba43f0f057531d8e854231596c742a118aca478dcf85c2b9253c38ce1c63683534189a0e9a87b48be071b038ed2264d434a0da8d4d4626a398f1ec78f8f46c7a318f1a686d46a6a31351cc78f63c7c7a363d18c78d152c83e061ccc0d8186b0c3594a10f8a0732036281b05552843e281,0xa81e830d6a06b803696e80fd207e4437221ae80e82ca9a41ed20f8446c2231a41b097487e1e4f0592ba98ec742a118acac78938189c0fb406da03e281cc80d8a06749c818e40f28469423e541b2a0ec2a4a1c26907b483e111b088c6906cadd21f08cd8466ba43e8b47c2c493226907b483e111b088c6906,0x8f845e31e3464911cd036681d330f9d0794236741a8a870dd25f08ed8476ba4bf4ae9ba869943dc71f8f0f3286b8e36a5728f9c8731e3d8f1db28c63c68ac2e37497c23b611dae92fd2ba92c263b1d0a8462b29aed74aa51a9eb7007b403da81e830d6a06b8036a6e90d7487e1e4f0592bcc3437007b403d,0x5039901b140ce4e403b201ed04e6606b413e0b732c869643b209f140e6406c503556590d2c876413e281cc80d8a06d4a9c328469423e2a1cc82d8a87615150e131d8e854231596cc0d6606e403e791f900d9e46dcd901ac80e9507c5039901b140ce5f1e3e721b390e952731e318f1a33e3c7ce436721cc7,0x4d4733e3d9f1f1e8d8f4633e34d0da8d4d4626a399f1ecf8f8f46c7a319f1a2ad907c0c3d861b030e6606b2b421f140d8a07320360aaad087c5036281cc80d8272a122448cb21a590ec827c5039901b140d5996434b21d904f8a07320362819cbc806e403b201ed12e6606b44bc4b52a70cb21a590ec827c,0x81cc80ce939031c81ed08d6847ca836541d85494384d20f6907c22361118d20d95ba43e119b08cd7487d168f8588f644d20f6907c22361118d20d95ba43e119b08cd7487e160aea63b1d0a8462b2d8e854231593d21b9f0b85724a78719c38c6d06a6831341d350f6917c0e3b489b038c9a867c1b51a9a8c,0x585c6e92f8476c23b5d25fa574f584c763a1508c56535dae954a35496e00f6807b5035a81a830d7006d4dd21ae90fc3c964b05798686e00f6807b5035a81a830d7006d2dd01fa40fc886e4435d01d05953483da41f088d84463483612e90fc3c964b057531d8e8542315959212f031781f280d9407c50362,0x2a1c263b1d0a8462b2d981acc0dc807cf236791f900db9b2035901d2a0f8a06c50399019cbe7c7c6436321d2a4e67c633e3464ba1f8c86c6439b43f08bda44e8c7a238a06c503a661f3a0d9d07b4235150e1ba4be11db08ed7497e95d3750d7287b863f3e1ee50d70c6d4a651f190e67c7e1e3be518cf8d1,0x12373e170ae495b6435b21d904f8a06c5039901ab36c86b643b209f140d8a073203397900dc8076403da25ad12e6607896a54e1b6435b21d904f8a06c50399019c9c8076403da09ad04e6607c16e6d90d6c876413e281b140e6406aadb21ad90ec827c5036281cc80da95386d08d6847c54362a1cc82ec2a,0xd47d6a3eba47f2f14f59606e90d7487e1e4f0592c1614c763a1508c575c598ec742a118ac9eb0dcf85c2b925168ac1a46dd232e91e84ad425731d8e8542315a0da8d4d4626a3a689f1e8d8f464d1368f4514c823e411f030f6186c0c35861aeb64c7a0635931a818d83c1556c98f40c6b2635031b078272a,0x2c2d911ed22f6476b23b5911ca782dcdd23ed47d6a3eba47f2b15259606e90d7487e1e4f0592c1614c763a1508c575c598ec742a118aca4b0ca11a508d16471423e141c640d850661526508d28468b238a11f0a0e3206c28330a91ca0dd21ae90fc3c9e0b2582c2d911ed22f6476b23b5911ca782dcdd23e,0x90d7487e1e0d4582ca9b037486ba43f0f0582c296a1cd20f6907e02370118d20e62dc96a5ee90d7487e188f0582cadd21ae90fc3c160b0a2c098ec743c550b1462babac263b1d0a8462b2da11ad08d36473423e141b0a0e320661526d08d68469b239a11f0a0d8507190330a91ca0dd21ae90fc3c9e0b258,0x549bdd21ae90fc3c164b52678aa4d9526f7486ba43f0f2782d489e263b1d0a8462ba7ae263b1d0a8462b2dd21ae90fc3c160b337486ba43f0f0582ccd3237017b40bd025a812d7017c964a326c8dc05ed02f4096a04b5c05f25929c8b237486ba43f0f0582c2b6a1cd20f6907e0a370518d20ee2dcb6a5ee,0x1901b064ce9858342c1c330f830e320b60c3d84c2a4a1c22c098ec742a118aeb6447b413da89ad44d64479148b737417e90b5d05b86c261f09eaa856542bdd21ae90fc3c9e0b2582d489e24b898ec742a118aeb7417e90b5d05f86c2614a6e82fd216ba0bf0d84c2948a43748eba47f0d84c3e5e29eaa936,0xdd21ae90fc3c160b137487b51b5a8dae90fc3c160b337487b50b5a85ae90fc3c160b534c8db037487b51b5a8dae90fc3c160b337487b50b5a85ae90fc3c160b536c8d3032c0c701a380e6d0664131901f064e1506c1933a6360d1b06320be0c3c330d830f6130a928709b030c0686038b419904e1507c193,0x37486ba43f0f0582c4dd21ae90fc3c160b134c0] = true := by decide +kernel
def p0_7 : AtlasEntry := (22, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,14),(12,21),(13,9)], x0 ++ [(10,14),(16,14),(11,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 28 10 p0_7 [0x1227b3035981cca0d80c799c33d396195434aa1f260d9307a1596544d2a27c9a364d1d8514a3431919e0c0d06076d23e6c1b360dc26150ad1c98664c3ca89a544f9346c9a318f4535e603d301a980eca06e0c35d7270f06068303b2a1b018d25c9c3c181a0c0eca86c0633d60b2d0597c8c36461f8495138,0x96af8b57fd2e9e4b24e5518328c1e1c0d0e07cd83b691b360cc3a16672f0eb5065a83c381a1c0f80c765433d5468ca34786cb4365f230d9186e1254ce195434aa1f260d9307a1593930cc987ca93ca89a544f9346ca9364d18c6c29ce541e540d2a0735036541f980d858913d981acc0e6506c063cce1a4b,0x1b2039c518e28f6547a0a35951a828ec2d4cc81cc14c60a7b553d059ad54d4166a22829e640e60a63053daa9e82cd6aa6a0b3d8ab24d0795434aa1f018d80c731189e92a0] = true := by decide +kernel
def p0_8 : AtlasEntry := (22, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,14),(12,21),(13,15)], x0 ++ [(10,14),(16,14),(11,12),(13,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 28 8 p0_8 [0x239a840ee2dc6a1d950ef9a76cd3be11db08ef92c9697227d913ee532f0583c9649c9a8a65453f435ba1af68a6b453e0b05a9c82b6415ed02d6816e130ea5527a91c30a068503e4c1d348d93073118aeb0a068503e4c1d348d93073118acb25069283e561d5a4d958759989292507cac3ab49b2b0eb33125,0xc827a8735439fa1cdd0e7e4737] = true := by decide +kernel
def p0_9 : AtlasEntry := (22, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,14),(12,21),(13,17)], x0 ++ [(10,14),(16,14),(11,12),(13,9),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 28 10 p0_9 [0x1f0582c2c983a4c1e9a4fc98764c3a946abab921cd8666c3e241b120f1a268d13e6d1b368c629cf301b980f0c068603be81b8f0d95e3037181e4c0d26077d4360f1a4bc606e303c981a4c0efa86c1e33d389193034981d348f9306c983508c5649303a691f260d9306a118acb259692cbe561b2b0fc2e125,0x81d84c3313e4641c320fcd3f669fc509ead0765329d2278c381a1c0eac07cac39a41b2b0c6906ca4381d580f9587348365618d20d9586034301d5a0eb48716a3e0b0575b8335c19e4c0d260754d3f0cc4f9b9075c83f34fd9a7f1427ab41f94e913c6180d0c075683ad21c5a8f82c1612180ead075a438b5,0x118330c19e4c0d260754d3c1] = true := by decide +kernel
def p0_10 : AtlasEntry := (22, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,14),(12,21),(13,18)], x0 ++ [(10,14),(16,14),(11,12),(13,9),(13,15),(13,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 28 8 p0_10 [0x81b91cee2dc6a1d950ef9a76cd3be11db08ef92c9697227d913ee532f0583c9649c9a8265413f43dba1ef6826b413e0b05a9c80b6405ed0ad6856e130e25127a79c31a068d03e4c1b260e9a473118aeb1a068d03e4c1b260e9a473118acb2d069683e561b2b0ead2759b89292d07cac36561d5a4eb37125,0xc827a8735439fa1cdd0e7e473d] = true := by decide +kernel
def p0_11 : AtlasEntry := (22, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,14),(12,21),(13,19)], x0 ++ [(10,14),(16,14),(11,12),(13,9),(13,15),(13,17),(13,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 28 10 p0_11 [0x1f0582c2cb83a5c1f930f4d2764c3e946abab921cd8666c3e241b120f1a268d13e6d1b368c628cf701bb80f1c068e03f1e1df40d95e7037381e5c0d2e07c1e3bea1a4bce06e703cb81a5c0f83c77d433d389197034b81f260e9a46c983d08c5649703e4c1d348d9307a118acb2d9696cbe561b2b0fc2e125,0x9f230e61873cb81a5c0ea44f54d3c381d84c3713e48f18f034781cd20f9587560365618d20d948f039a41f2b0eac06cac31a41b2b1c068e03ad21d5a0e6d47c160aeb70e6b873cb81a5c0ea9a7e1b89f370e6b873cb81a5c0ea44f54d3f0dc4f923c6380d1c075a43ab41cda8f82c1612380eb48756839b5,0x8c39861cf2e069703aa69e1c0ec261b8] = true := by decide +kernel
def p0_12 : AtlasEntry := (22, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,14),(12,21),(13,20)], x0 ++ [(10,14),(16,14),(11,12),(13,9),(13,15),(13,17),(13,18),(13,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 28 13 p0_12 [0xb381e5e0d6577034381e334ec7079703495dc0d0e078cd3b1c1e5c0cf53382c70f9d26e6c33361d5a4d059763a3e461b230c624c2c95d520f4256a12b18aa6c29a1427b40fca07f5483da1fec8fd647f903f456980d4c076703c741e4e0d6573034181d8e0f19a79303495cc0d06076383c669e4c0cf5138,0x9b0a3d051ac28d4147d1c0b0b68a7b2535a29ac94f20a7e1596c94d68a6b253c829f8565b42bd085ad0ad4217902b556d02f4256b40b5095e402d455382c70f9d26e6c33361d5a4d0d97c8c3b1d1b230c624c2c95d520f4256a12b18aa6c28a1427b40fca07f5483d91fad0fd647f903f4d6b80d5c078e83,0x4ef27990b528a8da15e842d6856a10bc815dc4e2aad049ac24d41279893e4da4d2dcda25ec92d6896b24bc825dc4e2a2da15e842d6856a10bc815a15555586c1cf40e6b0735039dc503915d681cd60e6a073b8a0722bada1dec8ed6876b23bc81dacb423ea11fc49cb6827b2135a09ac84f202669fcbe57,0x69a4d4d2763a331d1e3a4eb3e1709334d26a693b1d198e8f1d2759f0b8498f246d0af4216b42b5085e40aee271556d04f6426b4135909e4] = true := by decide +kernel
def p0_13 : AtlasEntry := (22, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,14),(12,21),(13,21)], x0 ++ [(10,14),(16,14),(11,12),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 28 13 p0_13 [0xb781e5e0d658703bb81e734ecf0797034961c0eee079cd3b3c1e5c0cf53382cf0fbd26e6c33361e0b2ead2767a3e461b230c624c2c95d520f4256a12b18ea6c29a1427b40fca07f5483da1fec8fd647f903f456980d4c076f03cf41e4e0d658303b981d9e0f39a793034960c0ee6076783ce69e4c0cf5138,0x9b023d011ac08d4047f1c0b0b6827b2135a09ac84f2027a1596c84d6826b213c809e8565b40bd095ad02d4257900b556d0af4216b42b5085e40ad454382cf0fbd26e6c33361e1b2ead27c8c3b3d1b230c624c2c95d520f4256a12b18ea6c28a1427b40fca07f5483d91fad0fd647f903f4d6b80d5c079e83,0x4ef27990b52aa0da15e842d6856a10bc815dc4e2a2d049ac24d41279893a4da4d2dcda25ec92d6896b24bc825dc4e2aada15e842d6856a10bc815e15454586c1cf40e6b0735039e06e3915d681cd60e6a073c0dc722bada1dec8ed6876b23bc81dacb423ea11fc49cb68a7b2535a29ac94f20a679f4ba57,0x69a4d4d2767a333d1e7a4eb3e1709334d26a693b3d199e8f3d2759f0b8498f246d0af4216b42b5085e40aee271516d04f6426b4135909e4] = true := by decide +kernel
def p0_14 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,14),(12,21),(13,22),(14,9)], x0 ++ [(10,14),(16,14),(11,12),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20),(13,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 28 11 p0_14 [0x24d9a86a093517bc0f0a868543c481d8d0d755ca3c5f1a2f8f9b46cda34d5728f17c68be3e6d1b368d1522410a0de2c671639a45e150d0a87c16360b1e244c62941c49b9a0ccd07d903e6a1e824d9a86a0935179c0f0a868543b1a1e240d754ca3c4f1a278f9b46cda34d5328f13c689e3e6d1b368d14f24,0xd903d949e824d6526a093511824c58e6d8932c49f640f6527a0935949a824f22ac736199b0ecd4762634289f368d9b4631455340f0a068503f161b8b0d756683c2a1a150f82c6c1634959a0f0a868543e0b1b058cf542410a0de2c671639a45e150d0a87c163c489b058c627c1c49b9a0ccd07d903e6a1e8,0x244e55062a83c2a1a150f82c6c1633d6244e55062a83a913e150d0a87c16360b1a5312272a831541d489f0a868543e0b1b058cf523c4e473e170928b0c75a832d41dc80f64c7a0635931a818f82b495418aa0ecd07854342a1f058d82c67aa9226407c123d891b048d6247215d7048f6246c1235891c8575,0x6244e55062a83c2a1a150f82c6c1634a6] = true := by decide +kernel
def p0_15 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,14),(12,21),(13,22)], x0 ++ [(10,14),(16,14),(11,12),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20),(13,21),(14,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 28 23 p0_15 [0x2035a01ac80f2006cada11e840d6846a103a261e0502c2e631b318f90c6c863b0e0575c8336419f28cd9467895944e145032281e940d4a07cd83b691b360e63b16a1ca0f05068283e461d1a4d9187598c92bd0c6e863f231b918d422761c0ae9d0c7e4637231a844ec3815d734cd9a67c2336119e2564f38,0x8d90c761c0aeb9066c833e519b28cf12b299c29a064d03d681ab40f9b06cd83b691cc762d43b41e1a0d0d07c8c36461d1a4eb319257a18dd0c7e463d089b918ec3815d3a18fc8c7a1137231d8702bae699b34cf8466c233c4aca47008c18e60cad26e5abc165a0b2f9186c8c3acf85c24cf0c1b860f6807b,0x5ad02d6417900ba894545b40bd095ad02d4257900b4aaaaab0d831e818d60c6a063b0a4702bad031ac18d40c76148e0575b433d919ad0cd646790335950e013831dc195a4ddb5786cb4365f230d918759f0b8499e18370c1ed00f6406b4035901e400d95b423d081ad08d420744c3c0a0585cc636631f21,0x3815d6818d60c6a063c8d8702bada19ec8cd6866b233c819acaa70db49ada4ee74673a3e749c67c2e1266da4d6d2773a339d1f3a4e33e170931e48da05e84ad6816a12bc805d44a2aada29ec94d68a6b253c829d64b3616a5151b40bd095ad02d4257900ba894555a0135809a804f3027d9bc9e5b9b40bd9,0x7a4e33e1709336d26b693bbd19de8fbd2719f0b8498f246d02f4256b40b5095e402ea251516d14f64a6b4535929e414eb259b0b52aa0da05e84ad6816a12bc805d44a2a2d009ac04d40279813acde4f2dcda05ec82d6816b20bc805d44a2aada05e84ad6816a12bc805e55454586c18f40c6b0635031e46c,0x60ad39a874d43f1e1b8f0eb986c7836149a8ecd47e383a651f1e8d8f469a9351d9a8fc7074ca3e3d1b1e8d155240e08dc0466023b901ca10f8a0732036281b0569cd43a6a1f8f0dc7874cc361c1b0a4d4766a3a651b8e0f8746c3a34d49a8ecd474ca371c1f0e8d87468aa121e48396da4d6d2777a33bd1f,0x74a83f0b1b858d2553c6c80d33072843acc1f140e6406c5035a2640e349f5a4fe2a1b150fdaa2cc89f2a0e9507e16370b1a4a8788d21d690f8466c233f0b8782d48d21d690f8466c233f0b8782cae44db226f6331d0a8584c89bd8cc742a16148f119acf85c24a1c31b818cc0c72843b901f140e6406c503,0x40e6406c503594e02f8a87280b62a1ec6c38958ab2c8172843e281cc80d8a06b2a2c36b35d2a94f51a03ad01fa40dd207e4437221d05b9b4839a41f348d9a47c2236111b4ab487e170f2782c9656c663ed76e8542c2c1e3640699839421d660f8a0732036281ad132071a4fad27f150d8a86ed556e44f950,0x119808ee4076843e281b140e6406c15a7350e9a87e7c373e1f0e0e9986c29351d9a8eb946e783e1d1b0e8d3526a3b351d728dcf07c3a361d1a2a848912334969a4b8d25fa5d2cccc25a612f63c7e38371c1f45629c8b22c8172843e281cc80d8a06b29c05f150e5016c54358d8713b1525561640b9421f1,0xc67aa24234875a43e119b08cfc2e160b5234875a43e119b08cfc2e160b2b9136c89bd8cc742a1613226f6331d0a8584f48466b3e17092870c6e0633031da10ee407c5036281cc80d82b4e6a1d350fcf86e7c3e3c1d730d8526a3b351f9e0eb947c7a363d1a6a4d4766a3f3c1d728f8f46c7a345549038237,0xf910dc887416e6d20e6907cd236691f088d8446d2ad21f85c3c964b0595b198fb5dba150b0b090d901a660ed0875983e281b140e6406b44c81c693eb49fc54362a1bb555b913e541d2a0fc2c6e1633d5521b2034cc1da10eb307c5036281cc80d6899038d27d693f8a86c543f6a8b3227ca83a541f858dc2,0x1a808f82c159466b3e17092a848cd25a692e3497e974b333096984bd9f1f9e0dcf07d178a722c8b205da10f8a06c5039901acaf017c54362a1ca02d6361c4ec5495585902ed087c5036281cc80d65780be2a1b150e5017b1b0e2562acb205da10f8a06c5039901aca8b0dacd74aa5494680eb407e9037481,0x565b263d031ac98d40c6c1e0acaa488cd67c2e12568a8d454722a3e1d1b0e8fa2d14e68a8d454722a3e1d1b0e8fa2d14568b0d4587320be2a1ca92f8706c3836e68a8d454722a3e1d1b0e8fa2d1456970d4b87cb03b685d6d4e7a47c78363c1b12a889a226407b223d011ac88d4047c160acb6447a023591,0x109b084fc2e1e0b05a9c88b64459876331d0a8594f60466b3e17092b4d46a6a39351f1e8d8f46d1e8a734d46a6a39351f1e8d8f46d1e8a2b4d86a6c3b905f350ed497c78363c1b734d46a6a39351f1e8d8f46d1e8a2b4b86a5c3e581d6d4eda171d23e1c1b0e0d894444d117203d931e818d64c6a06360f0,0x2e1e0b05a9180bac05f882dc417a04b5025e25391686c663e572e878aa162b2b2c0d8cc742a1611902e3307c063d831b018d60c761e0ad38bb198e8542c2ab023306640be011ec08d8046b02390f0569c5d8cc742a16151811a43ad21f084d8427e170f0582d4e445b222dc3b198e8542ca930234875a43e,0x8d21d690fc2e1e0b05a8c80be505b282f6331d0a85993683202f9416ca0bd8cc742a16645a1b198e8542c28d21d690fc] = true := by decide +kernel
def p0_16 : AtlasEntry := (22, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,14),(13,9)], x0 ++ [(10,14),(16,14),(11,12),(11,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 28 7 p0_16 [0xaa8314b1bc58ce2c75983e0b1ec58d82c6b163f499d856830536ca99654f32069903daa9e842d6aa6a10bb0a8b39869cc38481f260d93078a23d0b0b9546caa34549f268d93478a93b0a6b9546caa34549f268d93478a93b0a2ab207b2b3d059acacd4166aad959e82cd6566a0b355] = true := by decide +kernel
def p0_17 : AtlasEntry := (22, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,14)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(13,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 28 27 p0_17 [0x675163b0acb6827f16378b1f20cea2c7615952d0fc166e0b3a259aaa2682bc1abd0f3c469e234281f260e9a46c983c281cc5899e834f41c268f6826b413c809b0594c80bce69a734e1227b42b5a15e40af1292e4b1b258f97875e9365e1de6624aa591f02cf4216c0b3a859aab8167a10b6059d42cd54f34,0xb96c6cb63e5e1b2f0ebd2779b892ab647c0b36059a842ea166aae059b02cd421750b35548d14f4327a1e4c0e1a474d23e4c1b260f0b26a16a53d0c9e8793038691d348f9306c983c2c9a859564e33271e4b2d0b57cbc365e1e16afc2e1251938f259685abe5e1b2f0f0b57e17092a9607b413f8b1bc58f90,0x6d5f2f0d97878dabf0b849465e3cb65a36af9786cbc3c6d5f85c24aad81fc58d6826f163e419d458ec2b2f8b1ad04de2c7c833a8b1d85655b43f059b82ce8966aa99a0af06af43cf11a788d1a07c98364c1d348f1a07316267a0d3d0709a3da09ad04f2026c1653202f39a69cd38489ed0ad6857902bc49e,0x767a3e661b330c62e1263e34cf1a7e0d35a15b834e89a771515180d0c076f03cf41e0e0d75c3039181d9e0f39a783034970c0e46076783ce69e0c0cf4c833f06bb835e89af7539455153453d0c9e8797038691f260e9a46c983c6c9e85a94f4327a1e5c0e1a47c983a691b260f1b27a1655978ccbc796cb4,0x565b42bd085ad0ad4217902b516d0bf421eb42f5087e40bce545424e0dcd8666c3e5c1d5a4f998767a366618c7c24c7c699e34f6857e0d37069d134ee2a2a701a380f3d076f03c3c1aeb8e072703ce69d9e0f0e0692e381c9c0f39a76783c3819e99067e0d7706bd135eea729aa12306e6c33361f260ead2,0xda07ec83d681eb20fc807dd4ea72da15e842d6856a10bc815e55454586c08f4046b0235011c8723815d6808d6046a02390e4702bada09ec84d6826b213c809acb4216a10bc6aab6827b2135a09ac84f202679d4aa579b033d019ac0cd4067c1c8b0b6837b21b5a0dac86f2037e9596c86d6836b21bc80dfa,0x35071acb6407b2e3d071acb8d41c6b27495ed5cf4216b5735085aa92703561a4d0d2767a333d1e7a4fc2e1ac9330d268693b3d199e8f3d27e170d6498f246d0af4216b42b5085e40aee271516d04f6426b4135909e404ed269d0b51ca0da15e842d6856a10bc815dc4e2a2d00dac06d4037981ba0d84c2dc,0xca01f870f4226e1c3c8f0702bc4281a2c8e28470b23e049e842d812750935134a0d52c752834141f230e8d26c8c38c92916479423f239b91cd421771556590f81c6c0e3a871ac9e703049e640d32068cc38c81eca4f4126b2935049a935546aaa34e41eaa4d0a27cfa367d1d8514b49bd901ecb8f41c6b2e,0xd0d07c8c36461d1a4e324a4d91ed08fc8e7a10b7239dc555b643e071b038ea1c6b291c0a9c69e9320c1aa60ea597a5ab4165f230d9187e1709314c66cc03cb01fc70de38791e0e0574cb4345a1b20af90e6c873a939dc5548b43920dc2d0fc126e093a249a8b2d07e0e37071d138d651383380d9026b433,0xf1a7a4c8706ab83ab65eb6ad0d97c8c36461f85c24c5319b700f6c07f1c378e1e4783815d36d0d3686c82be439b21cea4e7715526d0e48371b43f049b824e8926a2db41f838dc1c744e3594ce0de036409ad0cf6807e1c370e1a844f23c1c0af11a069b239a11c6c8f8126c0935085d424d44d68355b1d5a,0x67a9a80cb87618330c1d660e1d2761a3e7e1b3f0dc24ca1c190e0e86072303b0c1e134f06067a8a836827b2135a09ac84f2027615d6c14f40a6b0535029e614dd3c9d0ad34056b02b5015d2712c2da15e842d6856a10bc815fc55545c6d04f6426b4135909e404ec2bada15e842d6856a10bc815aaa8702a,0x36a2b1c36827b2135a09ac84f20276130d65a9a0335819a80cf3066a1fcbe5695686d04f6426b4135909e404ec261acb4b4216a10ba49270aa2da19ec8cd6866b233c8199e7d2e95a6c08f4046b0235011d4702c2aa80cb87638331c1d6e0e1d27cfc3b0d1b3f0fc24ca1c190e0e8e072703c269d860f0e0,0x4a12f8a17320b6285aa632c95d516139a784d3be53319bcf85c24ae285cc82d8a16508354b2575c5039901b140ca116c1593c9072da09ec84d6826b213c809c844361d8b136827b2135a09ac84f20269190cc575b2135a09ac84f20269190cc575b45bd085ad16d4217905b6caab6837a10b5a0da842f20,0x39901b422d82b291225097c50b9905b142f52a964af39017c5439505b150d9017b158a15598da3a731a368f34c7d168a331b474e6346d1e698fa2d14e491195455712843e281cc80d8a06e160acb9017c5439505b150d90179148e5549d9a36cd1d098e2cc7d168a33b346d9a3a131c598fa2d14e491185,0xd1e698fa2d1466368e9cc68da3cd31f45a29c7a232a8aae2d087c5036281cc80dc2c1597202f8a86c80b62a1ca82f2291caa93b346d9a3a131c598fa2d1467668db34742638b31f45a29c7a230a0b425f142d8a17320b54c6592baa2c2734f09a77ca663379f0b8495c50b6285cc82da106a964aeb8a06c5,0x196b0cb60acb8197b0cb6065ac32d82b2a9223379f0b849428436c119608f6447a0235911a808d83895a4488e8a072503f061b830d0d06c16148a0e8a8725438489f018d80c6929141d150e4a870913e031b018cf54245a12f8a16c50b9905ea552c95e7202f8a86c80b62a1ca82f62b142ab31b474e6346,0x82dc417a04b5025e25391684f48e1a47f198e878aa162b2b2c09e91c348fe331d0a85851a43bd21cf10e1887c9e0b2582d49e91c348f8bf198e8542c2930234877a439e21c310f93c164b05a93d238691f17e331d0a8584f60466f3e17092bb986dcc36405f202f6a67a10b5a99a842d48e913e065ec32d8,0x4f48e1a47f198e8542cc9e91c348fe331d0a8598f644f48e1a47f198e8542c28d21de90e78870c43e0b05a9180bbc05d8] = true := by decide +kernel
def p0_18 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,9)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 28 19 p0_18 [0x73203d951e828d6546a0a3614e40f6aa7a0135aa9a804fc2a4d901cc80f6547a0a35951a828d99b2079903eca9f414eb2a75053b536c8d2827207b553d009ad54d4027e1596581b2039901eca8f4146b2a35051b0a7207b553d009ad54d4027e1594e40f6aa7a0135aa9a804fc2a2f4ba74bc952b24e4e24,0xc83f1e1d8f0dc78764c364c1b2b9946cca3f1c1d328dc707c9a364d1a6b9946cca3f1c1d328dc707c9a364d1a2b9a06cd03f4ba792726681fa5d3c9393c9122831141b1a0f1a868d43e031b018fc27c914188a0d8d078d4346a1f018d80c7e13e48a8c4546c6a3f5f1e5e0ec98697839351a32a7891e3640,0x67728db947e783ae51b9e0f9346c9a34e6991dc836e41f9f0ecf86e7c3e4c1d930d95dca36e51f9e0eb946e783e4d1b268d35dca36e51f9e0eb946e783e4d1b268d15cd036681fa5d2c9393340fd2e9649ca448e641b320fc78763c371e1d930d9306cce651b328fc7074ca371c1f268d93469cd3239906c,0x4f259272b1239986ccc3b261d330d1447c98364c1b324d4626a3b241d320d1527c9a364d1a734c8e661b330ec9874cc34511f260d9306ca935189a8ec9074c834549f268d93469a935189a8ec9074c834549f268d93468ad911ac88fd3c9649c96447e9e4b24e54247720db907e7c3b3e1b9f0f930764c36,0x496308f06070c234181f018d80c7313d7a5d3c9649ca270f0b8495dcc36e61e288eb98764c3e4c1b260d9926a31351e2a4eb9076483e4d1b268d39a647730db9878a23ae61d930f9306c9836549a8c4d478a93ae41d920f9346c9a34d49a8c4d478a93ae41d920f9346c9a3456c98d64c6e9e4b24e4b2637,0x362c19857957032b81f5c0f2e0770634b81c950cf55444d11e974f259272b685e1c0e36a68703e51dd188d9476e130e85799c23c381c708d0e07c0636031dc5259c23c381c708d0e07c0636031dc4f53387a5d3c9649ca5a17830385a9a0c0e0c47ca1b650db84c2a15e6308f06070c234181f018d80c731,0x222416120bc905e288e54968a23e4c1b260da98a934549f268d9347d14518d8edab75b43cb81f30ad98573543e5b1b2d8d597063ae11e5c0f0b87170342e1cd50cf59441858eb6876d5bcb81f302d98171543e4b1b258d595c23b831e5c0f0b87170342e1c550cf584455c0cae079703b685a5c0e5a47c58,0x6cc3aca9d714f2b0715839aa1fc24de126a4c549da26d1527c9a364d1f453594462a4d1527c9a364d1f45148a839661c714cb2a7858382c1c550fe026f0135262a4ed1168a93e4d1b268fa29ac549a2a4f9346c9a3e8a2b088d505aa82f15268a93e4d1b268fa29cd903ac81f15268a93e4d1b268fa28aaa,0x315268a93e4d1b268fa29cc549a2a4f9346c9a3e8a73098c941a4a0e9e464f23e1e1e3c8de0c68f23e0319f2a98c549a2a4f9346c9a3e8a293507] = true := by decide +kernel
def p0_19 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,15)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 28 19 p0_19 [0x944a49c78a9a194d0f2a8719434aa1d240f0786c4aa719538e134f898392d5a260e2506c9a32639802cb3ca81da4cd2a07b4135a098c4cf2446615d6540ed2669503da09ad04c6267922330ae9498795438ca1a550e920783c3612920fd7076b8375c1f330c6bc789a3456550d2a87e16370b18d26d2493c,0x85b342f8416c20bc498512aac181a0c0f0b072a0342c1f00ad80579a43c4b32ac06405ed06d6837901b30e251292aa099504fc056e02bda09ad04f2447901398af28a078503c1a1a140f9306c983ee81b0aa9041a1e140d0a07c983a691b260ec2c25349e2a0d1507c0c38349b030e624ada0dad06f20378,0xce6495c89b644df259389393226f92c9c49ca4787261e9a4d4d26b0b3f459da2cdd167c9a364d1cc499a4835241a328f0c87488b4321e268e629a5391e4c0e98469303b2698906f138692c981d308d260764d3120de270d25c89b644dd508f947783035544f09503c1a1a0d0f0a068503e4c1b260ec2c4e6,0xd1ac2cfd16768b37459f268f9986c9a398931190787038ca1a1c0e92063413c1e1b0b0e0719434381d240c682783c3612328f0c87488b4321ec8af134731457226d9137ca3baa11e1c0d5533c7680db4075a03e051b028ea146c1d0b5150a794234a11c508fc8a6e453a869d454596834b41f330d9987190,0x51514958c4ac75e93b349f268d934799255590f80c7a11b6031d418ce5c063d08db018ea0c672b1e15646a813ca11a508ea846c89bf209b904f207711562a14f284694238a11f914dc8a7902ba8aca4ac62563b349d3a4f9346c9a3cc92aac87c023d08db008ea04672e011e846d804750233950f159a32c,0x49ca87029a1a910ed06613431221e4523c160e0599cf036781fa04dd027e4134b21b904e5086c25a0df346d9a37b0135809e604e22bae68db346f6026b013cc09c45759b23e685b342f841694236105aaa4703d2ac8d506794234a11f226ea847e4337219e40ee62ac5429e508d28471423f229b914f2057,0x4a8392c9c49c8c986a7a3b0b1e7a4f32c74693e4d1d3c4d9347192629e8ec3c79c83c321e678e89074e63c4d1a2a39a744d3d835ac1af30d7894958e1c964e24e464c351d1c858f1d270693c4b1f268e8e26c9a30c931474721e3c641c120f13c68643a331e268d1504d38669ec0ad6057982b44a4b92c9c,0xe42c6c9c32649a196434b21c590f8146c0a3a851e85a594234a11c508fc8a6e453a8a8b284694238a11f914dc8a750a7d2d456996434b21c590f8146c0a3a851e85a594234a11c508fc8a6e453d2d45456501814f28469423cc45c508d50a7e4537229d456922a31151e8a8f0c878a9360f1f0e8f13468a,0xcb21a590e2c87c0a36051d428f42d4d4e1aa70f4e2714c3c341f27] = true := by decide +kernel
def p0_20 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,17)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 28 18 p0_20 [0x9c1d920ec29a6651e4e0e99469383b241d8535c89b644dc590ead078b83393226e2c875683c5c19c9e8841a1e2c0e56a68b03a691f260d9306e1308c588c1c341a1e2c0e58468b038269e0c0e629260e1a0d0f16072c234581c134f0607313d29a4f15968acbe061b030fc351256842d42178944d8534e44,0xd2e074913c181cc5259703ae11a5c0e92278303989ea688d349a9a4f2d0768734b41f268d9347190c933b946dca3cbc1d728d2f076483b0a69b9479783ae51a5e0ec907614d7226d91373643ab41e2e0ce4c89b9b21d5a0f17067292234d26a693c941da0cd2507c9a364d1c64324ce651b328f27074ca34,0x4744233951102c8368419420f98c6cc63e431b218f6c0761c0b705086e4333219f20cd9067ca336519eda0ea4e6d2190db946cca37c83b641df28ed9476aa52d1b930cc9879acbd349a6b2f9986ccc3eb498c498e4133209f204d9027ca136509d494ce554c6180e30868603a4d1ee10f0706bacb81d708,0x341ee60f3047c160b29b9875cc3b261ec84d6427b903d0b09b9075c83b241e842d4217614d55a0fc0c6e063a2319cac8814d194c4d4d262583b349d3a4f9346c9a32565d47c24c6741d9a0e9d079203ccc1e608f82c1653330ec9874cc3d909ac84f3207a1613320ec9074c83d085a842ec29aab41f808dc,0x8b46c5a368f4535e9137489b0792c939549185ab42d5f268d934751f092b4d16a68bcd25e182e2d56860be4b2702c4b305e144ec4568513e061b030ec29ac289d88ad0a27c0c36061d8535859742cbd349f930ec98739389161450a68ca626a69312c1d7a4ecd27c9a364d192b2ea3e12637a0f24075e83b,0x391c611d0e47313e48f1a10b5085f45a38944a6aa417c8136409f284d9427c1609d2a98d085a842fa2d1c4a2534a61bd48daa46f9037481b640df286d9436bcd485aa42f3687c80b6405f282d9416aa72630b5685abe4d1b268ea3e1251688d9827da23cd11f304d3447c58362c1ad48da85a93cd49a6a4f,0x6934d49a7c1c360e1e1c8d0e47313e3c84f9a26cd1394c5f0582c93a54f1a4d35269f070d83879227c] = true := by decide +kernel
def p0_21 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,18)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 28 19 p0_21 [0x9449e9c90a9a194d0f2a8739434aa1d240f0f86c4aa719538e134f898392d5a260e2d06c9a32639802cb3ca81da4cd2a07b4135a098c4cf2446615d6540ed2669503da09ad04c6267922330ae9498795439ca1a550e920787c3612920fdf076f8377c1b330c6fc789a3456550d2a87e16370b18d26cf4948,0x85b342f8416c20bc498512aac181a0c0f1b073a0346c1f00ad80579a43c4b32ac06405ed06d6837901b30e25127aaa099504fc056e02bda09ad04f2447901398af29a079503c1a1a540f9306c983ea81b0aa7841a1e340d1a07c98364c1d348fc2c25349e3a0d1d07c0c36061c1a4ee24ada0dad06f20378,0xc234981d934c483789c33d64c0e98469303b2698906f13867ae44db226ee846ca3bc181aaa290e501b280e9407c0a36051d428d83a16a2a14f6846b4239a11f914dc8a750d3a8a8b25069283e661b330e3219cc92b9136c89be4b271272644df259389393d209d03c1a1a0d0f1a068d03e4c1b260fc2c4e6,0x49ac3cfd1e768f37479f268d934771266920d49069ca3c721d222d1c8789a3b8a295e479703ae11a5c0ec9a6241bc5e19eb2e075c234b81d934c48378bc33d7226d91377423651de1c0d553483930f4d26a6935879fa3ced1e6e8f3e4d1b268ee24cd241a920d39478e43a445a390f1347714d29c8f26074,0x93b189d8ebd276693e4d1b268f324abb21f018d80c6a11ba8319cb80c6c063508dd418ce56482ec8d5027b4235a11dd08d9137e4137209e40ee22ac5429ed08d68473423f229b914f2057515949d8c4ec76693a749f268d934799255d90f8046c023508dd408ce5c0236011a846ea04672a240c987a69353,0xe053435221da0cc26862443c8a4782c1c0b338e06c703f409ba04fc826e4135b21da10d84b41be68db346f6026b013cc09c4575cd1b668dec04d6027981388aeb1647cd0b6685f082d8416b423553ce0925d91aa0cf6846b423e44ddd08fc866e433c81dcc558a853da11ad08e6847e4537229e40aea2a2,0x259389391930d4f476363cf49e6d8e8d27c9a364d1d3c4e324c53d1d8f8f39078e43cdf1d120e9cc789a3454734e89a7b06b5835e61af127ab1c392c9c49c8c986a3a391b1e3a4e0d278b63e4d1b268e8e26192628e8e47c78c838241e2f8d1c874663c4d1a2a09a70cd3d815ac0af3056893d7259389395,0xe46c64c7b436c86b6439b21f028d814750a3d0b4b6846b4239a11f914dc8a751516d08d68473423f229b914ea14fa5a8ad36c86b6439b21f028d814750a3d0b4b6846b4239a11f914dc8a7a5a8a8aca03029ed08d6847988b9a11aa14fc8a6e453a8ad2454622a3d151e390f1526c3e361d1e268d149507,0x1b6435b21cd90f8146c0a3a851e85a9a9c354e1e9c4e29878283e4e1b27] = true := by decide +kernel
def p0_22 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,19)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17),(13,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 28 18 p0_22 [0x9c1d920ec28a6651e4e0e99469383b241d8515c89b644ddda0e2c878f83393226eed071643c7c19c9e9841a1e3c0e76a68f03e4c1d348d9306e1308c588c3c341a1e3c0e78468f038269e1c0ee29261e1a0d0f1e073c234781c134f0e07713d29a4f1d968ecbe061b030dc3d1256842d42178944d8514e4c,0xb328df20ed9077ca3b651daa94b46e4c33261e4b2f4d2692cbe661b330fad2631263904cc827c8136409f284d942752533955118e039c21a380e93479843c3c1aeb26074c234981d244f0e07714964c0e98469303a489e1c0ee27a8a634d26a693c941da0cd2507c9a364d1c64324ce651b328f27074ca34,0x474423395131a6935349e5a0ed0e69683e4d1b268e3219267728db9479783ae51a5e0ec90761453728f2f075ca34bc1d920ec28ae44db226e6c877683c7c19c991373643bb41e3e0ce524c0b20da1065083e631b318f90c6c863cb01d8702dc1421b90ccc867c8336419f28cd94679683a939b486436e51,0x341ee60f3047c160b29b9875cc3b261ec84d6427b903d0b09b9075c83b241e842d421761455da0fc0c6e063a2319cac9814d194c4d4d262783b349d3a4f9346c9a32765f45c24c6741d9a0e9d079203ccc1e608f82c1653330ec9874cc3d909ac84f3207a1613320ec9074c83d085a842ec28abb41f808dc,0x8b46c5a368f4515e9137489b0792c93954918dab46d5f268d9347d17092b4d16a68bcd25e382e6d568e0be4b2702c4b305e144ec4568513e061b030ec28ac289d88ad0a27c0c36061d85158d9746cbf261e9a4ec987393891614d0a68ca626a69313c1d7a4ecd27c9a364d193b2fa2e12637a0f24075e83b,0x791ce11d1e47713e48f1a10b5085f45a38944a2aa417c8136409f284d9427c1609d2a88d085a842fa2d1c4a2514a61bd48daa46f9037481b640df286d9436bcd485aa42f1687c80b6405f282d9416aa72231b568dabe4d1b268fa2e1251688d9827da23cd11f304d3447c58362c1ad48da85a93cd49a6a4f,0x6934d49a7c3c361e1e3c8d1e47713e1c84f9a26cd1394c5f0582c93a54f1a4d35269f0f0d87879227c] = true := by decide +kernel
def p0_23 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,20)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17),(13,18),(13,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 28 21 p0_23 [0x4f3026b188c8575a0135809a804f3026b188c8575b41bd085ad06d4217901b4cacb6817b20b5a05ac82f2016aa7281c1a660d3ec81b640eb207b2d3d069acb4d41a6b4915188a8f2a278a93e5d1b2e8ec29a915188a8f2a278a93e5d1b2e8ec28a9901eca8f4146b2a350519cb6547a0a35951a828ce4950,0xa75253a8aaa2d07e0a37051d128ce51502380d9026b4338a01f850f4226e143c8d0702bc5281b2c8e9647c0d3d085b034f284750d35930a0c42c79283e661d9a4d99864283cc92996471423f229b914d423751554590f8146c0a3a8519c9ea0da09ec84d6826b213c809d84c331d0b136027a0135809a80,0x5a06db23ad91f034d81a6a10bda11d434d64c68311b1e5a0f9986ccc3b34991a0f324a6d91cd08fc8a7a11b7229d45553643e051b028ea14672928021c6c98347498860f259785abe661b330c8597e1709311806a6338b01fc50de28791a0e0574a58365a1d2d0fc1a6e0d3120dd134d64cb43e41df214d9,0x6b4335919e40ce42bada1de846d6876a11bc81daaaca008f1b2e0d1d262383cb65e36af9986ccc32365f85c24c4e01a98ce6c07f14378a1e4683815d2b60db6875b43f069b834c483744d35936d0f9077c8536429d494ea2aa9b41f828dc14744a3394d409e036409ad0ce6807e14370a1a844f2341c0af1,0xa818e8381616551c0c3d081b030d420750c3c0a45a9b063d031ac18d40c741c0b2b0a8da19ec8cd6866b233c8199e7d2e93a6c18f40c6b0635031d4702c2b2a36867b2335a19ac8cf2067215d6c18f40c6b0635031ea55329c0b1360a7a0535829a814f30a7e1396814d60a6a053cc29f84e565c6d0cf646,0x203628188622c15d58e149a78cd3ae43399f0b86724ae281cc80d8a06508b10b0575c5039901b140ca116c1393c90a2da19ec8cd6866b233c819c85a9a0735839a81cf30e7e1dcae4e96686d0cf6466b4335919e40ce42d2da1de846d6876a11bc81daab8187a1036061a840ea1878148b5360c7a0635831,0x827291225087c5039901b140e422160af39037c543950db150d90379148e5559cda3a331b368e34c7d168a339b47466366d1c698fa2d14e491195455712843e281cc80d8a06a1609cb9017c5439505b150d9017d168e5569d1a368d1d498e3cc7d168a33a346d1a3a931c798fa2d14e49118584a10f8a073,0x467368e8cc6cda38d31f45a29c7a232a8aae2d087c5036281cc80d42c1397202f8a86c80b62a1ca82fa2d1caad3a346d1a3a931c798fa2d1467468da34752638f31f45a29c7a230b0b421f140d8a07320310c4582bab1c2934f19a75c86733e170ce495c5036281cc80da1162160aeb8a06c5039901b422d,0x6360f04e5a0635931a818d83c139589199f0b86724a2c31d2a0c9507b263d031ac98d40c6c1c4af332269913a2a1d950e3227c06360319ebd227c0cbd865b032d619789397032f6196c0cb5865e24e55245a10f8a06c5039901c8442c15e7206f8a86c81b62a1ca86f2291caab39b47466366d1c698fa2d1,0xc5c31901b170ce91685348e3a4771d0f1542c518b2b2c0a691c748ee3a1508c5859a43a621c710e7487c9e0b2582d4a691c748f8b71d0a8462c2930334874c438e21ce90f93c164b05a94d238e91f16e3a1508c584f60667c2e19c92b5a86ad43640dee40f9037b533d08dad4cd4236acd931e818d64c6a0,0x29a471d23b8e854231665348e3a4771d0a8462cc7b229a471d23b8e854231616690e98871c439d21f0582d4d901dc80e5a07] = true := by decide +kernel
def p0_24 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,21),(21,9)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 28 11 p0_24 [0x50d41a69903516550d2a87c903b9a1abc0d759be34df1f368d9b47dca34d66f8d37c7cda366d1f728d152241c4cc5966dab32d59fa4cdd267cd03b901b340f82741c69b9a0ccd07cd43d069b350d41a69903516550d2a877343e481a9c0d7599e34cf1f368d9b47cca34d6678d33c7cda366d1f328d14f24,0xb2d3d069acb4d41a69903511808c5086d8232c11dc80f6447a0235911a808f8274736199b0ee4c69513e6d1b368ecd4631456540d2a07e1c370e19340d7595434aa1f038d81c76683496550d2a87c0e36071d9a0cf54241c4cc5966dab32d59fa4cdd267cd036681dc80f82741c69b9a0ccd07cd43d069b3,0x644795034a81f830dc1875223e0b73922722831141e550d2a87c06360319eb922722831141e550d2a87c0636031aa44d28e3c4e473e170928b0c75a832d41dc80f64c7a0635931a818f8274914188a0f2a869543e031b018ecd067ab1238347b1a360d1ac68f6407a15d6c68d8346b1a3d901e8575] = true := by decide +kernel
def p0_25 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,21)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20),(21,9)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 28 23 p0_25 [0x2035a01ac80f2006cada11e840d6846a103a261e0502c2e631b318f90c6c863b0e0575c8336419f28cd94678939455165033281e140d0a07cd83b691b360f62316a08a0f25069283e661d9a4d998799ac92bd0c6e863f231b918d422761c0ae9d0c7e4637231a844ec3815d734cd9a67c2336119e24e4f54,0x8d90c761c0aeb9066c833e519b28cf12729aa2da066d03c681a340f9b06cd83b691ec462d41341e5a0d2d07ccc36661d9a4f3359257a18dd0c7e463d089b918ec3815d3a18fc8c7a1137231d8702bae699b34cf8466c233c49ca4a80cc18460cad2645abc965a4b2f9986ccc3f0b86b24cf0c1b860f6807b,0x5ad02d6417900b8884545b42bd085ad0ad4217902b4aacac70d831e818d60c6a063b0a4702bad031ac18d40c76148e0575b433d919ad0cd646790333951501b8309c195a4c9b5796cb4b65f330d9987e170d6499e18370c1ed00f6406b4035901e400d95b423d081ad08d420744c3c0a0585cc636631f21,0x3815d6818d60c6a063c8d8702bada19ec8cd6866b233c8199caca8db49ada4e474623a34749e67c2e1266da4d6d2723a311d1a3a4f33e170931e48da15e842d6856a10bc815c4422b2da09ec84d6826b213c809de4f3616a5161b42bd085ad0ad4217902b8884565a0135809a804f3027c9948a5b9b40bd9,0x7a4f33e1709336d26b69393d189e8d3d2799f0b8498f246d0af4216b42b5085e40ae2211516d04f6426b4135909e404ef279b0b52ca0da15e842d6856a10bc815c4422a2d009ac04d40279813a4ca452dcda05ec82d6816b20bc805c4422b2da15e842d6856a10bc815e55454386c18f40c6b0635031e46c,0xe3c371e1d730d8f06d4935189a8f4d47e383a651f1e8d8f468a9421dc80f8a0732036281b04e57203e281cc80d8a06c139589126c31361f350fc786e3c3a661b0e0da926a31351e9a8e9946e383e1d1b0e8d1572039421f140e6406c503609ca5087c5039901b140d8272a121e48556da4d6d2727a313d1a,0xb150eb49eed596e44f9507e16370b192a0d2563c6c80d33072843acc1f140e6406c5033a2640f349fc54362a1d693fdaa2cc89f2a0fc2c6e1632541a4a878cd21f08cd84675a43f0b8782d4cd21f08cd84675a43f0b8782cae44db226f63a1508c584c89bd8e8542316148f199f0b86b24a936189b0f9a87,0x713b15258e1640b9421f140e6406c503394e02f8a87280b62a1ec6c38958ad2c8172843e281cc80d8a0672a1c36ba5528d4f59a03f481ba40fc886e443ad01d05b9b483e691b348f8446c2231a41b4ab487e170f2782c9656c7daedd0a8462c2c1e3640699839421d660f8a07320362819d132079a4fe2a1,0x95c80f8a06c5039901b04e562449b0c4d87cd43f3e1b9f0f87074cc36a49a8c4d47a6a3ae51b9e0f8746c3a3455c80ed087c5036281cc80d8272b421f140d8a073203609ca848912234961a4bcd25fa5d2cc8c258612f63c7e38371c1f45629c8b22c8172843e281cc80d8a06729c05f150e5016c54358d8,0x3cd27f150d8a875a4ff6a8b3227ca83f0b1b858c95067aa2433487c2336119d690fc2e160b533487c2336119d690fc2e160b2b9136c89bd8e854231613226f63a1508c584f48667c2e1ac92a4d8626c3e6a1f9f0dcf87c783ae61b524d4626a3d351f9e0eb947c7a363d1a2ad0877203e281b140e6406c13,0xc50399019ca870dae954a35496680fd206e903f221b910eb407416e6d20f9a46cd23e111b088c6906d2ad21f85c3c964b0595b1f6bb742a118b0b090d901a660ed0875983e281b140e6406744c81e693f8a86c543ad27bb565b913e541f858dc2c64a833d5921b2034cc1da10eb307c5036281cc80ce8990,0xa226407b223d011ac88d4047c1609cb6447a0235911a808f82c139667c2e1ac92a8488d258692f3497e974b323096184bd9f1f9e0dcf07d178a722c8b205da10f8a06c50399019caf017c54362a1ca02d6361c4ec5496385902ed087c5036281cc80ce5780be2a1b150e5017b1b0e2562b4b205da10f8a06,0x1c1b0e0d894444d117203d931e818d64c6a06360f04e5b263d031ac98d40c6c1e09cac48ccf85c3592548a8c4547a2a3e1d1b0e8fa2d14e48a8c4547a2a3e1d1b0e8fa2d14548b0c4587320be2a1ca92f8706c3836e48a8c4547a2a3e1d1b0e8fa2d1454970c4b87cb03b685d6d4e7a47c78363c1b12c889,0xf0582d4e445b222dc3b1d0a8462ca93033487c2136109d690fc2e1e0b05a9c88b644598763a1508c594f60667c2e1ac92a4d4626a3d351f1e8d8f46d1e8a724d4626a3d351f1e8d8f46d1e8a2a4d8626c3b905f350ed497c78363c1b724d4626a3d351f1e8d8f46d1e8a2a4b8625c3e581d6d4eda171d23e,0x16ca0bd8e8542316645a1b1d0a8462c2cd21d690fc2e1e0b05a9980bf105b882f4096a04bac05e25391686c7cae5d0f1542c518b2b2c0d8e854231611902e3307c063d831b018d60c761e09d38bb1d0a8462c2b3023306640be011ec08d8046b02390f04e9c5d8e8542316151819a43e109b084eb487e170,0xcd21d690fc2e1e0b05a8c80be505b282f63a1508c5993683202f94] = true := by decide +kernel
def p0_26 : AtlasEntry := (23, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,22)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20),(13,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 28 21 p0_26 [0x4f20269198e8575b2135a09ac84f20269198e8575b40bd905ad02d6417900b44aab6837a10b5a0da842f2036a272c1c1a660d3ec81b640eb207b2d3d069acb4d41a6a4915188a8f15269513e7d1b3e8ec29a915188a8f15269513e7d1b3e8ec28a9901ecb8f41c6b2e350719cb65c7a0e35971a838ce4958,0x6241ba269a8a2d07e0e37071d138ce51582380d9026b4338a01f870f4226e1c3c8f0702bc5281b2c8e9647c0d3d085b034f284750d35130a0c42c69283e661d9a4d99864283cc92996471423f239b91cd423771554590f81c6c0e3a8719c9eb0d809e804d6026a013cc09c844311b0b136827b2135a09ac8,0x5a06db23ad91f034d81a6a10bda11d434d44c68311b1a5a0f9986ccc3b34991a0f324a6d91cd08fc8e7a11b7239dc5553643e071b038ea1c67292c021c69e9324c18860f0b5692cbe661b330c8597e1709314c668c038b01fc70de38791e0e05748b4365a1b20ef90e6c873a939dc554cb43a5a1f834dc1a,0x6b4335919e40cec2bada1de846d6876a11bc81daaa8b008f1a7a4c97062383c6d5a5b2f9986ccc32365f85c24c5319a700e6c07f1c378e1e4783815d26d0db686c83be439b21cea4e7715536d0eb687e0d370698906e89a6a29b41f838dc1c744e3394d609e036409ad0ce6807e1c370e1a844f23c1c0af1,0xd8e0cc7074e93e7e1da68d9f864b83f0930b0d7e0a37051d128fc369394d402183b0c19860e9d2769a3e7e1b3f0c9306e126161afc146e0a3a251da7c2728a836867b2335a19ac8cf2067615d6c0af4056b02b5015ea55329c4b1360a7a0535829a814f30a7a1396814d60a6a053cc29e84e545c6d0cf646,0xa4d3be43399f0b86f24ae281cc80d8a06508b10b0575c5039901b140ca116c1393c90b2da09ec84d6826b213c809d84c2496a680cd6066a033cc19a87f2f93a55a1b413d909ad04d64279013b098492d2d085a842e9249c6a8b6867b2335a19ac8cf206679f4ba4e9b063d031ac18d40c751c0b0aaa011c1,0xe422160af39037c543950db150d9037b158a5559cda3a731b368e34c7d168a339b474e6366d1c698fa2d14e491195455712843e281cc80d8a06e1609cb9017c5439505b150d9017d168e5549d1a368d1d498e2cc7d168a33a346d1a3a931c598fa2d14e49118504a10f8a073203628188622c15d50e139a7,0x9c7a232a8aae2d087c5036281cc80dc2c1397202f8a86c80b62a1ca82fa2d1caa93a346d1a3a931c598fa2d1467468da34752638b31f45a29c7a230a0b421f140d8a07320310c4582baa1c2734f49a77c86733e170de495c5036281cc80da1162160aeb8a06c5039901b422d827291225087c5039901b140,0x2d6196c139549199f0b86f24a2845da44f8097b04b6025ac12e4221c4af245062283d141c950e9227c06360319eb6447a0235911a808d8389396808d6446a02360e24e54245a10f8a06c5039901c8442c15e7206f8a86c81b62a1ca86f62b14aab39b474e6366d1c698fa2d1467368e9cc6cda38d31f45a2,0x27a474d23f8e878aa1628c5959604f48e9a47f1d0a8462c2cd21cf10e98877a43e4f0592c16a4f48e9a47c5f8e8542316149819a439e21d310ef487c9e0b2582d49e91d348f8bf1d0a8462c27b0333e170de4955cc32e61b202f9017b533d085ad4cd4216a47489f032f6196c0cb5865b04e5c0cbd865b03,0x13d23a691fc742a118b327a474d23f8e854231663d913d23a691fc742a118b0b34873c43a621de90f82c16a6c80ee4072d03e2e18c80d8b86748b4] = true := by decide +kernel
def p0_27 : AtlasEntry := (24, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,23),(9,14)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20),(13,21),(13,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 28 15 p0_27 [0xfd046e823d911d900d64475503b641b2a6407e2137109ed44d6a275983b421b0bd216e90be541b2a0eb207615548e0228322a1ac4ae62578543b495a150fc0c6e063c805d85291403f411ba08f644755035911d900e5906ca9901f884dc427b513acc1ad44e5086c2f485ba42f950759036541d8554f38,0xc720e8907c0c36061d85155983e0b1ec58d82c6b1635d7058f62c6c16358b1aeac703049e640d32075903d949e824d6526a093c815d8559a56352b1d120e19068513e061b030ec28aacc1f048f6246c1235891aeb8247b1236091ac48d7543808a0c8a86b12b9895e150ed2568543f031b818f2017613e4d,0x1a150fc0c709137031d86527ce695b34af9a06cd03b901f0575b423f485ba42f9a86cd43a4aaa4484c45ad22e6917854342a1f818dc0c70913b0ca529cd2b6695f340ee406cd03e0aeb2847e90b7485f350d9a8749553c9135d2a94e46013cc81a640e3207b213d009ac84d4027900bb0a934ac6a563c289,0x3d931e818d64c6a063e0aeb64c7a0635931a818f82bab120a057b48bf489ba44f6857b22b5a15ac8ad7954d3c2a1a150fc0c6e063f0d84f5a10f5087e351ba552aaaa48cc81a640fd216e90bda89e812d6a26a04bb0ab2e407b223d011ac88d4047c15d6c88f4046b2235011f05754242622d6917348bc2a,0x11a43da09ad04fc36170f0582d421a1c244f13074343c2a1cb50d0a87e06370319f2ed08d21ed04d6827e1b0b8782c1696842d421731c4a2742a165467c2e1256640d32071903d909e804d6426a013b0c4549720] = true := by decide +kernel
def p0_28 : AtlasEntry := (24, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,23),(9,15)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20),(13,21),(13,22),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 28 18 p0_28 [0xc1a9c0da8d38329c1cc78fc707638371c1f168d8b4631e3457a44dd227c5039901b140d82baf489ba44f8a0732036281b04e552429b0c4d874d43f1e1d8f0dc7874cc361c19350da8a6a31351cc78e9947638371c1f0e8d874631e3455c80e5087c5039901b140d82bab901ca10f8a0732036281b04e5424,0x89f914e6606e453654a10f9a56cd2be281cc80d8a06c1397a46dd237c54362a1d655572429b0c4d874d43f1e1d8f0dc7875cc363c19350da8a6a31351cc78fc7076383a651f1e8d8f4631e3454a10ee407c5039901b140d82ba9421dc80f8a0732036281b04e562434f0ca787a703f1e1d8f0dc78754c362,0xb4331889f05995903e2a1e824d8a8791b0aab32274a83caa1f858dc2c64a834950f12693e119b08cc4d27e1b0b8782d49349f08cd84662693f0d85c3c1657226e9136c89b98e854231615226d913731d0a8462c291e3c2e1250244c3116b48b9a45e350d1a87e0e37071d244c6917294a2c44fd227691374,0x4f0592ca98fb6daedd0a8462c2c1e162273113f489e540dd227b4335a198c44f82ccac81f150f4166c543d8d8555b913a541e550fc2c6e1632541a4ac782aa1ed22f5227348bcaa1a550fc2c6e1631a45a5364072843f129b894f8a07320362819cb8a86c543f6bb55553c2c44e6227e913ca81ba44f6866,0x31e3f1c1d8e0dc70631e3b2f45153447838ec1c6e0e3f0cc742a118b126917e3c7b1e3b8f1c6916e14972a4f794731e3f3f1d9f8dcfc7cca318f1a73090f071d838dc1c731d0a8462c292226ba5528d4f53103f481da40dd207e44372218c40e82dc9a41f348e9a46cd23e111b088c6906d21349f86c2e1e,0xd05a682e4c262613f4da5d2cc926263c7e383b1c1b8e0c63c7d1452540f9037481b640dcad4e63a118b1263c7e383b1c1b8e0c63c7d14d651131e3f1c1d8e0dc70631e3e8a2bc361f4da5d2ccb141fa22dd117a08bb0e2558e644c78fc707638371c18c78ecbd14d5c22fc1c760e37071cc22e6231624931,0x4c78fc707638371c18c78fa29cc] = true := by decide +kernel
def p0_29 : AtlasEntry := (24, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,23),(9,18)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20),(13,21),(13,22),(9,14),(9,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 28 18 p0_29 [0x61abc0da8d7832bc1ccf8fcf07678373c1f168d8b4633e3457a44dd227c5036281cc80d82baf489ba44f8a06c5039901b04e552429b0c4d874d43f3e1d9f0dcf87c383a6619350da8a6a31351ccf8eb947678373c1f0e8d874633e3455c80ed087c5036281cc80d82bab901da10f8a06c5039901b04e5424,0x89f914dc8a73303655a10f9a56cd2be281b140e6406c1397a46dd237c54362a1d655572429b0c4d874d43f3e1d9f0dcf87c783ae619350da8a6a31351ccf8fcf076783ae51f1e8d8f4633e3455a10ee407c5036281cc80d82bab421dc80f8a06c5039901b04e562435f0caf87af03f3e1d9f0dcf87c583aa,0xb4331889f05995903e2a1b150d412791b0aab32274a83caa1f858dc2c64a833d51212693e119b08cc4d27e1b0b8582d49349f08cd84662693f0d85c2c1657226e9136c89b98e854231615226d913731d0a8462c27a43c2e1250244c3116b48b9a45e350d1a87e0e3a489b838c6917293e2c44fd227691374,0x4b2582ca98fb6daedd0a8462c2c24162273113f489e540dd227b4335a198c44f82ccac81f150d8a86a0b3d8d8555b913a541e550fc2c6e16325419eac902aa1ed22f5227348bcaa1a550fc2c6e1631a459f364076843f129b894f8a06c50399019cb8a86c543f6bb5555482c44e6227e913ca81ba44f6866,0x33e3f3c1d9e0dcf0633e3f2f45153447818ec0c6e063b0cc742a118b126917e7c7b3e3b9f1c6916e13d72a4f594733e3f2f1d978dcbc7dca319f1a73078f031d818dc0c731d0a8462c27a226ba5528d5253103f481da40dd207e44372218c40e82dc9a41f348e9a46cd23e111b088c6906d21349f86c2e1e,0x505a282e4c262613f4da5d2cc7a6267c7e783b3c1b9e0c67c7d1452740f9037481b640dcad4e63a118b1267c7e783b3c1b9e0c67c7d14d651133e3f3c1d9e0dcf0633e3e8a2bc361f4da5d2ccb141fa22dd116a08bb0e2558e644cf8fcf07678373c18cf8fcbd14d5c22fc0c760637031cc22e6231623d31,0x4cf8fcf07678373c18cf8fa29cc] = true := by decide +kernel
def p0_30 : AtlasEntry := (24, e0 ++ [(7,10),(8,11),(8,12),(11,13),(13,14),(10,15),(5,16),(16,17),(10,18),(16,19),(12,20),(11,21),(12,22),(13,23)], x0 ++ [(10,14),(16,14),(11,12),(11,14),(12,14),(13,9),(13,15),(13,17),(13,18),(13,19),(13,20),(13,21),(13,22),(9,14),(9,15),(9,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 28 20 p0_30 [0x36405f010f6086c0435821b1350a733035429f010f6086c0435821d259956029a4f3219f0b8495b6a35b51e8a8ea9078a934d49f168d8b468c9981f202dc447c043d821b010d6086c2a9226606c80be021ec10d8086b043c0b0a6407b223d011ac88d4046c1c2aeae709901ec88f4046b2235011b04e5424,0xc98f40c6b2635031f05757203d931e818d64c6a063e09cac48a92332998c867c2e12668a8d454722a31151d520f15269a93e2d1b168d195244c80f6447a0235911a808d82badc81ae40fd276e93bda89e81ed6a26a07bf0ab12b89901ec88f4046b2235011b05753203d911e808d6446a023609cb9017330,0x3c7c5a362d1a328d14f54785c24a6d4996a4f6917e9137489ed0af6456b42b5915f04e9a483c689a344f8b46c5a3aa41f4535a483c689a344f8b46c5a3aa41f4515a10f5087e351ba552aaae48536189b0e9a878a23cd11d530f8b06c58326a1b514d4626a3d731e2a4f35275483e2d1b168d5cc68ab901e,0x247c15d5660dd227c123d891b048d6247c1395150f0633831f202e6257e92b7495f018d80c6312bb09f387c79ca3f5f1baf8f8b46c5a34e51a6b87c79ca3f5f1baf8f8b46c5a34e51a2a4a878319c18f9017312bf495ba4af80c6c0631895d8529c1e3c651fa78dd3c7c5a362d1a328d35c1e3c651fa78dd,0x40ec2a2cd11e350d1a87c58362c1a688d959a93c689a344f8b46c5a34d49f45158543330c9987c80bcc81ed4cf4216b5335085a640ec2a4f489d660f82c7b16360b1ac58f82baf489d660f82c7b16360b1ac58f8272b2a199864cc3e405e640f6a67a10b5a99a842d3207615a5660dd227c123d891b048d6,0x59527c549a2a4f8b46c5a3e8a2b6c179703c581a2c0eda47ca1b650da5c0d899527c513a289f8b0ec5874a93b2b2889a221a4783034181c188fc056e02b988c5896407f113b889f6a4fc5a362d1f4514e446954aaa1819964cf3207b533d039ad4cd40e69903b0ad060665933cc81ed4cf40e6b5335039a6,0x1b168fa29cba62c80fe2277113f168d8b47d14e39318a934549f168d8b47d1454d16f15268a93e2d1b168c68b7d14e65118a934549f168d8b47d1455348f060683039311f81adc0d73118b12c80f8a934549f168d8b47d1455d115203ca21e2a0d15069443e0b05b9520bca91e288d1447c58362c1a548da,0x861d25a95607202d90173303e061ec30d8186b0c3615ce13203d931e818d64c6a063e0b057419f0b8495b9035c81ce40f64a7a0535929a814fc351524c80f40c6a06360e954aba9901ec98f40c6b2635031f058272b9226407b263d031ac98d40c6c13958918a934549f168d8b47d14e5901f15268a93e2d,0x4538e446d04d6827e1b0b8782c1655730cb987e80b7405ec82f4016b20b5005ab1cc8da09ad04fc36170f0582cad085a842e638944e854231615c91e17092a6407b263d031ac98d40c7c160af26407b263d031ac98d40c7c1609cb9016c80b9981f030f6186c0c35861b1350a6a8539981f030f6186c0c35,0x615551813413e109b084c6827e1b0b8782c16a7222e9116c88b70cc742a118b2a4c09a09f084d84263413f0d85c3c160b539117488b644598663a1508c594f60785c24aa9319498f1a268d13e261b130da3d1465498ca4c78d139a93a344f8986c4c368f45193445498ca4c78d13b425a344f8986c4c368f,0x1508c5851903d919e80cd6466a033b0cc4c2ace2cc742a118b0acc0d085a842ce2b198e2513a1508c5998cc3d919e80cd6466a0334661cc4c2a2ab023207b213d009ac84d4026e18898559b2038cc1b88cf8047b0236011ac08d63c13a6151a10b5085ac4e331c4e854231654640f6427a0135909a804e22,0x9cc3d919e80cd6466a0334e61d84c2e15255913903d909e804d6426a013b0985c2aca3226827c21361098d04fc36170f0582d493226827c21361098d04fc36170f0582d47b2263a1508c585348b1a45f86c2e1e0b05a9340bf105d882dc417a04b50258d02f129c8b4263e5b2b9743c550b1462cacb0263a,0x263a1508c599] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 31 r0 [0x185103081003cf3451349140f38d30b289207185103081002c934787a2e168d04c4c2c7c5e261e8b46a28292281e71a61651240e30a2061020039c807094782c1a094a281e71a61651240e30a2061020019c5078987a2d1a8a086269cca6723451514782c1a0e44a5a1809ab83416096a82d12134485351d,0xd1345544d24503ce34c2ca2481c61440c2040233cd1551349140f38d30b289207185103081007c934787a2e168d04c4e2c787a2e168d04c544d24503ce34c2ca2481c61440c20401b51349140f38d30b289207185103081005d23451349140f38d30b289207185103081004d13451349140f38d30b289207,0x20610201facaa89a48a079c69859449038c2881840807649c0d5551349140f38d30b28920718510308100dd5345544d24503ce34c2ca2481c61440c20403350d1551349140f38d30b28920718510308100bd3345544d24503ce34c2ca2481c61440c20402b48d1551349140f38d30b289207185103081009,0xe71a61651240e30a206102029a268b2aa2692281e71a61651240e30a2061020279e68b2aa2692281e71a61651240e30a2061020259268f0f45c2d1a098aaa2692281e71a61651240e30a206102023aaa2692281e71a61651240e30a20610202192687183c3d170b46825ab2aa2692281e71a61651240e30a,0xe71a61651240e30a206102035ac68b2aa2692281e71a61651240e30a206102033acaa89a48a079c69859449038c288184080c64aa2a68b2aa2692281e71a61651240e30a20610202fa868b2aa2692281e71a61651240e30a20610202da668b2aa2692281e71a61651240e30a20610202ba468b2aa2692281,0x5d65544d24503ce34c2ca2481c61440c20407b5d65544d24503ce34c2ca2481c61440c2040774891759551349140f38d30b28920718510308101ccf245d65544d24503ce34c2ca2481c61440c20406f38906ab2aa2692281] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 10 e0 x0) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def e1 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,9)]
def x1 : List (Nat × Nat) := [(6,7),(6,8),(5,6),(5,7),(5,8)]
def r1 : AtlasEntry := (10, e1, x1)
def p1_0 : AtlasEntry := (20, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,8),(13,14)], x1)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_0 : verifyLeaf 28 12 p1_0 [0x837e418f54f7a27e54b72a59f1c7888c18460d44072a839421aebf906fc83ddd1ef44f8907e54b5dd19f1cb80cc18c80e5507640b3205ca10d5496aa1901caa0ec816640b9421aa92d54a2031101caa0e5086bac881f440e50a7e170a4a280b0e19870e50a7e170a2ac38661c39429f85c282f0b87e2f135,0xd07f5437aa1bba0da5fa23bd11be88cf44748932449b2b4a97254b52a58952fca96e54b3d3dd0ff4477a237d119e88fdd1748932449b32e416f20b3905ec6c261516952e4a96a54b12a5f952dca967a79c2c38661c39429f85c28ab0e19870e50a7e170a0a7aa7fc837e418f54f7a27e54b72a59f27aa7fc,0x6940e4a06a5031281fbc0fca06e5037781b73e407720379019c80fd] = true := by decide +kernel
def p1_1 : AtlasEntry := (21, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,8),(13,20),(13,15)], x1 ++ [(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_1 : verifyLeaf 28 11 p1_1 [0x52ce93d53fe41bf20c7aa7bd13f2a5b952ce8f384460c2306a203b541da10d75fc837e41fee8f7a27c483f2a5bee8ce8f5c0660c64076a83b2059902f54976843550c80ed507640b3205ea92ed086aa51018880ed50768435d6440fa207685370f852514058f0cc787685370f851563c331e1da14dc3e141,0x1bc80ce406ee83faa1bd50fdd06d2fd11de88df4467a23a4499224d95a54b92a5a952c4a97e54b72a59c8ee87fa23bd11be88cf446ee8ba4499224d99720b79059c82fe36130a8b4a97254b52a58952fca96e54b3938f163c331e1da14dc3e14558f0cc787685370f85053d53fe41bf20c7aa7bd13f2a5b9,0x34a07250352818940dde07e5037281fbc0db9f203b90] = true := by decide +kernel
def p1_2 : AtlasEntry := (21, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,8),(13,20)], x1 ++ [(13,14),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_2 : verifyLeaf 28 26 p1_2 [0xce94664a33fbc5ac9ea8b0986824155584c34120a8ae0267013f741fd50dea87f4437a21f984d89dd436ea1ddd0e9a264d13fa89bd44d74dd43bba1d344c9a27f5137a89ae9e617e54b72a5f912dc896b2f2a5b952fc896e44b595222c91174a8b25459ebca9ee54ff227b913f9a72aa81ca0f0b87e2f135,0x7f987bcc3fee8ef747f2a7b953fc89ee44f5a5204c90274a132509f85c3615d5222c91174a8b2545e65327a2445d2a2c9517994c9e9cb0b09868241551380fca86e543f221b910ea2c16e5300c98073983a4099204e94264a133bc5aebca86e543f221b910ea3c1613950fc886e443a8f05857983a419920,0x5fea2ef517f0af37746bba3a4459222e95164a8b3d5cf07ba3ddd1aee8fee8ef747a4459222e95164a8b3e7700db80748132409d284c9427615d38f1f78b7bc5fd52dea97f44b7a25acae607f78b7bc5fd52dea97f44b7a25f05994d0b2685fd42dea1789449c9eb0fbc5bde2fea96f54bfa25bd12d647bc,0xcc26c4eea1b750eee874d132689fd44dea26b26ea1ddd0e9a264d13fa89bd44d64730bf2a5b952fc896e44b5d7952dca97e44b7225aebca9ee54ff227b913d9a7aa4459222e95164a8bbdd19caaa07a817787f7437ba1d344c9a27f5137a89b737746bba3a4459222e95164a8b3d6ef1d778ff747a68b934,0xd45dea2eb2a6859342fea16f50bc4a24f4e58584c34120aa8bc07e54372a1f910dc88751e0b72b8065c03bcc1d204c90274a1325099de2d75e54372a1f910dc8875160b09ca87e4437221d4582c29cc1d20cc90674a332519fde2d64e54584c34120aaac261a09054530131809fba0fea86f543fa21bd10d,0xee8f7746bba3fba3bdd1e9116488ba54592a2ce9cc036601d204c90274a132509f8574f387de2def17f54b7aa5fd12de896b23dd1aee8e9116488ba54592a2f32993a7e60e90264813a5099284ee2ba7ac3ef16f78bfaa5bd52fe896f44b596ef0fee86f743b5099a84ec4266213667dd1dee8f4d17268bf,0xc06cac2e3ca86e543f221b910f82c1617950dca87e4437221f0582baf2a5b952fc896e44be4b2564e54bf225b912f92c95955416130d0482a25de1fdd0dee874d132689fd44dea26dcddd1aee8e9116488ba54592a2ce5bbc75de3fdd1e9a2e4d17fa8bbd45ec2bcddd1aee8e9116488ba54592a2ce57381,0x7aa5fd12de896c2a4099204e94264a13f0b86c2bca4099204e94264a13f0b86c2b2a4459222e95164a8bcca64f4488ba54592a2f32993d39816130d0482aa72a2c261a090545e54372a1f910dc887c160b13ca86e543f221b910f82c15d5340c9a07f5037a81f010d8087116e5220c91074a832541f980dc,0x78efbc7bba3d345c9a2ff5177a8bf8569fba37dd1d222c91174a8b25459eac781dd1fee8df74777473ba3d222c91174a8b25459f3b806dc03a4099204e94264a13b0ac9c78bbc59de2fea96f54bfa25bd12d857303bbc59de2fea96f54bfa25bd12f82cca6859342fea16f50bc4a24e4f605de2cef17f54b,0xc91174a8b2545e653274fcc1d20cc90674a332519d4564f605de2cef17f54b7aa5fd12de896c2bde1ddd0cee876a133509d884cc426ccbba39dd1e9a2e4d17fa8bbd45d854d0b2685fd42dea1789449e9cc07aa2c261a090554fbc3bba19dd0e9a264d13fa89bd44db9fba37dd1d222c91174a8b25459ebf,0x47bc3bba19dd0e9a264d13fa89bd44db97ba33dd1d222c91174a8b25459caf78e7bc7bba3d345c9a2ff5177a8bd85697ba33dd1d222c91174a8b25459cac701dd1dee8cf74777473ba3d222c91174a8b25459d39806cc03a419920ce94664a33f0ac9e70bbc59de2fea96f54bfa25bd12d843ba33dd1d222,0x762a33151daa4eb5075903414ce1d0a36851d428ca1475503b541c660da9e0a37051d828cc1475a83b549c640d052387428da14750a32851d204c902655236a7a8add4576a2b3515f942dca176a934144e1d0a36851d428ca147f54b7aa5b53ee8ef747bba39dd1fea9ef54ffa27a0a07079c2c261a09055,0x55437285c640d192387a82dd4176a0b3505d982ccc167a8881d440fc146e0a3b0519828e2a8775434a7a86dd4376a1b350dd986ccc367289e3d416ea0bb5059a82ecc16660b3d40e1f7437ba1ddd0cee87f54b7aa5fd12de896d4fba3bdd1eee8e7747397428da14750a32851daa0eaa0759836a78a8dc54,0x46e0a3b0519828eaa86e50b8c81a12470f505ba82ed4166a0bb3059982cf551038881f828dc14760a33051dd50e2a8694f50dba86ed4366a1bb30d9986ce503c7a82dd4176a0b3505d982ccc167a89c3a14ed0a7a8539429ce8f22bf151b8a8ec54662a3f285d550eb2068c99c1e457e0a37051d828cc147,0x4248f1ea0b7505da82cd417460b23059eba14ed0a7a8539429ce53387a82dd4176a0b3505d182c8c167cac81c640fc146e0a3b0519828e2a877543424cf1ea0b7505da82cd417460b23059eba14ed0a7a8539429ce52387429da14f50a728539d1e457e2a37151d8a8cc547e50baaa1d640d093383c8afc1,0x5b53270397dd0dee8777433ba1d222c91174a8b2545b50e58387dd0dee8777433ba1da84cd42762133109b529a164d0bfa85bd42f12893d5ce1f7437ba1ddd0cee876a133509d884cc426d4a6859342fea16f50bc4a24f56387a82dd4176a0b3505d182c8c167c8c81d640fc146e0a3b0519828eea871543,0x1f7437ba1ddd0cee86d4aa93fdd0dee8777433ba1b526d0aa93fdd0dee8777433ba1b524d07d11fdd0dee8777433ba1d982ccc16dc8b40f447f7437ba1ddd0cee87660b3305b720d0397dd0dee8777433ba1d222c91174a8b254] = true := by decide +kernel
def p1_3 : AtlasEntry := (21, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,16),(16,20),(8,18)], x1 ++ [(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_3 : verifyLeaf 28 17 p1_3 [0x35e3c3b1e1da12dc3e14558f0ed096e1f0a29e6898c86e361356e88d7447baa35d51c9a4f9526dcd9a5acd2f4a96a54b9225c952cf5b20b5905eca2d6517e1e0ad1c78d881ac40f8387284bf0b8534b103e0e1ca12fc2e14d7870ec387284bf0b851561c39425f85c28a98c86e3613538d1d5aaf95cb6549,0x321390b737216b90b9541cd0efd2e99ca8b6207c58362c1e2a0e5186b1034d7160d8b078a839461ac40d35320bb905f85c28a72226321b8d84d5ba235d11eea8d75472693e549b736696b34bd2a5a952e4897254b396c82d6417b28b5945f8782b479c36206b103e1e1da12dc3e14d2c40f8787684b70f85,0xa4f4426a213ec39b61ce4427216e4aa0f6216b10b981dfa5d339556c40d6207220bf0b8534e4c4c82ee417e170a2b6426b213b549f63cdb1e73213b0b737216b90bb541cd1efd2e9bca896207cd8366c1e6a0f620768c34d7360d9b079a83d881da30d34f444c82ee417e170a2b6426b2139549f61cdb0e7,0x6e42d72173203f4ba549b90b5c85cc80fd2e9526141ba4b5d25e852d4297e64bc4a24e8f506e92d7497a14b50a5f992f12893e3941b1035881c882fc2e14d5aa4f4426a213ec79b63ce4427616e5aa0f6216b10b983dfa5d379553d31b1035881c882fc2e14d4a] = true := by decide +kernel
def p1_4 : AtlasEntry := (21, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,16),(16,20),(8,19)], x1 ++ [(7,8),(8,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_4 : verifyLeaf 28 17 p1_4 [0x25e3c331e1da12dc3e14518f0ed096e1f0a29e68d8c86e361356e88d7447baa35d51e9a4f9526dcd9a5acd2f4a96a54bd225c952cf5b20b5905eca2d6517e1e0ad1c78d881ac40f8387284bf0b8524b103e0e1ca12fc2e1497870cc387284bf0b851461c39425f85c28ad8c86e3613538d1d5aaf95cb654d,0xb21390b737216b90b9541ed0efd2e99ca8b6207c58362c1e2a0e5186b103497160d8b078a839461ac40d25b20bb905f85c28a72236321b8d84d5ba235d11eea8d7547a693e549b736696b34bd2a5a952f4897254b396c82d6417b28b5945f8782b479c36206b103e1e1da12dc3e1492c40f8787684b70f85,0xa4f4426a213ec19b60ce4427216e4aa0f6216b10b980dfa5d319556c40d6207220bf0b8524e486c82ee417e170a2a64263213b549f63cdb1e7b213b0b737216b90bb541ed1efd2e9bca896207cd8366c1e6a0f620768c3497360d9b079a83d881da30d24f446c82ee417e170a2a642632139549f61cdb0e7,0x6e42d7217b203f4ba549b90b5c85ec80fd2e9526141ba4b5d25e852d4297e64bc4a24e8f506e92d7497a14b50a5f992f12893e3941b1035881c882fc2e1495aa4f4426a213ec59b62ce4427616e5aa0f6216b10b982dfa5d359553d21b1035881c882fc2e1494a] = true := by decide +kernel
def p1_5 : AtlasEntry := (21, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,16),(16,20)], x1 ++ [(7,8),(8,18),(8,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_5 : verifyLeaf 28 22 p1_5 [0xc396e1cbb0e59872e50876a83513900ec8066403aa81da80f82dcf209b904ec82664139421daa0d95e4037201d900cc8072853b549b532c0f0e5b872ec39661cb9421daa0d458503ce1e1c370e1d870cc387284b70f2514e1c3b0e19870e5096e1e4a29c68e8d47c2e1b0aaaa3e170d8555e1b0f05834121,0x99d0b36859e5a8ea16650b33d60e1e4137209d904cc8272843b541b13c826e413b2099904e50876a83626981e4137209d904cc8272843b541f158ac4cb03c396e1cbb0e59872e50876a83513900ec8066403aa81da80d82dcf209b904ec82664139421daa0d85e4037201d900cc8072853b549b532c0ca83,0x4fc826e413b2099904e5087c1615544fc826e413b2099904e5087c1665544fc826e413b2099904e5087c16661915507f0e5b872ec39661cb9421f0545460795cbc5b2994e49a83aa89f904dc827250bb2099904e5087c162742cda16796a3a859942ccf593826a0eaa27e4137209c942ec82664139421f05,0x541e3cb71e5d8f2cc79728439541a89c80764033201f540e5407c16e7904dc82764133209ca10e5506caf201b900ec80664039429caa4da996078f2dc79763cb31e5ca10e5506a2c281c78f1e1b8f0ec78663c39425b87928a71e1d8f0cc787284b70f2514f345540fc806e403b2019900e6a0655036e554,0xf82cce859b42cf2d4750b328599cb078f209b904ec82664139421caa0d89e4137209d904cc82728439541b134c0f209b904ec82664139421caa0f8ac5626581e3cb71e5d8f2cc79728439541a89c80764033201f540e5406c16e7904dc82764133209ca10e5506c2f201b900ec80664039429caa4da99606,0x3aa27e4137209d904cc8272843e0b0baa27e4137209d904cc8272843e0b33aa27e4137209d904cc8272843e0b330c8ea83f8f2dc79763cb31e5ca10f82a2a303cae5e2d94ca7a4d41f544fc826e4139285d904cc8272843e0b13a166d0b3cb51d42cca16672c9e13507d513f209b904e4a1764133209ca10,0x136e89b92a5d508d38e486854321356880d4407c893b421c880f80c6c0636a6c40d62073133f0b8792c94d5cd1a2035101da10d91272203e011b008da9b1035881cc44fc2e1e4b25356346350d1a87284be1a1b0d0c6416e1452350e5097c34361a18c82dc28a91a3aa07e4037201d900cc80735036a81b7,0x9a34406a203b421b224e4407c0236011b536206b1039889f85c3c964a4ac68c6a1a350e5097cb4365a1ac82dc28a46a1ca12f9686cb435905b85153346c40d6207254bf0f25929cd881ac40e4a97e1e4b253964c6c40d6207e1f2b978b65496d50f6206b103f44dba26e4a9754234e3d219543d881ac40fd,0x350d1a87c74363a1b8515284bc6a1a350f8e86c74370a2a43613558d1b1035881c952fc2e1e4b2529b1035881d245f8c37aa1b550df85397486c40d6207254bf0b8792c9496c40d620694239899ea82d5417e170af2c90d0a86426ad101a880f912768439101f018d80c6d4d881ac40e6267e170f259292b,0x9e86cf43f0a2ae6890d84d5390b9421e352d1a97c74b63a5ba5489103c881ac40fc2e1e4b257991035881a508f5416aa0bf0b853925c6941390b9421e352d1a97c74b63a5ba5459103d881a440fc2e1e4b2579b1034881a508f5416aa0bf0b853925c4e42e50878d4b46a5f1d2d8e96e951654139039425e,0x2d3a97cf4b67a5fa5489103c881ac40dc3e1e4b256991035881ad08f5416aa0b70f85392586941790bb421e752d3a97cf4b67a5fa5459103d881a440dc3e1e4b2569b1034881ad08f5416aa0b70f85392585e42ed0879d4b4ea5f3d2d9e97e95165417903b425e750d3a87cf4367a1f8515684bcea1a750f,0x22f9517488b2445d2a2ce9c88b6445f2a2e9116488ba545e64f9b387222d9117ca8ba4459222e9516993e68e1c8336419f28ce90664833a519b51e707b23c2e1e0d84c34165785c3c1b098682c2e689b344e62274d132689dc44ec2d4e445b222f9517488b2445d2a2ee27acb01cc090d84d5790bb421e75,0xa8ba4459222e951674e445b222f9517488b2445d2a2f327cd9c39116c88be545d222c91174a8b4c9f3470e419b20cf946748332419d28cda8f383991e170f06c261a0b2bc2e1e0d84c341617344d9a273113a6899344ee227616a7222d9117ca8ba4459222e951771396580f60785c3c1b098682cce445b2,0x986639751f40cf06c68363a819dc46274b34314c7836341b1f40ce5d475033b88c4e93686098f06c68363e819cba8ea06771189d24d0f0b87836130d0595c88b6445f2a2e9116488ba545dc762747b239116c88be545d222c91174a8bb8ec4f8e646581e170f06c261a0b0bc2e1e0d84c341667222d9117c,0x1e170f06c261a0b33c2e1e0d84c341663991e170f06c261a0b0a4a97654be4b25a] = true := by decide +kernel
def p1_6 : AtlasEntry := (21, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,17),(17,20),(8,18)], x1 ++ [(7,8),(7,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_6 : verifyLeaf 28 17 p1_6 [0x35e3c3b1e1da12dc3e14158f0ed096e1f0a09e6898e86e361356e88d7447baa35d51c9a4f9526dcd9a5acd2e4a96254b9225e952cf5b20b5905eca2d6517e1e0ad1c78d881ac40f8387284bf0b8534b103e0e1ca12fc2e14d7870ec387284bf0b850561c39425f85c28298e86e3613538d1d52af95cb6549,0x321390b737216b90b9541cd06fd2e98ca8b6207c18360c1e2a0e1186b1034d7060d83078a838461ac40d35320bb905f85c282720263a1b8d84d5ba235d11eea8d75472693e549b736696b34b92a58952e4897a54b396c82d6417b28b5945f8782b479c36206b103e1e1da12dc3e14d2c40f8787684b70f85,0xa4e44262213ec39b61cf4427216e4aa0f6216b10bd81dfa5d339556c40d6207a20bf0b8534e4c4c82ee417e170a0b6426b213b549f62cdb1673213b0b737216b90bb541cd16fd2e9aca896207c98364c1e6a0f620748c34d7260d93079a83d881d230d34f404c82ee417e170a0b6426b2139549f60cdb067,0x6e42d72173203f4ba549b90b5c85cc80fd2e9526141ba4b5d25e852d4297e64bc4a24e8f506e92d7497a14b50a5f992f12893e3941b1035881e882fc2e14d5aa4e44262213ec79b63cf4427616e5aa0f6216b10bd83dfa5d379553d31b1035881e882fc2e14d4a] = true := by decide +kernel
def p1_7 : AtlasEntry := (21, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,17),(17,20),(8,19)], x1 ++ [(7,8),(7,16),(8,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_7 : verifyLeaf 28 17 p1_7 [0x25e3c331e1da12dc3e14118f0ed096e1f0a09e68d8e86e361356e88d7447baa35d51e9a4f9526dcd9a5acd2e4a96254bd225e952cf5b20b5905eca2d6517e1e0ad1c78d881ac40f8387284bf0b8524b103e0e1ca12fc2e1497870cc387284bf0b850461c39425f85c282d8e86e3613538d1d52af95cb654d,0xb21390b737216b90b9541ed06fd2e98ca8b6207c18360c1e2a0e1186b103497060d83078a838461ac40d25b20bb905f85c282720363a1b8d84d5ba235d11eea8d7547a693e549b736696b34b92a58952f4897a54b396c82d6417b28b5945f8782b479c36206b103e1e1da12dc3e1492c40f8787684b70f85,0xa4e44262213ec19b60cf4427216e4aa0f6216b10bd80dfa5d319556c40d6207a20bf0b8524e486c82ee417e170a0a64263213b549f62cdb167b213b0b737216b90bb541ed16fd2e9aca896207c98364c1e6a0f620748c3497260d93079a83d881d230d24f406c82ee417e170a0a642632139549f60cdb067,0x6e42d7217b203f4ba549b90b5c85ec80fd2e9526141ba4b5d25e852d4297e64bc4a24e8f506e92d7497a14b50a5f992f12893e3941b1035881e882fc2e1495aa4e44262213ec59b62cf4427616e5aa0f6216b10bd82dfa5d359553d21b1035881e882fc2e1494a] = true := by decide +kernel
def p1_8 : AtlasEntry := (21, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,17),(17,20)], x1 ++ [(7,8),(7,16),(8,18),(8,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_8 : verifyLeaf 28 22 p1_8 [0xc396e1cbb0e59872e50876a83513900ec8066403aa81da80f82dcf209b904ec82664139421daa0d95e4037201d900cc8072853b549b532c0f0e5b872ec39661cb9421daa0d458503ce1e1c370e1d870cc387284b70f2504e1c3b0e19870e5096e1e4a09c68e8947c2e1b0aa8a3e170d8555e130f05834121,0x99d0b36859e5a8ea16650b33d60e1e4137209d904cc8272843b541b13c826e413b2099904e50876a83626981e4137209d904cc8272843b541f158ac4cb03c396e1cbb0e59872e50876a83513900ec8066403aa81da80d82dcf209b904ec82664139421daa0d85e4037201d900cc8072853b549b532c0ca83,0x4fc826e413b2099904e5087c1615544fc826e413b2099904e5087c1665544fc826e413b2099904e5087c16661915507f0e5b872ec39661cb9421f0545460795cbc5b2994e49a83aa89f904dc827a50bb2099904e5087c162742cda16796a3a859942ccf593826a0eaa27e4137209e942ec82664139421f05,0x541e3cb71e5d8f2cc79728439541a89c80764033201f540e5407c16e7904dc82764133209ca10e5506caf201b900ec80664039429caa4da996078f2dc79763cb31e5ca10e5506a2c281c78f1e1b8f0ec78663c39425b87928271e1d8f0cc787284b70f2504f345540fc806e403b2019900e6a0655036e554,0xf82cce859b42cf2d4750b328599cb078f209b904ec82664139421caa0d89e4137209d904cc82728439541b134c0f209b904ec82664139421caa0f8ac5626581e3cb71e5d8f2cc79728439541a89c80764033201f540e5406c16e7904dc82764133209ca10e5506c2f201b900ec80664039429caa4da99606,0x3aa27e4137209d904cc8272843e0b0baa27e4137209d904cc8272843e0b33aa27e4137209d904cc8272843e0b330c8ea83f8f2dc79763cb31e5ca10f82a2a303cae5e2d94ca7a4d41f544fc826e413d285d904cc8272843e0b13a166d0b3cb51d42cca16672c9e13507d513f209b904f4a1764133209ca10,0x136e89bd2a5d508d38e4848443a1354880c4407c893b421e880f80c6c0636a6c40d6207b133f0b8792c94d5cd122031101da10d9127a203e011b008da9b1035881ec44fc2e1e4b25356346350d1a87284be1a1b0d0c6416e1412350e5097c34361a18c82dc28291a3aa07e4037201d900cc80735036a81b7,0x9a244062203b421b224f4407c0236011b536206b103d889f85c3c964a4ac68c6a1a350e5097cb4365a1ac82dc28246a1ca12f9686cb435905b85053346c40d6207a54bf0f25929cd881ac40f4a97e1e4b253964c6c40d6207e1f2b978b65496d50f6206b103f44dba26f4a9754234e3d219543d881ac40fd,0x350d1a87c74363a1b8505284bc6a1a350f8e86c74370a0b43613558d1b1035881e952fc2e1e4b2529b1035881d245f8c37aa1b550df85397486c40d6207a54bf0b8792c9496c40d62069423d899ea82d5417e170af2c9090887426a91018880f91276843d101f018d80c6d4d881ac40f6267e170f259292b,0x9e86cf43f0a0ae68d0d84d5390b9421e352d1a97c74b63a5ba548d103e881ac40fc2e1e4b2579d1035881a508f5416aa0bf0b853925c6941390b9421e352d1a97c74b63a5ba545d103d881b440fc2e1e4b2579b1036881a508f5416aa0bf0b853925c4e42e50878d4b46a5f1d2d8e96e951654139039425e,0x2d3a97cf4b67a5fa548d103e881ac40dc3e1e4b2569d1035881ad08f5416aa0b70f85392586941790bb421e752d3a97cf4b67a5fa545d103d881b440dc3e1e4b2569b1036881ad08f5416aa0b70f85392585e42ed0879d4b4ea5f3d2d9e97e95165417903b425e750d3a87cf4367a1f8505684bcea1a750f,0x22f9517488b244592a2ce9c88b6445f2a2e9116488b2545e64f9b387222d9117ca8ba4459222c9516993e68e1c8336419f28ce906648332519b51e707b23c2e1e0d84c24165785c3c1b098482c2e689b344f62274d132689dc44ec2d4e445b222f9517488b244592a2ee27acb01cc0d0d84d5790bb421e75,0xa8ba4459222c951674e445b222f9517488b244592a2f327cd9c39116c88be545d222c91164a8b4c9f3470e419b20cf946748332419928cda8f383991e170f06c26120b2bc2e1e0d84c241617344d9a27b113a6899344ee227616a7222d9117ca8ba4459222c951771396580f60785c3c1b098482cce445b2,0x986639751f40cf06c683632819dc46274b34314c7836341b1f40ce5d465033b88c4e93686098f06c68363e819cba8ca06771189d24d0f0b8783613090595c88b6445f2a2e9116488b2545dc762747b239116c88be545d222c91164a8bb8ec4f8e646581e170f06c26120b0bc2e1e0d84c241667222d9117c,0x1e170f06c26120b33c2e1e0d84c241663991e170f06c26120b0b4a97654be4b25a] = true := by decide +kernel
def p1_9 : AtlasEntry := (23, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,20),(20,21),(20,22),(8,18)], x1 ++ [(7,8),(7,16),(7,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_9 : verifyLeaf 28 20 p1_9 [0x39429daa4da99606571c1cb60e5d072c83972843b541ae9880744032201d540ed407c16e7104d882744132209ca10ed506cae201b100e880644039429daa4da99607072d839741cb20e5ca10ed506bac2e1e70e0e1b070e838641c39425b87929a60e1d070c8387284b70f2534e34755ab552af95cb6549,0xd882744132209ca10f82cccb51f42cda16750b328599eb070e209b104e882644139421daa0d89c4136209d104c88272843b541b134c0e209b104e882644139421daa0f8ac5626581c1cb60e5d072c83972843b541ae9880744032201d540ed406c16e7104d882744132209ca10ed506c2e201b100e880644,0xc880735032a81b72aa27c4136209d104c88272843e0b0aaa27c4136209d104c88272843e0b32aa27c4136209d104c88272843e0b330c8aa83f072d839741cb20e5ca10f82babb03cbc562d148a724d41d544e4817c4136209d104c88272843e0b132d47d0b36859d42cca1667ac9c1350755139205f104,0x32201ca14e5526d4cb032b8e1e5b0f2e879643cb9421caa0d74c403a2019100faa072a03e0b738826c413a2099104e50872a83657100d880744032201ca14e5526d4cb038796c3cba1e590f2e50872a835d6170e3c70f0d878743c321e1ca12dc3c94d30f0e878643c39425b87929a79a2aa07c4036201d1,0x8826c413a2099104e5087c16665a8fa166d0b3a859942cce583c7104d882744132209ca10e5506c4e209b104e882644139421caa0d89a607104d882744132209ca10e5507c562b132c0e1e5b0f2e879643cb9421caa0d74c403a2019100faa072a0360b738826c413a2099104e50872a83617100d8807440,0xe880644039a81b540db9d513e209b104e882644139421f0585d513e209b104e882644139421f0599d513e209b104e882644139421f05998647541f8796c3cba1e590f2e5087c15d5d81e5e2b168a453d26a0faa27240be209b104e882644139421f058996a3e859b42cea16650b33964f09a83ea89c902f,0xa31e80caa1ee40d7207244bf54dbaa6ea8468c720362b1989ab6406b2039901f2a4ed087c0636031b537206b9039a99f85c3c964a2ac68d901ac80e640768436549f008d8046d4dc81ae40e6a27e170f25928aa9a31a868d439425f0d0d8686220b70a691a87284be1a1b0d0c4416e14d40d1d503e201b10,0x72073533f0b8792c94158d1b2035901cc80ed086ca93e011b008da9b9035c81cd44fc2e1e4b25055346350d1a87284be5a1b2d0d4416e14d2350e5097cb4365a1a882dc29a89a37206b9039225f8792c9466e40d7207244bf0f25928caa237206b903f0f978ac5a2a0b6a87b9035c81c912fd536ea9baa11,0xbaa11ad1ca89881ca12f1a868d43e3a1b1d0dc29a9425e350d1a87c74363a1b853531b89aaa68dc81ae40e4897e170f259284dc81ae40fcc374957d50daa86fc28cb2037206b9039225f85c3c964a0b7206b9039a99a508f5416aa0bf0b85695406c56331356c80d64073203e549da10f80c6c0636a6e40d,0xadc81ae40e6a66b423d505aa82dc3e14641517103b425e750d3a87cf4367a1f8535684bcea1a750f9e86cf43f0a6ac6898dc4d5b9035c81c912fc3c964ad37206b9039a89a508f5416aa0bf0a320b0dc81ae40fc3e5e2d148aaadc81ae40f6a87244bb54d9aa6ea846b47aa37206b903caa1c912ed5366a9,0x74a8b2545a64f9a38498cf9466ca33b319d28cc9466d479c1ec8f0f058361a090595e1e0b06c34120b0a6a27c9136489dd44e92264913b0b524d17ca8b6545d9a2e95164a8bb89eb2c073026371356e40d7207244b70f8792c9566e40d72073533da11ea82d5416e1f0a122a8dc81ae40e4896e1f0f2592a,0x592a2d327cd1c24c67ca336519d98ce94664a336a3ce0e6478782c1b0d0482caf0f058361a0905853513e489b244eea2749132489d85a9268be545b2a2ecd174a8b2545dc4e59603d81e1e0b06c34120b324d17ca8b6545d9a2e95164a8b3a49a2f9516ca8bb345d2a2c9517993e6ce1268be545b2a2ecd1,0x184a3e819e0d8d06c750339751dc462748343c3c160d8682416549a2f9516ca8bb345d2a2c951771d89d1ec89345f2a2d9517668ba54592a2ee3b13e399196078782c1b0d0482c2f0f058361a090599268be545b2a2ecd174a8b25459d24d17ca8b6545d9a2e95164a8bcc9f36709345f2a2d9517668ba54,0x78782c1b0d0482ccf0f058361a090598e6478782c1b0d0482c29225d912f92c96a6328fa0672ea3a819e0d8d06c771189d2ad0ca51f40cf06c68363a819cba8ee2313a45a] = true := by decide +kernel
def p1_10 : AtlasEntry := (23, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,20),(20,21),(20,22),(8,19)], x1 ++ [(7,8),(7,16),(7,17),(8,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_10 : verifyLeaf 28 20 p1_10 [0x39429daa4da99606571c1cb60e5d072c83972843b541ae9880744032201d540ed407c16e7104d882744132209ca10ed506cae201b100e880644039429daa4da99607072d839741cb20e5ca10ed506bac2e1e70e0e1b070e838641c39425b87929260e1d070c8387284b70f2524e34755ab552af95cb654d,0xd882744132209ca10f82cccb51f42cda16750b328599eb070e209b104e882644139421daa0d89c4136209d104c88272843b541b134c0e209b104e882644139421daa0f8ac5626581c1cb60e5d072c83972843b541ae9880744032201d540ed406c16e7104d882744132209ca10ed506c2e201b100e880644,0xc880735032a81b72aa27c4136209d104c88272843e0b0aaa27c4136209d104c88272843e0b32aa27c4136209d104c88272843e0b330c8aa83f072d839741cb20e5ca10f82babb03cbc562d148a724d41d544f4817c4136209d104c88272843e0b132d47d0b36859d42cca1667ac9c135075513d205f104,0x32201ca14e5526d4cb032b8e1e5b0f2e879643cb9421caa0d74c403a2019100faa072a03e0b738826c413a2099104e50872a83657100d880744032201ca14e5526d4cb038796c3cba1e590f2e50872a835d6170e3c70f0d878743c321e1ca12dc3c94930f0e878643c39425b87929279a2aa07c4036201d1,0x8826c413a2099104e5087c16665a8fa166d0b3a859942cce583c7104d882744132209ca10e5506c4e209b104e882644139421caa0d89a607104d882744132209ca10e5507c562b132c0e1e5b0f2e879643cb9421caa0d74c403a2019100faa072a0360b738826c413a2099104e50872a83617100d8807440,0xe880644039a81b540db9d513e209b104e882644139421f0585d513e209b104e882644139421f0599d513e209b104e882644139421f05998647541f8796c3cba1e590f2e5087c15d5d81e5e2b168a453d26a0faa27a40be209b104e882644139421f058996a3e859b42cea16650b33964f09a83ea89e902f,0xa31e80caa1ee40d7207a44bf54dbaa6ea8468c72026231d89aa64063203d901f2a4ed087c0636031b537206b903da99f85c3c964a2ac6899018c80f640768436549f008d8046d4dc81ae40f6a27e170f25928aa9a31a868d439425f0d0d8686220b70a491a87284be1a1b0d0c4416e14940d1d503e201b10,0x7207b533f0b8792c94158d132031901ec80ed086ca93e011b008da9b9035c81ed44fc2e1e4b25055346350d1a87284be5a1b2d0d4416e1492350e5097cb4365a1a882dc29289a37206b903d225f8792c9466e40d7207a44bf0f25928caa237206b903f0f978ac5a2a0b6a87b9035c81e912fd536ea9baa11,0xbaa11ad1ca89881ca12f1a868d43e3a1b1d0dc2929425e350d1a87c74363a1b8525b1b89aaa68dc81ae40f4897e170f259284dc81ae40fcc374957d50daa86fc28cb2037206b903d225f85c3c964a0b7206b903da99a508f5416aa0bf0b85695404c463b1354c80c6407b203e549da10f80c6c0636a6e40d,0xadc81ae40f6a66b423d505aa82dc3e14641517103b425e750d3a87cf4367a1f8525684bcea1a750f9e86cf43f0a4ac68d8dc4d5b9035c81e912fc3c964ad37206b903da89a508f5416aa0bf0a320b0dc81ae40fc3e5e2d148aaadc81ae40f6a87a44bb54d9aa6ea846b47aa37206b903caa1e912ed5366a9,0x74a8b2545a64f9a38698cf9466ca33b319d28cc9466d479c1ec8f0f058261a090595e1e0b04c34120b0b6a27c9136489dd44e92264913b0b534d17ca8b6545d9a2e95164a8bb89eb2c073036371356e40d7207a44b70f8792c9566e40d7207b533da11ea82d5416e1f0a122a8dc81ae40f4896e1f0f2592a,0x592a2d327cd1c34c67ca336519d98ce94664a336a3ce0e6478782c130d0482caf0f058261a090585b513e489b244eea2749132489d85a9a68be545b2a2ecd174a8b2545dc4e59603d81e1e0b04c34120b334d17ca8b6545d9a2e95164a8b3a69a2f9516ca8bb345d2a2c9517993e6ce1a68be545b2a2ecd1,0x184a3e819e0d8d06c650339751dc462748343c3c16098682416569a2f9516ca8bb345d2a2c951771d89d1ec8d345f2a2d9517668ba54592a2ee3b13e399196078782c130d0482c2f0f058261a090599a68be545b2a2ecd174a8b25459d34d17ca8b6545d9a2e95164a8bcc9f3670d345f2a2d9517668ba54,0x78782c130d0482ccf0f058261a090598e6478782c130d0482c2d225d912f92c96a6328fa0672ea32819e0d8d06c771189d2ad0ca51f40cf06c683632819cba8ee2313a45a] = true := by decide +kernel
def p1_11 : AtlasEntry := (26, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,20),(20,21),(20,22),(8,23),(23,24),(23,25),(13,14)], x1 ++ [(7,8),(7,16),(7,17),(8,18),(8,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_11 : verifyLeaf 28 13 p1_11 [0x51f8586c2c3a16190b0ee27a99a32847c82b6415f070d8387b543a0e19070d399d474ea3f030d818740c32061dc4f52346508fc386e1c3e515b28aec38661c3daa1a13c5c6e2e3cea3a751ec5c662e3b89ea268ca11f870dc387ca2b6515d870cc387b543467838dc1c79d474ea3d838cc1c7713d40d0f38,0x1b070e9056482ba0e19070d99c1c360e1e751d3a8f41c320e1dc4f58346508fc386e1c3daa1d870cc3874a2b2515ab3c7c6e3e3b1f198f8f3a8e9d47b89eac68ca11f870dc387b543b0e19870e94564a2b5a7878dc3c761e330f1e751d3a8f713d54d19423e415b20af8386c1c3daa1d070c838694cea3a7,0x69d83a8e19470f83d16e7838dc1c79d434ea1d838cc1c6d289a3a386d1c3cec1a760ea38651c3e0f45b9e0e37071e750d3a8760e33071b4a068f2b978ac5b29968a4539785c3c160d84c34120b50d59423daa1f070d8387482b2415d070c8386c4e1e1b0f0f3a8e9d47a1e190f0ee27ac9a32847b543e0e,0xf83d16e7838dc1c760e33071e750d3a86d2b1a3a386d1c3a8e19470f3b069d83e0f45b9e0e37071d838cc1c79d434ea1b4aa68cec1a760fa386d1c3a8e19470f83d16e6750d3a87e0e37071d838cc1c6d299a33b069d83e8e1b470ea38651c3e0f45b99d434ea1f838dc1c760e33071b4a468e8e1b470f3b,0x1e170f05836130d0482dc357226d9137ca9b654dd226c91374a9b254d9f3468e8e1b470f3b069d83a8e19470f83d16e7838dc1c79d434ea1d838cc1c6d2c9a3a386d1c3cec1a760ea38651c3e0f45b9e0e37071e750d3a8760e33071b4b068e8e1b470ea38651c3cec1a760] = true := by decide +kernel
def p1_12 : AtlasEntry := (26, e1 ++ [(5,10),(7,11),(8,12),(9,13),(10,14),(10,15),(11,16),(11,17),(12,18),(12,19),(7,20),(20,21),(20,22),(8,23),(23,24),(23,25)], x1 ++ [(7,8),(7,16),(7,17),(8,18),(8,19),(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_12 : verifyLeaf 28 15 p1_12 [0x161b0b0e858642c3b89ca668ca11f20ad9057c3c361e1e550e878643c34e6751d3a8fc0c36061d030c8187713948d19423f1e1b8f0f9456ca2bb1e198f0f2a8684f171b8b8f3a8e9d47b17198b8ee27289a32847e3c371e1f28ad945763c331e1e550d19e0e37071e751d3a8f60e33071dc4e503438f0f34,0xc3a415920ae878643c3667070d83879d474ea3d070c8387713960d19423f1e1b8f0f2a8763c331e1d28ac9456acf1f1b8f8ec7c663e3cea3a751ee272b1a32847e3c371e1e550ec78663c3a515928ad69e1e370f1d878cc3c79d474ea3dc4e55346508f9056c82be1e1b0f0f2a8743c321e1a533a8e9d47e,0x60ea38651c3e0b45b9e0e37071e750d3a8760e33071b4a268e8e1b470f3b069d83a8e19470f82d16e7838dc1c79d434ea1d838cc1c6d281a3cae5e2b16ca65a2914f5e170f05836130d0482d4356508f2a87c3c361e1d20ac905743c321e1b138786c3c3cea3a751e878643c3b89cb268ca11e550f8786c3,0x45b9e0e37071d838cc1c79d434ea1b4ac68e8e1b470ea38651c3cec1a760f82d16e7838dc1c760e33071e750d3a86d2a9a33b069d83e8e1b470ea38651c3e0b45b99d434ea1f838dc1c760e33071b4a668cec1a760fa386d1c3a8e19470f82d16e6750d3a87e0e37071d838cc1c6d291a3a386d1c3cec1a7,0xe33071e2513313d3901034785c3c160d84c34120b70d5c89b644df2a6d9537489b244dd2a6c953674d1a3a386d1c3cec1a760ea38651c3e0b45b9e0e37071e750d3a8760e33071b4b268e8e1b470f3b069d83a8e19470f82d16e7838dc1c79d434ea1d838cc1c6d2c1a3a386d1c3a8e19470f3b069d83e0b,0x8d1ea237511da10ed4466a23e011b008da95346680d3407c61b630dda10f9606cb036a4cd19a034d01f186d8c376843e181b0c0da9234795cbc562d94cb45412b50fd136e89bf54dbaa6ed136689baa11a33c1c6e0e3b0719838f1289989c9e8056a1fa26dd137ea9b754dda26cd1375423467838dc1c760,0x1393d10ad43f44dba26fd536ea9bb44d9a26ea84684f171b8b8ec5c662e3c4a26627a7222268f0b8782c1b098682dcf071b838f9516ca8bb0719838d1aa7313e39b121355a10f8c36c61bcd01a680f9e06cf036a64d16843e30db186f34069a03e381b1c0da98347a98dd4c76843b5319a98f80c6c0636a5,0x80d3407c7036381b53068f531ba98ed0876a633531f018d80c6d4b1a3d446ea23b421da88cd447c0236011b52a68cd01a680f8c36c61bb421f2c0d9606d499a334069a03e30db186ed087c3036181b52468f2b978ac5b29948a8a56a1fa26dd137ea9b754dda26cd13754234278b8dc5c762e33171e25133,0x44dba26fd536ea9bb54d9aa6ea8469ce061b030e818640c3c4a2662727a415a87e89b744dfaa6dd5376a9b354dd508d39c0c36061d030c81878944cc4f4e4848d1e170f05836130905b9e2e37171f2a2d951762e33171ab54e627c7363426ab421f186d8c379a034d01f3c0d9e06d4c9a2d087c61b630de6,0x289989e9c9899a3c2e1e0b06c34120b739116c88be061b030e818640c34689cc4f8e6c4c4d56843f131b898ec4c66263e031b018da99345a10fc446e223b1119888f8046c0236a60d1e61b730dda10f34069a03e781b3c0da96347986dcc376843cd01a680f8e06c7036a54d1e572f158b65a291524ad43f,0x888dc44762233111f008d8046d4c1a3cc36e61bb421e680d3407cf036781b52c68f30db986ed0879a034d01f1c0d8e06d4a9a3cae5e2b14cb4522a695a87e89b744dfaa6dd5376a9b354dd508d29c2c36161d0b0c85878944cc4e4f4c2b50fd136e89bf54dbaa6ed5366a9baa11a538586c2c3a16190b0f1,0x79d434ea1e350d1a86d4f0f1d328eb906c3c3b0f19878f2f4697a33964d14c839d51d330e74479d434ea1e350d1a86d4a651b878e9906c1c3b0f19878f274693a33960d1534785c3c16098682416e7222d9117c2c36161d0b0c8586ad13989f1cd8d89aad087e2637131d898cc4c7c0636031b53268b421f,0x330f3a869d43c6a1a350da95ca371f1f070e990763e331f1e4e8d274672c1a2c68f0b87836130d0482d4f0f1b878ec3c661e3a54592a2d3aa7313e39a1e1f2b978b6532d148aaadaa1fa26dd137689b344ddaa6cd53754235a3d519543f44dba26ed136689bb54d9aa6ea846b472a0d53aa3a641d730ef44,0xc261a0905a9e3e371f1d8f8cc7c74a8b2545af54e627c7343c3e572b16ca65a291565b543f44dba26ed136689bb54d9aa6ea846ac7ac32a87e89b744dda26cd1376a9b354dd508d58e581aaf5475c83bd11d730f3a869d43c6a1a350da9e3e3ae51f0f0eb90763e331f1e5e8d2f4672c9a2b9077aa39d11d,0x44d9a26ed5366a9bba11b11ec8caa1faa6dd537689b344ddaa6cd53774236239919341abc3c160d84c34120b538386c1c3a4459222e838641c34e89cc4f8e68787cbc562d94cb4522b0b6a87ea9b754dda26cd1376a9b354dd508d98f606550fd536ea9bb44d9a26ed5366a9baa11b31cc03560d1e170b06,0x3c160d84c34120b53c2e1e0b06c261a0905a9c88b6445f2a2d9517488b2445d2a2c9517713a6da0f68785c3c160d84c34120b539116c88be545b2a2e9116488ba54592a2ee27cdb41cd03538782c1b098682416a70f0d8787488b2445d0f0c8786bd13b89f1cd070b978ac5b29968a45656d50fd536ea9bb,0x785c] = true := by decide +kernel
def a1 : List AtlasEntry := [p1_0,p1_1,p1_2,p1_3,p1_4,p1_5,p1_6,p1_7,p1_8,p1_9,p1_10,p1_11,p1_12]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv1 : verifyCoverRoot a1 23 r1 [0x9102aa55f2b96cba541407144d24503ce34c2ca2481c61440c20400b51349140f38d30b289207185103081001cf34785c3f1789aa692281e71a61651240e30a2061020019c6840e2a251f0b86c3a131147c2e1b0e84c5e170d8583a12d386c2c1d0969a2c198c84a4c198c84a4d562e0494d1e490b923a15,0xf0583411d51349140f38d30b289207185103081008d44d24503ce34c2ca2481c61440c20401f4c8144d24503ce34c2ca2481c61440c20401b4881552af95cb65d2a2a238a2692281e71a61651240e30a20610200ba89a48a079c69859449038c28818408026990289a48a079c69859449038c2881840801e,0x24503ce34c2ca2481c61440c2040336585d65544d24503ce34c2ca2481c61440c20402f38d1d168d44a3e170d8574d1a8947c2e1b0aebc2e1b098782c1a090acaa89a48a079c69859449038c288184080569902caa89a48a079c69859449038c2881840804e9102a251f0b86c3a151147c2e1b0e85456130,0x6585d65544d] = true := by decide +kernel
theorem ref1 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 10 e1 x1) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv1
  simp only [a1, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_0
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_1
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_2
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_3
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_4
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_5
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_6
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_7
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_8
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_9
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_10
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_11
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_12
end W3Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  rcases hpat with h0 | h1
  · exact W3Cert.ref0 ctx hn28 h0
  · exact W3Cert.ref1 ctx hn28 h1
