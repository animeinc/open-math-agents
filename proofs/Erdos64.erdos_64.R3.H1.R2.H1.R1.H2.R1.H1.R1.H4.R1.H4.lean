import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H4.R1.H4`

Closes all even cubic orders up to `N = 28` avoiding `C4, C8, C16` using 960-bit
bitmask certificate streams (422 words across 37 chunked leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,8),(7,10)]
def x0 : List (Nat × Nat) := [(5,6),(5,7),(5,8),(5,9),(6,7),(8,9),(10,11)]
def r0 : AtlasEntry := (12, e0, x0)
def p0_0 : AtlasEntry := (19, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,18)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 28 17 p0_0 [0xe62967c5bd075e1c2d41d6314b0885e062d497345940cca077a23e961b4b0da147e1d350ac8ca077a23e961b4b0da147e1d350ac9a387a293c819a8a4d20678e23d181aab452790335149a40cf1c47a303551a14fa506d283e075b858262496351c6a8e370f068381396b55ac5b2e9524d0abb0b8783813d,0x1da14f8d06aba36341d0b0cc82887642f9217f51cea8e7f2b978b45554588e4c0726832e91f950f4706baf351d260dcd47c2a3d181d8535e6a3a4c1b9a8f8547a303b0a0a870a920c3a150b4783412d55c0cae0765033281dc64fa586d2c3cb11d4b0db94a1b250ddc42fa506d283a941b85826ab075983a,0x949b2860ae899744ed0a7a8535429f8782e1317184eb0a658539941f054e6066a543d181d850958cb2c65d186f414ea0a7f0f0652e13534c12c439341e880d4126a203c609e8e0d852683d101a824d44078c13d1c1b0a5047268bd105a882f1c47a3035d6a38d51c7e170f068272f4298cb4dc6c66363d5d,0x9e8e0d8528239345e882d44178e23d181aaae70f429ba14c60a66853b429f1a0d8d0742c3f0b84c8a4c3d471aa38fc2e1e0d0575a8e35471f85c3c1a0aea5047a10b5085e388f4606a95550e1a8c35461f0762c1e8d44955d132e89da14f50a6a853f0f05c264ac659632ea6c7aca3d341f260d5946c983,0x7e170f068272ae899744cd0a7a8535429f07c2e1325632cb197a683d65194d8f9306aca364c1ca4d94305744cba266853d429aa14f83e17098b8c2718530c29f054e6507303352a1e8c0ec284ac659632c8c37a0a75053f07c329709a9a609621c9a0f4406a0935101e304f4706c29341e880d4126a203c6,0x83d0a6e853b4299a14f50a6a853f0b84c5c613f499ba4ced26732833499cc0cd4a87a303427186d8c37461b230de829d414fe194b84d4d306a38d51c7e170f0682ba6bd1ba14ed0a66853f429f1a0d8d0743c3f0b84c968a3a2059102f8817c6e36371f718f6f46b2a2e351c6a8e3f0b8783415d6a38d51c,0x7a14dd0a768533429ea14d50a7e170993a6c6d363a9b1eb28ca6c7c9835651b260e526ca1] = true := by decide +kernel
def p0_1 : AtlasEntry := (20, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,11)], x0 ++ [(10,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 28 32 p0_1 [0xb51b858262b0719838f41c6a0e398819e14c62078543c0e184d0d0953075a0dad076d4336a1b068ef04741d3d0a89ad076d4336a1b068ef04741d3d0a8ad9066c8368d1b06aee2c1b0a68d906d1a360d5dc583614d3460ea306a213d109e8d0f184692a8c1a884f4427a343c611a48c1a750eb70b04d4e3c,0x1a86c8d38c11a0c0f1e87a15153d0c9e86e0236531ce30f3207d023c7a1ac96186ae23a209a204eba472113e0aa95c4744134409d748e4227c1552718dd0273883d4b06c29a5749cc52e51175170a0a71978f4b70b04d523c55d0cae87d6836b41db50cda87b423b989d5a0db9483b241df5a8dad47734ba,0x2113616882d4416ae9398a5ca22dc3e1513a14ef107253354b06c29abc41c94cd52c1b0a6af197246bcfa5b04d5044585c3c13d1450e54462a235cc5d862f4426a213e685d712d43516e1731e519628cb5863ab89ca3e1b0a28d6866343ae859742f7706a343eb41b5a0d1d0746a3324d1137031b81b1a0f,0xf2c4752c3553a58cd2c6f1ebe941b4a0f83d761a8b04c4d603f851d730f2d07e3c3d5c1ac9e3c7586360a9f078f5607e1513c78eb0c6c153e0f1eac0fc282e941b4a0ea506c1354d116a233511ee62d7317a2135109f342eb896a1a8a536186b0c35711bc28d10275d239089b096186ae237851a204eba47,0x83add2c1317c28e2607b0c3cd01e180d756e6389a1e6d0fc1c7a1c370a0b298fe1b0a2a498d4aa583614d5be8cdf46e96334b1f4a0da507c1ebb0d458264b5819ac0dab87d5c3ee03d618d82a7c1e3f0a130604a198dc0d91a648d3e961f884dc426d2c3cb11d4b0d54370364699234fa587e2137109b4b0,0xfa5b04d54446a552c1b0a6b2877246b4a1d891ae7197d36369b1b04d9943b9235a50ec48d7d36369b1b04d92344d34c69a76e6b9e89f4d8da6c7e0eb74b04c4d1c3f851c4c0f61879a03c301ae99bc79b831235dc1cd60e7d363d839b4d8d826cbba1cf08d83478f43d0b2ae601a69db9ae7a27d36369b1f,0xd42cab98068a77d13e8b1cb9ada2c7e1ebf4b04c553035861bc28f140796035d54d0e5cc78b43f0f1e970fc282aa2254462a23dcc5ae62f4426a213e685d712d43514a2b88f6186b0c37851a204eba472113616c30d6186f0a34409d748e4226c25749e882d4417314b9445f85c282e351b1a8ec8d778cbc,0xd4c0de1479a03cb01aeaa6876e63cda1f878f4b87e1415911941b9235a506c48d778cbe8b1b458d826cca0dc91ad2836246bbc65f458da2c6c13648d134531a29df44fa2c72e6b68b1f87afd2c13134f0ea606b0c37851e280f2c06ba66f1e6e0c48d7b0735839f458ce0e6d163609b2f84737436051e7d0,0xc28aca1dc91ad2876246bbc65f4d8da6c6c136650ee48d6943b1235de32fa6c6d363609b24689a698d34efa27d363b735b4d8fc3d7e960989a787b0c3a981bc28f340796035d3378f3706246bd839ac1cfa6c6707369b1b04d97c23bba1b068f3e87a1655cc034d3be89f4d8edcd6d363f0f5fa58262d861,0xa17ca836541e880c9a16a2034851a410d99a607d12f7356b9abee0dbd12db836cc6302a547a0535029e82aca546a0abe0d04e54d0be541b2a0f44064d0b5101a428d2086d4a941ec28d6147c9032941b240d208ea16164e15283d851ac28f920652836481a8585a0535029e82aca546a0abe0d04e4d30786,0x618eb0c7f4ba58262a180904728c3b831ec18d60c731033831cc18d42d49b81dc18f60c6b06395e19c18fe0c6a165260ce51076033d019a80ce48566033e09ca48d76033d019a80ce57066033609ab618eb0c7f4ba582628182a507b0a35851f240ca506c90350b52a507b0a35851f240ca506c90350b0a9,0x13ee05bc22db817cc4bae85b8568e693f185e462dc616918bf8a5e8542c29445d0a8e4857c5a32151b168f8272f4ba58262a980904768c3b871ec38d61c670e39881cc38d42d4bb81dc18f60c6b0633831caf0fe0c7a165261ced1076073d039a81ccc0e7242be09cac8d76033d019a80ccc0672b83609ab,0x5a822e4117e170a89c801c19f120d89076033e251b128e4826603354f04e9c7036381f150d8a87314343819464d42926a03d2e960988af26ae13f845eb84fb816f08b6e05f312eba16e15639a4fc617918b7185a462fe297a150b0ad11746a3b215f368c8d46cda3e09cac60f4ba582626bc9eb84fe116ae,0xe147b0c35861bc28f9a175d236a6c31d618fe170a08e2e75b83b839ec1cd60e76b833839d45826cb511d640f45a6a2d3b211a1b0f150692ca00e2675b83b819ec0cd60672b833819d45826cac81da88f45a6a2d39211a0b0f150692c2028804f89f1e0d8f077053e8a1b450e78267053609b38816c40bd04,0x6708c31511f40cd28e68785c282b5c1d6e0ee0e7b0735839cd78ce0e751609b3280f0b85052b838dc1dc0cf6066b0338af19c0cca2c136785c282c2038d06c683a0a1c6e0e774641434341d44a26cd793abc9fc2e1415901c2836141d050e37071ba320a1a0a0ea251366bc9d5e4fe170a0aa80e205b102f,0x7c28f6186b0c37851d748da96e07f851ec30d6186f0a3ae91b532d0b703fc28f6186b0c37851d748da98684440ca327c18360c1ec0cd60] = true := by decide +kernel
def p0_2 : AtlasEntry := (20, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,16)], x0 ++ [(10,18),(9,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 28 16 p0_2 [0xf5067424399d1e814c8487a6835341e04d9cd03b411d0a0e62064283c681a8782c2b411d0a0e62064283c681a8782c2348dda09e854642a354ea783813d7102e8546c40b2151b368f8381395306c9837a707e0b070262a2615386ce13a9d1f0682c1f0d851470ab6055f0682c1b0a6898376170f05838131,0x60e97c66cc1e34506a2836741aa24d88272843d381e744d95a28b5145b3a2e5447a743ce11ac8cb07cb83f029f2d0ec0a6cb4365c1e2e0d17066ccba1f1a0ecd26c683c581a2c0e8d06a2da89f2d0d96878b8345c1d2d0ed262b1e3538ea9c7670bf168ac5f2d952522c5c2ace157c1a0b06c29a98198c0c,0x341a8b6a27cb4365a1e2e0d17074b43b498a478d4e3aa71d9c2fc5a2b17cb655958b16203d141a8a0d9d06a8939421e9c0f3a26ccb105e8a2d4516ce8b5457ca88f4e879c235a5880f4506a2836741aa21e5457a74bce15b134b0c320b346b347d4aa54bc13d1d70dd747e053e1a1d814d8686c983c4c1a2,0x3d141a8a0d9d06a8879515e9d2f3856c4d2430c82cd1acd1f52a952f04f435c335d1f814f8686c34366c19814f1b068d83a5f19b3078d141a8a0d9d06a8936209ca10f4e079d136568a2d4516ce8b9511e9d0f38469230c1f2e0fc0a7cb4365a1b2e0cc0a78b8345c19b32e87c6836341d9a4f06068303a,0x9f0682c13514f0fc266e133b099b3a4cc267a70369e1ccf0f4e86aceb51b5a8f41a756a35069b102cad47c13930d1a9c354e1b384f834160f86c2c254e1b384f834160f86c2c2d4e9aa74d63d1a8b4783412d5880f4506a2836741aa24e5087a703ce89b32c417a28b5145b3a2d515f2a23d3a1e708d2962,0x7814dc0a7a053b029a814cc0a7c1a0b04d9d14368a1ec14ea286b05362059450d9907413a50d1e0537029e814ec0a6a053302] = true := by decide +kernel
def p0_3 : AtlasEntry := (21, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,20),(11,18)], x0 ++ [(10,18),(9,11),(9,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 28 29 p0_3 [0x8bb511d460e4417a343c611ae95186c613a8d1f0583e1b0a28cb07e0d3e5c1f250d9286cb83c5c1d834d17066cc9a1f0a0d85078b03b349a2c0e8506aae30bea31d518ec617e2b17ca92e4a1b250f17068b83a4a1f8652625429c918ee357c160d8535044706ad8357c154b06c29ae0d87c2e194b04c4e3c,0xc1f0b04d9c9a3acc59662ea286c9a3c2419450d0907293240d15c532e29b1a4ee787e3539a19a9c0f4687615a34c171abe0d5d44a3c154b06c29aae099704e848731a3d069e9a0c8486a8335341b634cd954c28a0d8d076843a289c880f5127a303c689b098d076843a289c880f5127a303c689b094516c6,0x708d74a9c36709d4e8f82c1f0d85146583f069f2e0f9286c94365c1e2e0ec1a68b833665d0f8506c283c581d9a4d16074283557385f538ea9c7670bf158be5497250d92878b8345c1d250fc369312a14e58c7c154b06c29a82238356c1abe0aa583614d706c3e170da58262a1e341a75c132e09d834d41a7,0x17514365d1e120ca2868483b4992068ae299714d9d27a703f1a9dd0cee787a743b0ad1a60b8d5f06aea251e0aa583614d5704cb827424399d1e834f4d0642435419a9a0db1a66caa614506ce83d449d144ec4076843d381e744d84ce83d449d144ec4076843d381e744d84a28b6745d4e0ec4176a23d3a1e,0x928d85075823c581e4a0e24268b03cb81a85a8cb8330a1b250eb8278b8345c1d42afc3693530a0ea6278b03c941ca88ecd268b03a141b08c286c943acc5e2e0f25468b83a4a1f84c55c53e251b128fa14750a3b0acaa3c154b06c29a8222c3e170f04f5a0d3ae099704ec1a6a0d3e0f85826ce5d1d662cb3,0xab5819ac0f4147d0a35051b428f5c27a1625ae0cd707934bd9a5ea14d50a7c160d74c9260250cf70478c339411a30ce516661d0a8565b823c619ca08d186728b330e8542b26b81e828fa146a0a36851eb84f42c2d9a5b5c2f50a6a853e0f85826252ea782a960d8535905b482df07c2c1354d1065c365819,0x3614d5a60cd30651d3c9a5ea74d53a7c170b04c9698334c1fa60cd907eb43d5f1b5a8d57c674698129e654f3cc11e33cfd0468cf39439e8542ca2a79e608f19e7e8234679ca1cf42a165250ef2076903b28fa782e1609a8a3a7934bd4e9aa74f82e16098b2687c75363a9e984f5e0682926353c154b06c29,0x422788135089a204f142641d0b2b5117882b5445a20af1457288b68d8575598bd029a814f2e17c1f0b04c56445960ccb07cb4365a1e2e0eb8268b83a855da7c26ce341b1a0ecd278b03b511d4c4d160746836131a0ecd278b03b511d4c4d160746836172d0d96878b83acc5a2e0e9687e1315511a9e0aa58,0x86c143a4c5e260d13074143316d0cd6867c29b614dc84cf1866c2824382c1f0d851457135609a50eeb827903b481dca2eed3c1f0b04d9a113c409a844d10278a1320e8595a88bc415aa22d10578a2b9445b46c2b2acc5e834d41a7970be0f858262ba20ae26ac134a0dd704f2036901b944dda783e1609b3,0xa06e53c1609b345179033c619a40cd186788339499b0b9697498bd129a894f2617c16098ac9064c1bb52fb217c34361a1e260e98268983a095ca4d89a139a89f0d0d86878983a4c5a260e868662da19ad0cf8536c29b9099e30cd855483260dca97c90be0a1b050e9827898344c1d04ae526c4509c544f82,0x4a5e82af4e16a0ab5385a510d52ccd3239286c943d051e9c0d4146a7034a25a8584c943d051e9c0d4146a7034a25a8584c347158be5b2a49362694bb9a09d304f217690bb941dca782c13628a2f20678c334819a30cf106729336176d2e9317a2d35169e4c2f82c1315d208b134a4dc504e9827909b484dc,0x3c1609aa51073143d031f418d40c6d0639031a858929b4f05826ab1a18e07cd4366a1e1c0e628687036a25e350d42c4e9a1d4d0f4066a033c241a120e6262a9a18e07c54362a1cc50f0e0687032a25e150d42c4e8a1d450f4066a033c241a120e626281a39296c94bd055e9c2d4156a70b4a21aa599c94b6,0xd145a8a2f42a1622870f3a27c9c364e1f160d8b07c1609928c0700de284f8286c14394c5e160d66968583324180a0c3c689f230d9187c58362c1f05826473034276a13bd089f08ed4226c23bd4aa598c604a6d3c1609aad1077143d071f438d41c6d0e39071e85897344a6d] = true := by decide +kernel
def p0_4 : AtlasEntry := (22, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,20),(11,21),(15,14)], x0 ++ [(10,18),(9,11),(9,16),(11,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 28 13 p0_4 [0xac4ad88176a23d1a1e308d12928223835671ab60d5f0552c1b0a6ad046387398c1ec68f0907a6c338d1a120d9a07cd036a0e34e6347a0d3c251e9a0c848684a35419a9a0cd438a7261de8c1fc3c170ca5826298c1da88d9b87cdc3c4a1b450d2564c706ace356c1abe0aa583614d130efc3c1b0b8652c131,0x50f090651434241ca4c90344714c38a6c693f1a9dcf0e6866a703d1a1d8578d3068a0d4506c683b421c880f5127a303c689b294506c683b421c880f5127a303c689b2b4516a28b6345da88e4417a343c611a4aa8870698e34f8986c4c350559834ec1a74ae3f0f05826cd461aa30d8c27c160f86c2aad895,0xf9346c9a3c2419450d0907293240d1e1337099d84cd8d2773c33099cd0cd4e07a3435e34c1a8c35461b184f82c1f0d8554e0d3b069f130d8986a0eb3069f834e97c7c1609b20a8d461aa30d8c27c160f86c2aad461aa30d8c27c160f86c28aae099704f41a6a0d33069f8782c1365662cb317c9a364d1d4,0x3c1a6e0d3b069e834d41a660d3e0b04d9d14368a1d45] = true := by decide +kernel
def p0_5 : AtlasEntry := (22, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,20),(11,21),(15,18)], x0 ++ [(10,18),(9,11),(9,16),(11,18),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 28 12 p0_5 [0xce4e813d409aa04f83a988b0535ca836541e5a8f1507541345419aa68889a5d1a8fc3c1b0b8582622651a652f9d46cea3e0f5b07ad512791e0b0538ce83f511e740e9d07e4234e81b2b9d46cea36305d3a8fca27c160aa94057a98354c1f85c3f1356a60d5307e170fc4d523044d2e8d47e1e0d85c2c131,0xa213daa9281a35026a813e0ea622c14d1070d8d07c3036181f1a0f0606b623b411cb40d0606cc6871b190fa706d383e321ea78e5b47a183709c98d47a02b5015f1a8d6827c170b04d554c6a04d5027c1d4c45829a220ded44dad47cae36571e2b8ea8868ae3f0ab38c86d643e541b2a0f2c87aae35571e86,0x71a0d8d07c3036181cc84f060718234181e85a9c6a36351e80ad4057a9f0f05826c8b438d06c683e181b0c0e642783038c11a0c0f42d2e351b1a8f4056a02bf0f05c2c1356628f8906c483e151b0a8d3146908be0b07c2acd047a823f8e06c703c427] = true := by decide +kernel
def p0_6 : AtlasEntry := (22, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,20),(11,21),(15,20)], x0 ++ [(10,18),(9,11),(9,16),(11,18),(15,14),(15,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 28 13 p0_6 [0xac4ad88176a23d3a1e708f12928223835671ab60d5f0552c1b0a6ad046387399c1ec68f0907cd0338d1a120d9a06a6c36a0e34e6747a0d3c251e9a0c848684a35419a9a0cd438a7261de9c1fc3c170da5826299c1f370d9b876a23c4a1b450d2564c706ace356c1abe0aa583614d130efc3c1b0b86d2c131,0x50f090651434241da4c90344714c38a6ce93f1a9e9c0ee86773c3d3a1d8578d3068a0d4506ce83d449d880ed087a703ce89b294506ce83d449d880ed087a703ce89b2b4516a28b6745d882ed447a743ce11a4aa8870698e34f8b86c5c350559834ec1a74ae3f0f05826cd4e1aa70d9c27c160f86c2aad895,0xf9746cba3c2419450d0907693240d1e1337099d84cd9d27a7033099dd0cee787a7435e34c1a9c354e1b384f82c1f0d8554e0d3b069f170d8b86a0eb3069f834e97c7c1609b20a8d4e1aa70d9c27c160f86c2aad4e1aa70d9c27c160f86c28aae099704f41a6a0d33069f8782c1365662cb317cba365d1d4,0x3c1a6e0d3b069e834d41a660d3e0b04d9d14368a1d45] = true := by decide +kernel
def p0_7 : AtlasEntry := (23, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,20),(11,21),(15,22),(17,16)], x0 ++ [(10,18),(9,11),(9,16),(11,18),(15,14),(15,18),(15,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 28 12 p0_7 [0xf05826c74a59414ed2978a834541d46c29a2511e846f15868ac3c541aa88d2505c54c4e28478b03c2a1ca88d160742835d54d2e8547e1e0d8582626909f2a8d9547c61b9289d2a8f82c15632a0f54472423c281d2a0d0a0692d055eb60cc066ad8398f84d5ad833019ab60e63e13550a8fc3c1b0b04c4c40,0x94542f170785039421d348d1707c0636164c1a88b8a85e2e0f0a072843a691a2e0f80c6cca98bc509f160f85479513d348d160f42876160c0994bb2c19960f50e7a183d055aa1cd4307e1366920d4907a10bc5b1a2d8fc2aa9182a6271423c581e150e54468b03a141ae98546e94b32c1f360ce16750abf0,0xa989c508f160785439511a2c0e8506d4b2c19960f9b0670f3f0f05826c8342a6271423c581e150e54468b03a141b4aa69742a3f0f06c2c1316a22e2a178b83c281ca10e9a468b83e031b12a62f1427c583e151e544f4d234583d0a1d99b606a20e2a07c0c32621aa20d8187816] = true := by decide +kernel
def p0_8 : AtlasEntry := (23, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,20),(11,21),(15,22),(17,19)], x0 ++ [(10,18),(9,11),(9,16),(11,18),(15,14),(15,18),(15,20),(17,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 28 14 p0_8 [0x77903b481df8783a9609b341473693e851a828da1478613d0b0b41473693e851a828da1478613d0aea498d429aa14fc3c1b0d458262eb41b5a0ed607c903ab4195a0d9207d5c36a66d0d3686d583d571d5a8cad46aae3eac19cb50a6a853a8f0583e1552a14ea3c160f8554d306a14d50a7e1e0d86a2c131,0xe8519828d8386d0a3a0c1aea470d4f0552c14d7652db2976c13e6c1e328f4d06cd835341ea4d96883e6e1f438d9b86d0e3cca1a4b9b87d0e366e1b438f328692c2639296c94bb609f360f0947a68366c1a9a0f526cb441f370fa1c6cdc36871e250d25cdc3e871b370da1c78943495d30ca1b250de50ed28,0x13d1b1a8d8f8d0645a36341ea7c3c13664e1d5836ac1eab8d55c7e1e09cb4d17d5c36ae1e882e5047504b5105eb88da9d5836ac1eab8d55c7e1e09c84587a36351b1f1a0f174645c36341ea7826c5071e516ed106945bcba1a4b270a1c09437c1a3d071a838f830791a3230db060f82c1367060f83879183,0x7560dab07aae35571f8782a44389f0e8f41c6a0e3e0c1e4e8d8c36c183e09b24a0eac1b560f55c6aae3f0f04e56c] = true := by decide +kernel
def p0_9 : AtlasEntry := (23, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,20),(11,21),(15,22),(17,21)], x0 ++ [(10,18),(9,11),(9,16),(11,18),(15,14),(15,18),(15,20),(17,16),(17,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 28 21 p0_9 [0x11e30cf50468c339459e8542bac619ea08d186728b3d0a8574a5d4f0552c1b0a6b20b69413482df05826a9aa3c1c6e0e35071df14f89c689036271d068f42bc66c1b250ed8278d834485a360e8357a9353250ed8278d834485a360e8357a9353250ed3178d83c951e544d1b074943315c782a960d8535054,0x9a50eeb827903b481dca2efc3c1b4b04d9a113c409a844d10278a13a0e8595a88bc415aa22d10578a2b9445b46c2baacc5e834d41a7970bf0f058262926353c154b06c29a3781e828fa14766935051b428f6c27a16e5b60cdb07d34bd429aa14f82c1316908d4847c943d0d1ebc0d4346af03d0a51a60ec,0xc1316150cb134a0ddb04f20379413480dca26f53c1609b345179033c619a40cd186788339499a4ad317a05345a5a814f3617c16098aea866c19352f9686cb43c6c1a642ed8268d83a0d5ea4d8da13e5a1b2d0f1b07b513b4c5a360e968662da19ad0cf8536c29b9099e30cd256546a782a960d8534471346,0x943d051e9c0d4146a7034a25a8599c94364a1e828f4e06a0a35381a512d42ccd3239286c943d051e9c0d4146a7034a25a8524c943d051e9c0d4146a7034a25a8524c3470583e1b0aa9b626943bb609e40ef6826903b945dea782c13628a2f20678c334819a30cf10672933495a62f41a69b4b5069e6c2f82,0x3d071f438d41c6d0e39071e85298346a78369609aa51073143d031f418d40c6d0639031a8529a9e0da5826ab9a18e07cd4366a1e1c0e628687036a25e350d4294e9a1e80cd4067848329a1a120e6262b1a18e07c54362a1cc50f0e0687032a25e150d4294e8a1e80cd4067848328a1a120e626281a39286c,0xd145a8a2f42a14a2870f3a27c9c364e1f060d8307c160992890700de284f8286c14384c5e060d66968183324120a0c3c689f230d9187c18360c1f05826472434226a113d08df084d4236c213d0a8598c486a78369609aad107714] = true := by decide +kernel
def p0_10 : AtlasEntry := (23, e0 ++ [(6,12),(7,13),(9,14),(8,15),(15,16),(11,17),(17,18),(10,19),(9,20),(11,21),(15,22)], x0 ++ [(10,18),(9,11),(9,16),(11,18),(15,14),(15,18),(15,20),(17,16),(17,19),(17,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 28 22 p0_10 [0x9b1d2965053b4a5e2a0d150751b0a6894478ac3508da2b0f1d06ea234959713423c581e350ed44753134581d1a0d75534ba351f87836160989a427cea36751f186e9d472513e0b0558ce83f511e140e9d0724234281a4b4157ad833019ab60fc331356b60cc066ad83f0cc4d546a3f0f06c2c1313161644,0xbc5c1e340ed086a88b45c1f038d859305348e6a178b83c681da10d51168b83e071b329a473427c583e351ed44f53174583d1a1d858302652ecb066583d439e860f4156a87350c1f84d9ac835641e2d8d42168b63f0aaa4609a11e2c0f1a876a23a989a2c0e8d06ba6351ba52ccb0670b366c1d42afc3c16,0x553124c70583e1b0a2a68478b03c6a1da88ea6268b03a341b52cb0665833879b360fc3c1609b2cd09a11e2c0f1a876a23a989a2c0e8d06d2a9a5d1a8fc3c1b0b04c54d239a85e2e0f1a0768435445a2e0f81c6c4a691cd09f160f8d47b513d4c5d160f4687666d81a8839a81f070c9886a88360e1e05a535,0x60f86c2aa6980aac7941be121d290f506794a3d541aa0cd55066ce871f0a8e9547d5a38c41b568f8272d029a814fc3c160d14c4c486a782a960d853469139441e404f182690134609e204e5226a16233c4f134759a3d4f1ad04d53c7a183e09cb1827b413c80dad04d2037c1609ab511ea88fe0b07c36155,0x7c160f8559734642cd2167b12bd459aa2cf82c1f0ab246889a5e814d40a7e1e0b04c48b13a589f190f2837c963d2c1b190d92c6a583f09b36937a11b508df0583e1555cc1134bd029a814fc3c16098b2827c9439961e828f4e06c9435051a9c0d2826cc45a5c4d2e504fa0535029f8782c1316a14d50a7c1,0x3d105d4d0eb306a20bcf11e9c0d88c6132309e84ad42578a139095a4ae98a1c32827a9e34a09aa78fc361e0d05459413d4f1a504d53c7e1b0f068272aa632836941bc80da406fc3c1609b18607c6c36361f0c0eb2078f43e0e991e0d83a684c1a32836941bc80da406fc3c1609ab2916948ba621e426d213,0xf0682a2ca09ea78d2826a9e3f0d878341391e20de20fa954d85384b8374299a14e8d87c683c6d191b0d8d0749c33265319683d101a824d9a2696835101e704f4f06d2cb11e882d2c46a20bcf11e9c0d8420c374299a14e8f87c683c7d191f0d8d0748c33226c0c8c2790534829e7d0f430692c2609687962,0xca1db090f506794a3d7419290d5066ae833674b8d8547dda38c4192a8dbb47c1396834d41a7e1e0b068a6262e2e98d4f0552c1b0a6bd0a7685374299a14f50a6a853f0d84c9e853b429ba14cd0a7a8535429f86c2649183d0a7685374299a14f2c4fa8534b13aa14fc3613234c19413d4f1a504d53c7e1b0,0x6948ba621e422d2117c160f855923454d2f41a6a0d3f0f0582624d89d6c4d8c87c643e5b1e860f2876cb6350c1f84d8b48bd085a842f82c1f0aaa460a9a5e834d41a7e1e0b04c5943364a1f250f4147a703b961a828d4e0694336626d2ea697a0d3b413a834fc3c16098b50a6a853e0b07c3615534c05763,0x13a151f8782c131281af9c86ce43b039eae0cc0e6ab83b8f84d903070a8d85478a1399a5a284e8547e1e0b04c50546a782a960d8535943b4a1de40ed2077e1e0b04d8cb03e161b0b0f96074783c7a1f074eb206c1d34260d1943b4a1de40ed2077e1e0b04d590f34879ac4ef51e6a8f3e0b07c2acb9a3291,0x6b5035f1a8d8d47990b4c85f8782c13640d1c6a36351e684d3427334ba351f8782c131281af9c86ce43b039eae0cc0e6ab83f0dc4d963071a8d8d479a134d09ccd2e8d47e1e0b04c5654681ad40d7c2a36151e242d1217e1e0b04d9a06b5035f0a8d8547890b4485f8782c13640d1c2a36151e284e66968a,0xaaa66978b4bd029a2d2d40a7c1609932837c6436321e2c4f92c7a7834589b258d4f066cd18266978b4bd029a2d2d40a7c16098b8487ca43a121ea0cf550642435419aaa0cd9830784cdc2676133e785e9c0cc266cf0b5381b142da2cc698382c1f0d8555854681ad40d7c6a36351e642d3217e1e0b04d9a0,0xa2832321aa1cd450771529b3060698382c1f0d8555734bcda5e834d3696a0d3e0b04c9943be321b190f3627cb63d1c1a6c4d96c6a3833668c1734bcda5e834d3696a0d3e0b04c4c2436521d090f5067ae832121aa0cd5d066cc981c267e133b099f3c2f4e0661336785a9c0d8a16d16234c195470583e1b0,0x52d1297c2436121ea0cf4b06a83352c1cc4d9730780cdc067a0335019d80ccc067c198b04d96306252d1297c2436121ea0cf4306a83350c1cc4d9230780cdc067a0335019d80ccc06731e0b04d9030755ab55d2f04aaa5609938c86c643a321ea1cf4d0646435439a9a0f4b713664c1c6436321d190f50e7,0x1c16099382c13268c1c562f058264c9838ac5e0b04c983062] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 22 r0 [0x4b544d24503ce34c2ca2481c61440c20400f48b14138b07a351254d24503ce34c2ca2481c61440c20400b4091349140f38d30b289207185103081001cb24286a2d1e0d074a5292281e71a61651240e30a206102001a450a0b07c361d0a29435168f06825ae0e05027ae8d470ad121746a2d125694758519,0x89207185103081009d54459551349140f38d30b289207185103081008d34459551349140f38d30b289207185103081007d044786c2e1e09eaaa2692281e71a61651240e30a20610200da878aa89a48a079c69859449038c2881840802e91e2aa2692281e71a61651240e30a2061020099c78e8a86a2d1e0d,0x165544d24503ce34c2ca2481c61440c20402b59551349140f38d30b2] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 12 e0 x0) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def e1 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,8)]
def x1 : List (Nat × Nat) := [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(8,9),(10,11),(7,10),(7,11),(9,10),(9,11)]
def r1 : AtlasEntry := (12, e1, x1)
def p1_0 : AtlasEntry := (22, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,7),(12,21),(12,14)], x1)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_0 : verifyLeaf 28 15 p1_0 [0xa720d3d55454347068d834741a320d1a86a2b20fc58624cd786d7a3bcfc7c2e1b0987727c9e01de20f8606c303a18190c0f02063c03694f40ef487c34361a1d0d0c868720631e81b2b82a6c153a0a99054e506641e0b0bc046e023b0119808cd349515561c1a360d1d068c8346a1a8acba3e170d84c3b935,0xfa7e3e170d84c27ac1a0d606d683e525f8d0dc687634331a1eb42fc2c4bb419b50f83c6c1e3a0f19078dc2cabb51fa7e3e170d84c27ab9a3da876d4336a1b150f83c6c1e3a0f19078da9bf4b5fa5f85c361309ebad1778333c19b5a2fc696e34bb1a598d2d99bf4b5fa5f97c2e1b0984f553c7069d834f41,0x190a0d41e78da346d1d84c27c8a81d0c7686334319020c41e78da346d1d84c27c82838346c1a3a0d19068d43516563d0d1e87e0237011d808cc046e9a4a92ac8e0d1b068e834641a350d4595d1f0b86c261dc9a8d606d683e525f8d0dc687634331a1eb42fc2bcb6a1dda0f83c6c1e3a0f19078dc2cabb51,0xf4ba6d269a4a91d1c768e334719060cc1e78da346d1f85c27c9281d2c7696334b] = true := by decide +kernel
def p1_1 : AtlasEntry := (24, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,7),(12,21),(12,22),(14,23),(13,15)], x1 ++ [(12,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_1 : verifyLeaf 28 13 p1_1 [0xbf0a5b852ec296614ba4b31ec0e071b038e81c640e3e4b27c2e15d7280d9407f48be1a1b0d0e868643437a45b539506ca83f0e1b870ec38661c361194ae879643cbe1adb0d6e86b6435b6a7d07de83fe0e77073d839cc1cea27b032b8e541b2a0fc386e1c3b0e19870d84c0e3a0719038f92c9f0b8575434,0xf870dc38761c330e1b0bb207c903f0a1b850ec28661436a5b20fa907c0a36051d028c8146aa7b032a0e541b2a0fc386e1c3b0e19870d84c0e3a0719038fc3c964b854573472a0d9507e1c370e1d870cc386d4e541b2a0fc386e1c3b0e19870d85ca036501fd22f8686c343a1a190d0de916ccd3038a16c50,0xe071b038e81c640e36154f1e572f85c361309ab9506ca83f0e1b870ec38661c36a72a0d9507e1c370e1d870cc386c2fa45f280d9407c34361a1d0d0c8686f48b666981cd0b6685f852dc297614b30a5d2598f607038d81c740e32071f8792c970a8be917ca036501f0d0d8687434321a1bd22da9ca836541,0x1c0fe28764036381f040d820741032081b7320c765034831f050d8287414320a1f05a5cb036581f870dc38761c330e1f0595cb4365a1f038d81c740e32071b0ac78e381d900de286c703e081b040e820641036e6418eca069063e0a1b050e8286414360b4b8606c303f0e1b870ec38661c3e0b2b8686c343,0xd870cc387616a7038d81c740e32071f8545f41b7a0df838dc1c760e33071f8742c4f0e3b871ec38e61c7f0b85959505d411293e039b01ce80e64073b8e84d2c4e343f038d81c740e32071d97c2a2b2822527c0336019d00cc806731d09a589c687e071b038e81c640e3b2f85455507a74aa5f0b86c2613d7,0x1ca836541f870dc38761c330e1d85a8318398c1e920e2687c0a36051d028c8146accb439506ca83f0e1b870ec38661c3b0b4b81c6c0e3a0719038fc2a2bd25f2a0d9507e1c370e1] = true := by decide +kernel
def p1_2 : AtlasEntry := (24, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,7),(12,21),(12,22),(14,23),(13,20)], x1 ++ [(12,14),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_2 : verifyLeaf 28 8 p1_2 [0x8687896e6991c1136089d044c82274120b292817f40f7a07f983dcc1f660f3307f86aaa4e1a1b0d0fd2e9f0b86c2613d6191682b3415f818dc0c760633031b26a2c4fa45bd22fc0cee067b0339819fc355513d91c14b60a5d052c8297e1e4b25c3895d3052e8296414bf0f2592e1c4aea8a45f0b86c26135,0x7044d822741132089d0482ccb4259a12de917c34361a1d0d0c] = true := by decide +kernel
def p1_3 : AtlasEntry := (24, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,7),(12,21),(12,22),(14,23)], x1 ++ [(12,14),(13,15),(13,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_3 : verifyLeaf 28 21 p1_3 [0x7410b2085d068d3525415e8c4027c50be141b0a0f2f4697a388d84c27ce0c1c440d8307e2137109e0c0d953883e0d1ce28d8347c10b6085d068d0515415e8d4027c10be041b020f2f4697a388d84c27ce0c1c440d8307e2137109e0c0d953883e0d1ce28d8347c10b6085d068d15054717c2e1b0984d5534,0x98c14ba0a59052f63a150d4585c14b60a5d052c8297c562e256565415e8cc027c70be1c1b0e0f2f4697a388f85c27ce0c1c440d830762133109e0c0d953883e0d1ce28d8347410b2085d068d2535415e8dc027c30be0c1b060f2f4697a388f85c27ce0c1c440d830762133109e0c0d953883e0d1ce28d834,0x52d8297414b20a5e854351617884dc42762133109b8782c1a0b32cc0e0a5b052e8296414bd0a86a2c2d2a96aaaae0a5b052e8296414b38fb5dba150d4589c1136089d044c822761e0b0682caca4da526f8296c14ba0a59052f12b24a4df052d8297414b20a5e25658547044d822741132089b8793c160d05,0x4738a360d1f042d821741a341456057a35009f042f8106c083cbd1a5e8e2361309f38307110360c1f884dc4278b03655e20f834738a360d1f042d821741a3454161c5f0b86c2613558d17188f85c361309f2e311f0b86c2613e68f19e874f43dc623e170d84c27cb9e33d0e9e87b8c47c2e1b0984f943c70,0xf38307110360c1d884cc4278b03655e20f834738a360d1d042c821741a3494d6057a37009f0c2f8306c183cbd1a5e8e23e1709f38307110360c1d884cc4278b03655e20f834738a360d1d042c821741a34d496057a31009f142f8506c283cbd1a5e8e2361309f38307110360c1f884dc4278b03655e20f83,0x296c14ba0a59052c636d36e854351627044d822741132089d8782c1a0b2b2936949be0a5b052e8296414bc4aa92937c14b60a5d052c829789556161c1136089d044c8226e1e4f058341663052e8296414bf8e854351617052d8297414b20a5f158b8955556057a33009f1c2f8706c383cbd1a5e8e23e1709,0x6e1f0f259389513052e8296414b70f8792c9c4a8ae68f0b86c261357c623e170d84c27cf8c47c2e1b0984f9a3c6fa1d7d0ff188f85c361309f2e78df43afa1fe311f0b86c2613e50f1c14b60a5d052c8297a150d4585e2137109d884cc426e1e0b0682ccab038296c14ba0a59052f42a1a8b0b4aa5aaacb8,0xc261357044d822741132089d0482ccfa45da12cd097c34361a1d0d0c8687896e6991c1136089d044c82274120b292817f40f7a07f983dcc1f660f3307b86aabce0a1b050dd3e9f0b86c2613d6191682b3415f818dc0c760633031b26a2c4fa45bd22fc0cee067b0339819dc3555d3d91c14b60a5d052c829,0xa0c85072ba3a15190a8dba169292226809ba1d0b0c85873703a14190a0dbc66dc95c1d0a0c85072ba3a15190a8dba368a95c1d0a0c85072ba3a15190a8dba169c95c1d0a0c85072ba3a15190a8dba16929a224808a0310c748c32461d82ccc16795434aa1d0d2d790507a5d34522f85c361309ea878f0b86,0x546dd0b464ae0e8506428395d1d0a8c85468292026e8742c32161cdc0e850642835745b72570742832141cae8e854642a35743e552926c4ae0e8506428395d1d0a8c8546829ba1d0b0c85873703a14190a0dbc66dc95c1d0a0c85072ba3a15190a8dba368a95c1d0a0c85072ba3a15190a8dba169c95c1d0,0x6c5439f49f008d804740232011a854995870d2d8697434b21a5e8792a164aca7d27a82b5415f808dc04760233011b27c2e16a6161e974f17c2e1b0984f553c4ae0e8506428395d1d0a8c85468495c1d0a0c85072ba3a15190a8dba368c9a02570742832141cae8e854642a3414ae0e8506428395d1d0a8c8,0x60f3cea1a750e8696a482e2e78f4ba7c2e1b0984f5c34b61a5d0d2c8697a1e4a8592aca5a1f150d8a873e93f091b848ec246612310a932a8e1a5b0d2e8696434bd0f2542c95547a4f5056a82bf011b808ec046602364f85c2d4c2a3d2e9e2f85c361309eac78e1a5b0d2e8696434bd0f2542c95a52d0f8a8,0xa8c8d476ba3455ae0e8d064683ee85d1a8c8d476ba34e5ae0e8d064683ee85d1a8c8d476ba34949113405dd0e8d8646c3ef19d1a0c8d0777036e5ae0e8d064683ee8dd1a8c8d476ba3455ae0e8d064683ee85d1a8c8d476ba34e5ae0e8d064683ee85d1a8c8d476ba3494d1124045018863a4619230ec1e6,0x16b83a34191a0e8d4646a3b5d1a0ad70746832341f742e8d4646a3b5d1a32d70746832341d1a8c8d476ba34149017743a36191b0f5d1746832341ddc0db96b83a34191a0f5d0f46a32351dae8f2a949362d70746832341d1a8c8d476ba3415dd0e8d8646c3ef19d1a0c8d0777036e5ae0e8d064683ee8dd1,0x41dc0b6e05d142c8a17e170e2512bcd409aa04ed026681346e1fc04de0269dc39dd1c6e8d2905c4541dc0b6e05d142c8a17e170e2512bcd409aa04ed026681346e1fc04de0269dc38dd1cee8d2915c4141e974f85c361309ead70746832341d1a8c8d476ba3425ae0e8d064683ee8dd1a8c8d476ba3464d0,0x9417507d22de917c30b6185d0c2c8617a150985596507d22de917c30b6185d0c2c8617a150985695506a0cd506768333419fc0cde0671ba398a135066a833b4199a0cfe066f0332b83c6e8e62848a026a0d409aa04ed0266813f809bc04e374711426a04d502768133409fc04de0271ba32b83c450914049,0xf0b8549e170a934a0f0b8549f48b7a45f0c2d8617430b2185dc7c2e16a6d41f48b7a45f0c2d8617430b2185dc7c2e16e6] = true := by decide +kernel
def p1_4 : AtlasEntry := (22, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,21),(7,20)], x1 ++ [(9,7)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_4 : verifyLeaf 28 21 p1_4 [0x46cae0d1b068e834641a3b509a8742baa9e3d369f0b86c2613d6820f29872a03e081b040e820641035041b726087c6039531f090d848742432121aa10da53423e341ca08fc286e143b0a19850d952a13e051b028e814640a3d0a8575e9b4f85c361309e9a78e0f85c36130d058262628383e170d84c2c139,0x30a1b738686c343e051b028e814640a3d0b4b868ec347d2f85c361309ab3e27906b4835f028d814740a32051f8569a09b504de536fc2e1b09855573454d1e9b4f85c361309e9410794c3d041f040d820741032081da80db97043e701ea10f8486c243a1219090ed4c6d2ba11f3a0fc686e343b1a198d0ed0,0xd8687c0a36051d028c8147a169785c361309aa5427c3438a09f828dc14760a33051e8542bcf0b86c2613560d09f13c835a41ae7d27c0a36051d028c8147e15a2822f2997e170d84c2aab9a13287c34361a1cca6f81c6c0e3a0719038fb2e15e2a32fe917e170d84c2aab1a38606c303ca89f850dc2876143,0x361309e9a78e089b044e8226411320e8542c24a89e544f81a6c0d3a0699034f22916a743af81d6c0eba075903ada1d7d1a8b29ec0e089b044e8226411320e8542c2e2f95cb6532d158aa2b18383e170d84c3416098b8686c343e051b028e814640a3d0b5120771f13f051b828ec14660a3b4f856976870d0,0x19020f86d79aa34d51b0daec2613e5020c81079aa34d51d620ec261555020c81079aa34d51d620ec261354161650707c2e1b098682c1317a5d299b4f85c361309f36706b383e0d1b068e834641a3b509a8742bca9e3d2e94cda7c2e1b0984f5b18358c1ca84f8146c0a3a0519028f42a15e7a5d299b4f85c,0x64383cd51a6a8eb707e1709aa6b070f5987ae83064183e1b5e6a8d3546c36bf0b84f9418320c1e6a8d35475983f0b8555418320c1e6a8d35475983f0b84d5258387acc3d742832141f0daf35469aa361b5d84c27ca14190a0f35469aa3ad41d84c2aaa14190a0f35469aa3ad41d84c26a8ac1c3d661eba04,0x62053d041a820f1a868d43b0984d90647a73299f0b86c2613d78d6dc6b7635b31adb268241d0a859953c7a73299f0b86c2613d7856dc2b7615b30adf268241d0a8599e9cca67c2e1b0984f4d3c5148ba5a4a9564e1eb30f5d0e0c8707c36bcd51a6a8d86d7e1709f287064383cd51a6a8eb707e170aaa870,0x652f8156c0aba055902ae82416658d1950b4a85d4793e170d84c2aab4599a2cfc296e14bb0a59852da2515a3551950b4a85d4793e170d84c2aa69e38be572d94cb4562a8b92c9a090742a1667060d83066053d0c1a860f1a868d43f0b84d926470a0d8506a053d141a8a0f1a868d43b0984d91647020d810,0x4a81ad22c850f1f084d84279103cea1a750e81c640e34881ad20c8c9e33299b4f85c361309eaa3552af85c36130ab33296994be055b02ae815640aba0905996546542d2a1751e4f85c361309aad16668b3f0a5b852ec296614b28b45695346542d2a1751e4f85c361309aaa78a8d54abe170d84c26ccca5a,0x86864343eb51e2a0d1506949222680d28db3c6e86864343eb51e2a0d15068cd285b3c2e86864343eb51e2a0d1506949a224808a0153552ae8542ca50f1f384d9c279703e071b038f3a869d434b81ad26c850f1f184d8c279303e071b038f3a869d434981ad24c850f1f284d94279503cea1a750e81c640e3,0x51d84c26c83233299b4f85c361309ea86864343eb51e2a0d150684d8318814fa106d083bc19e2f0d178719c3309b3480f383dc51e86864343eb51e2a0d1506849a03ce0f7147a1a190d0fad478a834541a12480f383dc51e86864343eb51e2a0d150684d28db3c6e86864343eb51e2a0d15068cd285b3c2e,0xd4aa68241d0a8599c18360c19814e81c640e3e8c1e2a8d1547e1709b24c8e141b0a0d40a7416320b1f4a0f15468aa3b0984d91647020d81062053a0319018fa1078aa345] = true := by decide +kernel
def p1_5 : AtlasEntry := (23, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,21),(7,22),(14,12)], x1 ++ [(9,7),(7,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_5 : verifyLeaf 28 20 p1_5 [0x281c35661abe141b0a0f86579ea34f51b0caec2613e70a0d85079ea34f51d2a0ec2615570a0d85079ea34f51d2a0ec261354540e1ab30d5f020d8107c32bcf51a7a8d865761309f38106c083cf51a7a8e91076130aab8106c083cf51a7a8e910761309aa0a0e0f85c36130d0582b2f0b86c261a0b0565430,0xe85b2ccd4ee573e170d84c27a69e39acdd6d255aa270d5986af8706c383e195e7a8d3d46c32bf0b84f9c38361c1e7a8d3d474b83f0b8555c38361c1e7a8d3d474b83f0b84d5350386acc357c18360c1f0caf3d469ea36195f85c27ce0c1b060f3d469ea3a4c1f85c2aae0c1b060f3d469ea3a4c1f85c26a9,0x8c1d96cf0583a150b338306c1833069e860d43078f4347a1f85c26c93238506c2835069e8a0d45078f4347a1d84c26c8b238106c0831069e820d41078f4347a1d84c26c832353b95cf85c361309ebc3b6e1dbf1a5b8d2ec696634b6cf6542cca9e353b95cf85c361309ebc1b6e0dbf0a5b852ec296614bec,0x34371a1d8d0cc6876823657068d834741a320d1da84d43a15d54f1a994f85c361309eb41072a034a21f040d820741032081a820db930439511b180f8486c243a1219090d5086d29a11ca08d8d07e14370a1d850cc286ca6345f028d814740a32051e8542bad4ca7c2e1b0984f4d3c707c2e1b098682c1595,0x5d1fc2e1b0984d59b13c835a41afc346e1a3b0d19868f42a4d04da826d28b7e170d84c2aab9a2a68d465aa32f691751f0b86c26128ab3ae8ed747e0d3b069e834e41a7d0a8a868d4ca7c2e1b0984f4a083d041a510f8206c103a0819040ed406dcb821ea10d9c07c2436121d090c84876a23695d08d9d07e,0xb0719838ed3a1525da1d7436ba1f068d834741a320d1a85a5e170d84c26a9509c504d8687e0a37051d828cc147a150af3c2e1b0984d583426c4f20d6906b9b49f868dc34761a330d1e8548a08b4a25f85c36130aaae68eb81b5c0f6a27e34371a1d8d0cc686dceba1b5d0f8346c1a3a0d19068d42d2eba3b,0xa8589a954ae653e170d84c27a69e38236c11ba08d9046d93a954aea4a07d0c3da89f030d818740c32061b430da9d06be131b098e84c642636835b0682ca7ae38236c11ba08d9046d93a954aea8b0e0f85c36130d0582b2e0f85c36130d058262eba1b5d0f8346c1a3a0d19068d42d4481dc6c4fc1c6e0e3,0x6051d028c8147c964af2868da85ad42fa2c9f0b86c261557a2cdd167e14b70a5d852cc296d128a91aa8da85ad42fa2c9f0b86c2615534f1c1f0b86c261a0b0565a954ae653e170d84c27cf9c1bce0f8346c1a3a0d19068ed426a1d0b12a78d4aa57329f0b86c2613d7c60de3072a13e051b028e814640a3d,0x5c2868f04268213c881e750d3a8740a32051a440d4905c5cf1b95cca7c2e1b0984f5d56af47c2e1b098559894344a1f028d814740a32051f2592bca2a36a16b50be8b27c2e1b0984d5e8b37459f852dc297614b30a5945a2a4a9a36a16b50be8b27c2e1b0984d553c755abd1f0b86c261366250d1287c0a3,0xe3a0d8d468e834a49113407946d8e37cb4365a1e3a0d8d468e83467942d8e17cb4365a1e3a0d8d468e834a4d112404500a1e4b2752a95d2868f1c268e13cb81f028d81479d434ea1a5c0d4935c2868f0c268613c981f028d81479d434ea1a4c0d4925c2868f14268a13ca81e750d3a8740a32051a540d491,0x64171b95cca7c2e1b0984f5cb4365a1e3a0d8d468e83427c18c41a790834841ce0cf15868ac38c61984d9a4078c1ea28fcb4365a1e3a0d8d468e83424d01e307a8a3f2d0d96878e836351a3a0d0924078c1ea28fcb4365a1e3a0d8d468e83427946d8e37cb4365a1e3a0d8d468e83467942d8e17cb4365a1,0x68543c964ea552bce8c1b460f91c6c8e33069b060f1d468ea3f0b84d925c74a0da507c96364b1a834d85078ea34751d84c26c8ae3a106d083e431b218c41a6c083c751a3a8ec2613] = true := by decide +kernel
def p1_6 : AtlasEntry := (23, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,21),(7,22),(14,22)], x1 ++ [(9,7),(7,20),(14,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_6 : verifyLeaf 28 20 p1_6 [0xdc687634331a1da08d95c1a360d1d068c83476a1350e857553c7a6d3e170d84c27ad041ca80d2887c1036081d040c8206a0836e4c10e5446c603e121b090e848642435421b4a684728236341f850dc287614330a1b298d17c0a36051d028c8147a150aebd369f0b86c2613d34f1c1f0b86c261a0b04c4c58,0x7f0b86c2613567c4f20d6906be051b028e814640a3f0a934136a09b4a2df85c36130aaae68a9a35196a8cbfa45d47c2e1b0984a2ace9a3b4d1f834ec1a7a0d39069fc2a2a1a3d369f0b86c2613d2820f41069443e081b040e82064103b501b72e087a8436701f090d848742432121da88da574236741f8d0,0x4660a3b4f854976874d0da687c1a360d1d068c8346a169785c361309aa5427141361a1f828dc14760a33051e8542bcf0b86c2613560d09f13c835a41ae7d27c0a36051d028c8147e1522822d2897e170d84c2aab9a3a606d303da89f8d0dc687634331a1b73a686d343e0d1b068e834641a350b4ba68ed34,0xf42a15e7a5d2b9b4f85c361309e9a78e08db046e8236411b24ea552c25a89ed44fc1a6e0d3b0699834f22916a741af80d6c06ba035901ada0d6c1a0b29ec0e08db046e8236411b24ea552c2e0f85c36130d0582b2a18383e170d84c3416098ba686d343e0d1b068e834641a350b5120771f13f051b828ec1,0x4c26a8a81c3d661eba0419020f86d79ea34f51b0daec2613e5020c81079ea34f51d220ec261555020c81079ea34f51d220ec261354141458707c2e1b098682c1317a5d2b9b4f85c361309f3e706f383e0d1b068e834641a3b509a8742bca9e3d2e95cda7c2e1b0984f5f18378c1ca84f8146c0a3a0519028,0x1a7a8e9707e170aaa87064383cf51a7a8e9707e1709aa6a070f5987ae83064183e1b5e7a8d3d46c36bf0b84f9418320c1e7a8d3d474983f0b8555418320c1e7a8d3d474983f0b84d5250387acc3d742832141f0daf3d469ea361b5d84c27ca14190a0f3d469ea3a541d84c2aaa14190a0f3d469ea3a541d8,0x43b0984d91647020d81063053d041a820f1e868f43b0984d90647a772b9f0b86c2613d78d2dc697634b31a5b668241d0a859953c7a772b9f0b86c2613d7852dc297614b30a5f668241d0a8599e9dcae7c2e1b0984f4d3c5349bada4ab544e1eb30f5d0e0c8707c36bcf51a7a8d86d7e1709f287064383cf5,0x54abe170d84c26cc4a1a250f8146c0a3a0519028e92496650d1b50b5a85f4593e170d84c2aab4599a2cfc296e14bb0a59852da251523551b50b5a85f4593e170d84c2aa69e383e170d84c34160acbb2d9a090742a1667060d83067053d0c1a860f1e868f43f0b84d926470a0d8506b053d141a8a0f1e868f,0x503cea1a750e81c640e34a81a922c850f1e084d04279103cea1a750e81c640e34881a920c8c9e372b9b4f85c361309eba3552af85c36130ab312868943e051b028e814640a3a4925994546d42d6a17d164f85c361309aad16668b3f0a5b852ec296614b28b45495346d42d6a17d164f85c361309aaa78e8d,0xb1a8d1d068cf285b3c2e96864b43c741b1a8d1d06949222680f28db3c6e96864b43c741b1a8d1d068cf285b3c2e96864b43c741b1a8d1d06949a224808a0143552aea552ca50f1e384d1c279703e071b038f3a869d434b81a926c850f1e184d0c279303e071b038f3a869d434981a924c850f1e284d14279,0x3a4319218d81078ea34751d84c26c832372b9b4f85c361309ea96864b43c741b1a8d1d0684f8318834f21069083bc19e2f0d178719c3309b3480f383dc51e96864b43c741b1a8d1d06849a03ce0f7147a5a192d0f1d06c6a34741a12480f383dc51e96864b43c741b1a8d1d0684f28db3c6e96864b43c741,0xd0a869249d4aa599d18368c19834e91c648e360c1e3a8d1d47e1709b24c8e941b4a0d41a7496324b1b0a0f1d468ea3b0984d91647420da10620d] = true := by decide +kernel
def p1_7 : AtlasEntry := (24, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,21),(7,22),(14,23),(12,20)], x1 ++ [(9,7),(7,20),(14,12),(14,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_7 : verifyLeaf 28 26 p1_7 [0xd84c2ac69e384d6c26ba135909af434950b0984d7426b2135e8692a161704ad8257412b2095d3545bb435da1e9a8e63e170d84c27ca0d5ea7c2e1b0984d5a9f0b86c26135785c36130d354aaaaa837686bb43d351c47c2e1b0984f941abd4f85c36130aab53e170d84c2aad2f85c36130d34d4d505d61630,0xb44aec2613e7020f91079ba34dd1d220ec261557020f91079ba34dd1d220ec261354140b41bb44dea62359f0b86c2613e7828dc14760a33051e5d0f42cae2e97c2e1b09869a6a6a8383e170d84c34160ac94d07d133e099b04ce826641336899f45b9a6a35351ea7c2e1b0984f5a6a35351e282d9b47e170,0xe1709aa6a07095984af8307c983e895e6e8d3746d12bf0b84f9c183e4c1e6e8d37474983f0b8555c183e4c1e6e8d37474983f0b84d5250384acc257c283e541f44af37469ba36895d84c27ce141f2a0f37469ba3a541d84c2aae141f2a0f37469ba3a541d84c26a8a81c256612be041f220fa2579ba34dd1,0xe97c2e1b0984f553c72e8f14175d0b65d1d47c2e1b09855929d4e97c2e1b0984f4d3c7369aa27a0dfa26f5331f0b86c261ac9f3c146e0a3b0519828f2e87a165717c2e1b09869aa5555540e12b3095f0e0f9707d12bcdd1a6e8da257e1709f38707cb83cdd1a6e8e9707e170aab8707cb83cdd1a6e8e9707,0x84c34160acb83e170d84c3416098b9746cba3a8f85c361309b39746cba3a8f17c2e1b0984d973472e8d974751d2f85c361309b39746cba3ca2dd47c2e1b09855983454d129d4f85c361309eb8927c0e36071d038c81c6c49350d8742c4b9e253a9f0b86c2613d72e8f14175d0b65d1d47c2e1b0984d929d4,0x83e137b09bc84dea183a0a2a2a0d351b020e8107c883e895e6f0d3787534368959f28887a183e137b09be84dea183a0a0a0a0e86df036d81b740db206db436da351e8b518ba5f0b86c261529e9ea05bd1e9a8ea6879188f85c361309f2c85741abd4f85c36130aa98ba5f0b86c261a69a9aa0bac383e170d,0xf2c85741abd4f85c361309a98be170d84c34d52aaaaa0d351b0e0e8707cb83e895d4d0f37869bc368959f28887a1836137d09bc84dea183a0a6a6a0d351b060e8307c983e895d4d0f37869bc368959f28887a183e137d09bc84dea183a0a4a4a0d351b0a0e8507ca83e895e6f0d3787534368959f28887a1,0xdd436da1b7516a709bd84df426f2137e969aa5656541d0dbe131b098e84c64263686dd4783416a788adc457622b3115b174b4d52b0b0a05ea1ed50fa367c1b360d9d06cc8366d1b36a767f3e170d84c27ae4d1a282f3416c9a3f0b86c26156767f3e170d84c27a69e2ea05bd1e9a8ea687b198f85c361309,0x613e4141c16360b1d058c82c7a1ece6532c49aa19550f8246c123a0919048d43994caf32c0e2b174be170d84c2a53d3d41a954f85c36130e2559938b49c5e9a8e2359f0b86c2613e5d51c562e97c2e1b09869a6a6a8383e170d84c34160acb84d6c26ba135909ad83a1a4a85a8a2e86df036d81b740db206,0xc61b0caec2613e41717506a553e170d84c389366a55345f0b86c261c49b2e68e2b17c2e1b09869aa5555541c38361c1d0e0f9707d12b6895f85c361309f26a0e0c1b060e8307c983e895b44afc2e1b0984f925070a0d85074283e541f44ada257e170d84c27c8a838106c083a041f220fa256d12bf0b86c2,0xb0984f91607118d88c7c083e195e650d3286c32bb0984f90606141c1136089d044c8227c160d0742a16e7158ba5a6a9575c38361c1d0e0f865798c34c61b0cafc2e13e4d71c18360c1d060f865798c34c61b0cafc2e13e4971c2836141d0a0f865798c34c61b0caec2613e4571c0836041d020f865798c34,0x69aa3a8a1b0cacc27c83232a0e08db046e8236411bd0e6532bcd251e490d2487e170d84c2d1363d71a34bc8c5a462cd0b725a3f0b86c2613e3571c562e969aa5617178d8bc7c383e195e650d3286c32bf0b84f93607138d89c7c183e195e650d3286c32bf0b84f92607158d8ac7c283e195e650d3286c32b,0xd05292444d0144a3a451e628e3147a1e350f1d051944a3a451e628e3147a1e350f1d052934449011407174b4d52b2b8bc745e3e1c1f0caea2879aa34d51b0cafc27c9b2389c744e3e0c1f0caea2879aa34d51b0cadc27c93238ac74563e141f0caf35469aa3a8a1b0caec27c8b2388c74463e041f0caf354,0x49a0c563a2b1f0a0f86579aa34d51dc50d8657613e45a0c463a231f020f86579aa34d51dc50d8656613e41a1a505128e914798a38c51e878d43c741425128e914798a38c51e878d43c74142490144a3a451e628e3147a1e350f1d050944a3a451e628e3147a1e350f1d051944a3a451e628e3147a1e350f1,0xf1a8f8e8284e251d228f714738a3d1f1a8f8e828ce251d228f714738a3d1f1a8f8e82949222680e251d228f714738a3d1f1a8f8e828ce251d228f714738a3d1f1a8f8e82949a224808a018ba5a6a95a4c5e3a2f1f0e0f86577143cd51a6a8d8657e13e4da0c4e3a271f060f86577143cd51a6a8d8656e13e,0xe0b07434950b70e0a7c0e36071d038f91c78aa34551d238fc2e13649b0b053e0b1b058e82c7c963c551a2a8e92c761309b22d81829f018d80c74063e431e2a8d15474863b0984d906c28b894748a3dc51ce28f47c6a3e3a0a13894748a3dc51ce28f47c6a3e3a0a12480e251d228f714738a3d1] = true := by decide +kernel
def p1_8 : AtlasEntry := (24, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,21),(7,22),(14,23),(12,22)], x1 ++ [(9,7),(7,20),(14,12),(14,22),(12,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_8 : verifyLeaf 28 20 p1_8 [0xd84c2ac69e38226c113a0899044f434950b09822741132089e8692a161704ad8257412b2095d3545bb435da1f9a8e63e170d84c27cba45f85c36130e24d5e170d84c38935785c36130d354aaaaa837686bb43f351c47c2e1b0984f9748bf0b86c261c4aabc2e1b098712aad2f85c36130d34d4d505161730,0xb46aec2613e7020d91079ba34dd1d220ec261557020d91079ba34dd1d220ec261354170b43bb45dca6f311f0b86c2613e7868dc34761a330d1e5d0d42cae2e97c2e1b09869a6a6ae383e170d84c34160ac9cd07d133e099b04ce826641336899d45b9e6a37351da7c2e1b0984f5e6a37351e282d9347e170,0xe1709aa6b870d5986af8307d1ab64c1e6e8d3746d1abf0b84f9c18364c1e6e8d37474983f0b8555c18364c1e6e8d37474983f0b84d525c386acc357c283e8d5b2a0f37469ba368d5d84c27ce141b2a0f37469ba3a541d84c2aae141b2a0f37469ba3a541d84c26a8ae1c35661abe041f46ad91079ba34dd1,0x2e1b0984d543c72e8f34175d0b65d1f47c2e1b098559a994a97c2e1b0984f4d3c3369abaa894753d1f0b86c261c49b38346c1a3a0d19068edd2721cca89834741a320d1dba4e4399515570e1ab30d5f0e0fa356cb83cdd1a6e8da357e1709f38706cb83cdd1a6e8e9707e170aab8706cb83cdd1a6e8e9707,0xd84c3416098b9746cba3e8f85c361309b39746cba3e8f85c361309b120d72693f091b848ec246612390a93068a9a39746cba3e8f174be170d84c26ca1a35329f0b86c2613d32e8f3417cba3ae85f47c2e1b0984d953c6a653e170d84c27a312df12cf80c6c063a0319018d8967e15098589924365d1f47c,0x8507ca83ccd1a668e95076130aaa8507ca83ccd1a668e950761309aa2a070f5987ae8107c883e195e668d3346c32bb0984f94083e441e668d33474883b0985554083e441e668d33474883b0984d50505a26db36988d67c2e1b0984f9e0a37051d828cc1479343d0b2a8ba5f0b86c261a69a9aa0a2c383e17,0x7acc3d74383e5c1f0caf334699a36195f85c27ca1c1f2e0f334699a3a5c1f85c2aaa1c1f2e0f334699a3a5c1f85c26a9a81c3d661eba0c1f260f865799a34cd1b0cafc2e13e5060f930799a34cd1d260fc2e1555060f930799a34cd1d260fc2e1354940e1eb30f5d0a0f9507c32bccd1a668d865761309f2,0x7ae259f038d81c740e32071b12cd4361d0b12e78f4da7c2e1b0984f5c9a3c505d342d934751f0b86c261367a6d3a5f0b86c2613d54f1c9a3c505d342d934751f0b86c261567a6d3a5f0b86c2613d34f1cda6a8bd136d9b4cc7c2e1b0986b27cf051b828ec14660a3c9a1e859545f0b86c261a6a955555038,0x1d220ec261555020d910799a34cd1d220ec26135417168bb7cda6f311f0b86c2613e7868dc34761a330d1e4d0d42caa2e97c2e1b09869a6a6ae2eb0e4d1b268ea3e170d84c26ce4d1b268ea345f0b86c261365cd1c9a364d1d474be170d84c26ce4d1b268f28b751f0b86c2615660d15347a6d3e170d84c2,0x64c1e668d3346c32bf0b84f9418364c1e668d33474983f0b8555418364c1e668d33474983f0b84d525c387acc3d74283e195b2a0f334699a36195d84c27ca141b2a0f334699a3a541d84c2aaa141b2a0f334699a3a541d84c26a8ae1c3d661eba041f0cad910799a34cd1b0caec2613e5020d910799a34cd,0x1f47c2e1b098559e9b4a97c2e1b0984f4d3c3369ababa45d44a3d1f0b86c261c49b3c646e323b19198c8ecd2761cca89c64763233191d9a4ec399515570e1eb30f5d0e0f8656cb83ccd1a668d8657e1709f28706cb83ccd1a668e9707e170aaa8706cb83ccd1a668e9707e1709aa6b870f5987ae8307c32b,0x1309b39346c9a3e8f85c361309b120d72e93e051b028e814640a3b0a93068a9a39346c9a3e8d174be170d84c26ca1a3d369f0b86c2613d3268f3417c9a3a685f47c2e1b0984d953c7a6d3e170d84c27a312df12cf80c6c063a0319018d8967e15098589924364d1f47c2e1b0984d543c7268f34174d0b64d,0x816944bc4cc7c2e1b098558d547018d80c740632031e8792a161358129b4e97c2e1b0984f543c71a2d8d17c0a36051d028c8147a150b12b6279283e0d1b068e834641a3b749a8742a4ab038d16c68be051b028e814640a3d0a858529b4e954be170d84c27a69e383e170d84c34160acb9346c9a3e8f85c36,0xa32051e8542c4ad89e4a0edd27c1a360d1d068c8346a1d0a91ac0e745b3a2f8146c0a3a0519028f42a1614a6d3a5f0b86c2613d54f1c0636031d018c80c7a1e4a8589240b4a25e2663e170d84c26c9205a512f1331f0b86c2613654d15607018d80c740632031e8792a1614902d28978998f85c36130ab24,0xb81c6c0e3a0719038d43a164b12c817944bc4dc7c2e1b0984d9640bca25e26e3e170d84c26ca9a2ac0e071b038e81c640e350e8592c29749f028d814740a32051e8642a1524ba4f8146c0a3a0519028f432150a92ea0e071b038e81c640e350e8592c26b02e7894da7c2e1b0984f5ce8b6745f028d814740,0x342a1e4b2589a1e350f1e704f8706c383c5d1a2e8fc2e1364d81a0e35071e304f8306c183c5d1a2e8fc2e1364981a16350b1e504f8506c283c5d1a2e8ec261364581a0635031e104f8106c083c5d1a2e8ec261364181e2337119d88ccc467a150f2662c966358129b4f85c361309e] = true := by decide +kernel
def p1_9 : AtlasEntry := (25, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,21),(7,22),(14,23),(12,24),(12,23)], x1 ++ [(9,7),(7,20),(14,12),(14,22),(12,20),(12,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_9 : verifyLeaf 28 24 p1_9 [0x608b9045d4b0741454541e6a360419020e8107d1ebcd61a6b0ee686d1eb3e5710f4b07c117608bd045d4b0741414141d0dbf115b88aec456622b686db44a3516a1174be170d84c2a53d3d40b5a3f351dcd0f2311f0b86c2613e52753e170d84c389551174be170d84c34d353541458707c2e1b098682c159,0x2753e170d84c38935117c2e1b09869aa5555541e6a361c190e0e8707d1ebb9a1e6b0d3586d1eb3e5710f4b06c117a08b9045d4b07414d4d41e6a360c19060e8307d1ebb9a1e6b0d3586d1eb3e5710f4b07c117a08b9045d4b0741494941e6a3614190a0e8507d1ebcd61a6b0ee686d1eb3e5710f4b07c117,0x5d436da1b7c16a7045d822f4117208b9174b4d52b2b2a0e86df098d84c742632131b436ea3416a788adc457622b3115e969aa5616140b5435ea1f46cf8366c1b3a0d9906cda366d4fcf67c2e1b0984f5cda34d05a282d9b47e170d84c2acfcf67c2e1b0984f4d3c5d40b5a3f351dcd0f6331f0b86c2613e5,0x82e383c6c1e3a0f19078f43996ca658935432aa1f068d834741a320d18873299526581c562e97c2e1b09854a7a7ae352a9f0b86c261c4ab32716938bd151de623e170d84c27ca2a38ac5d2f85c36130d34d4d5c707c2e1b098682c1597044d822741132089907434950b5145651be86df88adc457622b311,0x141b0a0c8507c3abcd61a6b0d875761309f22a0e041b020c8107c3abcd61a6b0d875761309f20a0a2e38706c38321c1f46ad9706d1abf0b86c2613e4d71c18360c19060fa356c98368d5f85c361309f24b8e141b0a0c8507d1ab6541b46afc2e1b0984f915c7020d81064083e8d5b220da357e170d84c27c,0x9f22c0e231b118f8756c083cda1a6d0d875761309f20c0c2e352a9f0b86c261c49b352a922f85c36130e24d94347158be170d84c34d52aaaab8e089b044e82264113e0b0483a150b738ac5d2d354aa2e1c1b0e0c8707c3abcd61a6b0d8757e1709f26a0e0c1b060c8307c3abcd61a6b0d8757e1709f24a0e,0x7534361d5984f90646571c11b608dd046c823721cca6549a4a3c921a490fc2e1b0984a26c7a834697918b48c5c868cd0f7e170d84c27c6a838ac5d2d354ac2e2f1b178f8756c383cda1a6d0d8757e1709f26c0e271b138f8756c183cda1a6d0d8757e1709f24c0e2b1b158f8756c283cda1a6d0d87576130,0x24889a02994768a3cc51e878e3146a1e3a0a32994768a3cc51e878e3146a1e3a0a526889202280e2e969aa5657178c8bc7c3ab61c1d4d0f3d469ea361d5f84f93647138c89c7c3ab60c1d4d0f3d469ea361d5b84f92647158c8ac7c3ab6141e7a8d3d47534361d5d84f91647118c88c7c3ab6041e7a8d3d4,0x8ac64563e1d5b0a0f3d469ea3b9a1b0eaec27c8b4188c64463e1d5b020f3d469ea3b9a1b0eacc27c83434b8a651da28f3147a1e38c51a878e8284a651da28f3147a1e38c51a878e82849202994768a3cc51e878e3146a1e3a0a12994768a3cc51e878e3146a1e3a0a32994768a3cc51e878e3146a1e3a0a5,0xf1d0509cca3b451ee28f47c738a351f1d0519cca3b451ee28f47c738a351f1d05292444d01cca3b451ee28f47c738a351f1d0519cca3b451ee28f47c738a351f1d052934449011403174b4d52b498bc645e3e1d5b0e0ee6879ea34f51b0eafc27c9b4189c644e3e1d5b060ee6879ea34f51b0eadc27c9341,0x1c160e8692a16e1c34f81c6c0e32071b238f1d468ea3a471f85c26c936161a7c16360b19058d92c78ea34751d258ec2613645b030d3e031b018c80c6c863c751a3a8e90c761309b20d85d7328ed147b8a3d1f1ce28d47c741427328ed147b8a3d1f1ce28d47c741424901cca3b451ee28f47c738a351] = true := by decide +kernel
def p1_10 : AtlasEntry := (26, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,21),(7,22),(14,23),(12,24),(12,25),(22,20)], x1 ++ [(9,7),(7,20),(14,12),(14,22),(12,20),(12,22),(12,23)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_10 : verifyLeaf 28 21 p1_10 [0x45afc2e1b0984f91507020e81064083e441f45ada2d7e170d84c27c828382c6c163a0b19058f43d9cca65a855439aa1f058d82c7416320b1b8732995e61a14522e97c2e1b09854a7a7a8352a9f0b86c261c4ab34d47938b49c5c46b3e170d84c27cbaa28a45d2f85c36130d34d4d50707c2e1b098682c159,0x1f0daf338699c361b5d84c27c8ae3810740832041f0daf338699c361b5d84c27c82e2ea0d4aa7c2e1b0987126ce2ea553e170d84c389365cd14522f85c36130d354aaaaa838707438321c1f2e0fa2d6d16bf0b86c2613e4d41c183a0c19060f9307d16b68b5f85c361309f24a0e141d0a0c8507ca83e8b5b,0xd3546d12b709f24c0e2b1d158f8507d12bcd51a6a8ea286d12bb09f22c0e231d118f8107d12bcd51a6a8ea286d12b309f20c0c2838226c113a0899044f834120e8542dca29174b4d52aeb8707438321c1f0daf338699c361b5f85c27c9ae38307418320c1f0daf338699c361b5f85c27c92e385074283214,0x14758a38451e838d41c741425128f114758a38451e838d41c741465128f114758a38451e838d41c7414a49113405128f114758a38451e838d41c741465128f114758a38451e838d41c7414a4d11240450145d2d354ac2e2f1d178f8707d12ba8a1e6a8d3546d12bf09f26c0e271d138f8307d12ba8a1e6a8,0x178c8bc7c383e8d5dc50f35469aa368d5f84f93647138c89c7c183e8d5dc50f35469aa368d5b84f92647158c8ac7c283e8d5e6a8d3547714368d5d84f91647118c88c7c083e8d5e6a8d3547714368d5984f9064654144a3c451d628e1147a0e35071d050944a3c451d628e1147a0e35071d05092405128f1,0x1ea28eb14728a3d171a8b8e8284e251ea28eb14728a3d171a8b8e828492038947a8a3ac51ca28f45c6a2e3a0a138947a8a3ac51ca28f45c6a2e3a0a338947a8a3ac51ca28f45c6a2e3a0a524889a038947a8a3ac51ca28f45c6a2e3a0a338947a8a3ac51ca28f45c6a2e3a0a52688920228022e969aa5657,0x4869243f0b86c261689b1eb8d1a5e462d2316685b93d1f85c361309f1ab8a29174b4d52b4a8bc645e3e1c1f0daf3286994361b5f85c27c9b4289c644e3e0c1f0daf3286994361b5f85c27c93428ac64563e141f0daf3286994361b5d84c27c8b4288c64463e041f0daf3286994361b5d84c27c83434a0e25,0x14120e8692a16e1c14f81c740e32071f238f15468aa3a471f85c26c936160a7c163a0b19058f92c78aa34551d258ec2613645b03053e031d018c80c7c863c551a2a8e90c761309b20d8517046d8237411b208df8732995e6928f2] = true := by decide +kernel
def p1_11 : AtlasEntry := (26, e1 ++ [(7,12),(9,13),(6,14),(8,15),(10,16),(10,17),(11,18),(11,19),(14,20),(9,21),(7,22),(14,23),(12,24),(12,25)], x1 ++ [(9,7),(7,20),(14,12),(14,22),(12,20),(12,22),(12,23),(22,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_11 : verifyLeaf 28 22 p1_11 [0xf0b86c2613e4570c083a0419020fa3d6c88368f5f85c361309f20b8e0f1b078e83c641e3d0e65b2996a1550e6a87c1e360f1d078c83c661cca65498685148ba5f0b86c261529e9eb8d4aa7c2e1b098712acd151e4e2d27177988f85c361309f28a8a29174be170d84c34d353571758707c2e1b098682c159,0xf85c27c9a818307418320c1f0faf37869bc361f5f85c27c9281850742832141f0faf37869bc361f5d84c27c8a81810740832041f0faf37869bc361f5d84c27c82828b861c1d0e0c8707d1eb65c1b47afc2e1b0984f935c3060e83064183e8f5b260da3d7e170d84c27c92e1850742832141f47ad9506d1eb,0x1b44adc27c93018ac74563e895b0a0f3d469ea3a9a1b44aec27c8b0188c74463e895b020f3d469ea3a9a1b44acc27c83030b8d4aa7c2e1b0987126c62ea553e170d84c3893650d14522f85c36130d354aaaaae38226c113a0899044d834120e8542dca29174b4d52a898707438321c1f0faf37869bc361f5,0xe28f41c708a35071d05094ca3c451de28f41c708a35071d05194ca3c451de28f41c708a35071d05292444d014ca3c451de28f41c708a35071d05194ca3c451de28f41c708a35071d052934449011405174b4d52b098bc745e3e895b0e0ea6879ea34f51b44afc27c9b0189c744e3e895b060ea6879ea34f5,0x22f1f46ad87077343cf51a7a8da357e13e4d90c4e32271f46ad83077343cf51a7a8da356e13e4990c56322b1f46ad85079ea34f51dcd0da357613e4590c4632231f46ad81079ea34f51dcd0da356613e419195c5328f114778a3d071c228d41c741425328f114778a3d071c228d41c7414249014ca3c451d,0xa3bc51e8b8e5146a2e3a0a139947a8a3bc51e8b8e5146a2e3a0a12480e651ea28ef147a2e39451a8b8e8284e651ea28ef147a2e39451a8b8e828ce651ea28ef147a2e39451a8b8e82949222680e651ea28ef147a2e39451a8b8e828ce651ea28ef147a2e39451a8b8e82949a224808a008ba5a6a9594c5e3,0x490fc2e1b0984a26c7a834697918b48c5c8e8cd0f7e170d84c27c6a828a45d2d354ad2a2f19178f87d6c383cda1a6d0d87d7e1709f26d0a2719138f87d6c183cda1a6d0d87d7e1709f24d0a2b19158f87d6c283cda1a6d0d87d761309f22d0a2319118f87d6c083cda1a6d0d87d761309f20d0d2e39947a8,0x47e1a3f039d81cf40e72073dc54983c50d0f34707c2e1b098682c15950483a1a4a85b870d36071d038c81c6c8e3c751a3a8e91c7e1709b24d85869b058e82c6416364b1e3a8d1d474963b0984d916c0c34d80c740632031b218f1d468ea3a431d84c26c836175c11b608dd046c823761cca6549a4a3c921a,0x632031a93478cdc1a6e0ed16668b3ab49f028d814740a32051a93278cdc1a6e0ed16668b3a349f008d804740232011a93078a9a2a2a5f0b86c2613e6651d328fcf47e073b039e81ce40e7b8a93678cca3a651f8e8fc0e76073d039c81cf715268f199474ca3f2d1f81cec0e7a0739039ee2a4c9e3328e99,0x1c6c0e3a0719038ee351526cf1934349a1d3a4f80c6c063a0319018ee3515268f1934349a1d5a4f8146c0a3a0519028ee3515264f1934349a1d1a4f8046c023a0119008ee3515260f17346954be170d84c27cf459ba2cf37069b83af49f038d81c740e32071a93678f459ba2cf37069b83a749f018d80c74,0x4c2ace095b04ae8256412bcea774aa5c4b130a8cba5a5d2ea3a552f85c361309f1ea8c9a33299d2a97c2e1b098559c12b6095d04ac82579d4ee954b89626551974b4ba5d474aa5f0b86c2613e3d5183454d1c562d148ba5f0b86c2613650d1d56ad54abe170d84c26cd2d47c2e1b0984f9934349a1d7a4f8,0xe2b168a45f0b86c261365cd1a5f0b86c2613666533a552f85c36130ab35126a893f109b884ec42662139449e4762c4d2a32e96974ba8e954be170d84c27c7aa3668cca674aa5f0b86c261566a24d5127e2137109d884cc4272893c8ec589b5465d2d2e9751d2a97c2e1b0984f8f5468d1994ce954be170d8,0x463ca31a518f834708a360d1d068d092406118d08c794634a31f068e1146c1a3a0d1a1308c68463ca31a518f834708a360d1d068d1984634231e518d28c7c1a38451b068e8346949222680c231a118f28c69463e0d1c228d834741a3466118d08c794634a31f068e1146c1a3a0d1a526889202280d1a3068,0xa118f28c69463e0d1c228d834741a3426118d08c794634a31f068e1146c1a3a0d1a3308c68463ca31a518f834708a360d1d068d292444d0184634231e518d28c7c1a38451b068e83468cc231a118f28c69463e0d1c228d834741a34a4d112404501b346118d08c794634a31f068e1146c1a3a0d1a1308c68,0xe5146c1a3a0d1a3308c68463ca31a518f834728a360d1d068d292444d0184634231e518d28c7c1a39451b068e83468cc231a118f28c69463e0d1ca28d834741a34a4d112404501a3464d1e170d84c26cc231a118f28c69463e0d1c228d834741a3426118d08c794634a31f068e1146c1a3a0d1a12480c231,0x146c1a3a0d1a524889a0308c68463ca31a518f834728a360d1d068d1984634231e518d28c7c1a39451b068e8346949a224808a03668c231a118f28c69463e0d1ca28d834741a3426118d08c794634a31f068e5146c1a3a0d1a12480c231a118f28c69463e0d1ca28d834741a3426118d08c794634a31f068,0x3c2e1b0984d9e170d84c26cd1a3c2e1b0984d984634231e518d28c7c1a39451b068e834684c231a118f28c69463e0d1ca28d834741a342490184634231e518d28c7c1a39451b068e834684c231a118f28c69463e0d1ca28d834741a3466118d08c794634a31f068e5] = true := by decide +kernel
def a1 : List AtlasEntry := [p1_0,p1_1,p1_2,p1_3,p1_4,p1_5,p1_6,p1_7,p1_8,p1_9,p1_10,p1_11]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv1 : verifyCoverRoot a1 23 r1 [0x1651240e30a206102005a868bacaa89a48a079c69859449038c2881840800e79a3d2e9f0b86c261609c953e170d84c341315544d24503ce34c2ca2481c61440c20400338c0a9f0b86c261a0988e48f0b86c26160e84e551a0b45825aa0b45825aa8d05a2c129505a2c129545a38542909a385428c9a24a1d,0x5103081007d430707c2e1b09858272b2aa2692281e71a61651240e30a20610200dac70b2aa2692281e71a61651240e30a20610200b9870e8f05834120d45a23aaa89a48a079c69859449038c28818408026a0e143c160d0483516892aeb2aa2692281e71a61651240e30a206102007aeb2aa2692281e71a6,0x1961759551349140f38d30b28920718510308100bd961759551349140f38d30b28920718510308100ad458707c2e1b098682c13161759551349140f38d30b289207185103081009d730707c2e1b098682c1315d65544d24503ce34c2ca2481c61440c20402358c1759551349140f38d30b28920718] = true := by decide +kernel
theorem ref1 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 12 e1 x1) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv1
  simp only [a1, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def e2 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11)]
def x2 : List (Nat × Nat) := [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)]
def r2 : AtlasEntry := (12, e2, x2)
def p2_0 : AtlasEntry := (24, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,13),(12,14),(13,15)], x2)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_0 : verifyLeaf 28 18 p2_0 [0xe045b022f12aca3035417a20b92f85c36130a6a690d50de886fc2e1b098515a413da09f8589a40bda05d022c8117895e5981a40bda05f022d811789525581a40bda05f022d811789565181aa0bd105f85c36130a6b5417a20bf0b86c261494d112404501e170d84c3c160d04827af0b86c261e0b06824139,0x413f0b136817a40ba0459022f12bcb3036817a40be045b022f12a4ab036817a40be045b022f12aca3035417a20bf0b86c2614d6a82f4417e170d84c2929222680d505e882fc2e1b098539aa8fd147f85c36130a4b48278c13f0b1348178c0ba0459022f12bcb30348178c0be045b022f12a4ab0348178c0b,0x59406aa2fc266e133b099984cf8266c1336a7426da13799f0b86c261456101aa8fd147f85c36130a735417a20bf0b86c261496904f9827e1626902f9817408b2045e25796606902f9817c08b6045e25495606902f9817c08b6045e25594606a82f441725f0b86c261494931aa1bd10df85c36130a2b6827a,0xbe170d84c2929262688d505e882fc2e1b098539aa8fd147f85c36130a4b88278c13f0b1388178c0ba0459022f12bcb30388178c0be045b022f12a4ab0388178c0be045b022f12aca3035417a20bb2f85c36130a6a6909223c2e1b098505a28bf099b84cec2666133e099b04cda9d09b684de67c2e1b09851,0x99f0b86c2614e6121348785c36130a2b4517e1337099d84ccc267c1336099b53288d545f84cdc26761333099f04cd8266d4c223551fa28ff0b86c2614e6a82f4417e170d84c292e209f304fc2c4e205f302e8116408bc4af2cc0e205f302f8116c08bc4a92ac0e205f302f8116c08bc4ab28c0d505e882ec,0x7895e5981f40be205f022d811789525581f40be205f022d8117895651813486a86f4437e170d84c2829a235417a20bf0b86c261454901e170d84c294da05e27c2e1b098539a484509ea84fe170d84c294ca42284f5427eaf85c36130a5309092d97c2e1b098529a09b904de67c2e1b0985399486826e4137,0x5f022d8117895651813486a86f4437e170d84c28292235417a20bf0b86c261454d01e170d84c2844d21ea82f44176aa3f0b86c2614e65009b43d505e882ed147e170d84c29cc2035417a20bf0b86c261456a82f441765f0b86c2614a6a82f441699f0b86c2614e6d21f413e209f8589f40be205d022c811,0x7c2e1b098519d5f0b86c261416101e170d84c2844d21ea82f44176aa3f0b86c2614a65009b43d505e882ed147e170d84c294c2035417a20bf0b86c261456a82f441765f0b86c2614a6a82f441799f0b86c2614e6921f413e209f8589f40be205d022c8117895e5981f40be205f022d811789525581f40be2,0x86c26146757c2e1b098519844785c36130a313487aa0bd105daa8fc2e1b09852994426d0f5417a20bb451f85c36130a530889a23c2e1b0985189a43d505e882ed547e170d84c29cca213687aa0bd105da28fc2e1b0985398444911e170d84c282e84db426f33e170d84c28cca03c2e1b098505d08b6845e2,0xf0b] = true := by decide +kernel
def p2_1 : AtlasEntry := (24, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,13),(12,14)], x2 ++ [(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_1 : verifyLeaf 28 20 p2_1 [0xe87a16a5181aa0bd705c97c2e1b0985353486a86f5c37e170d84c28ad219ed0cf42c4d219ed0cf42c4b303182788834441b5d0e6307e16a55818c13c441a220e6306d743f0b528c0d505eb82fc2e1b098535aa0bd705f85c36130a4a688920228092f85c36130f058341209e9e70f0b86c261e0b06824135,0x89b433d219e85896606304f110688836ba1cc60f42d4ab03182788834441cc60dae87a16a5181aa0bd705f85c36130a6b5417ae0bf0b86c2614949113406a82f5c17e170d84c29cd547eba3fc2e1b098525a433c619e8589a433c619e8589660630cf110688836ba1cc60f42d4ab03186788834441cc60da,0x517e3337199d8cccc667c3336199b53a336d19bf6f85c36130a2b080d547eba3fc2e1b098539aa0bd705f85c36130a4b4867cc33d0b134867cc33d0b12cc0c619e220d1106d74398c1f85a9560630cf1106888398c1b5d0fc2d4a3035417ae0b92f85c36130a4a498d50deb86fc2e1b098515b433d219e85,0xc2614949313446a82f5c17e170d84c29cd547eba3fc2e1b098525c433c619e8589c433c619e8589660630cf110688836ba1cc60f42d4ab03186788834441cc60dae87a16a5181aa0bd705d97c2e1b0985353484911e170d84c282d745f84cdc26761333099f04cd8266d4e84db426fdbe170d84c28aca035,0x36130a730909a43c2e1b098515ae8bf099b84cec2666133e099b04cda99446aa2fc666e333b19998ccf8666c3336a6111aa8fd747f85c36130a735417ae0bf0b86c26149710cf9867a162710cf9867a16259818c33c441a220dae873183f0b52ac0c619e220d110731836ba1f85a94606a82f5c1765f0b86,0x8834441b5d0e6307216a55818c13c441a220e6306d74390b528c09a435437ae1bf0b86c261414d11aa0bd705f85c36130a2a480f0b86c2614a6302f13e170d84c29cd242284f5427f0b86c2614a65211467aa33f17c2e1b098529848496cbe170d84c294d04dc826fdbe170d84c29cca434337219bf6f85c,0x6d743b0b528c09a435437ae1bf0b86c261414911aa0bd705f85c36130a2a680f0b86c261422690f5417ae0bb551f85c36130a732804c61ea82f5c176ba3f0b86c2614e6101aa0bd705f85c36130a2b5417ae0bb2f85c36130a535417ae0b4cf85c36130a73690fa19f10cf42c4fa19f10cf42c4b30318278,0x84c28ae2f85c36130a0b080f0b86c261422690f5417ae0bb551f85c36130a532804c61ea82f5c176ba3f0b86c2614a6101aa0bd705f85c36130a2b5417ae0bb2f85c36130a535417ae0bccf85c36130a73490fa19f10cf42c4fa19f10cf42c4b303182788834441b5d0e6307616a55818c13c441a220e630,0x187aa0bd705dae8fc2e1b0985298444d11e170d84c28c4d21ea82f5c176aa3f0b86c2614e651098c3d505eb82ed747e170d84c29cc222488f0b86c261412a12f8296c14ba0a59052fa296d14bf4b53a136d09bf0b86c261456501e170d84c2825465f072d839741cb20e5f472da397e96a7462da317e170d,0xcc787d19368c9d464ca326dce2a1f8c8dc64763233191e6532d28b03c786e3c3b1e198f0fa326d193a8c99464db9c143f191b8c8ec6466323cca65a506060f1e170d84c3c160d04827af0b86c261e0b06824139785c36130a338be170d84c28cc223c2e1b0985189a43d505eb82ed547e170d84c294ca213,0x8d864743232191e6532d2ab038326c193a0c99064f8786c3c3a1e190f0db9c103e191b0c8e86464323cca65a546078f0dc78763c331e1f464da327519328c9b738e87e3237191d8c8cc647994cb4a6c0f1e1b8f0ec78663c3e8c9b464ea32651936e70d0fc646e323b19198c8f3299694981e3c371e1d8f0,0xaa86f3437e170d84c28ce905aa82f3417e170d84c2949a224808a016349617064d8327419320c9f0f0d878743c321e1b738e07c3236191d0c8c8647994cb4aec0e0c9b064e83264193e1e1b0f0e878643c36e70c0f8646c323a19190c8f3299695981c19360c9d064c8327c3c361e1d0f0c8786dce281f0c,0x8d0bf0b86c2614a45312404501e170d84c3c160d04827af0b86c261427422da11789f0b86c261466901d5baf85c36130a13280eaa3d8d1f228fe170d84c2849a03aa8f6347c8a3f85c36130a12480eaa3d8d1f228fe170d84c284e90daa86f3437e170d84c28ce905aa82f3417e170d84c2949222680e90d,0x195434aa1f028d814740a32051d26e2c4346dcc68f3299f0b86c26176a324c0ca03c246e123b0919848f92c990da599860f43079866fa336d19bf0b86c2614649918406a82d5417aa2bc685f85c36130a535416aa0bd515e342fc2e1b0985291484d01aa0b5505ea8af1a17e170d84c29cd505aa82f5457,0x5aa82f1a17e170d84c28cd505aa82f542f8d0bf0b86c2614249113406a82d54178d0bf0b86c261466a82d5417aa17c685f85c36130a126889203c2e1b098509e1cb70e5d872cc397c964c8662cc9aa1e26a3c9f0b86c2614e4991b407832dc19760cb3065f25932188b322a875144f27c2e1b09853926469,0x1e170d84c284f0b86c2614269018944f27c2e1b098519aa0b5505f85c36130a12488ca038ac5a2f85c36130a13080d50] = true := by decide +kernel
def p2_2 : AtlasEntry := (24, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,13),(12,15),(13,14)], x2 ++ [(12,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_2 : verifyLeaf 28 18 p2_2 [0xe045b022f12aca3034417aa0b92f85c36130a6a690d10dea86fc2e1b098515a413da09e8589a40bda05d022c8117895e5981a40bda05f022d811789525581a40bda05f022d811789565181a20bd505f85c36130a6b4417aa0bf0b86c261494d112404501e170d84c3c160d04827af0b86c261e0b06824139,0x413d0b136817a40ba0459022f12bcb3036817a40be045b022f12a4ab036817a40be045b022f12aca3034417aa0bf0b86c2614d6882f5417e170d84c2929222680d105ea82fc2e1b098539a28fd547f85c36130a4b48278c13d0b1348178c0ba0459022f12bcb30348178c0be045b022f12a4ab0348178c0b,0x594068a2fc266e133b099984cf8266c1336a7426da13799f0b86c261456101a28fd547f85c36130a734417aa0bf0b86c261496904f9827a1626902f9817408b2045e25796606902f9817c08b6045e25495606902f9817c08b6045e25594606882f541725f0b86c261494931a21bd50df85c36130a2b6827a,0xbe170d84c2929262688d105ea82fc2e1b098539a28fd547f85c36130a4b88278c13d0b1388178c0ba0459022f12bcb30388178c0be045b022f12a4ab0388178c0be045b022f12aca3034417aa0bb2f85c36130a6a6909223c2e1b098505aa8bf099b84cec2666133e099b04cda9d09b684de67c2e1b09851,0x99f0b86c2614e6121348785c36130a2b5517e1337099d84ccc267c1336099b53288d145f84cdc26761333099f04cd8266d4c223451faa8ff0b86c2614e6882f5417e170d84c292e209f304f42c4e205f302e8116408bc4af2cc0e205f302f8116c08bc4a92ac0e205f302f8116c08bc4ab28c0d105ea82ec,0x7895e5981f40be205f022d811789525581f40be205f022d8117895651813486886f5437e170d84c2829a234417aa0bf0b86c261454901e170d84c294d205e27c2e1b098539a484509ea84fe170d84c294ca42284f5427eaf85c36130a5309092d97c2e1b098529a09b904de67c2e1b0985399486826e4137,0x5f022d8117895651813486886f5437e170d84c28292234417aa0bf0b86c261454d01e170d84c2844da1e882f541768a3f0b86c2614e65009a43d105ea82ed547e170d84c29cc2034417aa0bf0b86c261456882f541765f0b86c2614a6882f541699f0b86c2614e6d21f413e209e8589f40be205d022c811,0x7c2e1b098519d5f0b86c261416101e170d84c2844da1e882f541768a3f0b86c2614a65009a43d105ea82ed547e170d84c294c2034417aa0bf0b86c261456882f541765f0b86c2614a6882f541799f0b86c2614e6921f413e209e8589f40be205d022c8117895e5981f40be205f022d811789525581f40be2,0x86c26146757c2e1b098519844785c36130a313687a20bd505da28fc2e1b0985299442690f4417aa0bb551f85c36130a530889a23c2e1b0985189b43d105ea82ed147e170d84c29cca213487a20bd505daa8fc2e1b0985398444911e170d84c282e84db426f33e170d84c28cca03c2e1b098505d08b6845e2,0xf0b] = true := by decide +kernel
def p2_3 : AtlasEntry := (24, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,13),(12,15)], x2 ++ [(12,14),(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_3 : verifyLeaf 28 20 p2_3 [0x687a16a5181aa0bd305c97c2e1b0985353486a86f4c37e170d84c28ad219ed0cfc2c4d219ed0cfc2c4b303982788834441b4d0e7307e16a5581cc13c441a220e7306d343f0b528c0d505e982fc2e1b098535aa0bd305f85c36130a4a688920228092f85c36130f058341209c9c78f0b86c261e0b06824135,0x89b433d219f85896607304f1106888369a1ce60f42d4ab03982788834441ce60da687a16a5181aa0bd305f85c36130a6b5417a60bf0b86c2614949113406a82f4c17e170d84c29cd547e9a3fc2e1b098525a433c619f8589a433c619f8589660730cf1106888369a1ce60f42d4ab03986788834441ce60da,0x517e3337199d8cccc667c3336199b53a336d19bf6f85c36130a2b080d547e9a3fc2e1b098539aa0bd305f85c36130a4b4867cc33f0b134867cc33f0b12cc0e619e220d1106d3439cc1f85a9560730cf110688839cc1b4d0fc2d4a3035417a60b92f85c36130a4a498d50de986fc2e1b098515b433d219f85,0xc2614949313446a82f4c17e170d84c29cd547e9a3fc2e1b098525c433c619f8589c433c619f8589660730cf1106888369a1ce60f42d4ab03986788834441ce60da687a16a5181aa0bd305d97c2e1b0985353484911e170d84c282d345f84cdc26761333099f04cd8266d4e84db426fdbe170d84c28aca035,0x36130a730909a43c2e1b098515a68bf099b84cec2666133e099b04cda99446aa2fc666e333b19998ccf8666c3336a6111aa8fd347f85c36130a735417a60bf0b86c26149710cf9867e162710cf9867e1625981cc33c441a220da6873983f0b52ac0e619e220d1107398369a1f85a94606a82f4c1765f0b86,0x8834441b4d0e7307216a5581cc13c441a220e7306d34390b528c09a435437a61bf0b86c261414d11aa0bd305f85c36130a2a480f0b86c2614a7302f13e170d84c29cd242284f5427f0b86c2614a65211467aa33d17c2e1b098529848496cbe170d84c294d04dc826fdbe170d84c29cca434337219bf6f85c,0x6d343b0b528c09a435437a61bf0b86c261414911aa0bd305f85c36130a2a680f0b86c261422690f5417a60bb551f85c36130a732804e61ea82f4c1769a3f0b86c2614e6101aa0bd305f85c36130a2b5417a60bb2f85c36130a535417a60b4cf85c36130a73690fa19f10cfc2c4fa19f10cfc2c4b30398278,0x84c28aa2f85c36130a0b080f0b86c261422690f5417a60bb551f85c36130a532804e61ea82f4c1769a3f0b86c2614a6101aa0bd305f85c36130a2b5417a60bb2f85c36130a535417a60bccf85c36130a73490fa19f10cfc2c4fa19f10cfc2c4b303982788834441b4d0e7307616a5581cc13c441a220e730,0x987aa0bd305da68fc2e1b0985298444d11e170d84c28c4d21ea82f4c176aa3f0b86c2614e65109cc3d505e982ed347e170d84c29cc222488f0b86c261412a12f8296c14ba0a59052fa296d14bf4b53a136d09bf0b86c261456501e170d84c2825465f072d839741cb20e5f472da397e96a7462da317e170d,0xcc787d19368c9d464ca326dce2a1f8c8dc64763233191e6532ca8b03c786e3c3b1e198f0fa326d193a8c99464db9c143f191b8c8ec6466323cca659506060e1e170d84c3c160d04827af0b86c261e0b06824139785c36130a328be170d84c28cc223c2e1b0985189a43d505e982ed547e170d84c294ca213,0x8d864743232191e6532caab038326c193a0c99064f8786c3c3a1e190f0db9c103e191b0c8e86464323cca659546078f0dc78763c331e1f464da327519328c9b738e87e3237191d8c8cc647994cb2a6c0f1e1b8f0ec78663c3e8c9b464ea32651936e70d0fc646e323b19198c8f3299654981e3c371e1d8f0,0xe686d5437e170d84c28ce905e682d5417e170d84c2949a224808a0392b1617064d8327419320c9f0f0d878743c321e1b738e07c3236191d0c8c8647994cb2aec0e0c9b064e83264193e1e1b0f0e878643c36e70c0f8646c323a19190c8f3299655981c19360c9d064c8327c3c361e1d0f0c8786dce281f0c,0xbce85f85c36130a522989202280f0b86c261e0b06824139785c36130a13abe170d84c284d203a116d08bc4f85c36130a33280eaa3e451ece8fe170d84c2849a03aa8f9147b3a3f85c36130a12480eaa3e451ece8fe170d84c284e90de686d5437e170d84c28ce905e682d5417e170d84c2949222680e90d,0x2ed464981a407812dc097604b3025d24932188b522a875144f27c2e1b0985392686501e1237091d848cc2474924c86d2d4c3079866d0c1fd19b68cdf85c36130a324d0c2035417aa2b5505e742fc2e1b098529aa0bd515aa82f3a17e170d84c2948a42680d505ea8ad54179d0bf0b86c2614e6a82f5456aa,0xa82d54179d0bf0b86c261466a82f542eaa0bce85f85c36130a124889a035416aa0bce85f85c36130a335417aa175505e742fc2e1b0985093444901e170d84c284f0a5b852ec296614ba492643316a4d50f1351e4f85c36130a724d0da032a869543e071b038e81c640e3e4dc58868db99d1e6533e170d84c,0xf0b86c26142785c36130a135587d09b684df85c36130a33680d203c2e1b098509a8c3e845b422fc2e1b098519a40650145e2917c2e1b0985098406] = true := by decide +kernel
def p2_4 : AtlasEntry := (25, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,13),(12,24),(13,14)], x2 ++ [(12,14),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_4 : verifyLeaf 28 19 p2_4 [0x818c33c541a2a0e6306d743d0b528c0d105eb82e4be170d84c29a9a434437ae1bf0b86c26145690cf6867a162690cf6867a16259818c13c541a2a0dae873183f0b52ac0c609e2a0d150731836ba1f85a94606882f5c17e170d84c29ad105eb82fc2e1b0985253444901140597c2e1b098782c1a0904f4f38,0x70d84c28ada19e90cf42c4da19e90cf42c4b30318278a834541b5d0e6307a16a55818c13c541a2a0e6306d743d0b528c0d105eb82fc2e1b098535a20bd705f85c36130a4a4889a034417ae0bf0b86c2614e68a3f5d1fe170d84c292d219e30cf42c4d219e30cf42c4b30318678a834541b5d0e6307a16a55,0x37edf0b86c261456501a28bf199b8ccec6666333e199b0ccda9d19b68cdfb7c2e1b09851584068a3f5d1fe170d84c29cd105eb82fc2e1b098525a433e619e8589a433e619e8589660630cf15068a836ba1cc60fc2d4ab0318678a834541cc60dae87e16a5181a20bd705c97c2e1b09852524c6886f5c37e1,0x4a3034417ae0bb2f85c36130a4a4989a234417ae0bf0b86c2614e68a3f5d1fe170d84c292e219e30cf42c4e219e30cf42c4b30318678a834541b5d0e6307a16a55818c33c541a2a0e6306d743d0b528c0d105eb82ecbe170d84c29a9a42488f0b86c261416ba2fc266e133b099984cf8266c1336a7426da1,0x4e6521a19b90cdfb7c2e1b0985398484d21e170d84c28ad745f84cdc26761333099f04cd8266d4ca234517e3337199d8cccc667c3336199b53088d147eba3fc2e1b098539a20bd705f85c36130a4b8867cc33d0b138867cc33d0b12cc0c619e2a0d1506d74398c1f85a9560630cf15068a8398c1b5d0fc2d,0xcf8867a16259818c13c541a2a0dae87318390b52ac0c609e2a0d150731836ba1c85a94604d21a21bd70df85c36130a0a688d105eb82fc2e1b098515240785c36130a53181789f0b86c2614e69211427aa13f85c36130a532908a33d519f8be170d84c294c2424b65f0b86c2614a6826e4137edf0b86c261,0x2ac0c609e2a0d150731836ba1d85a94604d21a21bd70df85c36130a0a488d105eb82fc2e1b098515340785c36130a113887a20bd705da28fc2e1b0985399402630f4417ae0bb5d1f85c36130a73080d105eb82fc2e1b098515a20bd705d97c2e1b098529a20bd705a67c2e1b098539b487d0cf8867a1627d,0xcbf4b53a316d18bf0b86c26145717c2e1b098505840785c36130a113887a20bd705da28fc2e1b0985299402630f4417ae0bb5d1f85c36130a53080d105eb82fc2e1b098515a20bd705d97c2e1b098529a20bd705e67c2e1b098539a487d0cf8867a1627d0cf8867a16259818c13c541a2a0dae873183b0b5,0x68a3f0b86c2614a651098c3d105eb82ed747e170d84c294c222688f0b86c261462710f4417ae0bb451f85c36130a732884c61e882f5c176ba3f0b86c2614e6111244785c36130a095097c14b60a5d052c8297d14b68a5fa5a9d09b684df85c36130a2b280f0b86c261412a32f8396c1cba0e59072fa396d1,0x4cb4a4c0f1a1b8d0ec6866343e8c9b464ea32651936e7150f8346c1a3a0d19068f3299694581e34371a1d8d0cc687d19368c9d464ca326dce0a1f068d834741a320d1e6532d28303078f0b86c261e0b0682413d785c36130f058341209cbc2e1b098519c5f0b86c261466111e170d84c28c4e21e882f5c17,0xd0e868643436e7140fa346d1a3a8d19468f3299695581c19360c9d064c8327c34361a1d0d0c8686dce081f468da34751a328d1e6532d2a303c686e343b1a198d0fa326d193a8c99464db9c743e0d1b068e834641a3cca65a536078d0dc687634331a1f464da327519328c9b738687c1a360d1d068c834799,0xb86c2614a49113407686d4437921bf0b86c261467682d4417920bf0b86c2614a4d112404500b1a4b0b8326c193a0c99064f8686c343a1a190d0db9c703e8d1b468ea34651a3cca65a57607064d8327419320c9f0d0d8687434321a1b738607d1a368d1d468ca347994cb4acc0e0c9b064e83264193e1a1b0,0x6c2614e6882d44178a2bc685f85c36130a522989202280f0b86c261e0b0682413d785c36130a13a116d08bc4f85c36130a33480eadd7c2e1b0985099407451ec68f9547f0b86c261424d01d147b1a3e551fc2e1b0985092407451ec68f9547f0b86c261427686d4437921bf0b86c261467682d4417920bf0,0x2793e170d84c29c9323480caa1a550f8146c0a3a0519028e9371621a36e6347994cf85c36130bb5192606501c0a36051d028c8147c964d86d2ccc307a183cc337d19b68cdf85c36130a324c8c2034416a20bc515e342fc2e1b098529a20b5105e28af1a17e170d84c2948a42680d105a882f14578d0bf0b8,0xd17c2e1b0985098406882d44178d0bf0b86c261466882d44178a17c685f85c36130a124889a034416a20bc685f85c36130a334416a20bc50be342fc2e1b0985093444901e170d84c284f0e5b872ec39661cbe4b26c331664d10f1351e4f85c36130a724c8da03c196e0cbb0659832f92c9b0c45991443a8a,0xf0b86c26142785c36130a13480c4a2793e170d84c28cd105a882fc2e1b0985092446501c562] = true := by decide +kernel
def p2_5 : AtlasEntry := (25, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,13),(12,24),(13,15)], x2 ++ [(12,14),(12,15),(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_5 : verifyLeaf 28 19 p2_5 [0x81cc33c541a2a0e7306d343d0b528c0d105e982e4be170d84c29a9a434437a61bf0b86c26145690cf6867e162690cf6867e1625981cc13c541a2a0da6873983f0b52ac0e609e2a0d1507398369a1f85a94606882f4c17e170d84c29ad105e982fc2e1b0985253444901140597c2e1b098782c1a0904e4e3c,0x70d84c28ada19e90cfc2c4da19e90cfc2c4b30398278a834541b4d0e7307a16a5581cc13c541a2a0e7306d343d0b528c0d105e982fc2e1b098535a20bd305f85c36130a4a4889a034417a60bf0b86c2614e68a3f4d1fe170d84c292d219e30cfc2c4d219e30cfc2c4b30398678a834541b4d0e7307a16a55,0x37edf0b86c261456501a28bf199b8ccec6666333e199b0ccda9d19b68cdfb7c2e1b09851584068a3f4d1fe170d84c29cd105e982fc2e1b098525a433e619f8589a433e619f8589660730cf15068a8369a1ce60fc2d4ab0398678a834541ce60da687e16a5181a20bd305c97c2e1b09852524c6886f4c37e1,0x4a3034417a60bb2f85c36130a4a4989a234417a60bf0b86c2614e68a3f4d1fe170d84c292e219e30cfc2c4e219e30cfc2c4b30398678a834541b4d0e7307a16a5581cc33c541a2a0e7306d343d0b528c0d105e982ecbe170d84c29a9a42488f0b86c2614169a2fc266e133b099984cf8266c1336a7426da1,0x4e6521a19b90cdfb7c2e1b0985398484d21e170d84c28ad345f84cdc26761333099f04cd8266d4ca234517e3337199d8cccc667c3336199b53088d147e9a3fc2e1b098539a20bd305f85c36130a4b8867cc33f0b138867cc33f0b12cc0e619e2a0d1506d3439cc1f85a9560730cf15068a839cc1b4d0fc2d,0xcf8867e1625981cc13c541a2a0da687398390b52ac0e609e2a0d1507398369a1c85a94604d21a21bd30df85c36130a0a688d105e982fc2e1b098515240785c36130a53981789f0b86c2614e69211427aa13f85c36130a532908a33d519e8be170d84c294c2424b65f0b86c2614a6826e4137edf0b86c261,0x2ac0e609e2a0d1507398369a1d85a94604d21a21bd30df85c36130a0a488d105e982fc2e1b098515340785c36130a113887a20bd305da28fc2e1b0985399402730f4417a60bb4d1f85c36130a73080d105e982fc2e1b098515a20bd305d97c2e1b098529a20bd305a67c2e1b098539b487d0cf8867e1627d,0xcbf4b53a316d18bf0b86c26145517c2e1b098505840785c36130a113887a20bd305da28fc2e1b0985299402730f4417a60bb4d1f85c36130a53080d105e982fc2e1b098515a20bd305d97c2e1b098529a20bd305e67c2e1b098539a487d0cf8867e1627d0cf8867e1625981cc13c541a2a0da6873983b0b5,0x68a3f0b86c2614a65109cc3d105e982ed347e170d84c294c222688f0b86c261462710f4417a60bb451f85c36130a732884e61e882f4c1769a3f0b86c2614e6111244785c36130a095097c14b60a5d052c8297d14b68a5fa5a9d09b684df85c36130a2b280f0b86c261412a32f8396c1cba0e59072fa396d1,0x4cb2a4c0f1a1b8d0ec6866343e8c9b464ea32651936e7150f8346c1a3a0d19068f3299654581e34371a1d8d0cc687d19368c9d464ca326dce0a1f068d834741a320d1e6532ca8303070f0b86c261e0b0682413d785c36130f058341209cbc2e1b09851945f0b86c261466111e170d84c28c4e21e882f4c17,0xd0e868643436e7140fa346d1a3a8d19468f3299655581c19360c9d064c8327c34361a1d0d0c8686dce081f468da34751a328d1e6532caa303c686e343b1a198d0fa326d193a8c99464db9c743e0d1b068e834641a3cca659536078d0dc687634331a1f464da327519328c9b738687c1a360d1d068c834799,0xb86c2614a49113407686f2436a21bf0b86c261467682f2416a20bf0b86c2614a4d112404501c958b0b8326c193a0c99064f8686c343a1a190d0db9c703e8d1b468ea34651a3cca65957607064d8327419320c9f0d0d8687434321a1b738607d1a368d1d468ca347994cb2acc0e0c9b064e83264193e1a1b0,0x5c36130a7344178a2b5105e742fc2e1b09852914c4901140785c36130f058341209cbc2e1b098509d5f0b86c261426901d08b6845e27c2e1b0985199407451f2a8f6747f0b86c261424d01d147caa3d9d1fc2e1b0985092407451f2a8f6747f0b86c261427686f2436a21bf0b86c261467682f2416a20bf0,0x46dcce8f3299f0b86c26176a324c0d203c096e04bb0259812e9249b0c45a91443a8a2793e170d84c29c9343280e051b028e814640a3a4926c3696a6183cc336860fe8cdb466fc2e1b0985192686101a20bc515a882f3a17e170d84c294d105e28ad44179d0bf0b86c2614a45213406882f1456a20bce85f8,0xf148be170d84c284c2034416a20bce85f85c36130a3344178a175105e742fc2e1b0985092444d01a20b5105e742fc2e1b098519a20bc50ba882f3a17e170d84c2849a22480f0b86c261427852dc297614b30a5d24936198b52688789a8f27c2e1b0985392686d0195434aa1f038d81c740e32071f26e2c43,0x785c36130a13c2e1b098509aac3e84db426fc2e1b098519b406901e170d84c284d461f422da117e170d84c28cd203280a2] = true := by decide +kernel
def p2_6 : AtlasEntry := (25, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,13),(12,24)], x2 ++ [(12,14),(12,15),(13,14),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_6 : verifyLeaf 28 17 p2_6 [0x9c86c3b1626511e3337199d8cccc66721b0ec599844785c36130a524b6765b3ccf85c36130a7369092d9d96cf33e170d84c29cd2424b6765b3ccf85c36130a7329092d9d96cf33e170d84c29cc242688920228092d97c2e1b098782c1a0904f525b2f85c36130f058341209c9e70f0b86c261e0b06824135,0x994478ccdc66763333199c86c3b1666111e170d84c29492c9d964f33e170d84c29cda424b276593ccf85c36130a7349092c9d964f33e170d84c29cca424b276593ccf85c36130a730909222680f0b86c2614678ccdc66763333199c86c3b16a6d11e3337199d8cccc66721b0ec5b9a4478ccdc6676333319,0xf85c36130a724d0e051b028e814640a3e0d9b06cec2c48b43280caa1f028d814740a32051d85a9a40baa25acacf13e170d84c29c93438146c0a3a0519028f8366c1b3b0b322d0c203c2e1b098519e3337199d8cccc66721b0ec5a9b4478ccdc66763333199c86c3b16e6911e3337199d8cccc66721b0ec58,0x240785c36130a132a87e1237091d848cc24721625512f4816b2b3c4f85c36130a724c0f091b848ec2466123e0d9b06ce42cc8b03680caa1f028d814740a32051d8589a40baa25acacf13e170d84c29c93038146c0a3a0519028f8366c1b3b0b322c0d2032a87e1237091d848cc247216a5512f4816b2b3c4,0x7c2e1b098519b243c961aa2aeb267e170d84c29cc223c266e133b099984ce43614ccc5b9344690199f0b86c2614664d0d5157b2c3a499f85c36130a73488f099b84cec266613390d853331624d11940667c2e1b09851992435455ecb0eb267e170d84c29cd223c266e133b099984ce43614ccc5993446101,0xa8abd961d24cfc2e1b098529a44784cdc26761333099c86c29998b12488ca0333e170d84c28cc921aa2af65875933f0b86c2614a6911e1337099d84ccc26721b0a6662cc92230809a03c2e1b09850999f0b86c261466c90f2786a8aba499f85c36130a73088f099b84cec266613390d8533316a4d11b4066,0xb124d0e051b028e814640a3e04db026e43616245a19406101e170d84c284ccf85c36130a33648793c35455d24cfc2e1b098529844784cdc26761333099c86c29998b52488da0333e170d84c28cd921e4b0d51575933f0b86c2614a6111e1337099d84ccc26721b0a6662dc9223480ccf85c36130a332686,0x130f058341209ebc2e1b098782c1a0904f5838785c36130a13c2e1b098509e1237091d848cc24721b0b13c246e123b0919848e4361624981e1237091d848cc247c09b604dc86c2cc8b03680d2038b45f0b86c261426501c5a2f85c36130a13c246e123b0919848e43616a7028d814740a32051cb06e43615,0xa713c160d0482b4bb02c316618bd4aa713c160d0482bcb303c316e18bd4aa713c160d0482a4ab03c316e18bd4aa713c160d0482aca3028316418bd4aa713e170d84c2949b028316418bd4aa713e170d84c29c93038316c18bd4aa713e170d84c2848b038316c18bd4aa713e170d84c28c8303270c4f85c36,0x20ab28c0a0c59062f52a9c4f85c36130a526c0a0c59062f52a9c4f85c36130a724c0e0c5b062f52a9c4f85c36130a122c0e0c5b062f52a9c4f85c36130a320c0c9e3078f0b86c261e0b06824139667c2e1b098782c1a0904f9938785c36130f058341209cbc2e1b098782c1a0904e9c964b12c316618bd4a,0x1e170d84c3c160d04827cf0b86c261e0b0682413e52492c4b0c59862f52a9c4f05834120ad2ec0b0c59862f52a9c4f05834120af2cc0f0c5b862f52a9c4f05834120a92ac0f0c5b862f52a9c4f058341] = true := by decide +kernel
def p2_7 : AtlasEntry := (26, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(13,25),(13,15)], x2 ++ [(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_7 : verifyLeaf 28 19 p2_7 [0xb30348178c0be0c5b062d12a4ab0348178c0be0c5b062d12aca30284175a0b92f85c36130a6a690a10dd686fc2e1b098515a433da19d8589a40bda05d062c8316895e5981a40bda05f062d831689525581a40bda05f062d831689565181420bad05f85c36130a6a84175a0bf0b86c261494d112404500f38,0x86c261494931421bad0df85c36130a2b6867a433b0b136817a40ba0c59062d12bcb3036817a40be0c5b062d12a4ab036817a40be0c5b062d12aca30284175a0bf0b86c2614d5082eb417e170d84c2929222680a105d682fc2e1b098539428fad47f85c36130a4b48678c33b0b1348178c0ba0c59062d12bc,0x66133e099b04cda9d09b684de67c2e1b09851594050a2fc666e333b19998ccf8666c3336a7466da33699f0b86c261456101428fad47f85c36130a7284175a0bf0b86c26149690cf986761626902f9817418b20c5a25796606902f9817c18b60c5a25495606902f9817c18b60c5a25594605082eb41725f0b,0xc0e205f302f8316c18b44ab28c0a105d682ecbe170d84c2929262688a105d682fc2e1b098539428fad47f85c36130a4b88678c33b0b1388178c0ba0c59062d12bcb30388178c0be0c5b062d12a4ab0388178c0be0c5b062d12aca30284175a0bb2f85c36130a6a6909223c2e1b0985055a8bf099b84cec26,0x529a09b904de67c2e1b0985399486866e433699f0b86c2614e6121348785c36130a2ab517e1337099d84ccc267c1336099b53288a145f8ccdc66763333199f0ccd8666d4c222851f5a8ff0b86c2614e5082eb417e170d84c292e219f30cec2c4e205f302e8316418b44af2cc0e205f302f8316c18b44a92a,0x614e6d21f433e219d8589f40be205d062c8316895e5981f40be205f062d831689525581f40be205f062d8316895651813485086eb437e170d84c2829a2284175a0bf0b86c261454901e170d84c294fa05e27c2e1b098539a484509ea84fe170d84c294ca4228cf5467aaf85c36130a5309092d97c2e1b098,0x5e5981f40be205f062d831689525581f40be205f062d8316895651813485086eb437e170d84c282922284175a0bf0b86c261454d01e170d84c2844e21d082eb41750a3f0b86c2614e65009f43a105d682ead47e170d84c29cc20284175a0bf0b86c261455082eb41765f0b86c2614a5082eb41699f0b86c2,0x3e170d84c28cca03c2e1b098505d18b68c5a27c2e1b09851955f0b86c261416101e170d84c2844e21d082eb41750a3f0b86c2614a65009f43a105d682ead47e170d84c294c20284175a0bf0b86c261455082eb41765f0b86c2614a5082eb41799f0b86c2614e6921f433e219d8589f40be205d062c831689,0x30a2a0c04cf85c36130f058341209eb070f0b86c26146557c2e1b098519844785c36130a313887420bad05d428fc2e1b09852994427d0e84175a0bab51f85c36130a530889a23c2e1b0985189c43a105d682ea147e170d84c29cca213e87420bad05d5a8fc2e1b0985398444911e170d84c282e84db426f3,0x120aaa8c0a4a1f8c4dc62763133189d0c4c8626dca8c59462f5289f0b86c261494d814943f189b8c4ec6266313a18990c4db9518b28c5ea513e170d84c29a93029287e3137189d8c4cc627c3136189b73a316d18bd4a27c2e1b0985051605250fc626e313b18998c4f8626c3136e7462da317a944f85c361,0x140796c2c2a481d8c4cc627c3136189d0c4c8626dca0c59062f5289e0b068241595d814903b18998c4f8626c313a18990c4db9418b20c5ea513c160d0482bab3029207e3137189f0c4d862743132189b738316c18bd4a2782c1a0905455605240fc626e313e189b0c4e862643136e7062d8317a944f05834,0x139785c36130a134be170d84c284d2034bc5f0b86c261426501ad47e5a3d251fc2e1b0985093406b51f968f4947f0b86c261424901ad47e5a3d251fc2e1b098509da1bc90dd086fc2e1b098519da0bc905d082fc2e1b0985292444d01da1bc90dd086fc2e1b098519da0bc905d082fc2e1b0985293444901,0x822641136e5422ca117a9c4f85c36130a4a6c8a2a1f844dc22761133089d044c8226dca8459422f5389f0b86c2614d49914543f089b844ec2266113e089b044db9d08b6845ea713e170d84c2828b228a87e1137089d844cc227c1136089b73a116d08bd4e27c2e1b09851506464f165f0b86c261e0b06824,0xe822641136e5022c8117a9c4f05834120acaec8a281d844cc227c1136089d044c8226dca0459022f5389e0b0682415d59914503f089b844f8226c113a0899044db9c08b6045ea713c160d0482a2ab228a07e1137089f044d822741132089b738116c08bd4e2782c1a0905554645150fc226e113b0899844e,0x1e5a2f85c36130a13080d0a3d3d1e8a8fe170d84c2849a03428f4f47a2a3f85c36130a12480d0a3d3d1e8a8fe170d84c284e10de286eb437e170d84c28ce105e282eb417e170d84c2949222680e10de286eb437e170d84c28ce105e282eb417e170d84c2949a224808a024b21655140ec2266113e089b044,0xe8cdb466f9a99f0b86c261466690f56869ac3cda1f85c36130a53488c2038c374e1ba10dd686fc2e1b098519c60ba705d082eb417e170d84c2949222680e30dd386e84375a1bf0b86c261467182e9c17420bad05f85c36130a52688920228092f85c36130f058341209ebc2e1b098509a5f0b86c26142690,0xb417e170d84c28c9a038c174e0ba105d682fc2e1b098519240785c36130a13a136d09bccd37c2e1b098519a843cca1e610f3787e170d84c294ca23680e84db426f334df0b86c261466690f56869ac3cda1f85c36130a53088d203a136d09ba6e67c2e1b098519a843cca1e610f3787e170d84c294da23280,0x1e170d84c284eaf85c36130a13480e2d17c2e1b0985099407168b55f0b86c261426101c60ba705d082e] = true := by decide +kernel
def p2_8 : AtlasEntry := (26, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,14),(12,24),(13,25)], x2 ++ [(12,13),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_8 : verifyLeaf 28 19 p2_8 [0x3299694d91e3c371e1d8f0cc787d0936849d424ca126dca9a1f8e8dc74763a331d1e6532d29323c786e3c3b1e198f0fa126d093a8499424db95543f1d1b8e8ec74663a3cca65a516478f0dc78763c331e1f424da12750932849b72a287e3a371d1d8e8cc747994cb4a0c8c9e1e70f0b86c261e0b06824135,0x61e1d0f0c8786dca981f0e8d874743a321d1e6532d2b3238126c093a0499024f8786c3c3a1e190f0db95503e1d1b0e8e874643a3cca65a55647024d812740932049f0f0d878743c321e1b72a207c3a361d1d0e8c8747994cb4a8c8f1e1b8f0ec78663c3e849b424ea12650936e55d0fc746e3a3b1d198e8f,0x14249015747b0a3d151fc2e1b098509c21bb10df286fc2e1b098519c20bb105f282fc2e1b0985292444d01c21bb10df286fc2e1b098519c20bb105f282fc2e1b098529344490114065642cae049b024e81264093e1e1b0f0e878643c36e55c0f8746c3a3a1d190e8f3299695d91c0936049d024c8127c3c3,0x371e1d8f0cc787d0936849d424ca126dcaaa1f8e8dc74763a331d1e6532ca8b43c786e3c3b1e198f0fa126d093a8499424db95143f1d1b8e8ec74663a3cca659506868f1e170d84c284e845b422f13e170d84c28cd203ab75f0b86c2614261015747b0a3d151fc2e1b09850934055d1ec28f4547f0b86c26,0xdcaa81f0e8d874743a321d1e6532caab438126c093a0499024f8786c3c3a1e190f0db95103e1d1b0e8e874643a3cca659546878f0dc78763c331e1f424da12750932849b72ae87e3a371d1d8e8cc747994cb2a6d0f1e1b8f0ec78663c3e849b424ea12650936e54d0fc746e3a3b1d198e8f32996549a1e3c,0x22680e10dd886fb437e170d84c28ce105d882fb417e170d84c2949a224808a012b21697024d812740932049f0f0d878743c321e1b72ae07c3a361d1d0e8c8747994cb2aed0e049b024e81264093e1e1b0f0e878643c36e54c0f8746c3a3a1d190e8f32996559a1c0936049d024c8127c3c361e1d0f0c8786,0xeb82d5c17ba2bf0b86c2614a45312404501e170d84c3c160d04827af0b86c261427422da11789f0b86c261466501d5baf85c36130a13080eba3d851e9a8fe170d84c2849a03ae8f6147a6a3f85c36130a12480eba3d851e9a8fe170d84c284e10dd886fb437e170d84c28ce105d882fb417e170d84c29492,0x6a3e170d84c29c9303480f065b832ec19660cbd0f259311624570f935144f85c36130a724c0ca032a869543e051b028e814640a3a4d45b868db9851e6533e170d84c2ed4649b18406142f5c16ae0bdd15f85c36130a530a17ae0b5705ee8afc2e1b0985291484d01850bd705ab82f7457e170d84c29cc285,0x223080c285eb82d5c17e170d84c28cc285eb82d5c17ba17f0b86c2614249113406142f5c16ae0bf0b86c261466142f5c16ae0bdd0bf85c36130a126889203c2e1b098509e1a370d1d868cc347a1e4b26d2c4c307a183cc137d09b684df85c36130a324c0da03c396e1cbb0e59872f43c964cc58935c3e4e2,0xe84bd425ca12ec5a6f85c36130a524c86845ec28e93a9c4f85c36130a122c8e84bb425ea12ec5a6f85c36130a120c8d1e333e170d84c3c160d04827ac9c33299f0b86c261e0b0682413e60e1e170d84c284e2f85c36130a13480e2f85c36130a13280e4e2513e170d84c28cc285eb82d5c17e170d84c2849,0xe360f1d078c83c7994cdd5a906464f199f0b86c261e0b0682413d68e199f0b86c261e0b0682413e24722cca0459022e93a9c4f05834120ad2ec8e04bd025c812ec5a6f05834120ad2cc86045ec20e93a9c4f05834120a92ac8e04bb025e812ec5a6f05834120a928c8a8459422e93a9c4f85c36130a526c8,0x4fa3c6d1e3a8f19478eeb994cb52ec8cc09f478da3c751e328f1dd732996a5991a813e8f1b478ea3c651e3cca66ead4ab231027d1e368f1d478ca3c7994cdd5a94646e84f83c6c1e3a0f19078eeb994cb526c8cd09f078d83c741e320f1dd732996a4991aa13e0f1b078e83c641e3cca66ead48b231427c1,0x3d4e2513c160d0482a4ab0381aec0d7a06bd179bc160d0482a4a3028116408bd4e2513e170d84c2949b03a1af50d7286bd179be170d84c29493018117a2a3d4e2513e170d84c2848b03a1aed0d7a86bd179be170d84c2848303278c1e3c2e1b098782c1a0904e599f0b86c261e0b0682413e2464b21666e0,0x95607035d81af40d7a2b3782c1a0905494605062c8317a9c4a27c2e1b0985293607435ea1ae50d7a2b37c2e1b0985292603062f4d47a9c4a27c2e1b0985091607435da1af50d7a2b37c2e1b09850906068f1c964b12c116608bd4e2513c160d0482b4bb0381af40d7206bd179bc160d0482b4b301c117a28,0x785c36130f058341209f3c2e1b098782c1a0904f993c785c36130f058341209f392c9625862cc317a9c4a2782c1a0905697607035e81ae40d7a2b3782c1a0905696603862f4d07a9c4a2782c1a09054] = true := by decide +kernel
def p2_9 : AtlasEntry := (26, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,24),(12,15),(13,25),(13,14)], x2 ++ [(12,13),(12,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_9 : verifyLeaf 28 19 p2_9 [0xb30348178c0be0c5b062d12a4ab0348178c0be0c5b062d12aca302a4175a0b92f85c36130a6a690a90dd686fc2e1b098515a433da19c8589a40bda05d062c8316895e5981a40bda05f062d831689525581a40bda05f062d831689565181520bad05f85c36130a6aa4175a0bf0b86c261494d112404500f38,0x86c261494931521bad0df85c36130a2b6867a43390b136817a40ba0c59062d12bcb3036817a40be0c5b062d12a4ab036817a40be0c5b062d12aca302a4175a0bf0b86c2614d5482eb417e170d84c2929222680a905d682fc2e1b098539528fad47f85c36130a4b48678c3390b1348178c0ba0c59062d12bc,0x66333e199b0ccda9d19b68cda67c2e1b09851594054a2fc666e333b19998ccf8666c3336a7466da33699f0b86c261456101528fad47f85c36130a72a4175a0bf0b86c26149690cf986721626902f9817418b20c5a25796606902f9817c18b60c5a25495606902f9817c18b60c5a25594605482eb41725f0b,0xc0e205f302f8316c18b44ab28c0a905d682ecbe170d84c2929262688a905d682fc2e1b098539528fad47f85c36130a4b88678c3390b1388178c0ba0c59062d12bcb30388178c0be0c5b062d12a4ab0388178c0be0c5b062d12aca302a4175a0bb2f85c36130a6a6909223c2e1b0985055a8bf199b8ccec66,0x529a19b90cda67c2e1b0985399486866e433699f0b86c2614e6121348785c36130a2ab517e3337199d8cccc667c3336199b53288a945f8ccdc66763333199f0ccd8666d4c222a51f5a8ff0b86c2614e5482eb417e170d84c292e219f30ce42c4e205f302e8316418b44af2cc0e205f302f8316c18b44a92a,0x614e6d21f433e219c8589f40be205d062c8316895e5981f40be205f062d831689525581f40be205f062d8316895651813485486eb437e170d84c2829a22a4175a0bf0b86c261454901e170d84c294fa05e27c2e1b098539a484519ea8cfe170d84c294ca4228cf5467aaf85c36130a5309092d97c2e1b098,0x5e5981f40be205f062d831689525581f40be205f062d8316895651813485486eb437e170d84c2829222a4175a0bf0b86c261454d01e170d84c2844f21d482eb41754a3f0b86c2614e65009f43a905d682ead47e170d84c29cc202a4175a0bf0b86c261455482eb41765f0b86c2614a5482eb41699f0b86c2,0x3e170d84c28cca03c2e1b098505d18b68c5a27c2e1b09851955f0b86c261416101e170d84c2844f21d482eb41754a3f0b86c2614a65009f43a905d682ead47e170d84c294c202a4175a0bf0b86c261455482eb41765f0b86c2614a5482eb41799f0b86c2614e6921f433e219c8589f40be205d062c831689,0x30a2a0c84cf85c36130f058341209eb270f0b86c26146557c2e1b098519844785c36130a313c87520bad05d528fc2e1b09852994427d0ea4175a0bab51f85c36130a530889a23c2e1b0985189e43a905d682ea947e170d84c29cca213e87520bad05d5a8fc2e1b0985398444911e170d84c282e8cdb466d3,0x120aaa8c8a2a1f8c4dc62763133189d0c4c8626dca8c59462f5289f0b86c261494d914543f189b8c4ec6266313a18990c4db9518b28c5ea513e170d84c29a93228a87e3137189d8c4cc627c3136189b73a316d18bd4a27c2e1b0985051645150fc626e313b18998c4f8626c3136e7462da317a944f85c361,0x140696c2caa281d8c4cc627c3136189d0c4c8626dca0c59062f5289e0b068241595d914503b18998c4f8626c313a18990c4db9418b20c5ea513c160d0482bab3228a07e3137189f0c4d862743132189b738316c18bd4a2782c1a0905455645140fc626e313e189b0c4e862643136e7062d8317a944f05834,0x139785c36130a134be170d84c284d203cbc5f0b86c261426101a947e5a3d151fc2e1b0985093406a51f968f4547f0b86c261424901a947e5a3d151fc2e1b098509d21bc50dd686fc2e1b098519d20bc505d682fc2e1b0985292444d01d21bc50dd686fc2e1b098519d20bc505d682fc2e1b0985293444901,0x862643136e5462ca317a944f85c36130a4a6c0a0a1f8c4dc62763133189d0c4c8626dca8c59462f5289f0b86c2614d49814143f189b8c4ec6266313e189b0c4db9d18b68c5ea513e170d84c2828b028287e3137189d8c4cc627c3136189b73a316d18bd4a27c2e1b09851506060f165f0b86c261e0b06824,0xe862643136e5062c8317a944f05834120acaec0a081d8c4cc627c3136189d0c4c8626dca0c59062f5289e0b0682415d59814103f189b8c4f8626c313a18990c4db9c18b60c5ea513c160d0482a2ab028207e3137189f0c4d862743132189b738316c18bd4a2782c1a0905554605050fc626e313b18998c4e,0x1e5a2f85c36130a13280d6a3f3d1e828fe170d84c2849a035a8fcf47a0a3f85c36130a12480d6a3f3d1e828fe170d84c284ed0de086ea437e170d84c28ced05e082ea417e170d84c2949222680ed0de086ea437e170d84c28ced05e082ea417e170d84c2949a224808a03cb21615040ec6266313e189b0c4,0xe8cdb466f9a99f0b86c261466ad0f30869bc3cda1f85c36130a53688c2038c37ce1ba90dd686fc2e1b098519c60be705d482eb417e170d84c2949222680e30df386ea4375a1bf0b86c261467182f9c17520bad05f85c36130a52688920228092f85c36130f058341209ebc2e1b098509a5f0b86c26142690,0xb417e170d84c28c9a038c17ce0ba905d682fc2e1b098519240785c36130a13a136d09bccd37c2e1b098519ab43cc21a6f0f3687e170d84c294c223680e84db426f334df0b86c261466650f54879a434d61f85c36130a53288d203a336d19be6a67c2e1b0985199943d521e690d3587e170d84c294d223280,0x1e170d84c284eaf85c36130a13480e2d17c2e1b0985099407168b55f0b86c261426101c60be705d482e] = true := by decide +kernel
def p2_10 : AtlasEntry := (26, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,24),(12,15),(13,25)], x2 ++ [(12,13),(12,14),(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_10 : verifyLeaf 28 19 p2_10 [0x3299694d91e34371a1d8d0cc687d0936849d424ca126dca9a1f068d834741a320d1e6532d29323c686e343b1a198d0fa126d093a8499424db95543e0d1b068e834641a3cca65a516478d0dc687634331a1f424da12750932849b72a287c1a360d1d068c8347994cb4a0c8c9c1c78f0b86c261e0b06824135,0x61a1d0d0c8686dca981f468da34751a328d1e6532d2b3238126c093a0499024f8686c343a1a190d0db95503e8d1b468ea34651a3cca65a55647024d812740932049f0d0d8687434321a1b72a207d1a368d1d468ca347994cb4a8c8f1a1b8d0ec6866343e849b424ea12650936e55d0f8346c1a3a0d19068f,0x14249015347b4a3d151fc2e1b098509d21bb90df286fc2e1b098519d20bb905f282fc2e1b0985292444d01d21bb90df286fc2e1b098519d20bb905f282fc2e1b0985293444901140656c2cae049b024e81264093e1a1b0d0e868643436e55c0fa346d1a3a8d19468f3299695d91c0936049d024c8127c343,0x371a1d8d0cc687d0936849d424ca126dcaaa1f068d834741a320d1e6532ca8b43c686e343b1a198d0fa126d093a8499424db95143e0d1b068e834641a3cca659506868e1e170d84c284e8c5b462d13e170d84c28cd203ab75f0b86c2614261015347b4a3d151fc2e1b09850934054d1ed28f4547f0b86c26,0xdcaa81f468da34751a328d1e6532caab438126c093a0499024f8686c343a1a190d0db95103e8d1b468ea34651a3cca659546878d0dc687634331a1f424da12750932849b72ae87c1a360d1d068c8347994cb2a6d0f1a1b8d0ec6866343e849b424ea12650936e54d0f8346c1a3a0d19068f32996549a1e34,0x22680e90ddc86fb437e170d84c28ce905dc82fb417e170d84c2949a224808a012b61697024d812740932049f0d0d8687434321a1b72ae07d1a368d1d468ca347994cb2aed0e049b024e81264093e1a1b0d0e868643436e54c0fa346d1a3a8d19468f32996559a1c0936049d024c8127c34361a1d0d0c8686,0xe982d4c179a2bf0b86c2614a45312404501e170d84c3c160d048272f0b86c261427462da31689f0b86c261466501d5baf85c36130a13080e9a3da51e9a8fe170d84c2849a03a68f6947a6a3f85c36130a12480e9a3da51e9a8fe170d84c284e90ddc86fb437e170d84c28ce905dc82fb417e170d84c29492,0x6a3e170d84c29c9303480f065b832ec19660cbf0f259311624530f935144f85c36130a724c0ca032a869543e011b008e8046402324d45b868db9a51e6533e170d84c2ed4649b18406942f4c16a60bcd15f85c36130a534a17a60b5305e68afc2e1b0985291484d01a50bd305a982f3457e170d84c29cd285,0x223080d285e982d4c17e170d84c28cd285e982d4c179a17f0b86c2614249113406942f4c16a60bf0b86c261466942f4c16a60bcd0bf85c36130a126889203c2e1b098509c0a36051d028c8147e1e4b26d2c4c307a183cc137d09b684df85c36130a324c0da03c396e1cbb0e59872fc3c964cc58934c3e4e2,0xe84bd425ca12e4526f85c36130a524c868c5ed28e93a944f85c36130a122c8e84bb425ea12e4526f85c36130a120c8d1c133e170d84c3c160d048272c9e33299f0b86c261e0b0682413a60f1e170d84c284a2f85c36130a13480a2f85c36130a13280e4e2513e170d84c28cd285e982d4c17e170d84c2849,0xa360d1d068c8347994cdd5a906464e099f0b86c261e0b0682413968f099f0b86c261e0b0682413a2c762cca0c59062e93a944f05834120ad2ec8e04bd025c812e4526f05834120ad2cc860c5ed20e93a944f05834120a92ac8e04bb025e812e4526f05834120a928c8a8c59462e93a944f85c36130a526c8,0xcfa346d1a3a8d19468eeb994cb52ec8cc19f468da34751a328d1dd732996a5991a833e8d1b468ea34651a3cca66ead4ab231067d1a368d1d468ca347994cdd5a94646e8cf8346c1a3a0d19068eeb994cb526c8cd19f068d834741a320d1dd732996a4991aa33e0d1b068e834641a3cca66ead48b231467c1,0x3d4e2513c160d0482a4ab0381aec0d7a06bf179bc160d0482a4a3028116408bd4e2513e170d84c2949b03a1af50d7286bf179be170d84c29493018117a2a3d4e2513e170d84c2848b03a1aed0d7a86bf179be170d84c2848303270c1c3c2e1b098782c1a0904f499f0b86c261e0b0682413a2c74b61666e0,0x95607035d81af40d7e2b3782c1a0905494605062c8317a9c4a27c2e1b0985293607435ea1ae50d7e2b37c2e1b0985292603062f4d47a9c4a27c2e1b0985091607435da1af50d7e2b37c2e1b09850906068e1c964b12c116608bd4e2513c160d0482b4bb0381af40d7206bf179bc160d0482b4b301c117a28,0x785c36130f058341209d3c2e1b098782c1a0904e9938785c36130f058341209d392c9625862cc317a9c4a2782c1a0905697607035e81ae40d7e2b3782c1a0905696603862f4d07a9c4a2782c1a09054] = true := by decide +kernel
def p2_11 : AtlasEntry := (26, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,24),(12,25),(13,14)], x2 ++ [(12,13),(12,14),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_11 : verifyLeaf 28 19 p2_11 [0x3299654d81e3c371e1d8f0cc787d0936849d424ca126dca9a1f8e8dc74763a331d1e6532ca9303c786e3c3b1e198f0fa126d093a8499424db95543f1d1b8e8ec74663a3cca659516078f0dc78763c331e1f424da12750932849b72a287e3a371d1d8e8cc747994cb2a0c0c1e1e70f0b86c261e0b06824135,0x61e1d0f0c8786dca981f0e8d874743a321d1e6532cab3038126c093a0499024f8786c3c3a1e190f0db95503e1d1b0e8e874643a3cca65955607024d812740932049f0f0d878743c321e1b72a207c3a361d1d0e8c8747994cb2a8c0f1e1b8f0ec78663c3e849b424ea12650936e55d0fc746e3a3b1d198e8f,0x14249015747a0a3d951fc2e1b098509ca1be10dda86fc2e1b098519ca0be105da82fc2e1b0985292444d01ca1be10dda86fc2e1b098519ca0be105da82fc2e1b09852934449011404872ac2e049b024e81264093e1e1b0f0e878643c36e55c0f8746c3a3a1d190e8f3299655d81c0936049d024c8127c3c3,0x1e1b8f0ec78663c3e849b424ea12650936e5550fc746e3a3b1d198e8f3299614591e3c371e1d8f0cc787d0936849d424ca126dca8a1f8e8dc74763a331d1e6532c28323278f0b86c26142757c2e1b098509a407422da11789f0b86c2614665015747a0a3d951fc2e1b09850934055d1e828f6547f0b86c26,0xc36e5540f8746c3a3a1d190e8f3299615591c0936049d024c8127c3c361e1d0f0c8786dca881f0e8d874743a321d1e6532c2a323c786e3c3b1e198f0fa126d093a8499424db95743f1d1b8e8ec74663a3cca658536478f0dc78763c331e1f424da12750932849b72a687e3a371d1d8e8cc747994cb0a4c8f,0x49113407286fa4376a1bf0b86c261467282fa4176a0bf0b86c2614a4d112404501214ab2b8126c093a0499024f8786c3c3a1e190f0db95703e1d1b0e8e874643a3cca65857647024d812740932049f0f0d878743c321e1b72a607c3a361d1d0e8c8747994cb0acc8e049b024e81264093e1e1b0f0e878643,0x32a17ba2bd705ab82fc2e1b09852914c4901140785c36130f058341209ebc2e1b098509d5f0b86c261426901d08b6845e27c2e1b09851984075d1e928f6547f0b86c261424d01d747a4a3d951fc2e1b09850924075d1e928f6547f0b86c261427286fa4376a1bf0b86c261467282fa4176a0bf0b86c2614a,0x1a36e6547994cf85c36130bb51926c6901e14b70a5d852cc297a1a492662d49ae1f271351f0b86c2614e49a19407812dc097604b3025e86924988b522b87c9a8a27c2e1b0985392686101950bdd15eb82d5c17e170d84c294ca85ee8af5c16ae0bf0b86c2614a45213406542f7457ae0b5705f85c36130a7,0xa33480c2032a17ae0b5705f85c36130a332a17ba17d705ab82fc2e1b0985092444d01950bd705ab82fc2e1b098519950bdd0beb82d5c17e170d84c2849a22480f0b86c261427868dc34761a330d1e869249b4b50c137860f4307f426da137e170d84c28c9343680caa1a550f81c6c0e3a0719038f93516e,0xc2614a4d81d097a84b9425d8bcdf0b86c2614a4980d08bd951d2713a9f0b86c261424581d097684bd425d8bcdf0b86c26142418193c667c2e1b098782c1a0904f5838785c36130a138be170d84c284d2038be170d84c284add1f422da117e170d84c28cd203280e2f85c36130a12b747d08b6845f85c3613,0x1606284f83c6c1e3a0f19078f3299bab320c0c1e333e170d84c3c160d04827ac9c333e170d84c3c160d04827c48e4589408b2045d2713a9e0b0682415a5d81c097a04b9025d8bcde0b0682415a5980c08bd941d2713a9e0b068241525581c097604bd025d8bcde0b068241525181508b2845d2713a9f0b86,0xc86cac4dc09f478da3c751e328f1dd73299665d819813e8f1b478ea3c651e3bae6532ccb3035027d1e368f1d478ca3c7994cdd5995606204fa3c6d1e3a8f19478f3299bab328c0dd09f078d83c741e320f1dd73299664d819a13e0f1b078e83c641e3bae6532cc93035427c1e360f1d078c83c7994cdd599,0x58ca2c7994cb328c0dba1d5d0f82c6c163a0b19058f3299664d81b343a9a1f058d82c7416320b1e6532cc93036a875543e0b1b058e82c64163cca65991606c50ea287c16360b1d058c82c7994cb320c0d1e3078f0b86c261e0b0682413966533e170d84c3c160d04827cd1c333e170d84c3c160d04827c48,0x5892646d50eaa87c16360b1d058c82c7994cb122c8d8a1d450f82c6c163a0b19058f3299624191a3c64f1e170d84c3c160d04827cb2c872ac4db81d5c0fa2c6d163a8b19458f3299665d81b303a981f458da2c7516328b1e6532ccb3036a075503e8b1b458ea2c65163cca65995606c40ea207d16368b1d4,0x9f3c2e1b098782c1a0904f96590a5599b703ab81f458da2c7516328b1e6532c4bb2366075303e8b1b458ea2c65163cca65896646d40eaa07d16368b1d458ca2c7994cb12ac8d881d440fa2c6d163a8b19458f3299625191b743aba1f058d82c7416320b1e6532c49b2366875343e0b1b058e82c64163cca6,0x785c36130f05834120] = true := by decide +kernel
def p2_12 : AtlasEntry := (27, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,24),(12,25),(13,26),(13,15)], x2 ++ [(12,13),(12,14),(12,15),(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_12 : verifyLeaf 28 18 p2_12 [0xe87c1a360d1d068c8347994cb2a6c0f1a1b8d0ec6866343e849b424ea12650936e54d0f8346c1a3a0d19068f3299654981e34371a1d8d0cc687d0936849d424ca126dcaaa1f068d834741a320d1e6532ca8b03c686e343b1a198d0fa126d093a8499424db95143e0d1b068e834641a3cca659506060e0e3c,0x49b024e81264093e1a1b0d0e868643436e54c0fa346d1a3a8d19468f3299655981c0936049d024c8127c34361a1d0d0c8686dcaa81f468da34751a328d1e6532caab038126c093a0499024f8686c343a1a190d0db95103e8d1b468ea34651a3cca659546078d0dc687634331a1f424da12750932849b72a,0xa68f4147b6a3f85c36130a12480a9a3d051eda8fe170d84c284ed0df086ef437e170d84c28ced05f082ef417e170d84c2949222680ed0df086ef437e170d84c28ced05f082ef417e170d84c2949a224808a02c395617024d812740932049f0d0d8687434321a1b72ae07d1a368d1d468ca347994cb2aec0e,0xe834641a3cca658526478d0dc687634331a1f424da12750932849b72aa87c1a360d1d068c8347994cb0a2c8f1a1b8d0ec6866343e849b424ea12650936e5450f8346c1a3a0d19068f3299614191938785c36130a13abe170d84c284d203a316d18b44f85c36130a33280a9a3d051eda8fe170d84c2849a02,0x32049f0d0d8687434321a1b72aa07d1a368d1d468ca347994cb0aac8e049b024e81264093e1a1b0d0e868643436e5440fa346d1a3a8d19468f3299615191e34371a1d8d0cc687d0936849d424ca126dcaba1f068d834741a320d1e6532c29b23c686e343b1a198d0fa126d093a8499424db95343e0d1b068,0x7d20bbd05f85c36130a524889a03b437d21bbd0df85c36130a33b417d20bbd05f85c36130a526889202280b0a5595c0936049d024c8127c34361a1d0d0c8686dcab81f468da34751a328d1e6532c2bb238126c093a0499024f8686c343a1a190d0db95303e8d1b468ea34651a3cca65856647024d8127409,0xbd305a982fc2e1b098539b50bcd15e982d4c17e170d84c2948a624808a03c2e1b098782c1a0904e5e170d84c284eaf85c36130a13480e8c5b462d13e170d84c28cc203a68f4947b6a3f85c36130a12680e9a3d251eda8fe170d84c2849203a68f4947b6a3f85c36130a13b437d21bbd0df85c36130a33b41,0x36031d018c80c6c9a8b70d1b736a3cca67c2e1b0985da8c9363480f0a5b852ec296614bf0d2493316a4d30f9389a8f85c36130a724d0ca03c096e04bb0259812fc34924c45a914c3e4d4513e170d84c29c9343080da85e68af4c16a60bf0b86c2614a6d42f3457a60b5305f85c36130a522909a036a179a2,0x59a3e8c5b462fc2e1b098519a406101b50bd305a982fc2e1b098519b50bcd0be982d4c17e170d84c2849222680da85e982d4c17e170d84c28cda85e685f4c16a60bf0b86c261424d11240785c36130a138146c0a3a0519028fc34924da5a8609bc307a183fa136d09bf0b86c2614649a1b406550d2a87c06,0xa8c59462e9289d4f85c36130a526c0e84bd425ca12e4566f85c36130a524c068c5eda8e9289d4f85c36130a122c0e84bb425ea12e4566f85c36130a120c0c9c133e170d84c3c160d048272c1e3c2e1b09850945f0b86c26142690145f0b86c261425668fa316d18bf0b86c261466901940517c2e1b098509,0x68e834641a3cca66eacc8b031467c1a360d1d068c8347994cdd59906060e099f0b86c261e0b0682413964f099f0b86c261e0b0682413a2c762c4a0c59062e9289d4f05834120ad2ec0e04bd025c812e4566f05834120ad2cc060c5eda0e9289d4f05834120a92ac0e04bb025e812e4566f05834120a928c0,0xb86c261e0b0682413a2c6c3e5626e0cfa346d1a3a8d19468eeb994cb32ec0cc19f468da34751a328d1dd73299665981a833e8d1b468ea34651a3cca66eaccab031067d1a368d1d468ca347994cdd5994606e8cf8346c1a3a0d19068eeb994cb326c0cd19f068d834741a320d1dd73299664981aa33e0d1b0,0x362075103e891b448ea2465123cca65994606dd0eae87c1236091d048c8247994cb326c0d9a1d4d0f8246c123a0919048f3299664981b543aaa1f048d824741232091e6532cc8b0362875143e091b048e82464123cca659906068e1838785c36130f058341209eb3299f0b86c261e0b0682413a68f099f0,0x48d824741232091e6532c493236a875543e091b048e82464123cca65891646c50ea287c1236091d048c8247994cb120c8d1c3270f0b86c261e0b0682413a796c395626dc0eae07d1236891d448ca247994cb32ec0d981d4c0fa246d123a8919448f3299665981b503aa81f448da24751232891e6532ccab,0x3c2e1b098782c1a0904e9e170d84c3c160d048274f2d852accdb81d5c0fa246d123a8919448f3299625d91b303a981f448da24751232891e6532c4b3236a075503e891b448ea2465123cca65895646c40ea207d1236891d448ca247994cb128c8dba1d5d0f8246c123a0919048f3299624d91b343a9a1f] = true := by decide +kernel
def p2_13 : AtlasEntry := (27, e2 ++ [(6,12),(6,13),(7,14),(7,15),(8,16),(8,17),(9,18),(9,19),(10,20),(10,21),(11,22),(11,23),(12,24),(12,25),(13,26)], x2 ++ [(12,13),(12,14),(12,15),(13,14),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_13 : verifyLeaf 28 16 p2_13 [0x8296414bc4a2753c160d0482bcb3038296c14bc4a2753c160d0482a4ab038296c14bc4a2753c160d0482aca302a296514bc4a2753e170d84c2949b02a296514bc4a2753e170d84c29c9303a296d14bc4a2753e170d84c2848b03a296d14bc4a2753e170d84c28c8303278c1c1e70f0b86c261e0b06824135,0x1289d4f05834120a92ac0e0a5b052f1289d4f05834120ab28c0a8a59452f1289d4f85c36130a526c0a8a59452f1289d4f85c36130a724c0e8a5b452f1289d4f85c36130a122c0e8a5b452f1289d4f85c36130a320c0c1e3270cca67c2e1b098782c1a0904f9cd66b128296414bc4a2753c160d0482b4bb02,0x60d0482aca342a296514bd4e2513e170d84c2949b42a296514bd4e2513e170d84c29c9343a296d14bd4e2513e170d84c2848b43a296d14bd4e2513e170d84c28c8343678d1c33299f0b86c261e0b0682413e7359ac4a0a59052f1289d4f05834120ad2ec0a0a59052f1289d4f05834120af2cc0e0a5b052f,0x26d0a8a59452f538944f85c36130a724d0e8a5b452f538944f85c36130a122d0e8a5b452f538944f85c36130a320d0d1e3670cca67c2e1b098782c1a0904f94d26b528296414bd4e2513c160d0482b4bb428296414bd4e2513c160d0482bcb3438296c14bd4e2513c160d0482a4ab438296c14bd4e2513c1,0x58341209f3270c4a27c2e1b098782c1a0904f9838785c36130f058341209d33299f0b86c261e0b0682413e5349ad4a0a59052f538944f05834120ad2ed0a0a59052f538944f05834120af2cd0e0a5b052f538944f05834120a92ad0e0a5b052f538944f05834120ab28d0a8a59452f538944f85c36130a5,0x1e170d84c3c160d048274f0b86c261e0b0682413a68e18944f85c36130f] = true := by decide +kernel
def a2 : List AtlasEntry := [p2_0,p2_1,p2_2,p2_3,p2_4,p2_5,p2_6,p2_7,p2_8,p2_9,p2_10,p2_11,p2_12,p2_13]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv2 : verifyCoverRoot a2 21 r2 [0xb289207185103081002ce343cc1759551349140f38d30b289207185103081001d759551349140f38d30b289207185103081000cf3438c0d30745a35128f05834120969a35128f0583412096ba2d1a894782c1a0904a4d1a894782c1a0904a5d168d44a24a68d44a24ae8b46a25121346a251210e8743219,0xc261e0b06824135785c36130f05834120989c60c2eb2aa2692281e71a61651240e30a20610200db0bacaa89a48a079c69859449038c2881840802e79a30bacaa89a48a079c69859449038c2881840802671a3c2e1b098782c1a0904c5759551349140f38d30b289207185103081003d759551349140f38d3,0xe170d84c3c160d048262cb0bacaa89a48a079c69859449038c28818408056cb0bacaa89a48a079c69859449038c2881840804e71a3c2e1b098782c1a0904d4f30785c36130f0583412098b2c2eb2aa2692281e71a61651240e30a206102011b2c2eb2aa2692281e71a61651240e30a20610200f9e68f0b86,0x34cb0bacaa89a48a079c69859449038c2881840806ed32c2eb2aa2692281e71a61651240e30a2061020199e68f0b86c261e0b068241356585d65544d24503ce34c2ca2481c61440c20402f38d1] = true := by decide +kernel
theorem ref2 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 12 e2 x2) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv2
  simp only [a2, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_0
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_1
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_2
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_3
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_4
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_5
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_6
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_7
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_8
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_9
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_10
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_11
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_12
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_13
def eC2e : List (Nat × Nat) := [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,8)]
def xC2e : List (Nat × Nat) := [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(8,9),(10,11)]
def rC2e : AtlasEntry := (12, eC2e, xC2e)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kvC2eTop : verifyCoverRoot [r0, r1] 6 rC2e [0x2ca2481c61440c20400728b1c6248143102001032c90b2871892050c4080040ca2428b2481c61440c2040032c70b289207185103081000ca1c] = true := by decide +kernel
theorem refC2e {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 12 eC2e xC2e) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kvC2eTop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ref0 ctx hn ⟨g, ginj, gadj, gnadj⟩
  · exact ref1 ctx hn ⟨g, ginj, gadj, gnadj⟩
end W3Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  · exact W3Cert.refC2e ctx hn28 h0
  · exact W3Cert.ref2 ctx hn28 h1
