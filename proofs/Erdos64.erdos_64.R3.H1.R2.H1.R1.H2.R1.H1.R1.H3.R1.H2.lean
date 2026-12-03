import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H3.R1.H2`

Closes all even cubic orders up to `N = 28` avoiding `C4, C8, C16` using 960-bit
bitmask certificate streams (378 words across 59 chunked leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,10),(5,12)]
def x0 : List (Nat × Nat) := [(4,8),(4,9),(5,8),(5,9),(5,11)]
def r0 : AtlasEntry := (13, e0, x0)
def p0_0 : AtlasEntry := (18, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,13)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 28 21 p0_0 [0x9e9e6832618db0ddb866dc36481f6c0db6079223c0b50c90636e376c19b60d9227db136d89e4a4f42c232458db0ddb166d8b64a5f6d2db697929b490db0ddb166d8b64a5f6d2db697929b496dc8e4846f138e85429adb11c948dc3a1516da4e4a66d1e0a2b6d27253368f0505b613f0b84f4e347e5f3d925,0x28acdb1f6c2fa28672ed85f450ce5034334cc9a6799334c998a54de2a67153e0a9b054f42941b61b4a0ca507c993d921f8a0dc506c21b61b4a0ca507c993d921f8a0dc506ba14a1bc50ce287b253e0a1b050f627278a19c50f64a7c14360a1ec4e5a523e3a1e5d0d45c6a3cb51f4515c6a3cb51f4505e170,0xb93d141aa86da7cda3ed85f050d6272e6d1f6c2f8286b13935312d239291e85352d339299f050464e3f0c1b860ea94654a3e4c1b260fc2e13e7250d928776c33b61f6e4f8507614d5db0ced878db346d9f6d2fa2a6923b61e36cd1b67db4be8a9a4b244692239691e855492239691e855592934949cb4cf8,0x669db39b618db0db697d15349276ce6d8636c36da5f454d2536d31b69eed8db617d143390db4f76c6db0be8a19ca2689691c948f429a1241b244c922792934949e94ce5a66a53368f0518c99324c9f338d99c7c9831cf85c27a1b41f320fb686db43e281ae86d87c943edc9b6e4f4506b21b61f250fb726d,0xc6d97a150b1247864a1cda0c6d07db436da1e4c8f82ca64c9cdb0c6d87db936dc9e484f02ba64c9cdb0c6d87db936dc9e484f02b2ccc9a664e7239f0b84f536d31b69f6c2db617921b390db4fb616db0bc90d9ca46832f1f8e0dc707cb8365c1d528ca947e1709f3b286d9439b618db0db727c283b0acb3b,0x4a9019480e94872c439221f05558505541b683d941aca0f83915d24a2f4a07484bdc81ae40e5c9792839325b32c997f543ddb1aed8f1a46727ae36d07b2835941f0722ba5299d299e5a672533e0a2b7686bb43b6d1aca2809b698db4cd4264366519328f332699939c8e7c2e13e3320c990799434ca1cdb2,0xa792c42905a912e94972c4b9225d0792ba5641e720f5907c1c8b2952878e43d4a1aca2a8a521cb10e4887c1555299e5a4f2527d2a8a880a9019480e94872c439221f055952032901d290e58872443e0a8aa4465223a531cb48e4a4751d0b12a4065203a521cb10e4887c1515488ca4474a639691c948f42c,0x6a44ba525cb12e4897a9e4aeb3906ac83d641f0722cac721aa50f5286b28a8294cf2d279293e95554a439621c910f82a2aa035286a9438da1f6e4f242761c0b535b46ada38db1f6c2ce5adb356d9c6dcf81a7d168a535b46ada38db1cb09fb6167279c294872c439221f0554520b5225d292e5897244b74c,0x4f5b47db0be0a19d348072c03ca11e908e4806c2d221cb10fb4272443e0aab48872c43ed09c910f82a2d2acac80d4a1e6d0d5287db93c909d8702d4d6d1e6d8d5b47db0b396b6cf36e6adb3e069f45a294d6d1e6d8d5b472c27ed859c9e70a521cb10e4887c1511482d48974a4b9625c912d5341e4b10a41,0x1b6c35b61cdb0c6d87db93c909d8702d4db69adb4e6da636d3ed859cb51a6a8d394698a34f81a7d168a536da6b6d39b698db4e584fdb0b393ce14a639691c948f42ba9691c948f42ba9699c94cf828206d1a6d8c36c7b6d39b698db] = true := by decide +kernel
def p0_1 : AtlasEntry := (19, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,14)], x0 ++ [(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 28 20 p0_1 [0xf4505e1709e9e7032618db0ddb866dc36481f6c0db607922340b50c90636e376c19b60d9227db136d89e4a4d42c232458db0ddb166d8b64a5f6d2db697929b490db0ddb166d8b64a5f6d2db697929b4965c8ec846f138e85429acb11d948dc3a15165a4eca66d1e0a2b2d27653368f05059613f0b84f4d38,0x949db4cf828acdb1f6c2fa3866aed85f470cd5038334cc9a6799334c998a74de3a671d3e0e9b074fc2941b61b4e0ca707c993d921f8e0dc706c21b61b4e0ca707c993d921f8e0dc706ba14e1bc70ce387b253e0e1b070fe26a78e19c70f64a7c1c360e1fc4d5e52363a1a5d0d44c6a34b51f4514c6a34b51,0x250fb726db93d1c1aa86da7cda3ed85f070de26ae6d1f6c2f8386f13539316d23b291e85356d33b299f050424e3b0c19860eb9465ca3a4c19260fc2e13e7250d928776c33b61f6e4f8707e14d5db0ced878db346d9f6d2fa3a6923b61e36cd1b67db4be8e9a4b6446b223b691e8554b223b691e8555b2935,0x83f0acb3b669db39b618db0db697d1d349276ce6d8636c36da5f474d2536d31b69eed8db617d1c3350db4f76c6db0be8e19aa270b691d948f429a1641b644cb227b2935949f94ceda66e53368f0518d9932cc9d338c99c6c9831cf85c27a1b41f320fb686db43e381ae86d87c943edc9b6e4f4706b21b61f,0x344a1cdb2c6d97a150b1247864a1cda0c6d07db436da1e4c8d82ca64c9cdb0c6d87db936dc9e484d02ba64c9cdb0c6d87db936dc9e484d02b2c4c9a264e7239f0b84f536d31b69f6c2db617921b350db4fb616db0bc90d9aa47012f1d8e0cc7074b8325c1d728cb947e1709f3b286d9439b618db0db727c3,0x1d948f42c4b9019c80f94876c43b221f05558505541b683d941aca0d82915d2ca2f4a07c84bdc81ae40edc979283b325b32c997f5c3ddb1aed8f1a466a7ae36d07b2835941b0522ba7299f299eda676533e0a2b7686bb43b6d1aca2809b698db4ce4224362519128f132689939c8e7c2e13e3120c8907894,0x97644b74ca792c43905b912f94976c4bb225d0792ba5641e720f5906c148b2952878e43d4a1aca2a8e521db10ec887c1557299eda4f6527d2a8a880b9019c80f94876c43b221f055972033901f290ed8876443e0a8ae4467223e531db48eca4751d0b12e4067203e521db10ec887c1515c88ce447ca63b69,0x1e4b10e416e44be525db12ec897a9e4aeb3906ac83d641b0522cac721aa50f5286b28a8394cf6d27b293e9555ca43b621d910f82a2aa035286a9438da1f6e4f2427e140b535b46ada38db1f6c2cd5adb356d9c6dcf80a75128a535b46ada38db1db09fb6166a79a394876c43b221f0554720b7225f292ed8,0xd39b698db4f5b47db0be0e19b3c8076c03ca11e908ec806c2f221db10fb4276443e0aabc8876c43ed09d910f82a2d2acac80d4a1e6d0d5287db93c909f8502d4d6d1e6d8d5b47db0b356b6cf36e6adb3e029d44a294d6d1e6d8d5b476c27ed859a9e68e521db10ec887c1511c82dc897ca4bb625d912d534,0x1b6c35b61cdb0c6d87db93c909f8502d4db69adb4e6da636d3ed859ab50a6a85394298a14f80a75128a536da6b6d39b698db4ed84fdb0b353cd1ca63b691d948f42bab691d948f42bab699d94cf828206d1a6d8c36c7b6] = true := by decide +kernel
def p0_2 : AtlasEntry := (20, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,13)], x0 ++ [(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 28 14 p0_2 [0x2b1d1e4a4f8d478ba34558e8f2527c6a3c5d1a0b80a6c053c2a4a46812098db0ddb466da3e4a5f6d2db69661c0a055836e368519428f64c7e0a37051b2850a6f0533829e64cf80a6c05390a4b5a47b623e3a1b1d0d65ad33db49f1a8d8d468ad699eda4f8d46c6a3416422d2117ed769c9c68c2a17c2e13d,0xc631c398e1f1a8d8d475263415c90e3a867243f241b920d751d433921f920dc906bab929c748f4486a243989aa8a8f051b828e64c6a1557014d80a7324390a4b5a46ad231d21b490ca487c99bf121b890e82741429bc14ce0a7c0536029cc90e429a78299c14f80a6c0539921c85356383c911f1d0f1706b,0xf6137c964b084a37db4b6da5ec26f92c9614993c4c9f8542fb5daa2a1a1a58652c3ab5195a8f93375923f161b8b0f8274f1d1d5a8cad47b2936351e2e8d15e3a3ab5195a8f6526c6a3c5d1a0a4c9e264fe029b014d0a9a99a3c146e0a39931a85547243d929ac94ee4a71d233929e890d4487313a7498da4,0x3920e4a262513e4a1f6d0db687b093e0b05a9264b1325e0503e974b0a48462423e4b2742a1514c463a5529aa48662433cc99a64cfb626db13dc99b5248662433cc99a64cfb626db13dc99b2a4a36251beda5b6d2] = true := by decide +kernel
def p0_3 : AtlasEntry := (20, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,14)], x0 ++ [(9,13),(9,14),(15,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 28 14 p0_3 [0x2b1d1e4a4f8d468ba34558e8f2527c6a345d1a0b81a6c0d3c2a4a47012098db0ddb466da3e4a5f6d2db69661c0a055836e37a519d28f64c7a4a35251b2874a6d2532929e64cfc4a6e253b0a4bda479623e3a1b1d0d65ed33cb49f1a8d8d468af699e5a4f8d46c6a3416422d2117ed769a9a70c2a17c2e13d,0xc631c398e1f1a8d8d475263415c90e3a867243f241b920d751d433921f920dc906bab929c748f4486a243989ca8a8f0d1b868e64c7a1557034d81a73243b0a4b5a46ad231d21b490ca487c99bf121b890e826c1469bc34ce1a7c0d36069cc90ec29a78699c34f81a6c0d39921d85356383c911f1d0d1706b,0xd6137c964b084a37db4b6da5ac26f92c9614993c4c9f8542fb5daa2a1c1a58652c3ab5195a8f93375923f161b8b0f826cf1d1d5a8cad47b2936351a2e8d15e3a3ab5195a8f6526c6a345d1a0a4c9e264fe069b034d0a9a99c3c346e1a39931e85547243d929ac94ee4a71d233929e890d448731367498da4,0x3920e4a262513e4a1f6d0db686b093e0b05a9264b1325e0503e974b0a48462423e4b2742a1514c463a5529ca48662433cc99a64cfb626db135c99b5248662433cc99a64cfb626db135c99b2a4a36251beda5b6d2] = true := by decide +kernel
def p0_4 : AtlasEntry := (20, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,18)], x0 ++ [(9,13),(9,14),(15,13),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 28 17 p0_4 [0xaf041b820d02bab929cc94f8086c043d847cc4d54544c90fc106e08340aaa64a7c0436021cc4d43a5369299494f5a66ad33e48df894dc4a7514e6b50d5a874383cb11f2e0d85c3a361d1d0e8f2d27cba34570e8d874743a3cb49f2e8d053253e021b010e6272e021b010e6272e021b010f4a6a6a43c2e13d,0xdb41ada0f2137e170b2b5847b7235b91e8542a2a2435847b7235b91bc4e3a150a93874721c310e1eca4ee28ae1d1c870c4387b293b8a0a6909929f010d808731429c9c689921f820dc10681551c10f3a469d23b929cc94d2857c0436021cc4e9926349318870e438752e361e1e1a8d053243f041b820d02b,0x7250e6906c943d081a840d75c94b9a45b252f4216a10b30ba652cce489cd44d9227db136d89d45a5c94b9a45b252f4216a10ba0b09cb8e4a1cd20d9287a1035081aeb92873247f043b821d0ab2b1a1c907b68b5b45f07d2e9666b08f6e46b723d0a8545d1908874aa5496b40f6c06b603c841f6c8db646d4,0x89b6c4fa2d4e4a5cd22d9297a10b5085ea584e587250e648fe0877043a1575c9439a41b250f4206a103595cd1ab135589e870f0d47d168a335626ab13d0e1e1a8fa2d1412ac0e2c472523ca65e1d0dc2dcd589aac4f438786a3e8b4505aa0b5505c949f6117a172a735626ab13d0e1e1a8fa2d1454d01140,0x8d878786a34151813243f041b820d02c29929f010d808731356ac4f4386ab13c351f45a28cd589e870d562786a3e8b450596235581c948f2997874370b735627a1c35589e1a8fa2d1416a82d54172527d845e85ca9cd589e870d562786a3e8b45153404501c9439a41b250f4206a103597244e6a26c913ed,0xc390e18870f0d47d168a334386a1c390e18870f0d47d168a095a472d231691c948f2997874370b734386a1c390e18870f0d47d168a0a4a4fb08bd0a86422172a734386a1c390e18870f0d47d168a2a6808a026487e0837041a05847043b929e748d3a4732534a1df010d8087313a2870f24c69263d0e1d6b,0x34386a1] = true := by decide +kernel
def p0_5 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,20),(15,19)], x0 ++ [(9,13),(9,14),(15,13),(15,14),(15,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 28 16 p0_5 [0xc1e0575e18370c1e05753253b929f030d8187b08fb89aa8a8b921f860dc30781555c94f8186c0c3b89a874a6d2532929ef4cd7a66c91bf129b894ea294dea1af50e8f07962367c1b0b8f46c7a3a3d1e5a4d9f468ae3d1b1e8e8f47969367d1a0ae4a7c0c36061dc4e5c0c36061dc4e5c0c36061e94d4d4c,0xb6c8da9b6835b41a426fc2e1656b08f6e46b723d0a854544c6b08f6e46b723789c742a15271e8e478623c3c949fc515c7a391e188f0f2527f14149317253e061b030ee3853938d17243f0c1b860f02aa3861e348d1a473253ca15dc94f8186c0c3b89d32cc6966311e1c8f0f838752e3c751a0ae487e1837,0x920228064a1f250ee907a3035181ae99297c94bba45e8c2d46166174ca598c913e489dd44fb626db13a8b499297c94bba45e8c2d461741613970c943e4a1dd20f4606a3035d3250ee48fe18770c3e15656341920f6d16b68be0fa5d2ccd611edc8d6e47a150a8ba32110e954a9ad681ed80d6c069083ed91,0xeea27db136d89f45a8c94be4a5dd22f4616a30bd4b09cb064a1dc91fc30ee187c2ae99287c943ba41e8c0d4606b2b9a35626ab13d1e1e3a8da3d1466ac4d5627a3c3c751b47a2825581c588eca4694cbc7a1f85b9ab135589e8f0f1d46d1e8a0b5416aa0bb293ec22f43e54a6ac4d5627a3c3c751b47a28a,0xa3c3e0e1d6b8f1d4682a302e487e18370c1e05857253e061b030ee26ad589e8f0d56278ea368f4519ab13d1e1aac4f1d46d1e8a0b2c46ab03b291a532f1e87e16e6ac4f4786ab13c751b47a282d505aa82eca4fb08bd0f9529ab13d1e1aac4f1d46d1e8a2a4808a019287c943ba41e8c0d4606b26489f244,0x68f0d478723c311e1e3a8da3d14668f0d478723c311e1e3a8da3d1412b48e5a462d23b291a532f1e87e16e68f0d478723c311e1e3a8da3d1415949f6117a150c8443e54a68f0d478723c311e1e3a8da3d14549011405c90fc306e183c0b08e1873253c691a348f28777253e061b030ee27451e1e598d2cc7] = true := by decide +kernel
def p0_6 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,20),(15,21),(16,13)], x0 ++ [(9,13),(9,14),(15,13),(15,14),(15,18),(15,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 28 13 p0_6 [0xebc2e1e4b2564e1e4b2564e34745a38542a084a46ca632531d698f299694cbda65f85c2d41299b299c94cfd168f359a8aeda18984fa8a6d4537098702815a6522d29163160907cae5393911bb63e851b428edb0759635d6edcfc0a6e053aed9c8535bb73f029b814ebb6721496533d299fb4cff2b94d5140,0x6e053ed85c6dcea29c5b69bb66fa486d243a6d1f6e6ce4ed8bab11c488fc2e1595588e2447e170acaad271293e8b45152347488da44794834a41f688eb106cce489b244f298694c3ed89d690d89a647488da44794834a41f688eb106cae489b244f298694c3ed89d690d85c9136489e530d2987db13ad21a,0x831f688f60c6d4e489b244f22669133ed89ec4cd85c94b64a5f6d2f6937c964ae99297db4bda4df2592baf0b870a855958d08db3db61adb0dda17e0537029f6c2e36e7514a2db4ddb37d2c36961d368fb7367276c5d588e6447e170acaac473223f0b856556939949f45a28a99a11b67b6c35b61bb42fc0a,0xadb196d8e6dc76d83e851b428e36c6dcadb996dcfc0a6e0538db9d464292ada196d0fa106d0839da1a04c2bc8a42b487c9136489e530d2987db13da61b0b9226c913ca61a530fb627b4c361785c3c964acbcae5357488da44790634] = true := by decide +kernel
def p0_7 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,20),(15,21),(16,14)], x0 ++ [(9,13),(9,14),(15,13),(15,14),(15,18),(15,19),(16,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 28 13 p0_7 [0xebc2e1e4b2564e1e4b2564d38745a38542a084a46ca632531f698f299694cb5a65f85c2d41299b299c94cfd168f359a8aeda18984fa8a6d4537098702815a6522d29163160907cae5353511bb63e8d1b468edb0759635d6edcfc1a6e0d3aed9d8535bb73f069b834ebb6761496533d299eb4cff2b94e5140,0x6e0d3ed85c6dcfa29c5b69bb66fa486d243a6d1f6e6cd4ed8bbb11c488fc2e1595d88e2447e170acaed271293e8b45152387488da44794834a41f688fb106cce489b244f298694c3ed89f690d89a647488da44794834a41f688fb106cae489b244f298694c3ed89f690d85c9136489e530d2987db13ed21a,0x831f688d60c6d4e489b244f22669133ed89ac4cd85c94b64a5f6d2d6937c964ae99297db4b5a4df2592baf0b870a855958e08db3db61adb0dda17e0d37069f6c2e36e7d14a2db4ddb37d2c36961d368fb7366a76c5dd88e6447e170acaec473223f0b856576939949f45a28a99c11b67b6c35b61bb42fc1a,0xadb196d8e6dc76d83e8d1b468e36c6dcadb996dcfc1a6e0d38db9f46c292ada196d0fa106d0839da1a04c2bc8a43b487c9136489e530d2987db135a61b0b9226c913ca61a530fb626b4c361785c3c964acbcae5397488da44790634] = true := by decide +kernel
def p0_8 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,20),(15,21),(16,17)], x0 ++ [(9,13),(9,14),(15,13),(15,14),(15,18),(15,19),(16,13),(16,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 28 19 p0_8 [0xdc4e5e0c37061ddb4ebb4771354d014a631691b698cb4c794cbda65ad32fc2e16a0b4cdb4ce5a67e8b471a8d4566d8c5c27d4536a29b0483a150b336916b48b10b44a3e572a6a688ca67ed33d699e2168947cae5497420da1075943bb619b68d65e0437021d768eeda731397810dc0875da3bb69cc4d5240,0xdb0d24d446532d2997b4cb5a65f85c2b24a65ed32d6997e170acba2d1417298c5a46da632d31a532f6996b4cbf0b85a82d336d339699fa2d1c6a35159b631709f514da8a6c120e8542ccda45ad22c42d128f95ca929221299fb4cf5a67885a251f2b9535d18368c1ddb0eb2866da3597830dc18776d3aed1,0xcd52446ed8d76c794cf4a67ad33c62c120f95ca74ddb1aed8fa346d1a39b71d258d95bb735db9f834dc1a736c3a6d9a6b76e6bb73f069b834e6d874db3493911bb635db1e533d299fb4cf18b0483e5729b376c6bb63e851b428e92c736e3656edcd76e7e0537029d36ce6d869addb9aedcfc0a6e053a6d9c,0x1456edcd76e694cfda67ad33c42d128f95ca9cdda1aed0fa306d1839b61d250d95bb635db1f830dc18736d3a6d19cb76c6bb63f061b830e6da74da3354d11bb735db9e533f699eb4cf10b44a3e572a537686bb43e841b420e928736c3656ed8d76c7e0437021d368e6da672ddb1aed8fc086e043a6d1cdb4,0xa9286871a3299694cbda65ad32fc2e1653504f29069483da41ad20d82dcea25b512f298694c3da61ad30d75d44b6a25e530d2987b4c35a61b530b8c323299694cbda65ad32fc2e1657510da88791034881ec40d62078160b73a826d413ca41a520f6906b483697512da89794c34a61ed30d6986c2bb23a2d,0x19b634db1eed8d76c66ccdb1a6d8f76c6bb633650d19b634db1eed8d76c7c98b64c59d2668cdb1a6d8f76c6bb63e4c5b262ce923466d8d36c7bb635db1e150a6ccda3a6d1f768ebb4764a7e150aaca9a3368e9b47dda3aed1f929f8542] = true := by decide +kernel
def p0_9 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,20),(15,21),(16,18)], x0 ++ [(9,13),(9,14),(15,13),(15,14),(15,18),(15,19),(16,13),(16,14),(16,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 28 13 p0_9 [0xb4d6da6ed8bf021b810e36c7db8ba09b16d86ed1be969b4b4fb6374db34d3b72e6c475223f0b85653623a911f85c2b29b49d4a4fa2d14539208da3db69adb4ddb17e0437021c6d8fb717413a2db0dda37d2536929f6c6e9b669a76e5c588ea447e170aca2c475223f0b85651693a949f45a28a6a43a2d141,0xc2e4c9b264f2987db93da61ad30d74c993ca61f6e4f6986b4c35d785c38944acac90e991b4c8e9107db23da41ad20d99c99364c9d290fb727b4c35a61b134c8e991b4c8e9107db23da41ad20d95c99364c9d290fb727b4c35a61b0b9326c993a521f6e4f6986b4c35d785c38944ac9c38944aca69046d1ed,0x6e0438db1d06626a2da1cdb0edb47d0836841c6d0fb696dcadb196d8fc086e0438db1d06626aadb196d8fa546d2a39db1d057913438d14a43e4c9b264f2987db93da61ad30d85c99364c9e530fb727b4c35a61b0bc2e1c4a2565e572a4bac86d643c881e590f6206b1036a74c8da6479483ed91ed20d6906,0xadb196d8fc086e0438db1d066274adb196d8fc08] = true := by decide +kernel
def p0_10 : AtlasEntry := (23, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,20),(15,21),(16,22),(16,19)], x0 ++ [(9,13),(9,14),(15,13),(15,14),(15,18),(15,19),(16,13),(16,14),(16,17),(16,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 28 12 p0_10 [0xada39b698db4ddb17e0c37061d6d8fb717c1360db0dda37d2d36969f6c6edb669276e5cd88ee447e170aca6c477223f0b85653693b949f45a28a72615b4736d31b69bb62fc186e0c3adb1f6e2f82741b61bb46fa4a6d253ed8ddb6cd24edcb8b11dc88fc2e1594588ee447e170aca2d277293e8b4514d4c,0x41ad20d85c99364c9a530fb727b4c35a61ae9932694c3edc9ed30d6986baf0b871289595931d3236991f220fb647b4835a41b339326c993e521f6e4f6986b4c3626991d3236991f220fb647b4835a41b2b9326c993e521f6e4f6986b4c3617264d9327ca43edc9ed30d6986baf0b87128959387128959493,0xdb1f830dc1875b63e0dc4d41b43db619b68fa306d183ada1f6d2db91b630db1f830dc1875b63e0dc4d51b630db1f4a8da5473b63a0af226871a39487c99364c9a530fb727b4c35a61b0b9326c9934a61f6e4f6986b4c361785c38944acbcae54d7590dac869103cb21ec40d6206d4e991b4c8d2907db23da,0x11b630db1f830dc1875b63e0dc4e91b630] = true := by decide +kernel
def p0_11 : AtlasEntry := (23, e0 ++ [(8,13),(8,14),(10,11),(11,15),(12,16),(12,17),(9,18),(9,19),(15,20),(15,21),(16,22)], x0 ++ [(9,13),(9,14),(15,13),(15,14),(15,18),(15,19),(16,13),(16,14),(16,17),(16,18),(16,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 28 22 p0_11 [0x76e721495b69cdb4fe0537029a15353342b28f76c7ed9bb6cd9b66fa486d243aed19d0da17e0537029cedce429ab6d39b69fc0a6e053c2a4a468b6899b44f9226c913ca61a530eb486d4b6899b44f9226c913ca61a530eb486cab6c59b62fc2e1e4b25846d8bf0b8792c96138d1d168e150a8a6a23a2d141,0x52d9297b49be4b25956da736d3f85c38542b0b0682531cb48f2256912bd895f85c2b4ddb9eb6cebb67e0537029cb6cd246da7f0b870a855d5cd04a639691e44ad2257b12bf0b8579bb73c6d9d76cfc0a6e05386d9a4adb4fe170e150ab2b1a15947bb63f6cddb66cdb37d2c36961d768ce86d0bf029b814e,0x736d3f834dc1a7854948e16d133689f244d922794c34a61f690da96d133689f244d922794c34a61f690d956d8b36c5f85c3c964b08db17e170f2592c269c3a2d1c2a1514e445690eda266d13e489b244f298694c3da61b52db166d8bf0b8792c961795ca6ab6899b44f9226c913c899a44cf6266d436c5f2,0xa48db4fe170e150abab9c094c76d23c895a44ad6257e170af376e78db3aed9f834dc1a70db3495b69fc2e1c2a15656382b28f76c7ed9bb6cd9b66fa586d2c3aed19b0da17e0d37069cedcec292b6d39b69fc1a6e0d342a6a6705651eed8fdb376d9b36cdf490da4875da3361b42fc1a6e0d39db9d85356da,0x39db1cc4e56d8736c3f810dc087a5353521d168a2a488ed21db44cda27c9136489e530d2986b4c36a5b62cdb17e170f2592c2f2b94e56d133689f244d922791334899ac4cda86d8be4a5b252d6937c964b2adb4e6da7f0b870a856160e04a63b691e44ad2256b12bf0b8569bb73d6d9d76cfc1a6e0d396d9,0xab2b242db266d93e4c9b264e9487b4c35a61b52db266d93e4c9b264e9487b4c35a61b2adb966dcbf0b871289611b72fc2e1c4a25853482b2cf76e7ed1bb68d9b46fa5a6d2d3aed9a70db17e0437021ced8e626ab6c39b61fc086e043529c9c905659eedcfda376d1b368df494da4a75db34e1b62fc086e04,0x7128961795ca92a59192c8fa646d323ca41ed20d6906d436c9f264d932794c3da61ad30d956dcb36e5f85c38944b0b0902d31c948f2257b12b5895f85c2b4ddb1eb68ebb47e0437021cb68cd46d87f0b874aa55d5d205a639291e44af6256b12bf0b8579bb63c6d1d768fc086e04386d19aadb0fe170e954,0x7e170e2512c292617967fb73768ddb46cda37d2d36969df6cd286d8bf061b830ef6c771355b61cdb0fe0c37061a94e4e4c2f2cff6e6ed1bb68d9b46fa4a6d253bed9a50db17e0c37061ded8ee272b6c39b61fc186e0c3d29a9a989a23a2d1455290edb266d93e4c9b264f2987b4c35a61b52db966dcbf0b8,0x84c1698eca46912bd895ac4afc2e15a7ed8f5b477da3f061b830e5b466a36c3f85c3a552aeae982d31d948d2257b12b5895f85c2bcfdb1e368efb47e0c37061c368cd56d87f0b874aa55959316d9336c9f264d9327ca43da61ad30da96d9336c9f264d9327ca43da61ad30d956dcb36e5f85c38944b08db9,0xf6d3bb69edb4e6da7c2a1545eda376d1db68cdb4764a3c0a05a9e12b7095d84acc257990b4c85dc94ce55503541d168a2b94876d9336c9f264d932694c3da61ad30da96dcb36e5f85c38944b0bcae54d52c8c9647d3236991a520f6906b4836a1b64f9326c9934a61ed30d6986cab6e59b72fc2e1c4a2585,0x66cf085b842ec216610bca05a502ce4d687b69ddb4f6da736d3e150aa2f6d1bb68edb466da3b251e0502d4f095b84aec256612bcc85a642ee4a66aaa81ca07689db44cda27c913c841a420f6106dcf6c5bb62edb166d8be4b25a4dc8ff6d3bb69edb4e6da7c2a15a9e11b708dd846cc237990b4c859c9ad0,0xedb966dcbc4a25a4cc8ff6c3bb61edb0e6d87d2a95a9e11b708dd846cc237b90b5c85a6a4d0f8bc6e271517c20de10770833841d928e348772436a7410da08750432821c648ee4a7313555412503b44eda266d13e489e420d2106b0836e7b62ddb176d8b36c5f2592d2f68bbb45eda2e6d17e48be642d321,0x4ed93b6c99b64f93269083d841ac20db9edcb76e5db72cdb978944b4bdb2eed97b6cb9b65f932fb90b5c85a53c216e10bb0859842f6816b40b4d49a1f178dc4e2a2f8c1bc60ee3067183b251dc90e3486d4e861b430ea18650c3b929c648ee26aaa826a076c9db64cdb27c993c841ec20d6106dcf6e5bb72,0x2d2817b40b5a05e25697687842dc217940b4a05ed02d6817895e59a1f178dc4e2aab921f84adc257612b3095ec90f7216b90b4a4d517243f095b84aec256612bd921ee42d72169c92a2e4a7e12b7095d84acc257990b4c85ec94cd8e545c94fc256e12bb095984af3216990bd9299d1aa8aa83e2f1b89c54,0x7c5e37138ab3e2f1b89c5592547b69ddb4f6da736d3e150aac72a3db4eeda7b6d39b69f0a85563551f178dc4e2a2c845a422f6116b08b6a5842cc217940b4a05ed02d6817896661a1e10b7085e50] = true := by decide +kernel
def p0_12 : AtlasEntry := (18, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,13)], x0 ++ [(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 28 21 p0_12 [0x9c9e6832e1b2c0c4986ccc32661e588f32069903c0b50cb06cb131331b320c99079693cc89a644f42c232c5b2d2c4c86cc8b2645e5a6f3296994b4932d2c4c86cc8b2645e5a6f3296994b496d88e4a46d128e8542b2db498a5a251e0b0515b7239211e8535b6139219f8505b6139219f84f4e347e7b2d925,0xac4e5c923f0a1e642d62726a6258472423d0a6a58672433f09e8c987e1a370d1d520ca907c9a364d1f05828ce4e1b270ecc866643f141e664ec29ab3219990f12668933e0a9e652d246643c499a24cf82a7994b4964c8d26472c23d0aa926472c23d0aab242692139619f85059323e0a1e642ce5c143cc85,0xce4c862643e0a9a652d2526531329ecc8f8286990b390994f6647c1434c859ca0689611c908f429a1251b264c932792134909e90ce5867e1420928d93264993c909a484f48672c33cca7f84f42483e6c1f140f328699435d0990f9387a283ccc9a664d642643e4e1e8a0f33269993550994f9247e143cc85,0x997394a98a54fa2a6d153d0a53972726431321ecb0f8506c2836172e4e4c862643d961f0a0d8506ba94a18a50f65a7d14368a1ec4e42943d969f450da287b1394a453c160a2a26832e1f8e8dc747cba365d1d520ca907c160a33b386d9c393218990fc5069993b0acb3266993393218990f82a6994b49264,0xcd4266366419320f32269913948a782c1463330c998799034c81c932c4997a150b1248865a1c920c49079723cca1a650f82ca65c9c990c4c879613ccc9a664f02ba65c9c990c4c879613ccc9a664f02b2cc89a644e5229e0b051526531329e586f3216990b390994f2c37990b4c859ca4686699934cf32e6,0x1d0b12a5065283a421cb90e4c87c15154c8ca64748639611c908f42c4a94194a0e90872e439321f05558505541a48392418920f83915d2482f92074a4bdd81aec0e589796839225b32cb97d543d991acc8f1a46728ae3490724831241f0722ba5219d219e58672433f0a0b6486b243a651aca07893298994,0xcb49f32167289c290872e439321f0554528b5325d212e5c97264b74ca792c42945a992e90972e4b9325d0792bab241e920f5b07c1c8b2924871243c921aca0a8a421cb90e4c87c1555219e584f2427d2a8a878a94194a0e90872e439321f055952832941d210e5c872643e0a8aa6465323a431cb08e48475,0xca270a421cb90e4c87c15114a2d4c97484b9725c992d5341e4b10a516a64ba425cb92e4c97a9e4aeb49076483d6c1f0722cac9218490e2486b2828290cf2c279213e955548439721c990f82a2a9e3248692438921e584f332761c0b535246a9238991e642ce5a9335499c4ccfa1a7d168a535246a9238991,0x8f42ba9611c908f42ba9619c90cfc27a0491a4c8c2647a65393298994f5247e143cc859d34a072d03d211e708e4a06c2d321cb90f24272643e0aab4c872e43c909c990f82a2d2acac788921e490c24879613ccc9d8702d4d491e4c8d5247990b396a4cf2666a933e869f45a294d491e4c8d52472d27cc859,0x1a6435321c990c4c879613ccc9d8702d4d329a994e4ca62653cc859cb51a6a8d394698a34fa1a7d168a534ca6a65393298994e5a4f990b3944e148639611c90] = true := by decide +kernel
def p0_13 : AtlasEntry := (19, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,14)], x0 ++ [(10,11),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 28 20 p0_13 [0x5c1c3cc859a9e7032e1b2c0c4986ccc32661e588f3206990340b50cb06cb131331b320c99079693cc89a644d42c232c5b2d2c4c86cc8b2645e5a6f3296994b4932d2c4c86cc8b2645e5a6f3296994b496588eca46d128e8542b2cb498a5a251e0b05159723b211e85359613b219f85059613b219f84f4d38,0x7e1c3cc85bc4d5c923f0e1e642de26a7262d8476423d0a6ad8676433f09e8498761a330d1d720cb90749a324d1f05828ce4e1b270ecc866643f1c1e664fc29ab3219990f12668933e0e9e652d246643c499a24cf83a7994b496cc8d66476c23d0aa966476c23d0aab6426b213b619f85059323e0e1e642cd,0x994b49264ce4c862643e0e9a652d2526531329ecc8f8386990b350994f6647c1c34c859aa070b611d908f429a1651b664cb327b2135909f90ced867e1420b28db3265993d909ac84fc8676c33cca7f84f42483e6c1f1c0f328699435d0990f9387a383ccc9a664d642643e4e1e8e0f33269993550994f924,0x934cf32e6997394e98a74fa3a6d1d3f0a53972726431321ecb0f8706c3836172e4e4c862643d961f0e0d8706ba94e18a70f65a7d1c368e1fc4d429c3d969f470da387f1354a453c160a2a27012e1d8e8cc7474ba325d1d720cb907c160a33b386d9c393218990fc7069993f0acb3266993393218990f83a6,0x893298994ce4226362419120f12268913948a782c1463130c898789034481c932c4997a150b1248865a1c920c49079723cca1a650d82ca65c9c990c4c879613ccc9a664d02ba65c9c990c4c879613ccc9a664d02b2c489a244e5229e0b051526531329e586f3216990b350994f2c37990b4c859aa4706699,0xb08ec84751d0b12e5067283e421db90ecc87c1515cc8ce647c863b611d908f42c4b9419ca0f90876e43b321f05558505541a48392418920d82915d2c82f9207ca4bdd81aec0ed8979683b225b32cb97d5c3d991acc8f1a466a8ae3490724831241b0522ba7219f219ed8676433f0a0b6486b243a651aca07,0x6a9238991db49f32166a89a390876e43b321f0554728b7325f212edc97664b74ca792c43945b992f90976e4bb325d0792bab241e920f5b06c148b2924871243c921aca0a8e421db90ecc87c1557219ed84f6427d2a8a878b9419ca0f90876e43b321f055972833941f210edc876643e0a8ae6467323e431d,0x6d27cc859aa268e421db90ecc87c1511ca2dcc97c84bb725d992d5341e4b10e516e64be425db92ecc97a9e4aeb49076483d6c1b0522cac9218490e2486b2828390cf6c27b213e9555c843b721d990f82a2a9e3248692438921e584f3327e140b535246a9238991e642cd5a9335499c4ccfa0a75128a53524,0x63b611d908f42bab611d908f42bab619d90cfc27a0491a4c8c2647a65393298994f5247e1c3cc859b3ca076d03d211e708eca06c2f321db90f24276643e0aabcc876e43c909d990f82a2d2acac788921e490c24879613ccc9f8502d4d491e4c8d5247990b356a4cf2666a933e829d44a294d491e4c8d5247,0x1a6435321c990c4c879613ccc9f8502d4d329a994e4ca62653cc859ab50a6a85394298a14fa0a75128a534ca6a65393298994eda4f990b3544d1c8] = true := by decide +kernel
def p0_14 : AtlasEntry := (20, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,13)], x0 ++ [(10,11),(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 28 14 p0_14 [0x2b1c1e484f8d078b834158e0f2427c683c5c19eba0a6d053c2a4a46813098990d99464ca3e5a5e652d329661c0a0558266368519428f34c7c0a36051b2850a6e0533029e65cfa0a6d05390a4b5847b723e381b1c0d65ac33db09f1a0d8d0682d619ed84f8d06c6833d6522d2917ad569c9c68c2a1782c145,0x8631e398f1f1a0d8d0752433d5cb0e3c8672c3d241a920d751e433961e920d4906bab969c748f4486a243989aa8a8e051b028e65c6a1557414da0a732c390a4b5a46ad231521b490ca487cb9be121b090e82741429b814cc0a7d0536829ccb0e429a70299814fa0a6d0539961c853563c3c991f1c0f1786b,0xf6937c964b084837994b4ca5ed26f92c9614913c489f8542eb55aa2a1a1a58652c3ab9195c8f97375963e161b0b0f8274f1c1d5a0cad07b2136341e2e0d05e383ab4195a0f6426c683c5c19ea489e244fe829b414d0a9a99a38146c0a39971a85545243d969acb4ee5a71d233969e890d4487313a7490da4,0x3960e48262413e5a1e650d3287b493e0b05a9244b1225e0503a954b0a4a462523e4b2742a1514c463a5529aa4c662633c899a44cf32269913d899b524c662633c899a44cf32269913d899b2a4836241bcca5a652] = true := by decide +kernel
def p0_15 : AtlasEntry := (20, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,14)], x0 ++ [(10,11),(9,13),(9,14),(17,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 28 14 p0_15 [0x2b1c1e484f8d068b834158e0f2427c68345c19eba1a6d0d3c2a4a47013098990d99464ca3e5a5e652d329661c0a055826636a519528f34c7a4a35251b2854a6d2532929e65cf84a6c253b0a4bd8479723e381b1c0d65ec33cb09f1a0d8d0682f619e584f8d06c6833d6522d2917ad569a9a70c2a1782c145,0x8631e398f1f1a0d8d0752433d5cb0e3c8672c3d241a920d751e433961e920d4906bab969c748f4486a243989ca8a8e0d1b068e65c7a1557434da1a732c3b0a4b5a46ad231521b490ca487cb9be121b090e826c1469b834cc1a7d0d36869ccb0ec29a70699834fa1a6d0d39961d853563c3c991f1c0d1786b,0xd6937c964b084837994b4ca5ad26f92c9614913c489f8542eb55aa2a1c1a58652c3ab9195c8f97375963e161b0b0f826cf1c1d5a0cad07b2136341a2e0d05e383ab4195a0f6426c68345c19ea489e244fe869b434d0a9a99c38346c1a39971e85545243d969acb4ee5a71d233969e890d448731367490da4,0x3960e48262413e5a1e650d3286b493e0b05a9244b1225e0503a954b0a4a462523e4b2742a1514c463a5529ca4c662633c899a44cf322699135899b524c662633c899a44cf322699135899b2a4836241bcca5a652] = true := by decide +kernel
def p0_16 : AtlasEntry := (20, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,18)], x0 ++ [(10,11),(9,13),(9,14),(17,13),(17,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 28 17 p0_16 [0xae041b020d02bab969ccb4fa086d043da47cc4d54544cb0f8106c08340aaa65a7d0436821cc4d42a5369299494f5a66ad33e58df094d84a7514e6b40d5a0743c3cb91f2f0d85c38361c1d0e0f2c27cb834170e0d87074383cb09f2e0cf532d3e821b410e6272e821b410e6272e821b410f4a6a6a4382c145,0xdb01ad80f2937a150b2b5a47b6235b11e8542a2a2435a47b6235b11b44a3a150a93870721e310f1ec84ee282e1c1c878c43c7b213b89ea6909969f410da08731429c9c689961f020d810681551810f3a469d23b969ccb4d2057d0436821cc4e9924349218878e43c752c361f1e1a0cf532c3e041b020d02b,0x72d0e6906cb43d081a840d75cb4b9a45b2d2f4216a10b30ba652cce589ce44d962799134c89d45a5cb4b9a45b2d2f4216a10ba0b09cb8e5a1cd20d9687a1035081aeb968732c7e043b021d0ab2b1a1cb07b60b5b05f0752a9666b48f6c46b623d0a8545d1908874aa5496b00f6e06b703ca41e4c8d2646d4,0x89a644fa2d4e5a5cd22d9697a10b5085ea584e5872d0e658fc0876043a1575cb439a41b2d0f4206a103595cd1ab9355c9e878f0d07d168a135726ab93d0f1e1a0fa2d13d2ad0e2e472423c865e1c0dc2dcd5c9aae4f43c78683e8b44f5ab0b5585c909f6917a172a735726ab93d0f1e1a0fa2d1414cf103c,0xd87c786833d518132c3e041b020d02c29969f410da08731356ae4f43c6ab93c341f45a284d5c9e878d57278683e8b44f5972355a1c908f2197870370b735727a1e355c9e1a0fa2d13d6ac2d56172427da45e85ca9cd5c9e878d57278683e8b450533c40f1cb439a41b2d0f4206a1035972c4e7226cb13cc,0xe390f18878f0d07d168a1343c6a1e390f18878f0d07d1689e958472c231611c908f2197870370b7343c6a1e390f18878f0d07d1689ea484fb48bd0a86422172a7343c6a1e390f18878f0d07d168a0a67881e26587c0836041a05846043b969e748d3a4732d3481df410da087313a2878f24869243d0f1d6b,0x343c6a1] = true := by decide +kernel
def p0_17 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,20),(17,19)], x0 ++ [(10,11),(9,13),(9,14),(17,13),(17,14),(17,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 28 16 p0_17 [0xc1e0575c18360c1e057532d3b969f430da187b48fb89aa8a8b961f060d830781555cb4fa186d0c3b89a854a6d2532929ef4cd7a66cb1be129b094ea294de81af40e8f87972367e1b0b8f06c783a3c1e584d9f0682e3c1b1e0e8f07961367c19eae5a7d0c36861dc4e5d0c36861dc4e5d0c36861e94d4d4c,0xa4c8da9b6035b01a526f42a1656b48f6c46b623d0a854544c6b48f6c46b6236894742a15271e0e47c623e3c909fc505c78391f188f8f2427f13d493172d3e861b430ee3853938d172c3e0c1b060f02aa3061e348d1a4732d3c815dcb4fa186d0c3b89d32c86964311f1c8f8f83c752c3c7419eae587c1836,0x91e207865a1f2d0ee907a3035181ae99697cb4bba45e8c2d46166174ca598cb13e589de44f32269913a8b499697cb4bba45e8c2d461741613970cb43e5a1dd20f4606a3035d32d0ee58fc18760c3e15656341960f6c16b60be0ea552ccd691ed88d6c47a150a8ba32110e954a9ad601edc0d6e069483c991,0xef22799134c89f45a8cb4be5a5dd22f4616a30bd4b09cb065a1dcb1f830ec187c2ae99687cb43ba41e8c0d4606b2b9a35726ab93d1f1e3a0da3d1426ae4d5727a3e3c741b47a27a55a1c5c8ec84690cbc781f85b9ab9355c9e8f8f1d06d1e89eb5616ab0bb213ed22f43e54a6ae4d5727a3e3c741b47a282,0xa3e3e0f1d6b0f1d067aa302e587c18360c1e058572d3e861b430ee26ad5c9e8f8d57278e8368f4509ab93d1f1aae4f1d06d1e89eb2e46ab43b211a432f1e07e16e6ae4f47c6ab93c741b47a27ad585aac2ec84fb48bd0f9529ab93d1f1aae4f1d06d1e8a0a47881e19687cb43ba41e8c0d4606b26589f2c4,0x68f8d47c723e311f1e3a0da3d14268f8d47c723e311f1e3a0da3d13d2b08e58462c23b211a432f1e07e16e68f8d47c723e311f1e3a0da3d13d5909f6917a150c8443e54a68f8d47c723e311f1e3a0da3d14148f103c5cb0f8306c183c0b08c18732d3c691a348f207772d3e861b430ee27451f1e590d2c87] = true := by decide +kernel
def p0_18 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,20),(17,21),(15,13)], x0 ++ [(10,11),(9,13),(9,14),(17,13),(17,14),(17,18),(17,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 28 13 p0_18 [0xebc2e1e4b2564e1e4b2564e34745a385429e84846c8632431d618f219690cbd865f85c2d41219b219c90cfd168f359a82e9218904fa0a6d0537098702815a6422d21163160907cae5393901b263e851b428e990712635d6cccfe0a6f053ac99c8535b333f829bc14eb26721496433d219fb0cff2b94d503c,0x6f053cc85c4ccea29c5329b266fa486d243a491e666ce4cc8bab91c4c8fc2e15955c8e2647e170acaac271213e8b45052347488da44790834841e488eb906cce589b2c4f218690c3cc89d610d89a647488da44790834841e488eb906cae589b2c4f218690c3cc89d610d85cb136589e430d21879913ac21a,0xa31e488f68c6d4e589b2c4f32669933cc89ee4cd85cb4b65a5e652f6137c964ae99697994bd84df2592baf0b870a855958d08933d321a990d9217f0537829e642e2667514a2994d9337d2c36961d248f3336726645d5c8e6647e170acaae473323f0b856556139909f45a28299a11267a6435321b242fe0a,0xa9319498e4cc74c83e851b428e24c6dca99994ccfe0a6f0538999d464292a9219490fa106d0839921a04c2bc8242b087cb136589e430d21879913d861b0b9626cb13c861a430f3227b0c361785c3c964acbcae5357488da44794634] = true := by decide +kernel
def p0_19 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,20),(17,21),(15,14)], x0 ++ [(10,11),(9,13),(9,14),(17,13),(17,14),(17,18),(17,19),(15,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 28 13 p0_19 [0xebc2e1e4b2564e1e4b2564d38745a385429e84846c8632431f618f219690cb5865f85c2d41219b219c90cfd168f359a82e9218904fa0a6d0537098702815a6422d21163160907cae5353501b263e8d1b468e990712635d6cccfe1a6f0d3ac99d8535b333f869bc34eb26761496433d219eb0cff2b94e503c,0x6f0d3cc85c4ccfa29c5329b266fa486d243a491e666cd4cc8bbb91c4c8fc2e1595dc8e2647e170acaec271213e8b45052387488da44790834841e488fb906cce589b2c4f218690c3cc89f610d89a647488da44790834841e488fb906cae589b2c4f218690c3cc89f610d85cb136589e430d21879913ec21a,0xa31e488d68c6d4e589b2c4f32669933cc89ae4cd85cb4b65a5e652d6137c964ae99697994b584df2592baf0b870a855958e08933d321a990d9217f0d37869e642e2667d14a2994d9337d2c36961d248f33366a6645ddc8e6647e170acaee473323f0b856576139909f45a28299c11267a6435321b242fe1a,0xa9319498e4cc74c83e8d1b468e24c6dca99994ccfe1a6f0d38999f46c292a9219490fa106d0839921a04c2bc8243b087cb136589e430d218799135861b0b9626cb13c861a430f3226b0c361785c3c964acbcae5397488da44794634] = true := by decide +kernel
def p0_20 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,20),(17,21),(15,16)], x0 ++ [(10,11),(9,13),(9,14),(17,13),(17,14),(17,18),(17,19),(15,13),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 28 19 p0_20 [0xdc4e5f0c37861d994eb24771354cf148631611b618cb0c790cbd865ac32fc2e16a0b0cdb0ce5867e8b471a8d416498c5827d0536829b0483a150b336116b08b10b44a3e572a6a680c867ec33d619e2168947cae5497420da1075243b3219328d65f0437821d648ecca731397c10de0875923b329cc4d523c,0x990d24d406432d2197b0cb5865f85c2b24865ec32d6197e170acba2d13d7218c5846d8632c31a432f6196b0cbf0b85a82c336c339619fa2d1c6a350592631609f414da0a6c120e8542ccd845ac22c42d128f95ca929201219fb0cf5867885a251f2b9535d18368c1d990ea4864ca3597c30de1876653ac91,0xcd52406cc8d664790cf4867ac33c62c120f95ca74d931ac98fa346d1a39331dc98d95b3335999fc34de1a72643a499a6b6666b333f869bc34e4c874933493901b3235991e433d219fb0cf18b0483e5729b364c6b263e851b428ee4c72663656cccd6667f0537829d24ce4c869ad999acccfe0a6f053a499c,0x1416cccd666690cfd867ac33c42d128f95ca9cd921ac90fa306d1839321dc90d95b3235991fc30de1872653a4919cb6646b323f861bc30e4ca74923354d01b3335999e433f619eb0cf10b44a3e572a536486b243e841b420ee4872643656cc8d6647f0437821d248e4ca672d991acc8fe086f043a491c994,0xa9286871a3219690cbd865ac32fc2e1653404f21069083d841ac20d82dce825b412f218690c3d861ac30d75d04b6825e430d2187b0c35861b530b8c323219690cbd865ac32fc2e1657410da08799034c81ee40d72078160b73a026d013c841a420f6106b083697412da09790c34861ec30d6186c2bb23a2d,0x193234991ecc8d66466cc991a4c8f6646b3233650d193234991ecc8d6647cb8b65c59d2668c991a4c8f6646b323e5c5b2e2ce923464c8d2647b3235991e150a6cc923a491f648eb24765a7e150aaca9a3248e9247d923ac91f969f8542] = true := by decide +kernel
def p0_21 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,20),(17,21),(15,18)], x0 ++ [(10,11),(9,13),(9,14),(17,13),(17,14),(17,18),(17,19),(15,13),(15,14),(15,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 28 13 p0_21 [0x94d4ca6c98bf821bc10e2647998ba09b14c86c91be969b4b4f323749334d3332e6e475323f0b85653723a991f85c2b29b09d484fa2d14139208923d329a994d9317f0437821c4c8f3317413a2990d9237d2536929e646e92669a6665c5c8ea647e170aca2e475323f0b85651613a909f45a2826a43a2d13d,0xc2e5c9b2e4f21879993d861ac30d74cb93c861e664f6186b0c35d785c38944acac90e991b4c8e99079323d841ac20d99cb9365c9d210f3327b0c35861b134c8e991b4c8e99079323d841ac20d95cb9365c9d210f3327b0c35861b0b9726cb93a421e664f6186b0c35d785c38944ac9c38944aca6904491e9,0x6f0438991d06626a2921c990e9947d0836841c490f3296dca99194c8fe086f0438991d06626aa9319498fa546d2a39931d057903438d14843e5c9b2e4f21879993d861ac30d85cb9365c9e430f3327b0c35861b0bc2e1c4a2565e572a4bcc86e643cc81e790f7206b9036a74c8da6479083c991ec20d6106,0xa99194c8fe086f0438991d066274a99194c8fe08] = true := by decide +kernel
def p0_22 : AtlasEntry := (23, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,20),(17,21),(15,22),(15,19)], x0 ++ [(10,11),(9,13),(9,14),(17,13),(17,14),(17,18),(17,19),(15,13),(15,14),(15,16),(15,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 28 12 p0_22 [0xa92393298994d9317f0c37861d4c8f3317c1360990d9237d2d36969e646ed266926665cdc8ee647e170aca6e477323f0b85653613b909f45a2827261524726531329b262fe186f0c3a991e662f82741321b246fa4a6d253cc8dda4cd24cccb8b91dcc8fc2e15945c8ee647e170aca2c277213e8b4504d4c,0x41ac20d85cb9365c9a430f3327b0c35861ae9972690c3ccc9ec30d6186baf0b871289595931d3236991f320f2647b0835841b339726cb93e421e664f6186b0c3626991d3236991f320f2647b0835841b2b9726cb93e421e664f6186b0c36172e4d9727c843ccc9ec30d6186baf0b87128959387128959493,0x991fc30de1875323e0dc4d41243d3219328fa306d183a921e652db913230991fc30de1875323e0dc4d512630931f4a8da5473263a0af206871a39087cb9365c9a430f3327b0c35861b0b9726cb934861e664f6186b0c361785c38944acbcae54d7990dcc869903cf21ee40d7206d4e991b4c8d21079323d8,0x113230991fc30de1875323e0dc4e913230] = true := by decide +kernel
def p0_23 : AtlasEntry := (23, e0 ++ [(8,13),(8,14),(11,15),(10,12),(11,16),(12,17),(9,18),(9,19),(17,20),(17,21),(15,22)], x0 ++ [(10,11),(9,13),(9,14),(17,13),(17,14),(17,18),(17,19),(15,13),(15,14),(15,16),(15,18),(15,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 28 22 p0_23 [0x666721495329c994ff0537829a15353342b38f6647c99ba4cd9266fa486d243ac919d09217f0537829cccce429aa6539329fe0a6f053c2a4a468a4899244f9626cb13c861a430eb086d4a4899244f9626cb13c861a430eb086caa6459322fc2e1e4b25844c8bf0b8792c96138d1d168e150a826a03a2d13d,0xd2d9697b09be4b25954ca72653f85c38542b0b0682431cb08f3256992bdc95f85c2b4d999ea4ceb267f0537829ca4cd244ca7f0b870a855d5cd048639611e64ad3257b92bf0b8579b333c499d64cfe0a6f0538499a4a994fe170e150ab2b1a159c7b323e4cdd266c9337d2c36961d648ce8490bf829bc14e,0x72653fc34de1a7854948e149132489f2c4d962790c34861f610da949132489f2c4d962790c34861f610d954c8b2645f85c3c964b089917e170f2592c269c3a2d1c2a1504e405610e92264913e589b2c4f218690c3d861b5299164c8bf0b8792c961795ca6aa4899244f9626cb13cc99a64cf7266d42645f2,0xa48994fe170e150abab9c090c76c23cc95a64ad7257e170af366678933ac99fc34de1a70933495329fc2e1c2a15656382b38f6647c99ba4cd9266fa586d2c3ac919b09217f0d37869ccccec292a6539329fe1a6f0d342a6a6705671ecc8f9337499b24cdf490da4875923361242fe1a6f0d39999d85354ca,0x39991cc4e54c872643fc10de087a5353521d168a0a480ec21d244c9227cb136589e430d2186b0c36a5322c9917e170f2592c2f2b94e549132489f2c4d962799334c99ae4cda84c8be5a5b2d2d6137c964b2a994e4ca7f0b870a856160e04863b611e64ad3256b92bf0b8569b333d499d64cfe1a6f0d39499,0xab2b24293264993e5c9b2e4e9087b0c35861b5293264993e5c9b2e4e9087b0c35861b2a99964ccbf0b871289611332fc2e1c4a25853482b3cf6667c91ba48d9246fa5a6d2d3ac99a709317f0437821ccc8e626aa6439321fe086f043529c9c905679ecccf9237491b248df494da4a759334e1262fe086f04,0x7128961795ca92a79193c8fa646d323c841ec20d6106d424c9f2e4d972790c3d861ac30d954ccb2665f85c38944b0b0902c31c908f3257b92b5c95f85c2b4d991ea48eb247f0437821ca48cd44c87f0b874aa55d5d2058639211e64af7256b92bf0b8579b323c491d648fe086f04384919aa990fe170e954,0x7e170e2512c2926179e7f333648dd246c9237d2d36969de4cd28498bf861bc30ee64771355321c990ff0c37861a94e4e4c2f3cfe666c91ba48d9246fa4a6d253bc99a509317f0c37861dcc8ee272a6439321fe186f0c3d29a9a989a03a2d1415210e93264993e5c9b2e4f2187b0c35861b5299964ccbf0b8,0x84c1618ec846992bdc95ae4afc2e15a7cc8f52477923f861bc30e52466a2643f85c3a552aeae982c31d908d3257b92b5c95f85c2bcf991e248ef247f0c37861c248cd54c87f0b874aa5595931499324c9f2e4d9727c843d861ac30da9499324c9f2e4d9727c843d861ac30d954ccb2665f85c38944b08999,0xe653b329e994e4ca7c2a1545cca36651d328c994765a3c0a05a9eb2b7595dacacd657910b4885dcb4ce55503541d168a0b9087499324c9f2e4d972690c3d861ac30da94ccb2665f85c38944b0bcae54d53c8c9e47d3236991a420f6106b0836a1264f9726cb934861ec30d6186caa6659332fc2e1c4a2585,0x66cf585bac2ed6166b0bc805a402ce4d687329d994f4ca72653e150aa2e651b328e99464ca3b2d1e0502d4f595bacaed6566b2bc885a442ee5a66aaa81ca06489d244c9227cb13ca41a520f6906dce645b322e99164c8be4b25a4d88fe653b329e994e4ca7c2a15a9eb1b758ddac6cd637910b48859c9ad0,0xe99964ccbc4a25a4c88fe643b321e990e4c87d2a95a9eb1b758ddac6cd637b10b5885a6a4d0e8b46a251517420da10750832841d968e348772c36a7410da08750432821d748ee5a7313555412503244e92264913e589e520d2906b4836e7322d99174c8b2645f2592d2e48bb245e922e4917e58be442d221,0x4c993a4c99264f97269483da41ad20db9cccb6665d332c99978944b4b932ec997a4cb9265f972fb10b5885a53d616eb0bb5859ac2f6016b00b4d49a1d168d44a2a2e8c1b460ea3065183b2d1dcb0e3486d4e861b430ea18650c3b969d748ee26aaa826a064c9d264c9327cb93ca41ed20d6906dce665b332,0x2d2017b00b5805e25697687ac2dd617900b4805ec02d6017895e59a1d168d44a2aab961facadd6576b2b3595ecb0f6216b10b4a4d5172c3f595bacaed6566b2bd961ec42d62169c92a2e5a7eb2b7595dacacd657910b4885ecb4cd8e545cb4fd656eb2bb5959acaf2216910bd9699d1aa8aa83a2d1a89454,0x745a35128ab3a2d1a8945592547329d994f4ca72653e150aac72a3994ecca7a6539329f0a85563551d168d44a2a2ca45a522f6916b48b6a5ac2cd617900b4805ec02d6017896661a1eb0b7585e40] = true := by decide +kernel
def p0_24 : AtlasEntry := (18, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,12),(9,13)], x0 ++ [(10,11),(10,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 28 14 p0_24 [0xa6a225a57252b28d84f5cfe367f18d50dd4866a43ea51b528f4867cf83420e48d52862943b8a19c50ff2c74143d89c952862943b8a19c50ff2c74143d89cb4887cb03cac1e6c0d65a523e5a1e530f3686aad291f2d0f29879b43516168f2907ada328a29a789615c90aca341454b4ae4a57613d3e6b2d925,0xcb17b94be8a4bcb16e48b72c5ee52fa292f265f972dc996e5cbdc859c9c689615c90aea251a0a2b9b06cd831aa1ba90cd487d4a3d219b528f0b06841cb1aa50c5287614330a1fe48ea287b1392a50c5287614330a1fe48ea287b1396990f97079503cdc1acb4847cb03ca41e6c0d55a423e581e520f36069,0xcb07b913a894742d4f245f962dc916e58bdca5d84c292f241f960dc906e583dc89d44a2d4f245f962dc916e58bdca5a4a470f251f968dc946e5a3dcc9e0575e5a37251b968f7327815d7932fcb96e4cb72e5ee42ce5e4a3f2d1b928dcb47b99328f85c2bcf241f960dc906e583dc89f0585e48bf2c5b922d,0x1e483f2c1b920d] = true := by decide +kernel
def p0_25 : AtlasEntry := (19, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,12),(9,18),(9,14)], x0 ++ [(10,11),(10,12),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 28 13 p0_25 [0x720d36069a7222da57652b28d84f54fe327f18dd0ddc866e43ee51b728fc866cf83420e48d538629c3b8e19c70ff2c741c3f89a9538629c3b8e19c70ff2c741c3f89abc886cb03cec1a6c0d65e52365a1e730d3686aaf291b2d0f39869b43512168f3906ada328a29c78b615d90aca341455b4aeca57613d,0xf2c5b922dcb17b94ba8a4bcb16e48b72c5ee52ea292f265f972dc996e5cbdc859a9a70b615d90aea251a0a2a9b064d831ba1bb90cdc87dca3f219b728d0b06841cb1aa70c538761c330e1fe48ea387f1352a70c538761c330e1fe48ea387f1357990d97079d034dc1acbc846cb03ce41a6c0d55e4236581e,0xf2c1b920dcb07b913a894542d4f245f962dc916e58bdca5c844292f241f960dc906e583dc89d44a2d4f245f962dc916e58bdca5a4a468f251f968dc946e5a3dcc9a0575e5a37251b968f7326815d7932fcb96e4cb72e5ee42cd5e4a3f2d1b928dcb47b99328d84c2bcf241f960dc906e583dc89d0585e48b,0x1e483] = true := by decide +kernel
def p0_26 : AtlasEntry := (20, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,12),(9,18),(9,19),(15,13)], x0 ++ [(10,11),(10,12),(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 28 12 p0_26 [0x6e66c053a029ce5ce42946dd1cdc8e933749237121d890ce8d484b42f3316998bc505cf02d7316c2ccc5a662f14173c0b5cc5b0a598790c34861e2c0f6186b0c35955712d03ccc1a660f14073c035cc1aea598790c34861e2c0f6186b0c3594b98f8f86c7c3c5a1bc5552c33e3c1b1e0dc311416150b613d,0xc7e5837051d828e24c6a16e5b90e37661bb33721b014e80a7397390a4ad4871ba30dd19a90e933749237121d890ce8d484b98f8f86c7c3c5a1bc55461a3a8d19468cc2c74363e551b2a8f0b07616321b1a3237661bb3a799d54cd80a64f339cb9d6ecd24e544b40f33069983c501cf00d7306baedd9b6ece,0x8a418520cdc] = true := by decide +kernel
def p0_27 : AtlasEntry := (20, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,12),(9,18),(9,19),(15,14)], x0 ++ [(10,11),(10,12),(9,13),(9,14),(15,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 28 12 p0_27 [0x6e66c0d3a069ce5cec2946dd1cdc8e933749237121d890cd8e485b42f3316998bcd05ee62e7816c2ccc5a662f3417b98b9e05b0ad98790c34861e6c0f6186b0c35955716d03ccc1a660f3407b9839e01aead98790c34861e6c0f6186b0c3595b98f8f86c7c3cda1bc5556c33e3c1b1e0dc311416150b613d,0xc7e58370d1d868e24c7a16e5b90e37661bb33721b034e81a73973b0a4ad4871ba30dd19a90e933749237121d890cd8e485b98f8f86c7c3cda1bc55461a3a8d19468cc6c74163e551b2a8f1b064163b1b1a3237661bb3a799d54cdc0a64f33add9ce5cd24d545b40f33069983cd01ee60e7806baedd9b6ece,0x8a418520cdc] = true := by decide +kernel
def p0_28 : AtlasEntry := (20, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,12),(9,18),(9,19),(15,18)], x0 ++ [(10,11),(10,12),(9,13),(9,14),(15,13),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 28 12 p0_28 [0x6e4739636021d010e626cedd1b6e8e6e4739636021d010e62853638d1250b9e05a662f1c17b98b5cc5b0a7816998bc705ee62d7316c29e61e430d21878903d861ac30d6555c4940e78069983c701ee60d7306ba9e61e430d21878903d861ac30d652663c4a1e1f0d0f86f155490cf0f06878388b8505613d,0xb94e72c6c043a021cc4d56e538dd186e8cdca739636021d010e62853a5b94e37461ba33729ce58d8087404398a14d4e344998f128787c343e1bc55441a3a8d19468cc3c743e3b0f190f8f09078aa34551a3237461ba3a791d548e72c75ba3602193c8cd53544940e78069983c701ee60d7306baedd1b6e8e,0x5b94e37461ba33729ce58d80874043989d2dca71ba30dd19] = true := by decide +kernel
def p0_29 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,12),(9,18),(9,19),(15,20),(15,19)], x0 ++ [(10,11),(10,12),(9,13),(9,14),(15,13),(15,14),(15,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 28 11 p0_29 [0xdba39b91de58d818740c3b89b3b746dba39b91de58d818740c3b8e14d8e345942f33177c0bcf05ee62d7316c2ccc5df02f3c17b98b5cc5b0af98790c34861e640f6186b0c35955716503ccc1df00f3c07b9835cc1aeaf98790c34861e640f6186b0c3595998f32878fc347e1fc5556433c7c1a3e0ea2e141,0x37466e53bcb1b030e818771355b94e37461ba33729de58d818740c3b8e14e96e538dd186e8cdca779636061d030ee3853538d16663cca1e3f0d1f87f1551168eab4655a331f19078e83c763e3c641e2a8d15468c8dd186e8ebe475523add1de58dc0865f233549516503ccc1df00f3c07b9835cc1aebb746,0x16e538dd186e8cdca779636061d030ee274b729c6e8c] = true := by decide +kernel
def p0_30 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,12),(9,18),(9,19),(15,20)], x0 ++ [(10,11),(10,12),(9,13),(9,14),(15,13),(15,14),(15,18),(15,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 28 23 p0_30 [0x25cec0a66053a829a6b2967793344b9d814cc0a75053495243c921f910b4885ee43cd56446522d2917c964e24e430e370c19860fee67ac33ef61b7b0f03068183427920d12c750a32851d028d85b933b0299814ea0a7214d6e4cec0a66053a829c85255128e150b414534e1948b4a45f259389393511613d,0x6d21d244c922790a34851e8595d8536c29f962dcb17b94be4b25855128e150b41453860cc307bb339619d2ccf9d86cec3c0c1a060d0994b3c4b9de4cec0a66053a829a6b29678973bc99d814cc0a75053495243c921f911b488dee43cd57443860cc3079b33a599cb0cf8d86c6c3c0c1a060d0994b3bc99a,0xc307d733f619f6b0db587818340c1a13c9068963a8d19468e8346c2dc99d4d4ca6a74353b0a6b7267535329a9d0d4ec292a89470a85a0a29c68ca45a522f92c9c49a9c88bc999e4cf12e68973b0299814ea0a7214a1928f2667c4e36271f490da487818340c1a11a90ed21b690e92264913c851a428f42ca,0xd030684ca59e25cef267515328a9d054d3594b3c4b9de4cea2a65153a0a9a4a921e490fc88da446f721e72ba21c3066183c599d6cced867c2c36161e060d030684ca59de4cd12e750532829d014d3594b3bc99a25cea0a65053a029a4a921e490fc885a442f721e72b2232916948be4b27126a1871b860c,0x19f128d8947a18350c1c65055128d05152445e4ccf267897344b9d834cc1a750d3b0a50c9479333a2719138fa486d243c0c1a060d08e485690cb48749132489e428d2147a1651690e92264913c851a428f42caac299614fcb16e58bdca5f2592c2a89470a85a0a29c3066183d599db0ceb667cac36561e06,0x87392398a14d8e34490cf8946c4a3d0c1a860e32829b998dccf7267f733ee99b74cf7336b99b4e49013cc3e381b1c0f218690c3c1c1a0e0d853ccbe385b1c2f219690cbc1c5a0e2d992663e241b120f219f83034181b85750604f30f8e06c703c861a430f07068383614998f8906c483c181a0c0dc2ba92,0x81e430d21878b8345c1b0af997cf0b6785e432d21978b8b45c5b32ccc7cc836641a433f16068b03f0aea0c0be61f3c0d9e0790c34861e2e0d1706c2b331f320d99078b034581f85756433e651b328f4b06a583aca0a688a8946828ad021cdc8c6e46a043b0219810e724731366810e6e4637235021d810cc,0x7715338a9d954ccaa7a1497929dc94fe5a772d3e150a82f253b929fcb4ee5a7cccda666ce503438d15128d0515a0c39b918dc8d418760c33061de48ee26cd061cdc8c6e46a0c3b0619830ef24771c29b1c68b219f328d9947a58352c1d650537331b99fe4cfee67dd336e99ee66d7336949a02f987cf0367,0x43829d914cc8a7373390a6ae0a67053b2299914f0a9291a3c94ee4a7f2d3b969f0a854140d1e4837241f960dcb07b943e0b05a9e4837241f960dcb07b943e0b0595e4a37251f968dcb47b94bc0a0584e4a3f2d1b968f72978140b0bc94ee4a7f2d3b969f0a85357728fc946e4a3f2d1b968cc38140b136e6,0x85e0502c2a5c592e2e9316498bdcc59cbc90ee487f2c3b961cd52344908c48472c23b14198a0f8a06c50368a92482e2417ee53f929dc94fe5a7c2a1548e507720fc906e483f2c1b960e6ec6a1657920dc907e58372c1cdd8d42cab8299c14ec8a664539b99c8525b723eecddc4cce26765333299d6e8d827,0x3a0b8a46c5233541414347920dc907e58372c1ee84d8341d0b7296164b0ba4859242f7216a168d44a292f251b928fcb46e5a3dc85e0502c2a5c592e2e9316498bdcc59cbc90ee487f2c3b961cd53347920dc907e58372c1ee84d8341d0b7296164b0ba4859242f7216a168d44a29af251b928fcb46e5a3dc,0x90b3970b0d8587c7e363f1ed29d05c52362919aa0a8a9a0dd16dc8bf245b922f7297b4a35a51f2592cc9731f0a0d85071663e0c9b064c42c26e53f929dc94fe5a7c2a1545c2c36161c5ccf87c6c3e3412aa4f2e475a53a58592c2f9586cac3dccdab38a46c5239b91e642d321672e161b0b0f87c6c3e3da5,0x583dca1ec44f82c1657928dc947e5a372d1e050389613928fcb46e5a3c0a0712c23558d06e8b6e45f922dc917b94bda51ad28f92c9664b98f8506c2838b31f164d8b26a1613729fc94ee4a772d3e150aaae161b0b0e2e67c7e363f1a0955279723ad29d2c2c9617cac36561ee66d49c5236291cdc8f32169,0x6e583dca1f0582d4f253b929fcb4ee5a7dca1e150acac9a1c907e58372c1ee50f6227c160b51c907e58372c1ee50f6227c160b2ae68f251b928fcb46e5a3c0a0585e4837241f960dcb07b943d865f0582ccb729db4d50607928dc947e5a372d1e0502c2357920fcb06e583dca1ec44f82c16a7920fcb06e,0x3c946e4a3f2d1b968f02816e1abc94ee4a7f2d3b969f72878542b53c906e483f2c1b960f7287c160b2b468f241b920fcb] = true := by decide +kernel
def p0_31 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,13),(9,20),(13,14)], x0 ++ [(10,11),(10,12),(11,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 28 11 p0_31 [0xa434901d0575094304a1d6d0f6c27e170d84f9094304a1d6d0f6c279217f0b86c27c71e32c17920b4b05d292d241749616482d2c174a4b4905d25859623c911a588e94c69223c0acaab8cb01e480d2c074a434901d05759623c911a588e94c69223c0acb2d2792934b49a4a4f42aacb4de4a6d2d36929b51,0x16d83894184a0cdb07b7239211e8542dcb6d1c6d0c36866da3db09f85c3613d5b68e36861b4336d1e06aec947e170b2508e3c65a4f252696934949e855554a32a51d484fc5c7cae37171b2b8f03516a5532ca997e2c3e561b8b0d958671b89ca0a8cb01e480d2c074] = true := by decide +kernel
def p0_32 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,13),(9,20),(13,15)], x0 ++ [(10,11),(10,12),(11,12),(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_32 : verifyLeaf 28 7 p0_32 [0x64cb1e09b904cc826e1ab64d5e47c3c970b262284694194a0d93879243f141e484dc5076283b0aa9c306c983e1a1d488f2987934350ae9c346c9a3c0d1e520f5347c160a69c346c9a3c0d1e520f5347c160a291267c15360a9d054e2486a2c929f050d8287414339] = true := by decide +kernel
def p0_33 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,13),(9,20),(13,16)], x0 ++ [(10,11),(10,12),(11,12),(13,14),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_33 : verifyLeaf 28 10 p0_33 [0x3e0b076274ab00256625332521f054faaa6c1536aa9e85a2a2e4a18f20c4906e583e5a1e59af3cd6966b4f35ad1ca00959894cc9487c153eaa9b054daaa7a168a8b4c87a903cb41e4a0d2d069283616908f5287e2c3e561b8b0d9586baf141f2a0dc506ca83c0aa99be1e4b859282e0a1f550d8286d54339,0xea81b540f4c879683c941a5a0d2506c4e0a1f550d8286d54] = true := by decide +kernel
def p0_34 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,13),(9,20),(13,17)], x0 ++ [(10,11),(10,12),(11,12),(13,14),(13,15),(13,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_34 : verifyLeaf 28 7 p0_34 [0x64e31a0dbb06cd836e18364c1e060f5307e1e4b859284694194a0d928792c3cb09f0a0e8506c283b0aa9c386c9c3e181d4c8f2907930350ae9c306c983c0c1e528f5307e170a49c306c983c0c1e528f5307e1709e912e7d153a8a9b454e2586a2c969f450ea286d14339] = true := by decide +kernel
def p0_35 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,13),(9,20),(13,18)], x0 ++ [(10,11),(10,12),(11,12),(13,14),(13,15),(13,16),(13,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_35 : verifyLeaf 28 7 p0_35 [0x65cb1e19b90ccc866e3ab65d5ec7c3c970b266284694194a0db387b243f141b8a0ec5069213b0aa9c706cb83e3a1e530ea4479743d0ae9c746cba3c1d1e520f5747c160a69c746cba3c1d1e520f5747c160a293267c15360a9d054e6486a2d929f050d8287414339] = true := by decide +kernel
def p0_36 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,13),(9,20)], x0 ++ [(10,11),(10,12),(11,12),(13,14),(13,15),(13,16),(13,17),(13,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_36 : verifyLeaf 28 25 p0_36 [0xab2c37921b4b0da486ce54341978c6876ec3b361db8e0d97078383d5c1f8792e164a11a50652836ca1ecb0f85069613a141b0a0ec2aa71e1b2f0f8e075323ca41e5c0f42ba71c1b2e0f070794a3d5c1f85c29271c1b2e0f070794a3d5c1f85c27a4cb9f454ea2a6d1539961a8b65a7d143a8a1b450ce5334,0x67a82a32d0792834b41d210d2507415d7490da48752439909f85c3613e7490da48752439613cc84fc2e1b09f2478cb45e4a2d2d17484b4945d2585928b4b45d212d2517496165c8f26469723a431a4c8f82b2aae32d0792834b41d210d2507415d65c8f26469723a431a4c8f82b2cb09e484d2c269213c0a,0x4da9a6d15139006aa651c490c24864ca39909f85c3614a5328e248612432651cc84fc2e1b09ea9947124309219328e584f3213f0b86c294a651c490c24864ca39613cc84fc2e1b09ea478cb09e484d2c269213c0aaa270613832641d140fad06d683a641ccc8da9124309219328f8507d6c36b61d328e642,0x186d4c33951004b43d211a908f8a07cd8366c1a4c8e4846dca94194a0f62c6b163c141f270d9387613d54a0ca507b16358b1e0a0f9386c9c3c909d8528e3c7298d94c7e1a3e4d1b868d9346c1d0ac994c7e1a3e4d1b868d9346c1d0acbc357c9ab70d5b26adc2c955726adc356c9ab70b2555c0d3ea69b03,0x29ea8aa03c3c970b250568333419f870f9386e1c364e1f0722c4a94194a0ea5874b93a141d528f9286c943d1419f2ec032a1b290f2947e183e4c1b860d930751c0ac9948794a3f0c1f260dc306c983a8e0564d833f0e1f270dc386c9c3e0e4585e183e4c1b860d9306c9553168be1e4b859282e061f530d8,0x34531e5a8d35d293a949f1a8f14c68a63cb51a2aab8a991f1b0f9506ca83cb61aeaa427c683e521b290f2d067a5d298a6cdd34669a3c929e248fa6c7c94369b1b250ce8320b72a19950ea427c683e521b290f2d0692a911f1a0f15868ac3cb41ae99ac7c6a3c531a298f2d469a66b1f1a8f14c68a63cb51a,0xb14358a1f850dc2867292418920f2c469623e0e45b9a4a3d921ac90d482797134b89aaa870a909f1a0f9486ca43cb41a48df475d232e91fa48f7247dda36ed19d2b4c65a6366b1f1a8f2d468aaa42478a991f1b0f9506ca83cb61ae9e16670b31265f248f49c7d9a3e4a1b668d928674e949d4a4f8d478a6,0x69623e0e45b99243a921a904f2e2793134b89aaa870a993d210f8d8fca876543e5b1d9593c4454ea2a7e153e4a9b854da2a488a1d450fc287c94370a19ca49079623cf11a588f83916e4490ea486a413cb89e4c4d2e26aaa1c2a64f4843e363f2a1d950f96c76160f1e4a3d8a9ac54fc2a6e15368a93c967,0x908f23a150b2b4c96a64b4909b2693e170a4b6196b0cbf0d5b86ad92aa71e3c3c970b25055323e361f2a0d950796c36a6e94d74a7e923da71f768f9286dda33a55a15323e361f2a0d950796c3695484f8d07ca436521e5a0cf59153a8a9f854f92a6e15368a9322875143f0a1f250dc286721241e588f3c4,0x2c9555928f968714a365a1b8592aaac99d922f9767148b65d9b45455923b265f2e8e2996cba33958f065439265ec94f6166b0b3d491f850dc28674ca41f164fe146f0a3cac9e8565a51b528dcb09e484fe170a4b9acdd2a955553c48f0648b64a5b13cf61a6b0d3e069b034c92972968a934a26a5139611c,0x47c964e8542c29611c908f92c9d0a85852c27f0b84f5a4275213a5c9d264f2c279213b374aa55e5928ea487cb439a51b2d0dc2c9555490f968734a365a1b8592aab245d64cf9767348b65d9b454564cbac91f2e8e6996cba3395cf1a4275213a5c9d264f2c279213f374aa55a5490ec947cb438a51b2d0dc,0x619242f8186c0c3949cb61c6b0e3f0c1b860d32e1556912d4897e170d252543c5212e58472423e4b2742a16e5212e58472423e4b2742a16e65b12c279213f85c292d921ac90e49477243e7a1b3d0d597486c90d648772439251f3d0d9e86acb24364a6b253d859ac2cf7247e14370a19d2a90a425cb08e48,0x63c3450ca286c4e3d859ac2cf1247e14370a19d12c269213d325a992da251f0b84f92383830d9187c56362b1f068f234651e0b0534e0c36461f158d8ac7c1a3c8d194782c145213cf6146b0a3f0a9b854e1266a2d859ac2cf1247e14370a19caa784991a908f4826a4139611c908f23a150b119217b0c358,0x2e58472423d0a8599a40b5205e27c2e184a4aac0f0b84f49a4324c9d264ea487cb439a51b2d0ec3816a2694c9217490ba929f2d8e6996cb63395286e5837241bf0b852573c785c27a4521d264e24864993e1a1c528d868761c0b5114a7490b89299242f86c714cb61b19ca94172c0b9205f85c292f0b84f5,0x23d0a858548439721c990f82c16a5210e584f2427e0b074ad4934350b6a85ba605cb02e781651f0b85291685211e58472423e2b1742a16565812c239211e8542c2a421cb90e4c87c160f2712c96a4b08e484745d0a85857605210e5c872643e0b07938964b5258472423a2e8542c2b3019c16a423d285a94,0x12c239211e8542ccc529a294e921729235265f168e14a6c5a33a599194a34a51e906d483799f0b863294ab22584724] = true := by decide +kernel
def p0_37 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,14),(14,13)], x0 ++ [(10,11),(10,12),(11,12),(9,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_37 : verifyLeaf 28 11 p0_37 [0xa434901d0575d9436ca1d650f2c27e170d84f9d9436ca1d650f2c279217f0b86c27c69e32c17920b4b05d292d241749616482d2c174a4b4905d25859623c911a588e94c6922340acaab8cb01e480d2c074a434901d05759623c911a588e94c6922340acb2d2792934b49a4a4d42aacb4de4a6d2d36929b51,0x165838b4185a0ccb079723b211e8542dcb2d1c650c328665a3cb09f85c3613d5968e3286194332d1a06aed947e170b2508d3c65a4f252696934949a855554a32a51d484fc4c7ca637131b298d03516a5532ca997e243e521b890d948631989aa0a8cb01e480d2c074] = true := by decide +kernel
def p0_38 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,14),(14,15)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(14,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_38 : verifyLeaf 28 7 p0_38 [0x24cb1e09b904cc82661ab24d5e47c3c970b26228469c194e0d93879243f1c1e484dc7076383f0aa8c306498361a1dc88f3986934350ae8c34649a340d1e720d5347c160a68c34649a340d1e720d5347c160a291267c1d360e9d074e2486a2c929f070d838741c335] = true := by decide +kernel
def p0_39 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,14),(14,16)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(14,13),(14,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_39 : verifyLeaf 28 10 p0_39 [0x3a0907e26cab00256625332521f074faba6c1d36ae9f84a2a2eca18d20c5906ed83eda1e59af3cd6966b4f35ad1aa00959894cc9487c1d3eae9b074daba7e128a8b4c87a903cb41e4a0d2d069283616908f5287e3c3e5e1b8f0d9786baf1c1f2e0dc706cb8340aa89be1e4b859282e0e1f570d8386d5c335,0xea81b540f4c879683c941a5a0d2506c4e0e1f570d8386d5c] = true := by decide +kernel
def p0_40 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,14),(14,17)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(14,13),(14,15),(14,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_40 : verifyLeaf 28 7 p0_40 [0x24e31a0dbb06cd836618324c1a060d5307e1e4b85928469c194e0d928792c3cb09f0e0e8706c383f0aa8c38649c36181dcc8f3906930350ae8c306498340c1e728d5307e170a48c306498340c1e728d5307e1709e912e7d1d3a8e9b474e2586a2c969f470ea386d1c335] = true := by decide +kernel
def p0_41 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,14),(14,18)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(14,13),(14,15),(14,16),(14,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_41 : verifyLeaf 28 7 p0_41 [0x25cb1e19b90ccc86663ab25d5ec7c3c970b26628469c194e0db387b243f1c1b8e0ec7069213f0aa8c7064b8363a1e730ee4469743d0ae8c7464ba341d1e720d5747c160a68c7464ba341d1e720d5747c160a293267c1d360e9d074e6486a2d929f070d838741c335] = true := by decide +kernel
def p0_42 : AtlasEntry := (21, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,14)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(14,13),(14,15),(14,16),(14,17),(14,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_42 : verifyLeaf 28 25 p0_42 [0xab2c37921b4b0da486cd54380978c6876ec3b361d98e0c9706838355c1f8792e164a11a70653836ca1ecb0f87069613a1c1b0e0fc2aa31e192f0d8e077323ce41a5c0f42ba31c192e0d07079ca355c1f85c29231c192e0d07079ca355c1f85c27a4cb9f474ea3a6d1d39961a8b65a7d1c3a8e1b470cd5338,0x67a82a32d0792834b41d210d2507415d7590dac8756438909f85c3613e7590dac875643b613c484fc2e1b09f2478cb45e4a2d2d17484b4945d2585928b4b45d212d2517496165c8f26469723a431a4c8d82b2aae32d0792834b41d210d2507415d65c8f26469723a431a4c8d82b2cb09e484d2c26921340a,0x4da8a65151350072a251c590c2c8644a38909f85c3614a5128e2c8616432251c484fc2e1b09ea894716430b219128ed84f1213f0b86c294a251c590c2c8644a3b613c484fc2e1b09ea478cb09e484d2c26921340aaa2f0617832241d140fa506d283a241c4c8da916430b219128d8507d2c36961d128e242,0x86d4433551005b43f211b908d8a07c58362c1acc8ec846dca94194a0fe2c6f1634141f2f0d9787613d54a0ca507f16378b1a0a0f9786cbc3d909d8528d3c7298d94c7e0a3e451b828d91464150ac994c7e0a3e451b828d91464150acbc157c8ab7055b22acc24955722adc156c8ab3092555c053ea29b01,0x29ea8aa03c3c970b250528331419f830f9186e0c36461b0522c4a94194a0ead875b93e141d728f9686cb4351419f2ec032a1b290f2947e083e441b820d91075140ac9948794a3f041f220dc106c883a8a05645833f061f230dc186c8c360a4585e083e441b820d910649551178be1e4b859282e021f510d8,0x34731a5a8d35f293b949b1a8f1cc68e634b51a2aab8b991b1b0f9d06ce834b61aeae426c683e721b390d2d067a5d298a7cdd34669a3c929e248fa6c7c9c369b1b270cd8320b73a199d0ee426c683e721b390d2d0692b911b1a0f1d868ec34b41ae99ec6c6a3c731a398d2d469a67b1b1a8f1cc68e634b51a,0xb1c358e1f870dc3866a92418920f2c46962360a45b9a4a3d921ac90d482797134b89aaa868b909b1a0f9c86ce434b41a48df475d232e91fa48f7247dda36ed19b2bcc65e6367b1b1a8d2d468aaa42478b991b1b0f9d06ce834b61ae9e1e670f31265f248f49c7d9a3e4e1b668d93866cf949dca4d8d478e6,0x6962360a45b99243a921a904f2e2793134b89aaa868b993f210d8d8fce876743a5b1d9593c4474ea3a7e1d3e4e9b874ca2a488e1d470fc387c9c370e19aa49079623cf11a588d82916e4490ea486a413cb89e4c4d2e26aaa1a2e64fc8436363f3a1d9d0e96c76160f1e4e3d8e9ac74fc3a6e1d328a93c9e7,0x908f23a150b2b4c96a64b5909b2693e170a4b6096b04bf055b82ac92aa69e3c3c970b250573236361f3a0d9d0696c36a6e94d74a7e923da71f768f9386dda33655a173236361f3a0d9d0696c3695c84d8d07ce436721a5a0cf591d3a8e9f874f93a6e1d328a93238751c3f0e1f270dc3866a1241e588f3c4,0x249555928f968714a365a198492aaac99d922f9767148b65d9945455923b265f2e8e2996cba33558f065c39265ec94f61e6b0f3d491f870dc3866cce41b164fe146f0a34ac9e8565a51b528ddb09ec84fe170a4b9acdd2a955553c48f0648b64a5b13cf60a6b053e029b014c92972928a934a26a513b611d,0x47c964e8542c2b611d908f92c9d0a85856c27f0b84f5e4277213adc9d664f6c27b213b374aa55e5928ea487cb439a51b2d0cc249555490f968734a365a198492aab245d64cf9767348b65d99454564cbac91f2e8e6996cba3355cf1e4277213adc9d664f6c27b213f374aa55a5490ec947cb438a51b2d0cc,0x219242f8086c043949ab60c6b063f041b820d3261556912d4897e170d252543c7212ed8476423e4b2742a16e7212ed8476423e4b2742a16e65b16c27b213f85c292d921ac90e49477243e7a1b3d0d597486c90d648772439251f3d0d9e86acb24364a6b253d879ac3cf7247e1c370e19b2a90e425db08ec8,0x63c3470ca386c4e3d879ac3cf1247e1c370e19b16c26b213d325a992da251f0b84f92341830c9187c76363b1b068d234651e0b053460c32461f1d8d8ec6c1a348d194782c145213cf61c6b0e3f0e9b874e1266a2d879ac3cf1247e1c370e19aaa785991b908f4826a413b611d908f23a150b119217b04358,0x2ed8476423d0a8599a40b5205e27c2e184a4aac0f0b84f49a4324c9d264ea487cb439a51b2d0fc2816a2694c9217490ba929f2d8e6996cb63357286ed837641bf0b852573c785c27a4521d264e24864993e1a1c528d8687e140b5114a7490b89299242f86c714cb61b19ab94176c0bb205f85c292f0b84f5,0x23d0a8585c843b721d990f82c16a7210ed84f6427e0b074ad4934350b6a85be605db02ef81651f0b85291687211ed8476423e2b1742a16565816c23b211e8542c2e421db90ecc87c160f2712c96a5b08ec84745d0a85857607210edc876643e0b07938964b52d8476423a2e8542c2b3019c16e423d285a94,0x16c23b211e8542ccc529a294e921729235265f168e14a6c5a33659919ca34e51e906d483799f0b863294ab22d84764] = true := by decide +kernel
def p0_43 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,13)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_43 : verifyLeaf 28 22 p0_43 [0xf2136909be9b1b4d8f1272e1a9b0d4f9046c823d84dac9e6810b1b2d8c96c7b693c151a0a8f2dc696e3d8a7042c6cb6325b1eda4f054682a3cb71a5b8f628ad611edc8f8a06c503eb41b5a0d85b613c141a0a0fad86d6c3d8a4b6c2782834141f5b0dad87b13d6150bc9c4b25127271a30a85f0f25c2c941,0x2d26d06320af3b166d8b372a1f2b0f05068283e2d1b168cf4c963c969e526d293793234991f24e592d3ca4da526f26469323e49cb8606c303ec19b60cf6936b289a3b466da33e191b0c8fe08756837821a4a4cc2bce859b42cdcac7cae3c151a0a8f0b068583453248f24a7909b484df4d8da6c789396494,0x24e5b2d3ca4da526f2e469723649cb8e06c703ec39b61cf6936b299a3b466da33e391b1c8fe18792937861d5a0cc2bce859b42cdcac7cae3c151a0a8f0b068583453648f64a7909b484df5d8daec689396c94f2136909bebb1b5d8d1272e3a9b1d4f90c6c863d84daca468ec19b60cf8706c383ab41f418d,0xcf9a983d421e580f240696034901ca60da5a903d211f820f9106e0836441ca40d95a513f051f228dc146c8a3d0b0b80a7d4536029b514e42aae029f514d80a6d453c2a8a868ec19b60cf8f06c783cb49f438ead06d0e320af3b166d8b372a1f2b0f05068283e2d1b168cf4d963d969e526d293797234b91b,0x1a2b8e628a7ac2c680aa18aa0cab466283f141ec84d0507d6436b21e2a0cf9a983d421e580f240696034901ca60da5a903d211f820f9106e0836441ca40d95a513f051f228dc146c8a3d0b0b80a7d4536029b514e42a2e029f514d80a6d45342aaaa680aa18aa0cab46e283b141e484f0507d2436921e2a0,0xd9666a68c42c782a34151c4a8d15c72163450929fe246f123c2a162ab272e25847c5036281f2a0d9506bac141a0a0f9586cac3989e860d6e1a330d1e51ad28d7d9a3b529b668c82893a0e08dc36661b3ecd9f514db366d453a499a8b8a86c543c561a2b0f43c6bac151a0a8f15c68ae398a6b054682a3c57,0xd9587314a39812e43e2c1b160f8a06c5039a05b2b078d0b1c858c42c782a34151cc539a16390b18858f054682a398a2b42c7216310b1cb49f054682a398a7342c7216310b1cb49f054682a398a2a6889613e0a0d0507cac36561cc52523c4b08f8a06c503e541b2a0d744b4b1245c686cda37248be4b27b2,0x89649d1cc89721f160d8b07c5036281cd02d852e4be2c5b162f8a16c50b9a01ea5a92c27e283b141f950eca879417b2a4c09721f160d8b07c5036281cd02d8593c4b90f8b06c583e281b140e6816cc9725f162d8b17c50b6285cd00e52d49322584fc5076283f2a1d950ec24941f4a0f489782834141f2b0,0x32168ab1a6279713c989a5c4d26278140aeb2e2793134b89a4c4f02815d658af3c56962b4f15f2592b27280d52c23e281b140f9506ca836a2858f254692a3e1b1e0a8d054712a3d0b1a31cd09611f140d8a07ca836541b4b05068283e561b2b0e627a9613f141d8a0fca876543b335246a923e2c7b163f93,0x251272a6859342f2e2793134b89a4c4f02815e54e1e0a3e451b828d914741d0b095386d24318b1e928e62c782834141f270d938752433e4694fc267c9337099b24cc6331394690f2c379e1b4b0da786d02bab303c147c8a37051b228e83a1617014fa8a6c0536a29d4642a26945f014fa8a6c0536a29e854,0x13118f2712c9449d270663833cb0de486d2c36921bc0a05796384c463c9c4b] = true := by decide +kernel
def p0_44 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,14)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_44 : verifyLeaf 28 22 p0_44 [0xf2136909be9b1b4d8f126ae1a9b0d4f9046c823584dac9e7011b1b258c92c79693c151a0a8f25c692e3d8a7046c6c96324b1e5a4f054682a3c971a4b8f628af611e5c8f8a06c503e941b4a0d859613c141a0a0fa586d2c3d8a4b2c2782834141f4b0da587b13d6150bc9c4b25126a69c30a85f0f25c2c941,0x2d26d06320af2b16658b373a1f3b0f05068283e6d1b368cf4c963c969e526d293793234991f24d592d3ca4da526f26469323e49ab8606c303ec19b60cd6936b289c2b4665a33e191b0c8fe08776837821a4a4cc2bca859942cdcec7cee3c151a0a8f1b068d83453248f24a7909b484df4d8da6c789356494,0x24d5b2d3ca4da526f2e469723649ab8e06c703ec39b61cd6936b299c2b4665a33e391b1c8fe18792937861dda0cc2bca859942cdcec7cee3c151a0a8f1b068d83453648f64a7909b484df5d8daec689356c94f2136909bebb1b5d8d126ae3a9b1d4f90c6c863584daca470ac19960cf8706c383bb41f418d,0xcf9a983d421e580f240696034901ca60da5a903d211f860f9306e18364c1ca40d95a513f0d1f268dc346c9a350b0b81a7d4d36069b534ec2aae069f534d81a6d4d3c2a8a870ac19960cf8f06c783cb49f438eed06d0e320af2b16658b373a1f3b0f05068283e6d1b368cf4d963d969e526d293797234b91b,0x1a3b8e628a7ac2c700ba18aa0cbb466283f141ec84d0507d6436b21a2a0cf9a983d421e580f240696034901ca60da5a903d211f860f9306e18364c1ca40d95a513f0d1f268dc346c9a350b0b81a7d4d36069b534ec2a2e069f534d81a6d4d342aaaa700ba18aa0cbb46e283b141e484f0507d2436921a2a0,0xd9666a68c46c782a34151c4a8d1dc72363450929fe246f123c2a162ab26ae2d847c5036281f3a0d9d06bac141a0a0f9d86cec3989e860d6e1a330d1e51ad28d7d9a3b529b668c8289360e18dc36661b3ecd9f534db366d4d3a499a8b8a86c543c761a3b0d43c6bac151a0a8f1dc68ee398a6b054682a3c77,0xd9d87314a35816e43e2c1b160f9a06cd039a05b2b078d1b1c8d8c46c782a34151cc539a36391b188d8f054682a398a2b46c7236311b1db49f054682a398a7346c7236311b1db49f054682a398a2a688b613e0a0d0507cec36761cc52523c5b08f8a06c503e741b3a0d744b4b1245c286c5a37248be4b27b2,0x89649b1ac8b721f160d8b07cd036681cd02d856e4be2c5b162f9a16cd0b9a01ea5a96c27e283b141f9d0ece879417b2a4c0b721f160d8b07cd036681cd02d8593c5b90f8b06c583e681b340e6816ccb725f162d8b17cd0b6685cd00e52d49322d84fc5076283f3a1d9d0ec24941f4a0f489782834141f3b0,0x36128ab1a6279713c989a5c4d26278140aeb2e2793134b89a4c4f02815d658af3c56962b4f15f2592b26a80e56c23e281b140f9d06ce836a28d8f254692a3e0b1e0a8d054712a3d1b1a31ad0b611f140d8a07ce836741b4b05068283e761b3b0e627ab613f141d8a0fce876743b335246a923e2c7b163f93,0x25126aa2859142f2e2793134b89a4c4f02815e54d1e1a3e4d1b868d9347c150b095386d24318b1e928e62c782834141f270d938752433e4694fc267c9337099b24cc6331354690f2c379e1b4b0da786d02bab303c347c9a370d1b268f82a1617034fa9a6c0d36a69f46c2a26945f034fa9a6c0d36a69f85c,0x13118f2712c9449b270663833cb0de486d2c36921bc0a05796344c463c9c4b] = true := by decide +kernel
def p0_45 : AtlasEntry := (22, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,20)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_45 : verifyLeaf 28 22 p0_45 [0xb8087d4436021b510e626ae021f510d8086d443529c9ca00ae18aa0ca946c283a141e584f9507d2c36961e8a0cf9a903d621ca40f2d0792834b41a4a0da5a943d311ca50fc187c8c37061b230d95a413f041f220dc106c883c0b0b8087d4436021b510e6272e021f510d8086d443d29a9aa0f0f25c2c941,0x7d343e441b4d0d9106c26491ec50e24a7d363ea21b4d8e82726491ec50e24a7d363ea21b4d8e826ac84df308d9847835341a9ac9ea00ae18aa0ca9464283e141ed84f9507d6c36b61a8a0cf9a903d621ca40f2d0792834b41a4a0da5a943d311ca50fc187c8c37061b230d95a413f041f220dc106c883c0b,0x219ab2137cc636631e1d4d0ea6b2928192e792c3c999a4ccf6936b49b10b44a3c9563250f258712c3f041e4f0dc10693c3613258f428712d3e021e4c8d80869323393258f428712d3e021e4c8d80869323356526fb866dc33c181a0c0d65150324cf2487d37369b9ec26d6136216894712ac64e1e490e248,0xfc10797c37041a5f0d84d963d0a1ccb4f808797236021a5c8ce4d963d0a1ccb4f808797236021a5c8cd5949bee39b71cf0e068703594d40d933d921f5dcdaee7b09b584d885a25144ab1b387b2439921f5d0f9106d7436441b09b247b1439929f5d8fa886d7636a219c9b247b1439929f5d8fa886d7636a,0x6321318850c8547b293cb31a598f4546a2a398a30584642c3d991f120d890785034281d859421632141ec84fac86d643d141a8a0e629210b190a0f6427d6436b21e8a0d4507313d7820f9106e0836441e0575c043ea21b010da88731a09aaaa06cb9ecb0f2e669733da4dad26c42d128b2558d943d961ccb,0x48cd5f9238ca1be48f1326899310acaab89211f120d890785034281aeb9486ca43d141a8a0e627a31218858d85064283e521b290f2427a2835141cc5282143615190a8f14c68a63d151a8a8e628aa361f0d0ed486c3436441aea9247d9a3ea21b668da88672a491f668fa886d9a36a219a9eb0b28043c6c2,0xe160d0b06cac1e3c887b14358a1f010d8087413a7910f6286b143e021b010e826af221ec50d6287c0436021b068385366c90d6487c964945a2aa71a2484fca436521e8a0d4507314948f12423e241b120f0a0685035d1490c4f272793cb09c640d2c269213d029a814d99a9a3a691cc8cf808712a3602193,0x68583614992e6807c70b6385e162d0b17a96a4909e505fc4876243e141d0a0eca93024c87340be381b1c0f0b0685836164f126439a05f1c0d8e07858342c1b324c973403e385b1c2f0b16858b94b524c89213f121d890f85074283b092507d283d325f290d9487a2835141cc5295604990e6817c7036381,0xb2b8087d4436021b510d834198e14d5c9c4b25125168aa9c68514908f8906c483c281a140da94d23c951a4a8eb6c7b233e021c4a8d80866cab424847c4836241e140d0a06d2e521b290f4506a283989ea484fc4876243e141d0a0eccd491aa48eb3479143e021d4a8d80866cab224c87340be381b1c0f0b,0x510d8086d443a0cc4d59613c909a584d2427c16090579c043ea21b010da88741989caa68e021f510d8086d443a0cc4e5c043ea21b010da88741989ab8087d4436021b510d834198e14e894a3d293f820f9106e0836441d8702ccd9c12907529394a1f830f9186e0c36461b492947e083e441b820d910761c,0x3a35168947938964a2559c043ea21b010da88741989cb2c2792134b09a484e82c120af2a70e021f] = true := by decide +kernel
def p0_46 : AtlasEntry := (23, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,21)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_46 : verifyLeaf 28 21 p0_46 [0xe18364c1a0585c0c3ea61b030da98771357030fa986c0c36a61a94e4e5405f0c5d065ca36341d1a0f2c26ce83e961b4b0f4d067cf481ab10ed2079683c941a5a0d2506d2f4a1a988ed287e1c3e4e1b870d9386ca5209f860f9306e18364c1a0585c0c3ea61b030da98771397030fa986c0c36a61e94d4d54,0x270f24871243e9a1f260da686c983613248d63871253e9b1f530da6c7c1393248d63871253e9b1f530da6c7c1352426f9846cc23c1a9a0d4d64f5405f0c5d065ca32341f1a0f6c26ce83eb61b5b0d4d067cf481ab10ed2079683c941a5a0d2506d2f4a1a988ed287e1c3e4e1b870d9386ca5209f860f9306,0x7d4c36bb1b530cd4909be631b318f0ea68753594950c973c961e4ccd2667b49b5a4d885a251e4a91928792c38961f860f2786e18349e1b0992c6a1c38969f030f2646c0c349919c992c6a1c38969f030f2646c0c349919a92937dc336e19e0c0d0606b28aa192679243e9b9b4dcf6136b09b10b44a389523,0x6ca1ecb0e6587e183cbe1b860d2f86c26cb1a870e65a7c0c3cb91b030d2e46726cb1a870e65a7c0c3cb91b030d2e466a4a4df71cdb8e787034381aca6a86c99ec90faee6d773d84dac26c42d128a2548d9c3d921cc90fae87c9836ba1b260d84d92358e1cc94faec7d4c36bb1b530ce4d92358e1cc94faec,0x8595023e363319198c468646a3c949e498d24c7a6a35351dc5182c232361e4c8f9906cc83c681a340fc2ca11b191a0f2427d2436921e9a0d4d07714908d8c8d079213e921b490f4d06a683b89ebc307c98370c1b260d02baf121f290dc486ca43b8f04d5454365cf658797334b99ed26d6936216894592a4,0x38b51b810c8a466afc91c250df247899344c98856545c5908f9906cc83c681a340d75ce436721e9a0d4d07713d1990c46c6c6832341f390d9c87b213d341a9a0ee29411a1b1a8c8d478e634731e9a8d4d47714551b0f86877a4361a1b260d754923ecd1f530db346d4c3395248fb347d4c36cd1b530cd4f5,0x40be781b3c0f1b068d836560f1e4c3d8e1ac70f8186c0c3e09d3c987b1c358e1f030d8187c1357930f6386b1c3e061b030c83c1429b36486b243e4b24a2d15138d16427e721b390f4d06a683b8a4a478b211f320d99078d034681ae8a486279393c9e584e120696134909e814d40a6ccd4d1d148e64e7e04,0xf3c0d9e078d8346c1b0acc971403e785b3c2f1b168d8bd4b52c84f682fe643b321f1a0e8d0765498166438a05f3c0d9e078d8346c1b0b278b321c502f9e06cf03c6c1a360d99664b8a01f3c2d9e178d8b46c5ca5a92645909f990ecc87c683a341d849683eb41a992f9c86ce43d341a9a0ee294a302cc871,0xc306c983f0a0595c0c3ea61b030da98641e0dc50a6ae4e25928928b4544e342aac847cc836641e340d1a06d4a291e5a8d2d475b63d939f810e2d46e0433651a16423e641b320f1a068d03697390d9c87a6835341dc4f56427e643b321f1a0e8d07666a48d524759a3c8e1f890ead46e24336519166438a05,0x5794387030fa986c0c36a61f06e26acb09e484d2c269213e0b0482bce061f530d8186d4c3e0dc4e54347030fa986c0c36a61f06e272e061f530d8186d4c3e0dc4d5c0c3ea61b030da98641e0dc50a745a51a949fc307c98370c1b260fc281666ce0b483e949da50fc387c9c370e1b270da4b4a3f0c1f260d,0x1d1a8b44a3c9c4b2512a4e061f530d8186d4c3e0dc4e59613c909a584d2427416090] = true := by decide +kernel
def p0_47 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,13)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_47 : verifyLeaf 28 16 p0_47 [0x258d92c781a3c4d1f0515b0535829f014d80a7855150d1ad83e4b1b258f034681a3988c519ad83e4b1b258f034681a3988c538e446b40f0d8686c3f821bc10d95d753d6c1b5d4f86a6c353e411b208d78e646b40f0d8686c3f821bc10d95ad83e1a9b0d4f9046c82390acb4a56a52be6b37c2e14938d123c,0xf6266b1339c91b494fc486e2433a49803120f359ba5529abb2465ba35bb1ec5cd62e74923f161d266dc586741327ec14d60a7c0536029a15555346c10d6087e0a37051c498d42c2d829ac14f80a6c053ac99c8544d2432921f648f6266b133a491f890e9336e2433a5868f92c6c963c0d1e268f829ab0d1f,0x50d928692b9e194264a13a5a1cb08f28669433da19ad0cf42a16222c4f85c6c2e3c0d1a068f12c7b03328a691627c2e36171e068d03478963d819945154b93e4b1b258f9286c9434958f1264b1325f25938140b5260a63053e2a1b150f8306c183d815f85c2948b4364c7b0435821f828dc1471263617494,0x1b2d8f034681a3e0a2b9296c94be741b3a0f8606c303b5a1eb08d89cd4366a1e060d0307e170a499a87818340c1f85c29289c1c68c2a17c2e13d3284c94272c23a5a1e50cd2867b4335a19e8542c44589f0b8d85c781a340d1e258f60e6514d22c4f85c6c2e3c0d1a068f12c7b07328a2a9727cb6365b1f2,0x1f890f2436e243249d32647a5135289d5c8e2647a150b2b4856a42bab09c484fc2e14950d128531429ec14d60a7c0536029c86a2a494218a10f6086b0439929a422f8086413a4941b623e161b0b0f8686c343ad81b2bac27c74363a1f260d930735a370a51cc8db11f0b0d8587c34361a1d6c0d95b693e5b,0xae47c6c36361f2a0d9506c2b9a1b457490be1a9b0d4f9047928b6411ee4ad43215e3294e9247908b4845f268e94a6c9a33955c8f8586c2c3e541b2a0d856343266e9337b17358b9d248fc587921b7161924e9b323d289a944eae473323d0a8595a42b5215d584e6427e170a4aa6864cdd266f6266b133a49,0x60a7c0536029c490ea321514992f60c6b0639921f820dc10681664921f608eb0478933f85c29292834aa5356948d4a4799334c99e5a4f25269693dc99b5325269693d84df0583c964b2b9acdc2a1742a16160d0da2ba485f0d4d86a7c823c945b208f7256a190ad1b4a74923c845a422f93475a5364d19ca,0x1b0535829f014d80a71243a8c8559b0535829f014d80a71243a8c85454903e149b0a4f4287921350a1c4f0db92483a485ec10d6087e0a37051c498da55506c14d] = true := by decide +kernel
def p0_48 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,14)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_48 : verifyLeaf 28 16 p0_48 [0x2d8d96c781a344d1f0515b0d35869f034d81a7855150e1a583e4b1b258f034681a3988c519a583e4b1b258f034681a3988c538d446940f0d8686c3f821bc10d95d753d2c1b5d4f86a6c353e411b208d78d646940f0d8686c3f821bc10d95a583e1a9b0d4f9046c82390acb4a56a52be6b37c2e14934e123c,0xf6266b1339c91b494fc486e2433649803120f359ba5529cbb2465ba35bb1ec5cd62e74923f161d266dc5866c1327ec34d61a7c0d36069a15555386c30d6187e1a370d1c498f42c2d869ac34f81a6c0d3ac99d8544d2432921f648f6266b133a491f890e9336e243365868f96c6cb63c0d1a268f829ab0d1f,0xd0d968692b9e194264a13ada1db08f28669433da19ad0cf42a16226c4f8dc6c6e3c0d1a068f16c6b03328a693627c6e36371e068d03478b635819945155b93e4b1b258f9686cb434958f1264b1325f25938140b5260a63053e3a1b1d0f8306c1835815f85c2948b4364c7b0c35861f868dc3471263617494,0x1b258f034681a3e0a2b9296c94be541b2a0f8606c303bda1fb08d89cf4367a1e060d0307e170a499e87818340c1f85c29289a1a70c2a17c2e13d3284c94276c23ada1e50cd2867b4335a19e8542c44d89f1b8d8dc781a340d1e2d8d60e6514d26c4f8dc6c6e3c0d1a068f16c6b07328a2ab727cb6365b1f2,0x1f890f2436e243249b32647a5135289ddc8e2647a150b2b4856a42bbb09c484fc2e14950e128d31469ec34d61a7e2537129d87a2a494218a10f6086b0439929a422f8086413649419623e361b1b0f8686c343a581b2bec27c54362a1f260d93073da370a51ac8cb11f1b0d8d87c34361a1d2c0d959693e4b,0xee47c6c36361f3a0d9d06c2b9c0b457490be1a9b0d4f9047928b6411ae4ad43215e3294e9247908b4845f268e94a6c9a3355dc8f8586c2c3e741b3a0d856383266e9337b17358b9d248fc587921b7161924d9b323d289a944eee473323d0a8595a42b5215dd84e6427e170a4aa7064cdd266f6266b133a49,0x61a7c0d36069c490fa361514992f60c6b0639921f820dc10681664921f618eb0c78933f85c29292834aa5396948d4a4799334c99e5a4f252696935c99b5325269693584df0583c964b2b9acdc2a1742a16160e05a2ba485f0d4d86a7c823c945b208d7256a190ad1b4a74923c845a422f93475a5364d19aa,0x1b0d35869f034d81a71243e8d8559b0d35869f034d81a71243e8d85454903e349b1a4f4687921351a1c4f0db92483a485ec30d6187e1a370d1c498da55506c34d] = true := by decide +kernel
def p0_49 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,18),(15,20)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_49 : verifyLeaf 28 13 p0_49 [0x487cf4367a1b0a9246b043ac91e294f9346c9a3395248d60875923c529f268d93466ab2404586c5a322d1f098d84c78913cc89e268d13469c1161b168c8b47c2636131e244f322789a344d1a2b60c6b063a921dc90fc106e083616c10d60875923a491f010d808672d821ac10eb2474923e021b010cd5548,0x91f010d8086729243ec10d6087c0436021e94d4d50785c38d46a4852c6c59322c9e250f2117cca36651e2d4d16a7615a4928ee4875243cd21f3d0d9e86c2d821d248eb2479a53e4d1b268ce5b043a491d648f34a7c9a364d19aae9014b1b164c8b278943c845f328d99478b5345a9d857972439251d490f1,0x37ca1e9b0d4d86caeba9eb20daea7cca36651e2d4d16a6bcab231207f9437ca1e9b0d4d86cad641f328d99478b5345a9e85655502ddcfb267c91bd8b1ac58fc5a6e2d3b499ab36086b043ac91f010d80866a9243ec10d6087c0436021a94e4e502ddcfb267c91bd891ac48fc4a6e253b499ab36086b043ac,0x6c90e4947b0635831d490fc106e0836a6c10d60875923e021b010e826ad921c928f60c6b063a921f820dc106d49253ec10d60875923e021b010e826a71a39acdd2a954532431921ec10d60875923e021b010cd932431921c929f6086b043ac91f010d80866c71a31207f94] = true := by decide +kernel
def p0_50 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,18),(15,21)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14),(15,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_50 : verifyLeaf 28 13 p0_50 [0x487cf4367a1b0a9246b0c3c529d648f9346c9a3395248d61878a53ac91f268d93466ab2404586c5a322d1f098d84c78913cc89e268d13469c1161b168c8b47c2636131e244f322789a344d1a2b60c6b063b921d490fc106e083616c10d60874923ac91f010d808672d821ac10e92475923e021b010cd5448,0x91f030d8186729243ec30d6187c0c36061e94d4d54785c38d46a4852c6c59322c9e650d2117cca36651e2d4d16a7615a4928ee4879a43a921f3d0d9e86c2d861d248f34a75923e4d1b268ce5b0c3a491e694eb247c9a364d19aae9014b1b164c8b2799434845f328d99478b5345a9d857972439251e290ea,0x37ca1e9b0d4d86caeba9e920daea7cca36651e2d4d16a6bca3239207f9437ca1e9b0d4d86cad241f328d99478b5345a9e85654542ddcfb267c91bd8b1ac58fc5a6e2d3b499a936186b0c3ac91f030d81866a9243ec30d6187c0c36061a94e4e542ddcfb267c91bd891ac48fc4a6e253b499a936186b0c3ac,0x6c90e4947b0e35871d490fc306e1836a6c30d61875923e061b030f826ad921c928f61c6b0e3a921f860dc306d49253ec30d61875923e061b030f826a71a39acdd2a955532431921ec30d61875923f121b890cd932431921c929f6186b0c3ac91f890dc4866c71a39207f94] = true := by decide +kernel
def p0_51 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,18),(15,22)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14),(15,20),(15,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_51 : verifyLeaf 28 15 p0_51 [0xc6d6ea7dc8be6c9b364fe3475b4378d1ac22d785033e5b1f2a8d954643635819ec5155923cc95a64af9746cba3356427d213fcba365d1ac27ce4e5812c6d6ea75c8be6c9b364fe3474b4378d1ec22d78d033e4b1f2a8d95464163d819ec5155923cc95a64af9746cba3396427d213fcba365d1ec27cd4d58,0x7cc8b4845fe68eb286f9a3c6c9a364d78b763ec91d648ed247cba3e461b2e8cd55933e5d9b2ecf7256b92b512427f9766cbb3d84fac27d5555814d8d6ea74c8bc845fe68e9286f9a3c6c9a364d78b763ec91d648ed247cba3e421b2e8cd55933e5d9b2ecf7256b92b556427f9766cbb3d84fac27d4545812,0x2d929d648e92478a53e5d1b2e8cd54483968ccb47b253ac91e422d2117cba365d1e294cd96363e5b1f268d934762a3e8a6ac6c7cb63e4d1b268ec547d1453920e5a332d1ec94eb247908b4845f2e8d97478a533a5858f92c7c9a364d1d8a8fa29ab0b1f258f9346c9a3b151f4514d487374aa55914d8d6ea,0x868c921ec90f9686cb43c0a05a9a923dc91f268d934785429a9c68c845a422f6116b08bd2a95757486c90eb2678a43e5d9b2ecf6116b08b6894549b253ac91e294e9247cba365d19cb64a75923c529d248f9746cba3355521b243ac99e290f9766cbb3d845ac22da251566c94eb2474923c529f2e8d97467,0x6422d2117b08b5845f85c2bccd45a6a2f751790334819ec0cd60669c8ae328669433da19ad0cec3c9d0a85949433da19ad0cec3c9d0a8595e170a4b2487b243e5a1b2d0f02816a6a48f7247c9a364d19ab2487b243e5a1b2d0f02816a6a48f7247c9a364d19aa] = true := by decide +kernel
def p0_52 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,18),(15,23)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14),(15,20),(15,21),(15,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_52 : verifyLeaf 28 15 p0_52 [0xc6d6ea7dc8be6c9b364fe3475b4378d1ac22d68507365b1f3a8d9d4643635839fc5155923cc95a64af9746cba3356427d213fcba365d1ac27ce4e5c12c6d6ea75c8be6c9b364fe3474b4378d1ec22d68d07364b1f3a8d9d464163d839fc5155923cc95a64af9746cba3396427d213fcba365d1ec27cd4d5c,0x7cc8b4845fe68eb286f9a3c6c9a364d68b763ec91d648ed247cba3e461b2e8cd55933e5d9b2ecf7256b92b512427f9766cbb3d84fac27d5555c14d8d6ea74c8bc845fe68e9286f9a3c6c9a364d68b763ec91d648ed247cba3e421b2e8cd55933e5d9b2ecf7256b92b556427f9766cbb3d84fac27d4545c12,0x2d929d648e92479a53e5d1b2e8cd54483968ccb47b253ac91e422d2117cba365d1e694cd9e36365b1f268d934766a3e8a6bc6c6cb63e4d1b268ecd47d1453920e5a332d1ec94eb247908b4845f2e8d97479a533a7858d92c7c9a364d1d9a8fa29af0b1b258f9346c9a3b351f4514d483374aa55d14d8d6ea,0x868c921ec90f9686cb43c0a05a9a923dc91f268d934785429a9c68c845a422f6116b08bd2a95656486c90eb2679a43e5d9b2ecf6116b08b6894549b253ac91e694e9247cba365d19cb64a75923cd29d248f9746cba3355521b243ac99e690f9766cbb3d845ac22da251566c94eb2474923cd29f2e8d97467,0x6422d2117b08b5845f85c2b4cd45a6a2f751790734839ec1cd60e69c8ac328669433da19ad0cfc2c9d0a85949433da19ad0cfc2c9d0a8595e170a4b2487b243e5a1b2d0f02816a6a48f7247c9a364d19ab2487b243e5a1b2d0f02816a6a48f7247c9a364d19aa] = true := by decide +kernel
def p0_53 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,18)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14),(15,20),(15,21),(15,22),(15,23)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_53 : verifyLeaf 28 19 p0_53 [0xa2aca4cdec4cd62677923f121b890ce5b1335899de48fc486e2433950d1ad83e4b1b258f9346c9a3988c519ad83e4b1b258f9346c9a3988c538e446b40f0c868643f8e1bc70d95d353d6c1b4d4f9ea6cf53f891bc48d78e646b40f0c868643f8e1bc70d95ad83e7a9b3d4fe246f123f0ac9c686a43c2e13d,0x821f828dc14772636a6c14d60a7c0536029d24cea2a2c931d920f6086b043f051b828ee4c6d4b243ec14d60a7c0536029d24cea2a2aa839acdd2a94d5b9335c99d242f60a6b053e029b014ea2a4a4cdec5cd62e77923f161b8b0ce5b17358b9de48fc586e2c33954d1b9335c99d242f60a6b053e029b014e,0xbd899ac4cef247e24371219ab6266b133bc91f890dc4866aa1c34b07c96364b1f268d93473118a334b07c96364b1f268d93473118a71a88d281e190d0c87f1c378e1b2ba6a7a58369a9f3d4d9ea7f1237891af1ac8d281e190d0c87f1c378e1b2b4b07cf5367a9fc48de247e15934e0e486498ec907b0435,0xb868ee4c6d4d869ac34f81a6c0d3a499f45459263b241ec30d6187e1a370d1dc98da96487d869ac34f81a6c0d3a499f45455507359ba5529cb7266b933a485ec34d61a7c0d36069f4549499bd8b9ac5cef247e2c371619ab62e6b173bc91f8b0dc5866aa9c37266b933a485ec34d61a7c0d36069f4559499,0x86a643656b20ff246f923c7a9a3d4fc2b2aa8166e7c933a48dec58d62c7e2d37169de4cd59b0435821d248f8086c043355921f6086b043e021b010d4a72728166e7c933a48dec48d6247e2537129de4cd59b0435821d248f8086c043395921f6086b043e021b010f4a6a6a82890c931d920f6186b0c3f0d1,0xa491f010d808741356490ec947b0635831dc90fc106e0836a5929f6086b043a491f010d8087413538d1cd66e954aa299218c90f6086b043a491f010d80866c99218c90ec94fb0435821d248f8086c0433638d18903fce1be70f4c86a6436574d4f5906d353fc91be48f1ea68f535e55918903fce1be70f4c,0x8f1ea68f53f0aca8a859b9f24ce9237b16358b1f8b4dc5a77933526c30d61874923e061b030cd56487d861ac30f8186c0c3529c9ca859b9f24ce9237b1235891f894dc4a77933526c30d61874923e061b030ce56487d861ac30f8186c0c3d29a9aa8aa43248764a3d831ac18ee487e0837041b536086b043,0x43b251ec38d61c77243f0c1b860da964a7d861ac30e9247c0c36061f04d4e347359ba552aaa64863243d861ac30e9247e24371219b264863243b253ec30d61874923f121b890cd8e347240ff386f9c3d321a990d95d353d241b4d4ff246f923c7a9a3d4d794647240ff386f9c3d321a990d95a483fc91be4,0x543215e6526d2937b49b5a4de8542a55a4d71908b4845ec22d6117a150c85749a0fca45a522f6916b48bd0a879ba55a6ea2d751790334819ec0cd6067d14d457194334a19ed0cd6867c9d0a85849433da19ad0cf93a150b0ac90c921d928f61c6b0e3b921f860dc306d4d861ac30e9247c0c36061f04d592,0x9c2a1742a1613581e170a4b2116908bd845ac22f42a190ad32936949bda4dad26f42a152af26b0c845a422f6116b08bd0a8642b24507e522d2917b48b5a45e8542cdd2af37516ba8bc839a41cf60e6b073e8a6a2b0ca19a50cf6866b43364e8542c24a19ed0cd6866c9d0a85857486422d2117b08b5845e8,0x16c90e490fb0635831f834dc1a6b2439499ab364872487d831ac18fc1a6e0d35921ca4cd45550725938542e8542c273036487b0235811f814dc0a729335921ab36487b0235811f814dc0a729335921a8b64872487d811ac08fc0a6e0539499ac90d59b2439243ec08d6047e0537029ca4cd6486a2aa8392c,0xc33538d156072593a150b0b64a7b0335819ca48d64a7e04370219d364a7b0335819ca48d64a7e04370219ab64a724a7d819ac0ce5246b253f021b810ce9b2539253ec0cd606729235929f810dc0866a71a392c9d0a85854606c90f60c6b063f069b834d64872933566c90f60c6b063f069b834d648729335,0x45a822f2816940bda05ad02fa29cd045a822f2816940bda05ad02fa29c5419e60cd3067b8335c19e6772ccda622988b4392c9d0a8584b253d839ac1cf64a76923f061b830ce8b253d839ac1cf64a76923f061b830cd4b2539253ec1cd60e7b253b491f830dc186745929c929f60e6b073d929da48fc186e0,0xc849a424f6126b093e0b05a990874843ec21d610fc964e8542cccb434116a08bca05a502f6816b40be8a334116a08bca05a502f6816b40be8a31506798334c19ee0cd706799dcb336889a226d0d0] = true := by decide +kernel
def p0_54 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,20)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14),(15,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_54 : verifyLeaf 28 15 p0_54 [0x67a150b111227c2636131e41cf13c7a1a350d1945348913e131b098f20e789e3d0d1a868ca28aa4c9f270d93878b6345b1a4ae78658992c4e92872423ca19a50cf6866b433d0a85888913e131b098f206789e3d0d1a868ca29a4489f098d84c79033c4f1e868d434651455264f9386c9c3c4b1a258d2563c,0x6a8aa2aa033c5b262f6086b0438929f010f2416c04398d04d9b723d209a904e6e475323d0a8595a52b5295cd84ea427e170a49ca033c5b262f6086b0438929f010f2416c04398d04e99723d209a904e2e475323d0a8595a52b5295c584ea427e170a49aa0f0b84f4cb132589c908e928794334a19ed0cd68,0x4a10c5087b0435821f010d808731a09d246871a36447c3c361e1d640f06868343657484f8f86c7c39a51e260d1306e14a5591b223e1e1b0f0eb207834341a1b2b6527c2636131e868d4347c1453060c8307ce436721e860d4307e170a528947b0435821d8d8e46478923395128f6086b043b1b1c8c8f1246,0x47835341a9a8642b44909d484f2857ca436521e1a0d0d0692a991f2e0d970786c34361b0aea044a1d262f3257cc23c905b308f06a6835350c85789213a909e50af9486ca43c141a0a0d255323e5c1b2e0f058682c361594128431421ec10d6087c0436021cc6826c94218a10f6086b043e021b010e634136,0x20792935081b724947494bd831ac18e2487e0837041b4b6086b0438929f010d808741989a94907b14358a1f8a8dc5473263a0b334a26a513b265e8542c291a1c68d2a9545a4235211e420f2e4793234b91ec20d6106d4cb09e484d2c27c160e2512cae6b3742a1c4a25858502250e9317992be611e482d98,0xd821ac10e24a7c0436021d06626cd821ac10e24a7c0436021d06627491a36086b0438929f010d808741989cb6086b0438929f010d808741989aa9287c2136109c4e0f4] = true := by decide +kernel
def p0_55 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,21)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14),(15,18),(15,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_55 : verifyLeaf 28 15 p0_55 [0x67a150b113227c6636331a41cf17c7a1a350d1945349913e331b198d20e78be3d0d1a868ca28aacc9f2f0d97878b6345b1a4ae78658992c4eb2876423ca19a50cf6866b433d0a85889913e331b198d20678be3d0d1a868ca29a4c89f198d8cc69033c5f1e868d434651455664f9786cbc3c4b1a258d2563c,0x6a8a828a833c5b262f6186b0c38929f030f2416c0c3b8f04d9b723d209a904e6e477323d0a8595a52b5295cd84ee427e170a49ca833c5b262f6186b0c38929f030f2416c0c3b8f04e99723d209a904e2e477323d0a8595a52b5295c584ee427e170a49aa8f0b84f4cb132589d908eb28794334a19ed0cd68,0x4a30c5187b0c35861f890dc48771e09d246871a32447c7c363e1d240f06868343657c84f8b86c5c39e51e260d1306e14a51919223e3e1b1f0e9207834341a1b2b2527c6636331e868d4347c1453060c8307ca436521e860d4307e170a528947a14350a1d8d8e46478923395128f4286a143b1b1c8c8f1246,0x47835341a9a8642b45909dc84d2857ce436721e1a0d0d0692b991f3e0d9f0786c34361b0aea84ca1d262d3257cc23c905b308f06a6835350c8578b213b909a50af9c86ce43c141a0a0d257323e7c1b3e0f058682c361595128c31461ec30d6187e2437121dc7826c94618a30f6186b0c3f121b890ee3c136,0x60792935181b724947494bd871ac38e2487e18370c1b4b6186b0c38929f030d8187c1b89a94907b14358a1f8a8dc5473263a0b334a26a513b265e8542c291a1c68d2a9555a4235211a420f2e4793234b91ec20d6106d4cb09e484d2c27c160e2512cae6b3742a1c4a25858542650e9316992be611e482d98,0xd861ac30e24a7c0c36061f06e26cd861ac30e24a7c0c36061f06e27491a36186b0c38929f030d8187c1b89cb6186b0c38929f030d8187c1b89aa9287c6136309c4e0f4] = true := by decide +kernel
def p0_56 : AtlasEntry := (24, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,22)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14),(15,18),(15,20),(15,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_56 : verifyLeaf 28 15 p0_56 [0x991f0e0d87078ac34561b0a8b0258db6d0e9237c99364c9fc48eb686f1235845af1b6274363e5b1f2a8d954786e3d819ac0cd153723e561b2b0f8d06c6836139604b1b65a1d246f9326c993f891d2d0de247b08b5e32c4e82c7c963e551b2a8f05c7b0335819a2a2e47cac36561f0a0d8506c26ac3c2e13d,0x818646504d2827b4135a09d8742a165650ad2857b42b5a15f85c292bac09736d943a4cda422ff24759437c91e264d1326bc6c89d0f8f97c790334819e198f15468aa3454cc8f8f06c783c561a2b0d8555812e6d9287499bc845fe48e9286f923c4c9a264d78c913a0f1f278f20669033c131e2a8d15468a8,0x5941b4a0ded06d6837e170a4b0b0ab5195a8f20669033d819ac0cea3c14655a8cad4790334819ec0cd606751b2f05193446504d2827b4135a09d8742a1656408d2047c0a36051ec08d6047c16a6409d204fb0275813e8542c2ca15a50af6856b42b28d17c2e14a68a8e8747903348199da8f6066b0334569,0xb0335819d96a3c1456b80f30a69853e8a9ee14d70a7c1a8b53e1c6f0e3d871ac38f42c2ba22688d2a95654aa32551e40cd2067b0335819d47828ca55192a8f20669033d819ac0cea3c14652a8c954790334819ec0cd606751e0a72e889a2328269413da09ad04ec331d0a85949413da09ad04ec331d0a859,0xea3c14d651190334819ec0cd606751e0a2b20669033d819ac0cda351e0a33e166f0b3d859ac2cda35128f8529944661cd30e7b8735c39b44a3e170a4b20669033d819ac0cea3c14d5d1190334819ec0cd606765a8f0538b80bcc39a61cf70e6b873a8f452974c7818dc0c7a0635031d8793a169640cd2067,0xc819a40cf6066b033a8f053998734c39ee1cd70e75128b47c294ba6320669033d819ac0cea3c1457c2cde167b0b35859b44a351f0a5320669033d819ac0c] = true := by decide +kernel
def p0_57 : AtlasEntry := (25, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,24),(15,23)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14),(15,18),(15,20),(15,21),(15,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_57 : verifyLeaf 28 14 p0_57 [0x3a8d151323e1c1b0e0f1d868ec36151704b1b6da19246f9b26cd93f8d1d6d0de346b08b5a36c4c86c6cb63e751b3a8f0dc7b0735839a2a6e47cec36761f1a0d8d06c272e09636cb43248df364d9b27f1a3a5a1bc68f6116b465899058d92c7cea36751e0b8f60e6b0734545c8f9d86cec3e141b0a0d84d5c,0x2668ad3030c8ca19a50cf6866b433f0e8542caca1da50ef6876b43bf0b852565c12e6db286499b4845fe68eb286f9a3c6c9a364d68d91321f1b2f8f20e69073c331e3a8d1d468a9991f1e0d8f078ec34761b0aab825cdb250c9337908bfcd1d250df3478d9346c9ad1922641e364f1e41cd20e78263c751a,0x3a150b2b2816940bda05ad02fc2e149617152a32951f84cdc267a1335099947828ca95194a8fc266e133d099a84cca3e5e0a32688ca19a50cf6866b433f0e8542cac831a418f81c6c0e3d831ac18d82d4c833a419f60ceb067d0a8585943b4a1ded0ed687651a2f85c2942951d0e8fc266e1333951e84cd4,0x39a41cf60e6b073f2947828ad701e614d30a7d153dc29ae14d83516a7c18de0c7b0635831e85856444d11a552aea9d464ea3c839a41cf60e6b07328f05194ea32751e41cd20e7b0735839947828ca75193a8f20e69073d839ac1cca3c14e5911344650cd2867b4335a19f8623a150b292867b4335a19f862,0x735839947829aca2320e69073d839ac1cca3c145641cd20e7b0735839b44a3c146660cd3067b8335c19b46a251f0a53288cc19a60cf7066b83368947c2e149641cd20e7b0735839947829ab22320e69073d839ac1cfca51e0a71703798334c19ee0cd706751e8a52c98f071b838f41c6a0e3f0b2742d2c8,0x190734839ec1cd60e651e0a7330669833dc19ae0cea25168f852964c641cd20e7b0735839947828af879bc3cf61e6b0f368946a3e14a641cd20e7b] = true := by decide +kernel
def p0_58 : AtlasEntry := (25, e0 ++ [(8,13),(8,14),(11,15),(10,16),(12,17),(11,18),(12,19),(9,20),(9,21),(16,22),(16,23),(15,24)], x0 ++ [(10,11),(10,12),(11,12),(9,13),(9,14),(16,13),(16,14),(16,20),(16,21),(15,13),(15,14),(15,18),(15,20),(15,21),(15,22),(15,23)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_58 : verifyLeaf 28 24 p0_58 [0x1f348f9ec14d60a727734c999c14dc1a6a4c589a2c4f85c6c2e3c1d1a0e8fa2d14d39118542f85c292c581a2c0f8586c2c3e3a1b1d0f41c6a0e36a62c4d1627c2e36171e0e8d0747b07368a2ae90c581a2c0f8586c2c3e3a1b1d0f40c6a0636a62c4d1627c2e36171e0e8d0747b03368a2ac906a43c2e13d,0xd60e6d1455d219b034d81f1b0d8d87c74363a1e818d40c6d4cd89a6c4f8dc6c6e3c1d1a0e8d6066d1455920e4862c4d1627c2e36171e0e8d0747d168a3316268b13e171b0b8f074683a3e8b453893b3ad99e5fcd2fe7b0535829fc14ed2e6a47262688c589a2c4f85c6c2e3c1d1a0e8fa2d14524ece89679,0xd0747d168a7127675b33cbf9a5fcf40a6a053b4b9fc34d48d4c4d119b134d89f1b8d8dc783a341d1f45a28a49d9d12cf23e691f3d029a814e4ee6993370299c34d499b134d89f1b8d8dc783a341d1f45a29a6a230a85f0b85259b034d81f1b0d8d87c74363a1e838d41c6d4cd89a6c4f8dc6c6e3c1d1a0e8,0x10d60877043acb1c9d8cd55444d11e170a4b12068903e1e1b0f0fc1c6e0e3c3a1a1d0da989134489f098d84c79073d1d1a8e8da28aba4312068903e1e1b0f0fc0c6e063c3a1a1d0da989134489f098d84c79033d1d1a8e8da28ab242890cd89a6c4f8dc6c6e3c1d1a0e8fa2d14666c4d3627c6e36371e0e8,0xf4746a3a368a2ac90aa4312268913e131b098f4746a3a3e8b453989134489f098d84c7a3a351d1f45a28ac489a244f84c6c263d1d1a8e8fa2d14e64e8ea64797e34bf1ec10d6087f043a4b19b2a98c489a244f84c6c263d1d1a8e8fa2d14555c8f2bc695e3d821ac10ee087596393b19d2ae4795e34af1ec,0x331b198f4746a3a3e8b45155723caf1a578f4086a043acb1dc30e4ec674ab91e578d2bc7a0435021d658ee1872763355111344785c292cc81a640f8f86c7c3f071b838f0e8687436a6644d3227c6636331a41cf4746a3a368a2ae90cc81a640f8f86c7c3f031b818f0e8687436a6644d3227c6636331a40c,0x7b0335819f46a25168a291517e0637031e818d40c75964b7320669033d819ac0cfa35128b45357444d11e170a4ac90cc89a644f8cc6c663d1d1a8e8fa2d14e6644d3227c6636331e8e8d4747d168a2b32269913e331b198f4746a3a3e8b453993a3a991e5f8d2fc7a0435021d258fe1866ca26332269913e,0x6a251e8a2b35169a8bf071b838f41c6a0e3e4b25b990734839ec1cd60e6d1a8947a28a4d45f838dc1c7a0e35071d6792dcc839a41cf60e6b07368d44a3d14d59113445d21e170a4b20669033d819ac0cfa35128b453990334819ec0cd6067d1a8945a28ac545a2a2fc0c6e063d031a818f92c96e640cd206,0xea4865243d099a84ced9474b9b3639413443911d168d44a38542a329627cb4365a1f45a35128a72e88a589f250d9287d168d44a29cb223c0a6e053b0299814f40a6a053acb9c8548d243a9219490f4266a133b651d2e6ce8d504d10d44785c292c839a41cf60e6b07368d44a3d14e641cd20e7b0735839b4,0x63b89b3c186e0c3b0619830f4186a0c3acb1e16e26c71a2a88f021b810ec0866043d021a810eb2c731367810dc08760433021e810d4087596342cc4d8e345111344745a35128e150a8cad89f2d0d9687d168d44a29cba22b627c94364a1f45a35128a72c88f069b834ec1a660d3d069a834eb2e761523490,0xe92c66ca1a38bc6c5e3a2f19178eb2c74963c2a14d8e345d31c5e362f1d178c8bc759635061e294eca466caa638bc6c5e3a2f19178eb2c6a043b291e294cd944c7178d8bc745e322f1d658f2916948bc5299b1c98e2f1b178e8bc645e3acb1e50dd286fb4373635316447830dc18760c33061e830d418759,0x5963c2a14d8e345931c5e362f1d178c8bc7a0c3acb1e694eda466caa638bc6c5e3a2f19178f40875963b691e694cd944c7178d8bc745e322f1d658f2916948bcd299b1c98e2f1b178e8bc645e3acb1e50dd286fb437363531744745a35128a738bc6c5e3a2f19178eb2c74963367178d8bc745e322f1d658,0xd1a8945195913c5a1a2d0fa2d1a8945397445644f12868943e8b46a2514e5911544745a35128a3292278b4345a1f45a35128a72e88a489e250d1287d168d44a29cb222888e8b46a25146745a35128a738bc6c5e3a2f19178e92c75963367178d8bc745e322f1d258eb2c66ca1a38bc6c5e3a2f19178e92c7,0x3a2d1a894519d168d44a28cb223a2] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31,p0_32,p0_33,p0_34,p0_35,p0_36,p0_37,p0_38,p0_39,p0_40,p0_41,p0_42,p0_43,p0_44,p0_45,p0_46,p0_47,p0_48,p0_49,p0_50,p0_51,p0_52,p0_53,p0_54,p0_55,p0_56,p0_57,p0_58]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 29 r0 [0x5349140f38d30b289207185103081004d23c4d24503ce34c2ca2481c61440c20400f38f1349140f38d30b289207185103081002cd3c7e5f3d92549140f38d30b289207185103081001ce247e5f3d9254503ce34c2ca2481c61440c2040033491d1d8ac66262d8ac66262d0a86425a594323b14890b629121,0x79c69859449038c288184080569a03a2d1415544d24503ce34c2ca2481c61440c2040274901551349140f38d30b289207185103081008d1405544d24503ce34c2ca2481c61440c20401f3901551349140f38d30b289207185103081006cd40785c27aa2692281e71a61651240e30a20610200ba678f0b84f,0x222692281e71a61651240e30a20610201f9c889a48a079c69859449038c288184080766a23f3d96c92a48a079c69859449038c2881840806e7123f3d96c92a281e71a61651240e30a2061020199a48e8b4762b19898b42a190969850d0a86425ab2aa2692281e71a61651240e30a206102017acaa89a48a0,0x9eaaa2692281e71a61651240e30a20610202ba478aa89a48a079c69859449038c288184080a681e2aa2692281e71a61651240e30a2061020279c78aa89a48a079c69859449038c2881840809669e382c14551349140f38d30b289207185103081011d344705828a9a48a079c69859449038c288184080869,0xc288184080de71e2692281e71a61651240e30a2061020359a787cd65b24a92281e71a61651240e30a2061020339c487cd65b24a8a079c69859449038c288184080c6692185868ec563313168543212959551349140f38d30b289207185103081017d65544d24503ce34c2ca2481c61440c20405b4cf1d168,0x3ce34c2ca2481c61440c2040833cd144d24503ce34c2ca2481c61440c20407f38d1f9ecbe6b2d9253491d168ec563313130742a19096a89a48a079c69859449038c288184080f6a2692281e71a61651240e30a20610203ba678b09ea692281e71a61651240e30a206102039a4789a48a079c69859449038,0x349140f38d30b289207185103081026cf3851349140f38d30b289207185103081025cd383891f9ecbe6b2d92551349140f38d30b289207185103081024d44d24503ce34c2ca2481c61440c20408f48d144d24503ce34c2ca2481c61440c20408b44d144d24503ce34c2ca2481c61440c20408740d144d245,0x4405544d24503ce34c2ca2481c61440c2040b33901551349140f38d30b28920718510308102bcd407e7b2f9acb649544d24503ce34c2ca2481c61440c2040ab51349140f38d30b289207185103081029d23851349140f38d30b289207185103081028d13851349140f38d30b289207185103081027d03851,0x5103081032d53c5d65544d24503ce34c2ca2481c61440c2040c750f123c5d65544d24503ce34c2ca2481c61440c2040c338f1759551349140f38d30b28920718510308102fcd3c78792e164a0acaa89a48a079c69859449038c28818408176aa03c3c970b2505551349140f38d30b28920718510308102dd,0x40e358f1759551349140f38d30b289207185103081037d53c5d65544d24503ce34c2ca2481c61440c2040db50f1759551349140f38d30b289207185103081035d759551349140f38d30b289207185103081034d73c5d65544d24503ce34c2ca2481c61440c2040cf58f1759551349140f38d30b28920718,0xc2eb2aa2692281e71a61651240e30a206102075b0bacaa89a48a079c69859449038c288184081ceb9e3c2e13d5d65544d24503ce34c2ca2481c61440c2] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 13 e0 x0) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_40
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_41
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_42
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_43
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_44
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_45
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_46
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_47
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_48
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_49
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_50
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_51
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_52
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_53
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_54
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_55
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_56
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_57
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_58
end W3Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
