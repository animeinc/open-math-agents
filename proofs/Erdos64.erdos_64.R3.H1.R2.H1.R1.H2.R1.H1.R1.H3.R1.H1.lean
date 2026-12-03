import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H3.R1.H1`

Closes all even cubic orders up to `N = 28` avoiding `C4, C8, C16` using 960-bit
bitmask certificate streams (379 words across 57 chunked leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,4),(7,8)]
def x0 : List (Nat × Nat) := [(5,8)]
def r0 : AtlasEntry := (9, e0, x0)
def p0_0 : AtlasEntry := (20, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,14),(15,18),(16,19),(11,10)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 28 17 p0_0 [0x212ba329d2b9532a2a9e064f039e51a320fc29a8922dc266e13c8e8525e6a37351c228c1147b14bb7099b84e23a1365f9acfcd7f8abb62d9b16d8a27a9551f9aff1576c5b362db144f52aae289db04cd827b84348acad8266c13dc21a4565c52bb6159b0af45378151594cbadda9c9890b7099b84f23a149,0xcc4d385080c840709437961e640fcb26b2a1019080e1286f2c3cc81f964d62cc92818940e7806f283cf01f960d854f032781cf28d1907e5aff0a6a8426421384a9bcb4f3227e583f8b32840e420784a3bcb1f320fe5976153c2c9e173cab4645f961fd2bac262eb0a1019080e1286f2c3cc81f964d654257,0x73613bb09e45b95d0b2e85f86c2893d4450ebb865dc39a11dd08f4517e28b5254f11143aee19770e68477423d145f8a2d5943c5770cbb8722931149f96ca72aee19770fd847f14378a1db08d4526d42ec1cd84fe296f14bbb099a9e70aee19770fda4722931149db48f62d4aec19760e6d27228f1147dda4,0x7e59358b324a0625039e01bca0f3c07e5836153c0c9e073ca34641f96bfc28aa1099084e12a6f2d3cc89f960f62cca1039081e128ef2c7cc83f965d854f0b2785cf2ad1917e587f4aeb088bac28406420384a1bcb0f3207e593595095c84ae8ca74ae54ca9aa78193c0e79468c83f0a2a648bc51d760cbb0,0x45f8a2d4953c4450ebb865dc3da11dd08f4517e28b5650f15dc32ee1c8a4c4527e5329cabb865dc3f611fc50de2866c235149b50bb07b613f8a5bc52eec266a79c2bb865dc3f691c8a4c45266d23d8b52bb065d83db49c8a3c451f76933134e142032101c250de5879903f2c9aca8406420384a1bcb0f320,0x296f14bb7099b84cd4f3878a4fda46ed23914988a4eda466d23d8b33dc26ee13914388a1edc266e13357ba4ddd27228f1147dba4cdd266269c284a642534651a472261591094d194691c8985654f2b2795b87c2c12092af1475d832ec1ed84eec27916e5742cba17e130a24f51143aee19770f68477423d1,0xfb08dd8476c233611e8a2fc516a4f709bb84ea2976e133709e64d553c3450e2287ec237611db08cd847a28bf145ab3dc26ee13a8a5db84cdc27993550f122931149f95cb65329cba286d143f611bb08ed8466c23f159ab3a286d143f611bb08ed8466c23f159a8bdc26ee13f8a5bc52edc266e13353b84fe,0x5e28fdc26ee13b7099b84f22d4f451fb84ddc27aea35751db84cdc266c6342f147ee137709db84cdc279169785c36130a24f4d14388a1] = true := by decide +kernel
def p0_1 : AtlasEntry := (21, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,14),(15,18),(16,19),(11,20),(10,18)], x0 ++ [(11,10)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 28 17 p0_1 [0xa74653d94ca8a8923136130a27627ac6d94ca8dda9c96296f51b3a8dd452f8a376c1b360db146c5389663d44cea27c513b6099b04d8a2621c0aa8751ee28f3147f14bed85e6c2f6297e95255143b611cc50cd84781596228edc2728a33709e854588a3b709ca28cdc27a135715aed8d66c6b62b5e84c4f38,0x9e274713c789cca4d1e2712936a658195c5322e89178c8b4255a322d2956baca01e320d08068c834a01f05b94f03a381e3c0e65068f038941b2a9e274713c789cca4d1e2712936a65814c8ba245e322d09568c8b4a55aeb0b8a641d120f190684a34641a528d354483c641a128d190694a34d5329e894f8c,0x65068f038941aea8e078f039941a3c0e2506baa641d120f190684a34641a528d15f6137b09ed84d6c274ea3a3519b3e826f413da09ad04f8a3748a388992468fb09bd84f6c26b613a751f145cd8c345322e89178c8b4255a322d2956baca01e320d08068c834a01b05b94f03a381e3c0e65068f038941b0a,0xd29469a9a232c0c1229e074703c781cca0d1e0712836a5320e89078c834251a320d29468aa501f280f96073c036581c700e22d4c201e500f190684034641a500d859445280f9407cb039e01b2c0e3807116e6100f28078c834201a320d2806caa783d1c1f1e0f32874783c4a1d858444c914f03a381e3c0e,0x694a34d4d1186464914c8ba245e322d09568c8b4a55b5308079403c641a100d1906940360f05993685322e89178c8b4255a322d2956d2a653d129f194e8ca7b2995854f03a381e3c0e65068f038941b5299074483c641a128d190694a34553c0e8e078f039941a3c0e2507496a5320e89078c834251a320,0x586852793c1a0b04824aa645d122f191684ab4645a52ada98403ca01e320d08068c834a01b0782c49b429917448bc645a12ad191694ab695329e894f8ca74653d94cacaa781d1c0f1e0732834781c4a0da94c83a241e320d09468c834a51a2a9e074703c781cca0d1e071283a4b5299074483c641a128d19,0xe3dc66e133651b8fd8261813e28dd228e3dc66c1388992468a371fb84c34274ea3e28bc7b8cdc266c61a32d0a651d128f19468ca3b0985a506e38d09bb84e9d4746a387719b84cd906e38c09bb04f8a3748a387719b04e226491a20dc71a137709d3a8f8a2f0ee337099b1868a651d128f19468ca3b0985a,0x2994744a3c651a328ec2616a51b8fdc261a13a751d1a8] = true := by decide +kernel
def p0_2 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,14),(15,18),(16,19),(11,20),(10,21),(9,17)], x0 ++ [(11,10),(10,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 28 15 p0_2 [0xe4d8e9b1fcea74e553c4bb8e4dc69b8be295b14ae9249564bb8e4dc69a13c4a25252ec39361a6c0fd456ea2b5145c85a95484bb8e4dc69a13c4a2524e3c4ca1f191e84af84b7a323d9447ed5d4ca2f190684a384b1a320d940fe14d5d113283c781a1d0e128625934781aca65178c834251c258d1907e14d,0xc0d3e06c2c3ade7c6f1e36875b478da7c6d9985850e10c03a201a100e25063283e0b730e879f03c781a1d0d1e069f036161d6f3e378f1b43ada3c6d3e36ccc2c1a709761c9b0d361789449eb08078c834201a320d2807c16e55c0e65078f03a781a3c0ea506c2ab8dcca6f1e374f1b478dd4a6d998584bb1,0xd7607ea2bba11ba8ad4517216653a8e6c265d835b09ca28eec2748a335552136132ec1ae84eec278944a49c78c653a12dd194f654ae54ca8a8961e1d0e65078f0343a1a3c0d9496c48961e1d0e65078f0343a1a3c0d9496c4b3025d8f26c74d819ca380712834201d100ce507c16e61d0f3e078f0343a1a3,0xf08078c834201a320d2807896a55c0e65078f03a781a3c0ea506b2ca05e102f1916840b4645a502da957079943e3c1e9e0e8f07a943aeb0b0ba60ba3ebb1ff2e76ca9d3954f0f1439b899770d7607c513bb89b144db9360b2ec1aee2f8a57760b6295d2492aa9b099760d74277613c4a252462b39a119770,0x25a98743cf81e3c0d0e868f034f81acb08170c0ba205a102e2516328b6a61d1f3e0f8f0743a3a3c1d3e0ebac2c2e9869c0ba16bb0bf0e26c2893d6500f08078c834201a320d2806bcab81cca0f1e074f034781d4a0ec2616a61719403c201e320d08068c834a01aeaa90784a3c641d320d190694a34d6500,0x4c3a1e7c0f1e0687434781a7c0d65840b8e05c4a2d0817440b3945b530e8f9f07c783a1d1d1e0e9f075d616174c50e184038601d100d080712831941af30e879f03c781a1d0d1e069f03b0985a985c6100e180744034201c4a0c6506bac251e720f190684a34641a720d3584038601d100d080712831941e,0x63e1d1e650f8f0743a3a3c1d94bebac2c2e98f771eee8f5d46d8a35dc5f2c6d7746cb1b5631305dc35d81f96ca72c201c700e25068403a2019ca0d798743cf81e3c0d0e868f034f81d84c2d4c2e308071c038941a100e880672835d6128f39078c834251a320d39069ac201c700e25068403a2019ca0f12d,0x44a0f08073203c641a100d1906ca235e44b2f0947328bc641a128d19069ac201cc80f190684034641b288f12dc8961e1d0e65078f0343a1a3c0d944eb28961e12ae65078c8b4255a322d944ec489] = true := by decide +kernel
def p0_3 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,14),(15,18),(16,19),(11,20),(10,21)], x0 ++ [(11,10),(10,18),(9,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 28 27 p0_3 [0x3b6c7f3a9d3954f12ee39b71b6e2f8a56c52ba4925592ee39b71b684f1289494bb0e6d86db03f515ba8ad4517216a55212ee39b71b684f12894938f13287c647a12be12de8c8f6511fb575328bc641a128e12c68c836503f851574c4ca0f1e06874384a18964d1e06b29945e320d094709634641f8515324,0xf81b0b0eb79f1bc78da1d6d1e369f1b6661614384300e8806840389418ca0f82dcc3a1e7c0f1e0687434781a7c0d85875bcf8de3c6d0eb68f1b4f8db330b069c25d8736c36d85e25127ac201e320d08068c834a01f05b957039941e3c0e9e068f03a941b0aae37329bc78dd3c6d1e37529b6661612ec79b6,0x1fa8aee846ea2b5145c85994ea3db099760c6c2728a3bb09d228cd55486d84cbb06ba13bb09e25129271e3194e84b74653d952b9532a6a258787439941e3c0d0e868f036525b12258787439941e3c0d0e868f036525b12cc09763cdb1db606728e01c4a0d080744033941f05b98743cf81e3c0d0e868f034,0x1e320d08068c834a01e25a957039941e3c0e9e068f03a941acb2817840bc645a102d1916940b6a55c1e650f8f07a783a3c1ea50ebac2c2e882e8faec7fcb9d32a74e553c3c50f6e265dc35d81f144eee26c5136e6d82cbb06bb8be295dd82d8a574924aab6c265d835d09dd84f12894918acf68465dc35d8,0x61d0f3e078f0343a1a3c0d3e06b2c205c302e8816840b89458ca2da98747cf83e3c1d0e8e8f074f83aeb0b0ba21a702e85aec2fc38930a24f59403c201e320d08068c834a01af2ae073283c781d3c0d1e075283b0985a985c6500f08078c834201a320d2806baaa41e128f19074c834641a528d159403c20,0x879f03c781a1d0d1e069f03596102e3817128b4205d102ce516d4c3a3e7c1f1e0e87474783a7c1d758585d114386100e180744034201c4a0c6506bcc3a1e7c0f1e0687434781a7c0ec2616a617184038601d100d080712831941aeb09479c83c641a128d19069c83456100e180744034201c4a0c6507896a,0x7479943e3c1d0e8e8f07652faeb0b0ba23ddc7bba3d751b628d7717cb1b5dd1b2c6d58c441770d7607e5329cb08071c038941a100e880672835e61d0f3e078f0343a1a3c0d3e076130b530b8c201c700e25068403a2019ca0d7584a3ce41e320d09468c834e41a2b08071c038941a100e88067283c4b530e,0xdb84cdc278944a49c78c651a12cd19476148e44c2b24259a328ec291c89856541e0925c3e160904951283c201cc80f190684034641b288d7912cbc251cca2f190684a34641a2b08073203c641a100d1906ca23c4b72258787439941e3c0d0e868f036513aca258784ab9941e322d09568c8b6513b12258f8,0x8c51d228edc266e134a7b84ddc27c517b709d3a8cdc266a6983cae5ced94ca9d3954f0f143f609bb04f8a276c133609b144db9ec2b7615f14aed8566c2b6295d2492aaf709bb84edc266e13c4a252462b3f611bb08fd4576c233611ba8ad4517216653a8fdc26ee139451db84cdc2748a3355521ee137709,0x6a37451bf6e9bb74ef1476dd3228d9b74d49ee137709d628e91476e133709a49a6069c3c2e1c4d84c2893d5530fd846ec2398a1db08e99866c23a8a1b52ad47ee137709db84e9d466e13355530fd846ec2398a1db08e99866c23a8a1b52ad47ee137709cc51edc274ea337099aa868dd45e628fdc26ee13,0x9f142d29ed277693dc51eda4e451f3693b2b260b505fb84ddc2722abb7099a82cdc26a4a28bfb84ddc276e13228b9b84f2a6aa98371476a2bf749bba4edd266a2b3749d628d596a0bf709bb84edc266a0b3709a8a860cd55d628fdc26ee138451db84cdc2788a3525147fda4eed27b8a3db49cda4e92918,0xa5a82fdc26ee13b7099a82cdc266ab515fb64ddb276d9335159b64fc516aca28ffb64ddb276d93228f9b64f3a62a1a37147451bf649bb24eb1476c93228d9b24d596a0bf709bb84edc266a0b37099a9a60a1c28a37ed237691dc50eda46451b3691b53dd26ee93b7499ba4cc5ee137709c3a8e8d476e1337,0xa60a28dfb2cdd9676cb3228d9b2ceb147b15650c1ad83d5b1e598d2cc7cb1b55b1d628d9636ac9983114758a3f60dbb06f8a376c1b360db146d592306360f46c796634b31f2c6eb146a363658dab2260a28dfb24dd92758a3b6499146cd927915634c1e572d94ca72f611bb08e62876c2336119154fa2d16,0x8a7515664d14347b04dd82708a3b60998a2cd8271124ab2468317b16dd8b7c55bb62d9b16d8ab7d96cab3460d451fb06dd837c51bb60dd628cd836c51b5664c1bd83d7b1d628f9637966357b1a598d9636acc1833b07a763ac51f2c6f2cc6a7634b31b2c6d597305144fd826ec13b6099144cd8279148b52,0xf709bb84edc266e13367b84ddc27454bb7099b84f92c95268d1350b8985fb84ddc27450bb7099b84d499347142e8a17ee137709db84c8a166e135254d1ee137709cc51edc266e13929b3d4376a1bf709bb84ed4b76e13350d9b84d49b3458a2fd8a6ec539451db14cd] = true := by decide +kernel
def p0_4 : AtlasEntry := (19, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,14)], x0 ++ [(8,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 28 14 p0_4 [0xd796345370c9b872110f95ca72b0f19878fbcc6de63fd31a6d8da961333099d96cccb67bd334dd99e9a70b4a99a54f30e698737969e960fcb06aa34a9e61cd30e6f2d3d2c1f960d549b039b09f808dc04776135d81a8a6c27e0237011dd84d7606a26961fa5d3914d6404d202799352ca1954ab970a8545,0x20469023bb01bd08d7706bab3026e07e0437021ddc0d76078140b0be8473603c811a408eec06f4235dc1aeb942794134a09b284f22b2e585e512d2896cb0bc4a8bc3f178d84b5e1f8bc6c252a6819340e6e07e0837041aec0db9bb83a6c19360e6c0790434821aee0d65bb83a6c19360e6c0790434821aee,0x52ece28a6145325d9e2ece5d87845345d9d84f946a388f18478c8d472ee3d351d5d8ebb0776533630f1ca13ca09a504d9427915966eceeee6777325d9e36ce5d87b53346d99f2eec67763e535e51ad28d6ca6bf4989cb09b81f810dc08777035d81e0502c29b85f812dc097770b5d85e2512ccfa11cd80f] = true := by decide +kernel
def p0_5 : AtlasEntry := (20, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,14)], x0 ++ [(8,14),(16,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 28 13 p0_5 [0x1e510d28869b835e58d15dc32ee1c8443ed769ca83c641e3ef31b798ef4c7b3636a504cc826767b333d9ff4cd33667a69c2d2866943cc31a618de587a593f2c9aa8d28798634c31bcb0f4b27e593552ec0eec27e2237111cd84d3606a2bb09f888dc44736134d81a89a597e170e653591134889c64d4b28,0x44b33ea477603c891a448e6c06f5234dc1aeacc0bb81f890dc48737034d81e0502c2fa91dd80f224691239b01bd48d3706bae549e524d2926ca9388acb9697940b4a05b2d2f92a2b0fc5e3e12d587e2f1f094aba065d03bb81fa20dd1069b036e66e0ebb065d83bb01e510d28869b835966e0ebb065d83bb,0x149b38a298514c936789b39361c114d1367e13e51a8e23c611e32351c9b8e4d475363a6c1cd94cd8c3c72a4f292694936549c456599b3b9b99cdcc936789b39361fd4cd13667cb9b19cd8f95d794eb4a75b2baed26272c2ee07e2437121cdc0d36078140b0aee17e24b7125cdc2d361789] = true := by decide +kernel
def p0_6 : AtlasEntry := (21, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,11)], x0 ++ [(8,14),(16,14),(17,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 28 24 p0_6 [0x478a1b109d177073603c52dc8a0d85b6535b29cd94de29fd1a89a9eb8dd81aec0fd9472293b8aeb6ca6b6539b29d44d46d33e629b314ff8a7bb0b5d85f8529a283ddc1aee0e6c078a336168a4f7606bb03f611cc4e5bb035d81fb08e6272db29ad94e6ca66a69e2f946f2cb4241b8534f2cb4241b8534f30,0x14348b72d14668a3ddc5aee2e6c16d2dd83aec1e4a25f09eb7706bb839b01d148f45276130b5176073613d14dc84427291e37706bb839b01e296f45276130b537606bb039b09c8442723c99ffccdfe67bb0b5d85f8529bb835dc1cd80f1426c269c1c78dd81aec0fd9472293b8ae9a2875143dd81aec0fd2,0xec506c2db29ad94e6ca6f14fe8d44d525c6ec0d7607eca3b149dc575b6535b29cd94ea26a3699f314d98a7fc53dd85aec2fc27cf141eee0d770736034519b0bc527bb035d81fb08e6272dd81aec0fd84731396d94d6ca736533535217ca37965a320fc29a7965a320fc29a91806287bb035d81cdc4f14a6f,0x17360b696ec1d760f2512f8525bb835dc1cd80f8a47a293b0985a8bb039b09e8a6e4221393d21bb835dc1cd80d14b7a293b0985a9bb035d81cd84e4221391e4cffe66ff33dd85aec2fc27cddc1aee0e6c068a136134e0e486ec0d7607eca3b149dc574f143b8a1eec0d7607e923450d884e8bb839b01a296,0x3cb2fc2e1cca6a8607965f85c29a99518ca8fe547f0e37871bca8f4b46d4b4a99a54fe5a798734c39bcb4f4b06b2cd81a6c0eec27e0a37051d770d549b03bb09f828dc1475dc35534b0de587e974e4544f2c3f4ba722a2c829a414ebb07b9354cc03143dd81aec0e6e268a5378a1a45b968a33451eee2d77,0xade587e974a8977073603c821a410f7706ba5d81cd84fc046e023dd81ac976073613f011b808f7606726a617616621761b770cbb87bb035d81cd84fc546e2a3a6e1af1a507f283f861bc30de507a5836134b0fe58798634c31bcb0f4b26b26961fcb0f30c698637961e964d55bb0b5d85e454d22a74d8335,0x9515541694304a1be50cf287f2c3cc31a618de587a593566ec1fe586bb0779618d54a25f4ba545bb835dc1cd80f288694434dc1b0b7606bb039b09f888dc4469b03596ec0d76073613f111b888d3606726a83e596f2cbf0b853409537ca99e54fe5a76953cc79a63cde5a7a5836a0f2adf2d6796bf961da5,0x524d2926f283d2c1b8782ccca25a512de5a7a583f8b0be587940b4a05bcb0f4b26babaa04a264a4bd941fcb0d2816f2c37cb1af24dc720131009e804d952ec39361fc02de016ca0b3d495065136525e4a0fe587940b7961be58d7926e390098804f4026ca9761c9b0fe016f00b6505a49ea8f961bcb0fd2e,0xc37805b282cf525c1944d94979283f961e502de586f9e3564804ecdc62013d009b2add87f00bb361bc02d9416927ae2ea0f961bcb0fd2e9517cb0de587a593b299559f2d3ca25a512de5a7a583b0985898547ca0f292694937941e960f82caca49a524de507a583e0b2be587940b4a05bcb0f4b26baf941e,0xcb4f2896944b7969e960e4221626171f283ca49a524de507a58360b2b292694937941e960d82caf961e502d2816f2c3d2c9aabe50794934a49bca0f4b066160b332896944b7969e960ee2c2f961e502d2816f2c3d2c9aaaab812899292f6507f2c34a05bcb0df3c6ac9009d9b8c4027a013655bb0fe01766,0xc50ffa09bd04f6827514b5a099b1c78cd85a6c2f7616bb0be4b25259a134d09ee84fe296ba1378a5b51e90cd85a6c2f7616bb0be4b2524f3466c0d3607bb035d81e290d1486c140b7337069b83ddc1aee0f14268a136966c0d3607bb035d81e292d1496b271a3e586f2c3f4ba545f2c37961e964e4a255e7,0xa336169b0bdd85aec2cd59b074d83eec1d760e943515e6c0d3607bb035d81c84e96485143c8a1ff4137a09ed04ee296b4133639219b0b4d85eec2d7617c9649eb34269a13dd09fc52d7426f14b6a48f19b0b4d85eec2d7617c9649ea468cd83a6c1f760ebb073e3a8af36069b03dd81aec0e4274b1e38a1e,0x48a74b1c3370e9b87ddc3aee1e8a454a7453da29f9b034d81eec0fe29ebb033a3d2123866e1d370fbb875dc3d148a7ce8a7b453f36069b03dd81fc53d76067491e1e70cd85a6c2f7616bb0b3526e0f7706bb83c509a284c82dccd81a6c0f7606bb03c525a292ce59b034d81eec0d76078a4b4525b52c70b1,0x66c0d3607bb035d819d336069b03dd81aec0ce9a3866c0d3607bb035d81d1] = true := by decide +kernel
def p0_7 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,14),(11,21),(12,13)], x0 ++ [(8,14),(16,14),(17,14),(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 28 12 p0_7 [0x451f9caa681a859142fb147b4d35a69fb34d1456acdd09ae84e91473613656314f7616bb0baa29f84f5b6575b2bf14fe6caf553948d0750b6285f228f69a6b4d3f669e28ad59ba135d09d228e6c26cac629eec2d76175453f0a4b6caeb657e29fcd95eaa7279a2a9471963a965f85c29a8cb1d4b2fc2e14d,0x59542f52d754ab8cb5fa5d2a4b2837606bb039b09e284d1427a1656ec0d760734d3ea69b534fc2c473237606bb039b09e284d1427a1656ec2d7617370bc515a28ad55bb075d83cd83cd5bb035d81cd84f14268a1370c8598bb0b9b1de28ed1477a9616ec2d7617370bc515a28ae4aaadd8faec7e6e3f8a3f,0xaa859542f52d754ab8cb5fa5d2a4aa8] = true := by decide +kernel
def p0_8 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,14),(11,21)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 28 27 p0_8 [0x12947a9b9d4df7656bb2b12ea7c2a93d6ec0d7607e923c8a1cc50d85b4935a49fb24f1147d8a3556d24d6927ec93c451f628cd52386d14d68a7bb0b5d85f314f93e14a6d94d6ca736534505d4554b6539b29a282ea2aadb29ad94f8a7f3653a89a9a70c241d528e2516848370a6aa947128b4241b8534f30,0xc4516ace28fb147f6ca6b6539b29e74d4d3c6ec2d761789f0a2524314bdd09ae84e6c2791cca65883a9f314feee7d773fc53f9b0f9cb761ebb0fe29fcdcfd8a7f2d16b132287bb035d81f848d958386ec0d7607eca388a1b2b6ca6b6539b29f44d4f486ec2d761789f0a2524f53f3a9feec2d76162dc4f85,0x5d85f314f93e13e6d94d6ca73653c505d4554b6539b29e282ea2aadb29ad94f8a7f3653a89a9a70c641d528e65168c83f0a6aa947328b4641f85352307146d8a37bb8b5dc5cd82f32996a6ec1d760fe13d6228fd456ea2bdb29ad94e6ca7b1367a8fdd47fb6375b1bcd8dce553c7a8add457b6535b29cd94,0xfcdcfd8a7f2d16b136287bb035d81f848d958386ec0d7607eca3e8a1b2b6ca6b6539b29f44d523c6ec2d761789f0a24f4f5373a9beecad765625d4f8552947a9f9d4ff7616bb0b16e27c2893d6ec0d7607e92388a1ec50d85b4935a49fb24f914798a3556d24d6927ec93e451e628cd4f386d14d68a7bb0b,0x305146c8a37bb8b5dc5cd82f32996a6ec1d760fe1496628ed4566a2bdb29ad94e6ca7b1365a8fcd47fb6375b1bcd8dce55485a8acd457b6535b29cd94c4516aca28f9147f6ca6b6539b29e74d4d486ec2d761789f0a24f4314bdd09ae84e6c2791cca65883a9f314feee7d773fc53f9b0f9cb761ebb0fe29,0x759373c4d9f54cd1367e13d72d7f283e941f65aff74e543008a4ce0e7f4739b09dd84f20e690737a39b5045267073fa39cd84eec2790734839bd1cd94383b241df28ef2876943b651dee564483be51de50ed2876ca3bdcacb2ec78b63c931a2d8d759773cad9e54cd2b67613d72c7f28be945f658fe74e53,0x3d0b0b7656bb2b9b95e282d1416aadd85aec2e6e178a2b45159a9a70a965ce58ea947e170a6a72c754a3f0b853553008a4ce2e7f5739b09dd84f22e691737ab9b5045267173fab9cd84eec27917348b9bd5cd9438bb245df2aef297694bb655dce56448bbe55de52ed2976cabb9cacb26c78f63e931a3d8d,0x70316ec2d7617370bc515a28acd9bb1f5d8fcdc7f147e8a3f8a857c274a9a37706bb839b01f508da8474120b2b7716bb8b9b05f50ada8574924b51ac8ddc1aee0e6c07d4236a11d0482cadd81aec0e6c278a134509b0b7616bb0b9b85e28ad14566add81aec0e6ca78a534529ba7c2cc5d81cd84f14268a1,0x3bb81e288d14478140b0bd4c73603bb01ba98ec2bae299cdcceee66c533593ce1730b3985f32ae895712c3f4ba549730b3985f32ae895712c3f4ba5498506ee0d77073603ea31b518ec2915d2ee0e6c07d4636a31d8522ba4651f328e894712cbf0b8535cca3a251c4b2fc2e14d4d8ceec678a334519ac9a,0xf44c6ab635d75dcf0b67913342d9d84f53380540c4f064c837641f650f590744a35641f8539f9839b01dd80f14068a037cc1b2a6e077703c511a288f0281617a98e6c0776037531d8575c5339b99ddccd8a66b291c02a0623832241b920f9287a483a251a920dc29cfcc1cd80eec078a034501be60d95370,0x8d9438b32459f2acf296694b36559cc56448b3e559e52cd2966cab398acba6c7af639131abd8d75d373d4d9f44cd5367e13d50e022833831fd18e6c077603c831a418de8c6d411419c18fe8c73603bb01e418d20c6f463650e0cc9067ca33ca19a50cd9467b159120cf946794334a19b28cf62b2ebb1ead8,0xcdcaf14168a0ba8944d9bb2b5d95cdcaf14168a0ba8946ca6ca9a37706bb839b01f518da8c791b0ae977073603ea31b518f23615d2728fb94712cba251f85c29aee51c4b2e8947e170a6a6c677633c519a28cd6553808a0ce2c7f5639b01dd80f22c691637ab1b5045067163fab1cd80eec07916348b1bd5,0xb65f4ba544d5044b2ea597e170a689b869b035d81eec0e6c17e0637031dbb0d6972d38969d4b4f31e698f3b0b2ae58712c3a961fa5d37951553112cba965f85c29a26e1a6c0f76072ec39b05f808dc046bb035a4cb4e25a752d3cc39a61ce42ca9961c4b0ea58739f4ba54525b2f85c29a6a60e5bb2b5d95,0x25b2c2da9960654112c3a961fa5d2a2a941f2c8f292694936591f05b912c3a961f2d2f2816940b65a5b2a25a752d3e585e512d2896cb0b6a619112c3a961fa5d2a2c2812687bb035d81a6c0e6c17e2637131c9b0d69a54b92a5e502d281789449aaaa0cd81eec0d760726c3f111b888d3606b4dd83aec1e4,0x336069b03dd81aec0d699b0b4d85eec2d7617ea3b751dce57925866c2d3617bb0b5d85fa8edd477395e3d609a0bdd05ae82f14168a0bc4ac558d5844b0ea587e974a8aa507cb23ca49a524d9646c16e44b0ea587cb4bca05a502d9696c28969d4b4f9617944b4a] = true := by decide +kernel
def p0_9 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,21),(11,14)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 28 22 p0_9 [0x6bb0388a1fb28f14268a136e51a8c8d47b6535b29d14ae6ca751356114e86664333dd85aec2e18a7e14a51a8c8d47b6535b29d14ae6ca7513538d1bb035d81fa58f1427c533a6a1d8564bb03f4b1e284f8a674d43b0ac912879383ae51e120d0906e14d64e0eb94784834241b8535ecb3b659d228d54f30,0x8a1fb28f14268a136e53a8c9d47b6535b29d14ae6ca751356114e86664333dd85aec2e18a7e13e53a8c9d47b6535b29d14ae6ca7513538d1bb035d81fa58d1427c533aea1d8564bb03f4b1a284f8a675d43b0ac932879783ae51e320d1907e14d65e0eb9478c834641f8535ecb3b659d628d552301130f76,0xba54537639b85f824dc12791354dc2fc126e093c89a9c989cb1c258fc2e14d0914ce0a797634bb1a6c2e6e17770bc829a414ebb066ccbb1a5d8da4c79263c5b1a2d8d9597734bb9b24cf2e678bb345d9d84f49b0b9b85f82cdc1675763554dc2fc166e0b3abb1aaa72d7096bf4ba5453301330f7606bb039,0xa2b45159a9a70a980e2a7936349b1eec2d7617370bc8a9a454e9b066cc9b9a4dcfd266e933c4d9a26cfc27add85aec2fc566e2b3a9b1aa97617e2b37159d4d8d554304e58e12c7e170a68f7469b0bfbb1bdd8d7617370bc839a41cdbb06ac4d81aec0e6e873613c891a448dbb86bac255a12af12d7396bf4,0x7e8a3fb89c4e95346ee0d77073603ea11b508e8241656ee2d7717360bea15b50ae92496a3591bb835dc1cd80fa846d423a090595bb035d81cd84f14268a13616ec2d7617370bc515a28acd5bb035d81cd84f14268a1350f8598bb039b09e284d1427a1616ec2d7617370bc515a28afcaaadd85aec2e6e178,0xb7606bb03f671e450d84f3850c2c8617196b8655c25afd2e95250c2c8617196b8655c25afd2e9525941bb035d81cd84f14268a13b0b2b7606bb039a29f514da8a7a1623591bb035d81cd84f14268a13b0b2b7616bb0b9b85e28ad1456aa69c3760ebb07316ec2d7617370bc515a28acd9bb1f5d8fcdc7f14,0xa1b450d9ab07044d1c9b8f7616bb0b89b1f8a4dc52791366ec2d7617917348b9e9b8d55bb0f5d87ce5afd2e95150e09d4398a1eec0d76071d43f491a284e42d44c51c8a6f6926b4938c51fb24cd5bb035d81fb38f6286c291c11a871143dd81aec0e1a87e923c509c85a888a3914ded24d692708a3f6499a,0x4f2896944b84a9b52eb0ba82258772c39cb5c25afd2e9515ca0e7d0794934a49c3a0f82dc8961dcb0e7287940b4a05c250d7512d3b969ce54f2896944b84a9b52cb88961dcb0e72d7096bf4ba5456506ec0d760672dd81aec0e6c278a134509a464331666ec2d7617370bc52da296db2aadd85aec2e6e178,0x336069b03dd81aec0d89f4537a29ed14d68a708a3949b1ec04d85eec2d76178a1b450de6562ac6b02258772c39cb5c25afd2e9515ca0e7d0794934a49c3a0d82dc8961dcb0e7287940b4a05c250d6512d3b969ce5] = true := by decide +kernel
def p0_10 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,21),(11,22),(12,13)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(10,14),(11,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 28 16 p0_10 [0x1143f6519c9e68dd81aec0e6c678a334519ac62321666ec2d7617370bc50da286d32b2dd8daec6e6e378a0b4505aa9c68a4b1c658e6597e170a689957996b4cb5f25ae92d7196bf4ba548bb83b741cd80f22869143c8b0976076ec39b05f828dc14672b761cd82fc146e0a339353149638cb1ccb2fc2e14d,0x68e9b1b4d8f7636bb1b9371cdc6f22a69153566ec0d760726c3f151b8a8ce4bb039361f8a8dc54672a1a1ba87bb035d81cc50fd9478a334519ec50da8d8a3db29ad94f8a773653a8aab7606bb0398a1fb28ce52343350f7606bb0388a1fb28f14668a33c8a1b519147b6535b29f14ee6ca751556ec0d7607,0x961b0b25a749538ca9e512d289732d36a5d8192c3a4b5c65ae6587e974a8aea0dd83aec1cd5570b2b85d25aeb957b96bf4ba549570b2b85d25aeb957b96bf4ba5497506ec0d76073633c519a28ce42cadd81aec0e68a7d4536a29f84e96646ec0d76073633c519a28ce42cadd8daec6e6e378a3b451daaac,0x3a66c0d3607bb035d81d229ce923866c0d3607bb035d81d229ce8f3864b0e92d7196b9961fa5d2a2a741c7a0f292694939941b05b992c3a4a1c650f2816940b9961aeb25a749538ca9e512d289732d36a617185064b0e92d7196b9961fa5d2a2a741c7a0f292694939941f05b992c3a4a1c650f2816940b9,0xcd81a6c0f7606bb03] = true := by decide +kernel
def p0_11 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,21),(11,22),(12,15)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(10,14),(11,14),(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 28 11 p0_11 [0x4392c9c944d0e06bac381c4a0e928725939289a1c0d62ccc241c480e9d0725839281a120d8584838945d258e4a5e848370a6b0e271293a4a9c960e4a068713f8b330e0f1287a4a3c965e4a2e8707616122e2507496b9283a122dd2a2c2628b8c381c4a0e928725939289a1c0d7584838945d258d0906e14d,0xa0e928725939289a1c0da584838945d258d0906e14d72c0e380748039281c900d9607816a4480e9d0725839281a120f12c2ca6396071c03a401c940e4806cb03c0b5224074e8392c1c940d0907896561309bb3c229a114f1b673773c099dbb0f76168db34a29a8f94179263add1b282d54e4c61c0e250749,0x30e071283a4a1c964e4a2687036a6120e24074e8392c1c940d09074924b728d0c381c4] = true := by decide +kernel
def p0_12 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,21),(11,22),(12,18)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(10,14),(11,14),(12,13),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 28 11 p0_12 [0x93a4a1d944d1e06bac781cca0e4b274943b289a3c0d62ccc641cc80e4b074e83b281a320d858c839945d258eca5e8c83f0a6b1e27329392c1d254eca068f13f8b331e0f328792cbd251eca2e8f07616322e6507496bb283a322fd2a2c2628b8c781cca0e4b274943b289a3c0d758c839945d258d1907e14d,0xa0e4b274943b289a3c0da58c839945d258d1907e14d72c0e78072503a401d900d9607816a4c80e4b074e83b281a320f12c2ca6396073c039281d200ec806cb03c0b5264072583a741d940d1907896561309bb3c229a114f1b673773c099dbb0f76168db33e2ba8f94179663add1b282d54e4c63c0e650725,0x31e07328392c9d250eca268f036a6320e64072583a741d940d19074924b728d0c781cc] = true := by decide +kernel
def p0_13 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,21),(11,22),(12,19)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(10,14),(11,14),(12,13),(12,15),(12,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 28 11 p0_13 [0xb33e82790134809d770de827b1626991c0239b01f808dc0475d836011b2be82790134809d770de827b1617d04f20269013aee1bd04f62ba72639956ccabd3d5a9eaec95792c3f4ba549a58b52c5dbb0e6e37e02370119c94b176ec39b8df808dc046726a639637945b4a2db2c6f32aaca2da516d96379955,0x60de8c6cae519e50cd28675dc36519ec575aec35761eec0f946794334a19b28cf62c4b761fd04e6c3790134809bd04ce5f4139b0de404d2026f413395d305b435ba1e962d4b17371bf031b818edd86744ba1cd14fc146e0a3aee1b2b2ec697639b15e414d20a75d83355931c0239b01f808dc0475d836011,0x252c62963f0b85385b43b761fd0ce6c3790334819bd0cce984c7d18e6c077603c831a418ebb06f463654d80eec0790634831d7] = true := by decide +kernel
def p0_14 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,21),(11,22),(12,20)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(10,14),(11,14),(12,13),(12,15),(12,18),(12,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 28 11 p0_14 [0xb33ea2791134889d370dea2731626991c223bb01f888dc4474d836111b2bea2791134889d370dea2731617d44f22269113a6e1bd44e62ba72839946cca3d3d1a9e8ec94792cbf0b8539a5ab52d5d9b0eee37e22371119c94b5766c3bb8df888dc446726a8396b7941b4a0db2d6fb2aaca0da506d96b7d955,0x60deac6cae559e52cd29674dc36559cc575a6c35361e6c0f956794b34a59b2ace62c4b361fd44eec3791134889bd44ce5f513bb0de444d2226f513395d405f4359a1e96ad4b57771bf131b898ecd867449a1dd14fc546e2a3a6e1b2b26c69363bb15e454d22a74d83355941c223bb01f888dc4474d836111,0x252d6296bf4ba5485f43b361fd4ceec3791334899bd4cce98507d58e6c077603c8b1a458e9b06f563654d80eec07916348b1d3] = true := by decide +kernel
def p0_15 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,21),(11,22),(12,21)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(10,14),(11,14),(12,13),(12,15),(12,18),(12,19),(12,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 28 21 p0_15 [0xdc0f14468a23c0a0585ea639b01dd80dd4c7615d714ce6e67773362999c9ea8918588c2ec9568cabc961fa5d2a4918588c2ec9568cabc961fa5d2a4c2837706bb839b01f518da8c76148ae977073603ea31b518ec2915d3328ec9468ca3c965f85c29ab251a328f2597e170a6a6c677633c519a28cce4d54,0x694336519ec4e594334a19b28cf62729aa02a06378336419320f190764a34ca1a320fc29cfcc1cd80eec078a034501be60d953703bb81e288d14478140b0bd4c73603bb01ba98ec2bae299cdcceee66c533394950150319c19920c89078483b251a250d0906e14e7e60e6c077603c501a280df306ca9b81d,0x7603c8b1a458deac6bae9b1b4d8f1ec7326347b1b2a936649b3c4d9f64cd1367e13d72acf296694b36559cc4e594b34a59b2ace6272a2a045067063fa31cd80eec0790634831bd18d8822833831fd18e6c077603c831a418de8c6baa5b192d8f16c7b26345b1b2a97664bb3cad9e64cd2b67613d728cf286,0xd9534d4c2ab7616bb0b9b85e28ad145711089b37616bb0b9b85e28ad1457953638d1bb835dc1cd80fa8c6d463c8d8574bb839b01f518da8c791b0ae9b94792cb4e51d928fc2e14d64b2d394764a3f0b85353633bb19e28cd146672b2a045067163fab1cd80eec07916348b1bd58d88228338b1fd58e6c07,0xd6a54d52a772d3c969e63cd31e7616e6a5ad52d772c3c961fa5d379512ec0f7607360bf031b818edd8672dd81cd82fc0c6e063b7619cac98c965d4b2fc2e14d6a54d52a732d3c969e61cd30e7216e6a5ad52d732c3c961ce7d2e9516ec0e5d87360bf011b808d7606729761cd82fc046e0235d819cb4be17,0xa288d8a078120a05b9bb835dc1f308e6c06c5136611cc5a5bb035d81fa84e6c26ea1388aea470dd81aec0e6e078a232281e0482816e6ee0d7707cc239b019144d984731696ec0d7607ea139b09ba84e22ba79c37416ba0b9b05e282d1416d1c4ac569bb035d81cd04fa826d41388ae9a70c965d4b2fc2e14,0x6a5ad52d792c3f4ba549a96b54b5e4b0fd2e9526141a54bca05a502f62b1c4a24d96506ec1d760f2512e97d2e9523541bb035d81cd82ce5ba0b5d05cd82f14168a0b58e27626cb1c37606bb039b059cb7606bb039b81] = true := by decide +kernel
def p0_16 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,21),(11,22),(12,22)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(10,14),(11,14),(12,13),(12,15),(12,18),(12,19),(12,20),(12,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 28 16 p0_16 [0xc519a28cec2cadd81aec0e68a7d4536a29e84e8d646ec0d76073633c519a28cec2cadd8daec6e6e378a3b451daa9ab09cb1dcb2e92c7e170a68f747f7637bb1ddd8e6e17e0d37069f44d8bb839b01e470d23876e83c8b097607360bf071b838edd86729b05f838dc1c76ec33959313963b965d258fc2e14d,0x66a1eec0d76074d43f4d1e284f2287a16a3228f69a6b4d3a451fb34c45366add81aec0fd9c71143393d61bb035d81cd84f14268a1348cc742ccdd05ae82e6c178a0b4505a2555bb0b5d85cdc2f14368a1b353961530b2985d32af32d7496bf4ba549530b2985d32af32d7496bf4ba5497506ec0d76073633,0x1d250d8592d39ca9e512d289772d3a4a9b52ec0c961ce5aee587496bf4ba5457506ec1d760eb2e9b1b4d8f7616bb0ba9b1f8b4dc5a66cdd81aec0fc5c6e2e393619c97607e2e37171c9b0ce54583750f7606bb03aea1fa68d1427b143d0b51b147b4d35a69d628fd9a6229b356ec0d7607ece398a19ca4b0,0x9bd04f6826b4138451ca4d8f3866c0d3607bb035d81e285d142e7469c32587396bb961d25afd2e9514fa0f29269493b941d3a0d82dcc961ce50f2816940bb961d250d7592d39ca9e512d289772d3a4a9b530b8c2832587396bb961d25afd2e9514fa0f29269493b941d3a0f82dcc961ce50f2816940bb96,0x19b034d81eec0d760674fa] = true := by decide +kernel
def p0_17 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,17),(16,19),(17,20),(10,21),(11,22)], x0 ++ [(8,14),(16,14),(17,14),(10,11),(10,14),(11,14),(12,13),(12,15),(12,18),(12,19),(12,20),(12,21),(12,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 28 23 p0_17 [0xca25a512d7606cb0bc4aeb9417940b4a05b282f12aa726260873703bb81f810dc08630435d81e05a974239b01dd80f204690235dc1d0482ccc34260873703bb81f810dc08630435d81e05a574239b01dd80f204690235dc1d0482ca9d09d284f282694131d09e4585250ba585e512d2896250bc4ac9a9831,0x68bb3b09ea57162b8bd645e522ed2d6ac8b4a45a92a7891e3e846bb839b01dd80f204690237a11b0977073603bb01e408d2046f423617284f282694136509e44e554c2e84f94274a139b01dd80f282694136509b517427ca13a509cd80eec0794134a09b284d94a50be585e512d2896bb036585e2575cb0b,0x77703f021b810c608781692ee0ee8473603bb01e408d20474120b2a74274a13ca09a504c742791614942e9617944b4a258942f126ab2624b6625b3cbb9e2ecf28a6977345d9d852925b312d9e5dcf176794534bb9a2ecec27a84518228f2ec78b635d85e298d2ec68b636e496cc4b679773c5d9e514d2ee,0x9a09f504da8274988b537416ba0b9b05e282d1416aa6aa1a70f0b85345d0b5285aec0f7607cb0bca25a512d9617893a2ec0f7607f433c819a40cedd86f433657286f2836941b650de655574c785c29a9821aec0e6e077703f021b810c6087816a2ee0ee8473603bb01e408d20474120b330d09821aec0e6e,0x360d8a16ac49e1f2d6ea686cb5b5d50e0f386e82d7417360bc505a282f12895a6e82d7417360bc505a282f12895a6ec0d7607370bc515a28af9acd3a5d60d586e82d7417360bc505a282d55bb035d81cd8cf14668a33b0af37606bb039b19e28cd146761ca9caca8dd05ae82e6c178a0b4505aab7606bb03,0xe2e129704ab41c5ba5458506ec0d760672dd81aec0e2287ea139b09ba84e22d4dd85aec2f8a17370b6285f66b2ac7b437606bb0388a1fa84e6c26ea1388b4b7616bb0be285cdc2d8a1759555ce088a3da59ad2cf8a17ecb3c515a28ae9146acdd81aec0fd2c74d435d58e088a3c931a498f8a17370ba9b1d,0xa16ac4be1f2d6ea686cb5b5d50e123844b0e2507838b84a5c12ad0716e95244b0e250782438481c1d0c258682436244b0e250782438481c1d0c2586824362658195044b0e2507838b84a5c12ad0716e95144b0e250782438481c1d0c258682436644b0e250782438481c1d0c2586824366619112c38941e0,0x9704ab43c5fa5458506ec0d760672dd81aec0e6287ea139b09ba84e22d4dd85aec2f8a17370b6285f66b2ac93437606bb0398a1fa84e6c26ea1388b4b7616bb0be285cdc2d8a1759555ce098a3da59ad2cf8a17ecb3c515a28aeb146acdd81aec0fd2c75d435d58e098a3cb31a598f8a17370ba6c1d4d8d8,0x9c9b0f0f67137343d9f84f543844b0e6507878b8ca5c12ad0f17e95244b0e650786438c8184b0e0e8686436244b0e650786438c8184b0e0e86864362658195044b0e6507878b8ca5c12ad0f17e95144b0e650786438c8184b0e0e8686436644b0e650786438c8184b0e0e86864366619112c39941e1e2e32,0x58739430961c7d0f2816940b83a1b330c88961ce5ac25871cab8255fa5d2a2c2837606bb03396ec0d76073413ea09b504ec3116a6e82d7417360bc505a282f33293659a1bb035d81cd04fa826d413b0c45a5ba0b5d05cd82f14168a0bacaaae70b1c09497bb035d81f2d2f2816940b4d81b2d2d798133409,0x6ee0d7707c533a299cd80d8a66d27ae37416ba0b9b05e282d14175194e4568d5c5ce1bb035d819ca2587396b0961c72ae0957e974a92258739430961c7d0f2816940b83a1b12258739430961c7d0f2816940b83a1b132c0ca822587396b0961c72ae0957e974a8a258739430961c7d0f2816940b83a1b322,0xb03396ee0d77073603c4a25a9bb835dc1fa84ed42736037509c45b92686ee0d7707ea13b509cd80dd427116e3da1bb035d81cd81d75ba0b5d05cd82f14168a0ba8e46526cb2e1b14698a3db35ad9afd4d7366b7535da559bb835dc1f14ce8a6736036299b4a4b86451a228f6cd6b66bf535cd9add4d76956,0xf146e6e36c51b566628d3147b4535a29c628fd8a6c6a347519b1ea892e3114688a3dd8daec6f8a37371b628dab3114688a3da29ad14e1147ec53989b1ea87ae319568cab9255c32ad2587e974a9319568cab9255c32ad2587e974a930a0c9b1a4d8f770ebb87e587c4d8e6c0fe2d371699b2ea06ae37606b,0x1bb035d81af326e69373c499a24cf0f67137343d9f84f945c6628d3147bb1b5d8d] = true := by decide +kernel
def p0_18 : AtlasEntry := (20, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,11),(16,14)], x0 ++ [(8,14),(9,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 28 12 p0_18 [0x9990ccd1a678d336199a528b6610f31099a3ccf1e664f332199a34cf1a66c3333d01b8c1b061b0bc809a404de58e99889aac983281f610f308698431281e940fca0681613b08da507dc23ea11b508de507a583f2c1aa884a69e53c8a45c2614d06c2f202690134cf06226aec09e284d14279151785c28945,0xf709bb84da5878a134509e454906c303619942f4a178944f95ca746280ca0798434c218940f4a07e503c0a0584650bcc25a612c4a17a50bf285e2512cca300210627832129a794f2291709853545b30879884cd1e678f3327] = true := by decide +kernel
def p0_19 : AtlasEntry := (20, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,11),(16,19)], x0 ++ [(8,14),(9,17),(16,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 28 26 p0_19 [0x21dd80d2086db835e58d15dc32ee1c8443e5729cac3c661e3ef31b798ff4c7bb636a584ccc26767b333d9af4cd3b667a69c2d2866943cc31a618de587a593f2c9aa8d28798634c31bcb0f4b27e593552ec0fc04776137011ed84db606a2f011dd84dc047b6136d81a89a597e170e651590134809e64d4e4c,0x3db29d44d46d33e629b314ff8a7bb0b5d85f8529a283ddc1aee0f6c078a336168a4f7606bb03f611cc4e5bb035d81fb08e62729b298d94f6ca66a69e2f946f2cb4241b8514f2cb4241b8514f3064522e130a6aba065d03f041ddc0dc106db036e76e0ebb065d83c821dd80d2086db835976e0ebb065d83c8,0x14dc84427291e37706bb83db01e296f45276130b537606bb03db09c8442723c99ffccdfe67bb0b5d85f8529bb835dc1ed80f1426c269c1c78dd81aec0fd9472293b8ae9a2875143dd81aec0fd2478a1b109d17707b603c52dc8a0d8536531b29ed94de29fd1a89a9eb8dd81aec0fd9472293b8aea6ca6365,0x334a1e608fe58698237961e964d65db036d81f828eec26e0a3aee1aa9b607e0a3bb09b828ebb86aa6965bcb2fc2e1cca89e597e170e654590534829d760f726a89806287bb035d81edc4f14a6f14348b72d14668a3ddc5aee2f6c16d2dd83aec1e4a25f09eb7706bb83db01d148f45276130b517607b613d,0x29b298d94f6ca66a6a424607965f85c28a04a1be50cf287f2c3b4a1e628d3146f2c3d2c9b507946f9633cb1fcb2ed2c6f2cbf0b8544bb83db01e410d2087bb835d2ec0f6c27e0237011eec0d64bb03db09f808dc047bb03392ec2f202799313510f2cbf0b851532831941fc10fe506f0437941e960da9694,0x426c269c1c90dd81aec0fd9476293b8ae9e2877143dd81aec0fd2468a1b109d17707b603452dd8a0d8536531b29ed94de29fd1a89aa4b8dd81aec0fd9476293b8aea6ca63653db29d44d46d33e629b314ff8a7bb0b5d85f84f9e283ddc1aee0f6c068a336178a4f7606bb03f611cc4e5bb035d81fb08e627,0x9aab7616bb0bc829a414edb066aa1806287bb035d81edc4d14a6f14348b72d14668a3ddc5aee2f6c16d2dd83aec1e4a25f0a4b7706bb83db01f148f45276130b517607b613d14dc8442727a437706bb83db01a296f45276130b537606bb03db09c8442723c99ffccdfe67bb0b5d85f84f9bb835dc1ed80d1,0xaec1de5963552897c2e1516ee0d7707b603c821a410db706c2dd81aec0f6c27e0237011b6c0d75bb035d81ed84fc046e0236d819c9aa0dd85aec2cc42ec36ee19770f7606bb03db09f828dc1476dc35e34a0fe507f0c37861bca0f4b06c26961fcb0f30c698637961e964d64d2c3f961e618d30c6f2c3d2c,0x96f2c3d2c9acaca812899282f6507f2c34a25bcb0df2c6b49009cdb8c4027a013654bb0fe01736c37805b282cf52541944d94179283f961e512de586f9635a4804e6dc62013d009b2a5d87f00b9b61bc02d9416927aa3e596f2cbf0b85455505a50c1286f9433ca1fcb0f30c698637961e964d59f2cbdd83,0x18804f4026cab761fc02eed86f00b6505a49eb0b283e596f2cbf0b8545f2c37961e964eea75567cb0f2896944b7961e964ee271626151f283ca09a504de507a583e0b2b282694137941e960f82caf961e512d2896f2c3d2c9acbe50794134a09bca0f4b06e1e0b332896944b7961e964f42c2f961e512d28,0xaca09a504de507a58360b2be587944b4a25bcb0f4b26aaf941e504d2826f283d2c198582ccca25a512de587a59390b0be587944b4a25bcb0f4b26aaaac04a264a0bd941fcb0d2896f2c37cf1ab2402776e31009e804d956ec3f805ddb0de016ca0b3d496065136505e4a0fe587944b7961be78d592013bb7,0x684db427f14bdd09ae84de296d47a43b616db0bdd85aec2f92c9493cd1db036d81eec0d76078a434521b0502dcedc1b6e0f7706bb83c509a284da5db036d81eec0d76078a4b4525ae9c68f965bcb2fc2e1517cb0de587a5939a8d569f2c3ca25a512de587a593988c5898587ca0f282694137941e960d82c,0xd7607213a5d21450f2287fd04de827714b9a098d04cd8e4876c2db617bb0b5d85f25927aed09b684fe297ba135d09bc52da923c76c2db617bb0b5d85f25927a91a3b60edb07dd83aec1cf8ea2bed81b6c0f7606bb03909d2e78e287b143fe826f413a8a5cd04c68266c71e3b616db0bdd85aec2f92c9497,0x81aec0ce8f4848e1db876dc3eee1d770f45229f3a29ed14fed81b6c0fe29fbb035d819d247879c3b616db0bdd85aec2cd4db83ddc1aee0f14268a1320b73b606db03dd81aec0f14968a4b3976c0db607bb035d81e292d1496d4b9c2e68ed85b6c2f7616bb0b3576c1db60fbb075d83a50d457db036d81eec,0x1db036d81eec0d760674ed81b6c0f7606bb033a68e1db036d81eec0d760745229d2e70edc3b6e1f770ebb87a291529d14f68a7f6c0db607f14fdd] = true := by decide +kernel
def p0_20 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,11),(16,20),(19,21),(19,14)], x0 ++ [(8,14),(9,17),(16,14),(16,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 28 10 p0_20 [0xf339e29e24cd126693b33e43b0c1d87a50bc4f9512e539316198434c218940f4a07e503c0a0585984b4c258942f4a17e50bc4a25996c23ea119b08da846f283d2c1f960d756606610d30862503d281f940f0281615b08fa8466c236a11bca0f4b07e5835d5b84f14266e134509e45656c0b3605f85c28955,0xa799c43cc21e64f339e29e3ccd1e668f73f09f21dc60ee32931d228f24c75ee34931a404fdca66c61e2dc278a133709a284f22b2cf99dbdccdee64] = true := by decide +kernel
def p0_21 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,11),(16,20),(19,21),(19,22),(12,15)], x0 ++ [(8,14),(9,17),(16,14),(16,19),(19,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 28 10 p0_21 [0x50d9a48c427474a1da50f14b669439141b0bdca6ee53b7299b94de29fd1a89a9eb8f651bb28ed9466ca39149dc575ee537729db94cdca751351b4cf98a6cc53fe29f85c36130a534507e8437421da10f146668436168a4fd846ec23b6119b08e6272f611bb08ed8466c23989cbdca6ee53b7299b94cd4d3c,0xd856d292897c2e1b0984f568a33451fb84ddc276e133709bc52f22d4b4539a29fc2e1b0985129291e3d846ec23b611e296cd847a293b0985a9ec2f7617db0bcd85f21109c8f267ff337f99f85c36130a53c086e043b021e284cc086c269c1c78f651bb28ed9466ca39149dc574d143a8a1fa48dd2476923c,0x18a1fb04dd8276c13c5299b04de286916e5a28cd147ec2b7615db0ac] = true := by decide +kernel
def p0_22 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,11),(16,20),(19,21),(19,22),(12,17)], x0 ++ [(8,14),(9,17),(16,14),(16,19),(19,14),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 28 12 p0_22 [0xb08fa846d423c941e960d95ee137709e284d1427f943c8b0bdc26ee13c509a284ff287915d7b02dd817e170a2544ec0bf0b8512a272207046c8232411e6c0fd836ec1bf011b808e6274e1b1e498d24c748a369b1b0a83678d334699cd14c936692a0d9e34cd1a67345324d99ebd85eec2fc829a414cd4d44,0x13c509a284de587915d3b84f14268a137961e4575ec0b7605f85c289516610d30862503d281e0502d4f611bb08fa846d4237941e960d85ee137709e284d1426f2c3c8ae9dc278a134509bcb0f22baf605bb02fc2e144a8a888f611bb08fa846d423c941e960d99ee137709e284d1427f943c8b134c8f611b,0xa503c0a05b99283f611bb08fa846d4237941e960d859283f611bb08fa846d4237941e960d9946056c1cb60fe170a28ca175f032f81fe58ef946250bf0b8752aca7b193d8e9b073d83c829a414f7b066ab220ca175f032f81fe58ef946250bf0b8752b4a3b191d8e9b071d83c829a414f3b066aaa23dc26ee,0xcc21a610c4a07] = true := by decide +kernel
def p0_23 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,11),(16,20),(19,21),(19,22),(12,18)], x0 ++ [(8,14),(9,17),(16,14),(16,19),(19,14),(12,15),(12,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 28 10 p0_23 [0x491a286c427474a1da50cd2868a5bb141b0bdca6ee53b7299b94de29fd1a89aa4b8f651bb28ed9466ca3b149dc575ee537729db94cdca751351b4cf98a6cc53fe29f85c361309f3c507e8437421da10cd0868a336178a4fd846ec23b6119b08e6272f611bb08ed8466c23989cbdca6ee53b7299b94cd4d48,0xd856d292897c2e1b09852568a33451fb84ddc276e133709bc52f22d4b4539a29fc2e1b0985127a7a43d846ec23b6119b08d14b7a293b0985a9ec2f7617db0bcd85f21109c8f267ff337f99f85c361309f3c086e043b0219810d1426c269c1c90f651bb28ed9466ca3b149dc574f143b8a1fa48dd24769233,0x18a1fb04dd8276c133609a294de286916e5a28cd147ec2b7615db0ac] = true := by decide +kernel
def p0_24 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,11),(16,20),(19,21),(19,22),(12,20)], x0 ++ [(8,14),(9,17),(16,14),(16,19),(19,14),(12,15),(12,17),(12,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 28 12 p0_24 [0xb08fa846d423c941e960d95ee137709e284d1427f943c8b0bdc26ee13c509a284ff287915d7b02dd817e170a2514ec0bf0b85128a72807046c8232411f6c0fd836ec1bf011b808e6274e5b1e498d24c748a36db1b0a8b678d334699cd14c9b6692a2d9e34cd1a67345326d99ebd85eec2fc829a414cd4d50,0x13c509a284de587915d3b84f14268a137961e4575ec0b7605f85c289456610d30862503d281e0502d4f611bb08fa846d4237941e960d85ee137709e284d1426f2c3c8ae9dc278a134509bcb0f22baf605bb02fc2e144a2a2a0f611bb08fa846d423c941e960d99ee137709e284d1427f943c8b134c8f611b,0xa503c0a05b99283f611bb08fa846d4237941e960d859283f611bb08fa846d4237941e960d9916046c1c360fe170a88ca175f032f81fe58ef946250bf0b8752aca7b193d8edb0790539ec1a414f7b066ab280ca175f032f81fe58ef946250bf0b8752b4a3b191d8edb0790538ec1a414f3b066aaa83dc26ee,0xcc21a610c4a07] = true := by decide +kernel
def p0_25 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,11),(16,20),(19,21),(19,22),(12,21)], x0 ++ [(8,14),(9,17),(16,14),(16,19),(19,14),(12,15),(12,17),(12,18),(12,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 28 12 p0_25 [0x508cd846d423c941e960d956e13c5099b84d1427f943c8b0adc278a133709a284ff287915d5b02cd817e170a25646c0bf0b8512b272a07046c8232411eec0ed837e023360db808e6274e3b1d228f24c692636bb1b0a87673453c699a34cc976692a1d9cd14f1a668d3325d99ead85f90533617a414cd4d54,0xd5928d93e170ec512b264f85c3b144aca5b079053aec1a414f5b066aa2a0d2c7a4a352519942ff2c6250bf0b8752a44361d770f234691a3c6e1e857564a364f85c39144ac993e170e4512b286c1d760fc1a6e0d3c6c19aa2a8b611f508cd846d423c941e960d996e13c5099b84d1427f943c8b134c8b611f,0x84de58791615b84f14266e134509bcb0f22c2b6059b02fc2e144acbc2e1556610d30862503d281e0502d4b611f508cd846d4237941e960d856e13c5099b84d1426f2c3c8aeb14266e134509bcb0f22bab6059b02fc2e144acaca834b1e928d4946650bfcb18942fc2e1d4a312d87e0a3aee1b828f5b87a15,0xcc21a610c4a07a503c0a05b99283b611f508cd846d4237941e960d959283b611f508cd846d4237941e960da96647e50edc278a133709a2] = true := by decide +kernel
def p0_26 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,11),(16,20),(19,21),(19,22)], x0 ++ [(8,14),(9,17),(16,14),(16,19),(19,14),(12,15),(12,17),(12,18),(12,20),(12,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 28 24 p0_26 [0x3611b508f2507a583655b84f14266e134509fe50f22c2b709e284cdc268a13fca1e45756c0b3605f85c289551b02fc2e144aa9cb01c11b208c9047fb03b60df808cd836e023989d39ec748a3c931a498dbec6c2a3d9cd14f1a668d3327d9a4a8f673453c699a34cc9f667ab617e414cd85e9053353561630,0xa364f85c3b144aa993e170ec512aa96c1e414efb069053d6c19aa8b034b1e928d4946650bfcb18942fc2e1d4a910d877dc3c8d1a468f1b87a15d5928d93e170e4512aa64f85c39144aaa1b077d83f069b834f1b066a8ac2d847d4233611b508f2507a583665b84f14266e134509fe50f22c4d322d847d423,0x961e45856e13c5099b84d1426f2c3c8b0ad8166c0bf0b8512aaf0b856598434c218940f4a078140b52d847d4233611b508de507a583615b84f14266e134509bcb0f22bac5099b84d1426f2c3c8aead8166c0bf0b8512aaaac0d2c7a4a352519942ff2c6250bf0b87528c4b61f828efb86e0a3d6e1e857564,0x36130b2524f8a33c51fc52fdc26ee13b7099b84de296c4d149fb08dd8476c233611f8a4d75a293f611bb08ed8466c23f1499c9e90e4f85c36130b2524d3c18b308698431281e940f02816e64a0ed847d4233611b508de507a5836564a0ed847d4233611b508de507a5836a5591f943b709e284cdc268a137,0x4e326a71e18a27f143f609bb04ed8266c1378a1b738a56c52bf615bb0aed8566c2ba4925a5e170d84c27a3149fa8add457ec237611db08cd847a28b909d2d147ee137709db84cdc275a63a451b0ae783149fa8add457ec237611db08cd847a28b90af2b4c7ee137709db84cdc2768a38451b09c78e4f85c,0xd4b14598a2fd836ec1bb60d9b06d74e685148be170d84c27af611bb08ed84745233611d0482d4b14598a2fd856ec2bb6159b0aec526ba91e22297ec137609db04cd827193518a4d8a379143f4d1ba68ed3478a5b34d1af2b147ec137609db04cd826cade29dd14fc2e1b098524e344452fd826ec13b6099b,0xd8466c2391499c9a90f0b86c2613d1530d5a876293f451ba28ed14668a3a8a1dc588ec23b6119148cd846c51320b28c5176293f615bb0aed8566c2bd1459cbd8a6ec53b6299b14eb14751355cf123c3450fe287ee137709db84f14266e136e7b02dd8176c0b3605f2592d248a7fb09dd84f6c273613d148a,0xacd857a28b3a7b0cdd8676c333619bc52f32c2f629bb14ed8a66c53a451ee4d57482c50cc5176293f615bb0aed8566c2b9149e8a2d79f14bf619bb0ced8666c33ccb0a9147ec137609db04cd82799353920f8a33c51fc52fdc66ee33b7199b8cde296c4b149fb08dd8476c233611c8a4d756293f611bb08e,0xe587a613c8b4be617ec0b7605bcc2d8a17894551812503b281fca0fd846ec235901bca0f4b06dcf961fb84ddc26f2c3d309e45a5f30bf605bb02de616c50bc4a8a2c068a1fc50fd0c6e863b4319a18de287a2936a7c52fd866ec33b6199b0cde296ca6b03c2e1b098524b1433145d8a4e4527ec2b7615db0,0xb143c3a1cb50d62878bc345e19d36287874396a1ac50f17868bc33a5ce17346c52f0ec728a358a5e298d14c66a9e51cd28ed8166c0b6985e25693ca39a51db02cd816d30bc4ad2ab0d8a5e1d8e5146b14bc531a298cd4e347c52de296c2ab024a076503f941fb08dd846b2037941e960db9f2c3f709bb84d,0x63d8a5da28f34c69a63362c50f1e87b143b6a1e6f0d37867458a1e3d0f62876d43cde1a6f0ce97385cd0b14bc7b1ec52ed1479a634d319aa794734a3b6059b02da61789564f28e69476c0b3605b4c2f12acb2a162978f63d8a5da28f34c69a633538d16607c52de296c2d8a5e1d8e5146b14bc531a298cd9,0x51fb0cdd8676c333619f142d12c27243c2e1b09873292b9e3c2e1b0984f5b14358a1c8a4ce9b14358a1c8a4fe58e74b1c36286b1439149fcb1ce95386982d4c17ea0bf705bb82cf2c7894650e1a60b5305fa82fdc16ee0b3cb1e25491386c52d62972287f613bb09ed84e6c273634e1f14b78a5b0962978f,0x8f4517215e5698fdc26ee13b7099b84ed14708a3613920d48785c361309e9d427ee137709db84cdc26f143c8b738a16c50bf605bb02ed8166c0b44b0bd816ec0bb6059b02d8a178944af3d42eea17f70bbb85edc2e6e17d1459c9cc0f0b86c261cca495cc756a3af51dc52fd826ec13b6099b04ea2966c84,0xc0bb6059b02d12d2f60dbb06ed8366c1bd145e6532bc7343c2e1b098524e481144fe287ec137609db04cd826f1436e514ac8a57ec2b7615db0acd8574924b4bc2e1b0985242293b5159a8afd846ec23b6119b08f4517213a5a28fdc26ee13b7099b84eb4c748a3615d202293b5159a8afd846ec23b6119b0,0x95244d1c5276293d149c8a4fec277613db09cd84e6c71a3c2e1b0985246a13f709bb84edc266e1378a1e45b9450b2285fb02dd8176c0b3605a25a5ec0b7605db02cd816c50bc4a25796a17350bfb85ddc2f6e17370be8a2ce4e685d21e170d84c2923509fc50fdc26ee13b7099b84f22dca2859142fd816e,0xd86cd1a38a16c50bf605bb02ed8166c0be4b25899347142d8a17ec0b7605db02cd817c964b33068e293b149e8a4e4527365cd1c50b6285d142c8a176c0b3605f2592acb1a38a16c50ba2859142ed8166c0be4b25695347142d8a17450b2285fb02dd817c964a32868e285b142e8a16450bf605bb02f92c] = true := by decide +kernel
def p0_27 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,14),(11,20),(19,21),(16,19),(12,13)], x0 ++ [(8,14),(9,17),(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 28 12 p0_27 [0x451f9ca8681a859142fb14734d31a69bb34d1456a4fd09be84f6c2748a3656314ff616fb0baa29b84f536571b2bed95f8a7f553948d0750b6285f228e69a634d37669e28ad49fa137d09ed84e9146cac629fec2df617545370a4a6cae3657db2bf14feaa7279a2a9471963a965f85c28a8cb1d4b2fc2e145,0x19540f52c754a38cb1f85c2acb2a3f606fb03db09e284d1427a1657ec0df607b4d3ea69b534fc2c47323f606fb03db09e284d1427a1657ec2df617b70bc515a28ad45fb077d83ed83cd5fb037d81ed84f14268a1370c8598fb0bdb1de28ed1477a9617ec2df617b70bc515a28ae4aa2fd8fbec7f6e3f8a3f,0xaa819540f52c754a38cb1f85c2acaa8] = true := by decide +kernel
def p0_28 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,14),(11,20),(19,21),(16,19)], x0 ++ [(8,14),(9,17),(10,11),(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 28 27 p0_28 [0x12947a9b9d4dff656fb2b12b8752a93d7ec0df606e923c8a1cc50d8534931a49bb24f1147d8a3514d24c6926ec93c451f628cd52386d14d68a7fb0b7d85f314f92e14a4d94c6ca7b6534505d45443653db29a282ea2a29b298d94f6ca7c53fa89a9a70c241d528e2516848370a2aa947128b4241b8514f30,0xc4516a4e28fb147e6ca63653db29e74d4d3c7ec2df616e1c4a2524314bfd09be84f6c2791cca65883a9f314ffee7df73fb61fe29f9cbf61efb0fdb9ff14fd8a7f2d16b132287fb037d81b848d958387ec0df606eca388a1b2a6ca63653db29f44d4f487ec2df616e1c4a2524f53f3a9ffec2df6162d70e25,0x383b241df28ef2876943b651dee564483be51de50ed2876ca3bdcacb3ec69263c1b1a0d8d759f734a99e46cd2366613d72c7f28be945f658fa74e51307146d8a37fb8b7dc5ed82f32996a7ec1df60ee13d6228fd456ea2b9b298d94f6ca7b1367a8fdd47f36371b1bed8dce543c7a8add45736531b29ed94,0x98a3514d24c6926ec93e451e628cd4f386d14d68a7fb0b7d85f314f92e13e4d94c6ca7b653c505d45443653db29e282ea2a29b298d94f6ca7c53fa89a9a70c641d528e65168c83f0a2aa947328b4641f851523008a4ce0e7b613fa39e41cfec2690737a39b5045267073db09fd1cf20e7f6134839bd1cd94,0xcca65883a9f314ffee7df73fb61fe29f9cbf61efb0fdb9ff14fd8a7f2d16b136287fb037d81b848d958387ec0df606eca3e8a1b2a6ca63653db29f44d523c7ec2df616e1c4a24f4f5373a9bfecadf6562570ea552947a9f9d4fff616fb0b16b8712893d7ec0df606e92388a1ec50d8534931a49bb24f9147,0x45159a9a70a965ce58ea947e170a2a72c754a3f0b85154305146c8a37fb8b7dc5ed82f32996a7ec1df60ee1496628ed4566a2b9b298d94f6ca7b1365a8fcd47f36371b1bed8dce54485a8acd45736531b29ed94c4516a4a28f9147e6ca63653db29e74d4d487ec2df616e1c4a24f4314bfd09be84f6c2791,0xa3f8a857c274a1a3f706fb83db01f508da8474120b2bf716fb8bdb05f50ada8574924b51ac8fdc1bee0f6c07d4236a11d0482cafd81bec0f6c278a134509b0bf616fb0bdb85e28ad14566afd81bec0f6ca78a534529ba7c2cc7d81ed84f14268a13d0b0bf656fb2bdb95e282d1416a2fd85bec2f6e178a2b,0x703108a4ce0e7b613fa39e41cfec2690737a39b5045267073db09fd1cf20e7f6134839bd1cd94383b241df28ef2876943b651dee564483be51de50ed2876ca3bdcacb36c787634931a1d8d759b73c6d9a54cd1b66e13d72c7f28be945f658fa74e55307ec2df617b70bc515a28acd9fb1f7d8fedc7f147e8,0xa23fb81a288f0281616d80fd4c7f6037531d8575b733e299fdccd8a66b279c3f656fb2bdb95e282d14175128a93f656fb2bdb95e282d14175128d9548d507ee0df707b603ea31b518ec2915d3ee0f6c07d4636a31d8522ba4651f328e894712cbf0b8515cca3a251c4b2fc2e1456d8cf1467f6334519ac9a,0x3831ed80fe8c79063fb01a418de8c6d411419c18f6c07f463c831fd80d20c6f463650e0cc9067ca33ca19a50cd9467b159120cf946794334a19b28cf62b2efb1e898f46c6a3635d77dcd226781b340d9984f51380540c470644837241f250f490744a35241b8519b603fcc1e280fec068a037cc1b2b6e078,0x6d463c8d8574fb83db01f518da8c791b0ae93947dca38965d128fc2e1457728e259744a3f0b8515b633c519fd8cd1466b2a1c02a0627832641bb20fb287ac83a251ab20fc28cdb01fe60f1407f6034501be60d95b703c511fdc0d14478140b0b6c07ea63fb01ba98ec2badb99f14cfee66c5335948e02283,0x1fd18f20c7f6034831bd18da822833831ed80fe8c79063fb01a418de8c6ca1c19920cf946794334a19b28cf62b22419f28cf286694336519ec565db63d3b1e898d4ec6baedb9eb6cd2266adb3709eaa70fd95becaf6e578a0b4505d44a26cfd95becaf6e578a0b4505d44a3653650d1fb837dc1ed80fa8c,0x7c964a89aa88965d4b2fc2e1451b70db606fb03db05fec0fc0c6e063bf61ad2e58712c3a961e628d314771655cb2e259752cbf0b86a2aaa222259752cbf0b85146dc36d81fec0f6c173ec3f011b808df606b49961c4b0ea58798234c11cc59532cb8965d4b2e23e170aaa4b65f0b8514d441c845067063db,0x8195444b2ea597e170aaaa507cb23ca09a504d9647416e44b0ea587cb0bca25a512d9616ca8961d4b0f9617944b4a25b2c2da986444b2ea597e170aab0a84da1fec0df607b60b6d81f818dc0c736c35a6942e4a17944b4a25f25926aa2a13687fb037d81ed82e6d87e0237011b6c0d69a50b9285e512d289,0xed81b6c0ff606fb035a76c2db617fb0b7d85fa8edd477395e4961db0b6d85fec2df617ea3b751dce578f583682ff416fa0bc505a282f12b152356112cba965f85c2aaa941f2c8f282694136591905b912c3a961f2c2f2896944b6585b0a258752c3e585e512d2896cb0b6a65] = true := by decide +kernel
def p0_29 : AtlasEntry := (24, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,14),(11,20),(19,21),(16,22),(19,23),(12,13)], x0 ++ [(8,14),(9,17),(10,11),(16,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 28 9 p0_29 [0x9ebd8576c2b7615e282cd8568a0b3550e1a4535229e314fd3e1b0b84c27cf649db24dd9278a2b3649dc5456c937649e28acd92771517b24ed926ec93e29b9b24ee26a91c348a6a453c629fa7c3617098529ec93b649bb24cd9268a2bb8a8ad926ec933649a28aee2a2f649db24dd927c5373649dc4d4f38,0x2c6666333c629d514fc36170984f963333199e314ea8a7e1b0b84c29469e3d8e76c737639f51ccd8e6d473b8a05956c737639f51ccd8e6d473b8a0595ee3bb71dbb8ef14766e3b451db0bd83f6c1f760f9b07ce4ea533529fb94edca6ee53c5299b94d14a6c4da29d514fc3617098525b453aa29f86c2e13] = true := by decide +kernel
def p0_30 : AtlasEntry := (24, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,14),(11,20),(19,21),(16,22),(19,23),(12,15)], x0 ++ [(8,14),(9,17),(10,11),(16,19),(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 28 9 p0_30 [0xdf14ecd876c53b14b70753ee29f314ffb0fed87eec3fe29f9b0fd8a7e72f651db28dd9466ca388a1e8585ee53b729bb94cdca758a3a8a8bdca76e5377299b94eb147513548f1b5335a99f514e98a7e1b0b84c294f729db94ddca66e531145d45456e5377299b94c451751517b94edca6ee533729e74d4d3c,0xfc36170e24c2894a77a8dbd47c8a3f649db24dd9266c93363920c51bf60ddb06dd8366c1bcca6595ec1bb60dbb06cd837994cb2bc36170984f588a3f515ba8afdca76e5377299b94f626cf51fba8ffdc6f6e37771b9b8dea28672ae29d914fc361709852543c786c2e1c498512927a9d9d4efd8776c3b761,0xea29b514] = true := by decide +kernel
def p0_31 : AtlasEntry := (24, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,14),(11,20),(19,21),(16,22),(19,23),(12,17)], x0 ++ [(8,14),(9,17),(10,11),(16,19),(12,13),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 28 9 p0_31 [0xa54cf2366d45348d9da5282453c931d228d24c726e34829f228cd51606498e91469263c1b1c360d06c6c2ca99d514d2a6791b348d9984f420d360d9906cf2a6754534a99e46cf0d8691b330a53d24744c37491d8d0e228786c3616478e8d4691e3b0d1f228f0dc6a2c8f1d1a8d23c761a3e451e1b8cd4f38,0x27076383be51de50ed2876ca3bc8a45b9241f120ff2c7d963f9d4e9ca707e383fe51fe50fd287eca3fcaa556938371c1bf28df286e9437651be753a8ab1c2a2065103f605bb02f5907d943a251ab20fc2b491c324c748a34931e0d8e1b06836361106cfa8a79533aa29] = true := by decide +kernel
def p0_32 : AtlasEntry := (24, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,14),(11,20),(19,21),(16,22),(19,23),(12,18)], x0 ++ [(8,14),(9,17),(10,11),(16,19),(12,13),(12,15),(12,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_32 : verifyLeaf 28 8 p0_32 [0xdf14ecd876c53b14b70753ee29f314ffb0fed87eec3fe29f9b0fd8a7e72f651db28dd9466ca3c8a1e8585ee53b729bb94cdca748a3a8a8bdca76e5377299b94e914751353d21b5335a99f514e98a7e1b0b84c27cf729db94ddca66e531145d45456e5377299b94c451751517b94edca6ee533729e74d4d48,0xc8a37ec1bb60dbb06cd837994cb53c361709852598a3b5159a8afdca76e5377299b94f626cb51f9a8ffdc6f6e37771b9b8dee28672a243c36170e24c2893d6a28fdc276e137709fa9ecdc26ea7b2cb10ea6fe1b0b877261497628fd9276c9376499b24cd4e3c786c2e1c4985127a7a9d9d4efd8776c3b761,0x5146] = true := by decide +kernel
def p0_33 : AtlasEntry := (24, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,14),(11,20),(19,21),(16,22),(19,23),(12,20)], x0 ++ [(8,14),(9,17),(10,11),(16,19),(12,13),(12,15),(12,17),(12,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_33 : verifyLeaf 28 8 p0_33 [0x423a090595ec2bb615bb0afa8566c2b6a15d2492d46b23d8476c237611f508cd846d423a090595ee13b709bb84f14266e134509b0bd8176c0b7605e28acd8168a2b353a84cd427ee13b709bb84f14266e134509b1348a74453f0d85c261496914e88a7e1b0b84c27af605db02dd8178a2b3605a28acd4d38,0x1ec0bb605bb02f14566c0b45159b3d83f6c1f760fe28fcd83e8a3f8a857c274a1a3d8476c237611f508cd846d] = true := by decide +kernel
def p0_34 : AtlasEntry := (24, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,14),(11,20),(19,21),(16,22),(19,23)], x0 ++ [(8,14),(9,17),(10,11),(16,19),(12,13),(12,15),(12,17),(12,18),(12,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_34 : verifyLeaf 28 30 p0_34 [0x34a99b514d2767694a0914e914792639771a498d20a7c8a335558148a3c931e1d8d24c71d8343b1b0aa8a79533c9d9a54cd2766e13d0874d876643b3aa29e54cf27669533c761a4ecdc294a261da48e228767433491e3b0d8546a3c8f1f228ec74691e3c771a8a8d4791e3e451d8e8d23c78ee3353ce1530,0x91e3b2d1d1a8f2dc66a79c2c609c1d8e0ef9477943b4a1db28ef22916e4907c483fcb1f658fe753a729c1f8e0ff947f943f4a1fb28ff2a955e4e0dc706fca37ca1ba50dd946f9d4eaaae70a8819440ed817d943d6419b02e8946ac83f0af2470a451e498f0ec692638ec1a1d8d8443b3ea29d514f2a6793b,0x1b0899c7d4a3f605bb02f324735036a51d920d32468c1229e498d24c736e3a451a414f91466ab30324c69263c5b1d228e5b068b6361654cd2a6795b3aa29a56cec27a1491b4e0ca707ec0be4a1bb02f490744a35241b8519e92388a1ba48ed68744c3cb61b0b23c7c8a348f1d968e8d4796e3516478f9146,0x8e8d4767a348f1e7b8d45c8a3c8f1d1a8ecf4691e3cf719a9e70b9826a16350bf605bb02f13e170a2519db03920f8907f963f943f658fe753a74b2226a16350bf605bb02f13e170a251538371c1bf28df286e9437651be753ab49c1f8e0ff947f943f4a1fb28ff2a954544e192634931e2d8e91472d8345b,0x85592386498e91478f634931cf60d1ec6c223d9f514f2a675453cbd9a54cda8a697b3b4a5048a79263a451cfb8d24c69053e4519aaec0c931d228f1ec692639ec1a3d8d859533aa29e5ecd2a6697b3f09e847a6c7b323d9e54cea8a797b34a99e7b0d2f67e14a4450ed24744c3b7a19a48f3d86c2e451e47,0xf518cd8c6d463b0a45956c637631f518cd8c6d463b0a4595ee33b719bb8cf14666e334519b09a70314e0ec7077ca3bca1da50ed94779148b72483e241fe58fb2c7f3a9d394e0dc706fca37ca1ba50dd946f9d4eaf2707e383fe51fe50fd287eca3fcaa55555385440ca207d943b605eb20cd81744a35641f,0x6681b3309eb946794334a19b28cf32996144e1ee03b701bb80ff3078a033701a280df306dcf601db00dd8078a233601a288f0281697b98edcc6ee63f5319b98dd4c761657b0ced866ec33e2999b0cd8a66c279c2e6667333e629d114fc36170984f973333999f314e88a7e1b0b84c29469e3d8c76c637631,0x8cd8c6d463c8d8595ee33b719bb8cf14666e334519b0a870f701db80ddc07f983c5019b80d1406f9836e7b00ed806ec03c5119b00d14478140b4bdcc76e637731fa98cdcc6ea63b0b2bd8676c337619f14ccd866c5336148e07063f609bb04fe8c790633609a418de8c7616638dcf8d879133a229a44cf03,0x519e50cd2866ca33cca65856381c18ed826ec13fa31e418cd82690637a31d8598e773e761d114f226783b34899a0ecdc27ae519e50cd2866ca33cca65855387b0aed856ec2bc5059b0ad141751289b3d8576c2b7615e282cd8568a0ba8946ca6ca1a3d8c76c637631f518cd8c6d463c8d85956c637631f51,0x87b08ed846ec2388a19b08ec51721615b08dd84711433611d8a2e42c291e1a78391c18fd8276c13fa31e418cd82690637a31d8598ef73ef61e44ce88a787b34899a1ecfc27ae519e50cd2866ca33cca65857381c18fd8276c137609fd18f20c690637a31d8598eb73eb61e44cd226785b3a229a16cec27ae,0x2cd8c75143b0b0ad8c6ec63b1459b18ea287616150f123c7b08ed846ec2388a19b08e42c4b141fb0aed856ec2b88a59b0add4f729664981ec23b611bb08e22866c2390b0ad437a6a3f4a9da54dd2a78a1b34a9a91ac092d97c36170984f5a8a75453f37c3617098529a28bf615db0add8566c2bd8ac4d944,0xb3631dc50d8944858a2fd8476c237611dc50cd847228b623521e1b0b84c27af719db8cddc67ea333719ba8cf62c4ecf86c2e1d69855a92c9e3dc776e3b771dfa8ecdc76ea3bdcb3333e1b0b871a6146a4b078d145fb0aed856ec2b3615ec5626cd145fb0aed856ec2b3615ec5626c6a43d8c76c637631d8a,0x46d4b302a2972a63c4f1aa28f074689e341d1b52ac0b505fb82edc16ee0b3705e25626ca302a29789e39531a278f0346a8a340d1b522c0b505fb82edc16ee0b3705e2562a46b03c3617098525ee33b719bb8cfd4666e337519ec5899487b8eedc76ee3bf51d9b8edd477b9666121628bf631db18dd8c7228,0x1dbb8efd4766e3b751dce59583c7b18ed8c6ec633631c450ec2c4d351fa74ed3a6e9d3c50d9a74d626ca303d8c76c6376319b18e228761615140d8a07e8d3b469ba34f98e668d38d49b73d8d76c6b7635fa8ecd8d7114bb4b2a4c092d97c36170984f543c48a2ec516c4a8a5e278d514689e3c2d1ca98d0b,0xa53dc776e3b771dfa8ecdc76ea3bc8a4599848496cbe1b0b84c294a2424b65f0d85c2614a3521e1b0b84c27af631db18dd8c7cc633631b318ec3316e7b8cedc66ee33f5199b8cdd467316164f1e1b0b84c27a2291fb08ed846ec23c5019b08f42e150b708a07ec73b639bb1cf98e66c736639c85a5ee3bb7,0x786c2e130] = true := by decide +kernel
def p0_35 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,14),(19,21),(16,19)], x0 ++ [(8,14),(9,17),(10,11),(10,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_35 : verifyLeaf 28 22 p0_35 [0x6fb037651c450f14268a136e51a8c8d4736531b29ed94e8a5751356114e86664333fd85bec2e18a6e14a51a8c8d4736531b29ed94e8a57513538d1fb037d81ba58f1427c533a6a1d8564fb0374b1e284f8a674d43b0ac912879383ae51e120d0906e14564e0eb94784834241b8514ecb33659d228d44f30,0x789639cb1f85c2aadb85cfd8fc126e093c89aa7ec7e0937049e44d4e444e58e12c7e170a2848a670536d85e7d8d3ec7b70bc829fdc2d20a77d83363498f3ec69f634931e0d8d06c6ca2499e7dcd3ee69733c7d9a3eccc27ace51a728e12c7e170aab6e17e0b37059d7d8d45e0b37059d7d8d451301130ff6,0x9ab08a743332199fec2df6170c53709f29d464ea39b298d94f6ca7452ba89a9c68fd81bec0dd2c68a13e299d750ec2c27d81ba58d1427c533aea1d858534b31a59bb2ceb146a2918272c70963f0b85147fa36d85ffd8dfec6fb0bdb85e41cd20e6fd835236c0df607b6139fa1e448d2246fdc35d6128d094,0xfb837dc1ed80fa846d423a090595fb037d81ed84f14268a13617ec2df617b70bc515a28acd5fb037d81ed84f14268a1350f8598fb03db09e284d1427a1617ec2df617b70bc515a28afcaa2fd85bec2f6e178a2b45159a9a70a1809987fb037d81bb28e62878a134509b729d464ea39b298d94f6ca7452ba8,0x77d83988e0a79b634db1fec2df617b70bc829a414edb066ccdb9a6dce92664933c6d9a36cdc27afd85bec2fc166e0b3adb1a89f617e0b37059d6d8d455307ec2df617b70bc515a28acd9fb1f7d8fedc7f147e8a3fb89c4e94347ee0df707b603ea11b508e8241657ee2df717b60bea15b50ae92496a3591,0x606e92386a1e284e42d44451c8a6e692634937649c228cd5fb037d81bb38f2286c279c2860643038cb1c328e12c7e170ab2860643038cb1c328e12c7e170ab2ca8fd81bec0f6c278a134509d8595fb037d81ed14fa8a6d453d0b11ac8fd81bec0f6c278a134509d8595fb0b7d85edc2f14568a2b5134e1fb,0x32198b33f616fb0bdb85e296d14b6d9517ec2df617b70bc50da286cd58382368e6dc7fb0b7d85c6d8fc126e093c89b3f616fb0bc839a41cf6dc6a2fd87bec3e72c7e170aaaa704ea1cc50ff606fb037491c750d1427216a2628e453734931a49bb24e31466afd81bec0dd9c7b1436148e08d4388a1fec0df,0x1d06416e44b0ee5873943ca25a512e1286b28961dcb0e7287944b4a25c250da97585d5112cbb965ce58e12c7e170aaae5073e83ca09a504e1d07416e44b0ee5873943ca25a512e1286ba8961dcb0e7287944b4a25c250da965c44b2ee597396384b1f85c2aab2a3f606fb03397ec0df607b613c509a284d2,0x1db036d81fec0df606c4ba299d14e68a634538451ca4d8f6036c2ff616fb0bc50da286f32b152358112cbb965ce58e12c7e170aaae5073e83ca09a504e] = true := by decide +kernel
def p0_36 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,14),(19,21)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(16,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_36 : verifyLeaf 28 28 p0_36 [0xa1e284cd9468a136e51a8c8d47ee53b729bb94e8a566e53a89ab08a743332199c314fc361709852946a32351fb94edca6ee53a2959b94ea26a71a3d2c7696374b1e284cd2c7c533a6a1d8585696374b1e284cd2c7c533a6a1d8585ecb3b659bb2ccd96748a3513cc161c8a47c2e130a6ac39148f85c26141,0xa71a3d2c7696374b19a58d1427c533aea1d8585696374b19a58d1427c533aea1d8585ecb3b659bb2ccd96758a35148c186c34361fb84edc26ee13f0519b84dc146d4c371a1b8fd816ec0bc8299b02d20a751357b02ed816ec0bf059b82ce8dc6a2b605bb02fc166e0b3a371a8a2602261fb28ed946eca388,0xb709bb84f14266e134509c8589b453c229f86c2e1309ebd81f6c0f7607e28bcd81e8a2f397b02ed816ec0bc5159b02d14566a6a828602661fb28ed946eca398a1e284cd9468a136e53a8c9d47ee53b729bb94e8a566e53a89ab08a743332199c314fc36170984f94ea32751fb94edca6ee53a2959b94ea26,0xb7059d3b8d455307b02ed816ec0bc5159b02d14566c9099884cd08a72c53f0d85c2613e38d1ec23b611bb08fa8466c236a11d0482caf615db0add857d42b3615b50ae92496a3591ec23b611bb08fa8466c236a11d0482caf709db84ddc278a133709a284d85ec0bb605bb02f14566c0b45159a8d427ee13,0x515cc196c34b61fb84edc26ee13f0519b84dc146d4cb71a5b8fd8176c0b7605e414d20a751357b02dd817e0b33605b82ceadc6a27605f82ccd816e0b3ab71a8ac60c761a3b0fdc276e137709f828cdc26e0a36a63b8d1dc76c0b7605e414cd8169053a89abd8176c0bf0599b02dc1674ee3515b02fc1666c,0x137709e284cdc268a13b0b2bd8a76c537629f514cd8a6d453d0b11ac8f709db84ddc278a133709a284ec2caf605db02dd8178a2b3605a28ad44d3818b3d869ec3f709db84ddc27e0a33709b828da99ee34f71fb02ed81790533605a414ea26ab605bb02fc1666c0b7059d7b8d44ec0bf0599b02dc1675ee3,0x6c0b7605c1b8fc126e093357838dc1c78dc3cca65851382350e2287e923b491ba48e1a878a133491c85a888a3914dfb24ed926ec9384519b24cd5ece3b671bb38cd9c79143613ce143332199c314fc36170984f943332199c629e18a7e1b0b84c27c91e2866643338629e285ebbe1b0b84c27c79a3dc276e,0xe0cee34771db02dd81790733605a41cf3b0771524760fd8176c0b8771f824cd816e093357838dc1c79dc3cca65855382750e6287e923b491ba48e3a8669234509c85a898a3914dfb24ed926ec938c519b24cd5ece3b671bb38cd9c7b1436148e0c6e34371fb02dd81790733605a41cf1b0771524360fd817,0xb7605e296cd8168a5b6ca8bd8176c0b7605e286cd8168a1b3560e0dee34f71fb02ed81790733605a41cf7b0771524f60ed816ec0b8f71f824cd816e093357838dc1c7bdc3cca658573835b8d2dc7ec0bb605bb02f20e69073d6c1dc5492d83f605bb02e2dc7e0933605b824cd5e0e37071eb70f32996158,0xbb02cd817653550d0450b6751e628fdc276e1377099b84d8a1711522114d9349f0d85c389309ebd8376c1b760dd146cd836416548d0c50b6351e228fdc276e1377099b84c8a1711522114d9349f0d85c38930a4bd8376c1b760dd146cd83641653cd072f709db84ddc278a133709a284d232198b33d8176c,0x7b84edc26ee13c5099b84d1427216a6114d08a7893321a9c1d4fc36170984f986849ccd08a74333a29990d4fc36170984f94687b02ed816ec0b36059abd8776c3b761df50ecd876d43b20ce5998347b02ed816ec0b36059abdc376e1b770de286cdc368a1bb490599ec0bb605] = true := by decide +kernel
def p0_37 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,14)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_37 : verifyLeaf 28 17 p0_37 [0xa69b1376e791334899e76cf08a69db3496edcf22669133ced9e114d3b667ae535e51ad28d6ca6bc4a24c544444e186a34351e098d04c78b63cdb1a2d8d36c6d4c229a114f06a68353c5b9e6dcd16e69b733d7b02dd81744a38651f85c28a7605d128e1947e170a29a70f0d872291709853561c8a45c2614d,0x11ec0b7605e27c2e144a2ac2666133c229e44cd226781b38361a06ccf972633931f228f24c692638371d0d8e1b066c61e3dc26ee13e599d2ccf14268a13659992ccd94ee13e599d2ccf14268a13659992ccd95ec0b7605e284d14278944b0bd816ec0bc4f85c289453c34ce1a7ec6b7635fd34f21a690d37,0x9b284da5cee36771db60f9617942b4a15b2c2d12a2b1c268263413f609bb04e5b87e02370119294da9360b1b05fb82ddc172d83c809a404c96566aa9c3d816ec0bc4f85c2894554d8e96c782634131e2d8f0d468b634b51b52a6e74b73c1a9a0d4f16e7845345b9a514cf5ec1f760ff284f282694133951,0x7cb0b9b71b2c2cb146a4d1e2478db0de9a8d4d4792634931f2c2eadc6cb0b5230f1e5729c8ba5784a34251f2cad96564b2b44cc7c2e15a77b0dbd876dc3e509e504d2826ca136977b8dbdc76d83e585e50ad2856cb0bc4a8ae702e95e128d0947cb2b659592cad1331f0b8579cec36761db70f942794134a,0x308a68453c1a9a0d4f16e68b733e2114f06a68353c5b9a2dcc94b7194a68f184534229e0d4d06a78b7345b99eb6e1784534229e0d4d06a78b7345b9adc2d2943c4452f0d4686a3c131a098f16c72d8345b1b7308a68453c1a9a0d4f16e72d8745b99eac817d6a36b51ea98d54c] = true := by decide +kernel
def p0_38 : AtlasEntry := (22, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,19),(19,14)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_38 : verifyLeaf 28 10 p0_38 [0xd6a668db33e5ed8cf6c7ca6bca35a51ad94d7e9313961e043bb81b810f6e06db03c0a0585e04bbb85b812f6e16db0bc4a2599f423c811dd80d2047b6037a11b6e0d756607810eee06e043db81b6c0f0281617d08f204776034811ed80de846db835d7284f282694136509e4565cb0bca25a512d96168951,0xa6d9c514c28a64db3c6d9cdb0f08a68db3f09f28d4711e308f191a8e6dc75b63d351db60f6ca66c61e3942794134a09b284f22b2ced9dedccf6e64db3c6d9cdb] = true := by decide +kernel
def p0_39 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,19),(19,22),(12,13)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(19,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_39 : verifyLeaf 28 16 p0_39 [0x88a19c9e68dd81aec0f6c678a334519ac62321666ec2d7617b70bc50da286d32aadd8daec6f6e378a0b4505a89c68a4b1c658e6597e170a28f747f7637bb1aec6f6e376ee3c829a414d48bb83db01dba0f22869143c8b097607b60bb761f828dc14672db05dbb0fc146e0a339351149638cb1ccb2fc2e145,0x606bb03da29f514da8a7e13a5591bb035d81ed8cf14668a3390b2b7636bb1bdb8de28ed1476a2a9a1ba87bb035d81fb28e62878a334519ec50da8d8a39b298d94f6ca7c53ba8a8b7606bb03f651cc50ce52343350f7606bb03f651c450f14668a33c8a1b51914736531b29ed94f8a7751516ec0d7607eca3,0xb258749438ca1e512d289732c36a5d8192cba4b1c658e6597e170acaeb0dd83aec1cd5db636db1eec6d7637b71b9b71e414d20a6a4dd81aec0e6d87e0a370519c9760736c3f051b828ce563455c0cae074963ae51ee58fc2e15a55c0cae074963ae51ee58fc2e15a5d61bb035d81ed8cf14668a3390b2b7,0xc0db607bb035d81d229ce923876c0db607bb035d81d229ce8f3864b2e92c719639965f85c2b2a741c7a0f282694139941b05b992c3a4a1c650f2896944b9961aeb258749438ca1e512d289732c36a617185864b2e92c719639965f85c2b2a741c7a0f282694139941f05b992c3a4a1c650f2896944b9961b,0xed81b6c0f7606bb033a76] = true := by decide +kernel
def p0_40 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,19),(19,22),(12,15)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(19,14),(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_40 : verifyLeaf 28 11 p0_40 [0x4392c9c944d0e06bac381c4a0e928725939289a1c0d62ccc241c480e9d0725839281a120d8584838945d258e4a1e848370a2b0e071283a4a1c964e4a268703d0b330e0f1287a4a3c965e4a2e8707616120e251749639283a120dc2b2c222cb8c381c4a0e928725939289a1c0d7584838945d258d0906e145,0xa0e928725939289a1c0da584838945d258d0906e14572c0e380748039281c900d9607816a4480e9d0725839281a120f12c2ca2396071c03a401c940e4806cb03c0b5224074e8392c1c940d0907896561109bb3c229a114f026789b39bb9dbb0f761689b34a29a8f24c7ca0badd1b282d44e4461c0e250749,0x30e071283a4a1c964e4a2687036a6120e24074e8392c1c940d09076934b72cd0c381c4] = true := by decide +kernel
def p0_41 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,19),(19,22),(12,17)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(19,14),(12,13),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_41 : verifyLeaf 28 11 p0_41 [0xb33e82790134809d770de827b1626991b603e011f808dc0475d836011b2be82790134809d770de827b1617d04f20269013aee1bd04f62ba72239946cca3d3d1a9e8ec94792cbf0b8569a58b52c5edc6edd87e02370119c94b17b71bb761f808dc046726a239637945b4a2db2c6f32a2ca2da516d96379951,0x60de8c6cae519e50cd28675dc36519ec575aec35761eec0f946794334a19b28cf62c4b761ed86fe82790134809bd04ce5b61bfa09e404d2026f413395d1053435ba1e962d4b17b71bf031b818edd86744ba1ed14fc146e0a3aee1b2b2ec69763db15e414d20a75d83355511b603e011f808dc0475d836011,0x252c62963f0b85185343b761ed86fe86790334819bd0cce98446d80fe8c79063bb01a418ebb06f463657d18f20c776034831d7] = true := by decide +kernel
def p0_42 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,19),(19,22),(12,18)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(19,14),(12,13),(12,15),(12,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_42 : verifyLeaf 28 11 p0_42 [0x93a4a1d944d1e06bac781cca0e4b274943b289a3c0d62ccc641cc80e4b074e83b281a320d858c839945d258eca1e8c83f0a2b1e07328392c9d250eca268f03d0b331e0f328792cbd251eca2e8f07616320e65174963b283a320fc2b2c222cb8c781cca0e4b274943b289a3c0d758c839945d258d1907e145,0xa0e4b274943b289a3c0da58c839945d258d1907e14572c0e78072503a401d900d9607816a4c80e4b074e83b281a320f12c2ca2396073c039281d200ec806cb03c0b5264072583a741d940d1907896561109bb3c229a114f026789b39bb9dbb0f761689b33e2ba8f2cc7ca0badd1b282d44e4463c0e650725,0x31e07328392c9d250eca268f036a6320e64072583a741d940d19076934b72cd0c781cc] = true := by decide +kernel
def p0_43 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,19),(19,22),(12,20)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(19,14),(12,13),(12,15),(12,17),(12,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_43 : verifyLeaf 28 21 p0_43 [0x1ddc0d14478140b0b6c07ea63bb01ba98ec2badb99f14ceee66c533393d41bb0b5d85edc2f14568a2b8884559bb0b5d85edc2f14568a2b88846caac6aa37706bb83db01f518da8c76148ae97707b603ea31b518ec2915d3328ec9468ca3c965f85c28ab251a328f2597e170a2b6c678a33bb19a28cce4d50,0x28045067063db01fd18f20c776034831bd18d8822833831ed80fe8c79063bb01a418de8c6baa1b190d8f64c7836341b1b2a97664bb3cc99e46cd2366613d728cf286694336519ec4e594334a19b28cf62728a802a06338332419120f090764a344a1a120dc28cdb01fe60f140776034501be60d95b703c51,0xb01f518da8c791b0ae97707b603ea31b518f23615d3728f25969ca3b251f85c28ac965a728ec947e170a2b6c678a33bb19a28cce55500540c6f066c832641e320ec94699434641f8519b603fcc1e280eec068a037cc1b2b6e078a23bb81a288f0281616d80fd4c776037531d8575b733e299ddccd8a66729,0x2a29a885108a0ce0c7b603fa31e418eec0690637a31b1045067063db01fd18f20c776034831bd18d75db636db1e3d8f64c68f6365536cc9b678db34c99a36cfc27ae519e50cd2866ca33d89cb286694336519ec4e56506ec2d7617b70bc515a28ae2211366ec2d7617b70bc515a28af2a6c71a37706bb83d,0x4a1aa50ee58792c3cc51a628ee2dcd4b1aa58ee59792cbf0b86a2b25d81ed82f7607e0637031dbb0ce5b60bdd81f818dc0c76ec339551192cba965f85c28ad4a1aa50e658792c3cc11a608e62dcd4b1aa58e659792cb88f85c2b2dd81ed82e5d87e0237011aec0ce5b60b9761f808dc046bb0339697c2e1b,0x11b140f024140b737706bb83db01f308d8a26cc2398b4b7606bb03db09fa84dd427115d48e1bb035d81edc0f14464503c090502dcddc1aee0f6c07cc232289b308e62d2dd81aec0f6c27ea137509c4574f386e82d7417b60bc505a282da38958ab37606bb03da09f504da827115d34e192cba965f85c28ad,0xd4b1aa58f2597e170ad352c6a963c965f85c2b4c2c34a17944b4a25ec563c9649b2ab0d285e512d2897b158f2592ac6ac37606bb03db059cb7416ba0bdb05e282d1416b1c4ec4d95386ec0d7607b60b396ec0d7607b70345] = true := by decide +kernel
def p0_44 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,19),(19,22),(12,21)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(19,14),(12,13),(12,15),(12,17),(12,18),(12,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_44 : verifyLeaf 28 16 p0_44 [0xc519a28cec2cadd81aec0f68a7d4536a29e84e8d646ec0d7607b633c519a28cec2cadd8daec6f6e378a3b451da89aa89cb1dcb2e92c7e170a28f747f7637bb1edc2eeec7e0d37069f44d8bb83db01e470d23876e83c8b097607b60bf071b838edd8672db05f838dc1c76ec33955113963b965d258fc2e145,0x66a1eec0d7607e9a3a6a1e284f2287a16a3228e69a634d3f669d228c45366add81aec0fd9c71143393d51bb035d81ed84f14268a1348cc742ccdd05ae82f6c178a0b4505a2545bb0b5d85edc2f14368a1b35395153032981d328f32c74963f0b856953032981d328f32c74963f0b85697586ec0d7607b633,0x1d250d8592c39ca1e512d289772c3a4a1b52ec0c965ce58ee5974963f0b85657586ec1d760eaaedb1b6d8f7616bb0badb1f834dc1a66cdd81aec0fc1c6e0e39b619c97607e0e37071cdb0ce56543750f7606bb03f4d1d750d1427b143d0b51b14734d31a69fb34eb146229b356ec0d7607ece398a19ca4a8,0x9bd04e682634138451ca4d8f3876c0db607bb035d81e285d142e7469c325973963b965d258fc2e1594fa0f28269413b941d3a0d82dcc961ce50f2896944bb961d250d7592c39ca1e512d289772c3a4a1b530b8c2c325973963b965d258fc2e1594fa0f28269413b941d3a0f82dcc961ce50f2896944bb96,0x1db036d81eec0d760674fa] = true := by decide +kernel
def p0_45 : AtlasEntry := (23, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,19),(19,22)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(19,14),(12,13),(12,15),(12,17),(12,18),(12,20),(12,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_45 : verifyLeaf 28 24 p0_45 [0xa09e404d20276dc37a09ec589a647008fc04776037011db60d8046cafa09e404d20276dc37a09ec585f413c809a404edb86f413d8ae9cb0e651b328f4f46a7a3b251e4b2fc2e1466962d4b1776c3f011ddc6dc0467252c5ddb0fc047771b70119c9ab0e58de516d28b6cb1b4ca8b28b6945b658da6545630,0xa31b2b946794334a19db70d9467b15d6db0d6d87db03e519e50cd2866ca33d8b12ed87f413c809dd86d2026f413397d04f2027761b4809bd04ce575817d0d7687a58b52c5f818eee36e063bb619d13687e0a3ba29b828edb86cacdb1a6d8f20a7762b4829db60cd55587008fc04776037011db60d8046ccf,0x3a0905998684c10f6e07e043bb81b810c6086bb03c0b4b6c077423c811dd80d2046bb83a0905953a13a509e504d28263a13c8b0a4a174b0bca25a512c4a17895535106294b18a58fc2e15a17d0eed87f433c819dd86d2066f4333a6161b603fa31e418eec069063b6c1bd18d95f463c831dd80d20c76d837,0x6c2e509e504d2826ca13c89ca8885d09ed80f94274a13ca09dd80d2826ca136a2e84f6c07ca13a509e504eec0694136509b294a17cb0bca25a512d7606cb0bc4aeb9617944b4a25aec0d9617895d7282f2816940b6505e2544e444c10f6e07e043bb81b810c6086bb03c0b536c077423c811dd80d2046bb8,0xd5544486cc43679773ca29e2ecd2ee68bb330a52436621b3cbb9e514f1766977345d9984f508a30451e5d8f14c783635d85a5d8d06c6dc90d9886cf2ee79453c5d9a5dcd1766613d4ae0c5707ac83ca41da58d590694835a50f123c6d80fe846bb83c811dd80d2046f423617d08d77079023bb01a408de84,0x86790334819dbb0de866cae50de506d2836ca1bcca8ae88f0b85153043db81aec0fc087770370218c10f02d4db01aee0ee8479023bb01a408e82416661a13043db81aec0fc087770370218c10f02d2db01aee0ee8479023bb01a408e8241654e84e942794134a098e84f22c29285d2c2f2896944b1285e24,0x8a2b4515f359a74baa1aa8dd05ae82f6c178a0b4505a8b7606bb03db19e28cd1467615e6ec0d7607b633c519a28cec395395541ba0b5d05ed82f14168a0b516ec0d7607b413ea09b504e93116a6e82d7417b60bc505a282d44d5034e1e170a28ba16a50b5d81eec0f9617944b4a25b2c2f12745d81eec0fe,0x143db09fa84dd42711696ec2d7617b70be285b142eb2a2b9c11147d2636931edc2f8a175b63b6c1b142d48d3c3e58dd6d0d9636bab1c1114734b31a59fb2cf8a178a2b4515d228d49bb035d81fa58e9a86baa9c1e70dd05ae82f6c178a0b4505e2512acdd05ae82f6c178a0b4505e2512acdd81aec0f6e17,0x7090383a184b0d0486c4cb032b08965c4a2f070709438251a0e0dc2b28961c4a0f0487090383a184b0d0486cc8961c4a0f0487090383a184b0d0486ccc3222597128bc1c1c250e0946838370acb0b0dd81aec0ce5bb035d81c450f6c27ea137509c45a9bb0b5d85edc2f8a16c50becd6548f686ec0d76071,0x9fa84dd42711696ec2d7617b70be285b142eb2a2b9c13147d6636b31edc2f8a176d83adb1b142d48d7c3e58dd6d0d9636bab1c1314734b31a59fb2cf8a178a2b4515d628d49bb035d81fa58eba86baa9c24708965c4a2f070709438251a0e0dc2b48961c4a0f0487090383a184b0d0486c48961c4a0f048,0x961c1d0d0c86c4cb032b08965cca2f0f0719438251a1e0fc2b28961cca0f0c8719030961c1d0d0c86cc8961cca0f0c8719030961c1d0d0c86ccc3222597328bc3c1c650e09468783f0acb0b0dd81aec0ce5bb035d81cc50f6c27ea137509c45a9bb0b5d85edc2f8a16c50becd65492686ec0d76073143db,0x188b537416ba0bdb05e282d141799949b2ad0dd81aec0f6827d4136a09d8622d2dd05ae82f6c178a0b4505d654573826d8f7416ba0b9b71ed82edb071b63f049b824cd8bb03c8b1a458eb686bab1c2a708965cca2f0f0719438251a1e0fc2b48961cca0f0c8719030961c1d0d0c86c48961cca0f0c871903,0xa3f0b856912c39ca184b0e3e87944b4a25c1d0d8912c39ca184b0e3e87944b4a25c1d0d89960656112cb9cb184b2e394704a3f0b856512c39ca184b0e3e87944b4a25c1d0d9912c39ca184b0e3e87944b4a25c1d0d9986444b2e72c612cb8e51c128fc2e1596161bb035d819cb7606bb03da09f504da8276,0x98a39b358d9af6cd7ea6b7535da549bb835dc1ed80f8a6745336299b4a4b86451a228e6cd6366bdb35fa9add4d769526ee0d7707b603e299d14cd8a66d27ae37416ba0bdb05e282d14175194e4558d5c5ce1bb035d819cb7606bb03e585e512d2896cb0b5e6ec0d760725973958e112cb9cb184b2e394704,0x2597e170ad319468ca39251c328d2597e170ad30b0cdb1a6d8f770ebb87db03f2cbe36c7e0d370699b2eb06ae37606bb03396ee0d7707b603c4a25a9bb835dc1ed80fd4276a137509c45b92686ee0d7707b603f509da84dd427116e3da1bb035d81ed81d75ba0b5d05ed82f14168a0ba8e46526caae1b146,0x37606bb035e6ec0d7606bc4db1ee82d7417b60bb6c1c6d8fc1a6e0d336597155c6628d3147bb1b5d8dedc6f8a36c51b526628d314734531a29fb14e3146c6a347519b1ea092e3114688a3dd8daec6f6e37c51b628da93114688a39a298d14fd8a708a3989b1ea07ae319468ca39251c328d] = true := by decide +kernel
def p0_46 : AtlasEntry := (24, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,14)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_46 : verifyLeaf 28 15 p0_46 [0xc96568998f85c2b4e361b1b0efb87f453c829a414de8a6d2e371b1b8efb07ca2bca15a50ad945689515128e963789f0b8512baa58de27c2e144aea270c351a1a8f04c78f63cfb1a098d1ec69f636a6114d08a78353c7b9e7dcd06a68f734fb99ead81744a386519b02fc2e15d5128e19466c0bf0b8574d38,0x343a1f294f30c6986365299294e22d4c251a128f9656cb2b2595cc7c2e14552c6e894789f0b8512baa251e27c2e144aeac70ba099d04ed8273dc3f0119b04dc0464a536a5d82cec176e0b9ec1e404cdc16901325959aad8171ca33605d128fc2e15d4728cd81744a3f0b8575538174af094684a3e595b2ca,0x204fec17ca13ca09a504d9427994cb110ee77453c899e5ecd226697b34921dcee8a79133cbd9a44cd2f667a62839617942b4a15b2c2f1289513c34ce1a76c6bfa69e434cd8d690d37a69b137ee79133cfd9e114d22669fb3496fdcf22679fb3c229a44cd3f667ae535e51ad28d6ca6bc4a24c545c5ce1874,0xb3605e27c2e144aebcae5396966d4b376c0bc5099b02d14278944b52d8166c0bc4f85c2895d4770ff6076c2be509e504cd85694136509b12d86ff4dbc86d9b0dd21b6f4db3165711dc3fd81db0af942794133615a504d9426ccb61bfd32f21966c374865bd32cc585c72c2f2856942b6585e2512a264099,0x98f1ec73d834131a3d8db984534229e0d4f1ee73d8741a9a3dccf5d6a36b51d902f54c7cb0b9f71aa98d961658a35260f123c69a8d4d47f61bc931f2c2ebdc692636585a91878b6059b02f13e170a25754f63abb1e098f1ec786a34131a3d8d2d46d4a7b9d5dcf06a78f73c229a0d4d1ee694533d51716c,0x6114d08a78353c7b9a0d4d1ee67ca251f520da9074c33c291c520e474685232639a33078c229a114f06a78f7341a9a3dccf584534229fdc2f06a78f7341a9a3dcdee1694a1e30d4686a388a5e] = true := by decide +kernel
def p0_47 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24),(12,13)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_47 : verifyLeaf 28 18 p0_47 [0x4cec8a791b3c1b9906ccc27a86e1f828dc147994c9ca26866a1fb28dd9476ca388a1e28ccd9468a33c8a1b519147ee537729db94f8a766e53a8a8bd946eca3b651c450cd9467279a3dc66ee33b719e28ccdc668a3358c4642ccf605bb02ed8178a1b3605a286d32aaf60dbb06ed8378a0b360da282d44e34,0x629bb14ed8a7d4533629b514fc274ab23dc66ee33b719e28ccdc668a3390b2bd836ec1bb60de28ecd8368a3b5154d0dd43f651bb28ed9473143c5199b28d1467b1436a3628fdca6ee53b729f14ecdca751517b28dd9476ca398a19b28ce52341c14d8dc7ec1b760dc360f20a66c1b4829d454820d3cc99a6,0x13d4770fc146e0a3cca64e57341c14dadc7ec1b760ddb06e5b0790534829d454822d3cc99a64cf2b678b73b229916cec27a96e1f828dc147994c9cac68ab9995cceb8a7e170d84c27cab9995cce914f5c53f0b86c2613e48f146672333fb06dd8376c1b360d9d1c78f719bb8cedc678a333719a28ce42caf,0xdc66450b3719a228e62ac462992793e170d871261497b04dd8276c13e2899b04d92727a80d470536f71fb06ed8373d83c8299b06d20a7515208f4ec8a79933cbd9e3dcd326647b3f09ea7b87e0a37051e653272c1a0e0a6cee3760ddb06e3b079053360da414ea2a410e9d914f326793b3c3b9a64cc8766e,0xf60dbb06ed8366c1b517b0cdd8676c33ea199b0cda866c9989d32a0f60dbb06ed8366c1b517b84ddc276e13c5099b84d142761649d3d836ec1bb60d9b06f4aa2aa808a164ea3f719bb8cedc66c50b3719a628e62ac462992793e170d8712613d7b04dd8276c13e2899b04d927292818a1646a3f719bb8ce,0x3dc66ee33b719e28ccdc668a3390b53d026e813b409e604cd0269813e4a84e99687b04dd8276c13ea099b04da827c9649d2ad] = true := by decide +kernel
def p0_48 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24),(12,15)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14),(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_48 : verifyLeaf 28 15 p0_48 [0xc6a3f609bb04ed8266c135c519b2890f709bb84edc27ea133709ba84d6311697b02dd8176c0be2859b02d8a168951785c361c4985129271e19987ec237611db08ec9874cc33611e750f2286dc6751fb84ddc276e13b351d3a8cdc2798a3693314ec8a74c53f0b86c261497b08dd8476c23a8a19b08ce4d3c,0x84ddc276e13af519b84f714766a3693714eb8a76453f0b86c261497b18dd8c76c633631d450ce553c7b00dd8076c03a2819b00e6a078140b73dcc6ee63b731fa98cdcc722837531d85a5ec337619db0cf8a666c33d8a1b14cd95ec3b761ddb0ef8a766c3b629da8a47824a67c2e1b0e24c2894a11a8d1147,0x3a50d1ea0b7505da82fd226e913b489c9a8cd226a471a3c2e1b0e24c289495452fd826ec13b609f144cd826c5133a5121e170d87126144a496a37ec137609db04f8a366c13628dc459998a3f605bb02ed817c50b3605b142d44e48785c361309e9b987ec237611db08f22875cc33611ef50ec986dc6f51fb,0x1ee537729db94cdca66cf729bb94edca66e533668d1c517628bfb94ddca76e5337299b3268f729bb94edca66e53d29b3d146e8a3b451dc50cd147613a6cd1e8a37451da28e628668a3b09d3468a9a1d427ee137709db84e5a966e13] = true := by decide +kernel
def p0_49 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24),(12,17)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14),(12,13),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_49 : verifyLeaf 28 15 p0_49 [0x63a6e19caa88f605bb02f3299c4f85c2895a7282f2816940b6505a273299517b0add857f413c809a404e3606f413665941ec0b7605a6713e170a2565ca0bca05a502d9417994ca89c88c6c1a360fdc76ee3ba6c1e404d2026cb1b88a93d836ec1bb60dd370fc046e023393b06ed8374dc3f011b808ce4d44,0x994c9cb56e6ab73cc99a64cf2b66d6c34ad9d8528f3872c6f2876943b658de6532a22419f370fd8d6ec6be519e50cd2866ca333a2adcf32669933ccd9acdcd33667ab2839637943b4a1db2c6f32995159118d8346c1f2c6f20669033a6c1e653331527b06dd8376c1bf031b818e9b8672760ddb06fc0c6e0,0x7c2e1593961e170a2b4a36a51bb251e27c2e1d8a25694d839ec1f2c6f2876943b658de65453d83e58de50ed2876cb1bcca8b088d28da946ec94789f0b8722895a5360e3b07cb1bca1da50ed963699514760f9637943b4a1db2c6d32a2ba21ad87ab7355b9e64cd326795b34ad9d84f9a58b52c5f2c6d9637,0x35229e4d4d26a7837386c3a0dccf996a34b51dc14f14c68a63ab51c9b8f51466cc9e2478d131a898f114791e348f1c228e46c68d8338299b1c78f605bb02f13e170a2565528bf635bb1af942794134a09b284ce94587b02dd81789f0b8512b2a371e5b8f9417940b4a05b282f32995272c5e962ecb17caa5,0xd229a914f26a69353c1b9a0dccf9b1e358f1f1a8fdc66ee3386c1c868d0dc688a33650f1a45] = true := by decide +kernel
def p0_50 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24),(12,18)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14),(12,13),(12,15),(12,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_50 : verifyLeaf 28 15 p0_50 [0xcea3f609bb04ed8266c1354519b2878f709bb84edc27ea133709ba84d6311697b02dd8176c0be2859b02d8a168951785c361c4985127a72419987ec237611db08ec9874cc33611e750f2286dc6751fb84ddc276e13b351d3a8cdc2798a3693314ec8a74c53f0b86c2613d7b08dd8476c23b8a19b08ce4d48,0x84ddc276e13af519b84f714766a3693714eb8a76453f0b86c2613d7b18dd8c76c633631dc50ce55487b00dd8076c033601f140eea078140b73dcc6ee63b731fa98cdcc762837531d85a5ec337619db0cf8a666c33c8a1b14cd95ec3b761ddb0ef8a766c3b629da89e9024a67c2e1b0e24c2893e13a8d3147,0x3a50d16a0b3505fa82fd226e913b489cba8cd226a471a3c2e1b0e24c2893d5452fd826ec13b609f144cd826c5133a50f1e170d871261449e96a37ec137609db04f8a366c13628dc459988a3f605bb02ed817c50b3605b142d44e3c785c36130a49b987ec237611db08f22875cc33611ef50ec986dc6f51fb,0x1ee537729db94cdca66cf729bb94edca66e533668d14517228bfb94ddca76e5337299b3268f729bb94edca66e53d29b3d146e8a3b451d450cd147613a6cd1e8a37451da28e228668a3b09d3468a9a0d427ee137709db84e5a966e13] = true := by decide +kernel
def p0_51 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24),(12,20)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14),(12,13),(12,15),(12,17),(12,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_51 : verifyLeaf 28 26 p0_51 [0xd8076c03c5119b00d14478140b4bdcc6ee63b731fa98cdcc6ea63b0b2bd866ec33b619f14ccd866c533393d4123331199d914d18a7e170d84c27c919988ccec8a68c53f0b86c2614a34f1ec637631db18fa8c66c636a31d8522ca7631db18fa8c66c636a31d8522caf719bb8cedc678a333719a28cce4d50,0xcc1b73d806ec03b601e288cd8068a23c0a05a5ee637731db98fd4c66e637531d8595ec337619db0cf8a666c3362999ca4a03831fb04dd827f463c8319b04d20c6f463b0b3086e799334c99d914f236686c348d9984f5ca33ca19a50cd9467994c9ca2a0f701bb80edc07f983c5019b80d1406f9836e7b00d,0xc99e56cec8a696c34ad9d84f5ca33ca19a50cd9467994c9caca0f605bb02ed8178a2b3605a28ae2211367b02dd8176c0bc5159b02d1457953638d1ec637631db18fa8c66c636a31e46c2ca7631db18fa8c66c636a31e46c2caf719bb8cedc678a333719a28cce55507b80ddc076e03fcc1e280cdc068a037,0xed827f463c8319b04d20c6f463b0b309ee76453cc99e5ecd32669ec34bd9f84f5ca33ca19a50cd9467994c9cb0a03831bb04ed827f463c8319b04d20c6f463b0b308ee76453cc99e4ecd32668ec349d9b84f5ca33ca19a50cd9467994c9caea03831fb04dd8276c13fa31e418d20c6f463b0b3096e799334,0x28bf611bb08ed84711433611ba94e42cc91c3d846ec23b611c450cd84721395a86f4d47e9137489da44f143669135634e1a5f0b86c261b29eb514ea8a7e6f85c36130a534517ec2b7615db0acd857b1589b2a90f611bb08ed84711433611d8a2e42727611db08e22866c23b145c84e523c34f0a23831fb04,0x5db0acd857b1589b34517ec2b7615db0acd857b1589b1a90f631bb18ed8c7628b3631d450ec2727631db18ec5166c63a8a1d84e553c48f1ec037601db00f14466c032281e0482816e7b08dd8476c23e6119b08c8a26cc2398b4bdc26ee13b709fa84cdc26ea1388b29c78f611bb08ed84711433611c84e96,0xc69c3c2e1b098525ee337719db8cfd4666e337519ec4e994858a2fd8c6ec63b631c8a2cd8c771433a5521ee137709db84fd4266e137509e4598e4858a2fd846ec23b611dc50cd847228b3a3521e170d84c27ab141fb18dd8c76c63e6319b18d98c7616a3b8cedc67ea333719ba8ce6272c9e34517ec2b761,0x513f461ba30ed187cc233461b144e3506dcf631bb18ed8c7ea133631c450ec2ca91c34be170d84c27aa9e24517628b3a48a2ec51674b9c303c681e35451e168e54c7514b42d1b52c70b505fb82ddc176e0b3705e25626ca9c303c681e39531e068d5147514b40d1b52270b505fb82ddc176e0b3705e2562a,0xd84c294aa43dc26ee13b709fa84cdc26ea13cca6598e48697c2e1b0986ca946a43c2e1b0984f5ec637631db18f98c66c636631d8662dcf719bb8cedc67ea333719ba8ce6272c9e3c2e1b0984f5ec637631db18cd8c71143b09d34d47e99374c9da64f14366993589b2a70f631bb18ed8c66c6388a1d84e54,0x785c36130a534be170] = true := by decide +kernel
def p0_52 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24),(12,21)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14),(12,13),(12,15),(12,17),(12,18),(12,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_52 : verifyLeaf 28 18 p0_52 [0xd8178a1b3605a286cd4e5454ccca6674c53f0b86c2613e5098c84c7ec137609db04e11466c13949b1c782f35fb28dd9476ca33651da7c27479a3dc66ee33b719e28ccdc668a33b0b2bd8a6ec53b629f514cd8a6d453d09d1ac8f719bb8cedc678a333719a28cec2caf60dbb06ed8378a3b360da28ed44d54,0xb4839c360ee2a4f605bb02ed81746e3f069b834f1b066af071b838e1b87994c9ca2a866a1fa68dd34769a3a6a1e284cd3479143d0b519147ecd37669db34e91466cd3114d9abd9c6ece3b6719b38e2286727aa3dc26ee13b709e284cdc268a1348cc742ccf705bb82edc178a0b3705a282d12a2f605bb02e,0xabc1c6e0e38ee1e653272baa12dc6d6e3f60dbb06ed83790734839cb60ee2a4f605bb02eadc7e0d33605b834f5b066af071b838e5b87994c9caca86ea1fa68dd34769a3aea19a68d1427b143d0b51b147ecd37669db34eb1466cd3114d9abd9c6ece3b6719b38e62867292a10dc6c6e3f60dbb06f20e66c1,0xd8166a79a3dc16ee0bb705e282cdc168a0bd8e2562a4f70bbb85edc2f8a17370ba285ce4e342a93dc6dee3f60ddb06f20e66c1b4839cf60ee2a47605db02ebdc7e0d33605b834f7b066af071b838e7b87994c9cb0a84771b3b8dd8376c1bc8399b06d20e71d83b8a93d8176c0ba771f834cd816e0d3cec19,0xc136a099d28d0f613bb09ed84fd4273613b509ce8e687b02dd8176c0b36059abdc66ee33b719e28ccdc668a33b0d25994347b02dd8176c0b36059abdc26ee13b709cf52f14266e134509dc52f42d4f605bb02ed81738a736059aa468f709bb84edc273d4bc5099b84d1427714bd0b53d816ec0bb605ce29c,0x1ee137709db84f14266e134509e85a9ec137609db04fa8266] = true := by decide +kernel
def p0_53 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24),(12,22)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14),(12,13),(12,15),(12,17),(12,18),(12,20),(12,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_53 : verifyLeaf 28 15 p0_53 [0x2876cb1bcca65451587282f2816940b6505e2513994ca93d816ec0b4ce27c2e144a2bdc26ee13e015e284d142792c36015b32888e505e502d2816ca0b44e6532a2f605bb02f13e170a2514e587328d9947ec0b7605d928e9947e170a33d836ec1bb6e1f808cd836e023393b06edb87e023360db808ce4d58,0x63360db818edb8672760df818cd836e063b6e19caab06361e8dcd46e799334c99e46cd2366613e6962d4b17cb1b658de653272d1b9a8dcf32669933c8d9b1b0d2366614a3ce1cb1bca1da50ed9637994ca889067edc3f635bb1af946794334a19b28cce8a373cc99a64cf2366bb7348d99ea2a0e58de50ed,0xbcca6549cb17a58bb2c5f2a95f0b8514e44785c2b2cf71a7b8edb07cb1bca1da50ed963799525928e963789f0b8762894552c6f13e170ec5128ac2c31dc68ee3b6c1f2c6f2876943b658da654964a3a58de27c2e1c8a25154b1bc4f85c39144a2aeb0ee51b728fd816ec0bae51d928fc2e1467b06dd837e0,0xb0725a34b71a228cd943c6914d48a7935349a9e2dce5b0e8b733e65a8d2d477053c531a298ead4736e3d4519b327891e344c6a263c451e478d23c708a395b1ab60ce0a66c71e3d816ec0bc4f85c2894554a2fd8d6ec6be509e504d2826ca133a5111ec0b7605e27c2e144a2aadc786e3e505e502d2816ca0,0x348a6a453c9a9a4d4f16e68b733e6c78d63c7c6a3f719bb8ce5] = true := by decide +kernel
def p0_54 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24),(12,23)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14),(12,13),(12,15),(12,17),(12,18),(12,20),(12,21),(12,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_54 : verifyLeaf 28 15 p0_54 [0xca3b4ca8a2b8b6059b02f3299c4f85c289627282f2816940b6505a273299515b0afe82790133615a404e7606f4136661416c0b3605a6713e170a2585ca0bca05a502d9417994ca89cb8cec1a760edc775d83c8099b8ed2026cb1b88a93d8376c1baee1f808cd836e023395b06ebb87e023360db808ce4d5c,0xc6f28775d834a1db2c6f32a4e509e608d3046ca13a8c85954963e5858942d961711f0b851565c6760d3b07cb1bc819a40cebb0731cca6549ec1bb60df818cd836e063aee19cad837e063360db818ebb8672aae34a36a51bb251e27c2e1c8a25890d83aec1f28ef2876943b651da65455d83e51de50ed2876,0x27303c2e15d37b0f5ee6af73cc99e5ecd326697b3f09f34b16a58be58db2c6f3299396bdcd5ee79933cbd9a64cdbd8697b3f0a51e70e58de50ed2876cb1bcca65444833eee1db1af946794333635a50cd94667457b9e64cf376699335bb9a6eccf585072c6f2876943b658de6532a2c2e0aec6aee396c1f2,0x9a9e1dce3b0e935343b99f32d4696a3b829e298ead472ee34531ea28cd993c48f1a2635131e228f23c708a393b1a478d3b0670533638f16c0b3605e27c2e144b0aa5176c6be509e504cd8d6941365099d28c0b6059b02f13e170a25854ee3cf71f282f2816940b6505e6532a4e58bd2c5d962f95f0a55c2c,0x1a4535229e4d4f0ee6935343b99f363c6b1e3e351db8ce3b0723a33719a3b8d11466ca1e348a6a453c] = true := by decide +kernel
def p0_55 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24),(12,24)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14),(12,13),(12,15),(12,17),(12,18),(12,20),(12,21),(12,22),(12,23)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_55 : verifyLeaf 28 15 p0_55 [0xca3b4ca8a2c0b6059b02f3299c4f85c2895e7282f2816940b6505a273299515b0afe82790133615a404ef606f413665d416c0b3605a6713e170a2575ca0bca05a502d9417994ca89cc0dec1af60edc777d83c8099b8ed2026cb1b88a91d8376c1bbee1f808cd836e023395b06efb87e023360db808ce4d60,0xc6f28777d834a1db2c6f32a4e509e618d30c6ca13a8d85954963e5858942d961731f0b85156606f60d7b07cb1bc819a40cefb0731cca6548ec1bb60df818cd836e063bee19cad837e063360db818efb8672ab034a36a51bb251e27c2e1c8a25790d83bec1f28ef2876943b651da65457d83e51de50ed2876,0xa72e3c2e16133b0f4ee6a773cc99e4ecd326693b3709f34b16a58be58db2c6f32993969dcd4ee79933c9d9a64cd9d8693b370a51e70e58de50ed2876cb1bcca65444833fee1db1af946794333635a50cd94667453b9e64cf276699335fb9a4eccf575072c6f2876943b658de6532a2bb00bec6bee396c1f2,0x9a9e3dce7b0e935347b99f32d4696a3b829e298ead473ee34531ea28cd993c48f1a2635131e228f23c708a397b1a478d7b0670533638f16c0b3605e27c2e144aeaa5176c6be509e504cd8d6941365099d28b8b6059b02f13e170a25755ee3c771f282f2816940b6505e6532a4e58bd2c5d962f95f0a55c2b,0x1a4535229e4d4f1ee6935347b99f363c6b1e3e351db8ce7b0727a33719a7b8d11466ca1e348a6a453c] = true := by decide +kernel
def p0_56 : AtlasEntry := (25, e0 ++ [(4,9),(5,10),(5,11),(10,12),(11,13),(12,14),(8,15),(9,16),(16,17),(8,18),(9,19),(10,20),(11,21),(16,22),(19,23),(19,24)], x0 ++ [(8,14),(9,17),(10,11),(10,14),(11,14),(16,14),(16,19),(19,14),(12,13),(12,15),(12,17),(12,18),(12,20),(12,21),(12,22),(12,23),(12,24)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_56 : verifyLeaf 28 23 p0_56 [0x1ee137709db84eb1466e13c8a93d4679143f611bb08ed847114336119d1aa066d37c2e1b0e24c24d4968a2d4517228bf615bb0aed8566c2b11459b3dc26ee13b709d628cdc2768a3515521ee137709db84eb1466e1388a8a478f709bb84edc27c50b3709b142d13115250d4e4ea7e170d84c29271e1a7831,0x9363270f611bb08ed84711433611c84e5330bf709bb84edc27c50b3709b142e22a491c2d417ee137709db84fd4966e1388a91a70f0b86c2613d29d4ea6a72753a629f85c36130a53d846ec23b611c450f14566c23909cb2782999e9d4ea8a6a753f0b86c2614a7b08dd8476c2388a1f514cd846c5133950f,0x8b08a75453f0b86c39930a6529ec0b7605db02f8a166c0b6285a8a8788d41fb08dd8476c23e6119b08ec506cc2390b722287ee137709db84fd4266e137509c45a5ec0b7605db02f8a166c0b6285a8a47871e3d846ec23b611c450cd847213a5142fd086e843b421c6a0cd086450b6e44c1fc2e1b0e24c294,0x43c48f1e170d84c27cd145d450fdc66ee33b719fa8ccdc66ea3398b33678a8a1a8a2fdc26ee13b709fa84cdc26ea1388b334784351c8a2fd826ec13b609f50acd826228b889b2a78f605bb02ed817c50b3605b142d44a28bf619bb0ced867c533d1459b0cd8a66b1664941ec0b7605db02f8a166c0b6285a,0xe8a566c2b11459ab4516a28b9145fb0add8576c2b361588a2cd9ee137709db84e91466e13ac51a89a90f719bb8cedc666e33ac51cc54553c7b88ddc476e23f511d8a0cdc46ea2390b53d826ec13b609f144cd826c513396c50fd826ec13b609f144cd826c513c8b33d816ec0bb605f142cd816c50b513921,0x2a4f8a1da8cfd846ec23b611dc50cd846746a83dc26ee13b709d228cdc2791513521e170d84c27ab141fb18dd8c76c63e6319b18eb506cc63b0b73dc66ee33b719fa8ccdc6751437519cc5a5ec1b760ddb06f8a366c1b628da8b2785a89cd44fd826ec13b609d144cd82635136e28a2e4517ec2b7615db0a,0x7059b82d48d383541e170d84c292f60dbb06ed837c51b360db146f32a4ca43dc66ee33b7199b8ce9147b1525146f7d47ecf37679db3ccd9e6bea3365541ee337719db8ccdc6748a3d8a8aa90f719bb8cedc666e33d8e6562996a5121ec0b7605db02f8a166c0b6285e2548e487b84ddc276e13a4519b84f2,0x85fb02dd8176c0b36059b3d4276a13f709bb84edc266e133a54d1ea13b509fb84ddc276e133709e54e8e34554186e3c531a298e514783634371a0d8da99363b819ea98f14c68a639451aa98cd91684541ea13b509fb84ddc276e1337099d3d4276a13f709bb84edc266e13ca9d2a70f505da82fdc16ee0bb,0xcda834a0cf71ca28f14c78f634531a7b8d1ec6d4cbd1dc0cf2d4758a3ab51e578d2bc696a33651a185063b8e51478a63c3b1a298d1dc687636a64e8ee06796a3ab51d628f2bc695e34b519b28d0ba832dc78a634531e2d8e514696e345b1b532b477033cb51e578d2bc758a3ab51a5a8cd94685941c50ba2,0x8a688a3366521e170d87126144a4ab517ec137609db04f8a266c136289a4598e48785c361309eb48a75453f0b86c38930a2529ec1b760ddb06f8a366c1b628da8b2782b99ebd4d5ea75453f0b86c2614a7b18dd8c76c63e289f514cd8c751433954f143c2914958a3a451e5a8fd866ec33b6199b0cd2d466,0xc637631db18cd8c71143b09cad43748a3f489ba44ed22726a3c50d9a44cd95385cc2fdc66ee33b719f142cdc66c50b98a92470f0b86c2613d2a28e4517ec537629db14e5147d42b362988a2ea26cf631bb18ed8c78a2b3631c450ec272c9e2a78f0b86c38930a25296263a731e228fd8a6ec53b629ce28cd,0xc27af60dbb06ed837c51b360db146d491143d145fb8cddc676e33f5199b8cdd467313a6941ec1b760ddb06f8a366c1b628da8bd826ec13b609f144d45166c136289a4722749283278f0b86c2613d7b18dd8c76c633631c450ec274a285fa30dd18768c322859a30e3506dc8983f85c361c49852926c64e1e,0xc8a2fd8a6ec53b629ce28cd8a6228ba89b3290aa43d826ec13b609f144cd826c513c8a44e94487b02dd8176c0be2859b02d8a178944a91c90f0b86c2614a5a8acd457ec237611db08e62866c23909d3290f611bb08ed84731433611b144f22913a5120ee13b709f142cdc26c50bc4a2548e483521e170d84,0x3c2e1b098529e170d84c2942615] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31,p0_32,p0_33,p0_34,p0_35,p0_36,p0_37,p0_38,p0_39,p0_40,p0_41,p0_42,p0_43,p0_44,p0_45,p0_46,p0_47,p0_48,p0_49,p0_50,p0_51,p0_52,p0_53,p0_54,p0_55,p0_56]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 34 r0 [0x651240e30a206102005a248b0985e3f1d894a89a48a079c69859449038c2881840800e9142c28930bc7e3b12d4d24503ce34c2ca2481c61440c20400328b084b34651a472261c0a05046168a27e2f1d89e9c4048b84c38140f05043160907d2e990929f279cca677242d0f84c5b19896b6331296e4542a11,0x85103081007cd30786c3f178969c50a2692281e71a61651240e30a20610200d9650caa55ca65c2a1515349140f38d30b289207185103081005ce4464522e130e05028292281e71a61651240e30a2061020099c808920d2d97c9e73299dc90aaa2692281e71a61651240e30a206102007aaa2692281e71a61,0x165544d24503ce34c2ca2481c61440c20403348c165544d24503ce34c2ca2481c61440c20402f3cc165544d24503ce34c2ca2481c61440c20402b34c1e1b0fc5e25aaa89a48a079c69859449038c2881840804e7163c361f8bc4a5551349140f38d30b289207185103081008d551349140f38d30b2892071,0xca2481c61440c20404b3900b28785c23160907d2e92559551349140f38d30b289207185103081011d65544d24503ce34c2ca2481c61440c20404358c165544d24503ce34c2ca2481c61440c20403f54c165544d24503ce34c2ca2481c61440c20403b50c165544d24503ce34c2ca2481c61440c2040374cc,0xcaa89a48a079c69859449038c288184080be9182caa89a48a079c69859449038c288184080b68982caa89a48a079c69859449038c288184080ae798322917098535551349140f38d30b289207185103081014ce4c64522e130a6b22917098505349140f38d30b289207185103081013d3404d24503ce34c2,0x9148d85c261415544d24503ce34c2ca2481c61440c2040735544d24503ce34c2ca2481c61440c20406f34c13407872291b0b84c29ae8fc4c2d178969c50b2aa2692281e71a61651240e30a206102035acaa89a48a079c69859449038c288184080cea982caa89a48a079c69859449038c288184080c6a182,0x1c61440c20408b5d65544d24503ce34c2ca2481c61440c20408750c1759551349140f38d30b289207185103081020d2305d65544d24503ce34c2ca2481c61440c20407f44c1759551349140f38d30b28920718510308101ecf305d65544d24503ce34c2ca2481c61440c20407734c1e1c8a46c2e130a6bc3,0x786c39148b84c29aaa89a48a079c69859449038c288184081367262680aa89a48a079c69859449038c2881840812e7203a3f130b45e25aaa89a48a079c69859449038c28818408126aa89a48a079c69859449038c2881840811e9a02c39148f85c2614d38b1d1f8985a2f1295d65544d24503ce34c2ca248,0x59551349140f38d30b28920718510308102cd53059551349140f38d30b28920718510308102bd43059551349140f38d30b28920718510308102ad23059551349140f38d30b289207185103081029d13059551349140f38d30b289207185103081028cf3059551349140f38d30b289207185103081027cd30,0xe71a61651240e30a206102063a260c2eb2aa2692281e71a61651240e30a2061020619e60c2eb2aa2692281e71a61651240e30a20610205f9a60f0d8722917098535759551349140f38d30b28920718510308102ece4c786c39148b84c29af0d872291709850565544d24503ce34c2ca2481c61440c2040b7,0x610206fb060c2eb2aa2692281e71a61651240e30a20610206dae60c2eb2aa2692281e71a61651240e30a20610206bac60c2eb2aa2692281e71a61651240e30a206102069aa60c2eb2aa2692281e71a61651240e30a206102067a860c2eb2aa2692281e71a61651240e30a206102065a460c2eb2aa2692281,0x30bacaa89a48a079c69859449038c288184081c6c2eb2aa2692281e71a61651240e30a20] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 9 e0 x0) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end W3Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
