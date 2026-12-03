import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H3.R1.H3`

Closes all even cubic orders up to `N = 28` avoiding `C4, C8, C16` using 960-bit
bitmask certificate streams (285 words across 32 chunked leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,11)]
def x0 : List (Nat × Nat) := [(4,8),(4,9),(5,8),(5,9)]
def r0 : AtlasEntry := (18, e0, x0)
def p0_0 : AtlasEntry := (22, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,14)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 28 22 p0_0 [0x98d94c69cd4998c14e60a68db3c499a2b526630539829a36cf126682b6d3a368f1247902b48159eaca0cb71e0a8d0546a226a18c18dc1066083a785a6b0f0106808330a71c54662a3da09e5b8f054682a3555098f6ac796e3d8f1aea9e67b2b32029ec4cd154f33d9599014f626682a1e1e70709870a8549,0xc14ecb674933cd59ed3cd0583c3818cc0c724331219d1e0d1a87c0836041a72cb663053a099e6acf61e68ab2d98c14e82679ab3d879a0ae7870c19860e9a864d43a685f1a0d8d06e14e76acdb5674d336029ecccd15dab36d59d34cd80a7b3334154f196e3c151a0a8d44f8733c39ebe0edb47243344a1f2,0xc5076283cb49ed84f2d86bcf151d8a8f2d0fb607cb71ab2ab898298c14d80a7d190a2b258731e318f1f242dc707e1664d1130531829b014fa3214164b0e62c63163e585b8a0ec2cc98298c14d80a7d190a2a6808a031385429e9c4c662639219890ce9f068d43e241b120d393053b2d9d24cf3567b4f3454,0xd759663c151a0a8f1546a289c03046305360299014fa2d190ea6a28c3ccd8c4cf6c36e2433121d5b4f127a1899ed86dc4866243ab69e24f59213d261f150d8a878a835d6498f054682a3c551a8a07098298c14d80a7d190a1260a630536029f46428c9a0260a630536029f46428a98298c14d80a7d190a0b,0xb0b0782a34151a8a8706b418e18de18670c3ca59a52cf6967c1660e18d90c6486370f2593315d0e18d90c64863e4b2662b2e171f2b8f8946c4a351384c38542a6a6700c118c14d80a64053e8b4643a9a8a10f3363173db0db8b0cc58756d3c49e862e7b61b716198b0eada7893d6c84f5987c54362a1e2a0,0x31a560f8606c303d8b1b0ac86695a3e341b1a0e629ac2c1e0a8d0546aaa9c062c661636171ed04f0b0782a34151c4558251b3471b448e9547dd23c891e40ed20767cbaa062c661636171ed04f0b0782a34151c4555ad234a81f060d83073c23e0b2a70c69583e081b040f62c6c29219a568f0106808398a6,0x4a358c58241c49f1c54662a3c571e0a8d0547494b513828cc147ad83a4b1ae980a64053a4b9e8514c0532029d25cf42829ac2c7018b19858d85c7b413c2c1e0a8d054711520946cd3c6d323a551f7c8f5a47903b481d9f2ea018b19858d85c7b413c2c1e0a8d054711516b48d2a07c38361c1cd08f82cabc,0x90684839219a7352674db3c959e53ce60a68ad499d36cf256794f39829a0ada5f95c2a1564f5062b8f054682a3510f1edc8c6646353c1a650f9106c88330cc538a263dab19828f04c7426361284cd35664053d899d3ccd14a1334d599014f62674f334126a8f6247906b48359ea8b07835e85afc2d7946b,0x85a28a7a00e54db326d9cc14c60a6c0539b61d45094db326d9cc14c60a6c0539b61d45094db326d9cc14c60a6c0539b61d45193404501f0937849e84cf238140b2be046f023d091ed2ef73c160b52cc8f849bc24f426791c0a0595f09b784de526d2937893d62b8f054682a3513920cc907af831219a368f,0xd263f151e128d4992c371c198e0fc2ba71219890e83c13d4d10c0532029d464282daf1ad78d8747ca63b151e0a8f0946a46965b8a0cc50761c0ae9c5066283b0e0574c14320a1d04827a9a022806241d8a8dc547890ba241e478f054662a3527904e58276170e0574c0532029d464395c2a0980a64053a8c,0x60299014ea321416c563c1c49f361c6b0e3f0c1d342d1b46643370a72a78d831ac18fc1074f0b46d1890ccc29ca1e1c14660a3a0e85858da370d9986cd63b1c49f2cc070519828e83a1613070fc54762a3b2f1f298f0b0783a3526258dc2866143a0ac4f53603014c80a75190e9514b7e361d1d8a8e8747,0x6e083b0419820e9e168da312199853943c3014c80a75190a29c54762a33151d0e8f9cc7e2a3c251a9268860299014ea3214578a8ec54662a3cc85d320f27c6e2a3523014c80a75190e5514f443014c80a75190a096bc6e2a33151d0e8f94c762a3c151e128d48e2833141986c3815d3014c80a75190a2a68,0x705834120e24f9e18370c1d860cc3074d0b46d1990cdc29ca9e3c10] = true := by decide +kernel
def p0_1 : AtlasEntry := (22, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,15)], x0 ++ [(18,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 28 22 p0_1 [0x98d94c69cd4998c34e61a68db3c499a2b526630d39869a36cf126682b6d3a368f1247902b48159caca0c971e0a8d0546a227a18c18dc1066083a785a7b0f0106808330a71c54662a3da09e4b8f054682a3555098f6ac796e3d8f1aea9e67b2b33129ec4cd154f33d9599894f626682a1c1c78709870a8549,0x75145596ce92679ab3da79d45058383818cc0c724331219d1e0d1e87c0836041a72cb674133cd59ec3cea28ab2d9d04cf3567b0f3a8a0ae7070c19860e9e864f43a685f1a0d8d06e14e76acdb5674d337129ecccd15dab36d59d34cdc4a7b3334154e192e3c151a0a8d44f8733c39ebe0ecb472433cca1f2,0x751b0a0bc5076283cb49e584f2586bcf151d8a8f2d0f9607c971ab2ab898698c34dc4a751b0a2b258731e318f1f242dc707e1664d1130d31869b894ea3614164b0e62c63163e585b8a0ec2cc98698c34dc4a751b0a2a6808a031385429c9c4c662639219890ce9f068f43e241b120d3965b3a499e6acf69e,0x62a1a2a0d759663c151a0a8d1546a289e030c630d360699034ea251b0ea7a28c3ccd8c4cf6c36e2433121d5b4f12721899ed86dc4866243ab69e24e59213d261f150d8a868a835d6498f054682a34551a8a07898698c34dc4a751b0a1261a630d37129d46c28c9a0261a630d37129d46c28a98698c34dc4a,0x808398a6b1b0782a34151a8a8787b418e18de18670c3ca59a52cd6967c1660e18d90c6486370f2593315d0e18d90c64863e4b2662b2e371f3b8f8946c4a351384c38542a6a6780c318c34d81a640d3a8946c3a9e8a10f3363173db0db8b0cc58756d3c49c862e7b61b716198b0eada789396c84f5987c543,0x8f82cabc31a760f8606c30358b1b0ac8669da3e341b1a0e629ac6c1e0a8d0546aaa9e066c663636371ed04f1b0782a34151c4558251b3471b448e9547dd23c891e40ed207674baa066c663636371ed04f1b0782a34151c4555ed234e81f060d83073c23e0b2a70c69d83e081b040d62c6c29219a768f0106,0xc2d7946b4a358c58241c49d1c54662a3c771e0a8d0547494b513868cc347ad83a4b1ae981a640d3a4b9f8514c0d32069d25cfc2829ac2c7819b198d8d8dc7b413c6c1e0a8d054711520946cd3c6d323a551f7c8f5a47903b481d9d2ea019b198d8d8dc7b413c6c1e0a8d054711517b48d3a07c38361c1cd0,0x219a168f090684839219a7352674db3c959e53ce61a68ad499d36cf256794f39869a0a5a5f95c2a1564e5063b8f054682a3510f1edc8c6646353c1a6d0f9106c88330cc538a263dab19868f04c7426361284cd356640d3d899d3ccd14a1334d599034f62674f334126a8f6247906b48359ca8b07835e85af,0x640d3e8d84a28a7200f54db326d9cc34c61a6c0d39b61f45094db326d9cc34c61a6c0d39b61f45094db326d9cc34c61a6c0d39b61f45193404501f0937849e84cf238140b2be046f023d091ad2ef73c160b52cc8f849bc24f426791c0a0595f09b784de526d2937893963b8f054682a3513920cc907af831,0x8a8f8747d263f151a128d4992c371c198e0fc2ba71219890e83c1394d10c0d32069f46c282daf1ad78c8747ca63b151e0a8d0946a42965b8a0cc50761c0ae9c5066283b0e0574c14320a1d0482729a022806241d8a8dc547890ba241e478f054662a3527904e58276170e0574c0d32069f46c395c2a0981a,0x1b0a2a68060699034fa361416c563c1c49d361c6b0e3f0c1d342d0b46643370a72a70d831ac18fc1074f0b42d1890ccc29ca1c1c34661a3e0a85858da370d9986cd63b1c49d2cc070d19868f82a1611070fc54762a3b2f1f298f1b0683a3526258dc2866143a0ac4e53603034c81a7d1b0a9514b7e321d1d,0xca9c3c106e083b0419820e9e1685a31219985394383034c81a7d1b0a29c54762a33151f0e8f9cc7e2a34251a9268860699034fa3614578a8ec54662a3cc85d320f27c6e2a3523034c81a7d1b0e5514e443034c81a7d1b0a096bc6e2a33151f0e8f94c762a3c151a128d48e2833141986c3815d3034c81a7d,0x705834120e24e9e18370c1d860cc3074d0b42d1990cdc29] = true := by decide +kernel
def p0_2 : AtlasEntry := (22, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,16)], x0 ++ [(18,14),(18,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 28 21 p0_2 [0xc8d8c58f6d36e2d33169d5b0f128a18b1eda6dc5a662d3ab61e2515b613c261f2a0f0a8685435d65b8f9547a2a35151a89e800c198c10d80864043e0b0663a9a09f0f2363123db4db894cc4a756c3c4a286247b69b71299894ead8789456584f0987ca83c2a1a150d7592e3e551e8a8d4546a27201c26149,0x1e490ea486c21821cc10d1b478923af919e86087304346d1e248ebe4672b2832cc7a2a35151a89b486206360419020e9e169a43d041a820cc29c615190a8f6c279663d151a8a8d554243daa1e5b0f6386baa791eca8c8087b1233d53c8f65464043d8919ca8888a003066304360219010f82c198ea682743,0xc22180c640639319898ce8f079a43c041a020d3965a31821d048f3547b0e33d5968c60874123cd51ec38ce57443060c8307da436d21d342f0d06868370a73b546daa3a691b010f66467aed51b6a8e9a46c043d9919caa88cb31e8a8d4546a2161db61ccb0e76ca39319e490f14c68a6398a72db47306346a,0x70a8e85479687d903e598d5955c4c10c6086c043e0cc4f592e398e18c70f9296e3a3e0b3267898218c10d8087c1989cb25c7314318a1f2d2dc54741664c10c6086c043e0cc4f53383ce189d2a9514c2632131c98cc4c674f83cd21e120d09069c9821d968e92479aa3da719ea608765a3a491e6a8f69c672,0x5358483d151a8a8d4544034a0c78c6f8c33c61e52cf6966b4b3e0b3078c6cc632631b86638944ae878c6cc632631cc71289597098f94c784a34251a89c261d2a95353404c10c6086c043e0cc4e930431821b010f83313e4ce130431821b010f83313d4c10c6086c043e0cc4e5c283a141e5a4f642784c35e,0x5f18d2907f163c181a0c0d8566334a51e1a0d0d07314d6120f4546a2a355550031e33131b098f6c278483d151a8a8e22ac128d9a3cda2674ab3ee99e44cf6076b03b465d5031e33131b098f6c278483d151a8a8e22aad291ea40e7847818340c1f05953c634a41fc58f0206810361498cd2947a0835041cc,0x35ad1ac42d128e2518c2a32151e298e9297a2a35151a89c1066083d6d1d250d74c0432021d258f627a60219010e92c7b1394d616400c78cc4c6c263db09e120f4546a2a388a904a3669f36999d2acfbe67ad33d81dac0ed197500c78cc4c6c263db09e120f4546a2a388a8b4a47a9039a11e0e0d0707c165,0x98cd19472633d241a920d39a923a6d1e4a8f29c730433d6a48e9b4792a3ca71cc10ce5652fcae954ab28a8314c7a2a35151a894f062c7b62319118f648788834441986629c4d59ec4cf60d6b06b10b44a28adaa19820f048742435d26a8c8087b123a7919e935464043d891d3c8ce54583c1af42d7e16bda,0x4153a8945153383ce082a6d19368e608630436021cdb4e8274a6d19368e608630436021cdb4e8274a6d19368e608630436021cdb4e827c99c1e70f849bc24f426791d0a8595f0237811e848f2977b9c0a05a96647c24de127a133c8e8542caf84dbc26f6936b49bc4a2b14c7a2a35151a8989064483d7c18,0x6083b0e0584e1c3e151d0a8ecac7c563c241f0e8d49897370a99854ea2a1454d80c0432021d0663853d2dd8dc74742a3b1d1f258f8547c4a35264b8dc74663a3e0ae9c4a66253a8f451533c3010c80874198e14e5b5635ab1b8e8f96c742a3e251e8a8d48c2cb715198a8e83a15d38a8cc54741d0ae982a6,0x1d06627a99c180864043a0cc4e4c583a151b0a8f16174583c8b190a8f4546a4f289cb44e82c1d0ae980864043a0cc72a7260219010e83313d44e1a150f47128cd071a838f83074d0b4651998cdc29caa2340c6a063e041d3c2d1946263330a7288870419820ec38161636cdc34661a350e87128cb301c106,0xa72a88e041b020e81064083a785a328c4c66614e5110c0432021d06627a6151d0a8c854763a3e771f0a8f8946a499e180864043a0cc4f5c2a3a15190a8f36174d83c9b1b0a8d48c0432021d0663953d44f0c0432021d0662725ab1b0a8c854763a3e571d0a8f8947a2a35238a8cc54641a0e8574c043202,0x1d168d44a389467060d8307418320c1d342d194666337] = true := by decide +kernel
def p0_3 : AtlasEntry := (23, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,17)], x0 ++ [(18,14),(18,15),(18,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 28 20 p0_3 [0x4f04e8791b18b1ada6dc5a662d3bb61e250431635b4db8b4cc5a776c3c4a0b6c278cc36741e350d1a86bacb71b3a8f4d46a6a3513d1018731861b030c81874120dc753c13e1e46c6246b69b71299894eed8789410c48d6d36e2533129ddb0f1282cb09e330d9d078d4346a1aeb25c6cea3d351a9a8d44e44,0x61c68543c921d490d8430c39861a168f12475f233d0c30e618685a3c491d7c8ce56506498f4d46a6a3511290c40c6c0832041d3c2d3c87a083504198538c6a32351ad84f24c7a6a35351aaa8487bd43db61ec70d754f23db519890f62467aa791eda8cc487b123395101044061cc6186c0c32061d048371d,0xa3da71d04e58403018c80c726731339d1e0d148780834041a72db474123cf51ec38e827ab6d1d048f3d47b0e3a09cae8060c19060e94864a43a685e1a0d0d06e14e77a8dbd474d237121ecc8cf5dea36f51d348dc487b3233955019263d351a9a8d442c1b6c19960cec9472673cb21e298d14c7714e4b68e,0xdb49e484f4986bce351d1a8f6d0f9207c931ab2ab898618c30dc48741b89eb25c731c318e1b252dc747c1664cf130c31861b890e83713964b8e6286314365a5b8a8e82cc98618c30dc48741b89ea67079c313a552a0984c642639339899ce9f068a43c241a120d396da3a491e7a8f69c7413d5b68e92479e,0xa728f4106a083b8a6b1907a6a35351a8a88879418f18df18678c34a59ed2cd6967c1660f38d99c64ce330dc712895d0f18d98c64c6398e2512b2e331b398f094684a351384c3a552a6a68898618c30dc48741b89d2618630c37121d06e27c99c2618630c37121d06e27a98618c30dc48741b89cb8d074683,0x23c1c1a0e0d82cabe71a720de3c783034181b0acce69ca3c341a1a0ee29ac641e9a8d4d46aaaa2067c666636331ad84f1907a6a35351c4558251b3479b44ce9d67dd33c899ec0ed607684baa067c666636331ad84f1907a6a35351c4555e523dc81cf08f0306818360b2a79c69c8378f1e040d0206c29339,0x7835e85afc2d7b46b5a35885a251c4a118d4646a3c731d252f4d46a6a3513860cc307eda3a4a1ae9818640c3a4b1fc4f4c0c32061d258fe2729ac2c8819f19998d8cc6b613c641e9a8d4d4711520946cd3e6d333a759f7ccf5a67b03b581da12ea019f19998d8cc6b613c641e9a8d4d4711517948f720734,0x13120c8907af831339a128e4ce7a4835241a73524745a3cb51e538e61867ad491d168f2d4794e398619ca4a5f95d2a95650506398f4d46a6a35129e0c58b6c4632231ed90f1106888330dc5389eb3d899ec1ad60d6216894505bd4330c1e090e8486ba4f519030f62474f233d27a8c8187b123a7919ca8b0,0x8a8e83a15d3054c82a75128a0a67079c11545a322d1cc30c6186c0c38b69f04e945a322d1cc30c6186c0c38b69f04e945a322d1cc30c6186c0c38b69f04f93383ce1f0937849e84cf23a150b2be046f023d091a52ef738140b52cc8f849bc24f426791d0a8595f09b784ded26d693789416398f4d46a6a35,0xd0e25096603860cc307e140b08c387c6a3a351f958d8ac78c8361d1a9312e6e15330a9d4542829b01818640c3e0dc50a7a7bb198e8e8d47e3a364b1f1a8d8946a4c971b8e8cc747c15d3894cc4a751e8a0a67860619030f8371429cbeac6f56331d1b2d8e8d46c4a3d351a908596e2a33151d0742ba71519,0x341d0ae9818640c3e0dc4f53383030c8187c1b89c98b0746a36351e2c2e8b0791632351e9a8d49e5139689d0583a15d3030c8187c1b8e54e4c0c32061f06e27a81c342a1e8e2509a0e35071f060e9a1684a33339b85395406818d40c7c083a785a128c4ce6614e5100e18330c1f8502c2c2d9b868cc346a1,0x3a685a128ccce6e14e5501c0836041d020c81074f0b4251899ccc29ca201818640c3e0dc4f4c6a3a35191a8fc746cee3e351b128d4933c3030c8187c1b89eb8d4746a32351e6c2e9b0793636351a91818640c3e0dc72a7a81e1818640c3e0dc4e4f563635191a8fc746cae3a351b128f4d46a4715198a8c8,0x3a2d1a89471284e0c1b060e8306418] = true := by decide +kernel
def p0_4 : AtlasEntry := (24, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,14)], x0 ++ [(18,14),(18,15),(18,16),(18,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 28 21 p0_4 [0x2c93d70b8d85c7c4a36251d6d2d4574c7c24de12765a3d029e0502ccf815bc0aeb68fa12bca15a50af6ab53a599052a352d1f0b8d85c7c4a36251d2d2d4452a352d1f2d2f85c6c2e3e251b128ea2ac7281e12765a3d029f814f0281653c0af4257e12bca15a50af92c93d70b8d85c7c4a36251d2d2d4564c,0x799f63cdb1e7b4b32029a2a9e67d8f36c79ed2cc80a682a1e1e70709870a854d7c24de12765a3d029e0502ccf815bc0aeb68fa12bca15a50afeaf53a5d9056a356d1f0b8d85c7c4a36251d6d2d4456a356d1f6d2f85c6c2e3e251b128ea2ac7281e12765a3d029f814f0281653c0af4257e12bca15a50af9,0x13014c80a7cd66e15050387ca6de537b69b5b4df2592c49c11f72cdb967c3336199b014e9a6684ab03e536f29bdb4dada6f92c96172d8d96c7c4a36251a8b2527b613e161b0b0f4a57c74363a1b32cb4fc9236491a328f2056902b3d6141cb6365b1f128d8946a271d198e8f2827cb6365b1f128d8946aca,0x847c58362c1f1c0d8e072523a0b73d047c2c36161f1d0d8e87a123696504f85c6c2e3e251b128e22aae171b0b8f8946c4a35150e03173cb0ded86d6c36e2c33161d4b4f827cf1d1f598dacc6c4a3c5d1a8980a64053e6b350a8a89c06267961bdb0dad86dc4866243a969d04f963a3e931b498f89478ba35,0xcc568386364319218d9b8542aeb8ac7c2e36171f128d8946a2b9c070c7968b64319218f295694ab98af070c6c8632431f370a85597158f85c6c2e3e251b128d456384b08f8b06c583e381b1c0e4a47416e7a08f8586c2c3e3a1b1d0f4246d2ca09f0b8d85c7c4a36251c4545c2e36171f128d8946aaa9c25,0x84de526d2937c9649eb8ac6c563e251b128d446383a5a5f0b0d8587a12be3a1b1d0e6526cca659d7ccf41a6a0d3c9d9cc14d04f507158d8ac7c4a36251a88c746d013e2b1b158f8946c4a3d0c9ab14267c1336099ed2cc80a74f33417048d8247b4a3c835a41acf546060e03863cb45b218c90c794ab4a55,0x64053d0a8642d1463d01c964e0502ca6dd1da12f34a7d1e368f1ed28f217690bb3e7a04f85c6c2e3e251b128f4226a2ab2392c9c0a0594f093cf21ed0cd6867974352d1e0502d4cf29f438da1c794a3c84da426cf54641cbe136f09bca4da526f92c93e265ce60a63053a699e874d43a799734254f1f09b7,0x3014c80a7a150c8509b0435821c482dc08660438b69904f96403014c80a7a150c8509b14358a1d482dc2866143a0904f97406c50d6287520b70a19850e82413e59011402da2d80a] = true := by decide +kernel
def p0_5 : AtlasEntry := (24, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,15)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 28 21 p0_5 [0x2c93971b8d8dc7c4a36251d6d2d4574c7c24de12765a3d029e0502ccf815bc0ae968fa12bca15a50af6ab53e599052a352d1f1b8d8dc7c4a36251d2d2d4452a352d1f2d2f8dc6c6e3e251b128ea2ac7a81e12765a3d029f814f0281653c0af4257e12bca15a50af92c93971b8d8dc7c4a36251d2d2d4564c,0x799f63cdb1e7b4b33129a2a9e67d8f36c79ed2ccc4a682a1c1c78709870a854d7c24de12765a3d029e0502ccf815bc0ae968fa12bca15a50afeaf53e5d9056a356d1f1b8d8dc7c4a36251d6d2d4456a356d1f6d2f8dc6c6e3e251b128ea2ac7a81e12765a3d029f814f0281653c0af4257e12bca15a50af9,0x13034c81a7cd66e150503c7ca6de537b69b5b4df2592c49c31f72cdb967c3336199b894e9a6684ab03e536f29bdb4dada6f92c9617258d92c7c4a36251a8b25279613e961b4b0f4a57c74363a1b32cb4fc9236491a328f2056902b396141c96364b1f128d8946a271d198e8f2827c96364b1f128d8946aca,0x847cd8366c1f1c0d8e072523a0b73d047c6c36361f1d0d8e86a123696504f8dc6c6e3e251b128e22aae371b1b8f8946c4a35150f03173cb0ded86d6c36e2c33161d4b4f8274f1d1f598dacc6c4a345d1a8981a640d3e6b350a8a89e06267961bdb0dad86dc4866243a969d04e963a3e931b498f89468ba35,0xcc568386364319218d9b8542aeb8ec7c6e36371f128d8946a2b9e070c7968b64319218f295694ab98af070c6c8632431f370a855971d8f8dc6c6e3e251b128d4563c5b08f9b06cd83e381b1c0e4a47416e7a08f8d86c6c3e3a1b1d0d4246d2ca09f1b8d8dc7c4a36251c4545c6e36371f128d8946aaa9e2d,0x84de526d2937c9649cb8ec6c763e251b128d446383a5a5f1b0d8d87a12be3a1b1d0e6526cca659d7ccf40a6a053c9d9cc34d04e5071d8d8ec7c4a36251a88c7465013e3b1b1d8f8946c4a350c9ab14267c1336099ed2cc81a74f33417048d8247b4a3c835a41ace546060f03863cb45b218c90c794ab4a55,0x640d3f0b86c251463901c964e0502ca6dd1da12f34a7d1e368f1ed28f217690bb3a7a04f8dc6c6e3e251b128d4226a2ab2392c9c0a0594f093cf21ed0cd6867974352d1e0502d4cf29f438da1c794a3c84da426ce54641ebe136f09bca4da526f92c93a265ce61a630d3a699e854d42a799734254e1f09b7,0x3034c81a7e170d8509b0435821c482dc08660438b69904e96403034c81a7e170d8509b14358a1d482dc2866143a0904e97406c50d6287520b70a19850e82413a59011402da2d81a] = true := by decide +kernel
def p0_6 : AtlasEntry := (24, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,16)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 28 20 p0_6 [0x964a2b84c6c263ada5e128d0946a2ba63e126f093b2c1e814f42a1664c10ca5463043a9d1b010e96c739633a599052a352d1f098d84c74b4bc251a128d4452a352d1f2d2f84c6c263c251a128ea2ac8281e1276583d029f814f42a1653c0af4257e12bda15ad0af92c9457098d84c74b4bc251a128d4564c,0xc808794ab989f28747c2636131f2e8f0946a260219010f9acdd29c9c807098535f0937849d960f40a7a150b32608656a31821d4e8d80875b639cb19d2ec82b51ab68f84c6c263ada5e128d0946a22b51ab68fb697c2636131e128d094751564140f093b2c1e814fc0a7a150b29e057a12bf095ed0ad6857c,0x97874343a1b3060873043e491b248d19475f23396141c2636131e128d0946a261d190e8f2c27c2636131e128d0946aca791f638db1c7b4a320219ea9e47d8e36c71ed28c808672a2222801821ed82d6c16c0432021e52ae6274e1d1f098d84c7cba34251a8980864043e6b354a7a7a006087b60b5b05b010,0xa35555012423e3c1b1e0e4a4787034381d05b9ec23e261b130fc247874343a1b4b2c27c2636131e128d094711557098d84c784a34251a8a880f90dbc86f6c36b61bc4a25893833ee51b728f8646c3236021d348ce95607c86de437b61b5b0de2512c2e131b098f094684a35110e0f6427c4c36261e90ae94,0x3da55ad2ae62b41e31b318c98c6cdd2a9575ca63e131b098f094684a3515d003c63cb05b318c98c7b4ab5a55cc5783c6366319318f9ba552acb94c7c2636131e128d0946a2b2024847c78363c1c948f0e068703a0b73d847c4c36261f848f0e868743696584f84c6c263c251a128e22a2e131b098f094684,0x58ce95447c26de137b49b5a4df25928ae131b098f094684a35110e0e9617c4c36261e84ae6527874343a1b3299475f23d061a830f27473043394541c2636131e128d0946a261d190e8f84c6c263f0c9e128d0946ace091b048f69464043a7919eb8246c123da519010e9e4672a3030801e31e582d98c64c6,0x54d62a75a0b70a99854ea2514658e0f3872593a150b29b7473833cd29f478da3c6c043da51c694ce9ec13e131b098fc22784a34251a8aac8e4b2742a1653c24f3cc7b4335a19e5d8d4b07a150b533c87d0f36879e52cf6136b09b45519082f84dbc26f6936b49be4b2518996398218c10e9a47a1c350e1e6,0x3010c8087b158cc4e8c0432021ec563313a58e0b60b60219010f62b1989f227060219010f62b198e14e9b15358a9d682dc2a66153a8945197386c] = true := by decide +kernel
def p0_7 : AtlasEntry := (24, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,17)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 28 20 p0_7 [0x964a0b8cc6c663ada5e128d0946a2ba63e126f093b2c1e814f42a1664c30ca54630c3a9d1b030e72c74b633a599052a352d1f198d8cc74b4bc251a128d4452a352d1f2d2f8cc6c663c251a128ea2ac8a81e1276583d029f814f42a1653c0af4257e12bda15ad0af92c9417198d8cc74b4bc251a128d4564c,0xc818694abb89f28747c6636331b2e8f0946a260619030f9acdd29c9c887098535f0937849d960f40a7a150b32618656a31861d4e8d81873963adb19d2ec82b51ab68f8cc6c663ada5e128d0946a22b51ab68fb697c6636331e128d094751564540f093b2c1e814fc0a7a150b29e057a12bf095ed0ad6857c,0x97874343a1b30618730c3e491b248d19475f23396141d2636931e128d0946a261d190e8f2c27d2636931e128d0946aca791f638db1c7b4a331219ea9e47d8e36c71ed28cc48672a2020881861ed82d6c16c0c32061a52aee274e1d1f198d8cc6cba34251a89818640c3e6b354a7a7a206187b60b5b05b030,0xa35555116423e7c1b3e0e4a4787034381d05b9ec23e661b330dc247874343a1b4b2c27c6636331e128d094711557198d8cc784a34251a8a888f90dbc86f6c36b61bc4a25893873ee51b728f8646c3237121d348ce95607c86de437b61b5b0de2512c2e931b498f094684a35110e0f2427ccc36661e90af94,0x3da55ad2ae62b41e31b318c98c6cdd2a9575ce63e331b198f094684a3515d103c63cb05b318c98c7b4ab5a55cc5783c6366319318f9ba552acb9cc7c6636331e128d0946a2b222c847cf8367c1c948f0e068703a0b73d847ccc36661b848f0e868743696584f8cc6c663c251a128e22a2e331b198f094684,0x58ce95407c26de137b49b5a4df259282e331b198f094684a35110e0e9617ccc36661e84ae6527874343a1b3299475f23d021a810f274730c3394141c6636331e128d0946a261d190e8f8cc6c66370c9e128d0946ace091b048f694640c3a7919eb8246c123da519030e9e4672a3030881e31e582d98c64c6,0x54d62a75a0b70a99854ea2514258e0f3872593a150b29b7473873cd29f478da3c6c0c3da51c694ce9ec13e331b198dc22784a34251a8aac8e4b2742a1653c24f3cc7b4335a19e5d8d4b07a150b533c87d0f36879e52cf6136b09b4151908af84dbc26f6936b49be4b2508996398618c30e9a47a14350a1e6,0x3030c8187f178dc4e8c0c32061fc5e3713a58e0b60b60619030fe2f1b89f207060619030fe2f1b8a14e9b15358a9d682dc2a66153a8945097386c] = true := by decide +kernel
def p0_8 : AtlasEntry := (25, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,22),(19,24),(22,14)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 28 14 p0_8 [0x325b37259b7099984ced2c67a92cdb84ccc26769633d40e1791b3c8df6d0de2c67163d8af2f016780bf625b810cc08724a34969904f905c70b0fa587ca836541d4a4d952da392d1c404c60278140b72d0172da792d3de02cd017948b4a459eaac8e161f4b0f9506ca83a949b2b82c7c963e551b2a8d44f38,0x38b3d481a360f9206c9039c59af2da4e89393d41c163e4b1f2a8d9546a2e969f238fb1c7b4a3ca45a522c827ce961f23cfb1e7b4b3a961a0b82c7c963e551b2a8d454386a5cd52e72d0b9285b814cc0a751424b66e4b36e17330b9da58cf5259b70b9985ced2c67a89c352e6a9739685c942dc0a66053a8a,0x1f08b7845e522d29167cf845bc22f2d0f948b4a459f2e78f845bc22f858fd2c7ca45a522cf953c1cad2c7df23af91e6a8f2916948b3e68e16963e791d3c8f3547948b4a459f3270ed51b6a8f93c7d9e3ca45a522cf95387058f92c7caa36551a8b7c26] = true := by decide +kernel
def p0_9 : AtlasEntry := (25, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,22),(19,24),(22,15)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(22,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 28 14 p0_9 [0x325b37259b7099984ced2c67292cdb84ccc26769633940f1791b3c8df2d0de2c67163d8af2f016780bf625b810cc08724a34969904e905c71b0fad87ca836541d4a4d952da392d1c404c60278140b72d0172da792d3de02cd017948b4a459caac8e361f5b0f9506ca83a949b2b92c7d963e551b2a8d44e3c,0x38b3d481a160f9206c9039c59af25a4e893d3941c363e5b1f2a8d9546a2e969f238fb1c7b4a3ca45a522c8274e961f23cfb1e7b4b3a961a0b86c7cb63e551b2a8d4543c6a5cd52e72d0b9285b834cc1a7d1424b66e4b36e17330b9da58ce5259b70b9985ced2c67289e352e6a9739685c942dc1a660d3e8a,0x1f08b7845e522d291674f845bc22f6d0f948b4a459d2e70f845bc22f8d8fd6c7ca45a522ce95381ead2c7df23af91e6a8f2916948b3a68f16963e791d3c8f3547948b4a459d3278ed51b6a8f93c7d9e3ca45a522ce953c70d8f96c7caa36551a8b7c26] = true := by decide +kernel
def p0_10 : AtlasEntry := (25, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,22),(19,24),(22,16)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(22,14),(22,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 28 14 p0_10 [0x809e8542dcb405cb61e4b0f780b3405ed22d69168aab238787d3c3a949e2a0d1506cae131f498f15468aa3514500b4b3968dc946dc2c66163b4b9f4519258b70219810ea5a67296c3c961dc0866043529e9e805a59cb46e4a36e1233091da5cea28c92c5b810cc08752d33d4b61e4b0ee0433021e94e4e40,0x8d45be131e59ea40d19073cb3c481a240d79652744a0a2a0e131f498f15468aa35174b0f91e7d8f3da59ed22d6916514674b4f91c7d8e3da51d4b4ce5c263e931e2a8d1546a2a202f336799beca1be58cf2c7b15e44cdc266fd90770219810f4d8f413a3971c3c3e9e1d4a4f15068a83654b60e4b0710131,0x4c0cc6066e043a969d04e930331819e4a1dc08752d3a09d2e7098198c0ce5b4f25a77021d4b4e827479c1056973ef99d7ccf3567b48b5a45a33480b4b9f3cce9e679ab3da45ad22d1994076acdb567c9f3ecf9ed22d69168caa0384c7d263c551a2a] = true := by decide +kernel
def p0_11 : AtlasEntry := (25, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,22),(19,24)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(22,14),(22,15),(22,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 28 22 p0_11 [0xa150b72d0172d8792c3de02cd017b48b5a45a0aac8e3e1f5f0ea5278a834541b2b8cc7d663c551a2a8d450442d2ce5a37251b70b19858ed2e7d1424962dc18660c3a9699ca5b0f258770619830d4a7a7a2169672d1b928db848cc2476973a8a124b16e0c33061d4b4cf52d8792c3b830cc187a5393911158,0x6f84c7967a9034241cf2cf120689035e4949d128a82838cc7d663c551a2a8d45d2c3e479f63cf6967b48b5a4594509d2d3e471f638f694752d3397198facc78aa34551a8a888bccd9e66f9286f9633cb1ec5791337099bf241dc18660c3d363f04e8e5c71f0faf875293c541a2a0d952d8392c1c404c6027,0xf62c6b16370a6585f16378b1ec58d62c6995d516130731839b830ea5a7c13a4c1cc60e7b2877061d4b4f8274b9c260e6307396d3c969dc18752d3e09d1e70455a5cfbe675f33cd59ed22d691684d222d2e7cf33a799e6acf6916b48b426511dab36d59f27cfb3e7b48b5a45a12a88e331f598f15468aa351,0xe836741e4a4ed286cae1b1f3a8d9d4764a3513d70780b7845edb4f4097e04bca45a522f25a67ce161f3a0d9d076943c949b2b82c7cea36751d928d44e5c5d6190134809ec04d6026d94ce4622a4f8b1bc58f62c6b16370a6585f16378b1ec58d62c6995d556190134809ec04d6026d94ce4622acf8b1bc58,0x6027d9556525d292fb4975a4bf154545c1e02de117b6c3d025f812f2587b48b5a45a1299879293b4a1e3a0d1d06cae331d928f1d468ea3514570780b7845edb0f4097e04bc961ed22d69168ca261da50f25278e834741b2b84c764a3c751a3a8d4505c1e02de117b6d3d025f812f2916948bc9699d38d87c,0xd1d968d44e606161a133f099e524d2927b4935a49f85a9949b4a4ded26d6937e16164a4f6d27a12bca15a50af6856b42b6a6525d292fb4975a4bf95454602ebe136f09bf8f1bc78f63c6b1e3f0b1320269013d809ac04fb2a24809ec04d6027d9515570d09bf8f1bc78f63c6b1e3f8ee58990134809ec04d,0x14580780b7845ccb0f4097e04bcb61ed22d69168ca261da50f2d278f8347c1b2b84c765a3c7d1a3e8d450601e02de11732d3d025f812f2916948bcb699d38d87cf8367c1e5a4ed286cae1b1f3e8d9f4765a3513d80780b7845ccb4f4097e04bca45a522f2da67ce161f3e0d9f076943cb49b2b82c7cfa367,0x75a4bf954545c30be136f09bf8f1bc78f63c6b1e3f0af320269013d809ac04eb2a24809ec04d602759515580d09bf8f1bc78f63c6b1e3f8ee57990134809ec04d602759556525d292fb4975a4bf15454601e02de11732c3d025f812f2d87b48b5a45a1299879693b4a1e3e0d1f06cae331d968f1f468fa35,0xc7d163e2a1b150e5296a2d4b1efc8e7e47aaa3ca05a502cf8e507058fa2c7c54362a1ca52d4494a3e0b1f458f8a86c543d009a804d59c0e3e871ed28fc21790ab48559ea8c8732165a133f099e524d2927b4935a49f85a9949b4a4ded26d6937e15d65a4e6527a12bca15a50af6856b42b6a6525d292fb49,0x8f3870d8fa6c7c54362a1ca52d45a963df91cfc8f5547940b4a059d1ea0e1b1f4d8f8a86c54394a5a892947c363e9b1f150d8a87a0135009ab381c7d0e3da51f842f215690ab395190f647c02de017a10bca05a502cf9f08b7845e812f2916948ba49d2e78f805bc02e5b4f25a7d085e502d28167c71e382,0xa05a32088e0f1f478e5297854342a1a8b52e7bf339f99eaacf6816b40b464141c1e3e8f1ca52f0a868543512528f83c7d1e3f009b804f0a86854356703cfa1e7b4b3f085ec2ad61568aa3220c8f805bc02f4217940b4a059d3e016f00bcd83e842f2816940b3a5ce1f00b7805cb69e4b4fa10bca05a502ce,0x2f6816b40b424501c3e3e9f1ca52f0a868543516a5cf7e673f33d559ed02d6816848a8387c7d3e394a5e150d0a86a24a51f0f8fa7c7e0137009e150d0a86ace079f43cf6967e10bd855ac2ad054644591f00b7805e842f6816b40b467c22de117a04bda45ad22e9284ba23e016f00b96c3c961f4217b40b5,0x64d24e8f5c7812f2916948b4969f2593493e3970cacd09fc6cde367b1b358d9ac763b95e5590ca4781c784fe166f0b3d859ac2cf32b1626784fe166f0b3d859ac2cf32b15d7804dc027a0135009e6632aaa323e016f00bd085ed02d681684f805bc02f320fa10bda05ad02d097407c02de0172d8792c3e84,0x362b15e6c562bce651b328f20269013d809ac04d4985c5571cf036781fc38de1c7b0e35871b8589c6076303e404d2027b0135809f15495605171e04b4961ed22d6917c964d250915c7812d2587b48b5a45f259349464171e04bca45a522d25a7c9] = true := by decide +kernel
def p0_12 : AtlasEntry := (25, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,24),(19,23),(23,14)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 28 14 p0_12 [0x32db37659b7099984cef2c67ab2cdb84ccc26779633d40e1791b3c8df6d0de3c671e3f8ad2f016780b7625b810cc0872ca35969904f905830b0da587ce836741dca4d956da3b2d1c404c60278140b72d0176da7b2d3de02cd017948b4a459eaac86161b4b0f9d06ce83b949b2982c6c963e751b3a8d44f38,0x38f3d481a360f9206c9039c79ad2da4e89393d40c16364b1f3a8d9d46a2f969b238db1c7bca3ca45a522c827cf961b23cdb1e7bcb3b961a0982c6c963e751b3a8d454386e5cd72e76d0bb285b814cc0a751425b66ecb36e17330b9de58cf5659b70b9985cef2c67a89c372e6b973b685d942dc0a66053a8a,0x1f08b7845e522d29167cf845bc22f2d0f948b4a459f2c78f845bc22d858ed2c7ca45a522cf953c1caf2c7df23af91e7a8f2916948b3e68e17963e791d3c8f3d47948b4a459f3270ef51b7a8d93c6d9e3ca45a522cf95383058d92c7cea36751a8b7c26] = true := by decide +kernel
def p0_13 : AtlasEntry := (25, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,24),(19,23),(23,15)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,22),(23,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 28 14 p0_13 [0x32db37659b7099984cef2c672b2cdb84ccc26779633940f1791b3c8df2d0de3c671e3f8ad2f016780b7625b810cc0872ca35969904e905831b0dad87ce836741dca4d956da3b2d1c404c60278140b72d0176da7b2d3de02cd017948b4a459caac86361b5b0f9d06ce83b949b2992c6d963e751b3a8d44e3c,0x38f3d481a160f9206c9039c79ad25a4e893d3940c36365b1f3a8d9d46a2f969b238db1c7bca3ca45a522c8274f961b23cdb1e7bcb3b961a0986c6cb63e751b3a8d4543c6e5cd72e76d0bb285b834cc1a7d1425b66ecb36e17330b9de58ce5659b70b9985cef2c67289e372e6b973b685d942dc1a660d3e8a,0x1f08b7845e522d291674f845bc22f6d0f948b4a459d2c70f845bc22d8d8ed6c7ca45a522ce95381eaf2c7df23af91e7a8f2916948b3a68f17963e791d3c8f3d47948b4a459d3278ef51b7a8d93c6d9e3ca45a522ce953c30d8d96c7cea36751a8b7c26] = true := by decide +kernel
def p0_14 : AtlasEntry := (25, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,24),(19,23),(23,16)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,22),(23,14),(23,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 28 14 p0_14 [0x809e8542dcb405db61ecb0f780b3405ed22d69168aab218786d3c3b949e3a0d1d06ca6131b498f1d468ea3514500bcb3b68dd946dc2c66163bcb9f4519658b70219810ee5a672b6c3d961dc0866043529e9e805e59db46eca36e1233091de5cea28cb2c5b810cc08772d33d5b61ecb0ee0433021e94e4e40,0x8d45be131e79ea40d19073cf3c481a240d69652744a0a2a06131b498f1d468ea3517cb0d91e6d8f3de59ed22d691651467cb4d91c6d8e3de51dcb4ce4c2636931e3a8d1d46a2a202f336799beca1be78cf3c7f15a44cdc266fd90770219810f4f8f413a3960c3c369e1dca4f1d068e83655b60ecb0710131,0x4c0cc6066e043b969d04e930331819e4a1dc08772d3a09d2c7098198c0cedb4f65a77021dcb4e827479c1057973ef99d7ccf3d67b48b5a45a33480bcb9f3cce9e679eb3da45ad22d1994077acdbd66c9f36cf9ed22d69168caa0184c6d263c751a3a] = true := by decide +kernel
def p0_15 : AtlasEntry := (25, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,24),(19,23)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,22),(23,14),(23,15),(23,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 28 22 p0_15 [0xa150b72d0176d87b2c3de02cd017b48b5a45a0aac863e1b5f0ee5278e834741b298cc6d663c751a3a8d450442f2ceda37651b70b19858ef2e7d1425962dc18660c3b9699cadb0f658770619830d4a7a7a2179676d1bb28db848cc2477973a8a12cb16e0c33061dcb4cf56d87b2c3b830cc187a539391115c,0x6f84c79e7a9034241cf3cf120689035a4949d128a82818cc6d663c751a3a8d45f2c36479b63cf7967b48b5a4594509f2d36471b638f794772d3393198dacc78ea34751a8a888bccd9e66f9286f9e33cf1fc5691337099bf241dc18660c3d3e3f04e8e5831f0daf877293c741a3a0d956d83b2c1c404c6027,0xf63c6b1e330a6585f1e378f1ec78d63c69959517130731839b830ee5a7c13a4c1cc60e7b2877061dcb4f8274b1c260e63073b6d3d969dc18772d3e09d1e70455e5cfbe675f33cf59ed22d691684d222f2e7cf33a799e7acf6916b48b426511deb36f59b27cdb3e7b48b5a45a12a886331b598f1d468ea351,0xa836541eca4ef286ca61b1f2a8d95476ca3513d60780b7845e5b4f4097e04bca45a522f65a67c6161f2a0d95077943d949b2982c7caa36551db28d44e58597190134809ec04d6026d94ce4622a4f8f1bc78f63c6b1e330a6585f1e378f1ec78d63c69959557190134809ec04d6026d94ce4622acf8f1bc78,0x6027d9556525d292fb4975a4bb15454581e02de11796c3d025f812f6587b48b5a45a129987b293bca1e2a0d1506ca6331db28f15468aa3514560780b7845e5b0f4097e04bd961ed22d69168ca261de50f65278a834541b2984c76ca3c551a2a8d450581e02de11796d3d025f812f2916948bd9699d18d87c,0xd1db68d44e606171a133f099e524d2927b4935a49d85a9949b4a4ded26d693761616ca4f2d27a12bca15a50af6856b42b6a6525d292fb4975a4bd95454602cbe136f09bf8b1bc58f62c6b163b0b1320269013d809ac04fb2a24809ec04d6027d9515560d09bf8b1bc58f62c6b163d8ee58990134809ec04d,0x14580780b7845c4b0f4097e04bdb61ed22d69168ca261de50f6d278b8345c1b2984c76da3c5d1a2e8d450601e02de11712d3d025f812f2916948bdb699d18d87cb8365c1eda4ef286ca61b1f2e8d97476da3513d80780b7845c4b4f4097e04bca45a522f6da67c6161f2e0d97077943db49b2982c7cba365,0x75a4bd954545830be136f09bf8b1bc58f62c6b163b0ad320269013d809ac04eb2a24809ec04d602759515580d09bf8b1bc58f62c6b163d8ee56990134809ec04d602759556525d292fb4975a4bb15454601e02de11712c3d025f812f6d87b48b5a45a129987b693bca1e2e0d1706ca6331db68f17468ba35,0xc6d163e3a1b1d0e7296a2dcb1efc8e7e47aea3ca05a502cf8e503058da2c7c74363a1ce52d449ca360b1b458f8e86c743d009a804d58c0e36871ef28fc21790ab48559ea8c8732175a133f099e524d2927b4935a49d85a9949b4a4ded26d693761596da4e2527a12bca15a50af6856b42b6a6525d292fb49,0x8f3830d8da6c7c74363a1ce52d45b963df91cfc8f5d47940b4a059d1ea061b1b4d8f8e86c7439ca5a893946c36369b1f1d0d8e87a0135009ab181c6d0e3de51f842f215690ab395190f647c02de017a10bca05a502cf9f08b7845e812f2916948ba49d2c78f805bc02edb4f65a7d085e502d28167c71e182,0xa05a3208860f1b478e7297874343a1a8b72e7bf339f99ebacf6816b40b464140c1e368f1ce52f0e868743512728d83c6d1e3f009b804f0e86874356303cda1e7bcb3f085ec2ad61568aa3220c8f805bc02f4217940b4a059d3e016f00bcd83e842f2816940b3a58e1f00b7805db69ecb4fa10bca05a502ce,0x2f6816b40b424500c3e369f1ce52f0e868743516e5cf7e673f33d759ed02d6816848a8187c6d3e39ca5e1d0d0e86a24e51b0f8da7c7e0137009e1d0d0e86ac6079b43cf7967e10bd855ac2ad054644591f00b7805e842f6816b40b467c22de117a04bda45ad22e9284b223e016f00bb6c3d961f4217b40b5,0x64d24e8f587812f2916948b5969f2593493e3960cacd09fc7cde3e7b1f358f9bc7e3b95a5590ca4781c784fe1e6f0f3d879ac3cf32f1626784fe1e6f0f3d879ac3cf32f1597804dc027a0135009e6632aaa323e016f00bd085ed02d681684f805bc02f320fa10bda05ad02d096407c02de0176d87b2c3e84,0x3e2f15a7c5e2b4e251b128f20269013d809ac04d498585561cf036781fc18de0c7b063583198589c6076303e404d2027b0135809b15495605161e04b5961ed22d6917c964d25091587812d6587b48b5a45f259349464161e04bca45a522d65a7c9] = true := by decide +kernel
def p0_16 : AtlasEntry := (26, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,24),(19,25),(20,14)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,22),(19,23)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 28 12 p0_16 [0x27c96364b1f2f0d9786b05388aab2a0a581ba08f5046a823f051b828e9286a0a36a2504f92c6c963e4e1b270d60a711556141e8237411ea08e9607e0a37051d6d0d4146d464b1ed04d6827cb4365a1ac14e22aaba83d046e823a581aa08fc146e0a3a5a1a828da8c963da09ad04f9286c9435829c4555650,0x7810dc087a0435021e8542dcaa23c0a6e053d029a814e4282f021b810f4086a043d0a85b9e0537029e814d40a721d2b65155404501e0537029e814d40a6f28b90a33c0a6e053d029a814e4395c2a09e80f90df84cdc267a1335099d794d127c72030a85517a08e9607a8235411f828dc14759435051b5128,0xf029b814f40a6a05390a13c0a6e053d029a814e42d9465501e0537029e814d40a721417814dc0a7a0535029c874aa546] = true := by decide +kernel
def p0_17 : AtlasEntry := (26, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,24),(19,25),(20,15)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,22),(19,23),(20,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 28 12 p0_17 [0x27cb6365b1f2f0d9787b05388aab2a0ad81ba08f5046a823f051b828f414749436a2504f96c6cb63e4e1b270f60a711556141e8237411ea08eb607e0a37051e828eb686d465b1ed04d6827cb4365a1ec14e22aaba83d046e823ad81aa08fc146e0a3d051d2d0da8cb63da09ad04f9286c943d829c4555650,0x7830dc187a0c35061e8542dcaa23c1a6e0d3d069a834ec282f061b830f4186a0c3d0a85b9e0d37069e834d41a7616ca95155404501f21bf099b84cf4266a133af29a24e8f407834dc1a7a0d35069bca2ec28cf069b834f41a6a0d3b0e570a8272030a85517a08eb607a8235411f828dc147a0a3aca1b5128,0xf069b834f41a6a0d3b0a13c1a6e0d3d069a834ec2d9465501e0d37069e834d41a761417834dc1a7a0d35069d874aa546] = true := by decide +kernel
def p0_18 : AtlasEntry := (26, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,24),(19,25),(20,16)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,22),(19,23),(20,14),(20,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 28 11 p0_18 [0x27c9e364f1a414f17868bc388aab2a0a481bb08f5846ac23a4a1b828f4146a0a36a2584f93c6c9e34829e270d138711556141ec237611eb08e92075b437051e828d4146d464f1ed84d6c269053c5a1a2d0e22aaba83d846ec23a481ab08e9686e0a3d051a828da8c9e3db09ad84d20a7894344a1c4555650,0x313e7810dc087a0435021cc72a7289c3c086e043d021a810f215731d49f2070f021b810f4086a04398e150a7cf031b818f40c6a063c0a05b953c7810dc087a0435021cc70a85397818dc0c7a0635031e0502dcf021b810f4086a04398e15b27aa9c1e70517b08e9207ac235611d650dc147a0a35051b512c,0x7810dc087a0435021cc4e9e0437021e810d4087316c9f2a70f021b810f4086a043989cbc086e043d021a810de417] = true := by decide +kernel
def p0_19 : AtlasEntry := (26, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,13),(18,22),(18,23),(19,24),(19,25)], x0 ++ [(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,22),(19,23),(20,14),(20,15),(20,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 28 18 p0_19 [0xf8d97c79053c5e1a2f0e22aaca82b206ec23d611ab08fc1474943d051a828da89613e5f1b2f8f20a789c344e1c45558507b08dd847ac23ac81f828eb687a0a35051b5197c7b6135b09e414f16868b4388aaaea0f611bb08eb206ac23f051d2d0f4146a0a36a32f8f6c26b613c829e250d128711555941150,0x27c89c3c186e0c3d061a830de417713e7830dc187a0c35061dc72a7281c3c186e0c3d061a830ee385429f3c1c6e0e3d071a838f02816e54f1e0c37061e830d418771c2a14e5e0e37071e838d41c78140b73c186e0c3d061a830ee2d9429eaa7079c145ec23ac81eb08d5847e0a3aca1e828d4146d44b09f2,0x46c323c2a14e8f386404d2027b0135809c4554ab03ae81fc18de0c7b0635831cc592ccaf81fc18de0c7b0635831cc592bad2a30a8f011b808f4046a023e4b2662d4b2a38ac5515941e0c37061e830d4187713a7830dc187a0c35061dc5b27ca9c3c186e0c3d061a830ee272f061b830f4186a0c34855dc75,0xc8ce942a3e651f048d8247c32361919d2070a151f328f8246c123e191b0c8f0a853a3ce190134809ec04d602711552ac0eba07f0637831ec18d60c73164b12be07f0e37871ec38d61c77164aeb4a8caa28547c4a3e091b048f8646c3233a50a8f8947c1236091f0c8d86467481c28547c4a3e091b048f86,0xf0a853a3ce190134809ec04d602711552ac0eba07f0e37871ec38d61c77164b32be07f0637831ec18d60c73164acb4a8c2a3c046e023d011a808f92c998b52ea8e2b15457506404d2027b0135809c4559942b4a15e40ad2057b02b5815b2792bcd2a320269013d809ac04e22aaa151f328f8246c123e191b,0x51a8f9947c1236091f0c8d86467481c28d47cca3e091b048f8646c323c2a14e8f386404d2027b0135809c4554ab03ae81fc38de1c7b0e35871dc592c4af81fc38de1c7b0e35871dc592b2d2a32a8a351f128f8246c123e191b0c8ce946a3e251f048d8247c32361919d2070a351f128f8246c123e191b0c8,0x87128e8547c3236191f048d824785429d1e70c809a404f6026b01388b1554a903af81fc18de0c7b0635831cc592ccae81fc18de0c7b0635831cc592bad2a2ca851614190134809ec04d60271156650ad2857902b4815ec0ad6056c9e4ad34a8c809a404f6026b01388aaa8d47cca3e091b048f8646c3233a,0x746a3e191b0c8f8246c1233a7128e8d47c3236191f048d82467481c3894746a3e191b0c8f8246c123c2a14e8f386404d2027b0135809c458aaa5481d7c0fe1c6f0e3d871ac38ee2c9665740fe0c6f063d831ac18e62c95969517547128e8547c3236191f048d824674e251d0a8f8646c323e091b048ce903,0x2151f0c8d8647c9236491e150a7479c320a69053d829ac14f8b51552840e9e07f0637831ec18d60c73164b12ba07f0e37871ec38d61c771e4aeb4a8b2a32a0516404d2027b0135809c4559b42b5a15e40ad2057b02b5815b2792ccd2a320269013d809ac04e22aaf011b808f4046a02398f2592d4c2a3894,0x8646c323e491b248ce9cca32351f0c8d8647c92364919d2070e65191a8f8646c323e491b248f0a853a3ce190534829ec14d60a7c5a8aa942074f03f871bc38f61c6b0e3b8b25895d03f871bc38f61c6b0e3b8f2565a545d51cca32151f0c8d8647c92364919d3994642a3e191b0c8f9246c9233a40e1cca3,0xe80cd40671e5320a14f9a407854dc2a7a15350a9d44a284a98df82cdc167a0b35059d04827cda02a637e0b37059e82cd416741209f34808a02a7079c14590534829ec14d60a751566d0ad6857902b4815ec0ad6056c9e4b134a8c829a414f60a6b053a8aabc046e023d011a808e63c964b532a8e65191a8f,0x874f12e7514254f18387c26de137949b4a4df359a7cf81bbc0df2d16968bd09be150ab4b1e2614630a3f0e9b874eda679b73a8a12a78b9c3e136f09bca4da526f9acd3e7c0dde06f968b4b45e84df0a855a5cf130a31851f874dc3a76d33c5b9d450953c58e1e15370a9e854d42a75128a122637e0337019,0xa15a9a3c6ce1949b4a4ded26d6937909b484de64f994374a1bed0dd686f9dc2a15a9b3c68e1f09b784de526d2937cd669f3e06ef037db45ada2f426f8542b1307898518c28eda67a1d350e9e65cea284a9e3270f84dbc26f2936949be6b34f9f037781beda2d6d17a137c2a158993c4c28c61476d33d0e9a,0x59d04e9a404501f20b7905e582d2c17b60b5b059d1e80a9c3e416f20bcb05a582f6c16b60b3e7c82de417960b4b05ed82d6c17a5173a40f11387c82de417960b4b05ed82d6c167cf905bc82f2c16960bdb05ad82f4a2e7489e2070c2a14e9949b4a4ded26d6937909b484de64f994374a1bed0dd686f9dc2,0x8b4a459f3670ca4da526e9e4796a3ca45a522cf9a385ce1c5629d32936949baf91e4a8f2916948b3e6ce1949b4a4dd3c8f2547948b4a459f3470b1c3c0a6e053d029a814ca284890bf80cdc067a0335019904e9a407814dc0a7a0535029945095907f059b82cf4166a0b3a09d3680ac83f82cdc167a0b350,0xe874d1c0e95f23da4dad26f2f47948b4a459f3670a791ed26d693797a3ca45a522cf9a3864e074af91ed26d693793a3ca45a522cf9b3853c8f6936b49bc9d1e522d29167cd1c3070e2b14e9949b4a4dd7c8f2d4794] = true := by decide +kernel
def p0_20 : AtlasEntry := (24, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,14)], x0 ++ [(12,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 28 21 p0_20 [0x40c1f85c29ca331d958ec14796e33051ecf8d95a1d3b2d9e6acd80a69ab3d999a2b43a765b3cd59b014d3567b3334154f0306370419820f35869ac3c041a020ec2614e5098fc14765637051e5b8f63c6cad0e9e6acecb669ab32029ec4cd15a1d3cd59d96cd35664053d899a0a87879c3c361709870a8549,0x70a729cc796e3b051d958cc147b7e3656874f80a79ab3b2d9a6acf6e668ad0e9f014f356765b34d59edccd0573c0c58dc5066283cd61a6b0f05068283b0985394a63f051e5b8dc1476563daf1b2b43a79ab3a029a6acecb67b533456874f356740534d59d96cf6a6682b1e061c6e18330c1e6b0d35878183,0xb8fc14760a370519828da8969bd431fe18ef0c6f8633c31aca4d893687014e80a6c0532029f46428ac961f242fc707638371c198e0fc2cc9a2380a7405360299014fa3214164b0f9617e283b141b8a0cc50761667014e80a6c0532029f46428a9a02280c4e150a7a18f1b8e0cc7079ac34d61e0e0d0707e1,0x8b0dc58662c3ab69e24f5e2c3b161b8b0cc58756d3c49ea270e029d014d80a64053e8b4643a9a8a336c37e243b121b890cc48756d3c49ebc487624371219890eada7893d40e1c053a029b014c80a7d190a1380a7405360299014fa321464d01c053a029b014c80a7d190a2b80a7405360299014fa3214165,0x934ac1f040d8207e170b126d0ca81d5a0d2a0670c3e0c1b060f62c7c1696560e90c695832431f040d8207b163656568d2b4780834041d84c3314d50e1f0c3b861bc30ce18794b34a59ed2cf82d4e431d218d90c64863e4b2662c2f0d85c261c2a15353387014e80a6c0532029f45a321d4d4509b61bf161d,0x7b163656568d2b4782834141d84c3314d58e15683ca81bc30d2a07c38361c1ec58f82d4ab49e560d2b07c3036181f85c2c49b42ad0795037861a540f8706c383d8b1f05a5c863cac1b218d2b07c3036181ec58d9595a34ad1e060d0307e170cc5355386540ead0695033861f060d8307b163e0b532b0756,0x7c7036381f85c2c49b43e1879503ab41a540f8f06c783d8b1f05a5c863cac1b218d2b07c7036381ec58d9595a34ad1e0e0d0707e170cc5357386540ee1869503ab41f160d8b07b163e0b532b069583ab49f140d8a07e170b126d0ca81dc30d2a075683e2c1b160f62c7c1696560e90c695832431f140d8a,0x220d91066198a7142679ab3b5b9a6acc80a7b133a121a0b35476b634d51ec48f20d6906b3d5180251f652f9297fc361709879acd98a73c14760a370519828f5b074963657014e80a6c0532029d25cf428ae029d014d80a64053a4b9e850536060e1f0c3ca81d5a0d2a07c78363c1ec58f82d4cac1d5a4d2b,0xdb91e41ad20d67abb00cac6d8f3cca1a650ecb47ca836541d86629c5299e6ace80a69ab3b5b9ed4ce948682cd51a6a8ed6c7b523c835a41acf56601938db1e765a3cca1a650f9306c98370cc538a333b5b9e6acd80a69ab3d999d190d056b63cd51a6a8f6647906b48359eaac03231b63cf328765a34ca1f,0x9cdb0f4282f041d820dc1066083c549cdb0db9ad83f051d828dc14660a39b71b4b80a7405360299014e6d87a1416cb0f8287414360a19050f83413e7014e80a6c0532029cdb0f428a9a02280c2a158465e36c79e650ecb469943e5c1b2e0fc3314e29ccf80a79ab3b5b9a6acf6e674e434166a8ed6c69aa3,0x360299014ea3214134b2fc5076283714198a0ec381667050e8286c14320a1d04827a9a02280db09f828ec146e0a33051cb44e83a16a7014e80a6c0532029d4642d1453d0072e029d014d80a640539b61e8509c143a0a1b050c8287949b60906827c9a0380a7405360299014e6d87a1457014e80a6c053202,0xb014c80a75190a3380a7405360299014ea321caa31e88e029d014d80a64053a8c8505e283b141b8a0cc50661b0e05993407014e80a6c0532029d464282f051d828dc14660a3a0e85a98963f0a1d850dc2866143a0ac4f93687014e80a6c0532029d4643a54564b0fc707638371c198e0fc2cc9a2380a7405,0x1c053a029] = true := by decide +kernel
def p0_21 : AtlasEntry := (24, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,15)], x0 ++ [(12,13),(18,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 28 21 p0_21 [0x40c1f85c29ca331d958ec34796e330d1ecf8d95a153b2d9e6acdc4a69ab3d999a2b42a765b3cd59b894d3567b3334154e0306370419820f3d869ec3c041a020ec2614e5098fc347656370d1e5b8f63c6cad0a9e6acecb669ab33129ec4cd15a153cd59d96cd35666253d899a0a87071e3c361709870a8549,0x70a729cc796e3b0d1d958cc347b7e3656854fc4a79ab3b2d9a6acf6e668ad0a9f894f356765b34d59edccd057380c58dc5066283cf61a7b0f05068283b0985394a63f0d1e5b8dc3476563daf1b2b42a79ab3b129a6acecb67b533456854f356762534d59d96cf6a6682b1c061c6e18330c1e7b0d3d878183,0xb8fc34761a370d19868da8969bf431fe18ef0c6f8633c31aca4d893687894ec4a6e2533129d46c28ac961f242fc707638371c198e0fc2cc9a23c4a7625371299894ea3614164b0f9617e283b141b8a0cc50761667894ec4a6e2533129d46c28a9a02280c4e150a7218f1b8e0cc7079ec34f61e0e0d0707e1,0x8b0dc58662c3ab69e24e5e2c3b161b8b0cc58756d3c49ca278e069d034d81a640d3a8946c3a9e8a336c37e243b121b890cc48756d3c49cbc487624371219890eada7893940f1e253b129b894cc4a751b0a13c4a7625371299894ea361464d01e253b129b894cc4a751b0a2bc4a7625371299894ea3614165,0x934ec1f040d8207e170b126d0ce81dda0d3a0670c3e0c1b060d62c7c1696760e90c69d832431f040d8206b163656768d3b4780834041d84c3314d50f1f0c3b861bc30ce18794b34a59ad2cf82d4e431d218d90c64863e4b2662c2f0d85c261c2a153533c7034e81a6c0d32069d44a361d4f4509b61bf161d,0x6b163656768d3b4782834141d84c3314d58f17683ce81bc30d3a07c38361c1ac58f82d4bb49e760d3b07c3036181f85c2c49b42ed079d037861a740f8706c38358b1f05a5c863cec1b218d3b07c3036181ac58d959da34ed1e060d0307e170cc53553c6740eed069d033861f060d8306b163e0b533b0776,0x7c7036381f85c2c49b43e1879d03bb41a740f8f06c78358b1f05a5c863cec1b218d3b07c7036381ac58d959da34ed1e0e0d0707e170cc53573c6740ee1869d03bb41f160d8b06b163e0b533b069d83bb49f140d8a07e170b126d0ce81dc30d3a077683e2c1b160d62c7c1696760e90c69d832431f140d8a,0x220d91066198a7142679ab3b5b9a6acc81a7b133a121a0b35476b634d51ec48f20d6906b395180251f652f9297fc361709879acd98a73c34761a370d19868f5b074963657034e81a6c0d32069d25cfc28ae069d034d81a640d3a4b9f850536060f1f0c3ce81dda0d3a07c78363c1ac58f82d4cec1dda4d3b,0xdb91e41ad20d672bb00cac658f3cda1a6d0edb47ca836541d86629c5299e6ace81a69ab3b5b9ed4ce948682cd51a6a8ed6c7b523c835a41ace56601938cb1e76da3cda1a6d0f9306c98370cc538a333b5b9e6acd81a69ab3d999d190d056b63cd51a6a8f6647906b48359caac03231963cf36876da34da1f,0x9cdb0fc282f0c1d860dc3066183c749cdb0db9ad83f0d1d868dc34661a39b71b4b81a740d360699034e6d87e1416cb0f8287414360a19050f83413a7034e81a6c0d32069cdb0fc28a9a02280c2a158465e32c79e6d0edb469b43e5c1b2e0fc3314e29ccf81a79ab3b5b9a6acf6e674e434166a8ed6c69aa3,0x360699034fa3614114b2fc5076283714198a0ec381667050e8286c14320a1d0482729a02280db09f868ec346e1a330d1cb44f82a16a7034e81a6c0d32069f46c2514539007ae069d034d81a640d39b61f8509c143a0a1b050c8287949b6090682749a0381a740d360699034e6d87e1457034e81a6c0d3206,0xb034c81a7d1b0a3381a740d360699034fa361caa31c88e069d034d81a640d3e8d8505e283b141b8a0cc50661b0e05993407034e81a6c0d32069f46c282f0d1d868dc34661a3e0a85a98963f0a1d850dc2866143a0ac4e93687034e81a6c0d32069f46c2a54564b0fc707638371c198e0fc2cc9a2381a740d,0x1c0d3a069] = true := by decide +kernel
def p0_22 : AtlasEntry := (24, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,16)], x0 ++ [(12,13),(18,14),(18,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 28 21 p0_22 [0x9aa32021ec48cf5a1c3cd51d968d35464043d8919ca8888a038087404360219010f82c198ea68274db4df8b4ec5a6e2d33169d5b0f128af169d8b4dc5a662d3ab61e2514f407010e8086c0432021f058331d4d04f9b69bf129d894dc4a66253ab61e2515e253b129b894cc4a756c3c4a29c80f0d85c26149,0x47b5233d6870f354740434d51d968f6a4672b22041c6c18320c1e690d3487a18350c1f85c29ca321d950ec10796c33041ecf0d95a1c3b2d1e6a8d80869aa3d9919eb438765a3cd51b010d3547b323395510206360419020f34869a43d041a820ec2614e5090fc10765437041e5b0f6386cad0e1e6a8ecb46,0x86c0432021f06627a99c1e70c4e954a8a10f1b0e0c87079a434d21e8e0d4707e170a729c8796c3b041d950cc107b7c3656870f80879aa3b2d1a6a8f6e467ad0e1f010f354765a34d51edc8ce57440858d85064283cd21a690f4506a283b0985394a43f041e5b0dc1076543dae1b2b43879aa3a021a6a8ecb,0x19010f83313e4ce1c043a021b010c8087c1989eb8087404360219010f83313965b0fc107608370419820da8961bd031fc18ee0c6f0633831ada4d893687010e8086c0432021f06627ac971f252fc74763a371d198e8f82cc99e38087404360219010f83313964b8f9697e2a3b151b8a8cc54741667010e80,0x41d4a4d290781034081f85c2c49b432e0752834b819e30fe2c7818340c1f05a59483a631a520c98c7f163c081a040d9594a34a51e820d41076130cc5354407e30ef186f8c33c61e52cf6966b4b3e0b5398c74c6366319318e638944b0bc361709874aa54d4d01c043a021b010c8087c1989d380874043602,0x63c281a140d9594a34a51e8a0d45076130cc53564054a0f2e06f8c34b81fc58f07068383e0b52a52794834a41e0c0d0607e170b126d0a941e5c0df1869703f8b1e0e0d0707c1697318f2906cc634a41fc58f06068303656528d2947a18350c1f85c3314d55019703a941a5c0cf187f163c0c1a060f82d4ca,0x934a41e1c0d0e07e170b126d0fc61e5c0ea5069703f8b1e1e0d0f07c1697318f2906cc634a41fc58f0e068703656528d2947a38351c1f85c3314d5d019703bc61a5c0ea507f163c2c1a160f82d4ca41a520ea52785034281f85c2c49b432e0778c34b81d4a0fe2c7858342c1f05a59483a631a520c98c7f1,0xc9469a43c441a220cc3314e66a8ed6c69aa32021ec48e84a67acd51dad8d35464043d891d094ce54600b47db4be5a5ff0d85c26198e351a9cf041d820dc1066083d6d1d250d95c043a021b010c80874963d89eb8087404360219010e92c7b1394d818407e30f2e0752834b81fc58f0f068783e0b53290752,0x299eb80879aa3b5b1a6a8f6e474e53395d80c56322b1e690d348764a3c541a2a0ec3314e66a8e80869aa3b5b1ed48e94a67acd51d010d35476b63da91d294ce56603138c89c764a3cd21a690f1306898370cc5396b63cd51b010d3547b323a3299ead6c79aa36021a6a8f66474653395580c4632231e690e,0x9ec4f5c043a021b010c808736d3d89cbc18760c370619830f142736836e6b68fc107608370419820e6d86d2e021d010d808640439b69ec4e5b2d3e0a9d054d82a64153e8d4519c043a021b010c808736d3d89ea67079c34aa5613178c8bc79a43b251a690f17068b83f0cc539c043cd51dad8d3547b723a7,0x615370a99854ea2a1464da1c043a021b010c80874198e14f592e3f1d1d8e8dc74663a3e0b32678e021d010d80864043a0cc70a726165f8a8ec546e2a33151d0742cce0a9d054d82a64153a8945153383ce082e021d010d808640439b69ec4e9c043a021b010c808736d3d89f2670e021d010d808640439b6,0x1c043a021b010c808741989f38087404360219010e8331ca9f2278e021d010d80864043a0cc4e5e2a3b151b8a8cc54641a0e85993387010e8086c0432021d066272db89f820ec106e0833041cb04ec3816a7010e8086c0432021d06627a89c3c107608370419820ec3816a625cfc2a7] = true := by decide +kernel
def p0_23 : AtlasEntry := (25, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,24),(18,17)], x0 ++ [(12,13),(18,14),(18,15),(18,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 28 20 p0_23 [0x50f3d476da34f519890f62467a50a1e7a8edb469ea33121ec48ce54404111c0c3a061b030c81874120dc753c13a2da6fc5a762d3716998b4eed87894178b4ec5a6e2d33169ddb0f12827a23818740c360619030e8241b8ea7827c5b4df894ec4a6e2533129ddb0f1282f129d894dc4a66253bb61e2504e44,0xd890d3d476da3da919e942879ea3b121a7a8edb47b52339590020e360c19060f3c869e43d0c1a860fc2e14e5190eda876183db619860f6786ca50a1db68f3d46e2434f51ecc8cf4a143b6d1e7a8dc4869ea3d9919caa801031b020c81079e434f21e820d41076130a728487e183b6a1b860f6d87b1c36528,0xa0b33c487624371219890e83713d4ce0f386274aa5410878d87064383cf21a790f4706a383f0b85394e43db61d860eda866183dbe1b294287e243cf51db68d3d47b7233d2850fc4879ea3b6d1a7a8f6e4672ba0042c6c2832141e790d3c87a2835141d84c29ca521f860f6d86e183b6a1ed70d94a143cf51,0xe243b121b890cc48741b89f2670f121d890dc4866243a0dc4f5e243b121b890cc48741b89cb6d87e183b0c1b860cc306d44b0df818fe0c7706378319c18d6d26c49b43c487624371219890e83713d64b8d9297e3a3b1d1b8e8cc747c1664cf1e243b121b890cc48741b89cb25c6cb4bf151d8a8dc54662a3,0xd0306c16a6720ee5269c83c081a040fc2e1624da19f03b941a7c0cf386f1e3c0c1a060d82d2ce41d338d39064ce378f1e040d0206cace51a728f4106a083b0986e29aa223f18778c37c619e30d2967b4b35a59f05a9cc63a631b318c98c731c4a2585e1b0b84c3a552a6a688f121d890dc4866243a0dc4e9,0xd39064ce378f1e140d0a06cace51a728f4506a283b0986e29ab222e5079f037ce1a7c0de3c7838341c1b05a97293ce41a720f06068303f0b85893685ca0f3e06f9c34f81bc78f0706838360b4b99c79c836671a720de3c783034181b2b39469ca3d0c1a860fc2e1b8a6aa88cf81dca0d3e0679c378f1e060,0xb05a99c83b949a720f0e068703f0b85893687e70f3e0772834f81bc78f0f06878360b4b99c79c836671a720de3c787034381b2b39469ca3d1c1a8e0fc2e1b8a6ae88cf81de70d3e07728378f1e160d0b06c16a6720d39077293c281a140fc2e1624da19f03bce1a7c0ee506f1e3c2c1a160d82d2ce41d338,0x319118f3c876ca34f21e220d110661b8a733d477b634f519030f624742533d67a8ef6c69ea32061ec48e84a672a3005a3eda5f2d2ff86c2e130dc71a8d4e7860ec306e18330c1fb68e9286cae061d030d818640c3a4b1fc4f5c0c3a061b030c81874963f89ca6c0c223f3879f03b941a7c0de3c7878343c1,0x69ea3db91d394cf5c0c3cf51ded8d3d47b723a7299caec062b19158f3c869e43b651e2a0d150761b8a733d4740c34f51ded8f6a474a533d67a8e81869ea3bdb1ed48e94a672b30189c644e3b651e790d3c87898344c1b86e29cbdb1e7a8d81869ea3d991d194cf57b63cf51b030d3d47b323a3299caac062,0xc0c32061c5b4fe27ae061d030d818640c38b69fc4e5e1c3b0e1b870cc3878e138b41b73db47e183b0c1b860cc30716c3697030e8186c0c32061c5b4fe272f969f054e82a6c15320a9f46a284e061d030d818640c38b69fc4f53383ce1a552b098bc645e3cf21db28d3c878b8345c1f86e29ce061e7a8ef6c,0xb5312e7e153b0a9b854cc2a75150a126d0e061d030d818640c3e0dc50a7ac971f8e8ec746e3a331d1f059933c7030e8186c0c32061f06e2853910b2fc54762a3715198a8e83a1667054e82a6c15320a9d44a28299c1e70457030e8186c0c32061c5b4fe274e061d030d818640c38b69fc4f93387030e8186,0xe061d030d818640c3e0dc4f9c0c3a061b030c8187c1b8e54f903c7030e8186c0c32061f06e272f151d8a8dc54662a320d0742cc99c3818740c360619030f8371392dc4fc307618370c19860e5827e140b53818740c360619030f83713d40e1e183b0c1b860cc307e140] = true := by decide +kernel
def p0_24 : AtlasEntry := (26, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,24),(18,25),(19,14)], x0 ++ [(12,13),(18,14),(18,15),(18,16),(18,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 28 22 p0_24 [0x486398b2b2817c053a029b014c80a6b2c3a5b9ad22d190646a58f84b7425b612d9096f2856942b3e3991c863a431b218c90c7cd66cc58565a3e129d094d84a64253c0a05a9426b6135909af2856942bdb69f24f5960128ef90c7486364319218f297694bb98b32a587c053a029b014c80a74b7341398184c,0x1a963e12dd096d84b6425bca15a50acf8e607218e90c6c8632431f359b31655968f84a7425361299094f02816a509ad84d6426bca15a50af2da6c93d61904a3be431d218d90c64863ca5da52ee62c4a961f014e80a6c0532029d6dcd04e646531f0c3b861bc30ce18794934a49ed24d82dce431d218d90c6,0xb3e764b3cdd9b014d37668cf0e9f67cdb3e764b3cdd9b014d376682a9e3c3a7d8f36c79e6ecec9669bb32029a33c3a7d8f36c79e6ecec9669bb32029a0a87879c3c361709870a854d7c30ee186f0c33861e524d2927b49360b7390c7486364319218e62c2ca05f014e80a6c0532029acb0eb6e6b48b46418,0x99014fa321426da4ec2c7c863a431b218c90c7b162650192e7db49f2d3fc14f60a770539829d898404501c964e150a7af0e9f6fcdb7e7c053cdd9d92cd37668cf0e9f6fcdb7e7c053cdd9d92cd376682b9e3c3a7daf36d79e6ece80a69bb3b259a33c3a7daf36d79e6ece80a69bb3b259a0ac78f0e9f67cd,0x8f1e5d8ea5c697633051e85b9e153e899b44cf296740534a599014d05e153e899b44cf296740534a599014da28c7a02870cb0ded86d6c37e2c3b161b8b0cc58752d33e44e1961bdb0dad86fc487624371219890ea5a67c81c380a7405360299014fa321427014e80a6c0532029f464284c20380a74053602,0xc053ca59b014d2966d1463d017387578dabc79763b051a5d8ea5c7a16e7854faa66d533ca59d014d29664053417854faa66d533ca59d014d2966405368a31e80b1c3a7c6d3e3a971e5d8dc1469763d0b73c2a7d3336999f014f2966c0534a59a0bc2a7d3336999f014f2966c0534a59b4518f4054e1d1e36,0x906b3d55a0a133e099b04cf396769734e599014e848684e091b048f394769634e51e41ad20d67aa343470cb45f218e90c6c8632431e52ad29576198b13270cb45f218e90c6c8632431e52ad29576198b33070ebf1b5f8fc1479763a971a5d8f42dcf0a9f5ccdae67c053ca59b014d296682f0a9f5ccdae67,0x370a19850e82413e61011407359b8542b494e67c7336399f014f396769734e59d390d09c7236391e728ed2c69ca3c835a41acf5768294cf8a66c533ce59d014d39676973a521a138a46c523ce51a728ed2c7906b48359eacd05199f0ccd86676973ce59b014d396746434270c8d86476963ce51a728f20d6,0x64284a905f850ec286e14330a1d04827cca02a417e143b0a1b850cc28741209f30808a016d17c053a029b014c80a75190b4518f401cb80a7405360299014e6587a1424482fc087604370219810e2da6949b209f3080e029d014d80a640539961e8509520bf0a1d850dc2866143a0904f99405482fc287614,0xe029d014d80a64053a8c8509120bf021d810dc08660438b69904f98407014e80a6c0532029d4] = true := by decide +kernel
def p0_25 : AtlasEntry := (26, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,24),(18,25),(19,15)], x0 ++ [(12,13),(18,14),(18,15),(18,16),(18,17),(19,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 28 22 p0_25 [0x486398b2b6817c0d3a069b034c81a6b2c3da45d2dcd190646a58f84b7425b612d9096f2856942b3a3d91c863a431b218c90c7cd66cc58565a3e129d094d84a64253c0a05a9426b6135909af2856942bdb69f24e5960128ef90c7486364319218f297694bb98b32a587c0d3a069b034c81a74b73413d8184c,0x1a963e12dd096d84b6425bca15a50ace8f607218e90c6c8632431f359b31655968f84a7425361299094f02816a509ad84d6426bca15a50af2da6c93961904a3be431d218d90c64863ca5da52ee62c4a961f034e81a6c0d32069d6dcd04f646531f0c3b861bc30ce18794934a49ad24d82dce431d218d90c6,0xb3e764b3cdd9b894d37668cf0a9f67cdb3e764b3cdd9b894d376682a9c3c2a7d8f36c79e6ecec9669bb33129a33c2a7d8f36c79e6ecec9669bb33129a0a87071e3c361709870a854d7c30ee186f0c33861e524d2926b49360b7390c7486364319218e62c2da05f034e81a6c0d32069acb0f69175b7346418,0x99894ea3614265a4ec2c7c863a431b218c90c7b162650192e7cb49f253fc34f61a770d39869d898404501c964e150a72f0a9f6fcdb7e7e253cdd9d92cd37668cf0a9f6fcdb7e7e253cdd9d92cd376682b9c3c2a7daf36d79e6ecec4a69bb3b259a33c2a7daf36d79e6ecec4a69bb3b259a0ac70f0a9f67cd,0x8f1e5d8ea5c6976330d1a85b9e1d3e899b44cf296740d34a599034d05e1d3e899b44cf296740d34a599034ca28c7202878cb0ded86d6c37e2c3b161b8b0cc58752d33a44f1961bdb0dad86fc487624371219890ea5a67481e3c4a7625371299894ea361427894ec4a6e2533129d46c284c203c4a76253712,0xc0d3ca59b034d29665146390173c7578dabc79763b0d1a5d8ea5c6a16e7874faa66d533ca59d034d296640d3417874faa66d533ca59d034d296640d328a31c80b1e3a7c6d3e3a971e5d8dc346976350b73c3a7d3336999f034f2966c0d34a59a0bc3a7d3336999f034f2966c0d34a5994518e4054f1d1e36,0x906b3955a0a133e099b04cf396769734e599034e848684e091b048f394769634e51e41ad20d672a343478cb45f218e90c6c8632431e52ad29576198b13278cb45f218e90c6c8632431e52ad29576198b33078ebf1b5f8fc3479763a971a5d8d42dcf0e9f5ccdae67c0d3ca59b034d296682f0e9f5ccdae67,0x370a19850e82413a61011407359b8542b494e67c7336399f034f396769734e59d390d09c7236391e728ed2c69ca3c835a41ace5768294cf8a66c533ce59d034d39676973a521a138a46c523ce51a728ed2c7906b48359cacd05199f0ccd86676973ce59b034d396746434270c8d86476963ce51a728f20d6,0x6c284a905f850ec286e14330a1d048274ca02a417e143b0a1b850cc28741209d30808a016d17c0d3a069b034c81a7d1b094518e401eb81a740d360699034e6587e1424482fc087604370219810e2da6949b209d3080e069d034d81a640d39961f8509520bf0a1d850dc2866143a0904e99405482fc287614,0xe069d034d81a640d3e8d8509120bf021d810dc08660438b69904e98407034e81a6c0d32069f4] = true := by decide +kernel
def p0_26 : AtlasEntry := (26, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,24),(18,25),(19,16)], x0 ++ [(12,13),(18,14),(18,15),(18,16),(18,17),(19,14),(19,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 28 11 p0_26 [0x31656702f8087404360219010e96c6948b59699d1ec8ce05f010e8086c0432021d2d8d2916b2d33e3991cc63a631b318c98c731c6a35856583e129d094d84a64253d0a85a9426b6135909af6d87b42b5a15f2515960168ef98c74c6366319318f6976b4bb98b32a5a7c043a021b010c80874b6339418184c,0x7404360219010eb6c6948b59699f1cc0e631d318d98c64c6398e351acab2c1f094e84a6c2532129e8542d4a135b09ac84d796c3da15ad0ad928ac320b477cc63a631b318c98c7b4bb5a5dcc58952d3e021d010d80864043adb19ca0c8ca63f18778c37c619e30f2927b4935a49b05b9cc63a631b318c98c7,0x864043ca4da526e627a9c1bf821ec10ee0873043e150acc9c1bf821ec10ee0873043e150ac2c9e307079c36c16b60be021d010d80864043ca55cc6827c7203c3617098535f8c3bc61be30cf1879493da49ad24d82dce631d318d98c64c6398b0b3817c043a021b010c80875b634a45acb4ce8f606702f808,0x7608370419820f02816e64f13833f041d820dc1066083c0a05b983c7010e8086c0432021cc70a729c19f820ec106e0833041e0502dce021d010d80864043ca4da526e627a9c1bf821ec10ee0873043e150acc9c1bf821ec10ee0873043e150ac2c1e32709c19f820ec106e0833041e0502dce021d010d80,0xe021d010d80864043989d38087404360219010f2936949b989f3270e021d010d80864043989cb8087404360219010f2916948b989f38087404360219010e6272c1c36c16b60be021d010d808640434b05cc4f91387010e8086c0432021cc70a853e4e0cfc1] = true := by decide +kernel
def p0_27 : AtlasEntry := (26, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,24),(18,25),(19,17)], x0 ++ [(12,13),(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 28 11 p0_27 [0x31656f02f818740c360619030f29174b6359699d1ec8de05f030e8186c0c32061e522e96c6b2d33e3991cc63a631b318c98c731c6a35856583e129d094d84a64253d0a85a9426b6135909af6d87b42b5a15f2505960168ef98c74c6366319318f6976b4bb98b32a5a7c0c3a061b030c81874b6339458184c,0x740c360619030f29175b6359699f1cc0e631d318d98c64c6398e351acab2c1f094e84a6c2532129e8542d4a135b09ac84d796c3da15ad0ad9282c320b477cc63a631b318c98c7b4bb5a5dcc58952d3e061d030d818640c3adb19ca2c8ca63f18778c37c619e30d2927b4935a49b05b9cc63a631b318c98c7,0x8640c3ca4da526ee27abc1bf861ec30ee18730c3e150accbc1bf861ec30ee18730c3e150ac2c9e307079c36c16b60be061d030d818640c34a55dc7827c7223c3617098535f8c3bc61be30cf1869493da49ad24d82dce631d318d98c64c6398b0b7817c0c3a061b030c8187948badb1acb4ce8f606f02f818,0x7618370c19860f02816e64f17833f0c1d860dc3066183c0a05b983c7030e8186c0c32061dc50a72bc19f860ec306e18330c1e0502dce061d030d818640c3ca4da526ee27abc1bf861ec30ee18730c3e150accbc1bf861ec30ee18730c3e150ac2c1e3270bc19f860ec306e18330c1e0502dce061d030d81,0xe061d030d818640c3b89d3818740c360619030f2936949bb89f3270e061d030d818640c3b89cb818740c360619030f2916948bb89f3818740c360619030ee272c1c36c16b60be061d030d818640c34b05dc4f90387030e8186c0c32061dc70a853e5e0cfc3] = true := by decide +kernel
def p0_28 : AtlasEntry := (26, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,24),(18,25),(19,24)], x0 ++ [(12,13),(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 28 24 p0_28 [0x163656d02fc1a760d370699834d2587b48ba961a320c89b49fc58ee2c6f16338b1f816dc0b69b436a3990f607c58ee2c6f16338b1e524d2927b493b0b732d27f163b8b1bc58ce2c6caca05f814ec0a6e0533029a4b0ea586b48b4641911693f8b1dc58de2c67163f02db816d1686d47b21cc0f0d85c2614d,0x7b237817e0c3b061b830cc187948ba969a4b4cf8e644581f963bcb1be58cf2c79493da49ad24ec2dcc949fe58ef2c6f9633cb1b2b3817e043b021b810cc08752d34a45a4b4ce8f646702fc087604370219810ea5a6948b49699f1cc88303e2c7716378b19c58f292694935a49d85b9b693f8b1dc58de2c67,0x917b48b5a45da569c24b6125e522d2917b48b5a45bb7caa4b3434c8f8b1bc58f62c6b163cca6595ca13f8b1bc58f62c6b163ccb8532d4e125b092f2916948bda45ad22ddaa2b3228c0fcb1de58df2c679634a49ed24d6927616e6ca4ff2c779637cb19e58d95bc0bf061d830dc18660c3ca45d4b4d25a674,0x22d6916ed5951916607c58de2c7b16358b1e6532cca0659032f2916948bda45ad22ed2bcd551dba8ecb4790134809ec04d6026a4bb434c8f8b1bc58f62c6b163cca6595ce13f8b1bc58f62c6b16370e6532d4a1259092f2916948bda45ad22ddaaabb22ac0f8b1bc58f62c6b163cca6599c0cb6065e522d2,0x58f3299657184fe2c6f163d8b1ac58f32e14cb528496424bca45a522f6916b48b76aeaac8bb03e2c6f163d8b1ac58f3299667032d8197948b4a45ed22d691769527032d8197948b4a45ed22d6917655251a1a647c58de2c7b16358b1e6532cae109fc58de2c7b16358b1e6532e16a7092d8497948b4a45ed,0x5a45a122c8db61f092e8496c24b2125e4b0f6916b48b464191b6d3e125d092d8496424bca45a522f25a6747b236da7c24ba125b092c8497948b4a45e4b4cf8e646581f16378b1ec58d62c7994cb32819640cbca45a522f6916b48bb4ab3554765a3b751e404d2027b0135809a92ad0d323e2c6f163d8b1ac,0x1259092f2916948bda45ad22e92aabb21812794134a09ed04d6827d16e7092d8497948b4a45ed22d6917495159904093ca09a504f6826b413e8b728496424bca45a522f6916b48ba4aeaac86049e504d2827b4135a09f45b9c24b6125e522d2917b48b5a45d25654646db0f8497424b61259092f2587b48b,0xa320d09969f092e8496c24b2125e522d291796d33a3da132d3e125d092d8496424bca45a522f2da67c73434c0ca4da526f6936b49bf0b538496c24bca45a522f6916b48be4a92cd0a1259092f2916948bda45ad22f92bcab438496c24bca45a522f6916b48be4ad28d0651024f28269413da09ad04fa2dca,0x4f6826b413a8b738496c24bca45a522f6916b48ba4a8acd02049e504d2827b4135a09d45b9424b2125e522d2917b48b5a45d25755683024f28269413da09ad04ea2dce125b092f2916948bda45ad22e92b2a3426587c24ba125b092c849796c3da45ad22d091684cb0f8497424b61259092f2d87b48b5a45,0x91c24ba125b092c8497948b4a45a4b4e92747b21cd8616526d2937b49b5a4df8599c24b6125e522d2917b48b5a45f25496645092c8497948b4a45ed22d6917c95e5591c24b6125e522d2917b48b5a45f2569464348812794134a09ed04d6827516e5092c8497948b4a45ed22d691749555da0c093ca09a50,0x19980ce52c6948b7221d24e8f646241fc06760337019980ce52c69497d1639d1cc883633687f0b3b859bc2cce166b1667810ec086e0433021c928d25a6b0433a41919b07e51bd28dd946e4a37ca05a502f692e747321ed8c5a1fc2cee166f0b33859ac599e043b021b810cc08724a34969e8e5f8a413a41,0x166f0b3d859ac2cf62b16659b156c372b817440bf859bc2cf6166b0b3d8ac59976c5102e9817f0b37859ec2cd6167b158b32ad8a3633287f8b3bc59be2ccf166b166581cdc0e66073ca45ca58dc987493a3d919907f039d81cdc0e66073ca4bca58f458e7473222d8c4a1fe2cef166f8b33c59ac59960337,0x6e372a8175c0bf859bc2cf6166b0b3d8ac59976c59b0dcaa05d302fe] = true := by decide +kernel
def p0_29 : AtlasEntry := (27, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,24),(18,25),(19,26),(19,25)], x0 ++ [(12,13),(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,24)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 28 23 p0_29 [0x8ee3c6f1e338f1b0b6817e0d3b069b834cc1a6b2c3da45dcb0d190604da4fe0c7706378319c18fc0b6e05b4da1b51cc07b23e3c771e378f19c78f29269493da49f85b99693f8f1dc78de3c671e3616502fc0a7605370299814d658772c35a45a320c08b49fc18ee0c6f0633831f816dc0b68b436a3d80e64,0xee5a6b2d33a3d81bc0bf061d830dc18660c3ca45dcb4d65a67c73022c8fcf1de78df3c679e3ca49ed24d6927e16e64a4ff3c779e37cf19e78d859c0bf021d810dc0866043b969a522d65a6747b033817e043b021b810cc08772d34a45acb4cf8e604191f1e3b8f1bc78ce3c794934a49ad24fc2dcdb49fc7,0x5b032f2916948bda45ad22ed2b4e125b092f2916948bda45ad22cdb655259a1a607c78de3c7b1e358f1e6532c2e509fc18de0c7b0635831e64c2996a7092d8497948b4a45ed22d69166d5159814647e78ef3c6f9e33cf1a524f6926b493f0b736527f9e3bcf1be78cf3c6c2de05f830ec186e0c33061e522,0xbca45a522f6916b48b36aca8c0b323e3c6f1e3d8f1ac78f3299625032c8197948b4a45ed22d6917695e6ba8ed5476da3c809a404f6026b013525da1a607c78de3c7b1e358f1e6532c2e709fc18de0c7b063583198732996a5092c8497948b4a45ed22d69166d555d815647c78de3c7b1e358f1e6532c4e06,0x378f1ec78d63c7994cb0b8c27f0637831ec18d60c79930a65a9424b2125e522d2917b48b5a459b5755605d91f1e378f1ec78d63c7994cb138196c0cbca45a522f6916b48bb4a938196c0cbca45a522f6916b48bf2a928d0d303e3c6f1e3d8f1ac78f3299617084fe0c6f063d831ac18f329930b538496c24,0x497b2c3da45ad22d0916065b0f8497424b61259092f6587b48b5a45a320c0cb69f092e8496c24b2125e522d2917b2d33a3d8196d3e125d092d8496424bca45a522f65a67c73030c8f8f1bc78f63c6b1e3cca658940cb2065e522d2917b48b5a45da559aea3b6d1daa8f20269013d809ac04d495686981f1e,0x4d6827d16e5092c8497948b4a45ed22d691749555d80c093ca09a504f6826b413e8b738496c24bca45a522f6916b48ba4a8acc02049e504d2827b4135a09f45b9424b2125e522d2917b48b5a45d25755603024f28269413da09ad04fa2dce125b092f2916948bda45ad22e92b2a3032d87c24ba125b092c8,0x6c3da45ad22d1906844b4f8497424b61259092f2916948bdb699d1ed08969f092e8496c24b2125e522d2917b6d33e39a1a646526d2937b49b5a4dd85a9c24b6125e522d2917b48b5a45f25496685092c8497948b4a45ed22d6917c95e55a1c24b6125e522d2917b48b5a45f2569468308812794134a09ed0,0x6049e504d2827b4135a09d45b9c24b6125e522d2917b48b5a45d25456681024f28269413da09ad04ea2dca1259092f2916948bda45ad22e92baab41812794134a09ed04d6827516e7092d8497948b4a45ed22d6917495951a112c3e125d092d8496424bdb61ed22d6916848b422587c24ba125b092c8497b,0x32ec5209d20c0e125d092d8496424bca45a522d65a7493a3d80e6c32b2936949bda4dad26ec2c4e125b092f2916948bda45ad22f92a4b3028496424bca45a522f6916b48be4af2ac0e125b092f2916948bda45ad22f92b4a301a44093ca09a504f6826b413a8b728496424bca45a522f6916b48ba4aaaed0,0xcde2c4b019b80ccc06739634a459910e92747b03120fe033b019b80ccc06739634a4be8f1ce8e6041b19b43f879dc3cde1e670f378b13c087604370219810e5946b2d378219d20c0cd83f28de946eca37251be502d2817b4973a3980f6c62d0fe1e770f378799c3cde2c4f021d810dc08660439651acb4f4,0xe5502e9817f0f37879ec3cd61e7f178b12cd8ab61b95c0ba205fc3cde1e7b0f35879fc5e2c4bb6288174c0bf879bc3cf61e6b0f3f8bc58956c51b19943fc79de3cdf1e678f378b12c0e6e0733039e522e72c664c3a49d1ec0cc83f81cec0e6e0733039e525e72c7a3c73a398116c6250ff1e778f37c799e3,0x371b9540bae05fc3cde1e7b0f35879fc5e2c4bb62cd86] = true := by decide +kernel
def p0_30 : AtlasEntry := (28, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,24),(18,25),(19,26),(19,27),(14,15)], x0 ++ [(12,13),(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,24),(19,25)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 28 16 p0_30 [0x2d16968bdb45ada2f3a9dc2a155973c54e1994ce150a7cf0a9d84cf42a6a153f0e9db2cdc3a79973426cf1613370a9e854d42a7e1d3b259b874f12e684d1e3c2a6e153d0a9d84cfc3a766b370e9e6dcd0993c7854dc2a7613350a9f874ec566e1d3c5b9a13078cb45a5a2f6d16b68bcea770a855258f1438,0x2a7653350a9f874f16e6e1d3b159a13078cb45a5a2f6d16b68bcea770a855250f16386653385429f3c2a76333d0a9a854ed96761d3ccb99874d09b3c58ccdc2a7a15350a9d92cec3a7897330e9a13478f0a9b854f42a76333b359d874f36e661d34264f1e15370a9d8ccd42a762b3b0e9e2dccc3a684c1e3,0xa76733cdb9d874ecd6661d34264f1e15370a9d9ccd42a78b73b0e9d8accc3a684c1e32d16968bdb45ada2f3a9dc2a155953c5ce1994ce150a7cf0a9d94cf42a6a153f0e9e65cdc3a76cb3426cf1653370a9e854d42a7e1d3c4b9b874ec96684d1e3c2a6e153d0a9d94cfc3a79b7370e9d9acd0993c7854dc,0x76153b1599854ea284b9e3c3a6e1d3b299f854f16e6e153b159d450963c7874dc3a76333b159d854f16e66153a8a12a78f0e9b874ec267e153b159b854f16e7514250f18386653385429f3c2a76733d0a9a854f32e761d3b6599874d09b3c59ccdc2a7a15350a9e25cec3a764b330e9a13478f0a9b854f42,0x99f854f36e6e153b359d450963c7874dc3a76333b359d854f36e66153a8a12a78f0e9b874ec267e153b359b854f36e7514250f19386526d2937cd669f316e79b73f0a9d854dc2a661534262dcf36e7e153b0a9b854cc2a684d203894ec4a7c5b9e6dcfc2a7615370a99854d0914064f1e1d370e9d9ccf16e,0x43a6a1d3b259d854f12e66153a8a12a78b099e874d43a7e153b259b854f12e7514250f1a386526d2937cd669f316e79b73f0a9d854dc2a661534262dcf36e7e153b0a9b854cc2a684d203894ec4a7c5b9e6dcfc2a7615370a99854d0914060f1e1d370e9d9ccf36e76153b3599854ea284b9e3c3a6e1d3b2,0x8b099e874d43a7e153b659b854f32e7514250f1b386526d2937cd669f312e79973f0a9d854dc2a6615342625cf32e7e153b0a9b854cc2a684c20312e79973e253b129fc2a7615370a99854d091406cf16733d0e9a874f12e76153b2599854ea284b9e2ca67a1d350e9f854f12e6e153b259d450963c58ccf,0x30a853a6526d2937cd669f312e79973f0a9d854dc2a6615342625cf32e7e153b0a9b854cc2a684c20312e79973e253b129fc2a7615370a99854d0914068f16733d0e9a874f32e76153b6599854ea284b9e2ca67a1d350e9f854f32e6e153b659d450963c58ccf43a6a1d3b659d854f32e66153a8a12a7] = true := by decide +kernel
def p0_31 : AtlasEntry := (28, e0 ++ [(10,18),(11,19),(12,20),(13,21),(12,22),(13,23),(18,24),(18,25),(19,26),(19,27)], x0 ++ [(12,13),(18,14),(18,15),(18,16),(18,17),(19,14),(19,15),(19,16),(19,17),(19,24),(19,25),(14,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 28 12 p0_31 [0x4b633e60e1e1337099e84cd4267994c9f3c266e133d099a84cf33554c9f2278b9c3c266e133d099a84cf32993e784cdc267a1335099e6533553e44f1638784cdc267a1335099e65327cf099b84cf4266a133aae65327c89e2a70f099b84cf4266a133cca64f9e1337099e84cd426799aaa64f913c50e1038,0x9a85cf32993e785cdc2e7a17350b9d5732993e40f1538785cdc2e7a17350b9e65327cf0b9b85cf42e6a173ccd55327c81e287089c0e9b60b5b05f84cec266e1333099d658cf9b386d82d6c17e133b099b84ccc26749633e68e0960b5b05f84cec266e1333099d6d8cf99382582f6c17e133b099b84ccc267,0x2c67cd9c36c16b60bf0b9d85cdc2e66173a4b19f34704b05ad82fc2e7617370b9985ceb6c67cc9c12c17b60bf0b9d85cdc2e66173a5b19f3070f0b9b85cf42e6a173cca64f9e17370b9e85cd42e799aaa64f903c5ce1e17370b9e85cd42e7994c9f3c2e6e173d0b9a85cf3299aa9f2078b1c3c2e6e173d0b,0xea16d50b7985b4c2de65127caa82e70ca09a504f6826b413c2a1548e85bd42daa16f30b6985bc4e64f97506504d2827b4135a09e770a8556594194134a09ed04d6827115a3830f4186a0c35329cac8f12c13e4560e043d021a810e5646a653c4904f9058554153850e074db05ad82fc2e7617370b9985ceb,0x526d29367cd1c391c6c8e3cb51d6d8d2d47949b4a4d9f3270e471b238f25474b634951e526d29367cc1c328669433da19ad0cf0a85526504d2827b4135a09c4558e0c3d061a830ef156a2539491b04f91543810f4086a043bc55ca48d44a6413e41517506504d2827b4135a09e41ad20d7b188ab2ca0742d,0x4335a19e150aacca09a504f6826b413c835a41af6311525d5194134a09ed04d682711523830f4186a0c3fc55a994e5646c13e4540e043d021a810ff1572b235329904f90505950e85bd42daa16f30b6985bcca24f945458e15381d391c6c8e3cbd1d658d2f47949b4a4d9f3670e471b238f2747496349d1e,0x904f90505d60e85bd42daa16f30b6985b44a64f95587a24dd127a8935449e41ad20d79198ab28b0b9c2c703a7278d93c75963cbd1a5e8f2936949b3e6ce1c9e364f1d258f274693a3ca4da526cf9a387278d93c75b63cb51a5a8f2936949b3e64e1c9e364f1d2d8f254692a3ca4da526cf9838650cd2867b,0x71b2b8f2f4697a3acb1e526d29367cd9c395c6cae3c9d1a4e8e92c7949b4a4d9f3470e571b2b8f2d4696a3adb1e526d29367cc9c395c6cae3c951a4a8e96c7949b4a4d9f3070ca19a50cf6866b433c2a156994334a19ed0cd686731523830f4186a0c35729cbc8d12c13e4540e043d021a810e5e46ae5344,0xe874d1c38ac53a64e1c5629d30703a72f8d97c797a3acb1a5e8f2936949b3e6ce1cbe365f1e4e8e92c693a3ca4da526cf9a3872f8d97c796a3adb1a5a8f2936949b3e64e1cbe365f1e4a8e96c692a3ca4da526cf98385ce074e5] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 23 r0 [0x33930e130a4acaa89a48a079c69859449038c2881840801e8a41c261495544d24503ce34c2ca2481c61440c20400b4121551349140f38d30b289207185103081001cf485544d24503ce34c2ca2481c61440c2040033920d30746a3f178ec5626ae8d47e2f1d8ac4c5e170e8543854296bc2e1d0a870a8529,0x9859449038c2881840804e7ac30bacaa89a48a079c69859449038c2881840804672c1c2614d5931759551349140f38d30b289207185103081007d14c5d65544d24503ce34c2ca2481c61440c20401b4131759551349140f38d30b289207185103081005cf4c5d65544d24503ce34c2ca2481c61440c20401,0xd85d65544d24503ce34c2ca2481c61440c20403b417185d65544d24503ce34c2ca2481c61440c2040373d7185d65544d24503ce34c2ca2481c61440c204033397174c384c29ac2eb2aa2692281e71a61651240e30a206102017b0bacaa89a48a079c69859449038c2881840805682c30bacaa89a48a079c6,0xb135746a3f178ec56262cb0bacaa89a48a079c69859449038c2881840809ecb0bacaa89a48a079c69859449038c2881840809682832c2eb2aa2692281e71a61651240e30a2061020239ea0cb0bacaa89a48a079c69859449038c288184080867281c2614d61759551349140f38d30b28920718510308100f,0xaa89a48a079c69859449038c288184080c67263c361709852585d65544d24503ce34c2ca2481c61440c20405f4521e1b0b84c292bacaa89a48a079c69859449038c288184080b68242eb2aa2692281e71a61651240e30a20610202b9e90bacaa89a48a079c69859449038c288184080a67243a351f8bc762,0x6585d65544d24503ce34c2ca2481c61440c2040776531e1b0b84c29acb0bacaa89a48a079c69859449038c288184080e6c2632c2eb2aa2692281e71a61651240e30a206102037a298cb0bacaa89a48a079c69859449038c288184080d682632c2eb2aa2692281e71a61651240e30a2061020339e98cb0bac,0xdb4cb0bacaa89a48a079c69859449038c288184080fedb4cb0bacaa89a48a079c69859449038c288184080f679c3c3617098535a] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 18 e0 x0) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end W3Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
