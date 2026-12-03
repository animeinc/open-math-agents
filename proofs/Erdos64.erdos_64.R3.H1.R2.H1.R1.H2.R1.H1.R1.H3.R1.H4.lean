import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H3.R1.H4`

Closes all even cubic orders up to `N = 28` avoiding `C4, C8, C16` using 960-bit
bitmask certificate streams (206 words across 25 chunked leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,10)]
def x0 : List (Nat × Nat) := [(4,8),(4,9),(5,8),(5,9),(5,10),(5,11),(8,11)]
def r0 : AtlasEntry := (14, e0, x0)
def p0_0 : AtlasEntry := (20, e0 ++ [(8,14),(9,15),(15,16),(10,17),(17,18),(17,19),(15,14)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 28 19 p0_0 [0xacea2a25691e0acd05675151745a35141154cc6a66ea433521fc14de0a7d168e85426c1b21ba20cd10726d3e841b420f0281610d10dd0866843d021a810e3da73154969d0866843d021a810e3da7315496af60709033d81e068d557b439e419ed0f02269abda1cf20cf6878113497521da90fa5413100e24,0x4d18a79053e8e8542d1366bd8d5ec71ed3ea43b521cb4b306b10d588782834141ed22d64ac43c141a0a0f6916b2d693ab49f056e82b7aaaaaa803461ecdad66d7a0c35061d0483c12e6920d4907bd839ec18f60f12269288298414f6917a15098820a7b48bd0a84c482b7d0a86aa6a6a035a46ad23c159a0,0x74ad23c159a0acea2bae8b46a282cc51c728c3947d4836a41e85a9905386298314f42a1316414e18a60c53e8e8542d13667b4f5ec6af63ea43b521cb4b306b49d5a4f82b7415bd5565ac435621e0a0d0507b48b552b10f05068283da45aaac80ce51a728f3147d4836a41e85a98c534629e414f42a131631,0xc690da2a1357854dc2a76c5330a9c690da2a1316958d4ac7909b484dda7325a91c342a1f8bc762a250fc5e3b1516a55369cca67724acc51a628e314618a3ea41b520f42d4c829a414e20a61053d0a84c590534829c414c20a7d1d0a85a26ccc53a629e314e18a7ea43b521cb4b306b48d5a4782b34159d45,0x146e1c330e1f286d94376583e1d1b0e8d5319422a98f5ac6ad63d051b520f6b07a16178d4dc6a76c5331a9c690da3a13578d4dc6a76c5331a9c690da3a1316b58d5ac790bb485dda7725a99c04146e1c330e1f286d94376583e1d1b0e8d5319422a98f4ac6a563ea41e828f2b07a1617854dc2a76c5330a9,0xcf8267857342b9c314e16e6d15098a6a47c123c2b1a158f2036901b2d66c1d360f90674833ec19d050483050c8287c6c3e529b294e6d27c283614195a4da2c41a31ed18fd1a6e8d395799a34cd486d1350d18f68c7e8d37469cabccd1a66a436898be0d6f06be151b0a8d5269412d21c160907c2e1d09c84,0xa630f7186cad285e6c0d360790634831ec18ec2c2cd81a6c0f20c69063d831d85859b434da1f058292da91eaa8d55466a53d6b1e516d28b6c120973a0a7ab5355a9db14f5ae70d33357414f56a6ab53b629eb5ce1a6662c833a419f60cfe170aeae909a408287a50be529b294f319698cb44f45a351624d4,0xecacaca4365c6b2e3e40db206e65c7c1c360e1ed46d0974866c0d360790634831ec18ec2c25b01e940f34069a03b681e630d3187b8c3e4b2599f01b780dc658f2436921bd90da0aec0cd81a6c0f20c69063d831d85859b434da1f058292d281e680d34076d03cc61a630f7186d4d281e680d34076d03cc61,0x336069b03c831a418f60c7616e66d0d3687c160a4b4a079b074d83e419d20cfb067b2b534a079a034d01db40f318698c3dc61b2b490d281e680d34076d03cc61a630f7186d4d281e6c1d360f90674833ec19] = true := by decide +kernel
def p0_1 : AtlasEntry := (21, e0 ++ [(8,14),(9,15),(15,16),(10,17),(17,18),(17,19),(15,20),(9,14)], x0 ++ [(15,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 28 18 p0_1 [0x32bd061a830e2da6c12d3500e0631b21bb28cd947c0838949f420da10661c0a0568d61b2b0db020f40c6a0638489e820c636130aa9b0c78723db41ada0e12065b03c0d1ae981a7c0c38999c5a0cb687811358a6981a7c0c38999c5a0cb687811358a4ba087132bd021a810e2da6412d3101a552f85c3a139,0x621ab10f05068283da49aeb2c17ad235691e0a2d0516b2a20383d168d4504e0e31b21bb28cd947c1839949f460da306e1c0a0568d61b2b0db020f40c6a0638489e820c636130aa9b0c78f23db41ada0cb6070903c0d1ae981a7c1c3999996d0e2d07811358a6981a7c1c3999996d0e2d07811358a4ba1873,0x9603d701ab80f8806c403d881c45a99703d601ab00f8a06c503da41b0b2b0cb01eb80d5c07c4036201ec40e22dccb81eb00d5807c5036281ed20d959607d623ab11f050e8287da4bb0b0b0c489c244c1227da836d41f220d910761566581f588eac47c143a0a1cb4b586580f5886ac43c141a0a0f6926bad,0xeda1dda0f1a2692cca5a652fa187a0c35061ddb4ee25a6a8383d168d45446ca39329e244d1227c083e841b420f02816630b4fb6875b432da1f030e6d06db43c289a4b1296894be821e810d408736d39896b83d168e9544c50707a2d1a8a0b2c07ac435621e0a0d0507b4936a6582f5a46ad23c145a0a2d65,0x596d2f53c964b73b686db43ada196d0f0a854976c0db6075b032d81f850dc2877283a0b52a90eda1b6d0eb6865b43e0b0535b5a3dc19ae0ce70663833e155b0aaea2aced83b6c1eb60e5b07c867a433f9a5a9a41690e0f45a351511b28ecca799134c89f060fa306d183c0a0598c6d36da1d6d0cb687c1c3,0x160a49ad17db036d81d6c0cb60782ab4155d25a9db436da1d6d0cb687c160a6aa90eda1b6d0eb6865b43e0b0525db036d81d6c0cb60790cb4865ec32f92d4eda1b6d0eb6865b43e0b0525eaa37551daa8cd5477653ca2da516c83692e7ad4dd6a76b5335a9dd90ee0a717333155213483b22fb696db4bada,0xeda1b6d0eb6865b43e0b0539db436da1d6d0cb6878542a72d7666bb3ec69b634eb1a658d3f469dc14cc954c2d31db436da1d6d0cb687c] = true := by decide +kernel
def p0_2 : AtlasEntry := (21, e0 ++ [(8,14),(9,15),(15,16),(10,17),(17,18),(17,19),(15,20),(9,16)], x0 ++ [(15,14),(9,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 28 24 p0_2 [0x29a5a424b07c1a360d1f0582a27035894ade0d6706b95a5c81ae4b86a9e4b257820ab70659832e8687258be0d5b06af92c9552828f834720a3ed31b068f4146c25829f434fc2a7a0d36869ec14cd4b053e869f854f41a6d0d3d8299896a092c1f068d8347c160a8b8341f0b87427291c34aa5d0fd5ebb541,0x1ab60d5c3a1f92aaaae34896a44b9225f0583494d5921a44b5225c912f82c1a4a6b6066b033dad1c85cf638140b334896a44b9225ab782c1a4a6b6176b0bbca5da52ef73292d4d21b2835941eda8e4287914348a1d85a9b2835941eda8e4287914348a1d8595b0a35851f22cf43c160a696147c8b3d0f058,0x75479ccec9a6e733d829ac14fa9a7e15348299916a8d225a912e4897c160d2535b22b5915c94af2a36951bda8dba5a964c6ca5d652fe5e0b0525d6036b01d2e0f050682838741b73258692c3a581f060d83070e935d64b0d25874b03e0c1b060e1d26c4c961a4b0e9607c18360c1c3a4d89760665ad32d7c,0x3ace1d76b4b9075d970f53c964af04156e1cb30e5d1d0ecb17c3ab61d5b2792aa5051b068e4147c1a36d31e828d84b0536869f8d4fa1a6a0d3d8299a960a6d0d3f1a9f434d41a7b053312d416583e1d1b0e8d83c1514ce1c1a0f85c3a13964bae960692ebe0d5b06af92acc975d2c0d25d7c1ab60d5f2559,0x5829ab2434896a44b9225f05834949684cd426795a39099fc70281666912d4897244b56f058349496c26d6137949b4a4de66d25a92636506b283db51c850f22869143f0b536506b283db51c850f22869143f0b2b6146b0a3e479e8782c1492c28f91e7a1e0b0524b4c5960f8746c3a360f0544e0eb1295bc,0x348299916a8d94baca5fcbc160a6aac065603e5c1e0a0d050706836e6cb0d6587cb03e1c1b0e0e0d26bad961acb0f9607c38361c1c1a4d89b2c35961f2c0f8706c3838349b12ec0c4b5a25af8756c3ab8343b255555c5931a44b5225c912f82c1a4a4b6456b22b9295e546d2a37b51b34b53652eb297f2f0,0x70a85522d50e0a3e0d1b068e414760a3e531b298d4146ca4829f434da1a78973d069a834d60a6d1352414fa1a6d0d3c4b9e834d41a6b0536898b5876ac3bc89da44ef92c9552d41c1a0f85c3a13972c0f65d6b2ebe1d5b0ead92ace581ecbad65d7c3ab61d5b25597547934ece666733d829ac14da9a7e35,0x220a1eb8ed5c772e3be4b2672aacb85a5c2d60a789d0a84c4d501c54d82a794734a399054f58e6ac73c141a0a0e58e6cccb09a584e414760a3d709ab84f42c260a1eb8ed5c772e3be4b2672aacb85a5c2d60a789d0a84d4c50082ade276713bd61dab0ef2276913be4b2558312fcb17a58bf581eac0f7299,0x29db14e3666629a8382c151082ade476723b9581e48ed2477b23be4b2672acd051f178d8bc720a39641a828f42cad829f14cd8a6785739629ac14e16666ad829f14cd8a6785739629ac14e166662e0b05452500c54c82a794734a39b054f58e6ac73c141a0a0e58e6cccb09a584e414760a3d709ab84f42c,0xea587e2d3e9b9b4dccd4b053a961f8b4fa6e6d3733558c1a0a35051f2b0d958720a3ebf1b5f8ef146d45829f2b4d95a7d7336b999aaa60598382c151082ade4f6727bb581e49ed24f7b27be4b26f2ac5051f378d9bc720a3d051db20f42ca5829f34cd9a678d73d829db14e36666a5829f34cd9a678d73d8,0x30f05264143616414f60a69053d0a84d99053d829a414f42a13658d14143d135a89af8916c48bc1439050d555606c14d60a7a150e14c59d834ec1e988d4c47d8236c11f8b0ee294d829ac14ea587e2d3ebb9b5dccd4b053a961f8b4faee6d773355cc18d8346c1e988d4c47d8236c11f8b0e6294d829ac14,0x97c14bd435aa1af12d4d053a829e414fac37561be95656345cc1b14358a1f050f50c6a863b0e05b9a0a35051c828f5866ac33d0b4b60a6b053e44de8543a5356c52d6297c14bd435aa1af12d4d053a829e414fac37561be956573458c0d3058a0f2c069603e3c1b1e0f050662836e5050f4786a3c3e261b1,0xd0d829ac14e414fa150e94d5b14358a1f050f50c6a863b0e05b9a0a35051c828f5866ac33d0b4ae68d8a1ac50f8287a8635431d8702dcd051a828e4147ac335619e85a56346c14d60a720a7d0a84c5b14358a1f050f50c6a863b0e05b9a0a35051c828f5866ac33d0b4b60a6b053e44de8543a5356c52d62,0xc11b608fc1868d834a6c14d60a71297e445e85426a59a360a6b053d0a84c56306828d4147962b4b15c828f5816ac0bd0b5360a6b053cb03a581f42a13154c1a0a35051c828f42d4d949aca4f5816ac0b9605e27c2bcb3417877dc3b6e1dfa2ce5917c1a0ac4b93682f06fb836dc1bf459cb22f8341589724,0x6287c1436090683c12e48b16346c14d60a7c89bd0a84d59d83bb11e988d4c47d8236c11f8b0d3b0694d829ac14ea52fc89bd0a84d4b345cc1b0535829e854262d829ac14f9117a1509b36086b043e021b0683c1209736086b043e021b0683c120972458b9a360a6b053e445e85426ac6c1cd88f4c46a623e,0x360a6b053d0a84d9b0535829e85426cb1a11917d4c36a61e930d49874120b04b953466d4d36a7a6235311f608db0472623e0a5360a6b053f4e9f359ba1e89b169059a360a6b053d0a84c5b0535829f226f42a1366c50d6287c1436090683c12e6c50d] = true := by decide +kernel
def p0_3 : AtlasEntry := (21, e0 ++ [(8,14),(9,15),(15,16),(10,17),(17,18),(17,19),(15,20),(9,20)], x0 ++ [(15,14),(9,14),(9,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 28 24 p0_3 [0x29a5a424b07c1a360d1f0582827035894ade0d6706b95a5e81ae4b86a9e4b257820ab70659832e8687258be0d5b06af92c9550828f8347a0a3e931b068e4146c25829f434fc2a7a0d36869ec14cd4b053e869f854f41a6d0d3d82998968092c1f068d8347c160a0b8241f0b87427291c34aa5d0fd5ebb551,0x1ab60d5c3a1f92aaaae24896244bd225f0583494d5921244b1225e912f82c1a4a6b6066b033dad1e85cf638140b324896244bd225ab782c1a4a6b6176b0bbca5da52ef73292d4d21b2835941eda8f4287914348a1d85a9b2835941eda8f4287914348a1d8595b0a35851f22cf43c160a696147c8b3d0f058,0x75479ccec9a6e733d829ac14fa9a7e15368299916a892258912f4897c160d2535b22b5915e94af2a36951bda8dba5a964c6ca5d652fe5e0b0525d6036b01d2e0f050682838741b73258692c3a581f060d83070e935d64b0d25874b03e0c1b060e1d26c4c961a4b0e9607c18360c1c3a4d89760665ad32d7c,0x3ace1d76b4bd075d970f53c964af04156e1cb30e5d1d0ecb17c3ab61d5b2792aa1051b068f4147c1a36931c828d84b0536869f8d4fa1a6a0d3d8299a960a6d0d3f1a9f434d41a7b053312d016583e1d1b0e8d83c1414ce1c120f85c3a13964bae960692ebe0d5b06af92acc975d2c0d25d7c1ab60d5f2559,0x5829ab2424896244bd225f05834949484cc426795a3d099fc70281664912c4897a44b56f058349496c26d6137949b4a4de66d25a92636506b283db51e850f22869143f0b536506b283db51e850f22869143f0b2b6146b0a3e479e8782c1492c28f91e7a1e0b0524b4c5960f8746c3a360f0504e0eb1295bc,0x368299916a8d94baca5fcbc160a6aac065603e5c1e0a0d050706836e6cb0d6587cb03e1c1b0e0e0d26bad961acb0f9607c38361c1c1a4d89b2c35961f2c0f8706c3838349b12ec0c4b5a25af8756c3ab8343b255555c5931244b1225e912f82c1a4a4b6456b22bd295e546d2a37b51b34b53652eb297f2f0,0x70a85422d50e0a3e0d1b068f4147c2636131d828c4146ca6829f434da1a78973d069a834d60a6d1353414fa1a6d0d3c4b9e834d41a6b0536898b5836ac1bc88da446f92c9552d01c120f85c3a13972c0f65d6b2ebe1d5b0ead92ace581ecbad65d7c3ab61d5b25597547934ece666733d829ac14da9a7e35,0x220a1eb86d5c372e1be4b2632aacb85a5c2d60a789d0a84c4d401c54d82a794334a19eb0cd58664153c141a0a0e5866cccb09a584f4147ae135709d828f42c260a1eb86d5c372e1be4b2632aacb85a5c2d60a789d0a84d4c40082ade236711bd60dab06f2236911be4b2558312fcb17a58bf581eac0f7299,0x29d314e3666629a0382c141082ade436721b9581e486d2437b21be4b2632ac9051f078d83c7a0a396418828f42cad829f04cd826785738629ac14e16666ad829f04cd826785738629ac14e166662e0b05052400c54c82a794334a19eb0cd5866c153c141a0a0e5866cccb09a584f4147ae135709d828f42c,0xea587e2d3e9b9b4dccd4b053a961f8b4fa6e6d3733558c120a31051f2b0d9587a0a3ebf1b5f8ef146d45829f2b4d95a7d7336b999aaa60598382c141082ade4b6725bb581e496d24b7b25be4b26b2ac1051f278d93c7a0a39051db20f42ca5829f24cd92678d73d829d314e36666a5829f24cd92678d73d8,0x30f05264143617414f60a6d053d0a84d9d053d829b414f42a13658d14143d135a89af8916c48bc1439050d555606c14d60a7a150e14c59d834ec1c988c4c47d8236c11f8b0ee294d829ac14ea587e2d3ebb9b5dccd4b053a961f8b4faee6d773355cc18d8346c1c988c4c47d8236c11f8b0e6294d829ac14,0x97c14bd435aa1af12d490538829f414fac37561be95656345cc1314318a1f050f50c6a863b0e05b920a31051e828f5866ac33d0b4b60a6b053e44de8543a5354c52c6297c14bd435aa1af12d490538829f414fac37561be956573458c0d3058a0f2c069603e3c1b1e0f050662836e5050f4786a3c3e261b1,0xd0d829ac14f414fa150e94d5314318a1f050f50c6a863b0e05b920a31051e828f5866ac33d0b4ae6898a18c50f8287a8635431d8702dc90518828f4147ac335619e85a56346c14d60a7a0a7d0a84c5314318a1f050f50c6a863b0e05b920a31051e828f5866ac33d0b4b60a6b053e44de8543a5354c52c62,0xc11b608fc1868d834a6c14d60a71297e445e85426a59a360a6b053d0a84c56304828c4147962b4b15e828f5816ac0bd0b5360a6b053cb03a581f42a13154c120a31051e828f42d4d949aca4f5816ac0b9605e27c2bcb3407877dc3b6e1dfa2ce5917c1a0ac4b93680f06fb836dc1bf459cb22f8341589724,0x6287c1436090683c12e48b16346c14d60a7c89bd0a84d59d83bb11c988c4c47d8236c11f8b0d3b0694d829ac14ea52fc89bd0a84d4b345cc1b0535829e854262d829ac14f9117a1509b260863043e021b0683c12097260863043e021b0683c120972458b9a360a6b053e445e85426ac6c1cd88e4c462623e,0x360a6b053d0a84d9b0535829e85426cb1a11917d4c36a61e930d49874120b04b953466d4d36a726231311f608db047a623e0a5360a6b053f4e9f359ba1e89b169059a360a6b053d0a84c5b0535829f226f42a1364c50c6287c1436090683c12e4c50c] = true := by decide +kernel
def p0_4 : AtlasEntry := (23, e0 ++ [(8,14),(9,15),(15,16),(10,17),(17,18),(17,19),(15,20),(9,21),(21,22),(21,14)], x0 ++ [(15,14),(9,14),(9,16),(9,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 28 15 p0_4 [0x2c271a9d8d4ef8a663538f21b47426a71a9d8d4ef8a663538f21b474262d6b1ab58f217690bbdcda4b53380828dc38661c3a50dd960c9437c3a361d1aa632b45731e560f4ac7dc83f051a958f42c270a9d854ef8a661538f21b45426a70a9d854ef8a661538f21b454262d2b1a958f2136909bccda4b5238,0xd833d84c2baba4269060a19050f8d874a539b499294f8506c2832b49b45887463fa31ba34ed1a72bf334699b90da26a3a31fd18dd1a768d395f99a34cdc86d1315c1ace0d7c2a36151aa4d2b25a41834120f85c3a1390828dc38661c3a50dd960c9437c3a361d1aa632b45731ed60f5ac7e0a36e41ab58f4,0x487940eda079a034d01e630d3187b8c36a7940eda079a034d01e630d3187b8c3657942f36069b03c831a418f60c7616166c0d360790634831ec18ec2c2cda1a6d0ecbc160a4b6e47ad63d5519b94d5547945b4a2db04825cf829eb5cf56a77c5355a9c3cccd5f053d6b9ead4ef8a6ab53879998b20ce9067,0x1e418d20c7b063b0b0acb07701b8cb19c06f2436921bd90dba56979437895e6d0d3687b0abe0b053576066c0d360790634831ec18ec2c2cda1a6d0f82c1493718f6d079613cd81a6c0f20c69063d831b126e46ee53e191e158d0ac7901b480d96b360e9b07c833a419f60cee95965c2f36869b43e0b05356,0xcd81a6c0f20c69063d831d85b99b434da1f058292f281e6c1d360f90674833ec19ecad4f281db40f34069a03cc61a630f7186cad243ca076d03cd01a680f318698c3dc61b53ca079b074d83e419d20cfb067b2b2b290d971acb8e903732e3240df070d8387b51b5a5d219b034d8] = true := by decide +kernel
def p0_5 : AtlasEntry := (24, e0 ++ [(8,14),(9,15),(15,16),(10,17),(17,18),(17,19),(15,20),(9,21),(21,22),(21,23),(14,18)], x0 ++ [(15,14),(9,14),(9,16),(9,20),(21,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 28 14 p0_5 [0x6c2618cb0bb5a7c48be021b010e808640439b51b6b4cb9e14770a3d851cc28fb1d2b098c0e525b292e94964a4be0b06929a9a436d47f16378b1dc58ce2c7914348a1d85a9b6a3f8b1bc58ee2c67163c8a1a450ec2cae459b22ce916648b3d0f05829a6459d22cc9167a1e0b0534b48705834120f85c3a139,0x916ac8be061b030e818640c3b2b1ea4b8d606922d4917c0436021d010c80876563d49718c0e50bb285e942e4a17ca2da516c83e5729734966a4b3f0a9b854ec2a6615387619896c0e525b292e94964a4be0b06929ac2439496ca4ba5259292f82c1a4a6b5687ca136509d284c942795334a99c45a9b1f0b8,0x1d258f2b07e0c3b061e186eb4ba82c80a203c26760d37099f434fc2a6e153b0a99854c6146645a039496ca4ba5259292f82c1a4a6b9036c81ba40d9206f2a36951bda8dba5a984c795cb6532f058292e509b284e94264a13f0b8622dc7621f810dc08760433021cca8d95a6412e31b1ed76f85c36130b0b5,0x64b8d25c7c1a360d1f050992e3a583a4b8f8346c1a3e0a12e80c971d2c1d25c7c1a360d1f050964064b8e960e92e3e0d1b068f8284c971d2c6d25c7c1a360d1c346f82a4c963d2c1d258f2b07e0c3b061e186eb4b282e80c971d2c6d25c7c1a360d1c346f82a4c963d2c] = true := by decide +kernel
def p0_6 : AtlasEntry := (25, e0 ++ [(8,14),(9,15),(15,16),(10,17),(17,18),(17,19),(15,20),(9,21),(21,22),(21,23),(14,24),(14,19)], x0 ++ [(15,14),(9,14),(9,16),(9,20),(21,14),(14,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 28 13 p0_6 [0x5334a99c45a9f1f0b86c2618cb0b95a7c48be021b010e808640439951b2b4cb9e34771a3d8d1cc68ff1d2b098c0e525b292e94964a4be0b06929292636d47f1e378f1dc78ce3c7914348a1f85a9b6a3f8f1bc78ee3c671e3c8a1a450fc2cae479b23ce91e648f3d0f0582926479d23cc91e7a1e0b0524b4c,0x1a48b5245f010d808740432021db58fd25c6303942eca17a50b9285f28f6947b20d94ca5cd259a92cfc6a6e353b1a998d4e0d86625b03098e525b292e94964a4be0b069292e40db206e9036481bca8da546f6a36696a795cb6532f05829ac2439496ca4ba5259292f82c1a4a4bd687ca136509d284c94279,0xb2e3e1d1b0e8e3a36c15272c1f658eb2c7b583f0e1d870f1c375a5d416405101e0d3b099984cda1a7e35371a9d8d4cc6a631a3322d01e572d94cbc160a6b9426ca13a5099284ec26188b70d887e0437021d810cc08736a36d69904b8c6c5b4dbe170d84c2c2d645ab22f8186c0c3a0619030edac7e92e358,0x365c6b2e3e1d1b0e8d8284e583ecb8d65c7c3a361d1b050974072c1f65c6b2e3e1d1b0e8d8284b203960fb2e35971f0e8d8746c14272c6f65c6b2e3e1d1b0e8e3a36c15272c1f658eb2c7b583f0e1d870f1c375a594174072c6f65c6] = true := by decide +kernel
def p0_7 : AtlasEntry := (25, e0 ++ [(8,14),(9,15),(15,16),(10,17),(17,18),(17,19),(15,20),(9,21),(21,22),(21,23),(14,24)], x0 ++ [(15,14),(9,14),(9,16),(9,20),(21,14),(14,18),(14,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 28 15 p0_7 [0x52972c3f4e9ba74ed3a6db7334e99896989b026d47f0637831dc18ce0c790434821b539066c833a419920cf82c14976b0ead17953b4a9df85c36130b33943eca1fa50f9287f2836941b2d4d2070e3e419b20ce9066483390f05829cb961fa74dd3a769d3edb99a74cc4b484980b60705834120f85c3a139,0x9da5cb04d92d46323c2e1b09870a85617050d8287414320a1e410d20877683a0b539066c833a419920ce43c160dc5259604da8fe0c6f063b8319c18f208690436a720cd906748332419f05829ae561f5a2f2a76953bf0b86c261667287d943f4a1f250fe426d21365a9260e1c7c8336419d20cc906721e0b,0x60cb0135a7dcbbe021b010e8087494b2021d6b4d2877312e56b0e2487e170d84c2ca9b0115a7dc9be021b010e8087494b2021d2b4d2837312e52b0e2487e170d84c2ca93018c0f0b86c3c9649859892c3e069b034e81a7c6c363619034f258761323591e170d8792c930b2bc196e0cbb065eb04d582660cb,0x6b0ad58572c2bf0b86c2616534c0d2c3a961f8b4dc5a762d3e9b9b4dccc5a66ce0a5b052e8296414becb65a4b30785c36130b0b9496ca4ba5259292f92c9d0b53949eca4fa5279293f42a1a698982874143d411aa08c828721c0b73e226f113b889eb04d58267113d0b4b9116c88ba4459222f42a1d29a9a,0x4d1a39116c88ba4459222f42a13551b4e9da7c0436021d010c80865ca369d3b4f8086c043a0219010cb922c7c45de22f7117d60bab05ce22fa56564d08917894bf222d9117488b2445d5742a1367328d9946960bf0b86c261652cd1ac2b5615cb0afc2e1b098599c14b60a5d052f50d6a86b20a5e25a8d64,0xc44ee227ac1356099c44f42d2e445b222e9116488bd0a874a6261a32c04d69f72ef8186c0c3a061d652c8187943bad69dc4b95ac38b21f85c36130b2a6c04569f726f8186c0c3a061d652c8187941ba569dc4b94ac38b21f85c36130b2a4c06b039116c88ba4459222f42a1367c46de237711b388de85426,0x58572c2bf0b86c261667052d8297414bd435aa1ac8297896a3191ac2b5615cb0afc2e1b098594c3434b0ea587e2d37169d8b4fa6e6d37331699938296c14ba0a59052fb2d9692cd1e170d84c2c2e525b292e94964a4be4b2742d4e527b293e949e4a4fd0a869a6a60a1d050f5046a82320a1c8702dcf889b,0xb024c0e445b222e9116488bd0a84c9f11b788ddc46ce237a1509b3460e445b222e9116488bd0a84c546d3a769f010d8087404320219728da74ed3e021b010e808640432e48b1f117788bdc45f582eac17388be95959302645e652fc88b6445d222c911755d0a84c9c4a36251a582fc2e1b098594b306b0ad,0x32604561c561fc146e0a3b0519828e0d87a1509939587e14370a1d850ea917594b30a1d04825cd1809516ca8bf0b86c26184b29a60f0b86c261617c44de22771133889e514d28a7b453b0b739116c88ba4459222f82c14d7292d94974a4b2525e524d2926d68b6a2d31ca4f6527d293c949fcde0b069a92c,0x8a7616e7222d9117488b2445f058292e525b292e94964a4bca49a524cad16d45a43949eca4fa5279293d9bc160d35359604d81e0a37051d828cc14706c3d0a84c9294bf0a1b850ec287548b30a1c958c83412e68c1e0a37051d828cc14706c3d0a84c5894be021b010e8087238b44a59010e45468ad32097,0x50ea916614396b1906825cd183c346e1a3b0d19868e0d87a15098b1297c0436021d010d1297238b2021c9a8d35a6412e64c09ac39ac3f868dc34761a330d1c1b0f42a13272b0fc286e143b0a1d652ea9166143a0904b9a3012a2d9517e170d84c3096534c1e170d84c2c2f889bc44ee2267113ca29a514f6,0x496a6b0ad58572c2bf0b86c261667052d8297414bd415aa0ac829761c4b718c86b439496ca4ba5259292f92c9a4b4b5816ac0b9605f85c36130b338296c14ba0a5ea0ad5056414bb0e25b8d647292d94974a4b2525f2593a56931a1960785c36130b0bc346e1a3b0d19868e0d87a1509925297e14370a1d8,0xc3ca0dd2b4ee25c9321ac8f0b86c2616626b4f8086c043a021d252c80875ad34a1dcc4b936422b4f8086c043a021d252c80874ad34a0dcc4b9264319192c34961f034d81a740d3e761b3b0c81a6d13264b0d2587c0d36069d034f9d86cec32069b470a6459816c8f0b86c261617292d94974a4b2525f2593,0xf0b86c2616662b0d1587e0a37051d828cc1470ec3d0a84c9264785c36130b3135a7c0c36061d030eb29640c3ca1dd6b4ee25c9b2115a7c0c36061d030eb29640] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 19 r0 [0x6533b92551349140f38d30b289207185103081003d42451349140f38d30b289207185103081002d02451349140f38d30b289207185103081001ce2468543f178ec4f5349140f38d30b289207185103081000ce3c1a5138140f051489c0a07828a22b8743e572e964252f8bc762b13d66533b95c92b229121,0x185d65544d24503ce34c2ca2481c61440c20401f61759551349140f38d30b289207185103081006d338705834120f85c3a1395d65544d24503ce34c2ca2481c61440c20401748e1a150fc5e3b15559551349140f38d30b289207185103081004ce5468543f178ec555a954e] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 14 e0 x0) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_0
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_1
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_2
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_3
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_4
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_5
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_6
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k0_7
def e1 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,12)]
def x1 : List (Nat × Nat) := [(4,8),(4,9),(5,8),(5,9),(10,11),(12,13),(14,15),(16,17)]
def r1 : AtlasEntry := (18, e1, x1)
def p1_0 : AtlasEntry := (22, e1 ++ [(10,18),(11,19),(12,20),(13,21),(11,13)], x1)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_0 : verifyLeaf 28 21 p1_0 [0x34e81a7f0d35761cdccd15aec36069d034fe1a6aec39b99a0981a740d3f869abb0e6e6682e2d3b870a85493d21e2637131d898cc4c72c13b0cc5529cd761b014e80a7f0539b99abb0d14c053a029fc14e6e66aec3456bb0d80a74053f829cdccd5d86826029d014fe0a737335761a0b8b4ee1c2a1524e48,0x9818740c3f861abb4e6e4672e2c3b85251487098d84c742632131c904ec33154a735da6c043a021fc10e6e46aed33d3010e8087f0439b91abb4cf5aed36021d010fe087372357699c980874043f821cdc8d5da672e2c3b85250487898dc4c762633131db04ec2a998a735d86c0d3a069fc34d5d873733453,0x90734839ec1cd60e6a4c2e2ab0f0d1b868f4346a1a358a86a2baca69a534f69a6b4d370d256594d74a6bed35d69aee554d853590d34869ec34d61a799554d20e1497098d84c742632131d904ec2a998a735da6c0c3a061fc30d5da737233d3030e8187f0c35769cdc8cf5aed36061d030fe186aed39b919c,0xa5529ac863a431f618eb0c7e2b05454583852590d34869ec34d61a75128f4732acf0d1b868f4346a1a3d8ac6a2bc6bd1dda8f20e69073d839ac1cfd2a4c2e34a8ca69a534f69a6b4d334b8692b2b8919c48fe247a8a3ccd19d2e2467123f891ea28f33467481c3c346e1a3d0d1a868ea2bab7d1b5e8fde17,0xca69a534f69a6b4d364b8713d15d660cd3067b8335c19ea553614d6404d2027b0135809c4582a2aac285e642f39b99cddcd5c86857328a1285c642e39b91cdd8d5ca685633950b8c85c737239bb1ab94d0ac67ca17190b8e6e4737635729a158ce5038660cd3067b8335c19cc752a94d260cf7066b83398e,0x983946a385566060fc036e01bd00da806ee3a94d559199834cc1ee60d73079140b2b218690c3d861ac30f8289615d6194d34a69ed34d69a7d1596431d218fb0c75863d15a24554ab3b406da03c861a430f6186b0c36a515198334c19ee0cd706699d4aa6c29a6181fc18de0c7b0635831b8662c930b33098,0x4d29a7b4d35a69f456594d34a69ed34d69a7c5e8af3218690c3d861ac30f838d44b13d23f99874cc3ee61d730f9542b534c0dae3218690c3d861ac30f838544b13218e90c7d863ac31f8b8146b536c0d2e0d297f1b378d9ec6cd636771b0a728b8ccc1a660f7306b983c8a0594f0272c85fcc1de60fb3075,0x3328a12670ebb1b5d8eaec65763e243d721f8b0e7489c3aec6d763abb195d8f890f5c87e2c39d2070ca69a534f69a6b4d3e8aebe3c6f1e3d8f1ac78dc36130f85b998f34c79ee3cd71e7994cd853555c6534d29a7b4d35a69f457590334819ec0cd6067d1a8945a2acca69a534f69a6b4d3eaf457545c653,0x75d8daec757632bb19d3aec6d763abb195d8faa74a1c1aee757732bb9b014e80a711] = true := by decide +kernel
def p1_1 : AtlasEntry := (24, e1 ++ [(10,18),(11,19),(12,20),(13,21),(11,22),(13,23),(18,14)], x1 ++ [(11,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_1 : verifyLeaf 28 10 p1_1 [0x3e229a9dce80a6c453ac79d890da284c5a1e250d16879d83b241d8e0f82c16569d0d4e879da3b251e0502c2d3b1a9d8fe256f12bc4a24f56480a6cc9267a373e229a8dce80a6c453a479c890da284c5a1d920d16878d8344a1c8e0f82c16568d0ec946a343c6d1e0502c2d1b1a8d8fe256f12bc4a24f5348,0xe221b828ec146c443d0a8594314398a1f30ef13c6cc3b44f1e0a8d0547526341a1a930c8f051f110dc14760a36221e8542cae029f114d80a740536229c8504d253c90df890f8a66e243b121b14cea4a7413e7828f8886e0a3b051b110f42cae029f114d80a740536229a09c80f0b870a85490aecc9267a77,0x2482624139609e8b0d4587c4836241d86629cd4d1d494d5347a6d3cc4da626e62313e3931e0a3] = true := by decide +kernel
def p1_2 : AtlasEntry := (24, e1 ++ [(10,18),(11,19),(12,20),(13,21),(11,22),(13,23),(18,15)], x1 ++ [(11,13),(18,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_2 : verifyLeaf 28 10 p1_2 [0x3e269a9dce81a6c4d3b121d63cca284c5a1e250d16879d83b241d8e0f82c16569d0d4e879da3b251e0502c2d3b1a9d8fe256f12bc4a24e56480a6cc9267a373e269a8dce81a6c4d39121d23cca284c5a1d920d16878d8344a1c8e0f82c16568d0ec946a343c6d1e0502c2d1b1a8d8fe256f12bc4a24e5348,0x3731189d1e98f0d1f130dc34761a36261e8542caf099b84cec267192318cc712893a6191e1a3e261b868ec346c4c3d0a8595c0d3e269b034e81a6c4d3b0a0a95c79213f0d1f130dc34761a36261e8542d4e269b034e81a6c4d34945d8515c0d3e269b034e81a6c4d3b0a09c80f0b870a85490aecc9267a77,0x92098904ed827a6c35361f120d89076198a735347525354d1e9b4f31] = true := by decide +kernel
def p1_3 : AtlasEntry := (24, e1 ++ [(10,18),(11,19),(12,20),(13,21),(11,22),(13,23),(18,16)], x1 ++ [(11,13),(18,14),(18,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_3 : verifyLeaf 28 10 p1_3 [0x3e221a9d8e8086c443ac71d894d8274c581e240d16079dc3b261d8f0f02816569d8d4ec79d83b241e8542c2d3b9a9dcf6256b12bc4a25156480a68c9247a363e221a8d8e8086c443a471c894d8274c581d930d16078dc34481c8f0f02816568d8ec906a363c6c1e8542c2d1b9a8dcf6256b12bc4a2515348,0xc8263c107c4637041d820d88c78140b2842872143e41de258d90768963a971b0d0f4546a2a3526191e083e231b820ec106c463c0a0595c043e221b010e8086c443989c9a4a7c043e221b010e8086c443c855cc4f9e083e231b820ec106c463c0b2b8087c4436021d010d88867281c3c2e1490ae8c9247a76,0x4b04c58272413d121a890f09068483b0cc539a9b3a921aa6cf4d87b89b5c4dc84428] = true := by decide +kernel
def p1_4 : AtlasEntry := (24, e1 ++ [(10,18),(11,19),(12,20),(13,21),(11,22),(13,23),(18,17)], x1 ++ [(11,13),(18,14),(18,15),(18,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_4 : verifyLeaf 28 10 p1_4 [0x3e261a9d8e8186c4c3b129d638c8274c581e240d16079dc3b261d8f0f02816569d8d4ec79d83b241e8542c2d3b9a9dcf6256b12bc4a25056480a68c9247a363e261a8d8e8186c4c39129d238c8274c581d930d16078dc34481c8f0f02816568d8ec906a363c6c1e8542c2d1b9a8dcf6256b12bc4a2505348,0xc3dc4dc8442848a63c307c4e370c1d860d89c78140b2bc246e123b091c64cc4321c4a25098647860f89c6e183b0c1b138f0281657030f8986c0c3a061b130ee272a561e4c4fc307c4e370c1d860d89c78140b538986c0c3a061b130d2417713d7030f8986c0c3a061b130ee27281c3c2e1490ae8c9247a76,0x258262c13b209e990d4c8784834241d86629cd4d9d490d5367a6] = true := by decide +kernel
def p1_5 : AtlasEntry := (24, e1 ++ [(10,18),(11,19),(12,20),(13,21),(11,22),(13,23),(18,19)], x1 ++ [(11,13),(18,14),(18,15),(18,16),(18,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_5 : verifyLeaf 28 15 p1_5 [0x253d1b1f14cd46c74043a8919ca09826259712f914736136451d228f9626cb135825b1152672243d1b9f158d46e740d3a899a0a44a7a36351b1e622d3117a9393d304c4b6e25f228e2c26c8a3a451f2c4d9627b04b622a4ce4487a373e291a8dce80a75133414894f46c6a363cc45a622f527a7263c2e149,0xb3a029dc4cd09aba355d1ebb4f3116988b3d6c48f5746aba3d769e425d212e7272c2c986e259712f994732136651d328d20978b134589b1244a7a363e2b9a8d8e818751233d4894f46c7c57351b1d030ea246728a61b8965c4be651c484d99474ca3c825e2c4d1626c49129e8d8f8a66a363a021d448cf52,0x3d5d1aae8e8187a253b8919cb5746aba3a061e894ee246728ac36247aba355d1d010ee247a2533e6c48f5746aba3a021dc48f44a672d5d1aae8e80877123d1299ca0b0d959acacf6267abb355d9d034f448684d891eae8d5747aed3cc45a622ce5aba355d1ebb4f3116988b393d60b2b3e899ec4cf5766ab,0x583a150d25b9904b4825ec12d6097cd66eb55b49616426d2137b09b584df85c361592426f6136b09bf0b86c2b2c26344872243d1a1a8d0f5d878140b5344a7b123d5d1aae8f5da672d121c890f4686a343d761e0502d4d129ec48f5746aba3d7699ca070f0b86c2b2d891eae8d574740c3d129dc48cf9b12,0xea3c1556414d20a7b0535829b46a3a5e0af1d307940bcc29a614f70a6b853b0ad28b8c825a412f6096b04ba894692c2c829a414f60a6b053a8e9782aabaa1c1a7c603c821a410f6086b043c8b4682d458c1e614d30a7b8535c29f85c361597c28de147b0a35851ea542caa2a3c2e1b0a693127b8935c49f0,0x190534829ec14d60a751e0af32816940bcc29a614f70a6b853f0d856945c6414d20a7b0535829d4782aac829a414f60a6b053a8f0732bcc2a320a69053d829ac14] = true := by decide +kernel
def p1_6 : AtlasEntry := (25, e1 ++ [(10,18),(11,19),(12,20),(13,21),(11,22),(13,23),(18,24),(18,22)], x1 ++ [(11,13),(18,14),(18,15),(18,16),(18,17),(18,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_6 : verifyLeaf 28 14 p1_6 [0x8919eac4a7a76353b1d010d8a6771233941604c4b2e25f238d91c748e39b09f3c4d9e26b04b622e4cec487a77353b9d034d8ac77133415894f4ec6a763cc45a622f52727ac09896dc4be471b238e91c71613e789b3c4f6096c45c99d890f4ee6a773a029b148ee26682b129e9d8d4ec7988b4c45ea4f4e58,0xea6cd53674053a899a135346a9a3d369e622d31167ac891ea68d5347a6d3c84ba425ce4e4c4d60dc4b2e25f338d99c74ce39909a412f1e268f13625894f4ec6a763a061b15cee2467ab129e9d8d4ec740c362b9dc48ce51583712cb897cce36671d338e2427904bc789a3c4d896253d3b1a9d8e8086c533b,0x19f32247a9a354d1d030fc4a75123396a68d534740c3f129d448ce514c6448f5346a9a3a021d448fc4a67cc891ea68d53474043a891f894ce5a9a354d1d010ea247e253394131b6b35b59e44cf5366a9b3a069f890d099123d4d1aa68f4da7988b4c459cb5346a9a3d369e622d3116727a616d67f133c899,0x6b893a090742a1a4b732096904bd825ac12e9a4dd6ab692c2c84da426f6136b09bf0b86c29a484dec26d6137e170d85358587890ec487a74353a1e9b0f02816a7894f2247a9a354d1e9b4ce5e243b121e9d0d4e87a6c3c0a05a9e253c891ea68d5347a6d33940e1e170d85359123d4d1aa68e8187e253a89,0xd35869f4582aac869a434f61a6b0d328f454ac15e1a60f281798534c29ee14d70a7614e5171904b4825ec12d60975128d258590d34869ec34d61a7d152b05557541834d8c0790434821ec10d6086d1a0a45a8f183cc29a614f70a6b853f0b86c29af851bc28f6146b0a3d4a8595454785c361592624f712,0x321a690d3d869ac34fa2c15e6502d281798534c29ee14d70a7e1b0a728b8c869a434f61a6b0d3e8b055590d34869ec34d61a7d1ccb05798546434d21a7b] = true := by decide +kernel
def p1_7 : AtlasEntry := (25, e1 ++ [(10,18),(11,19),(12,20),(13,21),(11,22),(13,23),(18,24)], x1 ++ [(11,13),(18,14),(18,15),(18,16),(18,17),(18,19),(18,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k1_7 : verifyLeaf 28 16 p1_7 [0x34d83be171b0b8f905789636415e068d0347b43b5a1da92a247a5a39929a968f2da7988b4c459eb2986c0df0b8d85c7c82bc4b1b20af034681a3da0dad06d495123d2d1c494d4b4796d3cc45a622cf584c6608d3047c0536029d014e2267624390a313047c0536029d014e2267624390a0ac987263c2e149,0x5a3cb69e622d311672c26330c69863e069b034e81a762438899d85189863e069b034e81a762438899d850564c3d3198234c11f014d80a740538899c850998b34c59f050d828741439891906827cb20330469823e029b014e80a7113390a0a8f37921b490df890f1336e243b121d238cf8e40785c361c2a15,0xa1cc48c83413a590198634c31f034d81a740d38899d8505479bc90da486fc487899b7121d890e91c6747a03c2e1b0e150a9a2c1df1b8d8dc7c82bc5b1b20af034681a3da1dad0ed495123d2d1cc94d4b4796d3cc45a622ce594c1606f8dc6c6e3e415e2d8d905781a340d1ed06d6836a4a891e968e24a6a,0x346a4cc19d448f4b47325352d1d010e224672ca608347c2636131f30af13c6cc2bca0da506f4346a1a3525448d3067a5a38929a968e8087112339613198334c19f010d808740438891d894e627c4c19f010d808740438891d894e6272b262098cc31a618f81a6c0d3a069c44cec284cc59a62cf8286c143a,0xd818740c3b129c448ee27c4c39f030d818740c3b129c448ee272b262298cc19a60cf8086c043a021c448e62744c19f010d808740438891a626e627cb1c330669833e021b010e80871123989cb30669833e021e262d808740438891cc4f9038785c3614d1068f84c6c263e615e278d9857943b4a1de868d4,0xe061b030e81871123b89cb30e69873e061e262d818740c38891dc4f9138785c3614d1068f8cc6c663e615e2f8d9857943b4a1de868d4346a4cc39d448f4b47325352d1d030e224672ca608347c6636331f30af17c6cc2bca0da506f4346a1a3525448d30e7a5a38929a968e8187112339613198734c39f03,0xf113d889ac44f42a1a4b533116988bdc45ae22e9ac2f351dda8f20669033d819ac0ce62a4f029b814f40a6a05352d357576079a8eed4790134809ec04d602711527814dc0a7a0535029e969aaaab032b0c262c98cc39a61cf8186c0c3a061c448ee2744c39f030d818740c3cc4dc448ee27cb1c330e69873,0x27814dc0a7a0535029a969ababb03cd4776a3c809a404f6026b01388a93c0a6e053d029a814f4b4d55558185865318933a899d890f4b66a5b3cbb9945098923a891d894f4b46a5a3cbb19cb12475123b129e968d4b4797633e6248ea2476253d2d1a968f2ec67281c32136909bd84dac26fc2e1b0acbe226,0x92c9a4b4aad0f0b86c29acc99d890ea267a5b352d9e5dcca284cc91d894ea247a5a352d1e5d8ce59923b129d448f4b46a5a3cbb19f332476253a891e968d4b4797633940e1909b484dec26d6137e170d8565f1137889ec44d6227a150d25a9988b4c45ee22d71174d6179a8eed4790334819ec0cd6067315,0x8bd845ac22fc2e1b0acbc2e1b0a6b098c825a412f6096b04be4b2692d45891f0f8d87c7b1238c51da38f3746745891f0f8d87c7b1238c51da38f37467481c2ed0c825a412f6096b04be4b2692d2d891f078d83c728e38451ac48f174674d891f078d83c728e38451ac48f17467481c32096904bd825ac12f,0xac84da426f6136b09bf0b86c2b44c91a248ee2475123d2d1a968f2da6744c91a248ee2475123d2d1a968f2da67481c30b0c84da426f6136b09bf0b86c2b2ca63c2e1b0a6b2116908bd845ac22fc2e1b0ad1124799238891dc48f4346a1a3c3699d1124799238891dc48f4346a1a3c3699d2070cac3211690,0x2d1297c2636131f31ad98d7a3a351d1f0548a963ebb1b5d8f2ec697639891d04e905041619b4b4da5f1b8d8dc7c86b6435e0e8d0747c15266c1d360fc6c76363fc35de1af988b4c459d1ca07ac316968b4be171b0b8f90d6c86bc1d1a0e8f82a454b1f5d8daec797634bb1e622d31167c7281cb0f0b86c29,0xf0b86c2b4f0b86c2b4c2c33296994be331b198f98d6cc6bd1d1a8e8f82a44971e810d4087e4437221a638dc08731233a4141158625] = true := by decide +kernel
def a1 : List AtlasEntry := [p1_0,p1_1,p1_2,p1_3,p1_4,p1_5,p1_6,p1_7]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv1 : verifyCoverRoot a1 15 r1 [0x81e71a61651240e30a206102007a090bacaa89a48a079c69859449038c288184080167a42eb2aa2692281e71a61651240e30a2061020039c90e8b46a3f178ec5626a60d07c2e1d0a84b5551349140f38d30b289207185103081000cd2c346a3f178ec5626a68d47e2f1d8ac4c5e170e85425af0b8742a129,0x61759551349140f38d30b289207185103081007d85d65544d24503ce34c2ca2481c61440c20401b5921e170a4aeb2aa2692281e71a61651240e30a20610200ba690bacaa89a48a079c69859449038c288184080268a42eb2aa26922] = true := by decide +kernel
theorem ref1 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 18 e1 x1) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv1
  simp only [a1, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_0
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_1
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_2
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_3
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_4
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_5
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_6
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k1_7
def e2 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17)]
def x2 : List (Nat × Nat) := [(4,8),(4,9),(5,8),(5,9),(10,11),(10,12),(10,13),(11,12),(11,13),(12,13),(14,15),(14,16),(14,17),(15,16),(15,17),(16,17)]
def r2 : AtlasEntry := (18, e2, x2)
def p2_0 : AtlasEntry := (26, e2 ++ [(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(13,24),(13,25),(18,14)], x2)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_0 : verifyLeaf 28 11 p2_0 [0x532029a0a0a0a26380a6c053a0299014d19c0c36061d030c8187320ba09058274a22380a6c053a0299014d05c14360a1d050c8287520b609068274e029b014e80a64053455501c0536029d014c80a682e021b010e808640438905b0682413a7014d80a740532029a2b80a6c053a0299014d054403d31348,0x51d828cc147658393b1a85a5c0536029d014c80a682e021b010e808640438905d04f9c0536029d014c80a68282a2a98f051b828ec14660a3b2c1c8d8d42d4f121b890ec4866243a4a38c4e94687828dc14760a33051d960e46c6a1697014d80a740532029a0b8086c043a0219010e2417413e7014d80a74,0x1b850ec2866143ec1bb60dc8274d20380a6c053a0299014d05c0436021d010c8087128fa0904e98b47e029b014e80a64053415501c0436021d010c8087128fa0904e98b47e029b014e80a64053415101e170d84c3cd66a6bc146e0a3b0519828ecb07276350b53c486e243b1219890e928e313a55a1e0a37,0x8674ab43c146e0a3b0519828ebb076ee350b4b80a6c053a0299014d05c0436021d010c808759ab3e7010d8087404320219ca0a8aa83c146e0a3b0519828e8b076d83d0b5380a6c053a0299014d055b63e021b010e80864043c4904f9c0536029d014c80a74b47414d00e505121c0536029d014c80a684f0a,0x4904f9c0536029d014c80a74b47414d00e545521c0536029d014c80a684f0a1b850ec286614394a3904e9a407014d80a740532029a0b1c17c0436021d010c808758ab209f2a80b625f010d808740432021e24827c9a03c2e1b09879acd88a8bc146e0a3b0519828ebb076ee350b53a5a7e2437121d890cc4,0x9879acd88aabc146e0a3b0519828e9b0766e350b53a5a7e2437121d890cc48674a343c146e0a3b0519828e9b0766e350b4b80a6c053a0299014d05c0436021d010c808759ab3e7010d8087404320219ca0a0a2a3c146e0a3b0519828e8b077d83d0b5380a6c053a0299014d055f63e021b010e808640434,0x9c8505c0536029d014c80a7160b90a3380a6c053a0299014e4282a20380a6c053a0299014e438944a32680f0b86c261c2a1525c0536029d014c80a684f0a1b850ec286614394a3904e9a407014d80a740532029a0b1c17c0436021d010c808758ab209f2880f625f010d808740432021a24827c9a03c2e1b,0x380a6c053a0299014e4284e029b014e80a640538b0dc85195407014d80a74053202] = true := by decide +kernel
def p2_1 : AtlasEntry := (26, e2 ++ [(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(13,24),(13,25),(18,15)], x2 ++ [(18,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_1 : verifyLeaf 28 11 p2_1 [0xd32069a0a0a0a26380a6c053a0299014d19c0c36061d030c8187320ba09058274a22380a6c053a0299014d05c14360a1d050c8287520b609068274e029b014e80a64053455501c0536029d014c80a682e021b010e808640438905b0682413a7014d80a740532029a2b80a6c053a0299014d054403931348,0xd1b868ec34661a3b2c1c9d8f42d2e069b034e81a640d3417010d808740432021c482e8274e069b034e81a640d341415154c7868dc34761a330d1d960e46c7a16a3890ec4866243a7058c4e94687868dc34761a330d1d960e46c7a1697034d81a740d32069a0b8086c043a0219010e2417413a7034d81a74,0x740d32069a11c287614330a19068389449d3480e069b034e81a640d3417010d808740432021c482e82413a66d1f81a6c0d3a0699034d055407010d808740432021c482e82413a66d1f81a6c0d3a0699034d05440785c36130f359a9af0d1b868ec34661a3b2c1c9d8f42d47121d890cc4874e0b189d2ad0f,0x890ec4866243ac759d2ad0f0d1b868ec34661a3aec1dbb8f42d2e069b034e81a640d3417010d808740432021d66ace9c0436021d010c80867a82a2aa0f0d1b868ec34661a3a2c1db60d42d4e069b034e81a640d34156d8f8086c043a0219010f12413a7034d81a740d32069d6d1d053403d414487034d81a,0x8740432021a248274e069b034e81a640d3ada3a0a6807aa2a90e069b034e81a640d3423850ec28661439705d71ac83413a6901c0d36069d034c81a682c705f010d808740432021d62ac8274aa02d897c0436021d010c808789209d2680f0b86c261e6b3622a2f0d1b868ec34661a3aec1dbb8f42d4f121b,0x13a4d01e170d84c3cd66c4555e1a370d1d868cc3474d83b371e85a9e2437121d890cc48758eb3a51a1e1a370d1d868cc3474d83b371e85a5c0d36069d034c81a682e021b010e80864043acd59d38086c043a0219010cf50505151e1a370d1d868cc3474583bec1a85a9c0d36069d034c81a682afb1f010d8,0x1a740d32069d8505c0d36069d034c81a7360bb0a3381a6c0d3a0699034ec282a20381a6c0d3a0699034ec38944a32680f0b86c261c2a1525c0d36069d034c81a68470a1d850cc2872e0bae359068274d20381a6c0d3a0699034d058e0be021b010e80864043ac55904e94407b12f8086c043a0219010d124,0x381a6c0d3a0699034ec284e069b034e81a640d39b0dd85195407034d8] = true := by decide +kernel
def p2_2 : AtlasEntry := (26, e2 ++ [(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(13,24),(13,25),(18,16)], x2 ++ [(18,14),(18,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_2 : verifyLeaf 28 11 p2_2 [0xe7010d8087404320219c9ca0a2638086c043a0219010cf9c0436021d010c80867ca1e38086c043a0219010ce5c15360a9d054c82a7560b68946a284e021b010e808640433d54e1c0436021d010c808672e029b014e80a640538b05b46a251427010d8087404320219eb8086c043a0219010ce54384531348,0x10db3d67cab43c106e083b0419820ecb47274340b4b8086c043a0219010ce5c0436021d010c8086d8ab3e7010d8087404320219c9ca8aa63c106e083b0419820ecb47234340b538086c043a0219010fb3d67ca343c106e083b0419820ecb47234340b4b8086c043a0219010ce5c0436021d010c8087d8ab3,0xce533841414487010d8087404320219d1808740432021f626db1367cd1c38086c043a0219010ce5920be021b010e808640433e6251f8086c043a0219010ce55386482f8086c043a0219010cf98947e021b010e808640433950e1e170d84c38d46a6bc106e083b0419820ecb47274340b538086c043a02190,0x3aed1dbb0d02d4e969f010d808740432021c4a3ce95687820dc10760833041d768edd8681697010d8087404320219cb8086c043a0219010e2417413e7014d80a740532029a09ca8aa83c106e083b0419820e8b476da3c0b538086c043a0219010ce5c0436021d010c8087520b3e7010d808740432021d251,0xa7010d8087404320219cb8086c043a0219010ea4167ce021b010e80864043a4a39ca67082a2a90e021b010e808640433a3010e80864043ee6dc706cf9a387010d8087404320219cb2417c0436021d010c8087120b3e54e1920be021b010e80864043a7059f2670f0b86c26188e351aa2f041b820ec106608,0x2417c0436021d010c80874e0b3e4ce1e170d84c311c6a3555e0837041d820cc1074da3b361a05a9d2d3e021b010e8086404389479d28d0f041b820ec1066083a6d1d9b0d02d2e021b010e80864043397010d808740432021c482e827ce029b014e80a640534139414547820dc10760833041d168efb47816,0x38086c043a0219010e2437313e54e1c0436021d010c808731397010d808740432021c482e627ce021b010e80864043989ca870e021b010e8086404398e25127c99c3c2e1b098525c0436021d010c8086746021d010c8086dcdb8e0d9f3470e021b010e80864043396482f8086c043a0219010e24167ca1c3,0xe021b010e80864043989d] = true := by decide +kernel
def p2_3 : AtlasEntry := (26, e2 ++ [(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(13,24),(13,25),(18,17)], x2 ++ [(18,14),(18,15),(18,16)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_3 : verifyLeaf 28 11 p2_3 [0xe7030d818740c320619c9ca0a2638086c043a0219010cf9c0436021d010c80867ca1e38086c043a0219010ce5c15360a9d054c82a7560b68946a284e021b010e808640433d54e1c0436021d010c808672e029b014e80a640538b05b46a251427010d8087404320219eb8086c043a0219010ce54384131348,0x30db3d67cab43c306e183b0c19860ecb472743c0b4b8186c0c3a0619030ce5c0c36061d030c8186d8ab3e7030d818740c320619c9ca8aa63c306e183b0c19860ecb472343c0b538186c0c3a0619030fb3d67ca343c306e183b0c19860ecb472343c0b4b8186c0c3a0619030ce5c0c36061d030c8187d8ab3,0xce533845414487030d818740c320619d1818740c32061f626db1367cd1c38186c0c3a0619030ce5b20be061b030e818640c33e6651f8186c0c3a0619030ce55386c82f8186c0c3a0619030cf99947e061b030e818640c33950e1e170d84c38d46a6bc306e183b0c19860ecb472743c0b538186c0c3a06190,0x3aed1dbb0f02d4e969f030d818740c32061cca3ce95687860dc307618330c1d768edd8781697030d818740c320619cb8186c0c3a0619030e6417c13e7014d80a740532029a29ca8aa83c306e183b0c19860e8b476da340b538186c0c3a0619030ce5c0c36061d030c8187720b3e7030d818740c32061d651,0xa7030d818740c320619cb8186c0c3a0619030ee4167ce061b030e818640c3aca39ca6708aa2a90e061b030e818640c33a3030e818640c3ee6dcf06cf9a387030d818740c320619cb6417c0c36061d030c8187320b3e54e1b20be061b030e818640c3af059f2670f0b86c26188e351aa2f0c1b860ec306618,0x6417c0c36061d030c81875e0b3e4ce1e170d84c311c6a3555e18370c1d860cc3074da3b361e05a9d2d3e061b030e818640c399479d28d0f0c1b860ec3066183a6d1d9b0f02d2e061b030e818640c3397030d818740c32061cc82f827ce029b014e80a640534539414547860dc307618330c1d168efb46816,0x38186c0c3a0619030e6437713e54e1c0c36061d030c818771397030d818740c32061cc82ee27ce061b030e818640c3b89ca870e061b030e818640c3b8e25127c99c3c2e1b098525c0c36061d030c8186746061d030c8186dcdb9e0d9f3470e061b030e818640c3396c82f8186c0c3a0619030e64167ca1c3,0xe061b030e818640c3b89d] = true := by decide +kernel
def p2_4 : AtlasEntry := (26, e2 ++ [(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(13,24),(13,25),(18,19),(18,20)], x2 ++ [(18,14),(18,15),(18,16),(18,17)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_4 : verifyLeaf 28 20 p2_4 [0x6363d0b4b81a6c0d3a0699034d05c0436021d010c8087120ba09d381a6c0d3a0699034d050503d31e0a37051d828cc1475583b1b1a85a9e2437121d890cc4874947189d28d0f051b828ec14660a3aac1d8d8d42d2e029b014e80a64053417010d808740432021c482e827ce029b014e80a64053414140e4c,0x9ca08a63c106e083b0419820eab47634340b538086c043a0219010fb3d67ca343c106e083b0419820eab47634340b4b8086c043a0219010ce5c0436021d010c8087d9ab3e7010d8087404320219c9ca08263c346e1a3b0d19868eab076363d0b51c48762433121d382c6274a343c346e1a3b0d19868eab07,0x52e8296414b20ea4e9c0d36069d034c81a6827a838296c14ba0a59052c83a93e7014d80a740532029a09ca0aa63c306e183b0c19860eab476343c0b538186c0c3a0619030fb3d67ca343c306e183b0c19860eab476343c0b4b8186c0c3a0619030ce5c0c36061d030c8187d9ab3e7030d818740c320619c,0x9e25127cb1c3c2e1b098555a2d3e061b030e818640c33a4551a2d3e021b010e808640433a4151a2d3e0a5b052e8296414b3a3d51a2d3e0a5b052e8296414b3e3951e170d84c2a2e0a5b052e8296414b28ea509c0c36061d030c8186728a838296c14ba0a59052ca3a9467010d8087404320219ca0a0e0a5b,0x9010cf95384141e1a370d1d868cc3475583b571e85b9c0d36069d034c81a682d625f010d808740432021904e95403d41e0a37051d828cc1475583b571a85b9c0536029d014c80a682d625f010d808740432021904f95403941e170d84c29ad569e8b4ce9aad3d1699d3070d569e8b4f12893e5ce1aad3d16,0x40c33a4551aed3e021b010e808640433a4151aed3e0a5b052e8296414b3a3d51aed3e0a5b052e8296414b3e39515507860dc307618330c1d568ed587816e7030d818740c320619cbbc17c0c36061d030c81867ca9c22a0f041b820ec1066083aad1dab0d02dce021b010e80864043397382f8086c043a021,0x785c36130ab31b0fe170d84c2ac8aa31b0fe170d84c2ac82a31b4fe170d84c38542ab1ea8c6d3f85c36130e150aac72a3c2e1b098545aad3d7699d355a7aed33a60e1aad3d769e25127cb9c355a7aed3c4a24f9638497c2e1b098555aed3e061b030e8186] = true := by decide +kernel
def p2_5 : AtlasEntry := (26, e2 ++ [(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(13,24),(13,25),(18,19),(18,21)], x2 ++ [(18,14),(18,15),(18,16),(18,17),(18,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_5 : verifyLeaf 28 20 p2_5 [0x6763d0b4b81a6c0d3a0699034d05c0436021d010c8087120ba09d381a6c0d3a0699034d050543d31e0a37051d828cc1475583b3b1a85a9e2437121d890cc4874947189d2ad0f051b828ec14660a3aac1d9d8d42d2e029b014e80a64053417010d808740432021c482e827ce029b014e80a64053414150e4c,0x9ca88a63c106e083b0419820eab47674340b538086c043a0219010db3d67cab43c106e083b0419820eab47674340b4b8086c043a0219010ce5c0436021d010c8086d9ab3e7010d8087404320219c9ca88263c346e1a3b0d19868eab076763d0b51c48762433121d382c6274ab43c346e1a3b0d19868eab07,0x52e8296414b20ea4e9c0d36069d034c81a6827a838296c14ba0a59052c83a93e7014d80a740532029a09ca0a263c306e183b0c19860eab476743c0b538186c0c3a0619030db3d67cab43c306e183b0c19860eab476743c0b4b8186c0c3a0619030ce5c0c36061d030c8186d9ab3e7030d818740c320619c,0x9e25127cb1c3c2e1b098555aad3e061b030e818640c33a4551aad3e021b010e808640433a4151aad3e0a5b052e8296414b3a3d51aad3e0a5b052e8296414b3e3951e170d84c2a2e0a5b052e8296414b28ea509c0c36061d030c8186728a838296c14ba0a59052ca3a9467010d8087404320219ca0a0e0a5b,0x9010cf94384151e1a370d1d868cc3475583b571e85b9c0d36069d034c81a682d625f010d808740432021904e94403d51e0a37051d828cc1475583b571a85b9c0536029d014c80a682d625f010d808740432021904f94403951e170d84c29ad169eab4ce9a2d3d5699d3070d169eab4f12893e5ce1a2d3d56,0x40c33a4541a6d3e021b010e808640433a4141a6d3e0a5b052e8296414b3a3d41a6d3e0a5b052e8296414b3e39414547860dc307618330c1d568ed587816e7030d818740c320619cbbc17c0c36061d030c81867ca1c22a8f041b820ec1066083aad1dab0d02dce021b010e80864043397382f8086c043a021,0x785c36130a933b0fe170d84c2a48a833b0fe170d84c2a482833b4fe170d84c38542a91ea0ced3f85c36130e150aa47283c2e1b098555aad3d3699d355a7a6d33a60e1aad3d369e25127cb9c355a7a6d3c4a24f9638497c2e1b098545a6d3e061b030e8186] = true := by decide +kernel
def p2_6 : AtlasEntry := (26, e2 ++ [(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(13,24),(13,25),(18,19)], x2 ++ [(18,14),(18,15),(18,16),(18,17),(18,20),(18,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_6 : verifyLeaf 28 21 p2_6 [0x438905d048274cda3f034d81a740d32069a0a8807a6380a6c053a0299014d09e14370a1d850cc287d8376c1b904e9a407014d80a740532029a0b8086c043a0219010e251f41209d3168fc0536029d014c80a682aa038086c043a0219010e251f41209d3168fc0536029d014c80a682a201c98f0b86c26149,0x2417c0436021d010c80867cc4a3f010d8087404320219caa70c905f010d8087404320219f3128fc0436021d010c808672a1c2098e069b034e81a640d3423850ec286614320d0712893a6901c0d36069d034c81a682e021b010e808640438905d048274cda3f034d81a740d32069a0aa80e021b010e808640,0x2898e061b030e818640c33a3030e818640c3eccdb666cf9a387030d818740c320619cb6417c0c36061d030c81867ccca3f030d818740c320619caa70d905f030d818740c320619f3328fc0c36061d030c818672a1c2298e021b010e808640433a3010e80864043eccdb666cf9a387010d8087404320219cb,0x37041d820cc10745a3b161a05b9c0436021d010c808672e705f010d8087404320219f2a708283c346e1a3b0d19868e8b0762e3d0b7381a6c0d3a0699034d052c4be021b010e80864043209d2a807a83c146e0a3b0519828e8b0762e350b7380a6c053a0299014d052c4be021b010e80864043209f2a80728,0xed3c4a24f973868b4f5da789449f2c70b2f85c36130aab5da7c0c36061d030c8186748aa35da7c0436021d010c80867482a35da7c14b60a5d052c8296747aa35da7c14b60a5d052c82967c72a2aa0f0c1b860ec3066183a2d1d8b0f02dce061b030e818640c3397782f8186c0c3a0619030cf95384541e08,0x64043209d28807aa3c146e0a3b0519828e8b0762e350b7380a6c053a0299014d052c4be021b010e80864043209f288072a2a98f0b86c261566361fc2e1b0985591546361fc2e1b0985590546369fc2e1b09870a85563d518da7f0b86c261c2a1558e54785c36130a8b45a7aed33a68b4f5da674c1c345a7a,0x2c82967c72828a8f0c1b860ec3066183a2d1d8b0f02dce061b030e818640c3397782f8186c0c3a0619030cf94384551e0837041d820cc10745a3b161a05b9c0436021d010c808672e705f010d8087404320219f287082a3c346e1a3b0d19868e8b0762e3d0b7381a6c0d3a0699034d052c4be021b010e808,0x985490506769fc2e1b09870a85523d419da7f0b86c261c2a1548e50785c36130aab45a7a6d33a68b4f4da674c1c345a7a6d3c4a24f973868b4f4da789449f2c70b2f85c36130a8b4da7c0c36061d030c8186748a834da7c0436021d010c80867482834da7c14b60a5d052c8296747a834da7c14b60a5d05,0xe8086404392d94e95384141c0d36069d034c81a6d1426382fc086e043b0219810c8274d2025897c0436021d010c8086413a5500f507014d80a740532029945098487f021b810ec0866043209d3480e021b010e8086404392d94e95403941e170d84c29af0b86c261526761fc2e1b0985491506761fc2e1b,0x3c2e1b098548944bda25ad12f13e170d84c2acd2824b65f0b86c261525541c0c36061d030c8186746061d030c81873c0bc49f3470e061b030e818640c392d94e95384541c0436021d010c8086746021d010c80871c0bc49f3470e021b01] = true := by decide +kernel
def p2_7 : AtlasEntry := (26, e2 ++ [(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(13,24),(13,25),(18,20)], x2 ++ [(18,14),(18,15),(18,16),(18,17),(18,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_7 : verifyLeaf 28 21 p2_7 [0xd3480e069b034e81a640d3414b12f8086c043a0219010c83893a55018e0be021b010e80864043ec55904e93403d41c0536029d014c80a684f0a1b850ec286614394a3904e9a407014d80a740532029a0a5897c0436021d010c808641c49f2a80c705f010d808740432021f62ac827c9a01ca0f0b86c26149,0xbe061b030e818640c3af059f2a70d905f030d818740c32061cc82cf93384541c0436021d010c8086746021d010c80871c1bae6d9f3470e021b010e80864043396482f8086c043a0219010e9c167ca9c32417c0436021d010c8087120b3e4ce10507034d81a740d32069a11c287614330a1f71ae5c1641a09,0x4151e1a370d1d868cc3475d83b0b1e85b9c0d36069d034c81a682c705f010d808740432021904e93403d51e0a37051d828cc1475d83b0b1a85b9c0536029d014c80a682c705f010d808740432021904f934039515507030d818740c320619d1818740c32061cf06eb9b67cd1c38186c0c3a0619030ce5b20,0x4ad3e021b010e808640433a41314ad3e0a5b052e8296414b3a3d314ad3e0a5b052e8296414b3e39313547860dc307618330c1d768ec287816e7030d818740c320619cbbc17c0c36061d030c81867c99c22a8f041b820ec1066083aed1d850d02dce021b010e80864043397382f8086c043a0219010cf9338,0x808740432021f622c827c9a01cd0d283c2e1b0985398587f0b86c2614e45318587f0b86c2614e413185a7f0b86c261c2a1538f4c6169fc2e1b09870a854e3931e170d84c2aae169d2b4ce9c2d3a5699d3070e169d2b4f12893e5ce1c2d3a569e25127cb1c3c2e1b0985354ad3e061b030e818640c33a4531,0xd830cc18672f061b830ec18660c3af059f26708b40b43744a3f0b86c261b4e4539e0437021d810cc08672f021b810ec0866043a7059f2670834094374da3f0b86c261c8da539e0d37069d834cc1a682e021b010e80864043ec45904e93403da04a1ba2d1f85c36130da7229cf029b814ec0a66053417010d,0xe4c34ac5a798a34c51e1c8f2e467cb169e628d31478723cb919cb2d0b169e628d31478323c9919f2c5a798a34c51e0c8f264672c343314698a3b169e148f2a467ccc51a628ec5a78523ca919caed0cc51a628ec5a78123c8919f3314698a3b169e048f224672b340b4374ca3f0b86c261c8da539e0c37061,0x81a640d3b0a13698ad69f02ad815740ab2055e24e954c3d31e170d84c38542a732d87c0536029d014c80a721426d315ad3e055b02ae815640abc49f2a987263c2e1b09854591f0b86c2614e3032e819640cbe4e250914c3032e819640cbe4e251904c3032e819640cbe4e24e8f4c3032e819640cbe4e24f8,0x785c36130a724be170d84c29caa63c2e1b09853996d3e061b030e818640c3b89d3698ad69f030d818740c32061dc4e954c4531e170d84c29ccb69f010d808740432021cc4e9b4c56b4f8086c043a0219010e6274aa62098f0b86c261c2a153996c3e069b034e] = true := by decide +kernel
def p2_8 : AtlasEntry := (26, e2 ++ [(10,18),(10,19),(11,20),(11,21),(12,22),(12,23),(13,24),(13,25)], x2 ++ [(18,14),(18,15),(18,16),(18,17),(18,19),(18,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k2_8 : verifyLeaf 28 22 p2_8 [0x381a6c0d3a0699034d042c4be021b010e8086404320e24e94402382f8086c043a0219010db156413a4d00f547014d80a740532029a13c286e143b0a19850e528e413a6901c0536029d014c80a6821625f010d808740432021907127ca2011c17c0436021d010c8086d8ab209f268072a2a90f0b86c26149,0x86c0c3a0619030ebc167ca1c36417c0c36061d030c8187320b3e4ce11547010d8087404320219d1808740432021c706eb9b67cd1c38086c043a0219010ce5920be021b010e80864043a7059f2870c905f010d808740432021c482cf93384151c0d36069d034c81a68470a1d850cc286dc6b97059068274d2,0x7868dc34761a330d1d360ed2c7a16e7034d81a740d32069a091c17c0436021d010c8086413a4d00f507828dc14760a33051d360ed2c6a16e7014d80a740532029a091c17c0436021d010c8086413e4d00e505151c0c36061d030c8186746061d030c81873c1bae6d9f3470e061b030e818640c3396c82f81,0xf8086c043a0219010ce904c52b4f8396c1cba0e59072ce8f4c52b4f8396c1cba0e59072cf8e4c4d41e18370c1d860cc3074da3b4a1e05b9c0c36061d030c818672ef05f030d818740c320619f26708a83c106e083b0419820e9b47694340b738086c043a0219010ce5ce0be021b010e808640433e4ce1050,0xd010c8086d88b209f268073434a8f0b86c2614e6961fc2e1b09853914c6961fc2e1b09853904c6969fc2e1b09870a854e3d31a5a7f0b86c261c2a1538e4c785c36130a8ba5a74ad33a74b4e95a674c1c3a5a74ad3c4a24f973874b4e95a789449f2c70f0b86c2614d52b4f8186c0c3a0619030ce914c52b4,0x330619cbc186e0c3b0619830ebc167c99c22d02d05d128fc2e1b0986f3b14e7810dc087604330219cbc086e043b0219810e9c167c99c20d02505d368fc2e1b098763794e7834dc1a760d33069a0b8086c043a0219010db116413a4d00f681282e8b47e170d84c379d8a73c0a6e053b0299814d05c0436021,0xd2b969e728d39468723cb919f2e5a79ca34e51a1c8f2e4672cb42e5a79ca34e51a0c8f26467cb969e728d39468323c9919cb0d0ce51a728ee5a68523ca919f339469ca3b969a148f2a4672bb4339469ca3b969a048f22467cce51a728ee5a68123c8919cacd02d05d328fc2e1b098763794e7830dc18760c,0x9034ec284da62b5a7c0ab6055d02ac8156893a5130f4c785c36130e150a9c4f61f014d80a740532029c8509b4c56b4f8156c0aba055902ad127ca261c98f0b86c261556c7c2e1b098538c04ba0259012e9289424530c04ba0259012e9289464130c04ba0259012e92893a3d30c04ba0259012e92893e3930,0xd014c80a684aa028987263c2e1b098525e170d84c29cd2f85c36130a72898f0b86c2614e27b4f8186c0c3a0619030ee274da62b5a7c0c36061d030c8187713a513114c785c36130a713da7c0436021d010c8087313a6d315ad3e021b010e80864043989d28988263c2e1b09870a854e27b0f81a6c0d3a069,0x810c8389449d3480cda3a6d1f81a6c0d3a0699034d095405130f4c785c36130e150a9ce029b014e80a6405390a12251fe0437021d810cc087d8176c0b904e9a4062d1d168fc0536029d014c80a684a202a98e029b014e80a6405390a12251fe0437021d810cc087d8176c0b904e9a4062d1d168fc0536029,0x3a0219010ce94385531c0436021d010c8087313a7010d808740432021cc4e9a386251d128fc0436021d010c808674a9c28988263c2e1b09870a854e7034d81a740d32069d8509e0437021d810cc08641c4a24e9a4066d1d368fc0d36069d034c81a684a202a98e069b034e81a640d3b0a13c086e043b0219,0x7030d818740c32061dc4e9c0c36061d030c8187713a68e199474ca3f030d818740c320619d2870aa638186c0c3a0619030ee274e061b030e818640c3b89d3470cca3a651f8186c0c3a0619030ce9538513114c785c36130a738086c043a0219010e6274e021b010e80864043989d3470c4a3a251f8086c04,0xf0b86c2614e785c36130a72898f0b86c2614e] = true := by decide +kernel
def a2 : List AtlasEntry := [p2_0,p2_1,p2_2,p2_3,p2_4,p2_5,p2_6,p2_7,p2_8]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv2 : verifyCoverRoot a2 16 r2 [0x49140f38d30b289207185103081002d0486585d65544d24503ce34c2ca2481c61440c2040073d21961759551349140f38d30b289207185103081000ce48745a35128fc5e3b1589a9a35128fc5e3b1589aba2d1a8947e2f1d8ac4c4d1a8947e2f1d8ac4c5e170e85425a70e85425af0b8742a12938742a129,0xc2040236585d65544d24503ce34c2ca2481c61440c20401f5121961759551349140f38d30b289207185103081006d961759551349140f38d30b289207185103081005d5486585d65544d24503ce34c2ca2481c61440c20401351213486585d65544d24503ce34c2ca2481c61440c20400f45219617595513,0x6585d65544d24503ce34c2ca2481c61440] = true := by decide +kernel
theorem ref2 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 18 e2 x2) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv2
  simp only [a2, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_0
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_1
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_2
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_3
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_4
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_5
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_6
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_7
  · exact verifyLeaf_sound ctx hn (by decide) ginj gadj gnadj k2_8
end W3Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  rcases hpat with h0 | h1 | h2
  · exact W3Cert.ref0 ctx hn28 h0
  · exact W3Cert.ref1 ctx hn28 h1
  · exact W3Cert.ref2 ctx hn28 h2
