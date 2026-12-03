import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
Kernel-Verified Exhaustive Search Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H1.R1.H4.R1.H3`

Closes all even cubic orders up to `N = 28` avoiding `C4, C8, C16` using 960-bit
bitmask certificate streams (395 words across 49 chunked leaves).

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
def e0 : List (Nat × Nat) := [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,10),(5,11)]
def x0 : List (Nat × Nat) := [(6,7),(6,8),(5,6),(5,7),(5,8),(5,9)]
def r0 : AtlasEntry := (12, e0, x0)
def p0_0 : AtlasEntry := (18, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,8),(10,11),(12,14)], x0)
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_0 : verifyLeaf 28 16 p0_0 [0xdd2e7216c14112a0ebe07241b2f818906c43169543be11b240d2962a3225198a8f6e97f053a8b051526331319bc30f9987af03d901ac8be06a4231831d130d2a87ccc3513900f0c3d089f844cc341e0ac9e117a14bf0a58c5c3f1789e860c6c0632031f45a2a21019d45c261289aa6e97390b60a09c26131,0x75128f05a9468790c591a1c4317a18be8b452525054d09523a341fc28c8d06f0a37061d4582ac98f18c78d83c7f178ba5a29279a3e186f0c3d08998683c1592548fe1464683a341bc28fe816e0c36845f0582ccad49c862e1a16218bd0c5c0d0fa2a1494c18c60c6c063a2b45455581128d390662a330c1c,0x28d07f0a32341bc28dc187c160ab23e87680ff8079a03de01ec20f1ab87e3d53a49514683f85191a0de146e0c3e0b055520331019dc4e35170944d54683f85191a0de1472a4b7061f0582d4a343cc18c8d0e30636031f45a2a2f851bc28d862] = true := by decide +kernel
def p0_1 : AtlasEntry := (18, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,8),(10,11)], x0 ++ [(12,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_1 : verifyLeaf 28 30 p0_1 [0xbc85b05044e83af81c906cbe06241b10c5a750ef846c9034a59a8ca94666a3fba5bc14ea2c145498cc4c66f0c3e661efc0f6406b22f81a908c61c644c34ea1b330d44f403c30f4227e1133090782b27845e852fc2963170bc7e2721871b038c81c7d168a8840e65170986a26abba5de42d82827981c26131,0xa2c16a55a1e4316568710c5e862fa2d14949415342d48ead07f0a32b41bc28dc38751e0ab262c6316360b1fc5e2e9e8a49c68f861bc30f42266120f0564b523f85195a0ead06f0a37a05b870da117c160b329527218b86858862f4317034368a852530e31871b038e8bd151556054a35e4199a8ccb07774b,0x2e13d4dd2e834641a39ca5a0aa25170984d4e34384c262ab41fc28cad06f0a370e1f0582ac87a1ca03fe01e280f7807b083c6ae178b54f925455a0fe14656837851b870f82c155481cc40e73118945c3513555a0fe14656837851da92dc387c160b52ad0f30e32b438c38d81c7d168a8be146f0a36189d44,0x1bd44e82dc90c18860ed096684bd0c1d2585f0c77863e845ecb4522aeae78a2419120e6e9741a320d1ce52d04e2a33151d120c8907b94bb429d068c8347514657c0cbe063063b261a550f99869aaf8197c0c60c764c34aa1f330d24e403c30f4227e113b0d0482b2d089f844ec34120acb4297e14bf0fc5e,0xc38cc9869d436661a49e807861e844fc22661a090565a113f0899868241596852fc296e1f8bc7c272bba5d168c8b47794b413cd15128b84c26af861bc30f422761a0905a9f08b7845e852fc3f178b84f533031981da10cd086c3037a89d05a9218310c1da12cd097a183a4aeb07899818cc0ed0866843618,0x63303b4219a10d8607f513a0b5243062183b4259a12f4307495d60e133031981da10cd086c303fa89d05b9218310c1da12cd097a183a4b0be18ef0c7d08b9968a455d5ce154832a41ddd2e8b4645a3bca5a09cd4666a3aa419520ff2966853a2d19168ea28caf8197c0c61c664c34ea1b330d355f032f818,0x409fc04de0279141785c3f178a64f56532d148a8a89c06187d0c36861fc30ec261a0905793743dba1d808cc04764233211b0b774768133409fc04de02791455a04cd027f0137809e4515e170fc5e2993d594cb4522a0a07079c2a25170984d5f0c37861e844cc34120b53e116f08bd0a5b87e2f1f09ca660,0x66813f809bc04d0513c16e8f3747bba35dd1da04cd027f0137809a3243074c632631fd18de8c7a1835d6ee8d77476532d148a8281e34317e18bb09868241597862ec261a090565e170fc5e2720861fc30de187d0c3b098682415e4dd0f6e8760233011d908cc846c2ddd1da04cd027f0137809e450568133,0xbd02f4307e1836a61718646862fc3176130d0482cafa81bd40fe806f40373019980f02c16e7d48dea47f4237a11b0c0c8606d2fa85bd42fe816f40bd0c1f860d85764785c3f1789eba506d283e681b340ec38661c3f0a73a506d283e681b340ec38661c3f0a4b7746bba3b4099a04fe026f013412ee8ed02,0x8aeac261a090722baf0b87e2f1449eaca65a29150503866e8d3747bba35dd1a1337469ba3ddd1aee8d0944066e8d3747bba35dd1da04cd02711464d019ba34dd1eee8d774768133409c45192406862fc3176130d0482ca7a91fd08de846c3032181b05b9f50b7a85fd02de817a183f0c1aebea16f50bfa05,0x466023b2119908edd27216612a0f18468c23b0e19870d2a8661b0a4ad0266813f809bc04f329941785c3f178a64f4e1f8bc5327a89c3c2e1f8bc4e577833bc1cde0fca46e523f211b908fba46416e5dd0cee873743b0119808ec846642398b4aee96774b9ba5da04cd027f0137809c4515f0c3b09868241c,0x5a04cd027f0137809e65328289e3c2e1f8bc4f40c231a1199a0c8d0784234211d830cc1868d4370f45296f033781f940dca07e4037201bbc0fba06d2b7419ba0fca46e523f211b908ddd0641655ba4cdd2760233011d908cc846ee93615a04cd027f0137809e65328a81e3c2e1f8bc4e47213f749bba4ec0,0x539d0136809d404ca02768133409c4504d013a8099404ed026681388a0a2907909fba4ddd276e933749d808cc046721398b53ca16e50b64f85c36130a2535d0136809d404ca02768133409c4515048785c3f1789e8e4276e933749d808cc04764233211fba4e42cc2741e308d184761c330e1a750dc3e149,0x6842fc21771f0b86c26198ab2898e809b404ea0265013b4099a04f22848a63a026d013a8099404ed0266813c8a32098f0b86c261497504da82754132a09b084c8426616a6842fc217e170d84c371515521d49b6a4dd526ca937a14bf0a5b53429fe14ff0b86c261e6a8a8909a43ca16e50be4b27c2e1b098,0xa934217e10bccf85c36130ab36a0d085f842d33e170d84c2acd283a866d433aa19950cd846642336a554154c6842fc217e170d84c29af0b86c26149512131b8f85c36130a926027d0136809d404ca02711424541b0139809f404da02750132809c4519050785c36130a6b4217e10bb8f85c36130cc54954c,0xda02750132809da04cd027994ca32098f0b86c261496846fc237e170d84c29cd085f842fc2e1b098549a10bf085a67c2e1b098559b506842fc21699f0b86c261566941d4336a19d50cca866c2332119b52aa0a2634237e11bf0b86c2614d5521e170d84c292d085f842fc2e1b098539a10bf085f85c36130,0x1e170d84c29cf0b86c2614e5130d013a8099404ed0266813cca650914c7404] = true := by decide +kernel
def p0_2 : AtlasEntry := (20, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,8),(10,18),(11,19),(12,14)], x0 ++ [(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_2 : verifyLeaf 28 21 p0_2 [0xec0672033fc5e27a79a380c7406360319018fa2d1555a06cd037c21ba10db086c843669e0b52d41e6a0ff051d828dc14660a318fc7aaa53970a4e8526c2932149d4683c15d50a4d85264293a8d0782baf051d828dc14660a318fc5e27aa2a380c7406360319018fa2d155547c36170984a26af0d85c26131,0x360b2a5487e0c3b061b830cc1871a1360b0a5497e0c3b061b830cc187c160aebc18760c370619830f82c15d58d195234a91f830ec186e0c33061d856995234a91e341fc18760c370619830ec2b4bac381c740e360719038fc3a954a8a81c6c0e32071f8752a9517039e81cec0e72073cc463f1397019e80c,0xa80f85074283614190a0e3406a9236a65812a43f061d830dc18660c38d09b05952a43f061d830dc18660c38d09b05852a4bf061d830dc18660c3e0b0565e0c3b061b830cc187c160acae689521f830ec186e0c33061c684d82c49501f0a0e8506c2832141c680d5246d4cb025487e0c3b061b830cc1871a1,0xe08423d20da906e4836241bcaa1a550e10a6a4f461ba30ed18668c3c431e5e0d2f067a81c380c7406360319018fa2d16167d0d3e87e0a3b051b828cc146a958fc5e27c9a158d0afc18760c370619830f82c1655181c063a031b018c80c7d168b0aa3e1b0b84c251354a90fc18760c370619830e3426c1624,0x907494a40f1b158cc463f1ea9c93847a41b520dc906c483795434aa1ce14d49ebc375e1daf0cd787b863cbc1a5e0cf53382508f4836a41b920d8906f2a8695439429a93d586eac3b5619ab0f50c797834bc19ea4704611e906d4837241b120de550d2a871853527a70dd38769c334e1e618f2f0697833d44,0xd8ac66231f89f3c546e2a3b15198a8f86169c836185d250923c4c84fc546e2a3b15198a8fe0273ba34e41a12278f151b8a8ec54662a3e185b0c2d3] = true := by decide +kernel
def p0_3 : AtlasEntry := (21, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,8),(10,18),(11,19),(12,20),(12,15)], x0 ++ [(10,11),(12,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_3 : verifyLeaf 28 20 p0_3 [0x89eb81cf40e760739039de3f13938d1c0e3a071b038c81c7d168aaa5036281be10dd086d8436421b34f05a92a0f1507f808ec046e02330118c5e2d5529eb85274293614990a4ea241e0aea8526c2932149d4483c15d7808ec046e02330118c5e3f1395151c0e3a071b038c81c7d168aa8a3e1b0b84c35135,0xc38661c3ad09f05956a43f0e1d870dc38661c3ad09f05856a4bf0e1d870dc38661c3e0b0575e1c3b0e1b870cc387c160aeac68da91ad48fc38761c370e19870fc2b4da91ad48f5a0fe1c3b0e1b870cc387e15a5d61c063a031b018c80c761d4aa545406360319018ec3a954a8b80cf406760339019e62317,0x875a13e0b12d407c283a141b0a0c8507a923ad01b532c0b521f870ec386e1c330e1d684f82cab521f870ec386e1c330e1d684f82c2b525f870ec386e1c330e1f0582b2f0e1d870dc38661c3e0b05657345a90fc38761c370e19870eb427c1625a80f85074283614190a0f52475a036a65816a43f0e1d870d,0xf834fc19ca2784211e906d4837241b120de750d3a870853527a30dd18768c33461e218f3f069f833940f1c0e3a071b038c81c7d168b0b1e868f43f011d808dc046602354ac5e3f13a4d0ac6857e1c3b0e1b870cc387c160b2a8c0e071d038d81c640e3e8b458451f0d85c261a89aad487e1c3b0e1b870cc3,0x1f0c2d8616bc83a4a52070d8ac6623178b54f49c23d20da906e4836241bcea1a750e70a6a4f5e1baf0ed7866bc3dc31e7e0d3f067299e12847a41b520dc906c48379d434ea1ca14d49eac37561dab0cd587a863cfc1a7e0ce523c2308f4836a41b920d8906f3a869d438c29a93d386e9c3b4e19a70f30c79,0x6c5633118bc4e9e6a37351d9a8ccd47c30b5e41b0c2e928491c36427e6a37351d9a8ccd46f0138dd1af20d0913879a8dcd4766a3335] = true := by decide +kernel
def p0_4 : AtlasEntry := (22, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,8),(10,18),(11,19),(12,20),(12,21),(13,14)], x0 ++ [(10,11),(12,14),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_4 : verifyLeaf 28 17 p0_4 [0x23a0e19070f2a8695438c29acb30c7d3036981e4d0d26867a89c1f4667a335319e330fa306d183c981d7a8d260642935e3108d084760c3caa1d018d2a864063e461aa988468423b061e550e80c695432031f230d448423a0619030f2a8695438429acb10c7d1036881e4d0d26867a81c2a251f0d85c26135,0x4762c3caa1d018d2a864063e561aa9a8469423b161e550e80c695432031f2b0d449423a16190b0f2a8695439429acb50c7d5036a81e4d0d26867a91c1f4667a335319e730fa706d383af51e4c0d852693035e3308d184761c3e031e550d80c69543e4e1aa998468c23b0e1f018f2a86c0634aa1f270d448c,0x41550787e2f1ea9c9f4667a335319ef30faf06d783e149e4c0ebd4693035e3708d384763c3e031e550d80c69543e5e1aa9b8469c23b1e1f018f2a86c0634aa1f2f0d449c23a1e190f0f2a8695439c29acb70c7d7036b81e4d0d26867a99c1f4667a335319eb30fab06d583c981d0a4d26075ea35e3508d28,0x54939521f830ec186e0c33061c684da954939521f830ec186e0c33061c684d952a4bf061d830dc18660c3b0f0585e0c3b061b830cc18761e0b0b80c7406360319018ec3d1517506da837be83e10dd086d8436421ba0af3c247612370919848f62213d5848dc2466123d8884f5e0c7b063b831cc18fd15959,0x9da04e77469ca34244f162a3715198a8ef517c30b6185a728e929481e380c7406360319018ec3d1557868ec346e1a330d1c854221f09f2ca8e031d018d80c64063b0f4545e123b091b848cc247a150887c27ce031d018d80c64063b0f45556507018e80c6c0632031d87a2aae031d018d80c64063b0f4545,0x1a190a8443e13e58a8dc54662a3bd45f0c2d3946c30ba4a12478f151d8a8dc54662a3980] = true := by decide +kernel
def p0_5 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,8),(10,18),(11,19),(12,20),(12,21),(13,22),(13,15)], x0 ++ [(10,11),(12,14),(12,15),(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_5 : verifyLeaf 28 16 p0_5 [0x1c69d4364e1a89184741c320e1e750d3a871853596618fa606d303cda1a6d0ce513c3e8ccf4662633c661f460da3079b03bf51a6c0c8526bc6211a108cc1879d43a071a750c81c6c8c3553108d084660c3cea1d038d3a8640e36461a89084740c32061e750d3a870853596218fa206d103cda1a6d0ce503c,0xc0efd46bc6a11a508cc5879d43a071a750c81c6cac3553508d284662c3cea1d038d3a8640e36561a89284742c32161e750d3a872853596a18faa06d503cda1a6d0ce523c3e8ccf4662633ce61f4e0da7077ea3cd81b0a4d3606bc6611a308cc387c0e3cea1b038d3a86c9c3553308d184661c3e071e750d8,0x770e39871da2b2b282aa070fc5e2d53d3e8ccf4662633de61f5e0daf07c293cd81dfa8d3606bc6e11a708cc787c0e3cea1b038d3a86cbc3553708d384663c3e071e750d81c69d4365e1a89384743c321e1e750d3a873853596e18fae06d703cda1a6d0ce533c3e8ccf4662633d661f560dab079b03a149a6,0xb038c81c7e168a8ba9276a43f0e1d870dc38661c3ad09b53a9276a43f0e1d870dc38661c3ad09b2ad497e1c3b0e1b870cc387e160b0bc38761c370e19870fc2c1617038e81c6c0e32071f85a2a2aa0d9506f7d07c21ba10db086c8437415e7848ec246e1233091cc44272b091b848cc24731109cbc38f61c,0xb351b9a8ccd47b0133409c6e8d79468489c2cd46e6a33351fea2f8616c30b5e51d25290387038e81c6c0e32071f85a2aaf0d1d868dc34661a390a8442e13a5951c0e3a071b038c81c7e168a8bc247612370919848f42a110b84e9c0e3a071b038c81c7e168aaaca0e071d038d81c640e3f0b4555c0e3a071,0x3432150885c274b351b9a8ccd47fa8be185af28d8617494248e1e6a3] = true := by decide +kernel
def p0_6 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,8),(10,18),(11,19),(12,20),(12,21),(13,22),(13,23),(14,15)], x0 ++ [(10,11),(12,14),(12,15),(13,14),(13,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_6 : verifyLeaf 28 22 p0_6 [0xa93cb41a5a0ec2615144e03063a6319318fe8c6f463e189b0c4c8627616e3e8ccf4676130d0483994cb494221f0b87e2f1cca64f4f8133c09fd44dea27f4137a09f984dcc26d47d059e82fea56f52bfa15bd0af8616c30b4148f160c33061e5a0eb5269683b09855560c33061e5a0eb5269683b098545038,0x75a93b09855562c33161e5a0d2d075a93b0985452380c18e98c64c63fa31bd18e8626c3132189d85b8fa333d19d84c34120e6532d250887c2e1f8bc732993d3e48cf24760233011d908cc8473743bba1b5164263213b4099a04fe026f013add1dee8d0533c5870cc3875a93cb41a5a0ec261555870cc3875,0x513c58f0cc7879683ad49a5a0ec2615558f0cc7879683ad49a5a0ec261514ce03063a6319318fe8c6f463e189d0c4d8627616e3e8ccf4676130d0483994cb494221f0b87e2f1cca64f4f8133c09fd44dea27f4137a09f984dcc26d47d059e82fea56f52bfa15bd0af8616c30b4140f162c33161e5a0d2d0,0x7a31f0c4d86264313b0b3188478423b0619830f25074a934941f85456130d0483994cb0a078f0b87e2f1390c18e98c64c63fa31bd18f862743132189d85b8fa333d19d84c34120e6532d250887c2e1f8bc732993d3e48cf24760233011d908cc84777439ba1b5164263213b4099a04fe026f013bdd1d6e8d,0xf0f25074a934941f85456130d0483994cb0a6781831d318c98c7f4637a31f0c4e8626c313b0b31a8479423b16198b0f25069283a549f85456130d0483994cb0a4781831d318c98c7f4637a31d0c4d86264313b0b3198478c23b0e19870e952792834941f85456130d0483994cb0a2781831d318c98c7f463,0xda8f50bfa05bd02fcc16bba37305e25052604dd0eee8768133409fc04de02740932049b51ea17f40b7a05d982d7746660bc4a6a2c09ba1ddd0ed0266813f809bc04f8126c0936a3d42fe816f40bf305b982d774789494181e170fc5e27a1831d318c98c7f4637a31f0c4e86264313b0b31b8479c23b1e198,0xb219990cd37473de3424d90bba3fa85bd42fe816f40bf305a6e8dcc168493237746bba3b0099804ec82664139ef1a6e8d091642ee8fea16f50bfa05bd02fcc16e60b4dd1a520c8b09868241612ee8fea16f50bfa05bd02f7747660b3305e2519360584c34120b0a6e877743b4099a04fe026f013e049b024,0xb0986824166584c34120b334c8ddd1aee8ec0666033] = true := by decide +kernel
def p0_7 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,8),(10,18),(11,19),(12,20),(12,21),(13,22),(13,23)], x0 ++ [(10,11),(12,14),(12,15),(13,14),(13,15),(14,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_7 : verifyLeaf 28 20 p0_7 [0x5584234211d830cc1878543caa1a150d2a86a289c3c2e1f8bc712893d5750e8a8760c33061e150f084685434a11a92ba874543c2a1e108d0a869423d8fc5695505750e8a8760c33061e150f084685434a11aaaba874543b0619830f0a87842342a1a508d45e170fc5e3994c9ca478f0b87e2f1c4a24f5038,0x30f0a87954342a1a550d4984234211e150f2a8685434aa1ec7e2b4aa8308468423b0619830f0a87954342a1a550d5584234211d830cc1878543caa1a150d2a86a299c308468423b0619830f0a87954342a1a550d4984234211e150f2a8685434aa1ec7e2b4aa8308468423b0619830f0a87954342a1a550d,0xc58662c3caa1e150d2a868543515598e9cc7e170fc5e27a91c3c2e1f8bc712893d44e184234211d830cc187854342a1d84c2a4c211a108ec18660c3c2a1c549d0a876130ab2aa0c211a108ec18660c3c2a1a150ec261516108d084760c33061a2a4f0a868543b098559250785c3f1789cb08468423b06198,0x5d43a2a1e308f0a869c2342a1ec7e2b4aa82ba874543b0e19870f184785434e11a150d555d43a2a1d870cc3878c23c2a1a708d0a86a299e3c2e1f8bc4e594234a11d8b0cc5879543c2a1a550d0a86a4ca11a508f2a8785434aa1a150f63f15a554194234a11d8b0cc5879543c2a1a550d0a86aaca11a508e,0x55663af31f85c3f1789ea670f0b87e2f1c4a24f52386308d184761c330e1e150d0a876130a9318468c23b0e19870e2a4f854342a1d84c2acaa8318468c23b0e19870f0a868543b0985458c234611d870cc3868a93c2a1a150ec261564d41e170fc5e389449eaba874543b0e19870f184785434e11a150d49,0x1f8ad2aa0aea1d150ec18660c3c2a1a108d0a879423555750e8a8760c33061e150d08468543ca11a8a078f0b87e2f1396508d284762c33161e150f2a8685434aa1a9328469423c2a1e550d0a869543d8fc5695506508d284762c33161e150f2a8685434aa1aab28469423b16198b0f0a87954342a1a550d4,0x7a99c3c2e1f8bc4e594234a11d8b0cc587854342a1d84c2a4ca11a508ec58662c3c2a1a150e2a4f6130ab2aa0ca11a508ec58662c3c2a1a150ec261516508d284762c33161a2a4f0a868543b098559050785c3f178e25127aaea1d150ec18660c3c2a1a108d0a879423525750e8a8785434211a150f2847b,0x3c331e1e550d2a8661b0a8b38469c23b1e198f0d552795434aa1986c2ac8a83c2e1f8bc732993d5550eba8761c330e1e308f2a879c234aa1a92aa875d43c611e550f38469543d8fc5695505550eba8761c330e1e308f2a879c234aa1aaaaa875d43b0e19870f18479543ce11a550d4513c785c3f178e6532,0x84760c33061e350f3a868d434ea1a9308468423c6a1e750d1a869d43d8fc5695506108d084760c33061e350f3a868d434ea1aab08468423b0619830f1a879d4346a1a750d4513c40f1e170fc5e272ce11a708ec78663c3caa1a550cc361526708d384763c331e1e550eaa4e954330d85595506708d38476,0x554184234211d830cc1878d4346a1f85c2a2c211a108ec18660c34d49e350d1a87e170ab24a0f0b87e2f13d6108d084760c33061e350f3a868d434ea1a9308468423c6a1e750d1a869d43d8fc5695506108d084760c33061e350f3a868d434ea1aab08468423b0619830f1a879d4346a1a750d4533c6108d,0x2e1564d41e170fc5e27aca11a508ec58662c3cea1e350d3a868d43526508d28479d43c6a1a750d1a87b1f8ad2aa0ca11a508ec58662c3cea1e350d3a868d43556508d284762c33161e750f1a869d4346a1a8a47889e308468423b0619830f1a868d43f0b854984234211d830cc1878d439a93a350fc2e156,0x879d4346a1a750f63f15a554194234a11d8b0cc5878d43cea1a350d3a86aaca11a508ec58662c3c6a1e750d1a869d43514cf123c6308d184761c330e1e350d1a87e170a9318468c23b0e19870e6a4f8d4346a1f85c2acaa8318468c23b0e19870f1a868d43f0b85458c234611d870cc3869a93c6a1a350fc,0xea4f3a869d4370f85591504cf1e170fc5e27aca11a508ec58662c3c6a1a350fc2e1526508d284762c33161e350d1a873527f0b85595506508d284762c33161e350d1a87e170a8b28469423b16198b0d35278d4346a1f85c2ac8283c2e1f8bc4f594234a11d8b0cc5878d43cea1a350d3a86a4ca11a508f1a,0x13b4099a04dc8171c8388a522808a83ca16e50bf0b86c261c4a2559d0136809d404ca02768133409a128d29471c839e41a324a88283c2e1f8bc4f59c234e11d8f0cc7879d434ea1b87c2a4ce11a708ec78663c3cea1dd49d3a86e1f0ab2aa0ce11a708ec78663c3cea1a750dc3e1516708d384763c331e1a,0xca0aa83a066d033a819940ced06668338e41cc509d0336819d40cca06768333419c720e628474d9da6ccd36760d33069f906e89468c9a024809a83a066d033a819940ced06668338e41cc518ef1bb78d9bc6ec1266093f20dd128d092444941d0136809d404ca02768133409c720e2284e809b404ea02650,0x1e170d84c2a4f0b86c261525941e170d84c2a4e145d0a2d8516428bf0b86c261b8ad2ea0e145d0a2d8516428bf0b86c261b8af2] = true := by decide +kernel
def p0_8 : AtlasEntry := (20, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,14)], x0 ++ [(7,8)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_8 : verifyLeaf 28 23 p0_8 [0x4ccf4d385120c8906648364a1e4a4f8607d423d091b0c0da846c4699199a8df0672133e121d780d2646c2434a49aa8cd46f8339099f090ebc0693236121a524d5464a364a5b424f83e188b05c28a4481f0e0eaa47a1338941b0e0d648943e181c4a4d860789517c26fa246935368919e9870e0f8582e141,0xf3426c883314541c9c4b2512a279c2898644c33261b240f2427d023c1a1e848da04683436234c0ccd06f8339099d780fc4c693034849b898d5466837c19c84cebc07e2634981a424dc4c6aa3241b242da127c1f0c4582e1452260eaa478303d099c480d0606b24481e0d0e24268343e4a8be137c13349a1b,0x110688c344419a9878e4e259289510900c9086250365219290f81a7c8d36069b234db8242330358948dc8d6646be025f212d8096c84bb4aa9818640c3b141e040d2d074d034081b2840c6c0832041c850f110696a3cd09a220cd56283e081a5a0e9a06c103594850f910696a3cd09b220d252143e441a5a8,0x8c1a320d1e898d44c789a344d1f05828ad1a1a8d0f820696836081aeb31e698f3e441a230d910692cc79a63cf910688c36441989a7825a18c18dc1066083fc05be02f910696a36441e784d28e4e33271f928dc947c98364c1f85c28ad1a1a8d0f020696834081aeb31e698f3c441a230d11069acc79a63cf,0x8f3e441a270d910692cc79a63cf910689c3644198a67835098c78dcbc665e3f651bb28f9706cb83f0b8518e0833041fe02df017c883cf09a5a8d910662d3a1a9d0f020696834081aeb31e698f3c441a270d11069acc79a63cf110689c344419aa47825a18818d81064083fc05be02f110696a3cf09a220d3,0xd840f084781034b41a040da4206360419020ecf079e13c441e350d11066ab081e108f820696836081aeacf079e13e441e350d910692b3c1e784f91078d43644198aa7834098870d874643a3d331a998f17468ba3e0b0518c0832041fe02df0179e13c441a5a8d11066ad3a1a9d0f820696836081aeb31e69,0x3c1f0b05c28aaa21127a18099a04c6426ea133509e4783e160b8518c0c32061e108ec20781034b41a040da4206360419020f3c276783c441e350d11066ac211d840f820696836081aeb3c276783e441e350d910692cf09d9e0f91078d43644198ac7818099a04c6426ea133509e4783e160b8518c0c32061,0x86c0436421b33488d525f6a0db507c043e421b010d9086d4ca235497c0cbe465b032d91976130d05596447408fa846d0236a11ec742a1617508da046d423d8e8542c2c8f07c2c170a298916448bd525f032f9196c0cb6465d0482b4a5a1f1a0e62864b43e441b220d254b43e341cc50c9687c883644198b2,0x33e819b40fde07986bc835a61ad20d67ca2a0258625432549f408fa846d0236a11a8662aad501e420f290690834a41d0585aa43e061f230f52c6c0c36461aeb8087c8436021b210e82b2e811f508da046d42398a8b83e160b85151387508da046d423d8e8542dcc8f07c2c170a2b5497da836d41f010f90,0x442c9e49e8c1864283a141f040eba0774236081ac885074283e081d740ee846c103591020c854742a3c3c1d584d0f066a2151d0a8f8f07561363c198a888e0f8622c170a2bac06d603c841e520d21069483a0b13a047d4236811b508f42a198a92cc009618950c9527d023ea11b408da846a198aabda061f,0xe463a15190a8f0f07c88343c1cc534e463a15190a8f0f07c88343c1cc4d54b9325c9fc26fa2c6d1633d48e1c1f0c4582e1451560d5d072063103190a8e85478783ab09a1e0cd855835741c818c40c642a3a151e1e0eac27742743c1a7266892098904f212794934849a524cc35169640af2856902b4a15c8,0xc4c54380904fae06d7039099e424fc5c75e037171b0482bc4211d0a0c85073163e081f230d8206c27231d0a8c8547c783e441b1e0e62927231d0a8c8547c783e441b1e0e6262a5c192e0fe137c17360b99ea6701309f5c8dae472133e161e524d85875e0370985788423a14190a0e62c78103e461a040d84,0x11a0d3c2742a32151d150f8f071a1363c198abc079a03c849e524d212694935d6426f2936909b4a4df24f55381212d94964a4bc84de526d2136949b10f25927c1031b020c8107454322a1e120e7c268483989aa85064283e081c908d8207615d5150c8a87c4839f09b120e6292a2a19150f89073e136241c,0x13a15190a8e8a87c7839d09b1e0d244e834f09d0a8c85474543e3c1ce84d8f0662af01ee80f212794934849a524d75909bca4da426d2936c93d58e0206360419020c8d069e13a15190a8e8a8787838d09a1e0cd84f034681d0a0c8507ca83e081cf08d8206ca2341a784e854642a3a2a1f1e0e3426c78349,0xb0d0585d023ea11b408da8472198aa9a917d023ea11b408da847b158a8662b46a0dcf80f2037941b480da506c92ba9f01e406f2836901b4a0d92575982bc815a60ad2057c9649ea8a8390818d810640832741a784e854642a3a2a1e1e0e742687833613c0d3a0742832141f2a0f82073c236081b289d069e,0x25497143afc197e0f2c2742a32151f1e0e9d06c7833259413118f2712c944a8a38361c1bc809e504d20269413a492578f507010f9086c0436421d8682c25471b460c6287a683884190a8ea307c78398a1b1e0cc91a93e099f24cd8266c93318cc5459813c809a604d20271124ae9ec0e021f210d8086c843,0x988c7938964a] = true := by decide +kernel
def p0_9 : AtlasEntry := (21, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,15)], x0 ++ [(7,8),(16,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_9 : verifyLeaf 28 22 p0_9 [0x9be099a4d0d82667269e2890644833241b250f2527c303ea51a868d8606d4a36234c8ccd4678331099f090efc0693236121a524d5466a33c19884cf84877e034991b090d2926aa3251b252ca1a7c1f0d4582e1452240f87077523d099c4a0d8706b244a1f0c0e2526c303c4a89e137d12349a9b448ce4c3c,0x4a1f320d25479a13664198a2a0e4e2592895138f144c322619930d92079213e851e0d0d4346d0a341a1b11a60666833c19884cefc07e2634981a424dc4c6aa33419e0cc42677e03f131a4c0d2126e263551920d921650d3e0f86a2c170a2913077523c181e84ce24068303592240f0687121341a1f2544f0,0x4d462cc31678c834461a320cd4c3872712c944a88480648431281b290c9487c1d3e4e9b074d93a6dc1211983ac4a46e4eb3275f052f9296c14b64a5fa554c4c32261d9a0f12069283a681a240d94226362419120ed2878c834951e684d19066ab341f240d25074d036481acad287cc834951e684d990692b,0x1ef84d19069c60d19068f44c6a263c4d1a268f82c14568d0d4687c9034941b240d7518b30c59f320d1186cc8349462cc3167cc834461b320cc4d381250c64c6e4833241de02cf017cc834951b320f7c269472719938fc946e4a3e4c1b260fc2e14568d0d468789034941a240d7518b30c59e320d11868c83,0x240d7518b30c59f320d1386cc8349462cc3167cc8344e1b320cc53381a94c63c6e5e332f1fb28dd947cb8365c1f85c28c72419920ef016780be641ef84d2546cc833169d0d4e8789034941a240d7518b30c59e320d13868c834d462cc31678c8344e1a320cd52381250c44c6c4832241de02cf0178c83495,0x28c62619130ed207a423c481a4a0d1206d21131b120c89076f83df09e320d0a868c83355a40f4847c9034941b240d756f83df09f320d0a86cc83495be0f7c27cc8342a1b320cc55381a14c4386c3a321d1e998d4cc78ba345d1f05828c62419120ef016780bdf09e320d25468c833569d0d4e87c9034941b,0x641b320cc5d1e0f8582e145551089390c14cd0a6325375299a94fa3c1f0b05c28c62619130f48476903c481a4a0d1206d21131b120c8907be13b7c1e320d0a868c83356908ed207c9034941b240d75be13b7c1f320d0a86cc83496f84edf07cc8342a1b320cc56380c14cd0a6325375299a94fa3c1f0b05c,0xb2a0f8287c94360a1b250d99a447a92f9506ca83e0a1f250d8286c9436a6511ea4be0e5f272d8396c9cbb098682acb223a147d4a36851b528fe32110b0ba946d0a36a51fc642216174783e160b8514c68b2345fa92f8397c9cb60e5b272e82415a5250f8d07334324a1f320d990692a4a1f1a0e66864943e,0xdc555ed0307819f40cda07ff03cc35e41ad30d6906b3a515016c316a196a4fa147d4a36851b528c4371557a80f210794834841a520e82c2f521f030f9186a9636061b230d75c043e421b010d908741597408fa846d0236a11cc545c1f0b05c28a89e3a946d0a36a51fc642216e74783e160b8515ea4be541,0xb4815a50ae422164f24e464c32341d1a0f92077423ae81b240d644683a341f240ee8475d036481ac8890646a3a351e3e0eac268f833511a8e8d47cf83ab09b3e0cc5444707c35160b8515f6037b01e420f290690834a41d0589d023ea11b408da847a150cc54966005b0c5a865a93e851f528da146d4a310,0xb330d1206c23331d1a8c8d478f836641a3e0ee29a3331d1a8c8d478f836641a3e0ee26aa5c992e4de137d16368b19ca478e0f86a2c170a28ab06ae8391318898c8d4746a3c7c1d584d1f066c2ac1aba0e44c622632351d1a8f1f077427ab09a3e0d393344904c48279093ca49a424d292661a8b4b2057942,0x838f09b020ee262a1e04827d7036b81884cf2127e2e3bf01b8b8d82415e2908e8d06468318f1f240d9986c903611998e8d4646a3e7c1b320d9f0771491998e8d4646a3e7c1b320d9f07713152e0c9706f09be0b9b05cce533c0984fae46d7231099f0b0f2926c2c3bf01b84c2bc5211d1a0c8d0631e3c481,0x71a1367c1a488d06be13a35191a8c8e87cf838d09b3e0cc57e03cd01e424f292690934a49aeb2137949b484da526f9272a9e09096ca4b2525e426f2936909b4a4d88792c93a0898d89064483a3a191d0f01071e134041dc4d546832341f240e0846c903f0aea8e864743e041c784d8107714951d0c8e87c0,0x40d944e835f09d1a8c8d464743e7c1ce84d9f06922741af84e8d4646a323a1f3e0e7426cf83315f80f74079093ca49a424d2926bac84de526d2136949b649cac781131b120c890646835f09d1a8c8d464743c7c1c684d1f066c2f81a340e8d0646836741f240ef846c9036511a0d7c2746a3235191d0f9f0,0x286c14364a1f8482c2e851f528da146d4a3d0dc554548be851f528da146d4a3f8bc443715a1506e3c07901bca0da406d2836495d4780f2037941b480da506c92bacc15e40ad3056902be4b24e54541e844c6c483224193a0d7c2746a3235191d0f1f073a1347c19b0be069d03a34191a0d9d07c903be11b2,0xc463c9c4b2512a4b9a1d5e0caf079613a35191a8f9f074e8367c1992ca0988c7938964a25451c1b0e0de404f282690134a09d2492bc72838287c94360a1b250fc241612a38da3063343d341c520c8d475183e7c1ccd0d9f06648549f04cf9266c13364998c662a2cc09e404d302690138892574e607050f9,0x4] = true := by decide +kernel
def p0_10 : AtlasEntry := (22, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,14)], x0 ++ [(7,8),(16,14),(16,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_10 : verifyLeaf 28 20 p0_10 [0x6c683495420ca1074f4327a1f1a0d8d066271e3212794934849a524ea2b210d1b908cc847ca93e811f508d9527da936811b508d584d03a141f0c0e9e073d036181b08a1075183e341ac50d9686c683491420ea307c68358a1b2d0d8d0662a2c3212794934849a524ea2b2c815e50ad2056942be4b24f5444,0xd059574039e01d27838160a05753c03a4f0702c140aeb078ac01e610f208708034c21a410e82d4ac01e610f208708034c21a410e82caba01cf00e93c1c0b0502c29e01d27838160a058573c0838d83064183a8419420e9e864f43c341a1a0cd94d032681d0a0c8507c3036181b2aa1065083a7a193d0f8d0,0x447420da10750832841d0a8c8547c6836341993a106d083a8419420e8547c683ca4fb1a0cc8e306424f292690934a49d4595ca93d961acb0fa047d423fd49b408da846aca323212794934849a524ea2cac815e50ad2056942be4b24f55803cc21e410e100698434821d05a95803cc21e410e100698434821,0xd06c683495520ca9074f4327a1f1a0d8d066271e3212794934849a524ea2b210d1b908cc847ca93e811f508d9527da936811b508d484d032141f0c0ebe073d036181b08a9075183e341bc50d9686c683491520ea307c68378a1b2d0d8d0662aac3212794934849a524ea2b2c815e50ad2056942be4b24f55,0x21d05957403be01d27838160a05757c03a4f0702c140aeb078ac01e610f208748034c21a410e82d4ac01e610f208748034c21a410e82caba01df00e93c1c0b0502c2be01d27838160a058573c0838d83064183aa419520e9e864f43c341a1a0cd94d032681d0a0c8507c3036181b2aa9065483a7a193d0f8,0xe1457520da90754832a41d0a8c8547c6836341993a906d483aa419520c8547c683ca4fb1a0cc8e306424f292690934a49d4595ca93d961acb0fa047d423fd49b408da846a4ab23212794934849a524ea2cac815e50ad2056942be4b24f55803cc21e410e900698434821d05a95803cc21e410e9006984348,0x9306c683493938ec16742a32151f1a0f9306c683317426e93064983e099b04ccf4d380984ec267d3236991f090eb406c2434a49b84c2bc4611dc58e85064283c181f270d0606c27271d82ce854642a3c341f260d0d069a7271d82ce854642a3c341f260d0d066ae84dd264c9327d12368919e9870e0f8582,0x66183a5a192d0f8d06c683cd09cc528303370e19870f9287c9c3ea11b270da846a2b8f1d0a0c85076d034181aeae3674b4325a1e1a0d0d069ab8d9d2d0c9687868343419a987879c048276133e981b4c0eb407e2634849b898d82415e2308ee2c742832141f0c0f9386c303613938ec16742a32151f1a0f,0xc1c838c41c74b4325a1e684e629c79a296864b43e341cd09d8d07314948c142832141f0c0e6846c3035d0904e482730531829e424e2c0690934a4998599a9a31071c838e96864b43c341a1a0cd5c99364c9f048e3a06c123109eacb8a14190a0f860734236181aea96864b43e341b1a0e626210a18c38dc3,0xe0d859306d42f8a06c503e1c1da10d8706ccda81f142d8a17c38bb425b0e2e52d49322850e4287e183cd09d860ec27741f6d0e96864b43e341ea12d8d07314a5981b50be281b140f8707684361c1b2b060e0c1c838c41c74b4325a1cc4d9484bb8e864221e4b24f93347060e41c620e3a5a192d0e626ae0,0x71d2d0c96878683e1719b2cd0a14190a0f860734236181b4a96864b43e341b1a0e6262a14390a1f860f34276183b32dd066e83d071d2d0c96878683acd19b2cc8da85f140d8a07c383b421b0e0d85b503e285b142f8717684b61c5ea5a9b42fa14390a1f860f34276183b2a4c0da85f140d8a07c383b421b,0x83e4c1b1a0e6262e84dd2e0c9707c17360b99ea6701309d84cfae46d723e161e524d85875a0370985788c23b8b1d0a0c85078303e4e1a0c0d84e4e3a15190a8f0d07c9834341cc534e4e3a15190a8f0d07c9834341cc4d5d09ba5c992e4fa2c6d1633d48e142832141f0c0e6846c3036a2838f36869b43d0,0x1a684e8a8742a32151f1a0e3c26c6834911e0d34274543a15190a8f8d071e13634198b3c075a03c849e524d212694935d6426f2936909b4a4df24f54380904ec267d7036b81e424fc5c75a037171b0482bc4611dc58e85064283e181f270d8606c27271d0a8c8547c683e4c1b1a0e62927271d0a8c8547c6,0xa83a14190a0f860734236181b289f069a13a2a1d0a8c8547c6839f09b1a0d244f834d09d150e854642a3e341cf84d8d0662df01d680f212794934849a524d75909bca4da426d2936c93d54e020e360c19060c8f069a13a2a1d0a8c854786838f09a1a0cd84d034781f2a0e85064283e181cd08d8606ca23c,0x442150f2712c944acaaa0391212d94964a4bc84de526d2136949b10f25927c1071b060c8307454322a1e1a0e74268683989aa85064283e181cd08d8607615d5150c8a87c6839d09b1a0e6292a2a19150f8d073a136341cc4c56380838d8306418327c1a684e8a8742a32151e1a0e7c268683361340d3e07c,0x36901b4a0d9a579d023ea11b408da8472198aaaca0e811f508da046d42390cc555d023ea11b408da8472198a8ba047d4236811b508d4321a2cc5589523e021f210f524ec0436421d8682ccdaa12a0754939521f030f9186c0c36461b492a47c043e421b010d908761a0b2ba047d4236811b508d4321a2cc5,0x3432150887938964a2569d023ea11b408da8472198aab2c069603c80de506d2036941b74af2ca8e811f508da046d42390cc54596034b01e406f28] = true := by decide +kernel
def p0_11 : AtlasEntry := (22, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,15)], x0 ++ [(7,8),(16,14),(16,15),(17,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_11 : verifyLeaf 28 20 p0_11 [0x6c683495420ca1074d4326a1f1a0d8d066279c3212794934849a524ea2b210d1b908cc847da93e811f508f9526da936811b508d584d03a341f0c0e7a074f036181b08a1075183e341b250d6686c683491420ea307c68364a1acd0d8d0662a2c3212794934849a524ea2b2c815e50ad2056942be4b24e5444,0xd059574039e01d27838160a05753c03a4f0702c140aeb070ac01e610f208708034c21a410e82d4ac01e610f208708034c21a410e82caba01cf00e93c1c0b0502c29e01d27838160a05857380838d83064183a8419420e9a864d43c341a1a0cd94d032681f6a0db507c3036181b2aa1065083a6a19350f8d0,0x447420da10750832841d1a8c8d47c6836341993a106d083a8419420e8d47c683ca4fb1a0cc8f306424f292690934a49d4595da93db61adb0fa047d423f549b408da846aca323212794934849a524ea2cac815e50ad2056942be4b24e55803cc21e410e100698434821d05a95803cc21e410e100698434821,0xd06c683495520ca9074d4326a1f1a0d8d066279c3212794934849a524ea2b210d1b908cc847da93e811f508f9526da936811b508d484d032341f0c0e7a075f036181b08a9075183e341b250de686c683491520ea307c68364a1bcd0d8d0662aac3212794934849a524ea2b2c815e50ad2056942be4b24e55,0x21d05957403be01d27838160a05757c03a4f0702c140aeb070ac01e610f208748034c21a410e82d4ac01e610f208748034c21a410e82caba01df00e93c1c0b0502c2be01d27838160a05857380838d83064183aa419520e9a864d43c341a1a0cd94d032681f6a0db507c3036181b2aa9065483a6a19350f8,0xe1457520da90754832a41d1a8c8d47c6836341993a906d483aa419520c8d47c683ca4fb1a0cc8f306424f292690934a49d4595da93db61adb0fa047d423f549b408da846a4ab23212794934849a524ea2cac815e50ad2056942be4b24e55803cc21e410e900698434821d05a95803cc21e410e9006984348,0x9306c683491938ec1e746a32351f1a0d9306c683317426e93064983e099b04cce4d3c0984ec267d3236991f090eb406c2434a49b84c2bc4611dc78e8d064683c181b270d0606c23271d83ce8d4646a3c341b260d0d069a3271d83ce8d4646a3c341b260d0d066ae84dd264c9327d12368919c9878e0f8582,0x66183a4a19250f8d06c683cd09dc528303370e19870f9287c9c3ea11b270da846a2b8b1f4a0da5076d034181aeac167494324a1e1a0d0d069ab059d250c9287868343419a987071e048276133e981b4c0eb407e2634849b898d82415e2308ee3c746832341f0c0d9386c303611938ec1e746a32351f1a0d,0xc1c838c41c7494324a1e684ee29c71a292864943e341cd09d8d07714948c1d2836941f0c0e6846c3035d0904e482730531829e424e2c0690934a4998599a9a31071c838e92864943c341a1a0cd5c99364c9f048e3a06c123109cacb8e941b4a0f860734236181aea92864943e341b1a0ee26234a18c38dc3,0xe0d859306542f9a06cd03e1c1da10d8706ccca81f342d9a17c38bb425b0e2e52d49323a50ed287e183cd09d860ec27741f650e92864943e341aa12d8d07714a5981950be681b340f8707684361c1b2b060e0c1c838c41c7494324a1dc4d9484bb8e864221e4b24e93347060e41c620e3a4a19250ee26ae0,0x71d250c9287868361719b2cd0e941b4a0f860734236181b4a92864943e341b1a0ee262e943b4a1f860f34276183b32dd066e83d071d250c92878683acd19b2cc8ca85f340d9a07c383b421b0e0d859503e685b342f8717684b61c5ea5a9942fe943b4a1f860f34276183b2a4c0ca85f340d9a07c383b421b,0x8364c1b1a0ee262e84dd2e0c9707c17360b99ca6781309d84cfae46d723e161e524d85875a0370985788c23b8f1d1a0c8d07830364e1a0c0d8464e3a35191a8f0d06c9834341dc53464e3a35191a8f0d06c9834341dc4d5d09ba5c992e4fa2c6d1633948f1d2836941f0c0e6846c3036a2838f32869943d0,0x1a684e8e8746a32351f1a0e3c26c6834911e0d34274743a35191a8f8d071e13634198b3c075a03c849e524d212694935d6426f2936909b4a4df24e543c0904ec267d7036b81e424fc5c75a037171b0482bc4611dc78e8d064683e181b270d8606c23271d1a8c8d47c68364c1b1a0ee2923271d1a8c8d47c6,0xe83a34191a0f860734236181b289f069a13a3a1d1a8c8d47c6839f09b1a0d244f834d09d1d0e8d4646a3e341cf84d8d0662df01d680f212794934849a524d75909bca4da426d2936c93954f020e360c19060c8f069a13a3a1d1a8c8d4786838f09a1a0cd84d034781f3a0e8d064683e181cd08d8606ca23c,0x442150f2712c944acaaa03d1212d94964a4bc84de526d2136949b10f2592741071b060c8307474323a1e1a0e74268683b89aa8d064683e181cd08d8607e15d51d0c8e87c6839d09b1a0ee292a3a191d0f8d073a136341dc4c563c0838d8306418327c1a684e8e8746a32351e1a0e7c268683361340d3e07c,0x36901b4a0d9a579d023ea11b408da8472198aaaca0e811f508da046d42390cc555d023ea11b408da8472198a8ba047d4236811b508d4321a2cc558b523e021f210d524ec0436421d8682ccdaa16a07d493b521f030f9186c0c36461b496a47c043e421b010d908761a0b2ba047d4236811b508d4321a2cc5,0x3432150887938964a2569d023ea11b408da8472198aab2c069603c80de506d2036941b74af2ca8e811f508da046d42390cc54596034b01e406f28] = true := by decide +kernel
def p0_12 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,20),(17,22),(20,12)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_12 : verifyLeaf 28 5 p0_12 [0xd2432921b240f2507c243ca49e858d42c6c243b0af14186a4c3a0d1d268f9106c883e0b0534a0c35261d068e9347c8836441f05826a44a1c4a4fa247a1235091b448d659293e891e848d4246d12355] = true := by decide +kernel
def p0_13 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,20),(17,22),(20,13)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(20,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_13 : verifyLeaf 28 5 p0_13 [0xd2432921b260f24079093e121e858d42c6c243b0af14186a4c3a0d1d268f9106c883e0b0524a0c35261d068e9347c8836441f0582624481c484fa247a1235091b448d659213e891e848d4246d12355] = true := by decide +kernel
def p0_14 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,20),(17,22),(20,14)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(20,12),(20,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_14 : verifyLeaf 28 12 p0_14 [0xa0eb42688834d7684e828749439b41d684d11066a72e38507d283e461d108d9186baa0a1d250f91075a136441989128629b370e19870f9287c303e491c4a4d8606c923561202f9327d993e091db40d8246313d70a0fa5076d03a211a230d754143a4a1e220f98c688834d5050e92878883e631a220cd4c38,0x60b1d06c2dcf259ec48d6247c1236091aab2116908bd0c8443453e6422d2117a190885da727aa282874943e441d684d9106922405fc40de207cf93efc9f078d83c67cfb41bda0e82874943e6319a9c9091838507d283e461d108d9186ba64059202e1037181bc845cc40d2116948b109f3b4274143a4a1cd,0xe091f248d8246aac845e522d2117a110d14f9908bca45a422f4221769c9ea8e143f4a1f918f4427b421b231d9593044a0ea507c163e4b1b058e83616e4448ea247c123e491b048d55908bca45a422f4321a29f32117948b4845e8642ed393d51c287e943f231e884f68436463b0b060d121eca0d6507c163,0x38507d283e461d108d9186d4ed09eda0d6d074143a4a1cda0eb4266c73438507d283e461d108d9186d2a0a1d250f91075a13644198b25075283e0b1f258d82c741b0b7322475123] = true := by decide +kernel
def p0_15 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,20),(17,22),(20,15)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(20,12),(20,13),(20,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_15 : verifyLeaf 28 12 p0_15 [0xa0eb42688834d7684e86874b439b41d684d11066a7ae38d07d683e461d108d9186baa1a1d2d0f91075a136441989128629b370e19870f9287c303e491c4a4d8606c923561202f9327d993e091db40d8246313971a0fad076d03a211a230d754343a5a1e220d98c688834d50d0e968788836631a220cd4c3c,0x60b1d06c2dcf259ec48d6247c1236091aab2116908bd0c8443453a6422d2117a190885da7a72a286874b43e441d684d9106922405fc40de207cf93efc9f078d83c674fb41bda0e86874b4366319a9e9091838d07d683e461d108d9186ba64059202e1037181bc845cc40d2116948b109d3b4274343a5a1cd,0xe091f248d8246aac845e522d2117a110d14e9908bca45a422f4221769e9ca8e343f5a1f918f6843a213b231d9593044a0ea507c163e4b1b058e83616e4448ea247c123e491b048d55908bca45a422f4321a29d32117948b4845e8642ed3d3951c687eb43f231ed08744276463b0b060d121eca0d6507c163,0x38d07d683e461d108d9186d4ed09eda0d6d074343a5a1cda0eb4266c7b438d07d683e461d108d9186d2a1a1d2d0f91075a13644198b25075283e0b1f258d82c741b0b7322475123] = true := by decide +kernel
def p0_16 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,20),(17,22),(20,18)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(20,12),(20,13),(20,14),(20,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_16 : verifyLeaf 28 5 p0_16 [0xd2432921b640f6507c243d0b1a858d84869493b0af14386a5c3a1d1d2e8f9106c883e0b0534a1c352e1d0e8e9747c8836441f05826a4ca1cca4fa247a1235091b448d65b293e891e848d4246d12355] = true := by decide +kernel
def p0_17 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,20),(17,22),(20,19)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(20,12),(20,13),(20,14),(20,15),(20,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_17 : verifyLeaf 28 5 p0_17 [0xd2432921b660f6407c243d0b1a858d2126c243b0af14386a5c3a1d1d2e8f9106c883e0b0524a1c352e1d0e8e9747c8836441f0582624c81cc84fa247a1235091b448d65b213e891e848d4246d12355] = true := by decide +kernel
def p0_18 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,20),(17,22),(20,21)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(20,12),(20,13),(20,14),(20,15),(20,18),(20,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_18 : verifyLeaf 28 14 p0_18 [0x2b4df09ea12d50979a136894782c14d5060eda07ccc36661ed08d7544c3b341f320d9906c1495130ecd07cc836641b04c4d543292c5346d3232991f0c8f4346a1a36191da742b4df09ea12d50979a136894782c1495060eda07ccc36661ed08d7544c3b341f320d9906c14d5130ecd07cc836641b04d4c54,0xb330d754343e641e684ecd06cc834950d0f99079a13b341b320cc4f5408c8dc9e664f3e0d1f268d8346c9a35cda742b465059282f2117948b4845a522c43493d70a0f99876d03da11b330d754143e641d9a0f3426cc83495050f99076683cd09b320cc4e543212c5346d3232991f0c8f4346a1a36191da74,0x3b341f04c53541292c5346d3232991f0c8f4346a1a36191e86d2b4df09e684f5096a84b6894782c13150e0f6847ccc36661db40d7545c3e641b320ecd07c14d5170f9906cc83b341f04d525408c8dc9e664f3e0d1f268d8346c9a35ce86d2b465059282f2117948b4845a522c43493971a0f9987b423b681,0xbe07908bca45b7c0d2116948be49f3a427e143e2c1cd20da426c583497484fc287c5839a41b484d8b0662cd03e426f2936909b4a4dac9cb0551212c5346d3232991f0c8f4346a1a36191e86d2b4df09e684f5096a84b6894782c13550e0f6847ccc36661db40d7545c3e641b320ecd07c1495170f9906cc8,0x19423d491aa48d20469423b89c782dcc849e524d21269493a894682bab4819a40f2017940b6681a402d2817c93e39719093ca49ea4cd526690934a49f85859493d499aa4cd21269493f0b0b2137949b484da526f42b265059282f] = true := by decide +kernel
def p0_19 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,20),(17,22)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(20,12),(20,13),(20,14),(20,15),(20,18),(20,19),(20,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_19 : verifyLeaf 28 19 p0_19 [0x7427a84b5425e784da251e0b05354183b681f370d9b87b4235d5330ecf07cd8366c1b05254cc3b3c1f360d9b06c1313560ca4b14d1b4c8ca647c323d0d1a868d864769d0ab27427a84b5425e784da251e0b05254183b681f370d9b87b4235d5330ecf07cd8366c1b05354cc3b3c1f360d9b06c1353161650,0x35d50d0f9b079e13b3c1b360d254343e6c1e784ecf06cd83313d6023237279993cf8347c9a360d1b268d7369d0ab194164a0bc845e522d2116948b10d24f5c283e6e1db40f6846cdc35d5050f9b076783cf09b360d254143e6c1d9e0f3c26cd83313960c84b14d1b4c8ca647c323d0d1a868d864769d0ab2,0x7c1314d604a4b14d1b4c8ca647c323d0d1a868d8647a1b4ab274279e13d425aa12da251e0b04c54383da11f370d9b876d035d5370f9b06cd83b3c1f05354dc3e6c1b360ecf07c135496023237279993cf8347c9a360d1b268d73a1b4ab194164a0bc845e522d2116948b10d24e5c683e6e1ed08eda06cdc,0xe422f29169d034845a522f927ccd09f850f890726834d09b120d259a13f0a1f120e4d069a13624198b3c0f909bca4da426d2936aa72a164484b14d1b4c8ca647c323d0d1a868d8647a1b4ab274279e13d425aa12da251e0b04d54383da11f370d9b876d035d5370f9b06cd83b3c1f05254dc3e6c1b360ecf,0xb2e4e1d6a4e2526c9c3b525ac555c383ad41c4a0d8706ba79c1c60516508f5246a9234811a508ea251e0b73212794934849a524ea251a0aea9a064d03c805e502d9e06900b4a05d24f8e5c6424f2927a9335499a424d2927e1616524f5266a9334849a524fc2c2c84de526d2136949bd0aa994164a0bce81,0xc3838a91c4a0d8706ba9e13cd09f4aa53965a0d2d07680be2a1f550eb42651e0b052996834b41c60cf8a87d543ab41b04d53c0b9a05e406ea206901b3d4d02f20375103480d9eae702309a784d3426880bb405c202e3017c160dc529c383ad41c4a0d87076a1370d8682cae4e1d6a4e2526c9c3b525a8562,0x1c1d2a0e2506c3835d38f0f304942f8607150b8949b0c0f62b1564942f8607150b8949b0c0d292ea1d8ac5696544942f8607150b8949b0c0f62b1556d02d681745939a05f428e4606d0a33e31512523e1c1c548e2506c3835d2e20d1017e2138405c602eed07c160a53ab27c0a3b681b028f427a62e24a47,0x5529eb2d069683b405f1d0fae875a1328f058294cb41a5a0e30e7c743eba1d5a0d826a9e05cd02f20375103480d9ca6817901ba881a406ce573c1184d3c269a134405da02e1017180be0b066294e1c1d2a0e2506c3839509b86c341657270e9527129364e1ca92d42b1597270e9527129364e1ca92d62aae,0x7c3039a85c4a4d8607b158ab24a17c3039a85c4a4d8606949750ec562b4b2a24a17c3039a85c4a4d8607b158aab6816b40ba2c9cd02fa147230368519d18a89291f0e0e6a47128361c1ae97106880bf109c202e30177683e0b0529d593e051db40d8147a13931712523e1c1cd48e2506c3835d4f09e684fa,0x65d21b2835941f3e0e4a47728367c1af1e90d941aca0f9f0772839291b3e0d78e485a12e78473423d0f2592a1614f08e6847a1e4b2542c29e13cd09f82c1313948cca47b293d4a1f048c9497a0b35059b048d59c593eac9f028e5a06c0a3d09eb8b27d593e051cb40d8147a1396979acd52aeae6091824a1,0xf5256a92bd0a8585a84b5425d2782c14959782c13158c0a50b65259292fa147a0a35051b428ee3295a3292e78473423d495aa4af42a1616a12d509749e0b052565a2f058262a982d0973c239a11e8792c950b72d0973c239a11e8792c950b732d89e13cd09f82c1496ca4d6527b943e091e82cd4166c1235,0x9c250c4a16c1c3555a02e7847342330e8542ca730382c13138b0dd5875a13a161d2b0f88c6c463a8f0538e2c37561d684e85874ac3e231b118ea3c1352520c94972943e091e82cd4166c123591292f5287c123d059a82cd8246aab98382c1312942d94964a4be851e828d4146d0a3b8ca558ca4b9e11cd08,0xe6847a1e2b1542cacb0278473423d0a85853c239a11ea42d5217a150b32948f3c239a11e8542c2bb013527350b2525f070e3526250b84a1b070d42b44d49cd42c9497c1c38d498942e1286c1c3555a02e7847342370e8542ca7b011527150b2525f070e152709431285b070d42b44549c542c9497c1c3854,0x278473423d0a85999a934d49d292f8b871a935285ca50d8b86ac7b2315268a93a525f170e152729435285b170d58e644f08e6847a150b0ad08708438c21f0582d4b421cf09e684fa5e0b05a92684402fa017f00bd42daa16ca3c160a51ad0b423cf08] = true := by decide +kernel
def p0_20 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,21),(21,12)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_20 : verifyLeaf 28 5 p0_20 [0xd34329a1b240f2507c343ca49e878d43c6c343f0af0418624c320d19268f9906cc83e0b053420c312619068c9347cc836641f05826a44a1c4a4fa347a1a350d1b468d659293e8d1e868d4346d1a351] = true := by decide +kernel
def p0_21 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,21),(21,13)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(21,12)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_21 : verifyLeaf 28 5 p0_21 [0xd34329a1b260f24079093e1a1e878d43c6c343f0af0418624c320d19268f9906cc83e0b052420c312619068c9347cc836641f0582624481c484fa347a1a350d1b468d659213e8d1e868d4346d1a351] = true := by decide +kernel
def p0_22 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,21),(21,14)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(21,12),(21,13)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_22 : verifyLeaf 28 12 p0_22 [0xa0ef4268c834d7e84c828649439f41de84d19066a72e18506d283e661d908d9986ba20a19250f99077a136641989128629f370e19870f9287c303e4d1c4a4d8606c9a3521202d9326d993e091df40d8246313d30a0da5077d03b211a330d74414324a1e320f9cc68c834d1050c92878c83e731a320cd4c38,0x60f1907c2dcf279ec68d6347c1a360d1a8b2116908bd0c8442453e6422d2117a190884da727a8082864943e641de84d9906922405fe40df206cf936fc9f078d83c67cff41bfa0c82864943e7319a9c9091818506d283e661d908d9986ba64059202e9037581bc845ce40d2116948b109f3f426414324a1cf,0xe0d1f268d8346a2c845e522d2117a110914f9908bca45a422f4221369c9ea06143b4a1f998f6427f421b331d9593044a0ea507c1e3e4f1b078c83e16e4468ea347c1a3e4d1b068d45908bca45a422f4321229f32117948b4845e86426d393d40c2876943f331ec84fe8436663b0b060d1a1eca0d6507c1e3,0x18506d283e661d908d9986d4fd09efa0d7d06414324a1cfa0ef4266c73418506d283e661d908d9986d220a19250f99077a13664198b25075283e0f1f278d83c641f0b73234751a3] = true := by decide +kernel
def p0_23 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,21),(21,15)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(21,12),(21,13),(21,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_23 : verifyLeaf 28 12 p0_23 [0xa0ef4268c834d7e84c86864b439f41de84d19066a7ae18d06d683e661d908d9986ba21a192d0f99077a136641989128629f370e19870f9287c303e4d1c4a4d8606c9a3521202d9326d993e091df40d8246313931a0dad077d03b211a330d74434325a1e320d9cc68c834d10d0c96878c836731a320cd4c3c,0x60f1907c2dcf279ec68d6347c1a360d1a8b2116908bd0c8442453a6422d2117a190884da7a728086864b43e641de84d9906922405fe40df206cf936fc9f078d83c674ff41bfa0c86864b4367319a9e9091818d06d683e661d908d9986ba64059202e9037581bc845ce40d2116948b109d3f426434325a1cf,0xe0d1f268d8346a2c845e522d2117a110914e9908bca45a422f4221369e9ca06343b5a1f998fe843b213b331d9593044a0ea507c1e3e4f1b078c83e16e4468ea347c1a3e4d1b068d45908bca45a422f4321229d32117948b4845e86426d3d3940c6876b43f331fd08764276663b0b060d1a1eca0d6507c1e3,0x18d06d683e661d908d9986d4fd09efa0d7d06434325a1cfa0ef4266c7b418d06d683e661d908d9986d221a192d0f99077a13664198b25075283e0f1f278d83c641f0b73234751a3] = true := by decide +kernel
def p0_24 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,21),(21,18)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(21,12),(21,13),(21,14),(21,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_24 : verifyLeaf 28 5 p0_24 [0xd34329a1b640f6507c343d0f1a878d86869493f0af0438625c321d192e8f9906cc83e0b053421c312e190e8c9747cc836641f05826a4ca1cca4fa347a1a350d1b468d65b293e8d1e868d4346d1a351] = true := by decide +kernel
def p0_25 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,21),(21,19)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(21,12),(21,13),(21,14),(21,15),(21,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_25 : verifyLeaf 28 5 p0_25 [0xd34329a1b660f6407c343d0f1a878d2126c343f0af0438625c321d192e8f9906cc83e0b052421c312e190e8c9747cc836641f0582624c81cc84fa347a1a350d1b468d65b213e8d1e868d4346d1a351] = true := by decide +kernel
def p0_26 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,21),(21,20)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(21,12),(21,13),(21,14),(21,15),(21,18),(21,19)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_26 : verifyLeaf 28 14 p0_26 [0x2b4cf09ea12d5097ba136894782c14d1060efa07c8c36461fd08d7444c3b741f220d9106c1491130edd07c8836441b04c4d503292c5246e1233091f448f4246a1236891da642b4cf09ea12d5097ba136894782c1491060efa07c8c36461fd08d7444c3b741f220d9106c14d1130edd07c8836441b04d4c50,0xb230d744343e441ee84edd06c8834910d0f9107ba13b741b220cc4f5008e8dc96664b3e091f248d8246c9235cda642b465059282f2117948b4845a522c43493d30a0f91877d03fa11b230d744143e441dba0f7426c883491050f91076e83dd09b220cc4e503212c5246e1233091f448f4246a1236891da64,0x3b741f04c53501292c5246e1233091f448f4246a1236891c86d2b4cf09ee84f5096a84b6894782c13110e0fe847c8c36461df40d7445c3e441b220edd07c14d1170f9106c883b741f04d525008e8dc96664b3e091f248d8246c9235cc86d2b465059282f2117948b4845a522c43493931a0f9187f423be81,0x9e07908bca45b3c0d2116948be49f384276143e0c1cc20d8426c183497084ec287c1839841b084d830662dd03e426f2936909b4a4dac9cb0511212c5246e1233091f448f4246a1236891c86d2b4cf09ee84f5096a84b6894782c13510e0fe847c8c36461df40d7445c3e441b220edd07c1491170f9106c88,0x19423d491aa48d20469423b89c582dcc849e524d21269493a894482bab0819840f2017940b6e81a402d2817c93e39719093ca49ea4cd526690934a49d85859493d499aa4cd21269493b0b0b2137949b484da526e42b265059282f] = true := by decide +kernel
def p0_27 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,21)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(21,12),(21,13),(21,14),(21,15),(21,18),(21,19),(21,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_27 : verifyLeaf 28 19 p0_27 [0x3427a84b5425ef84da251e0b05344183be81f270d9387f4235d1330edf07c98364c1b05244cc3b7c1f260d9306c1313560ca4b1491b4e8ca747c3a3d091a848d87476990a923427a84b5425ef84da251e0b05244183be81f270d9387f4235d1330edf07c98364c1b05344cc3b7c1f260d9306c1353161654,0x35d10d0f9307be13b7c1b260d244343e4c1ef84edf06c983313d6023a37259992cf8247c9236091b248d736990a9194164a0bc845e522d2116948b10d24f4c283e4e1df40fe846c9c35d1050f93076f83df09b260d244143e4c1dbe0f7c26c983313960c84b1491b4e8ca747c3a3d091a848d87476990a92,0x7c1314d604a4b1491b4e8ca747c3a3d091a848d874721b4a923427be13d425aa12da251e0b04c44383fa11f270d93877d035d1370f9306c983b7c1f05344dc3e4c1b260edf07c135496023a37259992cf8247c9236091b248d7321b4a9194164a0bc845e522d2116948b10d24e4c683e4e1fd08efa06c9c,0xe422f29168d034845a522f927cdd09d850f81072e835d09b020d25ba13b0a1f020e5d06ba13604198b7c0f909bca4da426d2936a2728164484b1491b4e8ca747c3a3d091a848d874721b4a923427be13d425aa12da251e0b04d44383fa11f270d93877d035d1370f9306c983b7c1f05244dc3e4c1b260edf,0xb2e4e1d6a4e2526c9c3b525bc545c383ad41c4a0d8706ba79c1c60556508f5246a9234811a508ea25160b73212794934849a524ea25120aeaba065d03c805e502dbe06900b4a05d24f8e5c6424f2927a9335499a424d292761616524f5266a9334849a524ec2c2c84de526d2136949b90a8994164a0bc681,0xc3838a91c4a0d8706babe13dd09f4aa53967a0d3d07e80b62a1b550ef42651e0b05299e834f41e60cd8a86d543af41b04d57c0bba05e406eb206901b3d5d02f20375903480d9eae702b09af84d7426c80bf405d202eb017c160dc529c383ad41c4a0d87076a1330f8482cae4e1d6a4e2526c9c3b525885e2,0x1c1d2a0e2506c3835d38f0f304942f8607150b8949b0c0fe2f1524942f8607150b8949b0c0d292e21f8bc5696504942f8607150b8949b0c0fe2f1517d02de8164593ba05f428e5606d0a33e31412523e1c1c548e2506c3835d2f20d9017f213a405d602efd07c160a51ab27c0a3be81b028f427a62e24a47,0x5529eb3d069e83f405b1d0dae877a1328f058294cf41a7a0f30e6c7436ba1d7a0d826abe05dd02f20375903480d9cae817901bac81a406ce573c1584d7c26ba136405fa02e9017580be0b066294e1c1d2a0e2506c3839509987c241657270e9527129364e1ca92c42f1597270e9527129364e1ca92de2a2e,0x7c3039a85c4a4d8607f178a924a17c3039a85c4a4d8606949710fc5e2b4b2824a17c3039a85c4a4d8607f178a8be816f40b22c9dd02fa1472b0368519d18a09291f0e0e6a47128361c1ae97906c80bf909d202eb0177e83e0b0528d593e051df40d8147a13931712523e1c1cd48e2506c3835d5f09ee84fa,0x25d21b2835941f3e0e4a47728367c1af1e90d941aca0f9f0772839291b3e0d78e487a12ef8477423d0f2592a1615f08ee847a1e4b2542c2be13dd09f82c1313968ccb47b293d4a1f068c9497a0f35079b068d48c5936ac9f028e7a06c0a3d09e98b26d593e051cf40d8147a1396979acd52aeae6091824a1,0xf5256a92bd0a8585a84b5425d2782c14979782c13158c0a50b65259292fa047a0235011b408e63295a3292ef8477423d495aa4af42a1616a12d509749e0b0525e522f058262a183d0977c23ba11e8792c950b73d0977c23ba11e8792c950b732d8be13dd09f82c1496ca4d6527b943e0d1e83cd41e6c1a35,0x9c250c4a16c1c3517a02ef847742330e8542ca730382c13118b0cd5877a13216192b0f8cc6c663a8f053862c33561de84c85864ac3e331b198ea3c1352520c94972943e0d1e83cd41e6c1a3591292f5287c1a3d079a83cd8346a2b98382c1312942d94964a4be811e808d4046d02398ca548ca4bbe11dd08,0xee847a1e2b1542cacb02f8477423d0a85857c23ba11ea42d5217a150b32948f7c23ba11e8542c2bb013527350b2525f070e3526250b84a1b070c42b44d49cd42c9497c1c38d498942e1286c1c3517a02ef847742370e8542ca7b011527150b2525f070e152709431285b070c42b44549c542c9497c1c3854,0x2f8477423d0a85999a934d49d292f8b871a935285ca50d8b86a47b2315268a93a525f170e152729435285b170d48e645f08ee847a150b0bd0874843ac21f0582d4f421df09ee84fa5e0b05a92686402da016f00bd42daa16ca3c160a51ad0f423df08] = true := by decide +kernel
def p0_28 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,14)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_28 : verifyLeaf 28 20 p0_28 [0x422f9326c9937845f048ebe06c1233e060cf3067454322a1880cf0907ca6335584acc257cbc3aca1b2f0d45d09f684fbc27f9786cbc35554e0481b5ba9c422f9326c993f845f048e9e06c1233e260ce3067454322a1c80cf0107c86335584acc257cbc3aca1b2f0d55d09f684ffc27f9786cbc35150e1230,0x17c99364c9f048eba06c1233e0e0cf70666033a2a19150f0b07cae335484ac4257cbc3aca1b2f0d64d09ff84fbc27f9786cbc35d5ce0481b5ba9cc22fa117c99364c9f048e9a06c1233e2e0ce70676033a2a19150f0307c8e335484ac4257cbc3aca1b2f0d75d09ff84fbc27f9786cbc35958e0481b5ba9e,0xf45354783a36191b0ec547c083e89aa890e2a1d350ee0c6706398318c18da960333019c80cc40666aec85d80ccc06720331019a72c06660339019880cfaa6ac1a38a874d43b8319c18e60c630636a7151e9a8f60333019c80cc40666a99a3a116d08bf845bc22f4aa53d3d21a5e6a94e4481b5ba9ec22da1,0x4d57483838cc1c7d08be6c9b364f8346c1a3d09f28d0762a3a36191b0ecd07d14d51a0ec54746c32361d9a0fa26ab241c1c660e3e6c9b364de117c1a360d1e84f94f83a36191b0ec547c483e8a6a9f0746c32361d8a8f8907d1355520e0e33071f364d9b27f08be0d1b068f427ca3c1d1b0c8d8762a3e041,0xb250e4067c0836041d47826ae4a1b250e8427c160a4a860e845b422fe116f08bf0b84f9d08b6845fc22de117e1709f1a78e809b404fe026f013b0e8792a1653404fe026f013b0e8792a165705829270719838da117cd9366c9f068d8347a13e53a0ec54746c32361dba0fa29aa741d8a8e8d8646c3b741f4,0x751e09ab9286c943a309f058292b18198664c33e809b404fe026f013af81df08f42a1622484f9286c9431019f120d890751e0a692427c94364a1880cf8906c483a8f04d5c94364a1d484f82c14954c0cc332619f404da027f0137809d3c0e7847a150b110427c94364a1c80cf8106c083a8f05348213e4a1,0x524f3870582626619930cfa026d013f809bc04eba077423d0a858896133019f250d9287c58362c1d47829a4b09980cf9286c943e2c1b160ea3c1357250d92875613e0b0525730330cc9867d0136809fc04de0274d039a11e8542c44309d80cf9286c943e0c1b060ea3c14d2184ec067c94364a1f060d830,0x4d956a32b51d80ccc06720331019d479bc1363cd1d0136809fc04de027a1b0a859560233011c808c4047d0a36851f05a960273013c809c404fa150b08d057d08b6845fc22de117d06b6835e84d27cd5a1d80ccc06720331019d0e8f826ad3030c8e809b404fe026f013d0d8542cae815b40afe056f02be0b,0xc70240db7c0e9437c99364c9bc22f82475f0360919f1a4274263a2a19150e40662033c241f298cd5ca836541f130e4846c4c36154e0481b6781d286f9326c993f845f048e9e06c1233e3084e80c7454322a1c80cc40678083e4319ab9506ca83e061c108d8186c2a1c2ad4656a3b019980ce40662033a8f0,0x8662a1657406da037f01b780df058292c1c09036dd03a50db422f9326c993e091d740d82467c6b09d0b8ec0666033a2a19150f0b07cae33572a0d9507c5c39611b170d857381206d9a074a1be845f264d9327c123a681b048cf8c613a071d80ccc067454322a1e060f91c66ae541b2a0f83870c2360e1b0a,0x331019d96a3c1354cd170e33871cc38c61c7e1d0a8589d08b6845fc22de116a1d29eac0e660739039881cfe3b9e0b052983c5c38ce1c730e31871e8542c279a34aa53952a8c954760333019c80cc406751e09b3a116d08bf845bc22ec261d29f1e68e809b404fe026f013b0e8662a1653404fe026f013b0e,0x1019d47829cb039981ce40e62073a894782d14a3d3160333019c80cc406751e09aae16670b398598c2cda251a8f052960333019c80cc406751e0a6b268b019980ce40662033a8f04d560333019c80cc406765a8f0538ba0bb039981ce40e62073a8f4528f4c5c18ce0c730631831d8743c969580ccc06720,0x580ccc0672033] = true := by decide +kernel
def p0_29 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,15)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_29 : verifyLeaf 28 20 p0_29 [0x422f9326c9937845f048ebe06c1233a061cf30e7474323a1881cf0906ca6335584acc257cbc3aca1b2f0d45d09f684fbc27f9786cbc35554f0481b5ba9c422f9326c993f845f048e9e06c1233a261ce30e7474323a1c81cf0106c86335584acc257cbc3aca1b2f0d55d09f684ffc27f9786cbc35150f1230,0x17c99364c9f048eba06c1233a0e1cf70e66073a3a191d0f0b06cae335484ac4257cbc3aca1b2f0d64d09ff84fbc27f9786cbc35d5cf0481b5ba9cc22fa117c99364c9f048e9a06c1233a2e1ce70e76073a3a191d0f0306c8e335484ac4257cbc3aca1b2f0d75d09ff84fbc27f9786cbc35958f0481b5ba9e,0xf45354783a36191b0ecd46c083e89aa890e6a1d150ee0c6706398318c18da960333019c80cc40666aec85d80ccc06720331019a72c06660339019880cfaa6ac1a39a874543b8319c18e60c630636a7351e8a8f60333019c80cc40666a99a3a116d08bf845bc22f4aa5393921a566a94f4481b5ba9ec22da1,0x4d57483838cc1c7d08be6c9b364f8346c1a3d09d28d0766a3a36191b0ecd07d14d51a0ecd4746c32361d9a0fa26ab241c1c660e3e6c9b364de117c1a360d1e84e94f83a36191b0ecd46c483e8a6a9f0746c32361d9a8d8907d1355520e0e33071f364d9b27f08be0d1b068f4274a3c1d1b0c8d8766a36041,0xb2d0e40e7c0836041d47826ae5a1b2d0e8427c160a4a860e845b422fe116f08bf0b84e9d08b6845fc22de117e1709d1a70e809b404fe026f013f0e8592a1653404fe026f013f0e8592a165705829270719838da117cd9366c9f068d8347a13a53a0ecd4746c32361dba0fa29aa741d9a8e8d8646c3b741f4,0x751e09ab9686cb43a309f058292b18198664c33e809b404fe026f013be11d7c0f42a1622484f9686cb431039f120d890751e0a692427cb4365a1881cf8906c483a8f04d5cb4365a1d484f82c14954c0cc332619f404da027f0137809cf08e9e07a150b110427cb4365a1c81cf8106c083a8f05348213e5a1,0x524e3c70582626619930cfa026d013f809bc04ee8475d03d0a858896133039f2d0d9687c58362c1d47829a4b09981cf9686cb43e2c1b160ea3c13572d0d96875613e0b0525730330cc9867d0136809fc04de0273423a681e8542c44309d81cf9686cb43e0c1b060ea3c14d2184ec0e7cb4365a1f060d830,0x4d952a32951dc4cce26731331899d479bc13638d1d0136809fc04de027a1f0a859560233011c808c4047d0a36851b05a960273013c809c404fa150b08d057d08b6845fc22de117d06b6835e84d274d4a1dc4cce26731331899d0e8f826ad3030c8e809b404fe026f013d0f8542cae815b40afe056f02be0b,0xc78240db7c0e9437c99364c9bc22f82475f0360919d1a4274263a3a191d0e40e62073c241b298cd5ce836741f130e4846c4c36154f0481b6781d286f9326c993f845f048e9e06c1233a3084e80c7474323a1c81cc40e7808364319ab9d06ce83e061c108d8186c2a1e2a54652a3b8999c4ce62663133a8f0,0x8662a1657406da037f01b780df058292c1e09036dd03a50db422f9326c993e091d740d8246746b09d0b8ec0e66073a3a191d0f0b06cae33573a0d9d07c5c39611b170d8573c1206d9a074a1be845f264d9327c123a681b048ce8c613a071d81ccc0e7474323a1e060d91c66ae741b3a0f83870c2360e1b0a,0x731039f96a3c1354cd170633831cc18c60c761d0a8589d08b6845fc22de116a1d29cac06660339019880cf63b9e0b05298385c18ce0c730631831e8542c271a34aa53d53a8c9d4760733039c81cc40e751e09b3a116d08bf845bc22ec261d29d1c68e809b404fe026f013f0e8662a1653404fe026f013f0e,0x1039d47829cb019980ce40662033a894782d14a393160733039c81cc40e751e09aae1e670f398798c3cda251a8f052960733039c81cc40e751e0a6b268b039981ce40e62073a8f04d560733039c81cc40e7e5a8f0538ba0bb019980ce40662033a8f4528e4c5c38ce1c730e31871f8742c969581ccc0e720,0x581ccc0e72073] = true := by decide +kernel
def p0_30 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,18),(12,20)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_30 : verifyLeaf 28 13 p0_30 [0x47459322c9fc22fa1478f0368518c6c274a2c19160ecd0630e3c781d840d8545c322e1d9a8f8106c083a8a6a8b8645c3b351f020d810751353d20e0a33051d164c8b27f08be851e3c0da14631b09f28b064583b1418c18ec2078f03615170c8b8762a3e041b020ea29aa2e19170ec547c0836041d44d4e48,0x7cab23040746c32361f050d8286cad481d164c8b27d0a36851e84e55507359bc160a49c14660a3e4c9b264f1e079f03e091b048c627c70519828f9326c993c781e7c0f8246c123189cb9306c983c781e7c0f8186c0c3615130c89878213c909f020d81069aa2619130f04279213e041b020cd55483828cc1,0x3488ca447ca1bb4a1f088f4266a1336111ab34d0745c322e1d1b0f8106c0834d69a0e8b8645c3a361f020d81066ab2835f0746c32361f020d810731189b35f0746c32361f020d810731189b35f0746c32361f020d81073118a72a6899a3040746c32361f050d8286caeba9ea40e8b264593e851b5d4da146,0x60c8b075d43e0b05b98203e591b2c8eba97c14360a1b4b1e07459322c9f428da147a1396b0cf5a87ca836541f130e4846c4c3626081f964ecb27e0a3b051d555383ce1a5e6b354aa2695194a8f94376943e151e85cd42e6c2a3566ba0e8b8645c3a361f020d81069ad741d170c8b8746c3e041b020cd5750,0x31e07459322c9f428da147a13a63c0e8b264593e851b428f427ca9c31e07459322c9f428da147a13d63c0e8b264593e851b428f4272c201d1] = true := by decide +kernel
def p0_31 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,18),(12,21)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14),(12,15),(12,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_31 : verifyLeaf 28 13 p0_31 [0x47459322c9bc22fa1479f0368518c6c274a2c19160e61c76683cf81da40d8545c322e1d9a8f8906c483a8a6a8b8645c3b351f120d890751353d20e0a33051d164c8b26f08be851e7c0da14631b09f28b0645839831d8a0ed2079f03615170c8b8762a3e241b120ea29aa2e19170ec547c4836241d44d4e48,0x7ca323840746c32361f050d8286cad081d164c8b27d0a36851e84e54547359bc160a49c14660a3e4c9b264f1e079f03e091b048c627c70519828f9326c993c781e7c0f8246c123189cb9306c983c781e7c0f8186c0c3615130c89878213c909f020d81069aa2619130f04279213e041b020cd54483828cc1,0x3488ca447ca1bb4a1f088f4266a1336111a934d0745c322e191b0f8906c4834d69a0e8b8645c32361f120d89066ab2a34f0746c32361f120d890731189b34f0746c32361f120d890731189b34f0746c32361f120d89073118a7286899a3840746c32361f050d8286caeba9e840e8b264593e851b5d4da146,0x60c8b075d43e0b05b99203e591b2c8eba97c14360a1b4b3e07459322c9f428da147a1396b0cf5a87ca836541f030e0846c0c3626481f964ecb27e0a3b051d454383ce1a5e6b354aaa695194a8f94376943e151e85cd42e6c2a3526ba0e8b8645c32361f120d89069ad741d170c8b8646c3e241b120cd5754,0x33e07459322c9f428da147a13a67c0e8b264593e851b428f427ca1c33e07459322c9f428da147a13d67c0e8b264593e851b428f4272d201d1] = true := by decide +kernel
def p0_32 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,18),(12,22)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14),(12,15),(12,20),(12,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_32 : verifyLeaf 28 14 p0_32 [0x47d08ba2c99164fa1478d0368518c6c274b3419c38e8b064583c681d8c0d8566a3a2e19170f83076683a8a6acd4745c322e1f060ecd0751353d20e0a33051f422e8b264593e851e340da14631b09f2c5067063a2c19160ec6078d036158a8e8b8645c3b341b060ea29ab151d170c8b87668360c1d44d4e48,0x9e0e8d8745c322e1f060d83069ad3c1d1b0e8b8645c3e0c1b060cd54587359bc160a49c14660a3c681e740f9326c993e091b048c627c70519828f1a079d03e4c9b264f8246c123189cb1a079d03e4c1b260f8386c1c3616684f742744c32261f060d83069acd09ee84e898644c3e0c1b060cd57483828cc1,0x46c32361f050d8286caeba9e340e8b264593e851b5d4da1467cbb23340746c32361f050d8286cac681d164c8b27d0a36851e84e57583808cc0475943e811e808d4046d023d4c8549af83a361d170c8b87c18360c1a6b5f0746c3a2e19170f8306c183355560e0233011d650fa047a0235011b408f5321566,0x43a2c19160f82c16e6680eba97cb236591f050d8286d2c681d164c8b27d0a36851e84e5ac33d6a1f2a0d9507c5c3ba11b170d899a07e593b2c9f828ec1475d5ce0f386979acd52acb5d0746c32361f060d830731189b35d0746c32361f060d830731189b35d0746c32361f060d83073118a72e6899a33407,0xc681d164c8b27d0a36851e84e98d03a2c99164fa146d0a3d09f2e70c681d164c8b27d0a36851e84f58d03a2c99164fa146d0a3d09cb18075d] = true := by decide +kernel
def p0_33 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,18),(12,23)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14),(12,15),(12,20),(12,21),(12,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_33 : verifyLeaf 28 14 p0_33 [0x46d08ba2c99164fa1479d0368518c6c274b871d9a0e8b064583ce81dac0d8566a3a2e19170f8b076e83a8a6acd4745c322e1f160edd0751353d20e0a33051b422e8b264593e851e740da14631b09f2e0c76283a2c19160ed6079d036158a8e8b8645c3b741b160ea29ab151d170c8b876e8362c1d44d4e48,0x9e0c8d8745c322e1f160d8b069ad3c191b0e8b8645c3e2c1b160cd545c7359bc160a49c14660a3c681e740f9326c993e091b048c627c70519828f1a079d03e4c9b264f8246c123189cb1a079d03e4c1b260f8386c1c3616684f742744c32261f060d83069acd09ee84e898644c3e0c1b060cd56483828cc1,0x46c32361f050d8286caeba9f340e8b264593e851b5d4da1467cb323740746c32361f050d8286cae681d164c8b27d0a36851e84e565c3828cc1475943e851e828d4146d0a3d4e8549af832361d170c8b87c58362c1a6b5f0646c3a2e19170f8b06c583355570e0a33051d650fa147a0a35051b428f53a1566,0x43a2c19160f82c16e6e80eba97cb236591f050d8286d2ce81d164c8b27d0a36851e84e5ac33d6a1f2a0d9507c1c39a11b070d89ba07e593b2c9f828ec1475958e0f386979acd52aeb4d0746c32361f160d8b0731189b34d0746c32361f160d8b0731189b34d0746c32361f160d8b073118a72c6899a37407,0xce81d164c8b27d0a36851e84e99d03a2c99164fa146d0a3d09f2c70ce81d164c8b27d0a36851e84f59d03a2c99164fa146d0a3d09cb58075d] = true := by decide +kernel
def p0_34 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,18)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14),(12,15),(12,20),(12,21),(12,22),(12,23)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_34 : verifyLeaf 28 19 p0_34 [0xcfe066f033d0b2542c26819fc0cde067a164a8584f487422da117f08b7845e8543213e7426da137f09b784de8542a53a4cf1d08b6845fc22de117a150c84f5d08b6845fc22de117a150e94e9d08b6845fc22de117a150c84f4d3c740cda067f0337819e8792a161340cfe066f033d0f2542c2724382c131,0x1c36574d4f5207c99364c9f048da6a6c1233e55918203a3219190f8386c1c3656a40f9326c993e091b048fc272aa82890e845b422fe116f08bd0a864274e84db426fe136f09bd0a854a7c99c3a116d08bf845bc22f42a1909cba116d08bf845bc22f42a1d29f3a116d08bf845bc22f42a1909c9a70e819b4,0x834d6ba0e898644c3e661f020d81066aba81a4465223a50dde50f8447a1335099b088d59a683a2619130f9987c0836041a6b4d0744c32261f330f8106c083355941af83a2619130f8106c083988c4d9af83a2619130f8106c083988c4d9af83a2619130f8106c083988c5395344cd18203a3219190f8386c,0x9eb1e07c99364c9f048d8247e1396100e89064483a6a1f0582dcc101f3c8d9e474d4be0e1b070da58f03e4c9b264f8246c123f09cb5867ad43e541b2a0f898724236261b13040fcf276793f071d838eaaa9c1e70d2f359aa55134a8ca5474a1bbca1f0a8f42e6a1736151ab35d0744c32261f330f8106c0,0xd890731189b34f0744c32261f120d89073118a7286899a3840746432321f070d8386cae9a9e840f9326c993e091b4d4d82467ca323840746432321f070d8386cad081f264d9327c1236091f84e545455218f03e4c9b264f8246c123f09d31e07c99364c9f048d8247e13e54e18f03e4c9b264f8246c123f,0x354aaa695194a8e94377943e151e85cd42e6c2a3526ba0e898644c36661f120d89069ad741d130c8986ccc3e241b120cd57543488ca4474a1bbca1f088f4266a1336111a934d0744c32261b330f8906c4834d69a0e898644c36661f120d89066ab2a34f0744c32261f120d890731189b34f0744c32261f12,0x9f048d8247e13a67c0f9326c993e091b048fc27ca1c33e07c99364c9f048d8247e13d67c0f9326c993e091b048fc272d201d120c89074d43e0b05b99203e791b3c8e9a97c1c360e1b4b3e07c99364c9f048d8247e1396b0cf5a87ca836541f030e0846c0c3626481f9e4ecf27e0e3b071d454383ce1a5e6b,0x58d03e4c9b264f8246c123f09caeb070119808e94174943e811e808d4046d02390a935f07ccc3a2619130f8306c1834d6be0f998744c32261f060d83066aaac1c0466023a505d250fa047a0235011b408e42acd3c1f330e898644c3e0c1b060d35a783e661d130c8987c18360c19aa8b0b2433e07c99364c,0x43e541b2a0f8b87742362e1b13340fcf276793f071d838ebab9c1e70d2f359aa5596ba0e898644c3e0c1b060e6231366ba0e898644c3e0c1b060e6231366ba0e898644c3e0c1b060e62314e5cd13346680e8c864643e0e1b070d95d353c681f264d9327c12369a9b048cf97646680e8c864643e0e1b070d9,0x2261f160d8b069ad3c1b330e898644c3e2c1b160cd545c5d218d03e4c9b264f8246c123f09d31a07c99364c9f048d8247e13e5ce18d03e4c9b264f8246c123f09eb1a07c99364c9f048d8247e1396300e9a8744832241f0582dccd01d352f9e46cf23e0e1b070da58d03e4c9b264f8246c123f09cb5867ad,0x6cae9a9f340f9326c993e091b4d4d82467cb323740746432321f070d8386cae681f264d9327c1236091f84e565c3828cc1474a0ba4a1f428f4146a0a36851e8549af836661d130c8987c58362c1a6b5f06ccc3a2619130f8b06c583355570e0a33051d282e9287d0a3d051a828da147a15669e0d998744c3,0xe6e80e9a97cf236791f070d8386d2ce81f264d9327c1236091f84e5ac33d6a1f2a0d9507c1c39a11b070d89ba07e793b3c9f838ec1c75958e0f386979acd52aeb4d0744c32261f160d8b0731189b34d0744c32261f160d8b0731189b34d0744c32261f160d8b073118a72c6899a3740746432321f070d838,0x27c0a36051e854272c081f164d8b272ea7e051b028f42a13e6040f8b26c5939753f028d8147a1509c9e70a291743c964a85854607058292ce81f264d9327c1236091f84e99d03e4c9b264f8246c123f09f2c70ce81f264d9327c1236091f84f59d03e4c9b264f8246c123f09cb58074d43a2419120f82c16,0xf42a13e6340e5d4fc59362c9f028d8147a1509c9e70d0f2592a16159818903e2c9b164f8146c0a3d0a84f98903e2c9b164f8146c0a3d0a84e58903e2c9b164e5d4fc0a36051e85427cc481f164d8b272ea7e051b028f42a1393ce14522e8792c950b0aac0c081f164d8b27c0a36051e85427cc081f164d8b,0x986a61ad0d0f2592a1616740f9b26cd93e0d1b068d43a13e6740f9b26cd93e0d1b068d43a1396740edd4fcd9366c9f068d8346a1d09f33a076ea7e6c9b364f8346c1a350e84e4f385d81a1e4b2542c2c681f164d8b27c0a36051e85427cc681f164d8b27c0a36051e854272c681cba9f8b26c593e051b028,0x6d093f849bc24f82c16a7421da10ff0877843e8792c950b332d0e805b402fe016f00bd445aa22fa26ce805b402fe016f00bd445aa22fa26c3019c80cc4067a8335419e6772ccd9a26689b43a016d00bf805bc02f5116a88be8a73a016d00bf805bc02f5116a88be8a70c06720331019ea0cd506799dcb336,0x3a12] = true := by decide +kernel
def p0_35 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,20)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14),(12,15),(12,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_35 : verifyLeaf 28 13 p0_35 [0xc19060ede075f0368119c9aa8aa811e074a0ba0c99064e4257d023ca45b408d43213a2784e86864343f815f220ebc26c8834971a0d8d07c8c3a211b230d84f5023c0e9417419320c9c84afa047948b6811a86427c4f09d050c8287f02be441d784d910692e141b0a0f918744236461b09ca0a291782c131,0xf408ebe06d023988c64274df03d064c8327d023af81b408e6231909d1e70d211d060c83075f03e061b030d95de13a2619130e6f07c6636331b05295646908e83064183af81f030d8186cadf09d130c8987c0836041f04d4e6633331d130c8987cc836641f058294b819d060c83076f03af81b408cf57033a,0xdfc26f212794934849f0582cae4b2743cd66a85858503286e94374943e151e526f42e6a1736151925593c23a211cb08f5226a913d0a85955e139d09ea4ad5257c160a4aea0650dd286e9287c223ca4de84cd4266c22324ab2784744238611ea44d5227a150b2abc271a13d495aa4af82c1495941419320c9,0xa0235011b408e43315e44a4fa047a0235011b408e4331595290e2407a083ca49f044d8226a0836e4948e94971283e021e818d40c6c043695d611293e811e808d4046d02390cc565184bcc15a60ae5241e4b259925278943e819d40cfc160a4a4b0d2a9545d0836841fc20f20479423d491aa48d2046d4684,0x44a4fa047] = true := by decide +kernel
def p0_36 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,21)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14),(12,15),(12,18),(12,20)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_36 : verifyLeaf 28 13 p0_36 [0xc19060efe074f0368119c9aa0a2a13e074a0ba0c99064c4257d023ca45b408d43213a2f84e868643437815f320efc26cc834971a0d8d07ccc3b211b330d84f5427c0e9417419320c9884afa047948b6811a86427c5f09d050c8286f02be641df84d990692e141b0a0f998764236661b09ca8a291782c131,0xf408e9e06d023988c64274cf03d064c8327d023a781b408e6231909d1e70c211d060c83074f03e261b130d95fe13a2619130e7f07c4636231b05294646108e83064183a781f130d8986cacf09d130c8987c4836241f04d4e4633231d130c8987c8836441f058294b819d060c83077f03a781b408cf57033a,0xdbc26f212794934849f0582cae4b2743cd66a85858543286e94374943e151e526f42e6a1736151925497c23b211cb08f5226a913d0a85957e139d09ea4ad5257c160a4aea8650dd286e9287c223ca4de84cd4266c22324a92f84764238611ea44d5227a150b2afc271a13d495aa4af82c1495951419320c9,0xa0a35051b428f43715e44a4fa147a0a35051b428f4371595290e2407a283ca49f144d8a26a2836e4948e94971283e0a1e838d41c6c143695d611293e851e828d4146d0a3d0dc565184bcc15a60ae5241e4b259925278943e839d41cfc160a4a4b0d2a9555d0836841bc20f20479423d491aa48d2046d4684,0x44a4fa147] = true := by decide +kernel
def p0_37 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23),(12,22)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14),(12,15),(12,18),(12,20),(12,21)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_37 : verifyLeaf 28 13 p0_37 [0xd0a85951e13ad09ea4ad5257c160a4a8b04681d282ec257419320c9f408f2916d02350c84e89a13e815d0d0c8687c983ad09b260d25c6836341f270e9846c9c3613d608d03a505d84ae83264193e811e522da046a1909f13427d02ba0a19050f93075a1364c1a4b8506c283e4e1d308d9386c272c382c131,0x44c32261f360d9b07c160a52e067418320c1db40eba06d0233d5c0ce83064183b681d740da046726ae2eb03205c4a4fa047948bd011a808da046a998c854934239211d308f5226a913d0a85953e13ad09ea4ad5257c160a4aab03205c4a4fa047948bd011a808da046a998c855934238211d308f5226a913,0x4f84dbc26f212794934849f0582cae4b2743cd66a85858585064c8327d023ae81b408e6231909d3740f419320c9f408eba06d023988c6427479c26847418320c1d740f8386c1c3657684e898644c39b41f1b8d8dc6c14a5d913423a0c19060eba07c1c360e1b2b742744c32261f060d8307c13539b8ccdc7,0xa047a0235011b408e43315644a4fa047a0235011b408e4331515290e2407a083ca49f044d8226a0836e4948e94971283e021e818d40c6c0436955411293e811e808d4046d02390cc545084bcc15a60ae5241e4b259925278943e819d40cfc160a4a4a0d2a9565d083f841bc20f20479423d491aa48d2046d,0x44a4f] = true := by decide +kernel
def p0_38 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,11),(16,20),(16,21),(17,22),(17,23)], x0 ++ [(7,8),(16,14),(16,15),(17,14),(17,15),(17,20),(17,21),(12,14),(12,15),(12,18),(12,20),(12,21),(12,22)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_38 : verifyLeaf 28 20 p0_38 [0x1654784ef427a93b549df058292a2e13a064a0b3095d164c8b27d0a3ca45b428c43a13a2e84da077434321a1f360ef426cd834971a0d8d07cdc3b611b370d84f5c2740c9416612ba2c99164fa147948b6851887427c5d09b40ee82864143e6c1de84d9b0692e141b0a0f9b876c2366e1b09cb8b98382c131,0xc8987c98364c1f0582943819d060c83077d03a681b428cf47033a0c19060efa074d0368519c9ab0b2e0c8175293e851e522f4146a0a36851aa6e3a1525d08e48476c23d499aa4cf42a1654f84ef427a93b549df058292aae0c8175293e851e522f4146a0a36851aa6e3a1565d08e08476c23d499aa4cf42a,0x36f09bc849e524d2127c160b2b92c9d0f359aa1616171459322c9f428e9a06d0a3988c74274cd03d164c8b27d0a3a681b428e6231d09d1e70ba11d160c8b074d03e2e1b170d95fa13a2619130e7d07c4e36271b05296645d08e8b064583a681f170d8b86cacd09d1b0c8d87c58362c1f04d4e4e33271d130,0xe828d4146d0a3d0dc5595293e851e828d4146d0a3d0dc5444a43a901e8a0f2927c5136289a8a0db9a5232525d4a0f8287a0e35071b050da555054a4fa147a0a35051b428f4371514212f3056982b9490792c9666949ea50fa0e75073f05829292834aa55d3420fe106f083c811e508f5246a9234811b53e1,0x675128f05a29cb019980ce40662033a894782d13562a2d151770633831cc18c60c7a1e4b25a9334580ccc06720331019d44a3c1689aac06660339019880cfa351289b1151770633831cc18c60c75964b72668b019980ce40662033e8d44a2d14d581ccc0e720731039f05829279a1c90e0b04c55293e851,0x81cea251e0b453960733039c81cc40e75128f05a26acd45a6a2ee1c670e398718c38f43c964b52668b039981ce40e62073a894782d135581ccc0e720731039f46a2513626a2ee1c670e398718c38eb3c96e4cd160733039c81cc40e7d1a8945a29ab019980ce40662033e0b0524e343d2160333019c80cc4,0x4109d0e8c8747c0836041f45a26ac109a084e874643a3e041b020fa2d14e67c0ea6878f034781f260d9307e06378799d2a98c109a084e874643a3e041b020fa2d13555d0f1e068f03a2c19160ec0c6f0b3e8319f2ae878f034781d160c8b0760637859f418ce55344cd14522f058292a242c0e6607390398,0x5a26ac909a484e874643a3e241b120fa2d14e63c0ea6879f034f81f260d9306f0f3f0319d2898c909a484e874643a3e241b120fa2d13555d0f3e069f03a2c19160de1676063e8319f2ae879f034f81d160c8b06f0b3b031f418ce54344cd14522f058292aa4304268213a1d190e8f8106c083e8b45398213,0xe8f8306c183e8b45399d03a9a1e340d1a07e0637879f260d930674ba630c268613a1d190e8f8306c183e8b44d55743c681a340ec0c6f0b3a2c19160fa0c67caba1e340d1a0760637859d160c8b07d063395cd13347058292b24324269213a1d190e8f8906c483e8b453992134909d0e8c8747c4836241f4,0x6340ea6879d034e81fc3cfc1c7c98364c19d2c98cb09a584e8f4647a3e2c1b160da3d13555d0f3a069d03f859d838e8b064583e8719f2ae879d034e81fc2cec1c7458322c1f438ce56344cd17487058292c309a184e874643a3e0c1b060fa2d14e6184d0c2743a321d1f060d8307d1689ab0c268613a1d19,0x799c3cf9b06cd83f845a3c0f627ca2638306c183a0c19060eb2076903527060d8307418320c1d640ed206a4b2838306c183a0c19060eb2076903a2915495503d3133438d1c160a4b2c269613a3d191e8f8b06c58368f453996134b09d1e8c8f47c58362c1b47a26acb09a584e8f4647a3e2c1b160da3d14e,0x117458322c1e40acf96347c2cde16770b33859d160c8b07f08b7845e40acf95347c2cde16770b33859d160c8b07f08b7845e40acf9434745a35128a71e1e770f33879b422f9b06cd834e81ec4f974c3c3cee1e670f3e845f360d9b068d03d89f2c987879dc3cce1e7cd8366c1bc22d3e07b13e5530f0f3b8,0x60de1169f03d89d2a987879dc3cce1e7cd8366c1fc22d1e07b13a5131c18360c1d060c83076903ac81a938306c183a0c19060ed2075903525941c18360c1d060c83076903ac81d148aa4aa81c9899a1e68e8b46a251367c2cde16770b33859f422da117458322c1e40acf97347c2cde16770b33859f422da,0x9a3e166f0b3b8599c2cfa116d08ba2c19160f205674b1a3e166f0b3b8599c2ce8b064583f845bc22f205674a9a3e166f0b3b8599c2ce8b064583f845bc22f205674a1a3a2d1a894538f0f3b8799c3cda117cd8366c1a740f6274ba61e1e770f33879f422f9b06cd834681ec4e964c3c3cee1e670f3e6c1b3,0x11d640f4046a02322cc54955058d1e0a37051d828cc1475903d051a828ee2b4f859bc2cee16670b3a2c19160d9b074d033a55615347808dc04760233011d640f4046a02398ad3e166f0b3b8599c2ce8b064583e6c1d340ce945850d1334745a351289b3e166f0b3b8599c2cfa116d08ba2c19160f205674b,0x3a2d1a8944d9d168d44a26cb1a3a2d1a89468a453654d1d168d44a345229b2868e8b46a251367828dc14760a33051d640f4146a0a3b8a93c146e0a3b0519828eb207a0a35051d16e2a4aa82e68f011b808ec0466023ac81e808d404731527808dc047602330] = true := by decide +kernel
def p0_39 : AtlasEntry := (22, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,14)], x0 ++ [(7,8),(10,11)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_39 : verifyLeaf 28 21 p0_39 [0x95c7018e80c6c0632031e2a2d3516baa109b084c84278a034d01d05b9e0c3b061b830cc1878a834d41b2bc18760c370619830f15069a836a6581c063a031b018c80c78a8b4d45aeb0b8e031d018d80c64063c545a6a2d65406360319018f15169a8b594cd1e1b0b84c3d128a6bc36170987a251353d21230,0xf0d85c261e894535e1b0b84c3d1289abc18760c370619830f15069a83627830ec186e0c33061e2a0d3506c4d303c18760c370619830f15069a83a2915899607018e80c6c0632031e2a2d3516baa109b084c84278a034d01905b9e0c3b061b830cc1878a834d41b0bc18760c370619830f15069a836a6581,0x48ec246e1233091e6e4d3727553d54e1aca3f371d9b8dcdc666e3f225ed28dc89684f091d848dc2466123cdc9a6e4eaa7aa1c35947e6e3b371b9b8ccdc7644bda519912d59e123b091b848cc2479b934dc9d54f51386b28fcdc766e3737199b8fc896e44bda51a93c247612370919848f37269b93aa9ea07,0x5d350dd097c063a031b018c80c6b4cdc9a6e4fc247612370919848eaa7ac1c38a87684ba6a19a12f80c7406360319018d999b934dc9f848ec246e1233091d54f57387150fd096e84ba6a1f018e80c6c0632031b1337269b93f091d848dc2466123aa9eac70d651f9b8ecdc6e6e33371ed28ec896644b4678,0x85688423e061e6e0e80c69b832031f230d84e463e041e6e8d3747c883b098534e463e041e6e8d3747c883b0984d59b93e891a6e4da247a13d40e1e1b0f05c26160a4b84a7425361299094fc36170985a872e2a1d350ed096684be031d018d80c640635e66e4d3727e123b091b848cc247553d64e1c543f42,0xd3747ca83b0984d59b93e891a6e4da247a13d50e0341370e19870d18479543e181a550e3096c303a8d85688c23e0e1f018f3706c0634dc1f270d84e4e3e0c1e6e8d3747c983f0b8534e4e3e0c1e6e8d3747c983f0b84d59b93e891a6e4da247a13d44e0341370619830d08479543e081a550e1096c103a8d,0x703b0d45689c23e1e1f018f3706c0634dc1f2f0d84e5e3e1c1e6e8d3747cb83f0b8534e5e3e1c1e6e8d3747cb83f0b84d59b93e891a6e4da247a13d54e03413716198b0d28479543e281a550e5096c503b0d45689423e161e6e0e80c69b832031f2b0d84e563e141e6e8d3747ca83b098534e563e141e6e8,0x30f82cae031d018d80c64063b0f258565e8f86c2e1309aa6689811e344fc38761c39a89b870cc386b16a4c08f1a27e1c3b0e1cd44dc38661c358b2b81c740e360719038fc361d0a856540e360719038fc361d0a8565c067a033b019c80cfa13d3cd1a5e6a94e4341371e198f0d38479543e381a550e7096c,0xe856899e8f86c2e130a6b5687e123b091cdd4dc24661233d5cd1d1f0d85c2613562a0fc18760c370619830f82dc9ba9f360fc837641b84c9b906cc837b13e5db18a8be031d018d80c64063b0f2585ba23c543f831ec18ee0c73063f15a9ba27c541f830ec186e0c33061f0595a6062a0fc18760c3706198,0x39ba9e264d13267c8ae39036c81ba40d9206f420789939ba9a264cf905c747c361709853595434aa1f858ec2c6e16330b1ea14ea3615a5d31d1f0d85c2614d33a2f35169a8be071d038d81c640e3b0e8792b4f0e5d872dc39661cbb098782ba7a63a3e1b0b84c26a4aa1f858ec2c6e16330b1ea14dc351b,0xc64063c545a6a2d99a6422a2f3517c063a031b018c80c78a8b4d45b0b3517c063a031b018c80c78a8b4d45b0a66868d47c36170987a2514d346a3e1b0b84c3d1289a9e90f0d8782e130b0525e1b0f05c2616098bc2e1b098782bce40db206e9036481bd281e264d132737533e5171c81b640dd206c9037a3,0x51c4a3ee51e8cf0c1d860dc3066183a251d728f16169b0b5255114404501e183b0c1b860cc30744a3ae51f912dc896a9523d01e183b0c1b860cc30744a3ae51f912dc897a9523900d1a8f86c2e130f44a29a68d47c36170987a2513522a2f3517c063a031b018c80c78a8b4d45b3115179a8be031d018d80,0x75964b2a668e8b46a3e1b0b84c2514d3cd1e1b0f05c26160a4bc307618370c19860e89475ca3427860ec306e18330c1d128eb94684f0c1d860dc3066183a251d728f16169b0b467860ec306e18330c1d128eb9478b0b4d85a322a0aa02880f0c1d860dc3066183a251d728d09e183b0c1b860cc30744a3ae,0xa0d19860c83468c8a82a80a203c30744a370c1f068d834741a330c19068d09e183a251b860f8346c1a3a0d19860c83468cf0c1d128dc307c1a360d1d068cc30641a35255114404501d168d47c36170984a29ae8b46a3e1b0b84c26ac541a2a0ed447e0c3b061b830cc187c160b511517c063a031b018c80c,0x36015900aeae87713e59a18a834541f830ec186e0c33061f0582d2c545a2a2f80c7406360319018f92c9654cd1d168d47c36170984a26af0c1d128dc307c1a360d1d068cc30641a3427860e8946e183e0d1b068e8346618320d1a13c30744a370c1f068d834741a330c19068d19e183a251b860f8346c1a3,0x18323d1a322a0aa02880a251d860cc307c7a363d1d1e8fc30647a3425128ec3066183e3d1b1e8e8f47e18323d1a328947618330c1f1e8d8f4747a3f0c191e8d4954451011403d31d168d47c36170984a29ae8b46a3e1b0b84c2513562a0d1507e0c3b061b830cc187c160b5323069183ae85f00ae80570b5,0x745a351f0d85c26128a728947618330c1f1e8d8f4747a3f0c191e8d0944a3b0c19860f8f46c7a3a3d1f860c8f4684a251d860cc307c7a363d1d1e8fc30647a3465128ec3066183e3d1b1e8e8f47e] = true := by decide +kernel
def p0_40 : AtlasEntry := (22, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,15)], x0 ++ [(7,8),(10,11),(12,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_40 : verifyLeaf 28 21 p0_40 [0x95c7018e80c6c0632031a2a2f3516baa109b084c84268a03cd01d05b9e0c3b061b830cc1868a83cd41b2bc18760c370619830d15079a836a6581c063a031b018c80c68a8bcd45aeb0b8e031d018d80c640634545e6a2d65406360319018d15179a8b594cd1e1b0b84c251e8a6bc36170984a3d1353921230,0xf0d85c26128f4535e1b0b84c251e89abc18760c370619830d15079a83627830ec186e0c33061a2a0f3506c4d303c18760c370619830d15079a83a2915899607018e80c6c0632031a2a2f3516baa109b084c84268a03cd01905b9e0c3b061b830cc1868a83cd41b0bc18760c370619830d15079a836a6581,0x78ec3c6e1e330f1e764d3b27753d54e1b4a3f371d9b8dcdc666e3f225eb28dc89684f0f1d878dc3c661e3cec9a764eea7aa1c36947e6e3b371b9b8ccdc7644bd6519912d59e1e3b0f1b878cc3c79d934ec9dd4f51386d28fcdc766e3737199b8fc896e44bd651a93c3c761e370f19878f3b269d93ba9ea07,0x5f350dd097c063a031b018c80c6b4cec9a764fc3c761e370f19878eea7ac1c28a87684be6a19a12f80c7406360319018d999d934ec9f878ec3c6e1e330f1dd4f57385150fd096e84be6a1f018e80c6c0632031b133b269d93f0f1d878dc3c661e3ba9eac70da51f9b8ecdc6e6e33371eb28ec896644b4678,0x85688423e061e6e0e81c69b832071b230d846463e041e6e8d3746c883b0985346463e041e6e8d3746c883b0984d59b93e891a6e4da247a13940f1e1b0f05c26160a4b84a7425361299094fc36170985a872a2a1f350ed096684be031d018d80c640635e6764d3b27e1e3b0f1b878cc3c7753d64e14543f42,0xd3746ca83b0984d59b93e891a6e4da247a13950f0341370e19870d18479d43e181a750e3096c303a8f85688c23e0e1f038f3706c0e34dc1b270d8464e3e0c1e6e8d3746c983f0b853464e3e0c1e6e8d3746c983f0b84d59b93e891a6e4da247a13944f0341370619830d08479d43e081a750e1096c103a8f,0x703f0d45689c23e1e1f038f3706c0e34dc1b2f0d8465e3e1c1e6e8d3746cb83f0b853465e3e1c1e6e8d3746cb83f0b84d59b93e891a6e4da247a13954f03413716198b0d28479d43e281a750e5096c503f0d45689423e161e6e0e81c69b832071b2b0d846563e141e6e8d3746ca83b0985346563e141e6e8,0x70d82cae071d038d81c640e3f0b2585e5e8f86c2e1309aa6689811e344fc18760c38a89b830cc186b16a4c08f1a27e0c3b061c544dc18660c358b2b80c7406360319018ec3e1d0a8565406360319018ec3e1d0a8565c0e7a073b039c81cfa13938d1a566a94f4341371e198f0d38479d43e381a750e7096c,0xe856899e8f86c2e130a6b5687e123b091cdd4dc2466123395cd1d1f0d85c2613566a0fc38761c370e19870d82dc9ba9f360fc837641b84c9b906cc837b13a5db19a8be071d038d81c640e3f0b2585ba23cd43f871ec38ee1c730e3b15a9ba27cd41f870ec386e1c330e1b0595a6066a0fc38761c370e198,0x39ba9e264d1326748ae39036c81ba40d9206f420789939ba9a264ce905c747c36170985359d434ea1f878ec3c6e1e330f1aa14ea3e15a5d31d1f0d85c2614d33a2f15168a8be031d018d80c64063f0e8592b4f065d832dc19660cbb098782ba7263a3e1b0b84c26a4ea1f878ec3c6e1e330f1aa14cc351f,0xc640634545e6a2d99a6426a2f1517c063a031b018c80c68a8bcd45b0b1517c063a031b018c80c68a8bcd45b0a66868d47c36170984a3d14d346a3e1b0b84c251e89a9c90f0d8782e130b0525e1b0f05c2616098bc2e1b098782bce40db206e9036481bd281e264d132737533a5171c81b640dd206c9037a3,0x51dca3e251e8cf0c1d860dc3066183a251d728d16179b0b5255114404501e183b0c1b860cc30744a3ae51f912dc897a9523d01e183b0c1b860cc30744a3ae51f912dc896a9523900d1a8f86c2e130947a29a68d47c36170984a3d13526a2f1517c063a031b018c80c68a8bcd45b3135178a8be031d018d80,0x759e4b2a668e8b46a3e1b0b84c2514d38d1e1b0f05c26160a4bc307618370c19860e89475ca3427860ec306e18330c1d128eb94684f0c1d860dc3066183a251d728d16179b0b467860ec306e18330c1d128eb9468b0bcd85a322a0aa02880f0c1d860dc3066183a251d728d09e183b0c1b860cc30744a3ae,0xa0d19068cc3068c8a82a80a203c30744a370c1f068d834741a320d19860d09e183a251b860f8346c1a3a0d19068cc3068cf0c1d128dc307c1a360d1d068c834661835255114404501d168d47c36170984a29ae8b46a3e1b0b84c26acd41a6a0ed447e1c3b0e1b870cc387c160b513517c0e3a071b038c81c,0x36015900aeae87713a59a19a834d41f870ec386e1c330e1f0582d2cd45a6a2f81c740e360719038f92c9654cd1d168d47c36170984a26af0c1d128dc307c1a360d1d068c83466183427860e8946e183e0d1b068e834641a330c1a13c30744a370c1f068d834741a320d19860d19e183a251b860f8346c1a3,0x7a3f0c1a322a0aa02880a251d860cc307c7a363d1d1e8c8f47e183425128ec3066183e3d1b1e8e8f4647a3f0c1a328947618330c1f1e8d8f4747a323d1f860d4954451011403931d168d47c36170984a29ae8b46a3e1b0b84c2513566a0d3507e1c3b0e1b870cc387c160b5323069183ae85f00ae80570b5,0x745a351f0d85c26128a728947618330c1f1e8d8f4747a323d1f860d0944a3b0c19860f8f46c7a3a3d191e8fc30684a251d860cc307c7a363d1d1e8c8f47e183465128ec3066183e3d1b1e8e8f464] = true := by decide +kernel
def p0_41 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,22),(12,18),(18,14)], x0 ++ [(7,8),(10,11),(12,14),(12,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_41 : verifyLeaf 28 18 p0_41 [0x1613938c83079da34ed1f260fc2e14d3938c83079da34ed1f260fc2e1356764f87469d9361d1d84f51380d0cdc18660c34211e550f820695438425b040ee3615a2108c81879d83a031a760f918761613918c81079da34ed1f220ec2614d3918c81079da34ed1f220ec261356764f87469d9361d1d84f5038,0xd1d84f55380d0cdc58662c34a11e550f8a0695439425b140ec3715a2508c85879d83a031a760c80c7cac3613958c85079da34ed1f2a0ec2614d3958c85079da34ed1f2a0ec261356764f87469d9361d1d84f54380d0cdc38661c34611e550f860695438c25b0c0ee3615a2308c8387c063cec1a760f93876,0xd62cae071d038d81c640e3f0d8742a1595038d81c640e3f0d8742a1597019e80cec0672033d84f4f346979aa5390d0cdc78663c34e11e550f8e0695439c25b1c0ec3715a2708c8787c063cec1b018d3b07cbc3613978c87079da34ed1f2e0fc2e14d3978c87079da34ed1f2e0fc2e1356764f87469d9361,0x6e41b320dec4f976c22a2f80c7406360319018ec3c9617688d150fe0c7b063b831cc18fc56a7689d1507e0c3b061b830cc187c16569808a83f061d830dc18660c3e0b2b80c7406360319018ec3c961594a3e1b0b84c26a99a260c78d13f0e1d870e6a26e1c330e1ac5a93063c689f870ec387351370e1987,0xc147c3617098534ce8bcd45a6a2f81c740e360719038ec3a1e4ad3c39761cb70e59872ec26120ae9e9828f86c2e1309a92a87e163b0b1b858cc2c7a87370dc6c3a15a264a3e1b0b84c29a55a1f878ec3c73b5370f19878cf5734147c36170984d48a83f061d830dc18660c3e0b7276a7cd83f20dd906e3b2,0xf0b86c26120af39036c81ba40d9206d4a078f9347c9ced4cf945c7206d9037481b240da8c0e76a78f9347c99f22b8e40db206e9036481b5081e3e4e76a68f933e417051f0d85c2614d6550d2a87e163b0b1b858cc2c7a873b8d856974] = true := by decide +kernel
def p0_42 : AtlasEntry := (23, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,22),(12,18),(18,15)], x0 ++ [(7,8),(10,11),(12,14),(12,15),(18,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_42 : verifyLeaf 28 18 p0_42 [0x1611938c83079da34ed1b260fc2e14d1938c83079da34ed1b260fc2e1356764f87469d9361d1d84e513c0d0cdc18660c34211e750f82069d438425b040ee3e15a2108c81879d83a071a760d9187e1611918c81079da34ed1b220ec2614d1918c81079da34ed1b220ec261356764f87469d9361d1d84e503c,0xd1d84e553c0d0cdc58662c34a11e750f8a069d439425b140fc3715a2508c85879d83a071a760c81c6cac3611958c85079da34ed1b2a0ec2614d1958c85079da34ed1b2a0ec261356764f87469d9361d1d84e543c0d0cdc38661c34611e750f86069d438c25b0c0ee3e15a2308c8387c0e3cec1a760d9387e,0xd62cae031d018d80c64063b0f8742a1595018d80c64063b0f8742a1597039e81cec0e72073d84e4e346959aa53d0d0cdc78663c34e11e750f8e069d439c25b1c0fc3715a2708c8787c0e3cec1b038d3b06cbc3611978c87079da34ed1b2e0fc2e14d1978c87079da34ed1b2e0fc2e1356764f87469d9361,0x6e41b320dec4e976c26a2f81c740e360719038fc2c9617688d350fe1c7b0e3b871cc38ec56a7689d3507e1c3b0e1b870cc386c16569809a83f0e1d870dc38661c360b2b81c740e360719038fc2c961794a3e1b0b84c26a99a260c78d13f061d830e2a26e0c33061ac5a93063c689f830ec18715137061983,0xc147c3617098534ce8bc545a2a2f80c7406360319018fc3a164ad3c19760cb70659832ec26120ae9c9828f86c2e1309a93a87e1e3b0f1b878cc3c6a87330dc7c3a15a264a3e1b0b84c29a55a1f878ec3c73b5370f19878ce5734147c36170984d49a83f0e1d870dc38661c360b7276a7cd83f20dd906e3b2,0xf0b86c26120af39036c81ba40d9206d4a078f9347c9ced4ce945c7206d9037481b240da8c0e76a78f9347c99d22b8e40db206e9036481b5081e3e4e76a68f933a417051f0d85c2614d6750d3a87e1e3b0f1b878cc3c6a873b8f856974] = true := by decide +kernel
def p0_43 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,22),(12,18),(18,23),(13,14)], x0 ++ [(7,8),(10,11),(12,14),(12,15),(18,14),(18,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_43 : verifyLeaf 28 11 p0_43 [0xb0bc18760c370619830f15069a836a658195c7018e80c6c0632031e2a2d3516baa109b084c84278a034d01f05b9e0c3b061b830cc1878a834d41b2bc18760c370619830f15069a836a6581c063a031b018c80c78a8b4d45aeb0b87a62668e031d018d80c64063d0f2592a1595018d80c64063d0f2592a159,0x187c160b330c8c545f018e80c6c0632031f2592bac2e37516ba8be8f86c2e130a6bc18760c370619830f15069a83627830ec186e0c33061e2a0d3506c4d303c18760c370619830f15069a83e2b15899607018e80c6c0632031e2a2d3516baa109b084c84278a034d01b05b9e0c3b061b830cc1878a834d41,0xa031b018c80c78a8b4d45af30b8dd4daea6fa3e1b0b84c26a7a637516ba8be8f86c2e130a6b1517c063a031b018c80c7c964af31507e0c3b061b830cc187c160b131507e0c3b061b830cc187c160b132c0cae31517c063a031b018c80c7c964aeb1507e0c3b061b830cc187c160b331507e0c3b061b830cc,0x315168a8be031d018d80c64063e4b2542bcc545a2a2f80c7406360319018f92c950af30b8dd45aea2fa3e1b0b84c29acd45a2a2f80c7406360319018f15169a8b5e66a2d1517c063] = true := by decide +kernel
def p0_44 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,22),(12,18),(18,23)], x0 ++ [(7,8),(10,11),(12,14),(12,15),(18,14),(18,15),(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_44 : verifyLeaf 28 23 p0_44 [0x61d830dc18660c34541e6a0da99606571c063a031b018c80c68a8bcd45aea8426c2132109a280f3407c16e7830ec186e0c33061a2a0f3506caf061d830dc18660c34541e6a0da99607018e80c6c0632031a2a2f3516bac2e1c9899a381c740e360719038f43c964a856540e360719038f43c964a8564f34,0x582ccc3233517c0e3a071b038c81c7c964aeb0b8dd45aea2fa3e1b0b84c29af061d830dc18660c34541e6a0d89e0c3b061b830cc1868a83cd41b134c0f061d830dc18660c34541e6a0f8ac5626581c063a031b018c80c68a8bcd45aea8426c2132109a280f3406c16e7830ec186e0c33061a2a0f3506c2f,0x6c0632031a2a2f3516bcc2e37536ba9be8f86c2e1309a9c98dd45aea2fa3e1b0b84c29acd45f038e81c6c0e32071f2592bccd41f870ec386e1c330e1f0582c4cd41f870ec386e1c330e1f0582c4cb032b8cd45f038e81c6c0e32071f2592bacd41f870ec386e1c330e1f0582cccd41f870ec386e1c330e1f,0xc0632031f2592bacae11517c063a031b018c80c7c964acb80c7406360319018f92c9593931334744a3e1b0b84c26acd45a6a2f81c740e360719038f92c950af335169a8be071d038d81c640e3e4b2542bcc2e37516ba8be8f86c2e130a6b15169a8be031d018d80c640634545e6a2d798a8b4d45f018e80c,0xc740e360719038f92c9597038e81c6c0e32071f2592b27a611517c063a031b018c80c7c964af11507e0c3b061b830cc187c160b311507e0c3b061b830cc187c160b334c8d2e11517c063a031b018c80c7c964ae91507e0c3b061b830cc187c160b511507e0c3b061b830cc187c160b532d04545f018e80c6,0xa07079c3a251f0d85c2614d26a2f81c740e360719038f92c95e26a0fc38761c370e19870f82c16626a0fc38761c370e19870f82c1666991a5c26a2f81c740e360719038f92c95d26a0fc38761c370e19870f82c16a26a0fc38761c370e19870f82c16a65a09a8be071d038d81c640e3e4b257595c26a2f81,0xec2615918b0f2d069683ad45d84c2b2a1c24221d8dc743994c9f264263213d809dc04f642791d8a12a78f0e19870eb51796834b41d84c2b230e1d6a2f2d069683b09856513848443b1b8e8732993e6ea2d7517b42bba15ed4af3a9d4250f1e0c33061e5a0eb5169683b09856460c3cb41d6a2d2d076130ac,0x951792834941f856913c6108fc18660c3c941d2a2d2507e15a40f1b1b8e86c272908876371d0e65327c99098c84f60277013d909e47628489e3c78663c3cb41d6a2d2d076130ac8c7879683ad45a5a0ec2615954e12110ec6e3a1cca64f9ba8b5d45ed0aee857b52bcea750903c78b0cc58796834b41d6a2,0x834541e657985851a1168784c3c120b5308478a83cd41a2a0d3506b4c211e2a0f35068a834d41e657985855a18423c541e6a0d15069a835a6108f15079a834541a6a0f32bcc2c22d083436371d0d84f59c23f1e198f0f25074a8b4941f856953c6508fc58662c3c941a4a0e9517e15a50f18c23f0e19870e,0xb8e86c389449ea27010ec6e3a1b0e25127c10ec6e3a1b0e653274a1e10847e0c33061e150d0a87084b30b2565b1b8e86c389449ea070f098782416a784c3c120b5328478a83cd41a2a0d3506b4ca11e2a0f35068a834d41e657985855a1468784c3c120b5328479a83c541a6a0d1506b4ca11e6a0f15069a,0xe1e4ad2078d8dc74361392708fc78663c3caa1a550e709661b0ad36371d0d8732993d54e1b1b8e86c27210ec6e3a1b09d043b1b8e86c2894c9f2a704a11f8b0cc587854342a1ca12cc2c9596c6e3a1b0e25127aa1c043b1b8e86c27410ec6e3a1b0e65127ca1c11847e1c330e1e150d0a87184b30b2565b1,0xf80c7406360319018f92c95a66e4d37278f43f091d848dc246612310c84f9a5862a2d1517c063a031b018c80c7c964acba251f0d85c2614d3931d128f86c2e1309ab6371d0d84f994234a11f8b0cc5878d4346a1b8792b4a1e318468c23f0e19870f1a868d4370f256913c6108d0847e0c33061e350d1a86,0x2213a3ce11587808dc04760233011e2e4d1727a1b0884e9e0237011d808cc0478b939753a2e4f4361109d1e7082c3a251f0d85c2614d66a2d3517c0e3a071b038c81c7c964ad337269b93c3a1f848ec246e12330918864274d2c335169a8be071d038d81c640e3e4b2564f4c744a3e1b0b84c29ac545a2a2,0xb09d1e70c2c3c046e023b0119808f17268b93d0d844274f011b808ec0466023c5c9cba9d1727a1b0884e8f385561e0237011d808cc0478b9345c9e86c2213a7808dc04760233011e2e4d17272ea7d0d84427479c28b0f011b808ec0466023c5c9a2e4f4361109d3c046e023b0119808e5d4f8b9345c9e86c,0xe4b2569c964ad34b0c5c9a2e4f1687e023b011b808cc04621b09d317268b939753e2d0fc047602370119808c43613a3ce195862e4d17278343f011d808dc046602310d84e98b9345c9cba9f0687e023b011b808cc04621] = true := by decide +kernel
def p0_45 : AtlasEntry := (24, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,22),(12,23),(18,14)], x0 ++ [(7,8),(10,11),(12,14),(12,15),(12,18)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_45 : verifyLeaf 28 12 p0_45 [0x6638360d1a13c7074ca371c1f068e834641a331c1b068d19e383a651b8e0f834741a320d198e0d8346a4aa228808a03a35128f86c2e130b4535d1a8947c36170984d5ea23c541a2a0fc18760c370619830f82c16a22a2f80c7406360319018eb2c9654cd1d1a8947c36170985a29a79a3c361e0b84c2c149,0x5a58a8b4545f018e80c6c0632031f2592ca99a3a35128f86c2e130b44d5e383a651b8e0f834741a320d198e0d834684f1c1d328dc707c1a3a0d19068cc706c1a34278e0e9946e383e0d1d068c8346638360d1a33c7074ca371c1f068e834641a331c1b068d19150550144078e0e9946e383e0d1d068c834,0x8f4684a651d8e0cc707c7a3a3d191e8fc706c7a3465328ec7066383e3d1d1e8c8f47e38363d1a92a88a2022807a63a35128f86c2e130b4535d1a8947c36170985a26ac541a2a0fc18760c370619830f82c16a5742f23069183e015d00ae1ea6c02b2015d5d0ee27cc34315068a83f061d830dc18660c3e0b,0xe8d44a3e1b0b84c2d14e5328ec7066383e3d1d1e8c8f47e38363d1a129947638331c1f1e8e8f4647a3f1c1b1e8d094ca3b1c198e0f8f4747a323d1f8e0d8f468ca651d8e0cc707c7a3a3d191e8fc706c7a346454154051014ca3b1c198e0f8f4747a323d1f8e0d] = true := by decide +kernel
def p0_46 : AtlasEntry := (25, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,22),(12,23),(18,24),(18,15)], x0 ++ [(7,8),(10,11),(12,14),(12,15),(12,18),(18,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_46 : verifyLeaf 28 11 p0_46 [0xcf06c1a3a0d19068f834667834279e0eb946e78360d1d068c8347c1a333c1a33cf075ca373c1b068e834641a3e0d199e0d495445101140346a251f0d85c261e8a69a35128f86c2e1309a9d4479a834d41f870ec386e1c330e1f0582d44d45f038e81c6c0e32071d6792ca99a1a35128f86c2e130f4534e34,0xb0e1b870cc387c160b4b35169a8be071d038d81c640e3e4b2595334346a251f0d85c261e89abcf075ca373c1b068e834641a3e0d199e0d09e783ae51b9e0d834741a320d1f068ccf0684f3c1d728dcf06c1a3a0d19068f834667834679e0eb946e78360d1d068c8347c1a333c1a322a0aa02880f3c1d728d,0xe8e8f4647a3e3d1f9e0d095ca3b3c199e0d8f4747a323d1f1e8fcf068cae51d9e0ccf06c7a3a3d191e8f8f47e7835255114404500e4c346a251f0d85c261e8a69a35128f86c2e130f44d59a834d41f870ec386e1c330e1f0582d4ae85e460d2307c02ba015c1d4d8056402baba1dc4e986866a0d3507e1c3,0xd1a8947c36170987a29cae51d9e0ccf06c7a3a3d191e8f8f47e783425728ecf06678363d1d1e8c8f47c7a3f3c1a12b947678333c1b1e8e8f4647a3e3d1f9e0d195ca3b3c199e0d8f4747a323d1f1e8fcf068c8a82a80a202b947678333c1b1] = true := by decide +kernel
def p0_47 : AtlasEntry := (26, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,22),(12,23),(18,24),(18,25),(13,14)], x0 ++ [(7,8),(10,11),(12,14),(12,15),(12,18),(18,14),(18,15)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_47 : verifyLeaf 28 16 p0_47 [0x8999c4cf37069b83aa9eaa70d641f068d834741a320d1f912f6906e44b427c4cde26771333899e6e0d3707553d50e1ac83e0d1b068e834641a3b225ed20cc896acf899bc4cee2667133cdc1a6e0eaa7a89c35907c1a360d1d068c8347e44b7225ed20d49f1337899dc4cce2679b834dc1d54f50383d31334,0x4be031d018d80c640636666e0d3707e263b131b898cc4c7553d60e1c543f425ba12e9a87c063a031b018c80c6b4cdc1a6e0fc54762a3715198a8eaa7ab9c38a87e84b7425d350f80c7406360319018d799b834dc1f888ec446e2233111d54f56386b20f8346c1a3a0d19068f6907644b3225a33e266f133b,0xf2a8695439425d86a2d4a1c38386c1c3a0e19070f2a8695438c25d46c2d489c38186c0c3a0619030f2a8695438425d46c2d481c3a2d1a8947c3617098535c253a129b094c84a7c160d0482d4397150e9a87684b3425f018e80c6c0632031b1337069b83f171d8b8dc5c662e3aa9eb270e2a1d350ed09668,0x6f1307374344c19f20d8e69cb2a869543f0b1d858dc2c66163d429d86a2d4c9c32a869543f0b1d858dc2c66163d429d46c2d4c1c32a869543f0b1d858dc2c66163d429d86a2d4b9c32a869543f0b1d858dc2c66163d429d46c2d4b1c38786c3c3a1e190f0f2a8695439c25d86a2d4a9c38586c2c3a16190b,0x120eb907c1a360d1d068c8347e44b7225aa548f405120eb907c1a360d1d068c8347e44b7225ea548e403d31d168d44a3e1b0b84c29ae8b46a251f0d85c2613578782c1a0905b9a503e50db286e94364a1bc4c1a260e6e867ca3634607ca1b650dd286c94373743c4c1a260cf916c6840f9436ca1ba50d928,0x346c1a3a0d19068d094483ae41f068d834741a320d1a1289075c83e0d1b068e834641a38985dcc2d194483ae41f068d834741a320d1c4c2ee6168c8a82a80a20289075c83e0d1b068e834641a3425120eb907c1a360d1d068c83478a8f4d47a3289075c83e0d1b068e834641a38985dcc2d4954451011405,0x1d168d44a3e1b0b84c29ca241d720f8] = true := by decide +kernel
def p0_48 : AtlasEntry := (26, e0 ++ [(7,12),(8,13),(9,14),(9,15),(10,16),(11,17),(7,18),(8,19),(10,20),(11,21),(12,22),(12,23),(18,24),(18,25)], x0 ++ [(7,8),(10,11),(12,14),(12,15),(12,18),(18,14),(18,15),(13,14)])
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem k0_48 : verifyLeaf 28 18 p0_48 [0x71f3cec1a760eea7aa9c36907c1a360d1d068c8347e44bd641b912d09f1f378f9dc7cce3e79d834ec1dd4f54386d20f8346c1a3a0d19068ec897ac833225ab3e3e6f1f3b8f99c7cf3b069d83ba9ea270da41f068d834741a320d1f912dc897ac83527c7cde3e771f338f9e760d3b07753d40e0e4c4cd0f34,0xc7406360319018d999d834ec1f898ec4c6e2633131dd4f58385150fd096e84be6a1f018e80c6c0632031ad33b069d83f151d8a8dc54662a3ba9eae70a2a1fa12dd097cd43e031d018d80c640635e6760d3b07e223b111b888cc447753d58e1b483e0d1b068e834641a3d641d912cc8968cf8f9bc7cee3e6,0xa1a750e5097e1a8b52878e0e1b070e838641c3cea1a750e309751f0b52278e061b030e818640c3cea1a750e109751f0b52078e8b46a251f0d85c2614d7094e84a6c2532129f05834120b50e54543e6a1da12cd097c063a031b018c80c6c4cec1a760fc5c762e3717198b8eea7ac9c28a87cd43b4259a12f8,0xc1cdd0d13067483619a7acea1a750fc3c761e370f19878d50a7e1a8b53278cea1a750fc3c761e370f19878d50a751f0b53078cea1a750fc3c761e370f19878d50a7e1a8b52e78cea1a750fc3c761e370f19878d50a751f0b52c78e1e1b0f0e878643c3cea1a750e7097e1a8b52a78e161b0b0e858642c3ce,0xae41f068d834741a320d1f912dc897a9523d014483ae41f068d834741a320d1f912dc896a9523900e4c745a35128f86c2e130a6ba2d1a8947c36170984d5e1e0b0682416e6940f9436ca1ba50d9286f130689839ba19d28d8d181f286d94374a1b250dcdd0f130689833a45b1a103e50db286e94364a1bc4,0x68e834641a3425120eb907c1a360d1d068c834684a241d720f8346c1a3a0d19068ee617130b465120eb907c1a360d1d068c8347730b8985a322a0aa02880a241d720f8346c1a3a0d19068d094483ae41f068d834741a320d1a2a3f351e8ca241d720f8346c1a3a0d19068ee617130b52551144045014483,0x9858f50e771b0b52c70e1e1b0f0e878643c3caa1a550e709761b8b52a70e161b0b0e858642c3caa1a550e509761b8b52870e0e1b070e838641c3caa1a550e309771b0b52270e061b030e818640c3caa1a550e109771b0b520707262668e8b46a251f0d85c26135745a35128f86c2e130a7289075c83e0d1b,0x68f839da19f28d85181f286d94374a1b250dced0f1f068f833e45b0a103e50db286e94364a1bc7c1ced0d1f067c83639a72caa1a550fc2c7616370b19858f50e761b8b53270caa1a550fc2c7616370b19858f50e771b0b53070caa1a550fc2c7616370b19858f50e761b8b52e70caa1a550fc2c7616370b1,0x50d3a87e1e3b0f1b878cc3c6a873b8f85a963c70f0d878743c321e1e750d3a87384bf0dc5a953c70b0d858742c32161e750d3a87284bf0dc5a943c7070d838741c320e1e750d3a87184bb8f85a913c7030d818740c32061e750d3a87084bb8f85a903c3d3061e0b0682416e2940f9436ca1ba50d9286f1f0,0xa1b650dd286c94378f8347c1ced0ce946c28c0f9436ca1ba50d9286e76878f8347c19d22d85081f286d94374a1b250de3e0e76868f833a41b0cd3d6750d3a87e1e3b0f1b878cc3c6a873f0dc5a993c6750d3a87e1e3b0f1b878cc3c6a873b8f85a983c6750d3a87e1e3b0f1b878cc3c6a873f0dc5a973c67,0x33b8199c0cf17068b839743ec6e2313a3ce14687c0cde06770333819e2e0d1707b1b88c4e9f0337819dc0cce0672e87c5c1a2e0f6371189d1e708b43e066f033b8199c0cf17068b83d8dc46274f819bc0cee0667033c5c1cba1d1707b1b88c4e8f3841a1d168d44a3e1b0b84c29a30f05834120b714a07c,0xe5d0fe0a3b051b828cc146a1189d1e70bb4306a78b8345c1f808ec046e02330118846274c1a9e2e0d17072e87f011d808dc0466023108c4e8f3859a1f0337819dc0cce0678b8345c1ec6e2313a7c0cde06770333819e2e0e5d0e8b83d8dc4627479c2ad0f819bc0cee0667033c5c1a2e0f6371189d3e066f,0xe8b46a251f0d85c2614e745a35128f86c2e130a71c98e8b46a251f0d85c2613572592d4e4b25a986862d4f17068b83f051d828dc14660a3508c4e98b53c5c1a2e0] = true := by decide +kernel
def a0 : List AtlasEntry := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12,p0_13,p0_14,p0_15,p0_16,p0_17,p0_18,p0_19,p0_20,p0_21,p0_22,p0_23,p0_24,p0_25,p0_26,p0_27,p0_28,p0_29,p0_30,p0_31,p0_32,p0_33,p0_34,p0_35,p0_36,p0_37,p0_38,p0_39,p0_40,p0_41,p0_42,p0_43,p0_44,p0_45,p0_46,p0_47,p0_48]
set_option maxRecDepth 200000 in set_option maxHeartbeats 20000000 in theorem kv0 : verifyCoverRoot a0 28 r0 [0x692281e71a61651240e30a2061020079e60f0d85c261314d24503ce34c2ca2481c61440c20400b38c1b158b45825ad8ac5a2c1294503ce34c2ca2481c61440c2040074503ce34c2ca2481c61440c20400338c0b282071b158b4583319096b62b168b06632129305938140929938140929a3c96490b92c91d,0x8b0483a150b4792c92130483a150b4792c91d5d65544d24503ce34c2ca2481c61440c20401f5d65544d24503ce34c2ca2481c61440c20401b3ce15128f86c2e1309aacaa89a48a079c69859449038c2881840802e79a2a251f0d85c261355544d24503ce34c2ca2481c61440c20401338d1e1b0b84c262a2,0x4037354165544d24503ce34c2ca2481c61440c2040333141c1f0b05c28aa222aa2692281e71a61651240e30a2061020179e88aa89a48a079c69859449038c28818408056722383e160b850544d24503ce34c2ca2481c61440c2040273d01c1f0b05c2829a48a079c69859449038c288184080467201650e,0x3081013d65544d24503ce34c2ca2481c61440c20404b554165544d24503ce34c2ca2481c61440c2040474d4165544d24503ce34c2ca2481c61440c204043494165544d24503ce34c2ca2481c61440c20403f3d4165544d24503ce34c2ca2481c61440c20403b394165544d24503ce34c2ca2481c61440c2,0xa89a48a079c69859449038c288184080c692a2caa89a48a079c69859449038c288184080be7aa2caa89a48a079c69859449038c288184080b672a2caa89a48a079c69859449038c288184080ae6aa2caa89a48a079c69859449038c288184080a662a2a88e0f8582e14559551349140f38d30b2892071851,0xb28920718510308101ed43048c1759551349140f38d30b28920718510308101dcf305d65544d24503ce34c2ca2481c61440c20407338c1c1f0b05c28ab2aa2692281e71a61651240e30a206102037acaa89a48a079c69859449038c288184080d6a2a2caa89a48a079c69859449038c288184080ce9aa2ca,0x1c61440c20409354c1759551349140f38d30b289207185103081023d4305d65544d24503ce34c2ca2481c61440c20408b5d65544d24503ce34c2ca2481c61440c2040875cc1759551349140f38d30b289207185103081020d6305d65544d24503ce34c2ca2481c61440c20407f54c1759551349140f38d30,0x20539c909183c361e0b84c2c1315544d24503ce34c2ca2481c61440c2040a33cc1551349140f38d30b289207185103081027ce3074783b158b45825ae8f0762b168b04a5759551349140f38d30b289207185103081026d759551349140f38d30b289207185103081025d6305d65544d24503ce34c2ca248,0x1e1b0f05c26160a4aeb2aa2692281e71a61651240e30a20610205b9c90f0d8782e130b04c5759551349140f38d30b28920718510308102cd759551349140f38d30b28920718510308102bce34786c3c1709858292b2aa2692281e71a61651240e30a2061020559e90b2aa2692281e71a61651240e30a2061,0x32c2eb2aa2692281e71a61651240e30a206102061b2c2eb2aa2692281e71a61651240e30a20610205f9c68f0d8782e130b052585d65544d24503ce34c2ca2481c61440c2040bb3d2] = true := by decide +kernel
theorem ref0 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (ctx : Context G) (hn : Fintype.card V ≤ 28) (hm : MatchesPat G 12 e0 x0) : False := by
  obtain ⟨f, hinj, hadj, hnadj⟩ := hm
  obtain ⟨pat, hmem, g, ginj, gadj, gnadj⟩ := verifyCoverRoot_sound ctx (by decide) hinj hadj hnadj kv0
  simp only [a0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end W3Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
