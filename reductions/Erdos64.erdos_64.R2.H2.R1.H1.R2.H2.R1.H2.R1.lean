import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
# Structural, Quotient-Spectral, Matching-Subcubic, and Layer-3/4 Reduction for C5-Free 4-Regular Triangles

For any finite 4-regular C4-free C5-free graph containing a triangle with no C8 or C16,
we pass to a connected triangle-containing component H, prove H is bridgeless, has diam >= 4,
contains an induced hole of length >= 6 and an induced P5, lift the target to 5 <= k,
and decompose edges into triangle edges T (a triangular cactus with no internal U-edges and
at most one U-edge between any two T-components) and non-triangle edges U across four branches:
- H1 (bowtie-free, all-triangle): 6-regular girth-5 quotient Q on m >= 39 vertices (3 | |W|,
  117 <= |W|) plus a spanning subcubic matching subgraph QM <= Q with 18*m <= 7 * sum deg(QM)
  forbidding every cycle length r >= 3 with [2*r, 3*r] containing a power of 2;
- H2 (bowtie-free, mixed): connected girth-5 mixed quotient Q on m >= 29 vertices with degrees
  in {4, 6}, 3*|deg=6| + |deg=4| = |W|, no C5 on deg-4 vertices, and 51 <= |W|;
- H3 (bowtie, all-triangle): triangular cactus + leaf triangle + simple T-component quotient
  properties + 51 <= |W|;
- H4 (bowtie, mixed): triangular cactus + leaf triangle + simple T-component quotient
  properties + triangle-free vertex + 49 <= |W|.
-/

namespace W2HoleP5

open SimpleGraph Finset

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- An explicit induced cycle (hole) of length at least `m`. -/
private def HasHoleGe (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (f : Fin k → V),
    m ≤ k ∧
    Function.Injective f ∧
    ∀ i j : Fin k, G.Adj (f i) (f j) ↔
      (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val

/-- An explicit induced `P₅` (five distinct vertices forming an induced path of length 4). -/
private def HasInducedP5 (G : SimpleGraph V) : Prop :=
  ∃ v0 v1 v2 v3 v4 : V,
    [v0, v1, v2, v3, v4].Nodup ∧
    G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
    ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
    ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4

private theorem cycle4 {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · apply Walk.IsPath.mk'
    change [b, c, d, a].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false]
    repeat' apply And.intro
    all_goals grind
  · simp

private lemma hasHoleGe_of_induce {S : Set V} {m : ℕ} (h : HasHoleGe (G.induce S) m) :
    HasHoleGe G m := by
  obtain ⟨k, f, hmk, hinj, hadj⟩ := h
  refine ⟨k, fun i => (f i).val, hmk, Subtype.val_injective.comp hinj, fun i j => hadj i j⟩

/-- A nonempty list of vertices inside `D` forming a walk whose endpoints are adjacent to `x` and `y`. -/
private def GoodPath (G : SimpleGraph V) (D : Set V) (x y : V) (L : List V) : Prop :=
  ∃ hne : L ≠ [],
    (∀ v ∈ L, v ∈ D) ∧
    G.Adj x (L.head hne) ∧
    G.Adj (L.getLast hne) y ∧
    ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]

private lemma exists_goodPath_of_reachable {D : Set V} {x y : V}
    {a b : D} (hxa : G.Adj x a.val) (hby : G.Adj b.val y)
    (hreach : (G.induce D).Reachable a b) :
    ∃ L : List V, GoodPath G D x y L := by
  obtain ⟨p⟩ := hreach
  induction p generalizing x with
  | @nil u =>
    refine ⟨[u.val], List.cons_ne_nil _ _, ?_, hxa, hby, fun i hi => by simp at hi⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    exact hv ▸ u.property
  | @cons u v w huv q ih =>
    obtain ⟨L, hne, hmem, hhead, hlast, hchain⟩ := ih huv hby
    refine ⟨u.val :: L, List.cons_ne_nil _ _, ?_, hxa, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzL
      · exact u.property
      · exact hmem z hzL
    · simpa [List.getLast_cons hne] using hlast
    · intro i hi
      cases i with
      | zero =>
        have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
        change G.Adj u.val L[0]
        rwa [← List.head_eq_getElem_zero hne]
      | succ j =>
        exact hchain j (by simpa using hi)

/-- Any shortest `GoodPath` has no chords, and `x` (resp. `y`) is adjacent only to its first (resp. last) vertex. -/
private lemma shortest_goodPath {D : Set V} {x y : V}
    (hex : ∃ L : List V, GoodPath G D x y L) :
    ∃ L : List V, GoodPath G D x y L ∧
      L.Nodup ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        G.Adj L[i] L[j] → i + 1 = j ∨ j + 1 = i) ∧
      (∀ (i : ℕ) (hi : i < L.length), G.Adj x L[i] → i = 0) ∧
      (∀ (i : ℕ) (hi : i < L.length), G.Adj L[i] y → i + 1 = L.length) := by
  classical
  have hex_len : ∃ n : ℕ, ∃ L : List V, L.length = n ∧ GoodPath G D x y L := by
    obtain ⟨L, hL⟩ := hex
    exact ⟨L.length, L, rfl, hL⟩
  let n := Nat.find hex_len
  obtain ⟨L, hLlen, hGL⟩ := Nat.find_spec hex_len
  have hmin : ∀ L' : List V, GoodPath G D x y L' → L.length ≤ L'.length := by
    intro L' hL'
    rw [hLlen]
    exact Nat.find_min' hex_len ⟨L', rfl, hL'⟩
  obtain ⟨hne, hmem, hhead, hlast, hchain⟩ := hGL
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  -- Helper: no shortcut from x to L[i] for i > 0.
  have hx_only : ∀ (i : ℕ) (hi : i < L.length), G.Adj x L[i] → i = 0 := by
    intro i hi hadj
    by_contra hi0
    let L' := L.drop i
    have hL'_ne : L' ≠ [] := by
      intro hemp
      have := congrArg List.length hemp
      simp [L'] at this
      omega
    have hGL' : GoodPath G D x y L' := by
      refine ⟨hL'_ne, ?_, ?_, ?_, ?_⟩
      · intro v hv; exact hmem v (List.mem_of_mem_drop hv)
      · have : L'.head hL'_ne = L[i] := by
          rw [List.head_eq_getElem_zero]
          simp [L']
        rw [this]; exact hadj
      · have : L'.getLast hL'_ne = L.getLast hne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          simp only [L', List.length_drop, List.getElem_drop]
          congr 1; omega
        rw [this]; exact hlast
      · intro j hj
        simp only [L', List.length_drop] at hj
        simp only [L', List.getElem_drop]
        have := hchain (i + j) (by omega)
        simpa [Nat.add_assoc] using this
    have := hmin L' hGL'
    simp only [L', List.length_drop] at this
    omega
  -- Helper: no shortcut from L[i] to y for i + 1 < L.length.
  have hy_only : ∀ (i : ℕ) (hi : i < L.length), G.Adj L[i] y → i + 1 = L.length := by
    intro i hi hadj
    by_contra hilast
    let L' := L.take (i + 1)
    have hL'_len : L'.length = i + 1 := by simp [L']; omega
    have hL'_ne : L' ≠ [] := by intro hemp; rw [hemp] at hL'_len; simp at hL'_len
    have hGL' : GoodPath G D x y L' := by
      refine ⟨hL'_ne, ?_, ?_, ?_, ?_⟩
      · intro v hv; exact hmem v (List.mem_of_mem_take hv)
      · have : L'.head hL'_ne = L.head hne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          simp [L']
        rw [this]; exact hhead
      · have : L'.getLast hL'_ne = L[i] := by
          rw [List.getLast_eq_getElem]
          simp only [L', List.length_take, List.getElem_take]
          congr 1; omega
        rw [this]; exact hadj
      · intro j hj
        simp only [L', List.getElem_take]
        exact hchain j (by omega)
    have := hmin L' hGL'
    omega
  -- Helper: no forward chord L[i] ~ L[j] with i + 1 < j.
  have hno_chord_lt : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i + 1 < j → ¬ G.Adj L[i] L[j] := by
    intro i j hi hj hij hadj
    let L' := L.take (i + 1) ++ L.drop j
    have hL'_len : L'.length = (i + 1) + (L.length - j) := by
      simp [L']; omega
    have hL'_ne : L' ≠ [] := by intro hemp; rw [hemp] at hL'_len; simp at hL'_len; omega
    have hGL' : GoodPath G D x y L' := by
      refine ⟨hL'_ne, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hmem v (List.mem_of_mem_take h1)
        · exact hmem v (List.mem_of_mem_drop h2)
      · have : L'.head hL'_ne = L.head hne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          simp [L', List.getElem_append_left (by simp; omega : 0 < (L.take (i + 1)).length)]
        rw [this]; exact hhead
      · have hdrop_ne : L.drop j ≠ [] := by
          intro hemp
          have := congrArg List.length hemp
          simp at this; omega
        have : L'.getLast hL'_ne = L.getLast hne := by
          rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_eq_getElem, List.getLast_eq_getElem]
          simp only [List.length_drop, List.getElem_drop]
          congr 1; omega
        rw [this]; exact hlast
      · intro m hm
        have htl : (L.take (i + 1)).length = i + 1 := by simp; omega
        by_cases h1 : m + 1 < i + 1
        · simp only [L', List.getElem_append_left (by omega : m < (L.take (i + 1)).length),
            List.getElem_append_left (by omega : m + 1 < (L.take (i + 1)).length), List.getElem_take]
          exact hchain m (by omega)
        · by_cases h2 : m = i
          · subst h2
            simp only [L', List.getElem_append_left (by omega : m < (L.take (m + 1)).length),
              List.getElem_append_right (by omega : (L.take (m + 1)).length ≤ m + 1),
              List.getElem_take, List.getElem_drop, htl, Nat.sub_self, Nat.add_zero]
            exact hadj
          · have hm_ge : i + 1 ≤ m := by omega
            simp only [L', List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ m),
              List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ m + 1),
              List.getElem_drop, htl]
            have hstep := hchain (j + (m - (i + 1))) (by omega)
            have hidx : L[j + (m + 1 - (i + 1))] = L[j + (m - (i + 1)) + 1] := by congr 1; omega
            rw [hidx]
            exact hstep
    have := hmin L' hGL'
    omega
  -- Helper: L is Nodup (if L[i] = L[j] with i < j, splice out (i, j]).
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    change L[i] = L[j] at heq
    apply Fin.ext
    change i = j
    by_contra hne_ij
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne_ij) (by omega)
    have hlt1 : i + 1 < j := by
      by_contra h
      have hji : j = i + 1 := by omega
      subst hji
      exact (hchain i hj).ne heq
    -- L[i] = L[j] and L[i] ~ L[i+1], wait: L[j-1] ~ L[j] = L[i], so L[i] ~ L[j-1]!
    -- Even simpler: splice L.take (i+1) ++ L.drop (j+1)!
    let L' := L.take (i + 1) ++ L.drop (j + 1)
    have hL'_len : L'.length = (i + 1) + (L.length - (j + 1)) := by simp [L']; omega
    have hL'_ne : L' ≠ [] := by intro hemp; rw [hemp] at hL'_len; simp at hL'_len; omega
    have hGL' : GoodPath G D x y L' := by
      refine ⟨hL'_ne, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hmem v (List.mem_of_mem_take h1)
        · exact hmem v (List.mem_of_mem_drop h2)
      · have : L'.head hL'_ne = L.head hne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          simp [L', List.getElem_append_left (by simp; omega : 0 < (L.take (i + 1)).length)]
        rw [this]; exact hhead
      · by_cases hdrop : L.drop (j + 1) = []
        · have hjlast : j + 1 = L.length := by
            have := congrArg List.length hdrop; simp at this; omega
          have : L'.getLast hL'_ne = L[i] := by
            rw [List.getLast_eq_getElem]
            simp only [L', hdrop, List.append_nil, List.length_take, List.getElem_take]
            congr 1; omega
          rw [this, heq]
          have : L[j] = L.getLast hne := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [this]; exact hlast
        · have hdrop_pos : 0 < (L.drop (j + 1)).length := List.length_pos_of_ne_nil hdrop
          simp only [List.length_drop] at hdrop_pos
          have : L'.getLast hL'_ne = L.getLast hne := by
            rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_eq_getElem, List.getLast_eq_getElem]
            simp only [List.length_drop, List.getElem_drop]
            congr 1; omega
          rw [this]; exact hlast
      · intro m hm
        have htl : (L.take (i + 1)).length = i + 1 := by simp; omega
        by_cases h1 : m + 1 < i + 1
        · simp only [L', List.getElem_append_left (by omega : m < (L.take (i + 1)).length),
            List.getElem_append_left (by omega : m + 1 < (L.take (i + 1)).length), List.getElem_take]
          exact hchain m (by omega)
        · by_cases h2 : m = i
          · subst h2
            simp only [L', List.getElem_append_left (by omega : m < (L.take (m + 1)).length),
              List.getElem_append_right (by omega : (L.take (m + 1)).length ≤ m + 1),
              List.getElem_take, List.getElem_drop, htl, Nat.sub_self, Nat.add_zero]
            rw [heq]
            exact hchain j (by omega)
          · have hm_ge : i + 1 ≤ m := by omega
            simp only [L', List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ m),
              List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ m + 1),
              List.getElem_drop, htl]
            have hstep := hchain (j + 1 + (m - (i + 1))) (by omega)
            have hidx : L[j + 1 + (m + 1 - (i + 1))] = L[j + 1 + (m - (i + 1)) + 1] := by congr 1; omega
            rw [hidx]
            exact hstep
    have := hmin L' hGL'
    omega
  refine ⟨L, ⟨hne, hmem, hhead, hlast, hchain⟩, hnodup, ?_, hx_only, hy_only⟩
  intro i j hi hj hadj
  by_cases hlt : i < j
  · by_cases h1 : i + 1 = j
    · left; exact h1
    · exact (hno_chord_lt i j hi hj (by omega) hadj).elim
  · have hgt : j < i := by
      have hne' : i ≠ j := fun eq => hadj.ne (by subst eq; rfl)
      omega
    by_cases h1 : j + 1 = i
    · right; exact h1
    · exact (hno_chord_lt j i hj hi (by omega) hadj.symm).elim

/-- Dirac's theorem (1961): every finite chordal graph (containing no induced cycle of length ≥ 4)
is either complete or has two non-adjacent simplicial vertices. -/
private theorem dirac_simplicial [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hchordal : ¬ HasHoleGe G 4) :
    (∀ u v : V, u ≠ v → G.Adj u v) ∨
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      (∀ a b, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b) ∧
      (∀ a b, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) := by
  classical
  -- Strong induction on n = Fintype.card V.
  suffices key : ∀ n : ℕ, ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableEq W] [DecidableRel H.Adj],
      Fintype.card W = n → ¬ HasHoleGe H 4 →
      (∀ u v : W, u ≠ v → H.Adj u v) ∨
      ∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧
        (∀ a b, H.Adj u a → H.Adj u b → a ≠ b → H.Adj a b) ∧
        (∀ a b, H.Adj v a → H.Adj v b → a ≠ b → H.Adj a b) by
    exact key (Fintype.card V) V G rfl hchordal
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W H _ _ _ hcard hch
    by_cases hcomp : ∀ u v : W, u ≠ v → H.Adj u v
    · left; exact hcomp
    right
    push Not at hcomp
    obtain ⟨a0, b0, hab0, hnab0⟩ := hcomp
    let Sep (T : Finset W) : Prop :=
      ∃ (ha : a0 ∉ T) (hb : b0 ∉ T),
        ¬ (H.induce {x : W | x ∉ T}).Reachable ⟨a0, ha⟩ ⟨b0, hb⟩
    have hexSep : ∃ T : Finset W, Sep T := by
      let T0 : Finset W := (univ.erase a0).erase b0
      have ha0 : a0 ∉ T0 := by simp [T0, hab0]
      have hb0 : b0 ∉ T0 := by simp [T0]
      refine ⟨T0, ha0, hb0, ?_⟩
      rintro ⟨p⟩
      cases p with
      | nil => exact hab0 rfl
      | @cons _ w _ h _ =>
        have hw : w.val = a0 ∨ w.val = b0 := by
          have hwm := w.property
          simp [T0] at hwm; tauto
        rcases hw with hwa | hwb
        · exact h.ne (Subtype.ext hwa.symm)
        · exact hnab0 (hwb ▸ h)
    let seps : Finset (Finset W) := univ.filter fun T => Sep T
    have hseps_ne : seps.Nonempty := by
      obtain ⟨T, hT⟩ := hexSep
      exact ⟨T, mem_filter.mpr ⟨mem_univ _, hT⟩⟩
    obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image seps Finset.card hseps_ne
    obtain ⟨ha0S, hb0S, hnotreach⟩ := (mem_filter.mp hSmem).2
    have hminS : ∀ T : Finset W, Sep T → S.card ≤ T.card :=
      fun T hT => hSmin T (mem_filter.mpr ⟨mem_univ _, hT⟩)
    let R : Set W := {x | x ∉ S}
    let K := H.induce R
    let A : Set W := {x | ∃ hx : x ∈ R, K.Reachable ⟨a0, ha0S⟩ ⟨x, hx⟩}
    let B : Set W := {x | ∃ hx : x ∈ R, K.Reachable ⟨b0, hb0S⟩ ⟨x, hx⟩}
    have ha0A : a0 ∈ A := ⟨ha0S, Reachable.refl _⟩
    have hb0B : b0 ∈ B := ⟨hb0S, Reachable.refl _⟩
    have hAS : ∀ v ∈ A, v ∉ S := fun v ⟨hv, _⟩ => hv
    have hBS : ∀ v ∈ B, v ∉ S := fun v ⟨hv, _⟩ => hv
    have hAB_disj : ∀ v, v ∈ A → v ∉ B := fun v ⟨hv1, hr1⟩ ⟨_, hr2⟩ =>
      hnotreach (hr1.trans hr2.symm)
    have hAB_noadj : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b := by
      intro a ⟨haR, hra⟩ b ⟨hbR, hrb⟩ hab
      have hkab : K.Reachable ⟨a, haR⟩ ⟨b, hbR⟩ := Adj.reachable hab
      exact hnotreach ((hra.trans hkab).trans hrb.symm)
    -- Claim 1: Every x ∈ S has a neighbour in A and a neighbour in B.
    have hS_nbrs : ∀ x ∈ S, (∃ a ∈ A, H.Adj x a) ∧ (∃ b ∈ B, H.Adj x b) := by
      intro x hxS
      let T := S.erase x
      have hTlt : T.card < S.card := card_erase_lt_of_mem hxS
      have hnotSep : ¬ Sep T := fun h => by have := hminS T h; omega
      let RT : Set W := {y | y ∉ T}
      have haT : a0 ∈ RT := fun h => ha0S (mem_of_mem_erase h)
      have hbT : b0 ∈ RT := fun h => hb0S (mem_of_mem_erase h)
      have hreachT : (H.induce RT).Reachable ⟨a0, haT⟩ ⟨b0, hbT⟩ := by
        by_contra hnr
        exact hnotSep ⟨haT, hbT, hnr⟩
      have walk_hits_x : ∀ {s t : RT} (p : (H.induce RT).Walk s t) (hs : s.val ∈ R) (ht : t.val ∈ R),
          K.Reachable ⟨s.val, hs⟩ ⟨t.val, ht⟩ ∨
          ∃ w : R, K.Reachable ⟨s.val, hs⟩ w ∧ H.Adj x w.val := by
        intro s t p
        induction p with
        | nil => intro hs ht; left; exact Reachable.refl _
        | @cons u v w huv q ih =>
          intro huR hwR
          by_cases hvx : v.val = x
          · right
            refine ⟨⟨u.val, huR⟩, Reachable.refl _, ?_⟩
            exact hvx ▸ huv.symm
          · have hvR : v.val ∈ R := by
              intro hvS
              exact v.property (mem_erase.mpr ⟨hvx, hvS⟩)
            have hstep : K.Reachable ⟨u.val, huR⟩ ⟨v.val, hvR⟩ := Adj.reachable huv
            rcases ih hvR hwR with hreach | ⟨z, hrz, hxz⟩
            · left; exact hstep.trans hreach
            · right; exact ⟨z, hstep.trans hrz, hxz⟩
      obtain ⟨p⟩ := hreachT
      constructor
      · rcases walk_hits_x p ha0S hb0S with h | ⟨w, hrw, hxw⟩
        · exact (hnotreach h).elim
        · exact ⟨w.val, ⟨w.property, hrw⟩, hxw⟩
      · rcases walk_hits_x p.reverse hb0S ha0S with h | ⟨w, hrw, hxw⟩
        · exact (hnotreach h.symm).elim
        · exact ⟨w.val, ⟨w.property, hrw⟩, hxw⟩
    -- Claim 2: S is a clique!
    have hS_clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y := by
      intro x hxS y hyS hxy
      by_contra hnxy
      obtain ⟨⟨ax, ⟨haxR, hrax⟩, hxax⟩, ⟨bx, ⟨hbxR, hrbx⟩, hxbx⟩⟩ := hS_nbrs x hxS
      obtain ⟨⟨ay, ⟨hayR, hray⟩, hyay⟩, ⟨by_, ⟨hbyR, hrby⟩, hyby⟩⟩ := hS_nbrs y hyS
      -- Build a walk in H.induce A from ax to ay, and in H.induce B from by_ to bx.
      have hreachA : (H.induce A).Reachable ⟨ax, haxR, hrax⟩ ⟨ay, hayR, hray⟩ := by
        obtain ⟨q⟩ := hrax.symm.trans hray
        have hmem : ∀ z ∈ q.support, z.val ∈ A := fun z hz =>
          ⟨z.property, hrax.trans (q.takeUntil z hz).reachable⟩
        let wH : H.Walk ax ay := q.map (Embedding.induce R).toHom
        have hwH : ∀ z ∈ wH.support, z ∈ A := by
          intro z hz
          have hsup : wH.support = q.support.map (Embedding.induce R).toHom :=
            Walk.support_map (Embedding.induce R).toHom q
          rw [hsup] at hz
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          exact hmem u hu
        exact ⟨wH.induce A hwH⟩
      have hreachB : (H.induce B).Reachable ⟨by_, hbyR, hrby⟩ ⟨bx, hbxR, hrbx⟩ := by
        obtain ⟨q⟩ := hrby.symm.trans hrbx
        have hmem : ∀ z ∈ q.support, z.val ∈ B := fun z hz =>
          ⟨z.property, hrby.trans (q.takeUntil z hz).reachable⟩
        let wH : H.Walk by_ bx := q.map (Embedding.induce R).toHom
        have hwH : ∀ z ∈ wH.support, z ∈ B := by
          intro z hz
          have hsup : wH.support = q.support.map (Embedding.induce R).toHom :=
            Walk.support_map (Embedding.induce R).toHom q
          rw [hsup] at hz
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          exact hmem u hu
        exact ⟨wH.induce B hwH⟩
      obtain ⟨LA, ⟨hLA_ne, hLA_mem, hLA_head, hLA_last, hLA_chain⟩, hLA_nd, hLA_ch, hLA_x, hLA_y⟩ :=
        shortest_goodPath (exists_goodPath_of_reachable hxax hyay.symm hreachA)
      obtain ⟨LB, ⟨hLB_ne, hLB_mem, hLB_head, hLB_last, hLB_chain⟩, hLB_nd, hLB_ch, hLB_y, hLB_x⟩ :=
        shortest_goodPath (exists_goodPath_of_reachable hyby hxbx.symm hreachB)
      -- Assemble the induced cycle C = x :: (LA ++ (y :: LB)) of length ≥ 4!
      let C : List W := x :: (LA ++ (y :: LB))
      have hLA_pos : 0 < LA.length := List.length_pos_of_ne_nil hLA_ne
      have hLB_pos : 0 < LB.length := List.length_pos_of_ne_nil hLB_ne
      have hClen : C.length = 2 + LA.length + LB.length := by
        simp [C]; omega
      have hCge4 : 4 ≤ C.length := by omega
      -- Show C is Nodup.
      have hC_nd : C.Nodup := by
        have hx_LA : x ∉ LA := fun h => hAS x (hLA_mem x h) hxS
        have hy_LA : y ∉ LA := fun h => hAS y (hLA_mem y h) hyS
        have hx_LB : x ∉ LB := fun h => hBS x (hLB_mem x h) hxS
        have hy_LB : y ∉ LB := fun h => hBS y (hLB_mem y h) hyS
        have hLA_LB : List.Disjoint LA LB := fun z hzA hzB =>
          hAB_disj z (hLA_mem z hzA) (hLB_mem z hzB)
        refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · simp only [List.mem_append, List.mem_cons, not_or]
          exact ⟨hx_LA, hxy, hx_LB⟩
        · rw [List.nodup_append]
          refine ⟨hLA_nd, List.nodup_cons.mpr ⟨hy_LB, hLB_nd⟩, ?_⟩
          intro a ha b hb eq
          subst eq
          rcases List.mem_cons.mp hb with rfl | hbLB
          · exact hy_LA ha
          · exact hLA_LB ha hbLB
      -- Build the Fin C.length → W map and verify the exact adjacency iff!
      let f : Fin C.length → W := fun i => C[i.val]
      have hf_inj : Function.Injective f := List.nodup_iff_injective_getElem.mp hC_nd
      -- Explicit lookup helpers for C[i].
      have hC0 : C[0]'(by omega) = x := rfl
      have hCA : ∀ (t : ℕ) (ht : t < LA.length), C[1 + t]'(by omega) = LA[t] := by
        intro t ht
        have h1t : 1 + t = t + 1 := Nat.add_comm 1 t
        simp only [C, h1t, List.getElem_cons_succ, List.getElem_append_left ht]
      have hCy : C[1 + LA.length]'(by omega) = y := by
        have h1L : 1 + LA.length = LA.length + 1 := Nat.add_comm 1 LA.length
        simp only [C, h1L, List.getElem_cons_succ, List.getElem_append_right (le_refl LA.length),
          Nat.sub_self, List.getElem_cons_zero]
      have hCB : ∀ (t : ℕ) (ht : t < LB.length), C[2 + LA.length + t]'(by omega) = LB[t] := by
        intro t ht
        have hidx : 2 + LA.length + t = (1 + LA.length + t) + 1 := by omega
        simp only [C, hidx, List.getElem_cons_succ]
        rw [List.getElem_append_right (by omega : LA.length ≤ 1 + LA.length + t)]
        have hsub : 1 + LA.length + t - LA.length = t + 1 := by omega
        simp [hsub]
      -- Check adjacency between f i and f j.
      apply hch
      refine ⟨C.length, f, hCge4, hf_inj, ?_⟩
      -- Helper for forward direction: consecutive indices are adjacent.
      have hadj_succ : ∀ i : Fin C.length, H.Adj (f i) (f ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩) := by
        intro ⟨i, hi⟩
        have hmod_lt : (i + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        change H.Adj C[i] (C[(i + 1) % C.length]'hmod_lt)
        by_cases h0 : i = 0
        · subst h0
          have h1 : (C[(0 + 1) % C.length]'hmod_lt) = (C[1 + 0]'(by omega)) := by
            congr 1; rw [Nat.mod_eq_of_lt (by omega)]
          rw [hC0, h1, hCA 0 hLA_pos]
          simpa [List.head_eq_getElem_zero] using hLA_head
        · by_cases hA1 : i < LA.length
          · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            have h1 : C[i] = LA[i - 1] := by
              have := hCA (i - 1) (by omega); simpa [show 1 + (i - 1) = i by omega] using this
            have h2 : C[i + 1] = LA[i] := by
              have := hCA i hA1; simpa [show 1 + i = i + 1 by omega] using this
            rw [h1, h2]
            have := hLA_chain (i - 1) (by omega)
            simpa [show i - 1 + 1 = i by omega] using this
          · by_cases hAlast : i = LA.length
            · subst hAlast
              have hmod : (LA.length + 1) % C.length = 1 + LA.length := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp only [hmod, hCy]
              have h1 : C[LA.length] = LA[LA.length - 1] := by
                have := hCA (LA.length - 1) (by omega)
                simpa [show 1 + (LA.length - 1) = LA.length by omega] using this
              rw [h1]
              simpa [List.getLast_eq_getElem] using hLA_last
            · by_cases hyi : i = 1 + LA.length
              · subst hyi
                have hmod : (1 + LA.length + 1) % C.length = 2 + LA.length + 0 := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                simp only [hmod, hCy, hCB 0 hLB_pos]
                simpa [List.head_eq_getElem_zero] using hLB_head
              · by_cases hB1 : i + 1 < C.length
                · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hB1
                  simp only [hmod]
                  let t := i - (2 + LA.length)
                  have ht : t + 1 < LB.length := by omega
                  have h1 : C[i] = LB[t] := by
                    have := hCB t (by omega); simpa [show 2 + LA.length + t = i by omega] using this
                  have h2 : C[i + 1] = LB[t + 1] := by
                    have := hCB (t + 1) ht; simpa [show 2 + LA.length + (t + 1) = i + 1 by omega] using this
                  rw [h1, h2]
                  exact hLB_chain t ht
                · have hilast : i = C.length - 1 := by omega
                  have hmod : (i + 1) % C.length = 0 := by
                    rw [show i + 1 = C.length by omega, Nat.mod_self]
                  simp only [hmod, hC0]
                  have h1 : C[i] = LB[LB.length - 1] := by
                    have := hCB (LB.length - 1) (by omega)
                    simpa [show 2 + LA.length + (LB.length - 1) = i by omega] using this
                  rw [h1]
                  simpa [List.getLast_eq_getElem] using hLB_last
      -- Now prove both directions of the iff.
      intro i j
      constructor
      · intro hadj
        -- WLOG i < j (since both sides are symmetric and hadj implies i ≠ j).
        have hne_ij : i.val ≠ j.val := fun eq => hadj.ne (by rw [Fin.ext eq])
        suffices hlt_dir : ∀ (a b : Fin C.length), a.val < b.val → H.Adj (f a) (f b) →
            (a.val + 1) % C.length = b.val ∨ (b.val + 1) % C.length = a.val by
          rcases lt_or_gt_of_ne hne_ij with h | h
          · exact hlt_dir i j h hadj
          · exact (hlt_dir j i h hadj.symm).symm
        intro ⟨a, ha⟩ ⟨b, hb⟩ hab e
        dsimp only at hab ⊢
        change H.Adj C[a] C[b] at e
        by_cases ha0 : a = 0
        · subst ha0
          rw [hC0] at e
          by_cases hbA : b ≤ LA.length
          · have hb_eq : C[b] = LA[b - 1] := by
              have := hCA (b - 1) (by omega); simpa [show 1 + (b - 1) = b by omega] using this
            rw [hb_eq] at e
            have h0 := hLA_x (b - 1) (by omega) e
            left; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · by_cases hby : b = 1 + LA.length
            · subst hby; rw [hCy] at e; exact (hnxy e).elim
            · let t := b - (2 + LA.length)
              have ht : t < LB.length := by omega
              have hb_eq : C[b] = LB[t] := by
                have := hCB t ht; simpa [show 2 + LA.length + t = b by omega] using this
              rw [hb_eq] at e
              have htlast := hLB_x t ht e.symm
              right; rw [show b + 1 = C.length by omega, Nat.mod_self]
        · by_cases haA : a ≤ LA.length
          · have ha_eq : C[a] = LA[a - 1] := by
              have := hCA (a - 1) (by omega); simpa [show 1 + (a - 1) = a by omega] using this
            rw [ha_eq] at e
            by_cases hbA : b ≤ LA.length
            · have hb_eq : C[b] = LA[b - 1] := by
                have := hCA (b - 1) (by omega); simpa [show 1 + (b - 1) = b by omega] using this
              rw [hb_eq] at e
              rcases hLA_ch (a - 1) (b - 1) (by omega) (by omega) e with h | h
              · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · omega
            · by_cases hby : b = 1 + LA.length
              · subst hby; rw [hCy] at e
                have halast := hLA_y (a - 1) (by omega) e
                left; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · let t := b - (2 + LA.length)
                have ht : t < LB.length := by omega
                have hb_eq : C[b] = LB[t] := by
                  have := hCB t ht; simpa [show 2 + LA.length + t = b by omega] using this
                rw [hb_eq] at e
                exact (hAB_noadj _ (hLA_mem _ (List.getElem_mem _))
                  _ (hLB_mem _ (List.getElem_mem _)) e).elim
          · by_cases hay : a = 1 + LA.length
            · subst hay; rw [hCy] at e
              let t := b - (2 + LA.length)
              have ht : t < LB.length := by omega
              have hb_eq : C[b] = LB[t] := by
                have := hCB t ht; simpa [show 2 + LA.length + t = b by omega] using this
              rw [hb_eq] at e
              have ht0 := hLB_y t ht e
              left; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · let ta := a - (2 + LA.length)
              let tb := b - (2 + LA.length)
              have hta : ta < LB.length := by omega
              have htb : tb < LB.length := by omega
              have ha_eq : C[a] = LB[ta] := by
                have := hCB ta hta; simpa [show 2 + LA.length + ta = a by omega] using this
              have hb_eq : C[b] = LB[tb] := by
                have := hCB tb htb; simpa [show 2 + LA.length + tb = b by omega] using this
              rw [ha_eq, hb_eq] at e
              rcases hLB_ch ta tb hta htb e with h | h
              · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · omega
      · rintro (h | h)
        · have hj : j = ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
          rw [hj]; exact hadj_succ i
        · have hi : i = ⟨(j.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
          rw [hi]; exact (hadj_succ j).symm
    -- Claim 3: Apply IH to H.induce (A ∪ S) and H.induce (B ∪ S).
    have find_simplicial_in : ∀ (D : Set W) (d0 : W) (hd0 : d0 ∈ D) (out : W) (hout : out ∉ D ∪ (S : Set W))
        (hD_closed : ∀ u ∈ D, ∀ w : W, H.Adj u w → w ∈ D ∪ (S : Set W)),
        ∃ u ∈ D, ∀ a b : W, H.Adj u a → H.Adj u b → a ≠ b → H.Adj a b := by
      intro D d0 hd0 out hout hD_closed
      let U : Set W := D ∪ (S : Set W)
      have hU_lt : Fintype.card U < n := by
        rw [← hcard]
        have hle := Fintype.card_subtype_lt (p := fun w => w ∈ U) (x := out) hout
        exact hle
      have hU_ch : ¬ HasHoleGe (H.induce U) 4 := fun h => hch (hasHoleGe_of_induce h)
      rcases ih (Fintype.card U) hU_lt U (H.induce U) rfl hU_ch with hU_comp | ⟨u1, u2, hu12, hnu12, hsimp1, hsimp2⟩
      · refine ⟨d0, hd0, fun a b ha hb hab => ?_⟩
        have haU : a ∈ U := hD_closed d0 hd0 a ha
        have hbU : b ∈ U := hD_closed d0 hd0 b hb
        exact hU_comp ⟨a, haU⟩ ⟨b, hbU⟩ (fun eq => hab (congrArg Subtype.val eq))
      · have hex_in_D : ∃ u : U, u.val ∈ D ∧
            ∀ a b : U, (H.induce U).Adj u a → (H.induce U).Adj u b → a ≠ b → (H.induce U).Adj a b := by
          by_cases hu1D : u1.val ∈ D
          · exact ⟨u1, hu1D, hsimp1⟩
          · have hu1S : u1.val ∈ S := by
              rcases u1.property with h | h
              · exact (hu1D h).elim
              · exact h
            have hu2D : u2.val ∈ D := by
              by_contra hu2nD
              have hu2S : u2.val ∈ S := by
                rcases u2.property with h | h
                · exact (hu2nD h).elim
                · exact h
              exact hnu12 (hS_clique u1.val hu1S u2.val hu2S (fun eq => hu12 (Subtype.ext eq)))
            exact ⟨u2, hu2D, hsimp2⟩
        obtain ⟨u, huD, hsimpu⟩ := hex_in_D
        refine ⟨u.val, huD, fun a b ha hb hab => ?_⟩
        have haU : a ∈ U := hD_closed u.val huD a ha
        have hbU : b ∈ U := hD_closed u.val huD b hb
        exact hsimpu ⟨a, haU⟩ ⟨b, hbU⟩ ha hb (fun eq => hab (congrArg Subtype.val eq))
    have hA_closed : ∀ u ∈ A, ∀ w : W, H.Adj u w → w ∈ A ∪ (S : Set W) := by
      intro u ⟨huR, hru⟩ w huw
      by_cases hwS : w ∈ S
      · right; exact hwS
      · left; exact ⟨hwS, hru.trans (Adj.reachable (G := K) huw)⟩
    have hB_closed : ∀ u ∈ B, ∀ w : W, H.Adj u w → w ∈ B ∪ (S : Set W) := by
      intro u ⟨huR, hru⟩ w huw
      by_cases hwS : w ∈ S
      · right; exact hwS
      · left; exact ⟨hwS, hru.trans (Adj.reachable (G := K) huw)⟩
    have hb0_notAS : b0 ∉ A ∪ (S : Set W) := by
      rintro (h | h)
      · exact hAB_disj b0 h hb0B
      · exact hb0S h
    have ha0_notBS : a0 ∉ B ∪ (S : Set W) := by
      rintro (h | h)
      · exact hAB_disj a0 ha0A h
      · exact ha0S h
    obtain ⟨u, huA, hsimpu⟩ := find_simplicial_in A a0 ha0A b0 hb0_notAS hA_closed
    obtain ⟨v, hvB, hsimpv⟩ := find_simplicial_in B b0 hb0B a0 ha0_notBS hB_closed
    exact ⟨u, v, fun eq => hAB_disj u huA (eq ▸ hvB), hAB_noadj u huA v hvB, hsimpu, hsimpv⟩

/-- Salehi Nowbandegani et al. (2011) / Gao–Shan (2022) Lemma 3.1:
every finite nonempty `C₄`-free graph with minimum degree at least 3 contains an induced cycle
(hole) of length at least 5. -/
theorem exists_hole_ge_five [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Nonempty V]
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4) :
    ∃ (k : ℕ) (f : Fin k → V),
      5 ≤ k ∧
      Function.Injective f ∧
      ∀ i j : Fin k, G.Adj (f i) (f j) ↔
        (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val := by
  classical
  have hhole4 : HasHoleGe G 4 := by
    by_contra hch
    have hsimp : ∃ u : V, ∀ a b : V, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b := by
      rcases dirac_simplicial (G := G) hch with hcomp | ⟨u, _, _, _, hsimpu, _⟩
      · obtain ⟨u⟩ := ‹Nonempty V›
        exact ⟨u, fun a b _ _ hab => hcomp a b hab⟩
      · exact ⟨u, hsimpu⟩
    obtain ⟨u, hsimpu⟩ := hsimp
    have hcard : 3 ≤ (G.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree]; exact hdeg u
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (by rw [card_erase_of_mem ha]; omega : 0 < ((G.neighborFinset u).erase a).card)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp
      (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < (((G.neighborFinset u).erase a).erase b).card)
    have hua : G.Adj u a := (G.mem_neighborFinset _ _).1 ha
    have hub : G.Adj u b := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hb)
    have huc : G.Adj u c := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hc))
    have hab : a ≠ b := (mem_erase.mp hb).1.symm
    have hac : a ≠ c := (mem_erase.mp (mem_of_mem_erase hc)).1.symm
    have hbc : b ≠ c := (mem_erase.mp hc).1.symm
    exact no4 (cycle4 hua.ne hub.ne huc.ne hab hac hbc hua (hsimpu a b hua hub hab)
      (hsimpu b c hub huc hbc) huc.symm)
  obtain ⟨k, f, hk4, hinj, hadj⟩ := hhole4
  by_cases hk : k = 4
  · subst hk
    have e01 : G.Adj (f 0) (f 1) := (hadj 0 1).2 (Or.inl rfl)
    have e12 : G.Adj (f 1) (f 2) := (hadj 1 2).2 (Or.inl rfl)
    have e23 : G.Adj (f 2) (f 3) := (hadj 2 3).2 (Or.inl rfl)
    have e30 : G.Adj (f 3) (f 0) := (hadj 3 0).2 (Or.inl rfl)
    exact (no4 (cycle4 (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) e01 e12 e23 e30)).elim
  · exact ⟨k, f, by omega, hinj, hadj⟩

end W2HoleP5

namespace W2QuarticTri

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- Equivalence between `no C₄` in 4-vertex form and `Walk.IsCycle` of length 4. -/
theorem no_cycle4_of_quad
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) :
    ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  rintro ⟨v, w, hw, hl⟩
  match w with
  | .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))) =>
    have hnd := hw.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true,
      and_true, or_false] at hnd
    rcases hc4 _ _ _ _ e1 e2 e3 e4 with h | h
    · exact hnd.2.1.2 h.symm
    · exact hnd.1.2.1 h
  | .nil => simp at hl
  | .cons _ .nil => simp at hl
  | .cons _ (.cons _ .nil) => simp at hl
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hl
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hl

/-- Any simple cycle `w : G.Walk v v` of length `n ≥ 3` yields a subgraph copy `cycleGraph n ⊑ G`. -/
theorem copy_of_isCycle {n : ℕ} (hn : 3 ≤ n) {v : V} (w : G.Walk v v)
    (hw : w.IsCycle) (hl : w.length = n) :
    cycleGraph n ⊑ G := by
  let f : Fin n → V := fun i => w.getVert i.val
  have hnd : w.support.tail.Nodup := hw.support_nodup
  have hsuplen : w.support.length = n + 1 := by rw [Walk.length_support, hl]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hget : ∀ i : Fin n, f i = w.support[i.val]'(by omega) := fun i =>
      Walk.getVert_eq_support_getElem w (by omega)
    have htail_len : w.support.tail.length = n := by simp [hsuplen]
    have htail_get : ∀ i : Fin n, i.val ≠ 0 →
        w.support[i.val]'(by omega) = w.support.tail[i.val - 1]'(by omega) := by
      intro i hi
      rw [List.getElem_tail]
      congr 1; omega
    have hlast_eq : w.support.tail[n - 1]'(by omega) = v := by
      rw [List.getElem_tail]
      have h1 : w.support[n - 1 + 1]'(by omega) = w.support[n]'(by omega) := by congr 1; omega
      rw [h1, ← Walk.getVert_eq_support_getElem w (n := n) (by omega), ← hl, Walk.getVert_length]
    have h0_eq : f ⟨0, by omega⟩ = v := Walk.getVert_zero w
    have htail_inj := List.nodup_iff_injective_getElem.mp hnd
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · exfalso
        have hfa : f a = v := by rw [show a = ⟨0, by omega⟩ from Fin.ext ha0]; exact h0_eq
        have hfb : f b = w.support.tail[b.val - 1]'(by omega) := by
          rw [hget b, htail_get b hb0]
        have heq_t : w.support.tail[b.val - 1]'(by omega) = w.support.tail[n - 1]'(by omega) := by
          rw [← hfb, hlast_eq, ← hfa, hab]
        have := congrArg Fin.val (htail_inj (a₁ := ⟨b.val - 1, by omega⟩) (a₂ := ⟨n - 1, by omega⟩) heq_t)
        dsimp only at this
        have := b.isLt; omega
    · by_cases hb0 : b.val = 0
      · exfalso
        have hfb : f b = v := by rw [show b = ⟨0, by omega⟩ from Fin.ext hb0]; exact h0_eq
        have hfa : f a = w.support.tail[a.val - 1]'(by omega) := by
          rw [hget a, htail_get a ha0]
        have heq_t : w.support.tail[a.val - 1]'(by omega) = w.support.tail[n - 1]'(by omega) := by
          rw [← hfa, hlast_eq, ← hfb, hab]
        have := congrArg Fin.val (htail_inj (a₁ := ⟨a.val - 1, by omega⟩) (a₂ := ⟨n - 1, by omega⟩) heq_t)
        dsimp only at this
        have := a.isLt; omega
      · have hfa : f a = w.support.tail[a.val - 1]'(by omega) := by
          rw [hget a, htail_get a ha0]
        have hfb : f b = w.support.tail[b.val - 1]'(by omega) := by
          rw [hget b, htail_get b hb0]
        have heq_t : w.support.tail[a.val - 1]'(by omega) = w.support.tail[b.val - 1]'(by omega) := by
          rw [← hfa, ← hfb, hab]
        have := congrArg Fin.val (htail_inj (a₁ := ⟨a.val - 1, by omega⟩) (a₂ := ⟨b.val - 1, by omega⟩) heq_t)
        dsimp only at this
        exact Fin.ext (by omega)
  have hf_step : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [f, hmod]
      exact w.adj_getVert_succ (by omega)
    · have hilast : i.val = n - 1 := by omega
      have hmod : (i.val + 1) % n = 0 := by rw [show i.val + 1 = n by omega, Nat.mod_self]
      simp only [f, hmod, Walk.getVert_zero]
      have hadj := w.adj_getVert_succ (i := n - 1) (by omega)
      rw [show n - 1 + 1 = w.length by omega, Walk.getVert_length] at hadj
      simpa [f, hilast] using hadj
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rw [cycleGraph_adj'] at hab
  have hsub1 : ∀ x y : Fin n, (x - y).val = 1 → (y.val + 1) % n = x.val := by
    intro x y h
    rcases le_or_gt y x with hle | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hle
      have h2 : y.val ≤ x.val := hle
      have hx := x.isLt
      rw [show y.val + 1 = x.val by omega, Nat.mod_eq_of_lt hx]
    · have h1 := Fin.coe_sub_iff_lt.mpr hgt
      have h2 : x.val < y.val := hgt
      have hy := y.isLt
      have hx0 : x.val = 0 := by omega
      have hy1 : y.val + 1 = n := by omega
      rw [hy1, Nat.mod_self, hx0]
  rcases hab with h | h
  · have hmod := hsub1 a b h
    have hadj := hf_step b
    rw [show (⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a from Fin.ext hmod] at hadj
    exact hadj.symm
  · have hmod := hsub1 b a h
    have hadj := hf_step a
    rw [show (⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b from Fin.ext hmod] at hadj
    exact hadj


/-- Construct the spanning triangulated subgraph `T` and non-triangulated
subgraph `U` of `G`. -/
theorem exists_tri_nontri_graphs :
    ∃ (T U : SimpleGraph V),
      (∀ u v, T.Adj u v ↔ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v) ∧
      (∀ u v, U.Adj u v ↔ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v) := by
  refine ⟨⟨fun u v => G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v,
            ⟨fun _ _ ⟨h, w, h1, h2⟩ => ⟨h.symm, w, h2.symm, h1.symm⟩⟩,
            ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩⟩,
          ⟨fun u v => G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v,
            ⟨fun _ _ ⟨h, hn⟩ => ⟨h.symm, fun ⟨w, h1, h2⟩ => hn ⟨w, h2.symm, h1.symm⟩⟩⟩,
            ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩⟩,
          fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩


end W2QuarticTri

namespace W2LeafTriNoC5

open SimpleGraph Finset

private lemma walkOfChain_length {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (L : List V) (b : V)
      (_ : ∀ hne : L ≠ [], G.Adj a (L.head hne))
      (_ : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
      (_ : ∀ hne : L ≠ [], G.Adj (L.getLast hne) b)
      (_ : L = [] → G.Adj a b),
      ∃ p : G.Walk a b, p.length = L.length + 1 ∧ p.support = a :: L ++ [b]
  | a, [], b, _, _, _, h0 => ⟨Walk.cons (h0 rfl) Walk.nil, rfl, rfl⟩
  | a, x :: xs, b, h1, h2, h3, _ => by
    have hax : G.Adj a x := h1 (List.cons_ne_nil x xs)
    have h1' : ∀ hne : xs ≠ [], G.Adj x (xs.head hne) := by
      intro hne
      have h0lt : 0 + 1 < (x :: xs).length := by
        cases xs with
        | nil => exact (hne rfl).elim
        | cons _ _ => simp
      have hstep := h2 0 h0lt
      cases xs with
      | nil => exact (hne rfl).elim
      | cons y ys => exact hstep
    have h2' : ∀ i (hi : i + 1 < xs.length), G.Adj xs[i] xs[i + 1] := by
      intro i hi
      exact h2 (i + 1) (by simpa using Nat.add_lt_add_right hi 1)
    have h3' : ∀ hne : xs ≠ [], G.Adj (xs.getLast hne) b := by
      intro hne
      simpa [List.getLast_cons hne] using h3 (List.cons_ne_nil x xs)
    have h0' : xs = [] → G.Adj x b := by
      intro hnil
      subst hnil
      simpa using h3 (List.cons_ne_nil x [])
    obtain ⟨p, hlen, hsup⟩ := walkOfChain_length x xs b h1' h2' h3' h0'
    exact ⟨Walk.cons hax p, by simp [hlen], by simp [hsup]⟩

private theorem cycle_of_nodup_chain {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
    (hlen : 2 ≤ rest.length)
    (hnd : (a :: rest).Nodup)
    (hfirst : ∀ hne : rest ≠ [], G.Adj a (rest.head hne))
    (hchain : ∀ i (hi : i + 1 < rest.length), G.Adj rest[i] rest[i + 1])
    (hlast : ∀ hne : rest ≠ [], G.Adj (rest.getLast hne) a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = rest.length + 1 := by
  have hne : rest ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨p, hplen, hpsup⟩ := walkOfChain_length a rest a hfirst hchain hlast
    (fun h => (hne h).elim)
  cases p with
  | nil => simp at hplen
  | cons h1 q =>
    refine ⟨a, .cons h1 q, ?_, hplen⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    apply Walk.IsPath.mk'
    have hq_sup : q.support = rest ++ [a] := by
      have hs : a :: q.support = a :: (rest ++ [a]) := by simpa using hpsup
      exact (List.cons.inj hs).2
    have htail : (Walk.cons h1 q).tail.support = rest ++ [a] := by
      simpa using hq_sup
    rw [htail, List.nodup_append]
    have hnd_a : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    refine ⟨hnd_r, List.nodup_singleton a, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    subst hxy
    exact hnd_a hx

theorem copy_cycle_of_nodup_chain {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
    (hlen : 2 ≤ rest.length)
    (hnd : (a :: rest).Nodup)
    (hfirst : ∀ hne : rest ≠ [], G.Adj a (rest.head hne))
    (hchain : ∀ i (hi : i + 1 < rest.length), G.Adj rest[i] rest[i + 1])
    (hlast : ∀ hne : rest ≠ [], G.Adj (rest.getLast hne) a) :
    SimpleGraph.cycleGraph (rest.length + 1) ⊑ G := by
  obtain ⟨_, w, hw, hl⟩ := cycle_of_nodup_chain hlen hnd hfirst hchain hlast
  exact W2QuarticTri.copy_of_isCycle (by omega) w hw hl

theorem cycle5_of_adj {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 : V}
    (hnd : [v0, v1, v2, v3, v4].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3)
    (e3 : G.Adj v3 v4) (e4 : G.Adj v4 v0) :
    SimpleGraph.cycleGraph 5 ⊑ G := by
  have h := copy_cycle_of_nodup_chain (G := G) (a := v0) (rest := [v1, v2, v3, v4])
    (by simp) hnd (fun _ => e0)
    (by
      intro i hi
      have hi' : i < 3 := by simp at hi; omega
      interval_cases i
      · exact e1
      · exact e2
      · exact e3)
    (fun _ => e4)
  simpa using h

theorem cycle8_of_adj {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v0) :
    SimpleGraph.cycleGraph 8 ⊑ G := by
  have h := copy_cycle_of_nodup_chain (G := G) (a := v0) (rest := [v1, v2, v3, v4, v5, v6, v7])
    (by simp) hnd (fun _ => e0)
    (by
      intro i hi
      have hi' : i < 6 := by simp at hi; omega
      interval_cases i
      · exact e1
      · exact e2
      · exact e3
      · exact e4
      · exact e5
      · exact e6)
    (fun _ => e7)
  simpa using h

/-- Every finite 4-regular graph is bridgeless (by handshaking parity on a component
after deleting a bridge). -/
theorem bridgeless_of_four_regular {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4) :
    ∀ ⦃a b : W⦄, H.Adj a b → ¬ H.IsBridge s(a, b) := by
  classical
  intro a b hab hbr
  let H' : SimpleGraph W := H.deleteEdges {s(a, b)}
  have hnotreach : ¬ H'.Reachable a b := SimpleGraph.isBridge_iff.mp hbr
  let S : Finset W := Finset.univ.filter (fun v => H'.Reachable a v)
  have haS : a ∈ S := mem_filter.mpr ⟨mem_univ _, Reachable.refl a⟩
  have hbS : b ∉ S := fun h => hnotreach (mem_filter.mp h).2
  let K : SimpleGraph {v : W // v ∈ S} := H'.induce (S : Set W)
  have hdegK : ∀ x : {v : W // v ∈ S}, K.degree x = H'.degree x.val := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      exact (mem_neighborFinset H' x.val y.val).2 ((mem_neighborFinset K x y).1 hy)
    · intro y1 _ y2 _ h; exact Subtype.ext h
    · intro w hw
      have hxw : H'.Adj x.val w := (mem_neighborFinset H' x.val w).1 hw
      have hwS : w ∈ S := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.property).2.trans hxw.reachable⟩
      exact ⟨⟨w, hwS⟩, (mem_neighborFinset K x ⟨w, hwS⟩).2 hxw, rfl⟩
  have hdegH'_a : H'.degree a = 3 := by
    have hnb : H'.neighborFinset a = (H.neighborFinset a).erase b := by
      ext w
      simp only [mem_neighborFinset, mem_erase, H', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
      constructor
      · rintro ⟨haw, hne⟩
        refine ⟨?_, haw⟩
        intro hwb
        subst hwb
        exact hne (by simp)
      · rintro ⟨hwb, haw⟩
        refine ⟨haw, ?_⟩
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hwb h2
        · exact H.ne_of_adj hab h1
    rw [← card_neighborFinset_eq_degree, hnb, card_erase_of_mem ((mem_neighborFinset H a b).2 hab),
      card_neighborFinset_eq_degree, h4 a]
  have hdegH'_other : ∀ x : W, x ∈ S → x ≠ a → H'.degree x = 4 := by
    intro x hxS hxa
    have hxb : x ≠ b := fun h => hbS (h ▸ hxS)
    have hnb : H'.neighborFinset x = H.neighborFinset x := by
      ext w
      simp only [mem_neighborFinset, H', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff]
      constructor
      · exact And.left
      · intro hxw
        refine ⟨hxw, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hxa h1
        · exact hxb h1
    rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree, h4 x]
  have heven : Even (∑ x : {v : W // v ∈ S}, K.degree x) := by
    rw [K.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hsum : ∑ x : {v : W // v ∈ S}, K.degree x = 4 * S.card - 1 := by
    have hrew : ∑ x : {v : W // v ∈ S}, K.degree x = ∑ x ∈ S, H'.degree x := by
      rw [← Finset.sum_coe_sort S (fun x => H'.degree x)]
      exact Finset.sum_congr rfl (fun x _ => hdegK x)
    rw [hrew, ← Finset.add_sum_erase _ _ haS, hdegH'_a]
    have hrest : ∑ x ∈ S.erase a, H'.degree x = ∑ _x ∈ S.erase a, 4 := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      exact hdegH'_other x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
    rw [hrest, Finset.sum_const, smul_eq_mul, card_erase_of_mem haS]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
    omega
  rw [hsum] at heven
  obtain ⟨m, hm⟩ := heven
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
  omega

/-- Local vertex trichotomy in any 4-regular C4-free graph: every vertex v has
T.degree v = 0 (triangle-free), T.degree v = 2 (unique triangle), or T.degree v = 4 (bowtie). -/
theorem vertex_trichotomy {W : Type*} [Fintype W] [DecidableEq W]
    (H T U : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (v : W) :
    (T.degree v = 0 ∧ U.degree v = 4 ∧
      ∀ a b : W, H.Adj v a → H.Adj v b → ¬ H.Adj a b) ∨
    (T.degree v = 2 ∧ U.degree v = 2 ∧
      ∃ a b c d : W,
        [a, b, c, d].Nodup ∧
        H.neighborFinset v = {a, b, c, d} ∧
        T.neighborFinset v = {a, b} ∧
        U.neighborFinset v = {c, d} ∧
        H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj a d ∧
        ¬ H.Adj b c ∧ ¬ H.Adj b d ∧ ¬ H.Adj c d) ∨
    (T.degree v = 4 ∧ U.degree v = 0 ∧
      ∃ a b c d : W,
        [a, b, c, d].Nodup ∧
        H.neighborFinset v = {a, b, c, d} ∧
        H.Adj a b ∧ H.Adj c d ∧
        ¬ H.Adj a c ∧ ¬ H.Adj a d ∧ ¬ H.Adj b c ∧ ¬ H.Adj b d) := by
  by_cases htri : ∃ a b : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b
  · obtain ⟨a, b, hva, hvb, hab⟩ := htri
    have hab_ne : a ≠ b := H.ne_of_adj hab
    have ha_mem : a ∈ H.neighborFinset v := (mem_neighborFinset H v a).2 hva
    have hb_mem : b ∈ (H.neighborFinset v).erase a :=
      mem_erase.mpr ⟨hab_ne.symm, (mem_neighborFinset H v b).2 hvb⟩
    set R : Finset W := ((H.neighborFinset v).erase a).erase b
    have hRcard : R.card = 2 := by
      rw [card_erase_of_mem hb_mem, card_erase_of_mem ha_mem, card_neighborFinset_eq_degree, h4 v]
    obtain ⟨c, d, hcd_ne, hReq⟩ := Finset.card_eq_two.mp hRcard
    have hc_R : c ∈ R := by rw [hReq]; simp
    have hd_R : d ∈ R := by rw [hReq]; simp
    have hcb_ne : c ≠ b := (mem_erase.mp hc_R).1
    have hca_ne : c ≠ a := (mem_erase.mp (mem_erase.mp hc_R).2).1
    have hvc : H.Adj v c := (mem_neighborFinset H v c).1 (mem_erase.mp (mem_erase.mp hc_R).2).2
    have hdb_ne : d ≠ b := (mem_erase.mp hd_R).1
    have hda_ne : d ≠ a := (mem_erase.mp (mem_erase.mp hd_R).2).1
    have hvd : H.Adj v d := (mem_neighborFinset H v d).1 (mem_erase.mp (mem_erase.mp hd_R).2).2
    have hnd : [a, b, c, d].Nodup := by
      simp [hab_ne, hca_ne.symm, hda_ne.symm, hcb_ne.symm, hdb_ne.symm, hcd_ne]
    have hNv : H.neighborFinset v = {a, b, c, d} := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          · have hxR : x ∈ R := mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
            rw [hReq] at hxR
            simp only [mem_insert, mem_singleton] at hxR
            exact Or.inr (Or.inr hxR)
      · rintro (hx | hx | hx | hx) <;> subst hx
        · exact (mem_neighborFinset H v _).2 hva
        · exact (mem_neighborFinset H v _).2 hvb
        · exact (mem_neighborFinset H v _).2 hvc
        · exact (mem_neighborFinset H v _).2 hvd
    have h_no_ac : ¬ H.Adj a c := fun hac => by
      rcases hc4 v b a c hvb hab.symm hac hvc.symm with h | h
      · exact H.ne_of_adj hva h
      · exact hcb_ne h.symm
    have h_no_ad : ¬ H.Adj a d := fun had => by
      rcases hc4 v b a d hvb hab.symm had hvd.symm with h | h
      · exact H.ne_of_adj hva h
      · exact hdb_ne h.symm
    have h_no_bc : ¬ H.Adj b c := fun hbc => by
      rcases hc4 v a b c hva hab hbc hvc.symm with h | h
      · exact H.ne_of_adj hvb h
      · exact hca_ne h.symm
    have h_no_bd : ¬ H.Adj b d := fun hbd => by
      rcases hc4 v a b d hva hab hbd hvd.symm with h | h
      · exact H.ne_of_adj hvb h
      · exact hda_ne h.symm
    by_cases hcd : H.Adj c d
    · right; right
      have hNT : T.neighborFinset v = {a, b, c, d} := by
        ext x
        rw [mem_neighborFinset, hT]
        constructor
        · intro ⟨hvx, _⟩
          have := (mem_neighborFinset H v x).2 hvx
          rwa [hNv] at this
        · intro hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨hva, b, hvb, hab.symm⟩
          · exact ⟨hvb, a, hva, hab⟩
          · exact ⟨hvc, d, hvd, hcd.symm⟩
          · exact ⟨hvd, c, hvc, hcd⟩
      have hNU : U.neighborFinset v = ∅ := by
        ext x
        simp only [mem_neighborFinset, notMem_empty, iff_false, hU]
        rintro ⟨hvx, hnot⟩
        have hx : x ∈ T.neighborFinset v := by
          have := (mem_neighborFinset H v x).2 hvx
          rw [hNv] at this
          rw [hNT]; exact this
        exact hnot ((hT v x).1 ((mem_neighborFinset T v x).1 hx)).2
      have hTd : T.degree v = 4 := by
        rw [← card_neighborFinset_eq_degree, hNT, ← hNv, card_neighborFinset_eq_degree, h4 v]
      have hUd : U.degree v = 0 := by
        rw [← card_neighborFinset_eq_degree, hNU, card_empty]
      exact ⟨hTd, hUd, a, b, c, d, hnd, hNv, hab, hcd, h_no_ac, h_no_ad, h_no_bc, h_no_bd⟩
    · right; left
      have hNT : T.neighborFinset v = {a, b} := by
        ext x
        rw [mem_neighborFinset, hT]
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro ⟨hvx, w, hvw, hwx⟩
          have hx : x ∈ ({a, b, c, d} : Finset W) := by
            rw [← hNv]; exact (mem_neighborFinset H v x).2 hvx
          have hw : w ∈ ({a, b, c, d} : Finset W) := by
            rw [← hNv]; exact (mem_neighborFinset H v w).2 hvw
          simp only [mem_insert, mem_singleton] at hx hw
          rcases hx with rfl | rfl | hx | hx
          · exact Or.inl rfl
          · exact Or.inr rfl
          · subst hx
            rcases hw with rfl | rfl | rfl | rfl
            · exact (h_no_ac hwx).elim
            · exact (h_no_bc hwx).elim
            · exact (H.loopless.irrefl _ hwx).elim
            · exact (hcd hwx.symm).elim
          · subst hx
            rcases hw with rfl | rfl | rfl | rfl
            · exact (h_no_ad hwx).elim
            · exact (h_no_bd hwx).elim
            · exact (hcd hwx).elim
            · exact (H.loopless.irrefl _ hwx).elim
        · rintro (rfl | rfl)
          · exact ⟨hva, b, hvb, hab.symm⟩
          · exact ⟨hvb, a, hva, hab⟩
      have hNU : U.neighborFinset v = {c, d} := by
        ext x
        rw [mem_neighborFinset, hU]
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro ⟨hvx, hnot⟩
          have hx : x ∈ ({a, b, c, d} : Finset W) := by
            rw [← hNv]; exact (mem_neighborFinset H v x).2 hvx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact (hnot ⟨b, hvb, hab.symm⟩).elim
          · exact (hnot ⟨a, hva, hab⟩).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (hx | hx) <;> subst hx
          · refine ⟨hvc, ?_⟩
            intro ⟨w, hvw, hwc⟩
            have hcT : x ∈ T.neighborFinset v :=
              (mem_neighborFinset T v x).2 ((hT v x).2 ⟨hvc, w, hvw, hwc⟩)
            rw [hNT] at hcT
            simp only [mem_insert, mem_singleton] at hcT
            rcases hcT with h | h
            · exact hca_ne h
            · exact hcb_ne h
          · refine ⟨hvd, ?_⟩
            intro ⟨w, hvw, hwd⟩
            have hdT : x ∈ T.neighborFinset v :=
              (mem_neighborFinset T v x).2 ((hT v x).2 ⟨hvd, w, hvw, hwd⟩)
            rw [hNT] at hdT
            simp only [mem_insert, mem_singleton] at hdT
            rcases hdT with h | h
            · exact hda_ne h
            · exact hdb_ne h
      have hTd : T.degree v = 2 := by
        rw [← card_neighborFinset_eq_degree, hNT, card_pair hab_ne]
      have hUd : U.degree v = 2 := by
        rw [← card_neighborFinset_eq_degree, hNU, card_pair hcd_ne]
      exact ⟨hTd, hUd, a, b, c, d, hnd, hNv, hNT, hNU, hab,
        h_no_ac, h_no_ad, h_no_bc, h_no_bd, hcd⟩
  · left
    push Not at htri
    have hNT : T.neighborFinset v = ∅ := by
      ext x
      simp only [mem_neighborFinset, notMem_empty, iff_false, hT]
      rintro ⟨hvx, w, hvw, hwx⟩
      exact htri x w hvx hvw hwx.symm
    have hNU : U.neighborFinset v = H.neighborFinset v := by
      ext x
      simp only [mem_neighborFinset, hU]
      exact ⟨And.left, fun hvx => ⟨hvx, fun ⟨w, hvw, hwx⟩ => htri x w hvx hvw hwx.symm⟩⟩
    exact ⟨by rw [← card_neighborFinset_eq_degree, hNT, card_empty],
      by rw [← card_neighborFinset_eq_degree, hNU, card_neighborFinset_eq_degree, h4 v],
      htri⟩

/-- In any finite 4-regular C4-free graph with no 2^k-cycle (k >= 3), every simple cycle
in the triangle-edge subgraph T has length 3 (T is a triangular cactus). -/
theorem no_cycle_ge_four_in_T_of_no_pow2 {W : Type*} [Fintype W] [DecidableEq W]
    (H T : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hnopow : ∀ k : ℕ, 3 ≤ k → ¬ SimpleGraph.cycleGraph (2 ^ k) ⊑ H)
    (v0 : W) (w0 : T.Walk v0 v0) (hw0 : w0.IsCycle) :
    w0.length = 3 := by
  classical
  by_contra hne3
  have hge4 : 4 ≤ w0.length := by have := hw0.three_le_length; omega
  have hPex : ∃ s : ℕ, 4 ≤ s ∧ ∃ (v : W) (w : T.Walk v v), w.IsCycle ∧ w.length = s :=
    ⟨w0.length, hge4, v0, w0, hw0, rfl⟩
  set s := Nat.find hPex with hs_def
  obtain ⟨hs4, v, w, hw, hwlen⟩ := Nat.find_spec hPex
  rw [← hs_def] at hs4 hwlen
  have hmin : ∀ m : ℕ, 4 ≤ m → (∃ (u : W) (p : T.Walk u u), p.IsCycle ∧ p.length = m) → s ≤ m :=
    fun m hm1 hm2 => Nat.find_min' hPex ⟨hm1, hm2⟩
  -- Build indexed cycle vertices f : Fin s -> W
  let f : Fin s → W := fun i => w.getVert i.val
  let nxt : Fin s → Fin s := fun i => ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hsup_len : w.support.length = s + 1 := by rw [Walk.length_support, hwlen]
    have htail : w.support.tail.Nodup := hw.support_nodup
    have htail_len : w.support.tail.length = s := by simp [hsup_len]
    have htail_get : ∀ k (hk : k < s), w.support.tail[k]'(by omega) = w.getVert (k + 1) := by
      intro k hk
      have h1 : w.support.tail[k]'(by omega) = w.support[k + 1]'(by omega) := by
        rw [List.getElem_tail]
      rw [h1, Walk.getVert_eq_support_getElem w (by omega)]
    have hlast : w.getVert s = w.getVert 0 := by
      rw [Walk.getVert_zero, ← hwlen, Walk.getVert_length]
    apply Fin.ext
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · exfalso
      have hget : w.support.tail[j.val - 1]'(by omega) = w.support.tail[s - 1]'(by omega) := by
        rw [htail_get (j.val - 1) (by omega), htail_get (s - 1) (by omega),
          show j.val - 1 + 1 = j.val by omega, show s - 1 + 1 = s by omega, hlast]
        exact hij.symm.trans (congrArg w.getVert hi0)
      have hfin := (List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨j.val - 1, by omega⟩) (a₂ := ⟨s - 1, by omega⟩) hget
      have := congrArg Fin.val hfin; dsimp at this; omega
    · exfalso
      have hget : w.support.tail[i.val - 1]'(by omega) = w.support.tail[s - 1]'(by omega) := by
        rw [htail_get (i.val - 1) (by omega), htail_get (s - 1) (by omega),
          show i.val - 1 + 1 = i.val by omega, show s - 1 + 1 = s by omega, hlast]
        exact hij.trans (congrArg w.getVert hj0)
      have hfin := (List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨s - 1, by omega⟩) hget
      have := congrArg Fin.val hfin; dsimp at this; omega
    · have hget : w.support.tail[i.val - 1]'(by omega) = w.support.tail[j.val - 1]'(by omega) := by
        rw [htail_get (i.val - 1) (by omega), htail_get (j.val - 1) (by omega),
          show i.val - 1 + 1 = i.val by omega, show j.val - 1 + 1 = j.val by omega]
        exact hij
      have hfin := (List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨j.val - 1, by omega⟩) hget
      have := congrArg Fin.val hfin; dsimp at this; omega
  have hf_stepT : ∀ i : Fin s, T.Adj (f i) (f (nxt i)) := by
    intro i
    dsimp only [f, nxt]
    by_cases hlt : i.val + 1 < s
    · rw [Nat.mod_eq_of_lt hlt]
      exact w.adj_getVert_succ (by omega)
    · have heq : i.val + 1 = s := by omega
      have hlast : w.getVert s = w.getVert 0 := by
        rw [Walk.getVert_zero, ← hwlen, Walk.getVert_length]
      rw [heq, Nat.mod_self, ← hlast]
      simpa [heq] using w.adj_getVert_succ (i := i.val) (by omega)
  have hf_step : ∀ i : Fin s, H.Adj (f i) (f (nxt i)) := fun i => ((hT _ _).1 (hf_stepT i)).1
  have hs5 : 5 ≤ s := by
    by_contra hlt5
    have hs_eq4 : s = 4 := by omega
    have e0 := hf_step ⟨0, by omega⟩
    have e1 := hf_step ⟨1, by omega⟩
    have e2 := hf_step ⟨2, by omega⟩
    have e3 := hf_step ⟨3, by omega⟩
    have h01 : nxt ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [nxt, hs_eq4])
    have h12 : nxt ⟨1, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by simp [nxt, hs_eq4])
    have h23 : nxt ⟨2, by omega⟩ = ⟨3, by omega⟩ := Fin.ext (by simp [nxt, hs_eq4])
    have h30 : nxt ⟨3, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [nxt, hs_eq4])
    rw [h01] at e0; rw [h12] at e1; rw [h23] at e2; rw [h30] at e3
    rcases hc4 _ _ _ _ e0 e1 e2 e3 with h | h
    · have := congrArg Fin.val (hf_inj h); simp at this
    · have := congrArg Fin.val (hf_inj h); simp at this
  -- No T-chord in the shortest T-cycle: if T.Adj (f i) (f j), then j = nxt i or i = nxt j
  have hno_Tchord : ∀ i j : Fin s, T.Adj (f i) (f j) → j = nxt i ∨ i = nxt j := by
    intro i j hij
    by_contra hnot
    push Not at hnot
    obtain ⟨hjne, hine⟩ := hnot
    have hne : i ≠ j := fun h => T.loopless.irrefl _ (h ▸ hij)
    let d : ℕ := (j.val + s - i.val) % s
    have hd_pos : 0 < d := by
      dsimp only [d]
      by_cases hlt : i.val < j.val
      · have : (j.val + s - i.val) % s = j.val - i.val := by
          rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd_lt : d < s := Nat.mod_lt _ (by omega)
    have hd_ne1 : d ≠ 1 := by
      intro h1
      apply hjne
      apply Fin.ext
      dsimp only [nxt, d] at h1 ⊢
      by_cases hlt : i.val < j.val
      · have : (j.val + s - i.val) % s = j.val - i.val := by
          rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        have hi : i.val + 1 = s := by omega
        have hj0 : j.val = 0 := by omega
        rw [hi, Nat.mod_self, hj0]
    have hd_nes1 : d ≠ s - 1 := by
      intro h1
      apply hine
      apply Fin.ext
      dsimp only [nxt, d] at h1 ⊢
      by_cases hlt : i.val < j.val
      · have : (j.val + s - i.val) % s = j.val - i.val := by
          rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1
        have hj : j.val + 1 = s := by omega
        have hi0 : i.val = 0 := by omega
        rw [hj, Nat.mod_self, hi0]
      · have : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    -- Helper: build a T-cycle from arc of length L (where 3 <= L <= s - 2) using edge T.Adj (f a) (f b)
    have harc_cyc : ∀ (a b : Fin s) (L : ℕ), 3 ≤ L → L ≤ s - 2 →
        b.val = (a.val + L) % s → T.Adj (f b) (f a) → False := by
      intro a b L hL3 hLs hb habT
      let Llist : List W := (List.range L).map (fun t => f ⟨(a.val + t + 1) % s, Nat.mod_lt _ (by omega)⟩)
      have hLlen : Llist.length = L := by simp [Llist]
      have hndL : (f a :: Llist).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hmem
          simp only [Llist, List.mem_map, List.mem_range] at hmem
          obtain ⟨t, ht, heq⟩ := hmem
          have hval := congrArg Fin.val (hf_inj heq)
          dsimp only at hval
          have hmod : (a.val + t + 1) % s ≠ a.val := by
            by_cases h1 : a.val + t + 1 < s
            · rw [Nat.mod_eq_of_lt h1]; omega
            · rw [show a.val + t + 1 = (a.val + t + 1 - s) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          exact hmod hval
        · rw [List.nodup_map_iff_inj_on (List.nodup_range)]
          intro t1 ht1 t2 ht2 heq
          simp only [List.mem_range] at ht1 ht2
          have hval := congrArg Fin.val (hf_inj heq)
          dsimp only at hval
          by_cases h1 : a.val + t1 + 1 < s <;> by_cases h2 : a.val + t2 + 1 < s
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
          · rw [Nat.mod_eq_of_lt h1, show a.val + t2 + 1 = (a.val + t2 + 1 - s) + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [Nat.mod_eq_of_lt h2, show a.val + t1 + 1 = (a.val + t1 + 1 - s) + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [show a.val + t1 + 1 = (a.val + t1 + 1 - s) + s by omega,
                show a.val + t2 + 1 = (a.val + t2 + 1 - s) + s by omega,
                Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hfirst : ∀ hneL : Llist ≠ [], T.Adj (f a) (Llist.head hneL) := by
        intro hneL
        have hhd : Llist.head hneL = f (nxt a) := by
          rw [List.head_eq_getElem]
          simp only [Llist, List.getElem_map, List.getElem_range]
          rfl
        rw [hhd]; exact hf_stepT a
      have hchain : ∀ k (hk : k + 1 < Llist.length), T.Adj Llist[k] Llist[k + 1] := by
        intro k hk
        simp only [Llist, List.length_map, List.length_range] at hk
        simp only [Llist, List.getElem_map, List.getElem_range]
        have hstep := hf_stepT ⟨(a.val + k + 1) % s, Nat.mod_lt _ (by omega)⟩
        have hnxt : nxt ⟨(a.val + k + 1) % s, Nat.mod_lt _ (by omega)⟩ =
            ⟨(a.val + (k + 1) + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only [nxt]
          rw [Nat.mod_add_mod, show a.val + k + 1 + 1 = a.val + (k + 1) + 1 by omega]
        rwa [hnxt] at hstep
      have hlast : ∀ hneL : Llist ≠ [], T.Adj (Llist.getLast hneL) (f a) := by
        intro hneL
        have hgl : Llist.getLast hneL = f b := by
          rw [List.getLast_eq_getElem]
          simp only [Llist, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
          congr 1; apply Fin.ext; dsimp only; rw [hb, show a.val + (L - 1) + 1 = a.val + L by omega]
        rw [hgl]; exact habT
      obtain ⟨u, cyc, hcyc, hcyclen⟩ := cycle_of_nodup_chain (G := T) (by omega) hndL hfirst hchain hlast
      have hle := hmin (L + 1) (by omega) ⟨u, cyc, hcyc, by rw [hcyclen, hLlen]⟩
      omega
    by_cases hd3 : 3 ≤ d
    · have hj_eq : j.val = (i.val + d) % s := by
        dsimp only [d]
        by_cases hlt : i.val < j.val
        · have hsub : (j.val + s - i.val) % s = j.val - i.val := by
            rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hsub, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        · have hji_lt : j.val < i.val := by
            have : i.val ≠ j.val := fun h => hne (Fin.ext h)
            omega
          have hsub : (j.val + s - i.val) % s = j.val + s - i.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hsub, show i.val + (j.val + s - i.val) = j.val + s by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact harc_cyc i j d hd3 (by omega) hj_eq hij.symm
    · have hd2 : d = 2 := by omega
      have hi_eq : i.val = (j.val + (s - 2)) % s := by
        dsimp only [d] at hd2
        by_cases hlt : i.val < j.val
        · have hsub : (j.val + s - i.val) % s = j.val - i.val := by
            rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hd2
          rw [show j.val + (s - 2) = i.val + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hji_lt : j.val < i.val := by
            have : i.val ≠ j.val := fun h => hne (Fin.ext h)
            omega
          rw [Nat.mod_eq_of_lt (by omega)] at hd2
          rw [show j.val + (s - 2) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      exact harc_cyc j i (s - 2) (by omega) (le_refl _) hi_eq hij
  -- Every cycle edge has a triangle tip z i in W
  have hex_z : ∀ i : Fin s, ∃ z : W, H.Adj (f i) z ∧ H.Adj z (f (nxt i)) :=
    fun i => ((hT _ _).1 (hf_stepT i)).2
  choose z hz_l hz_r using hex_z
  have hz_out : ∀ i j : Fin s, z i ≠ f j := by
    intro i j heq
    have hT1 : T.Adj (f i) (f j) := (hT _ _).2 ⟨heq ▸ hz_l i, f (nxt i), hf_step i, (heq ▸ hz_r i).symm⟩
    have hT2 : T.Adj (f j) (f (nxt i)) := (hT _ _).2 ⟨heq ▸ hz_r i, f i, (heq ▸ hz_l i).symm, hf_step i⟩
    rcases hno_Tchord i j hT1 with rfl | hi_eq
    · exact H.loopless.irrefl _ (heq ▸ hz_r i)
    · rcases hno_Tchord j (nxt i) hT2 with h1 | h2
      · have hji : f i = f (nxt i) := congrArg f (hi_eq.trans h1.symm)
        exact H.loopless.irrefl _ (hji ▸ hf_step i)
      · have hval1 : i.val = (j.val + 1) % s := congrArg Fin.val hi_eq
        have hval2 : j.val = ((i.val + 1) % s + 1) % s := congrArg Fin.val h2
        rw [Nat.mod_add_mod] at hval2
        have hval3 : j.val = (j.val + 3) % s := by
          calc j.val = (i.val + 1 + 1) % s := hval2
            _ = ((j.val + 1) % s + 1 + 1) % s := by rw [hval1]
            _ = (j.val + 3) % s := by
              rw [Nat.add_assoc, Nat.mod_add_mod, show j.val + 1 + (1 + 1) = j.val + 3 by omega]
        by_cases hlt : j.val + 3 < s
        · rw [Nat.mod_eq_of_lt hlt] at hval3; omega
        · rw [show j.val + 3 = (j.val + 3 - s) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hval3; omega
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    -- z i is adjacent to f i, f (nxt i), f j, f (nxt j) in T!
    have hT_il : T.Adj (f i) (z i) := (hT _ _).2 ⟨hz_l i, f (nxt i), hf_step i, (hz_r i).symm⟩
    have hT_ir : T.Adj (z i) (f (nxt i)) := (hT _ _).2 ⟨hz_r i, f i, (hz_l i).symm, hf_step i⟩
    have hT_jl : T.Adj (f j) (z i) := (hT _ _).2 ⟨hij ▸ hz_l j, f (nxt j), hf_step j, (hij ▸ hz_r j).symm⟩
    have hT_jr : T.Adj (z i) (f (nxt j)) := (hT _ _).2 ⟨hij ▸ hz_r j, f j, (hij ▸ hz_l j).symm, hf_step j⟩
    -- Check if j = nxt i or i = nxt j -> C4!
    by_cases hji : j = nxt i
    · subst hji
      rcases hc4 (f i) (f (nxt i)) (f (nxt (nxt i))) (z i)
          (hf_step i) (hf_step (nxt i)) (hij ▸ hz_r (nxt i)).symm (hz_l i).symm with h | h
      · have hval := congrArg Fin.val (hf_inj h)
        dsimp only [nxt] at hval
        rw [Nat.mod_add_mod] at hval
        by_cases h1 : i.val + 2 < s
        · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt h1] at hval; omega
        · rw [show i.val + 1 + 1 = (i.val + 2 - s) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hval; omega
      · exact hz_out i (nxt i) h.symm
    · by_cases hij' : i = nxt j
      · subst hij'
        rcases hc4 (f j) (f (nxt j)) (f (nxt (nxt j))) (z (nxt j))
            (hf_step j) (hf_step (nxt j)) (hz_r (nxt j)).symm (hij ▸ hz_l j).symm with h | h
        · have hval := congrArg Fin.val (hf_inj h)
          dsimp only [nxt] at hval
          rw [Nat.mod_add_mod] at hval
          by_cases h1 : j.val + 2 < s
          · rw [show j.val + 1 + 1 = j.val + 2 by omega, Nat.mod_eq_of_lt h1] at hval; omega
          · rw [show j.val + 1 + 1 = (j.val + 2 - s) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hval; omega
        · exact hz_out (nxt j) (nxt j) h.symm
      · -- Now i, nxt i, j, nxt j are all distinct!
        -- Let d = (j - nxt i) mod s; notice 1 <= d <= s - 3.
        -- If d = 1 (i.e. j = nxt (nxt i)), then f (nxt i) - f j is an edge, and z i is adj to f i, f (nxt i), f j -> C4!
        -- Wait: f i - f (nxt i) - f j - z i - f i is C4!
        -- Symmetric for d = s - 3 (i.e. i = nxt (nxt j))!
        -- Otherwise 2 <= d <= s - 4: arc f (nxt i) .. f j of length d, closed by z i, gives a T-cycle of length d + 2 in [4, s - 2]!
        let i1 := nxt i
        let j1 := nxt j
        let d : ℕ := (j.val + s - i1.val) % s
        have hd_lt : d < s := Nat.mod_lt _ (by omega)
        have hi1_ne_j : i1 ≠ j := Ne.symm hji
        have hd_pos : 0 < d := by
          dsimp only [d]
          by_cases hlt : i1.val < j.val
          · rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
          · have : j.val < i1.val := by
              have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
              omega
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hd_ne1 : d ≠ 1 := by
          intro hd1
          have hjeq : j = nxt i1 := by
            apply Fin.ext; dsimp only [nxt, d] at hd1 ⊢
            by_cases hlt : i1.val < j.val
            · rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hd1
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have : j.val < i1.val := by
                have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
                omega
              rw [Nat.mod_eq_of_lt (by omega)] at hd1
              have : i1.val + 1 = s := by omega
              rw [this, Nat.mod_self]; omega
          rcases hc4 (f i) (f i1) (f j) (z i) (hf_step i) (hjeq ▸ hf_step i1) (hij ▸ hz_l j) (hz_l i).symm with h | h
          · exact hne (hf_inj h)
          · exact hz_out i i1 h.symm
        have hd_le : d ≤ s - 3 := by
          by_contra hgt
          have hval_i1 : i1.val = (i.val + 1) % s := rfl
          have hd_cases : d = s - 2 ∨ d = s - 1 := by omega
          rcases hd_cases with hd2 | hd1
          · -- j = i - 1 => i = nxt j
            apply hij'; apply Fin.ext; dsimp only [nxt, d] at hd2 ⊢
            by_cases hlt : i1.val < j.val
            · rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hd2
              by_cases h1 : i.val + 1 < s
              · rw [Nat.mod_eq_of_lt h1] at hval_i1
                have hi0 : i.val = 0 := by omega
                have hj1 : j.val + 1 = s := by omega
                rw [hj1, Nat.mod_self, hi0]
              · have hi_s1 : i.val + 1 = s := by omega
                rw [hi_s1, Nat.mod_self] at hval_i1
                rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have : j.val < i1.val := by
                have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
                omega
              have hsub : (j.val + s - i1.val) % s = j.val + s - i1.val :=
                Nat.mod_eq_of_lt (by omega)
              rw [hsub] at hd2
              by_cases h1 : i.val + 1 < s
              · rw [Nat.mod_eq_of_lt h1] at hval_i1
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              · have hi_s1 : i.val + 1 = s := by omega
                rw [hi_s1, Nat.mod_self] at hval_i1; omega
          · -- d = s - 1 => j = i
            apply hne; apply Fin.ext; dsimp only [d] at hd1
            by_cases hlt : i1.val < j.val
            · rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hd1
              have : i1.val = 0 := by omega
              have : j.val = s - 1 := by omega
              by_cases h1 : i.val + 1 < s
              · rw [Nat.mod_eq_of_lt h1] at hval_i1; omega
              · omega
            · have : j.val < i1.val := by
                have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
                omega
              rw [Nat.mod_eq_of_lt (by omega)] at hd1
              by_cases h1 : i.val + 1 < s
              · rw [Nat.mod_eq_of_lt h1] at hval_i1; omega
              · have hi_s1 : i.val + 1 = s := by omega
                rw [hi_s1, Nat.mod_self] at hval_i1; omega
        -- Build T-cycle [z i, f i1, ..., f j] of length d + 2 in [4, s - 1]!
        have hd_ge2 : 2 ≤ d := by omega
        let Llist : List W := (List.range (d + 1)).map (fun t => f ⟨(i1.val + t) % s, Nat.mod_lt _ (by omega)⟩)
        have hLlen : Llist.length = d + 1 := by simp [Llist]
        have hndL : (z i :: Llist).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hmem
            simp only [Llist, List.mem_map, List.mem_range] at hmem
            obtain ⟨t, _, heq⟩ := hmem
            exact hz_out i _ heq.symm
          · rw [List.nodup_map_iff_inj_on (List.nodup_range)]
            intro t1 ht1 t2 ht2 heq
            simp only [List.mem_range] at ht1 ht2
            have hval := congrArg Fin.val (hf_inj heq)
            dsimp only at hval
            by_cases h1 : i1.val + t1 < s <;> by_cases h2 : i1.val + t2 < s
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
            · rw [Nat.mod_eq_of_lt h1, show i1.val + t2 = (i1.val + t2 - s) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
            · rw [Nat.mod_eq_of_lt h2, show i1.val + t1 = (i1.val + t1 - s) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
            · rw [show i1.val + t1 = (i1.val + t1 - s) + s by omega,
                  show i1.val + t2 = (i1.val + t2 - s) + s by omega,
                  Nat.add_mod_right, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
        have hfirst : ∀ hneL : Llist ≠ [], T.Adj (z i) (Llist.head hneL) := by
          intro _
          have hhd : Llist.head (by simp [Llist]) = f i1 := by
            simp [Llist, List.range_succ_eq_map, Nat.mod_eq_of_lt i1.isLt]
          rw [hhd]; exact hT_ir
        have hchain : ∀ k (hk : k + 1 < Llist.length), T.Adj Llist[k] Llist[k + 1] := by
          intro k hk
          simp only [Llist, List.length_map, List.length_range] at hk
          simp only [Llist, List.getElem_map, List.getElem_range]
          have hstep := hf_stepT ⟨(i1.val + k) % s, Nat.mod_lt _ (by omega)⟩
          have hnxt : nxt ⟨(i1.val + k) % s, Nat.mod_lt _ (by omega)⟩ =
              ⟨(i1.val + (k + 1)) % s, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only [nxt]
            rw [Nat.mod_add_mod, show i1.val + k + 1 = i1.val + (k + 1) by omega]
          rwa [hnxt] at hstep
        have hlast : ∀ hneL : Llist ≠ [], T.Adj (Llist.getLast hneL) (z i) := by
          intro hneL
          have hj_eq : j.val = (i1.val + d) % s := by
            dsimp only [d]
            by_cases hlt : i1.val < j.val
            · have hsub : (j.val + s - i1.val) % s = j.val - i1.val := by
                rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hsub, show i1.val + (j.val - i1.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
            · have hj_lt : j.val < i1.val := by
                have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
                omega
              have hsub : (j.val + s - i1.val) % s = j.val + s - i1.val :=
                Nat.mod_eq_of_lt (by omega)
              rw [hsub, show i1.val + (j.val + s - i1.val) = j.val + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          have hgl : Llist.getLast hneL = f j := by
            rw [List.getLast_eq_getElem]
            simp only [Llist, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
            congr 1; apply Fin.ext; rw [hj_eq]; simp
          rw [hgl]; exact hT_jl
        obtain ⟨u, cyc, hcyc, hcyclen⟩ := cycle_of_nodup_chain (G := T) (by omega) hndL hfirst hchain hlast
        have hle := hmin (d + 2) (by omega) ⟨u, cyc, hcyc, by rw [hcyclen, hLlen]⟩
        omega
  -- Now pick k >= 3 with s <= 2^k < 2 * s and detour r = 2^k - s edges through z i!
  have hex_pow : ∃ k : ℕ, 3 ≤ k ∧ s ≤ 2 ^ k := by
    refine ⟨max 3 s, le_max_left _ _, ?_⟩
    exact (le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) (le_max_right 3 s))
  set k := Nat.find hex_pow with hk_def
  obtain ⟨hk3, hs_le⟩ := Nat.find_spec hex_pow
  rw [← hk_def] at hk3 hs_le
  have hpow_lt : 2 ^ k < 2 * s := by
    by_cases hk_eq3 : k = 3
    · rw [hk_eq3]; omega
    · have hprev : ¬ (3 ≤ k - 1 ∧ s ≤ 2 ^ (k - 1)) := Nat.find_min hex_pow (by omega : k - 1 < k)
      have hlt : 2 ^ (k - 1) < s := by
        by_contra hge
        exact hprev ⟨by omega, by omega⟩
      have hmul : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  let r : ℕ := 2 ^ k - s
  have hr_le : r ≤ s := by omega
  let seg (i : Fin s) : List W := if i.val < r then [f i, z i] else [f i]
  let L : List W := (List.finRange s).flatMap seg
  have hL_len : L.length = s + r := by
    have hflat : L.length = ((List.finRange s).map (fun i => (seg i).length)).sum := by
      simp [L, List.length_flatMap]
    rw [hflat, ← Fin.sum_univ_def]
    have hsplit : ∑ i : Fin s, (seg i).length =
        ∑ i : Fin s, (1 + if i.val < r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _; dsimp only [seg]; split_ifs <;> simp
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun i : Fin s => i.val < r).card = r := by
      have hcard_eq : (Finset.univ.filter fun i : Fin s => i.val < r).card = (Finset.range r).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (mem_filter.mp hi).2
        · intro a _ b _ hab; exact Fin.ext hab
        · intro b hb
          have hbr : b < r := Finset.mem_range.mp hb
          exact ⟨⟨b, by omega⟩, mem_filter.mpr ⟨mem_univ _, hbr⟩, rfl⟩
      rw [hcard_eq, Finset.card_range]
    simp [hfilt]
  have hL_nd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _; dsimp only [seg]; split_ifs
      · simp [(hz_out i i).symm]
      · simp
    · apply List.Pairwise.imp_of_mem _ (List.nodup_finRange s)
      intro i j _ _ hne x hxi hxj
      dsimp only [seg] at hxi hxj
      split_ifs at hxi hxj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
        rcases hxi with rfl | rfl <;> rcases hxj with h | h
        · exact hne (hf_inj h)
        · exact hz_out j i h.symm
        · exact hz_out i j h
        · exact hne (hz_inj h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
        rcases hxi with rfl | rfl
        · exact hne (hf_inj hxj)
        · exact hz_out i j hxj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
        rcases hxj with rfl | rfl
        · exact hne (hf_inj hxi.symm)
        · exact hz_out j i hxi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
        exact hne (hf_inj (hxi.symm.trans hxj))
  have hseg_ne : ∀ i : Fin s, seg i ≠ [] := by intro i; dsimp only [seg]; split_ifs <;> simp
  have hseg_head : ∀ i : Fin s, (seg i).head (hseg_ne i) = f i := by
    intro i; dsimp only [seg]; split_ifs <;> rfl
  have hseg_chain : ∀ i : Fin s, (seg i).IsChain H.Adj := by
    intro i; dsimp only [seg]; split_ifs
    · exact List.IsChain.cons_cons (hz_l i) (List.isChain_singleton _)
    · exact List.isChain_singleton _
  have hseg_last_adj : ∀ i : Fin s, H.Adj ((seg i).getLast (hseg_ne i)) (f (nxt i)) := by
    intro i; dsimp only [seg]; split_ifs
    · simpa using hz_r i
    · simpa using hf_step i
  have hpref : ∀ n : ℕ, (hn : n ≤ s) → (hpos : 0 < n) →
      let P := ((List.finRange s).take n).flatMap seg
      ∃ hne : P ≠ [], P.head hne = f ⟨0, by omega⟩ ∧
        P.IsChain H.Adj ∧ H.Adj (P.getLast hne) (f ⟨n % s, Nat.mod_lt _ (by omega)⟩) := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        have htake : (List.finRange s).take 1 = [⟨0, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        dsimp only; rw [htake, List.flatMap_singleton]
        refine ⟨hseg_ne _, hseg_head _, hseg_chain _, ?_⟩
        simpa [nxt] using hseg_last_adj ⟨0, by omega⟩
      · obtain ⟨hne_m, hhead_m, hchain_m, hlast_m⟩ := ih (by omega) (by omega)
        have htake : (List.finRange s).take (m + 1) = (List.finRange s).take m ++ [⟨m, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        dsimp only; rw [htake, List.flatMap_append, List.flatMap_singleton]
        set Pm := ((List.finRange s).take m).flatMap seg
        set sm := seg ⟨m, by omega⟩
        have hne_app : Pm ++ sm ≠ [] := List.append_ne_nil_of_left_ne_nil hne_m _
        refine ⟨hne_app, ?_, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hne_m]; exact hhead_m
        · rw [List.isChain_append]
          refine ⟨hchain_m, hseg_chain _, ?_⟩
          intro a ha b hb
          have ha_eq : a = Pm.getLast hne_m := by
            rw [List.getLast?_eq_some_getLast hne_m] at ha; exact Option.some.inj ha.symm
          have hb_eq : b = sm.head (hseg_ne _) := by
            rw [List.head?_eq_some_head (hseg_ne _)] at hb; exact Option.some.inj hb.symm
          rw [ha_eq, hb_eq, hseg_head]
          simpa [Nat.mod_eq_of_lt (by omega : m < s)] using hlast_m
        · rw [List.getLast_append_of_ne_nil _ (hseg_ne _)]
          simpa [nxt] using hseg_last_adj ⟨m, by omega⟩
  obtain ⟨hL_ne, hL_head, hL_chain, hL_last⟩ := hpref s (le_refl s) (by omega)
  have htake_all : (List.finRange s).take s = List.finRange s := by
    rw [List.take_of_length_le (by simp)]
  simp only [htake_all] at hL_ne hL_head hL_chain hL_last
  cases hL_eq : L with
  | nil => exact (hL_ne hL_eq).elim
  | cons a rest =>
    have hflat_eq : (List.finRange s).flatMap seg = a :: rest := hL_eq
    rw [hL_eq] at hL_len hL_nd
    simp only [hflat_eq] at hL_head hL_chain hL_last
    have ha_eq : a = f ⟨0, by omega⟩ := by simpa using hL_head
    have hrest_len : rest.length + 1 = 2 ^ k := by
      have : rest.length + 1 = s + r := by simpa using hL_len
      omega
    have hrest_ge2 : 2 ≤ rest.length := by omega
    have hfirst : ∀ hne : rest ≠ [], H.Adj a (rest.head hne) := by
      intro hne
      cases rest with
      | nil => exact (hne rfl).elim
      | cons b bs => exact (List.isChain_cons_cons.mp hL_chain).1
    have hchain_rest : ∀ i (hi : i + 1 < rest.length), H.Adj rest[i] rest[i + 1] := by
      have hcr : rest.IsChain H.Adj := (List.isChain_cons.mp hL_chain).2
      exact fun i hi => hcr.getElem i hi
    have hlast_rest : ∀ hne : rest ≠ [], H.Adj (rest.getLast hne) a := by
      intro hne; rw [ha_eq]
      simpa [List.getLast_cons hne, Nat.mod_self] using hL_last
    have hcopy := copy_cycle_of_nodup_chain (G := H) hrest_ge2 hL_nd hfirst hchain_rest hlast_rest
    rw [hrest_len] at hcopy
    exact hnopow k hk3 hcopy

/-- Existence of a leaf triangle {x, y, z} with T.degree x = 2, T.degree y = 2, T.degree z = 4
in ANY finite 4-regular C4-free graph with no 2^k-cycle (k >= 3) that contains a bowtie. -/
theorem exists_leaf_triangle_of_bowtie_general {W : Type*} [Fintype W] [DecidableEq W]
    (H T U : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hnopow : ∀ k : ℕ, 3 ≤ k → ¬ SimpleGraph.cycleGraph (2 ^ k) ⊑ H)
    (hbow : ∃ b : W, T.degree b = 4) :
    ∃ x y z : W,
      H.Adj x y ∧ H.Adj y z ∧ H.Adj z x ∧
      T.degree x = 2 ∧ T.degree y = 2 ∧ T.degree z = 4 := by
  classical
  obtain ⟨b0, hb0⟩ := hbow
  let P : ℕ → Prop := fun L =>
    ∃ (u v : W) (p : T.Walk u v), T.Reachable b0 u ∧ p.IsPath ∧ p.length = L
  have hP4 : P 4 := by
    rcases vertex_trichotomy H T U h4 hc4 hT hU b0 with ⟨h0, _⟩ | ⟨h2, _⟩ |
        ⟨_, _, a, b, c, d, hnd, hNb0, hab, hcd, _, _, _, _⟩
    · omega
    · omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false] at hnd
      obtain ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne⟩ := hnd
      have hba : H.Adj b0 a := (mem_neighborFinset H b0 a).1 (by rw [hNb0]; simp)
      have hbb : H.Adj b0 b := (mem_neighborFinset H b0 b).1 (by rw [hNb0]; simp)
      have hbc : H.Adj b0 c := (mem_neighborFinset H b0 c).1 (by rw [hNb0]; simp)
      have hbd : H.Adj b0 d := (mem_neighborFinset H b0 d).1 (by rw [hNb0]; simp)
      have e1 : T.Adj a b := (hT a b).2 ⟨hab, b0, hba.symm, hbb⟩
      have e2 : T.Adj b b0 := (hT b b0).2 ⟨hbb.symm, a, hab.symm, hba.symm⟩
      have e3 : T.Adj b0 c := (hT b0 c).2 ⟨hbc, d, hbd, hcd.symm⟩
      have e4 : T.Adj c d := (hT c d).2 ⟨hcd, b0, hbc.symm, hbd⟩
      have ha_r : T.Reachable b0 a := ((hT b0 a).2 ⟨hba, b, hbb, hab.symm⟩).reachable
      refine ⟨a, d, .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ha_r, ?_, rfl⟩
      apply Walk.IsPath.mk'
      change [a, b, b0, c, d].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨hab_ne, H.ne_of_adj hba.symm, hac_ne, had_ne⟩,
        ⟨H.ne_of_adj hbb.symm, hbc_ne, hbd_ne⟩,
        ⟨H.ne_of_adj hbc, H.ne_of_adj hbd⟩, hcd_ne⟩
  have hPbound : ∀ L, P L → L ≤ Fintype.card W := by
    rintro L ⟨u, v, p, _, hp, rfl⟩
    have hlen : p.support.length ≤ Fintype.card W := hp.support_nodup.length_le_card
    have := Walk.length_support p
    omega
  let Lmax := Nat.findGreatest P (Fintype.card W)
  have hLmax_P : P Lmax := Nat.findGreatest_spec (m := 4) (hPbound 4 hP4) hP4
  have hLmax_ge4 : 4 ≤ Lmax := Nat.le_findGreatest (hPbound 4 hP4) hP4
  have hLmax_max : ∀ L, P L → L ≤ Lmax := fun L hL => Nat.le_findGreatest (hPbound L hL) hL
  have hstart_deg2 : ∀ {x y z u : W} (hxy : T.Adj x y) (hyz : T.Adj y z) (rest : T.Walk z u),
      T.Reachable b0 x →
      (Walk.cons hxy (Walk.cons hyz rest)).IsPath →
      (Walk.cons hxy (Walk.cons hyz rest)).length = Lmax →
      T.degree x = 2 ∧ T.Adj x z := by
    intro x y z u hxy hyz rest hrx hp hlen
    have hsub_nbr : T.neighborFinset x ⊆ {y, z} := by
      intro q hq
      have hxq : T.Adj x q := (mem_neighborFinset T x q).1 hq
      have hqx : T.Adj q x := hxq.symm
      have hq_in : q ∈ (Walk.cons hxy (Walk.cons hyz rest)).support := by
        by_contra hnout
        have hp' : (Walk.cons hqx (Walk.cons hxy (Walk.cons hyz rest))).IsPath :=
          Walk.IsPath.cons hp hnout
        have hle := hLmax_max (Lmax + 1)
          ⟨q, u, Walk.cons hqx (Walk.cons hxy (Walk.cons hyz rest)),
            hrx.trans hxq.reachable, hp', by simp [hlen]⟩
        omega
      simp only [Walk.support_cons, List.mem_cons] at hq_in
      rcases hq_in with rfl | rfl | hq_rest
      · exact (T.loopless.irrefl q hqx).elim
      · simp
      · have hrest_path : rest.IsPath := hp.of_cons.of_cons
        have hx_not_yr : x ∉ (Walk.cons hyz rest).support := (List.nodup_cons.mp hp.support_nodup).1
        have hx_not_rest : x ∉ rest.support := fun h => hx_not_yr (by simp [Walk.support_cons, h])
        have hy_not_rest : y ∉ rest.support := (List.nodup_cons.mp hp.of_cons.support_nodup).1
        let seg := rest.takeUntil q hq_rest
        have hseg_path : seg.IsPath := hrest_path.takeUntil hq_rest
        have hy_not_seg : y ∉ seg.support := fun h => hy_not_rest (Walk.support_takeUntil_subset_support rest hq_rest h)
        have hx_not_seg : x ∉ seg.support := fun h => hx_not_rest (Walk.support_takeUntil_subset_support rest hq_rest h)
        have htail_path : (Walk.cons hxy (Walk.cons hyz seg)).IsPath :=
          Walk.IsPath.cons (Walk.IsPath.cons hseg_path hy_not_seg)
            (by rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨T.ne_of_adj hxy, hx_not_seg⟩)
        let cyc : T.Walk q q := Walk.cons hqx (Walk.cons hxy (Walk.cons hyz seg))
        have hcyc_is : cyc.IsCycle := by
          rw [Walk.isCycle_iff_isPath_tail_and_le_length]
          exact ⟨htail_path, by simp [cyc]⟩
        have hlen3 := no_cycle_ge_four_in_T_of_no_pow2 H T hc4 hT hnopow q cyc hcyc_is
        have hseg0 : seg.length = 0 := by
          dsimp only [cyc] at hlen3
          simp only [Walk.length_cons] at hlen3
          omega
        have hqz : z = q := Walk.eq_of_length_eq_zero hseg0
        simp [hqz]
    have hdeg_le2 : T.degree x ≤ 2 := by
      rw [← card_neighborFinset_eq_degree]
      exact (card_le_card hsub_nbr).trans ((card_insert_le y {z}).trans (by simp))
    have hdeg_pos : 0 < T.degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset T x y).2 hxy⟩
    have hdeg_eq2 : T.degree x = 2 := by
      rcases vertex_trichotomy H T U h4 hc4 hT hU x with ⟨h0, _⟩ | ⟨h2, _⟩ | ⟨h4x, _⟩
      · omega
      · exact h2
      · omega
    have hyz_ne : y ≠ z := T.ne_of_adj hyz
    have hNT_eq : T.neighborFinset x = {y, z} :=
      Finset.eq_of_subset_of_card_le hsub_nbr
        (by rw [card_neighborFinset_eq_degree, hdeg_eq2, card_pair hyz_ne])
    have hxz : T.Adj x z := (mem_neighborFinset T x z).1 (by rw [hNT_eq]; simp)
    exact ⟨hdeg_eq2, hxz⟩
  obtain ⟨u0, v0, p0, hr0, hp0, hlen0⟩ := hLmax_P
  match p0 with
  | .nil => simp at hlen0; omega
  | .cons _ .nil => simp at hlen0; omega
  | .cons _ (.cons _ .nil) => simp at hlen0; omega
  | .cons hxy (.cons hyz (.cons hzr rest2)) =>
    rename_i y z r
    let rest : T.Walk z v0 := Walk.cons hzr rest2
    obtain ⟨hdeg_x, hxz⟩ := hstart_deg2 hxy hyz rest hr0 hp0 hlen0
    have hrest_path : rest.IsPath := hp0.of_cons.of_cons
    have hx_not_yr : u0 ∉ (Walk.cons hyz rest).support := (List.nodup_cons.mp hp0.support_nodup).1
    have hx_not_rest : u0 ∉ rest.support := fun h => hx_not_yr (by simp [Walk.support_cons, h])
    have hy_not_rest : y ∉ rest.support := (List.nodup_cons.mp hp0.of_cons.support_nodup).1
    have hp_swap : (Walk.cons hxy.symm (Walk.cons hxz rest)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons hrest_path hx_not_rest)
        (by rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨(T.ne_of_adj hxy).symm, hy_not_rest⟩)
    have hlen_swap : (Walk.cons hxy.symm (Walk.cons hxz rest)).length = Lmax := by
      simpa [rest] using hlen0
    have hdeg_y := (hstart_deg2 hxy.symm hxz rest (hr0.trans hxy.reachable) hp_swap hlen_swap).1
    have hr_ne_x : r ≠ u0 := fun h => hx_not_rest (by rw [← h]; simp [rest])
    have hr_ne_y : r ≠ y := fun h => hy_not_rest (by rw [← h]; simp [rest])
    have hxy_ne : u0 ≠ y := T.ne_of_adj hxy
    have hsub3 : ({u0, y, r} : Finset W) ⊆ T.neighborFinset z := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rw [mem_neighborFinset]
      rcases hq with rfl | rfl | rfl
      · exact hxz.symm
      · exact hyz.symm
      · exact hzr
    have hcard3 : ({u0, y, r} : Finset W).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy_ne, hr_ne_x.symm]), card_pair hr_ne_y.symm]
    have hdeg_z_ge3 : 3 ≤ T.degree z := by
      rw [← card_neighborFinset_eq_degree, ← hcard3]
      exact card_le_card hsub3
    have hdeg_z : T.degree z = 4 := by
      rcases vertex_trichotomy H T U h4 hc4 hT hU z with ⟨h0, _⟩ | ⟨h2, _⟩ | ⟨h4z, _⟩
      · omega
      · omega
      · exact h4z
    exact ⟨u0, y, z, ((hT u0 y).1 hxy).1, ((hT y z).1 hyz).1, ((hT u0 z).1 hxz).1.symm,
      hdeg_x, hdeg_y, hdeg_z⟩

end W2LeafTriNoC5

namespace W2LeafTriLayer3

open SimpleGraph Finset

/-
# Layer-3/4 Order Bounds and Diameter >= 4 Around a Leaf Triangle

Modular proofs (zero top-level `def`/`abbrev`/`structure`/`instance`, low heartbeat budget)
for any triangle `{a, b, c}` in a finite 4-regular `C4, C5, C8`-free graph where `a` and `b`
each lie in no second triangle:
- `|L3(A)| >= 8` and `|L3(B)| >= 8` (and `>= 9` if every vertex lies in a triangle);
- `L3(A), L3(B), L3(C)` are pairwise disjoint with no cross-edges between them;
- `diam(H) >= 4` (`∃ u v, ∀ p : H.Walk u v, 4 ≤ p.length`);
- `49 <= |W|` unconditionally, and `51 <= |W|` if `c` is not a bowtie or every vertex lies in a triangle.
-/

private lemma ne_of_notMem_mem {α : Type*} {s : Finset α} {u v : α}
    (hu : u ∉ s) (hv : v ∈ s) : u ≠ v :=
  fun h => hu (h ▸ hv)

private lemma ne_of_mem_notMem {α : Type*} {s : Finset α} {u v : α}
    (hu : u ∈ s) (hv : v ∉ s) : u ≠ v :=
  fun h => hv (h ▸ hu)

private lemma ne_of_disj {α : Type*} {s t : Finset α} (hd : Disjoint s t)
    {u v : α} (hu : u ∈ s) (hv : v ∈ t) : u ≠ v :=
  fun h => Finset.disjoint_left.1 hd hu (h ▸ hv)

private lemma nodup_idx9 {α : Type*} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : α}
    (h : ([a0, a1, a2, a3, a4, a5, a6, a7, a8] : List α).Nodup)
    (idxs : List (Fin 9)) (hi : idxs.Nodup) :
    (idxs.map (fun i : Fin 9 =>
      match i with
      | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4
      | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨7, _⟩ => a7 | ⟨8, _⟩ => a8)).Nodup := by
  refine hi.map fun i j heq => ?_
  have hf : ∀ k : Fin 9,
      (match k with
       | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4
       | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨7, _⟩ => a7 | ⟨8, _⟩ => a8) =
      ([a0, a1, a2, a3, a4, a5, a6, a7, a8] : List α)[k.val]'(by exact k.isLt) := by
    intro k; fin_cases k <;> rfl
  rw [hf i, hf j] at heq
  have h' := (List.nodup_iff_injective_getElem.mp h) (a₁ := ⟨i.val, i.isLt⟩) (a₂ := ⟨j.val, j.isLt⟩) heq
  exact Fin.ext (congrArg (@Fin.val ([a0, a1, a2, a3, a4, a5, a6, a7, a8] : List α).length) h')

private lemma mem_nine {α : Type*} [DecidableEq α] (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    let L : Finset α := {a0, a1, a2, a3, a4, a5, a6, a7, a8}
    a0 ∈ L ∧ a1 ∈ L ∧ a2 ∈ L ∧ a3 ∈ L ∧ a4 ∈ L ∧ a5 ∈ L ∧ a6 ∈ L ∧ a7 ∈ L ∧ a8 ∈ L := by
  intro L; dsimp only [L]
  exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private lemma outer_pair_of_tri {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    ∃ a1 a2 : W, a1 ≠ a2 ∧ a1 ≠ a ∧ a2 ≠ a ∧ a1 ≠ b ∧ a2 ≠ b ∧ a1 ≠ c ∧ a2 ≠ c ∧
      H.Adj a a1 ∧ H.Adj a a2 ∧ H.neighborFinset a = {b, c, a1, a2} := by
  have hbN : b ∈ H.neighborFinset a := (H.mem_neighborFinset a b).2 hab
  have hcN : c ∈ H.neighborFinset a := (H.mem_neighborFinset a c).2 hca.symm
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  have hcE : c ∈ (H.neighborFinset a).erase b := mem_erase.2 ⟨hbc_ne.symm, hcN⟩
  let S := ((H.neighborFinset a).erase b).erase c
  have hScard : S.card = 2 := by
    dsimp only [S]
    rw [card_erase_of_mem hcE, card_erase_of_mem hbN, card_neighborFinset_eq_degree, h4 a]
  obtain ⟨a1, a2, h12, hSeq⟩ := Finset.card_eq_two.mp hScard
  have ha1S : a1 ∈ S := by rw [hSeq]; simp
  have ha2S : a2 ∈ S := by rw [hSeq]; simp
  have ha1_ne_c : a1 ≠ c := (mem_erase.1 ha1S).1
  have ha1_ne_b : a1 ≠ b := (mem_erase.1 (mem_erase.1 ha1S).2).1
  have ha1_adj : H.Adj a a1 := (H.mem_neighborFinset a a1).1 (mem_erase.1 (mem_erase.1 ha1S).2).2
  have ha2_ne_c : a2 ≠ c := (mem_erase.1 ha2S).1
  have ha2_ne_b : a2 ≠ b := (mem_erase.1 (mem_erase.1 ha2S).2).1
  have ha2_adj : H.Adj a a2 := (H.mem_neighborFinset a a2).1 (mem_erase.1 (mem_erase.1 ha2S).2).2
  refine ⟨a1, a2, h12, (H.ne_of_adj ha1_adj).symm, (H.ne_of_adj ha2_adj).symm,
    ha1_ne_b, ha2_ne_b, ha1_ne_c, ha2_ne_c, ha1_adj, ha2_adj, ?_⟩
  ext x
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hx
    by_cases hxb : x = b
    · exact Or.inl hxb
    · by_cases hxc : x = c
      · exact Or.inr (Or.inl hxc)
      · have hxS : x ∈ S := mem_erase.2 ⟨hxc, mem_erase.2 ⟨hxb, hx⟩⟩
        rw [hSeq, mem_insert, mem_singleton] at hxS
        rcases hxS with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact hbN
    · exact hcN
    · exact (H.mem_neighborFinset a _).2 ha1_adj
    · exact (H.mem_neighborFinset a _).2 ha2_adj

/-- Generic `C4`-disjointness of two branches `S q1, S q2` hanging off the same vertex `p ∈ L01`. -/
private lemma disj_S_same {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {L01 : Finset W} {p q1 q2 : W}
    (hpL : p ∈ L01) (h1 : H.Adj p q1) (h2 : H.Adj p q2) (hne : q1 ≠ q2) :
    Disjoint ((H.neighborFinset q1) \ L01) ((H.neighborFinset q2) \ L01) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  have hq1u : H.Adj q1 u := (H.mem_neighborFinset q1 u).1 (mem_sdiff.1 hu1).1
  have hq2u : H.Adj q2 u := (H.mem_neighborFinset q2 u).1 (mem_sdiff.1 hu2).1
  rcases hc4 p q1 u q2 h1 hq1u hq2u.symm h2.symm with h | h
  · exact (mem_sdiff.1 hu1).2 (h ▸ hpL)
  · exact hne h

/-- Generic `C5`-disjointness of two branches `S p1, S q1` hanging off adjacent `p ~ q` in `L01`. -/
private lemma disj_S_diff {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    {L01 : Finset W} {p q p1 q1 : W}
    (hpL : p ∈ L01) (hqL : q ∈ L01) (hp1L : p1 ∈ L01) (hq1L : q1 ∈ L01)
    (hpq : H.Adj p q) (hpp1 : H.Adj p p1) (hqq1 : H.Adj q q1)
    (hnd4 : ([p, p1, q1, q] : List W).Nodup) :
    Disjoint ((H.neighborFinset p1) \ L01) ((H.neighborFinset q1) \ L01) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  have huL : u ∉ L01 := (mem_sdiff.1 hu1).2
  have h1 : H.Adj p1 u := (H.mem_neighborFinset p1 u).1 (mem_sdiff.1 hu1).1
  have h2 : H.Adj q1 u := (H.mem_neighborFinset q1 u).1 (mem_sdiff.1 hu2).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false, not_false_eq_true] at hnd4
  have hnd5 : ([p, p1, u, q1, q] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false, not_false_eq_true]
    exact ⟨⟨hnd4.1.1, ne_of_mem_notMem hpL huL, hnd4.1.2.1, hnd4.1.2.2⟩,
      ⟨ne_of_mem_notMem hp1L huL, hnd4.2.1.1, hnd4.2.1.2⟩,
      ⟨ne_of_notMem_mem huL hq1L, ne_of_notMem_mem huL hqL⟩,
      hnd4.2.2⟩
  exact hno5 (W2LeafTriNoC5.cycle5_of_adj hnd5 hpp1 h1 h2.symm hqq1.symm hpq.symm)

/-- Generic `C5`: no edge between `S q1` and `S q2` hanging off the same vertex `p ∈ L01`. -/
private lemma no_edge_same_corner_S {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    {L01 : Finset W} {p q1 q2 u v : W}
    (hpL : p ∈ L01) (hq1L : q1 ∈ L01) (hq2L : q2 ∈ L01)
    (h1 : H.Adj p q1) (h2 : H.Adj p q2) (hq12 : q1 ≠ q2)
    (hu : u ∈ (H.neighborFinset q1) \ L01) (hv : v ∈ (H.neighborFinset q2) \ L01) :
    ¬ H.Adj u v := by
  intro huv
  have huL := (mem_sdiff.1 hu).2
  have hvL := (mem_sdiff.1 hv).2
  have hq1u := (H.mem_neighborFinset q1 u).1 (mem_sdiff.1 hu).1
  have hq2v := (H.mem_neighborFinset q2 v).1 (mem_sdiff.1 hv).1
  have hnd5 : ([p, q1, u, v, q2] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false, not_false_eq_true]
    exact ⟨⟨H.ne_of_adj h1, ne_of_mem_notMem hpL huL, ne_of_mem_notMem hpL hvL, H.ne_of_adj h2⟩,
      ⟨ne_of_mem_notMem hq1L huL, ne_of_mem_notMem hq1L hvL, hq12⟩,
      ⟨H.ne_of_adj huv, ne_of_notMem_mem huL hq2L⟩,
      ne_of_notMem_mem hvL hq2L⟩
  exact hno5 (W2LeafTriNoC5.cycle5_of_adj hnd5 h1 hq1u huv hq2v.symm h2.symm)

/-- Generic `C8-1`: no vertex `w ∉ L01` is adjacent to both `u1 ∈ S xi` and `u2 ∈ S yj`
from two distinct corners `x, y` of triangle `{p, x, y}`. -/
private lemma c8_no_common_two_corners {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L01 : Finset W} {p x y xi yj u1 u2 w : W}
    (hpL : p ∈ L01) (hxL : x ∈ L01) (hyL : y ∈ L01) (hxiL : xi ∈ L01) (hyjL : yj ∈ L01)
    (hpx : H.Adj p x) (hyp : H.Adj y p) (hxxi : H.Adj x xi) (hyyj : H.Adj y yj)
    (hnd5L : ([p, x, xi, yj, y] : List W).Nodup)
    (hu1 : u1 ∈ (H.neighborFinset xi) \ L01) (hu2 : u2 ∈ (H.neighborFinset yj) \ L01)
    (hdisj : Disjoint ((H.neighborFinset xi) \ L01) ((H.neighborFinset yj) \ L01))
    (hwL : w ∉ L01) (hw1 : H.Adj w u1) (hw2 : H.Adj w u2) : False := by
  have hu1L := (mem_sdiff.1 hu1).2
  have hu2L := (mem_sdiff.1 hu2).2
  have h1 := (H.mem_neighborFinset xi u1).1 (mem_sdiff.1 hu1).1
  have h2 := (H.mem_neighborFinset yj u2).1 (mem_sdiff.1 hu2).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false, not_false_eq_true] at hnd5L
  have hnd8 : ([p, x, xi, u1, w, u2, yj, y] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false, not_false_eq_true]
    exact ⟨⟨hnd5L.1.1, hnd5L.1.2.1, ne_of_mem_notMem hpL hu1L, ne_of_mem_notMem hpL hwL,
      ne_of_mem_notMem hpL hu2L, hnd5L.1.2.2.1, hnd5L.1.2.2.2⟩,
      ⟨hnd5L.2.1.1, ne_of_mem_notMem hxL hu1L, ne_of_mem_notMem hxL hwL,
      ne_of_mem_notMem hxL hu2L, hnd5L.2.1.2.1, hnd5L.2.1.2.2⟩,
      ⟨ne_of_mem_notMem hxiL hu1L, ne_of_mem_notMem hxiL hwL, ne_of_mem_notMem hxiL hu2L,
      hnd5L.2.2.1.1, hnd5L.2.2.1.2⟩,
      ⟨H.ne_of_adj hw1.symm, ne_of_disj hdisj hu1 hu2,
      ne_of_notMem_mem hu1L hyjL, ne_of_notMem_mem hu1L hyL⟩,
      ⟨H.ne_of_adj hw2, ne_of_notMem_mem hwL hyjL, ne_of_notMem_mem hwL hyL⟩,
      ⟨ne_of_notMem_mem hu2L hyjL, ne_of_notMem_mem hu2L hyL⟩,
      hnd5L.2.2.2⟩
  exact hno8 (W2LeafTriNoC5.cycle8_of_adj hnd8 hpx hxxi h1 hw1.symm hw2 h2.symm hyyj.symm hyp)

/-- Generic `C8-2`: no `u ∈ S xi` has both an internal edge `u ~ u' ∈ S xi` and a cross edge `u ~ w ∈ S qj`. -/
private lemma c8_no_int_and_cross {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L01 : Finset W} {x p q qj xi u u' w : W}
    (hxL : x ∈ L01) (hpL : p ∈ L01) (hqL : q ∈ L01) (hqjL : qj ∈ L01) (hxiL : xi ∈ L01)
    (hxp : H.Adj x p) (hpq : H.Adj p q) (hqqj : H.Adj q qj) (hxxi : H.Adj x xi)
    (hnd5L : ([x, p, q, qj, xi] : List W).Nodup)
    (hu : u ∈ (H.neighborFinset xi) \ L01) (hu' : u' ∈ (H.neighborFinset xi) \ L01)
    (hw : w ∈ (H.neighborFinset qj) \ L01)
    (hdisj : Disjoint ((H.neighborFinset xi) \ L01) ((H.neighborFinset qj) \ L01))
    (huu' : H.Adj u u') (huw : H.Adj u w) : False := by
  have huL := (mem_sdiff.1 hu).2
  have hu'L := (mem_sdiff.1 hu').2
  have hwL := (mem_sdiff.1 hw).2
  have h1 := (H.mem_neighborFinset qj w).1 (mem_sdiff.1 hw).1
  have h2 := (H.mem_neighborFinset xi u').1 (mem_sdiff.1 hu').1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false, not_false_eq_true] at hnd5L
  have hnd8 : ([x, p, q, qj, w, u, u', xi] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false, not_false_eq_true]
    exact ⟨⟨hnd5L.1.1, hnd5L.1.2.1, hnd5L.1.2.2.1, ne_of_mem_notMem hxL hwL,
      ne_of_mem_notMem hxL huL, ne_of_mem_notMem hxL hu'L, hnd5L.1.2.2.2⟩,
      ⟨hnd5L.2.1.1, hnd5L.2.1.2.1, ne_of_mem_notMem hpL hwL, ne_of_mem_notMem hpL huL,
      ne_of_mem_notMem hpL hu'L, hnd5L.2.1.2.2⟩,
      ⟨hnd5L.2.2.1.1, ne_of_mem_notMem hqL hwL, ne_of_mem_notMem hqL huL,
      ne_of_mem_notMem hqL hu'L, hnd5L.2.2.1.2⟩,
      ⟨ne_of_mem_notMem hqjL hwL, ne_of_mem_notMem hqjL huL, ne_of_mem_notMem hqjL hu'L, hnd5L.2.2.2⟩,
      ⟨(ne_of_disj hdisj hu hw).symm, (ne_of_disj hdisj hu' hw).symm,
      ne_of_notMem_mem hwL hxiL⟩,
      ⟨H.ne_of_adj huu', ne_of_notMem_mem huL hxiL⟩,
      ne_of_notMem_mem hu'L hxiL⟩
  exact hno8 (W2LeafTriNoC5.cycle8_of_adj hnd8 hxp hpq hqqj h1 huw.symm huu' h2.symm hxxi.symm)

/-- Generic `C8-3`: if `u ∈ S xi` has a cross edge `u ~ w ∈ S qj`, then no `r ∉ L01` distinct from `w`
is adjacent to both `u` and `v ∈ S xj`. -/
private lemma c8_no_cross_and_shared {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L01 : Finset W} {x xj q qj xi u v w r : W}
    (hxL : x ∈ L01) (hxjL : xj ∈ L01) (hqL : q ∈ L01) (hqjL : qj ∈ L01)
    (hxxj : H.Adj x xj) (hxq : H.Adj x q) (hqqj : H.Adj q qj)
    (hnd4L : ([x, xj, qj, q] : List W).Nodup)
    (hu : u ∈ (H.neighborFinset xi) \ L01) (hv : v ∈ (H.neighborFinset xj) \ L01)
    (hw : w ∈ (H.neighborFinset qj) \ L01)
    (hduv : Disjoint ((H.neighborFinset xi) \ L01) ((H.neighborFinset xj) \ L01))
    (hduw : Disjoint ((H.neighborFinset xi) \ L01) ((H.neighborFinset qj) \ L01))
    (hdvw : Disjoint ((H.neighborFinset xj) \ L01) ((H.neighborFinset qj) \ L01))
    (hrL : r ∉ L01) (hrw : r ≠ w) (huw : H.Adj u w) (hur : H.Adj u r) (hvr : H.Adj v r) : False := by
  have huL := (mem_sdiff.1 hu).2
  have hvL := (mem_sdiff.1 hv).2
  have hwL := (mem_sdiff.1 hw).2
  have h1 := (H.mem_neighborFinset xj v).1 (mem_sdiff.1 hv).1
  have h2 := (H.mem_neighborFinset qj w).1 (mem_sdiff.1 hw).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false, not_false_eq_true] at hnd4L
  have hnd8 : ([x, xj, v, r, u, w, qj, q] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false, not_false_eq_true]
    exact ⟨⟨hnd4L.1.1, ne_of_mem_notMem hxL hvL, ne_of_mem_notMem hxL hrL, ne_of_mem_notMem hxL huL,
      ne_of_mem_notMem hxL hwL, hnd4L.1.2.1, hnd4L.1.2.2⟩,
      ⟨ne_of_mem_notMem hxjL hvL, ne_of_mem_notMem hxjL hrL, ne_of_mem_notMem hxjL huL,
      ne_of_mem_notMem hxjL hwL, hnd4L.2.1.1, hnd4L.2.1.2⟩,
      ⟨H.ne_of_adj hvr, (ne_of_disj hduv hu hv).symm, ne_of_disj hdvw hv hw,
      ne_of_notMem_mem hvL hqjL, ne_of_notMem_mem hvL hqL⟩,
      ⟨H.ne_of_adj hur.symm, hrw, ne_of_notMem_mem hrL hqjL, ne_of_notMem_mem hrL hqL⟩,
      ⟨ne_of_disj hduw hu hw, ne_of_notMem_mem huL hqjL, ne_of_notMem_mem huL hqL⟩,
      ⟨ne_of_notMem_mem hwL hqjL, ne_of_notMem_mem hwL hqL⟩,
      hnd4L.2.2⟩
  exact hno8 (W2LeafTriNoC5.cycle8_of_adj hnd8 hxxj h1 hvr hur.symm huw h2.symm hqqj.symm hxq.symm)

/-- Generic `C8-4`: an internal-edge vertex in `S x1` and an internal-edge vertex in `S x2`
cannot share a neighbor `r ∉ L01` distinct from `u', v'`. -/
private lemma c8_no_two_int_shared {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L01 : Finset W} {x x1 x2 u u' v v' r : W}
    (hxL : x ∈ L01) (hx1L : x1 ∈ L01) (hx2L : x2 ∈ L01)
    (hxx1 : H.Adj x x1) (hxx2 : H.Adj x x2) (hx12 : x1 ≠ x2)
    (hu : u ∈ (H.neighborFinset x1) \ L01) (hu' : u' ∈ (H.neighborFinset x1) \ L01)
    (hv : v ∈ (H.neighborFinset x2) \ L01) (hv' : v' ∈ (H.neighborFinset x2) \ L01)
    (hd : Disjoint ((H.neighborFinset x1) \ L01) ((H.neighborFinset x2) \ L01))
    (hrL : r ∉ L01) (hru' : r ≠ u') (hrv' : r ≠ v')
    (huu' : H.Adj u u') (hvv' : H.Adj v v') (hur : H.Adj u r) (hvr : H.Adj v r) : False := by
  have huL := (mem_sdiff.1 hu).2; have hu'L := (mem_sdiff.1 hu').2
  have hvL := (mem_sdiff.1 hv).2; have hv'L := (mem_sdiff.1 hv').2
  have h1 := (H.mem_neighborFinset x1 u').1 (mem_sdiff.1 hu').1
  have h2 := (H.mem_neighborFinset x2 v').1 (mem_sdiff.1 hv').1
  have hnd8 : ([x, x1, u', u, r, v, v', x2] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false, not_false_eq_true]
    exact ⟨⟨H.ne_of_adj hxx1, ne_of_mem_notMem hxL hu'L, ne_of_mem_notMem hxL huL,
      ne_of_mem_notMem hxL hrL, ne_of_mem_notMem hxL hvL, ne_of_mem_notMem hxL hv'L, H.ne_of_adj hxx2⟩,
      ⟨ne_of_mem_notMem hx1L hu'L, ne_of_mem_notMem hx1L huL, ne_of_mem_notMem hx1L hrL,
      ne_of_mem_notMem hx1L hvL, ne_of_mem_notMem hx1L hv'L, hx12⟩,
      ⟨H.ne_of_adj huu'.symm, hru'.symm, ne_of_disj hd hu' hv,
      ne_of_disj hd hu' hv', ne_of_notMem_mem hu'L hx2L⟩,
      ⟨H.ne_of_adj hur, ne_of_disj hd hu hv, ne_of_disj hd hu hv',
      ne_of_notMem_mem huL hx2L⟩,
      ⟨H.ne_of_adj hvr.symm, hrv', ne_of_notMem_mem hrL hx2L⟩,
      ⟨H.ne_of_adj hvv', ne_of_notMem_mem hvL hx2L⟩,
      ne_of_notMem_mem hv'L hx2L⟩
  exact hno8 (W2LeafTriNoC5.cycle8_of_adj hnd8 hxx1 h1 huu'.symm hur hvr.symm hvv' h2.symm hxx2.symm)

/-- Generic `C8-5`: two distinct vertices `u1, u2 ∈ S xi` cannot touch opposite halves `S q1, S q2`. -/
private lemma c8_no_two_touch_opp {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L01 : Finset W} {xi q q1 q2 u1 u2 w1 w2 : W}
    (hxiL : xi ∈ L01) (hqL : q ∈ L01) (hq1L : q1 ∈ L01) (hq2L : q2 ∈ L01)
    (hqq1 : H.Adj q q1) (hqq2 : H.Adj q q2)
    (hnd4L : ([xi, q1, q, q2] : List W).Nodup)
    (hu1 : u1 ∈ (H.neighborFinset xi) \ L01) (hu2 : u2 ∈ (H.neighborFinset xi) \ L01)
    (hu12 : u1 ≠ u2)
    (hw1 : w1 ∈ (H.neighborFinset q1) \ L01) (hw2 : w2 ∈ (H.neighborFinset q2) \ L01)
    (hd1 : Disjoint ((H.neighborFinset xi) \ L01) ((H.neighborFinset q1) \ L01))
    (hd2 : Disjoint ((H.neighborFinset xi) \ L01) ((H.neighborFinset q2) \ L01))
    (hdw : Disjoint ((H.neighborFinset q1) \ L01) ((H.neighborFinset q2) \ L01))
    (h1 : H.Adj u1 w1) (h2 : H.Adj u2 w2) : False := by
  have hu1L := (mem_sdiff.1 hu1).2; have hu2L := (mem_sdiff.1 hu2).2
  have hw1L := (mem_sdiff.1 hw1).2; have hw2L := (mem_sdiff.1 hw2).2
  have ha1 := (H.mem_neighborFinset xi u1).1 (mem_sdiff.1 hu1).1
  have ha2 := (H.mem_neighborFinset xi u2).1 (mem_sdiff.1 hu2).1
  have hb1 := (H.mem_neighborFinset q1 w1).1 (mem_sdiff.1 hw1).1
  have hb2 := (H.mem_neighborFinset q2 w2).1 (mem_sdiff.1 hw2).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false, not_false_eq_true] at hnd4L
  have hnd8 : ([xi, u1, w1, q1, q, q2, w2, u2] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false, not_false_eq_true]
    exact ⟨⟨ne_of_mem_notMem hxiL hu1L, ne_of_mem_notMem hxiL hw1L, hnd4L.1.1, hnd4L.1.2.1,
      hnd4L.1.2.2, ne_of_mem_notMem hxiL hw2L, ne_of_mem_notMem hxiL hu2L⟩,
      ⟨ne_of_disj hd1 hu1 hw1, ne_of_notMem_mem hu1L hq1L, ne_of_notMem_mem hu1L hqL,
      ne_of_notMem_mem hu1L hq2L, ne_of_disj hd2 hu1 hw2, hu12⟩,
      ⟨ne_of_notMem_mem hw1L hq1L, ne_of_notMem_mem hw1L hqL, ne_of_notMem_mem hw1L hq2L,
      ne_of_disj hdw hw1 hw2, (ne_of_disj hd1 hu2 hw1).symm⟩,
      ⟨hnd4L.2.1.1, hnd4L.2.1.2, ne_of_mem_notMem hq1L hw2L, ne_of_mem_notMem hq1L hu2L⟩,
      ⟨hnd4L.2.2, ne_of_mem_notMem hqL hw2L, ne_of_mem_notMem hqL hu2L⟩,
      ⟨ne_of_mem_notMem hq2L hw2L, ne_of_mem_notMem hq2L hu2L⟩,
      (ne_of_disj hd2 hu2 hw2).symm⟩
  exact hno8 (W2LeafTriNoC5.cycle8_of_adj hnd8 ha1 h1 hb1.symm hqq1.symm hqq2 hb2 h2.symm ha2.symm)

/-- Generic `C5`/`C8-6`: for a bowtie `c1 ~ c2`, `u ∈ S c1` and `v ∈ S c2` cannot both touch `S qj`. -/
private lemma c8_bowtie_opp_no_same_S {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L01 : Finset W} {c c1 c2 qj u v w1 w2 : W}
    (hcL : c ∈ L01) (hc1L : c1 ∈ L01) (hc2L : c2 ∈ L01) (hqjL : qj ∈ L01)
    (hcc1 : H.Adj c c1) (hcc2 : H.Adj c c2) (hc12 : H.Adj c1 c2)
    (hnd4L : ([c1, c, c2, qj] : List W).Nodup)
    (hu : u ∈ (H.neighborFinset c1) \ L01) (hv : v ∈ (H.neighborFinset c2) \ L01)
    (hw1 : w1 ∈ (H.neighborFinset qj) \ L01) (hw2 : w2 ∈ (H.neighborFinset qj) \ L01)
    (hdc : Disjoint ((H.neighborFinset c1) \ L01) ((H.neighborFinset c2) \ L01))
    (hd1 : Disjoint ((H.neighborFinset c1) \ L01) ((H.neighborFinset qj) \ L01))
    (hd2 : Disjoint ((H.neighborFinset c2) \ L01) ((H.neighborFinset qj) \ L01))
    (h1 : H.Adj u w1) (h2 : H.Adj v w2) : False := by
  have huL := (mem_sdiff.1 hu).2; have hvL := (mem_sdiff.1 hv).2
  have hw1L := (mem_sdiff.1 hw1).2; have hw2L := (mem_sdiff.1 hw2).2
  have hau := (H.mem_neighborFinset c1 u).1 (mem_sdiff.1 hu).1
  have hbv := (H.mem_neighborFinset c2 v).1 (mem_sdiff.1 hv).1
  have hqw1 := (H.mem_neighborFinset qj w1).1 (mem_sdiff.1 hw1).1
  have hqw2 := (H.mem_neighborFinset qj w2).1 (mem_sdiff.1 hw2).1
  have huv : u ≠ v := ne_of_disj hdc hu hv
  by_cases hw12 : w1 = w2
  · subst hw12
    have hnd5 : ([c1, u, w1, v, c2] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, and_true, or_false, not_false_eq_true]
      exact ⟨⟨ne_of_mem_notMem hc1L huL, ne_of_mem_notMem hc1L hw1L, ne_of_mem_notMem hc1L hvL, H.ne_of_adj hc12⟩,
        ⟨H.ne_of_adj h1, huv, ne_of_notMem_mem huL hc2L⟩,
        ⟨H.ne_of_adj h2.symm, ne_of_notMem_mem hw1L hc2L⟩,
        ne_of_notMem_mem hvL hc2L⟩
    exact hno5 (W2LeafTriNoC5.cycle5_of_adj hnd5 hau h1 h2.symm hbv.symm hc12.symm)
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false, not_false_eq_true] at hnd4L
    have hnd8 : ([c1, c, c2, v, w2, qj, w1, u] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, and_true, or_false, not_false_eq_true]
      exact ⟨⟨hnd4L.1.1, hnd4L.1.2.1, ne_of_mem_notMem hc1L hvL, ne_of_mem_notMem hc1L hw2L,
        hnd4L.1.2.2, ne_of_mem_notMem hc1L hw1L, ne_of_mem_notMem hc1L huL⟩,
        ⟨hnd4L.2.1.1, ne_of_mem_notMem hcL hvL, ne_of_mem_notMem hcL hw2L, hnd4L.2.1.2,
        ne_of_mem_notMem hcL hw1L, ne_of_mem_notMem hcL huL⟩,
        ⟨ne_of_mem_notMem hc2L hvL, ne_of_mem_notMem hc2L hw2L, hnd4L.2.2,
        ne_of_mem_notMem hc2L hw1L, ne_of_mem_notMem hc2L huL⟩,
        ⟨ne_of_disj hd2 hv hw2, ne_of_notMem_mem hvL hqjL,
        ne_of_disj hd2 hv hw1, huv.symm⟩,
        ⟨ne_of_notMem_mem hw2L hqjL, Ne.symm hw12, (ne_of_disj hd1 hu hw2).symm⟩,
        ⟨ne_of_mem_notMem hqjL hw1L, ne_of_mem_notMem hqjL huL⟩,
        (ne_of_disj hd1 hu hw1).symm⟩
    exact hno8 (W2LeafTriNoC5.cycle8_of_adj hnd8 hcc1.symm hcc2 hbv h2 hqw2.symm hqw1 h1.symm hau.symm)

/-- Generic `C8-7`: no edge between `r1 ∈ L3(X)` and `r2 ∈ L3(Y)` from distinct corners `x, y`. -/
private lemma c8_no_L3_cross_edge {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L01 : Finset W} {x xi y yj u w r1 r2 : W}
    (hxL : x ∈ L01) (hxiL : xi ∈ L01) (hyL : y ∈ L01) (hyjL : yj ∈ L01)
    (hxy : H.Adj x y) (hxxi : H.Adj x xi) (hyyj : H.Adj y yj)
    (hnd4L : ([x, xi, yj, y] : List W).Nodup)
    (hu : u ∈ (H.neighborFinset xi) \ L01) (hw : w ∈ (H.neighborFinset yj) \ L01)
    (hduw : Disjoint ((H.neighborFinset xi) \ L01) ((H.neighborFinset yj) \ L01))
    (hr1L : r1 ∉ L01) (hr2L : r2 ∉ L01) (hr1w : r1 ≠ w) (hr2u : r2 ≠ u)
    (hur1 : H.Adj u r1) (hwr2 : H.Adj w r2) (h12 : H.Adj r1 r2) : False := by
  have huL := (mem_sdiff.1 hu).2; have hwL := (mem_sdiff.1 hw).2
  have h1 := (H.mem_neighborFinset xi u).1 (mem_sdiff.1 hu).1
  have h2 := (H.mem_neighborFinset yj w).1 (mem_sdiff.1 hw).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false, not_false_eq_true] at hnd4L
  have hnd8 : ([x, xi, u, r1, r2, w, yj, y] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false, not_false_eq_true]
    exact ⟨⟨hnd4L.1.1, ne_of_mem_notMem hxL huL, ne_of_mem_notMem hxL hr1L, ne_of_mem_notMem hxL hr2L,
      ne_of_mem_notMem hxL hwL, hnd4L.1.2.1, hnd4L.1.2.2⟩,
      ⟨ne_of_mem_notMem hxiL huL, ne_of_mem_notMem hxiL hr1L, ne_of_mem_notMem hxiL hr2L,
      ne_of_mem_notMem hxiL hwL, hnd4L.2.1.1, hnd4L.2.1.2⟩,
      ⟨H.ne_of_adj hur1, hr2u.symm, ne_of_disj hduw hu hw,
      ne_of_notMem_mem huL hyjL, ne_of_notMem_mem huL hyL⟩,
      ⟨H.ne_of_adj h12, hr1w, ne_of_notMem_mem hr1L hyjL, ne_of_notMem_mem hr1L hyL⟩,
      ⟨H.ne_of_adj hwr2.symm, ne_of_notMem_mem hr2L hyjL, ne_of_notMem_mem hr2L hyL⟩,
      ⟨ne_of_notMem_mem hwL hyjL, ne_of_notMem_mem hwL hyL⟩,
      hnd4L.2.2⟩
  exact hno8 (W2LeafTriNoC5.cycle8_of_adj hnd8 hxxi h1 hur1 h12 hwr2.symm h2.symm hyyj.symm hxy.symm)

/-- Generic `C4`: any vertex `u ∈ S xi` has at most 1 neighbor in any `S q` (with `q ∈ L01`). -/
private lemma card_nbr_in_S_le_one {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {L01 : Finset W} {q u : W} (hqL : q ∈ L01) (huL : u ∉ L01) :
    ((H.neighborFinset u) ∩ ((H.neighborFinset q) \ L01)).card ≤ 1 := by
  refine Finset.card_le_one.2 ?_
  intro v1 hv1 v2 hv2
  have h1 := (H.mem_neighborFinset u v1).1 (mem_inter.1 hv1).1
  have h2 := (H.mem_neighborFinset u v2).1 (mem_inter.1 hv2).1
  have hq1 := (H.mem_neighborFinset q v1).1 (mem_sdiff.1 (mem_inter.1 hv1).2).1
  have hq2 := (H.mem_neighborFinset q v2).1 (mem_sdiff.1 (mem_inter.1 hv2).2).1
  rcases hc4 u v1 q v2 h1 hq1.symm hq2 h2.symm with h | h
  · exact (huL (h ▸ hqL)).elim
  · exact h

/-- Generic degree-4 neighbor-set cardinality of `S x1` when `¬ H.Adj x1 x2`. -/
private lemma card_S_nonbow {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {x y z x1 x2 y1 y2 z1 z2 : W}
    (hxy : H.Adj x y) (hzx : H.Adj z x)
    (hNy : H.neighborFinset y = {x, z, y1, y2})
    (hNz : H.neighborFinset z = {x, y, z1, z2})
    (hxx1 : H.Adj x x1) (hyy1 : H.Adj y y1) (hyy2 : H.Adj y y2)
    (hzz1 : H.Adj z z1) (hzz2 : H.Adj z z2)
    (hnd9 : ([x, y, z, x1, x2, y1, y2, z1, z2] : List W).Nodup)
    (hnx12 : ¬ H.Adj x1 x2) :
    ((H.neighborFinset x1) \ ({x, y, z, x1, x2, y1, y2, z1, z2} : Finset W)).card = 3 := by
  let L01 : Finset W := {x, y, z, x1, x2, y1, y2, z1, z2}
  have hne : ∀ {i j : Fin 9}, i ≠ j →
      ([x, y, z, x1, x2, y1, y2, z1, z2] : List W)[i.val]'i.isLt ≠
      ([x, y, z, x1, x2, y1, y2, z1, z2] : List W)[j.val]'j.isLt := by
    intro i j hij h
    exact hij (Fin.ext (congrArg (@Fin.val 9) ((List.nodup_iff_injective_getElem.mp hnd9)
      (a₁ := ⟨i.val, i.isLt⟩) (a₂ := ⟨j.val, j.isLt⟩) h)))
  have hcap : (H.neighborFinset x1) ∩ L01 = {x} := by
    ext v
    simp only [mem_inter, H.mem_neighborFinset, mem_singleton, L01, mem_insert]
    constructor
    · rintro ⟨hv, h⟩
      rcases h with rfl | h | h | h | h | h | h | h | h
      · rfl
      · exfalso; rw [h] at hv
        have : x1 ∈ H.neighborFinset y := (H.mem_neighborFinset y x1).2 hv.symm
        rw [hNy] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h' | h'
        · exact hne (i := 3) (j := 0) (by decide) h'
        · exact hne (i := 3) (j := 2) (by decide) h'
        · exact hne (i := 3) (j := 5) (by decide) h'
        · exact hne (i := 3) (j := 6) (by decide) h'
      · exfalso; rw [h] at hv
        have : x1 ∈ H.neighborFinset z := (H.mem_neighborFinset z x1).2 hv.symm
        rw [hNz] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h' | h'
        · exact hne (i := 3) (j := 0) (by decide) h'
        · exact hne (i := 3) (j := 1) (by decide) h'
        · exact hne (i := 3) (j := 7) (by decide) h'
        · exact hne (i := 3) (j := 8) (by decide) h'
      · rw [h] at hv; exact (H.loopless.irrefl _ hv).elim
      · rw [h] at hv; exact (hnx12 hv).elim
      · rw [h] at hv; rcases hc4 x x1 y1 y hxx1 hv hyy1.symm hxy.symm with h' | h'
        · exact (hne (i := 0) (j := 5) (by decide) h').elim
        · exact (hne (i := 3) (j := 1) (by decide) h').elim
      · rw [h] at hv; rcases hc4 x x1 y2 y hxx1 hv hyy2.symm hxy.symm with h' | h'
        · exact (hne (i := 0) (j := 6) (by decide) h').elim
        · exact (hne (i := 3) (j := 1) (by decide) h').elim
      · rw [h] at hv; rcases hc4 x x1 z1 z hxx1 hv hzz1.symm hzx with h' | h'
        · exact (hne (i := 0) (j := 7) (by decide) h').elim
        · exact (hne (i := 3) (j := 2) (by decide) h').elim
      · rw [h] at hv; rcases hc4 x x1 z2 z hxx1 hv hzz2.symm hzx with h' | h'
        · exact (hne (i := 0) (j := 8) (by decide) h').elim
        · exact (hne (i := 3) (j := 2) (by decide) h').elim
    · rintro rfl; exact ⟨hxx1.symm, Or.inl rfl⟩
  have h1 := Finset.card_sdiff_add_card_inter (H.neighborFinset x1) L01
  rw [hcap, card_singleton, card_neighborFinset_eq_degree, h4 x1] at h1
  dsimp only [L01] at h1
  omega

/-- Generic degree-4 neighbor-set cardinality of `S c1` when `H.Adj c1 c2`. -/
private lemma card_S_bow {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {c a b c1 c2 a1 a2 b1 b2 : W}
    (hca : H.Adj c a) (hbc : H.Adj b c)
    (hNa : H.neighborFinset a = {b, c, a1, a2})
    (hNb : H.neighborFinset b = {a, c, b1, b2})
    (hcc1 : H.Adj c c1) (haa1 : H.Adj a a1) (haa2 : H.Adj a a2)
    (hbb1 : H.Adj b b1) (hbb2 : H.Adj b b2)
    (hnd9 : ([c, a, b, c1, c2, a1, a2, b1, b2] : List W).Nodup)
    (hc12 : H.Adj c1 c2) :
    ((H.neighborFinset c1) \ ({c, a, b, c1, c2, a1, a2, b1, b2} : Finset W)).card = 2 := by
  let L01 : Finset W := {c, a, b, c1, c2, a1, a2, b1, b2}
  have hne : ∀ {i j : Fin 9}, i ≠ j →
      ([c, a, b, c1, c2, a1, a2, b1, b2] : List W)[i.val] ≠
      ([c, a, b, c1, c2, a1, a2, b1, b2] : List W)[j.val] := by
    intro i j hij h
    exact hij (Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd9)
      (a₁ := ⟨i.val, i.isLt⟩) (a₂ := ⟨j.val, j.isLt⟩) h)))
  have hcap : (H.neighborFinset c1) ∩ L01 = {c, c2} := by
    ext v
    simp only [mem_inter, H.mem_neighborFinset, mem_singleton, L01, mem_insert]
    constructor
    · rintro ⟨hv, h⟩
      rcases h with rfl | h | h | h | rfl | h | h | h | h
      · exact Or.inl rfl
      · exfalso; rw [h] at hv
        have : c1 ∈ H.neighborFinset a := (H.mem_neighborFinset a c1).2 hv.symm
        rw [hNa] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h' | h'
        · exact hne (i := 3) (j := 2) (by decide) h'
        · exact hne (i := 3) (j := 0) (by decide) h'
        · exact hne (i := 3) (j := 5) (by decide) h'
        · exact hne (i := 3) (j := 6) (by decide) h'
      · exfalso; rw [h] at hv
        have : c1 ∈ H.neighborFinset b := (H.mem_neighborFinset b c1).2 hv.symm
        rw [hNb] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h' | h'
        · exact hne (i := 3) (j := 1) (by decide) h'
        · exact hne (i := 3) (j := 0) (by decide) h'
        · exact hne (i := 3) (j := 7) (by decide) h'
        · exact hne (i := 3) (j := 8) (by decide) h'
      · rw [h] at hv; exact (H.loopless.irrefl _ hv).elim
      · exact Or.inr rfl
      · rw [h] at hv; rcases hc4 c c1 a1 a hcc1 hv haa1.symm hca.symm with h' | h'
        · exact (hne (i := 0) (j := 5) (by decide) h').elim
        · exact (hne (i := 3) (j := 1) (by decide) h').elim
      · rw [h] at hv; rcases hc4 c c1 a2 a hcc1 hv haa2.symm hca.symm with h' | h'
        · exact (hne (i := 0) (j := 6) (by decide) h').elim
        · exact (hne (i := 3) (j := 1) (by decide) h').elim
      · rw [h] at hv; rcases hc4 c c1 b1 b hcc1 hv hbb1.symm hbc with h' | h'
        · exact (hne (i := 0) (j := 7) (by decide) h').elim
        · exact (hne (i := 3) (j := 2) (by decide) h').elim
      · rw [h] at hv; rcases hc4 c c1 b2 b hcc1 hv hbb2.symm hbc with h' | h'
        · exact (hne (i := 0) (j := 8) (by decide) h').elim
        · exact (hne (i := 3) (j := 2) (by decide) h').elim
    · rintro (rfl | rfl)
      · exact ⟨hcc1.symm, Or.inl rfl⟩
      · exact ⟨hc12, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  have hcc2_ne : c ≠ c2 := hne (i := 0) (j := 4) (by decide)
  have h1 := Finset.card_sdiff_add_card_inter (H.neighborFinset c1) L01
  rw [hcap, card_pair hcc2_ne, card_neighborFinset_eq_degree, h4 c1] at h1
  dsimp only [L01] at h1
  omega

/-- Abstract degree-split for `u ∈ S q` when `L01 = {x, y, z, x1, x2, y1, y2, z1, z2}` and the
6 `S`-sets are pairwise disjoint. -/
private lemma deg_split_in_S {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    {L01 S1 S2 Y2 Z2 : Finset W} {x y z x1 x2 y1 y2 z1 z2 u : W}
    (hL01 : L01 = {x, y, z, x1, x2, y1, y2, z1, z2})
    (hNx : H.neighborFinset x = {y, z, x1, x2})
    (hNy : H.neighborFinset y = {x, z, y1, y2})
    (hNz : H.neighborFinset z = {x, y, z1, z2})
    (hS1 : S1 = (H.neighborFinset x1) \ L01)
    (hS2 : S2 = (H.neighborFinset x2) \ L01)
    (hY2 : Y2 = ((H.neighborFinset y1) \ L01) ∪ ((H.neighborFinset y2) \ L01))
    (hZ2 : Z2 = ((H.neighborFinset z1) \ L01) ∪ ((H.neighborFinset z2) \ L01))
    (hx1L : x1 ∈ L01)
    (hd_12 : Disjoint S1 S2) (hd_1Y : Disjoint S1 Y2) (hd_1Z : Disjoint S1 Z2)
    (hno12 : ∀ a ∈ S1, ∀ b ∈ S2, ¬ H.Adj a b)
    (hu : u ∈ S1) :
    let L012 := L01 ∪ ((S1 ∪ S2) ∪ Y2 ∪ Z2)
    ((H.neighborFinset u) ∩ S1).card +
    ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).card +
    ((H.neighborFinset u) \ L012).card = 3 := by
  intro L012
  have hu' : u ∈ (H.neighborFinset x1) \ L01 := hS1 ▸ hu
  have huL : u ∉ L01 := (mem_sdiff.1 hu').2
  have hx1u : H.Adj x1 u := (H.mem_neighborFinset x1 u).1 (mem_sdiff.1 hu').1
  have hcapL01 : (H.neighborFinset u) ∩ L01 = {x1} := by
    ext v; simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨huv, hvL⟩
      rw [hL01] at hvL; simp only [mem_insert, mem_singleton] at hvL
      rcases hvL with h | h | h | h | h | h | h | h | h
      · exfalso; rw [h] at huv; have : u ∈ H.neighborFinset x := (H.mem_neighborFinset x u).2 huv.symm
        rw [hNx] at this; apply huL; rw [hL01]; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl <;> tauto
      · exfalso; rw [h] at huv; have : u ∈ H.neighborFinset y := (H.mem_neighborFinset y u).2 huv.symm
        rw [hNy] at this; apply huL; rw [hL01]; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl <;> tauto
      · exfalso; rw [h] at huv; have : u ∈ H.neighborFinset z := (H.mem_neighborFinset z u).2 huv.symm
        rw [hNz] at this; apply huL; rw [hL01]; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl <;> tauto
      · exact h
      · exfalso; rw [h] at huv; exact Finset.disjoint_left.1 hd_12 hu (hS2.symm ▸ mem_sdiff.2 ⟨(H.mem_neighborFinset x2 u).2 huv.symm, huL⟩)
      · exfalso; rw [h] at huv; exact Finset.disjoint_left.1 hd_1Y hu (hY2.symm ▸ mem_union_left _ (mem_sdiff.2 ⟨(H.mem_neighborFinset y1 u).2 huv.symm, huL⟩))
      · exfalso; rw [h] at huv; exact Finset.disjoint_left.1 hd_1Y hu (hY2.symm ▸ mem_union_right _ (mem_sdiff.2 ⟨(H.mem_neighborFinset y2 u).2 huv.symm, huL⟩))
      · exfalso; rw [h] at huv; exact Finset.disjoint_left.1 hd_1Z hu (hZ2.symm ▸ mem_union_left _ (mem_sdiff.2 ⟨(H.mem_neighborFinset z1 u).2 huv.symm, huL⟩))
      · exfalso; rw [h] at huv; exact Finset.disjoint_left.1 hd_1Z hu (hZ2.symm ▸ mem_union_right _ (mem_sdiff.2 ⟨(H.mem_neighborFinset z2 u).2 huv.symm, huL⟩))
    · rintro rfl; exact ⟨hx1u.symm, hx1L⟩
  have hcapL012 : (H.neighborFinset u) ∩ L012 =
      ({x1} : Finset W) ∪ ((H.neighborFinset u) ∩ S1) ∪ ((H.neighborFinset u) ∩ (Y2 ∪ Z2)) := by
    ext v; simp only [mem_inter, L012, mem_union, mem_singleton]
    constructor
    · rintro ⟨huv, hvL | (((hv1 | hv2) | hvY) | hvZ)⟩
      · have : v ∈ (H.neighborFinset u) ∩ L01 := mem_inter.2 ⟨huv, hvL⟩
        rw [hcapL01, mem_singleton] at this; exact Or.inl (Or.inl this)
      · exact Or.inl (Or.inr ⟨huv, hv1⟩)
      · exact (hno12 u hu v hv2 ((H.mem_neighborFinset u v).1 huv)).elim
      · exact Or.inr ⟨huv, Or.inl hvY⟩
      · exact Or.inr ⟨huv, Or.inr hvZ⟩
    · rintro ((h | ⟨huv, hv1⟩) | ⟨huv, hvY | hvZ⟩)
      · rw [h]; exact ⟨(H.mem_neighborFinset u x1).2 hx1u.symm, Or.inl hx1L⟩
      · exact ⟨huv, Or.inr (Or.inl (Or.inl (Or.inl hv1)))⟩
      · exact ⟨huv, Or.inr (Or.inl (Or.inr hvY))⟩
      · exact ⟨huv, Or.inr (Or.inr hvZ)⟩
  have hd1 : Disjoint ({x1} : Finset W) ((H.neighborFinset u) ∩ S1) := by
    rw [Finset.disjoint_singleton_left]; intro h
    have : x1 ∈ (H.neighborFinset x1) \ L01 := hS1 ▸ (mem_inter.1 h).2
    exact (mem_sdiff.1 this).2 hx1L
  have hd2 : Disjoint ({x1} ∪ ((H.neighborFinset u) ∩ S1)) ((H.neighborFinset u) ∩ (Y2 ∪ Z2)) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hvYZ := (mem_inter.1 hv2).2
    rcases mem_union.1 hv1 with hvx | hvS
    · rw [mem_singleton] at hvx; subst hvx
      rcases mem_union.1 hvYZ with hvY | hvZ
      · rw [hY2] at hvY; rcases mem_union.1 hvY with h | h <;> exact (mem_sdiff.1 h).2 hx1L
      · rw [hZ2] at hvZ; rcases mem_union.1 hvZ with h | h <;> exact (mem_sdiff.1 h).2 hx1L
    · rcases mem_union.1 hvYZ with hvY | hvZ
      · exact Finset.disjoint_left.1 hd_1Y (mem_inter.1 hvS).2 hvY
      · exact Finset.disjoint_left.1 hd_1Z (mem_inter.1 hvS).2 hvZ
  have hcard_cap : ((H.neighborFinset u) ∩ L012).card =
      1 + ((H.neighborFinset u) ∩ S1).card + ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).card := by
    rw [hcapL012, card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]
  have htot := Finset.card_sdiff_add_card_inter (H.neighborFinset u) L012
  rw [hcard_cap, card_neighborFinset_eq_degree, h4 u] at htot
  omega

/-- Abstract per-half summary for a size-3 branch `S1 = S x1`: computes `|S1.biUnion N3|`
in terms of `(Pi, Ii, Fi)`, proves `|Ii| ∈ {0, 2}`, proves `pi >= 5` when `Pi = S1`,
and proves `|Ii| = 2` if `x1` lies in a triangle inside `S1`. -/
private lemma half_S_card3_summary {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {L01 L012 S1 Sy1 Sy2 Sz1 Sz2 : Finset W} {x1 : W}
    (hx1L : x1 ∈ L01) (hL01_sub : L01 ⊆ L012)
    (hS1_card : S1.card = 3)
    (hS1_adj : ∀ u ∈ S1, H.Adj x1 u)
    (hdeg_split : ∀ u ∈ S1,
      ((H.neighborFinset u) ∩ S1).card +
      ((H.neighborFinset u) ∩ ((Sy1 ∪ Sy2) ∪ (Sz1 ∪ Sz2))).card +
      ((H.neighborFinset u) \ L012).card = 3)
    (hint_le1 : ∀ u ∈ S1, ((H.neighborFinset u) ∩ S1).card ≤ 1)
    (hhalf_le1 : ∀ u ∈ S1,
      ((H.neighborFinset u) ∩ Sy1).card ≤ 1 ∧
      ((H.neighborFinset u) ∩ Sy2).card ≤ 1 ∧
      ((H.neighborFinset u) ∩ Sz1).card ≤ 1 ∧
      ((H.neighborFinset u) ∩ Sz2).card ≤ 1)
    (hno_YZ : ∀ u ∈ S1, ∀ w1 ∈ Sy1 ∪ Sy2, ∀ w2 ∈ Sz1 ∪ Sz2, H.Adj u w1 → ¬ H.Adj u w2)
    (hno_int_cr : ∀ u ∈ S1, ∀ u' ∈ S1, H.Adj u u' →
      ∀ w ∈ (Sy1 ∪ Sy2) ∪ (Sz1 ∪ Sz2), ¬ H.Adj u w)
    (hno_opp_Y : ∀ u1 ∈ S1, ∀ u2 ∈ S1, u1 ≠ u2 → ∀ w1 ∈ Sy1, ∀ w2 ∈ Sy2, H.Adj u1 w1 → ¬ H.Adj u2 w2)
    (hno_opp_Z : ∀ u1 ∈ S1, ∀ u2 ∈ S1, u1 ≠ u2 → ∀ w1 ∈ Sz1, ∀ w2 ∈ Sz2, H.Adj u1 w1 → ¬ H.Adj u2 w2) :
    let Y2 := Sy1 ∪ Sy2
    let Z2 := Sz1 ∪ Sz2
    let N3 : W → Finset W := fun u => (H.neighborFinset u) \ L012
    let Pi := S1.filter (fun u => ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).Nonempty)
    let Ii := S1.filter (fun u => ((H.neighborFinset u) ∩ S1).Nonempty)
    let Fi := S1.filter (fun u => ¬ ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).Nonempty ∧
        ¬ ((H.neighborFinset u) ∩ S1).Nonempty)
    let pi := ∑ u ∈ Pi, (N3 u).card
    (S1.biUnion N3).card = pi + 2 * Ii.card + 3 * Fi.card ∧
    (Ii.card = 0 ∨ Ii.card = 2) ∧
    Pi.card + Ii.card + Fi.card = 3 ∧
    (Ii.card = 0 → Fi.card = 0 → 5 ≤ pi) ∧
    Pi.card ≤ pi := by
  intro Y2 Z2 N3 Pi Ii Fi pi
  have hcross_le2 : ∀ u ∈ S1, ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).card ≤ 2 := by
    intro u hu
    obtain ⟨hy1, hy2, hz1, hz2⟩ := hhalf_le1 u hu
    by_cases hY : ((H.neighborFinset u) ∩ Y2).Nonempty
    · obtain ⟨wY, hwY⟩ := hY
      have hsub : (H.neighborFinset u) ∩ (Y2 ∪ Z2) ⊆
          ((H.neighborFinset u) ∩ Sy1) ∪ ((H.neighborFinset u) ∩ Sy2) := by
        intro w hw
        rcases mem_union.1 (mem_inter.1 hw).2 with hwY' | hwZ'
        · rcases mem_union.1 hwY' with h1 | h2
          · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h1⟩)
          · exact mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h2⟩)
        · exact (hno_YZ u hu wY (mem_inter.1 hwY).2 w hwZ'
            ((H.mem_neighborFinset u wY).1 (mem_inter.1 hwY).1)
            ((H.mem_neighborFinset u w).1 (mem_inter.1 hw).1)).elim
      exact (card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty] at hY
      have hsub : (H.neighborFinset u) ∩ (Y2 ∪ Z2) ⊆
          ((H.neighborFinset u) ∩ Sz1) ∪ ((H.neighborFinset u) ∩ Sz2) := by
        intro w hw
        rcases mem_union.1 (mem_inter.1 hw).2 with hwY' | hwZ'
        · exfalso; have : w ∈ (H.neighborFinset u) ∩ Y2 := mem_inter.2 ⟨(mem_inter.1 hw).1, hwY'⟩
          rw [hY] at this; simp at this
        · rcases mem_union.1 hwZ' with h1 | h2
          · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h1⟩)
          · exact mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h2⟩)
      exact (card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hPI_disj : Disjoint Pi Ii := by
    rw [Finset.disjoint_left]; intro u huP huI
    obtain ⟨w, hw⟩ := (mem_filter.1 huP).2
    obtain ⟨u', hu'⟩ := (mem_filter.1 huI).2
    exact hno_int_cr u (mem_filter.1 huP).1 u' (mem_inter.1 hu').2
      ((H.mem_neighborFinset u u').1 (mem_inter.1 hu').1) w (mem_inter.1 hw).2
      ((H.mem_neighborFinset u w).1 (mem_inter.1 hw).1)
  have hPF_disj : Disjoint Pi Fi := by
    rw [Finset.disjoint_left]; intro u hP hF; exact (mem_filter.1 hF).2.1 (mem_filter.1 hP).2
  have hIF_disj : Disjoint Ii Fi := by
    rw [Finset.disjoint_left]; intro u hI hF; exact (mem_filter.1 hF).2.2 (mem_filter.1 hI).2
  have hpart : S1 = Pi ∪ Ii ∪ Fi := by
    ext u; simp only [Pi, Ii, Fi, mem_union, mem_filter]; tauto
  have hcard_part : Pi.card + Ii.card + Fi.card = 3 := by
    have h1 : (Pi ∪ Ii ∪ Fi).card = Pi.card + Ii.card + Fi.card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hPF_disj, hIF_disj⟩),
        card_union_of_disjoint hPI_disj]
    rw [← hpart, hS1_card] at h1; omega
  have hN3_disj : (S1 : Set W).PairwiseDisjoint N3 := by
    intro u1 hu1 u2 hu2 hne12
    show Disjoint (N3 u1) (N3 u2)
    rw [Finset.disjoint_left]; intro r hr1 hr2
    have h1 := (H.mem_neighborFinset u1 r).1 (mem_sdiff.1 hr1).1
    have h2 := (H.mem_neighborFinset u2 r).1 (mem_sdiff.1 hr2).1
    rcases hc4 x1 u1 r u2 (hS1_adj u1 hu1) h1 h2.symm (hS1_adj u2 hu2).symm with h | h
    · exact (mem_sdiff.1 hr1).2 (hL01_sub (h ▸ hx1L))
    · exact hne12 h
  have hbiUnion_card : (S1.biUnion N3).card = pi + 2 * Ii.card + 3 * Fi.card := by
    rw [Finset.card_biUnion hN3_disj, hpart,
      Finset.sum_union (Finset.disjoint_union_left.2 ⟨hPF_disj, hIF_disj⟩),
      Finset.sum_union hPI_disj]
    have hI_sum : ∑ u ∈ Ii, (N3 u).card = 2 * Ii.card := by
      have hconst : ∀ u ∈ Ii, (N3 u).card = 2 := by
        intro u huI
        have huS := (mem_filter.1 huI).1
        have hpos : 0 < ((H.neighborFinset u) ∩ S1).card := Finset.card_pos.2 (mem_filter.1 huI).2
        have hle1 := hint_le1 u huS
        have hcr0 : ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact Finset.disjoint_left.1 hPI_disj (mem_filter.2 ⟨huS, ⟨w, hw⟩⟩) huI
        have hsp := hdeg_split u huS
        dsimp only [N3, Y2, Z2] at *; omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hF_sum : ∑ u ∈ Fi, (N3 u).card = 3 * Fi.card := by
      have hconst : ∀ u ∈ Fi, (N3 u).card = 3 := by
        intro u huF
        have huS := (mem_filter.1 huF).1
        have h1 : ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]; exact (mem_filter.1 huF).2.1
        have h2 : ((H.neighborFinset u) ∩ S1).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]; exact (mem_filter.1 huF).2.2
        have hsp := hdeg_split u huS
        dsimp only [N3, Y2, Z2] at *; omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hI_sum, hF_sum]
  have hP_ge1 : ∀ u ∈ Pi, 1 ≤ (N3 u).card := by
    intro u huP
    have huS := (mem_filter.1 huP).1
    have hint0 : ((H.neighborFinset u) ∩ S1).card = 0 := by
      rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
      intro hne'; exact Finset.disjoint_left.1 hPI_disj huP (mem_filter.2 ⟨huS, hne'⟩)
    have hcr := hcross_le2 u huS
    have hsp := hdeg_split u huS
    dsimp only [N3, Y2, Z2] at *; omega
  have hI_card : Ii.card = 0 ∨ Ii.card = 2 := by
    by_cases hIemp : Ii = ∅
    · exact Or.inl (by rw [hIemp]; simp)
    · right
      obtain ⟨a0, ha0I⟩ := Finset.nonempty_iff_ne_empty.2 hIemp
      have ha0S := (mem_filter.1 ha0I).1
      obtain ⟨b0, hb0⟩ := (mem_filter.1 ha0I).2
      have hb0S := (mem_inter.1 hb0).2
      have hab0 := (H.mem_neighborFinset a0 b0).1 (mem_inter.1 hb0).1
      have hab0_ne : a0 ≠ b0 := H.ne_of_adj hab0
      have hb0I : b0 ∈ Ii := mem_filter.2 ⟨hb0S, ⟨a0, mem_inter.2 ⟨(H.mem_neighborFinset b0 a0).2 hab0.symm, ha0S⟩⟩⟩
      have hIeq : Ii = {a0, b0} := by
        ext c0; simp only [mem_insert, mem_singleton]
        constructor
        · intro hc0I
          by_contra hc_ne; push Not at hc_ne
          obtain ⟨d0, hd0⟩ := (mem_filter.1 hc0I).2
          have hc0S := (mem_filter.1 hc0I).1
          have hd0S := (mem_inter.1 hd0).2
          have hcd0 := (H.mem_neighborFinset c0 d0).1 (mem_inter.1 hd0).1
          have hsub3 : ({a0, b0, c0} : Finset W) = S1 :=
            Finset.eq_of_subset_of_card_le
              (by intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption)
              (by rw [hS1_card, card_insert_of_notMem (by simp [hab0_ne, hc_ne.1.symm]), card_pair hc_ne.2.symm])
          rw [← hsub3, mem_insert, mem_insert, mem_singleton] at hd0S
          rcases hd0S with hd_a | hd_b | hd_c
          · rw [hd_a] at hcd0
            have h2 : ({b0, c0} : Finset W) ⊆ (H.neighborFinset a0) ∩ S1 := by
              intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
              · exact mem_inter.2 ⟨(H.mem_neighborFinset a0 _).2 hab0, hb0S⟩
              · exact mem_inter.2 ⟨(H.mem_neighborFinset a0 _).2 hcd0.symm, hc0S⟩
            have := (card_le_card h2).trans (hint_le1 a0 ha0S)
            rw [card_pair hc_ne.2.symm] at this; omega
          · rw [hd_b] at hcd0
            have h2 : ({a0, c0} : Finset W) ⊆ (H.neighborFinset b0) ∩ S1 := by
              intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
              · exact mem_inter.2 ⟨(H.mem_neighborFinset b0 _).2 hab0.symm, ha0S⟩
              · exact mem_inter.2 ⟨(H.mem_neighborFinset b0 _).2 hcd0.symm, hc0S⟩
            have := (card_le_card h2).trans (hint_le1 b0 hb0S)
            rw [card_pair hc_ne.1.symm] at this; omega
          · rw [hd_c] at hcd0; exact H.loopless.irrefl _ hcd0
        · rintro (rfl | rfl) <;> assumption
      rw [hIeq, card_pair hab0_ne]
  have hpi_5 : Ii.card = 0 → Fi.card = 0 → 5 ≤ pi := by
    intro hI0 hF0
    have hP3 : Pi.card = 3 := by omega
    obtain ⟨u1, u2, u3, h12, h13, h23, hPeq⟩ := Finset.card_eq_three.mp hP3
    have hu1P : u1 ∈ Pi := by rw [hPeq]; simp
    have hu2P : u2 ∈ Pi := by rw [hPeq]; simp
    have hu3P : u3 ∈ Pi := by rw [hPeq]; simp
    have hpi_eq : pi = (N3 u1).card + (N3 u2).card + (N3 u3).card := by
      dsimp only [pi]; rw [hPeq, sum_insert (by simp [h12, h13]), sum_pair h23]; omega
    have hnot_two_ones : ∀ {a b c : W}, a ∈ Pi → b ∈ Pi → c ∈ Pi →
        a ≠ b → a ≠ c → b ≠ c → (N3 a).card = 1 → (N3 b).card = 1 → False := by
      intro a b c haP hbP hcP hab hac hbc ha1 hb1
      have haS := (mem_filter.1 haP).1; have hbS := (mem_filter.1 hbP).1; have hcS := (mem_filter.1 hcP).1
      have hboth : ∀ {t : W}, t ∈ Pi → (N3 t).card = 1 →
          (((H.neighborFinset t) ∩ Sy1).Nonempty ∧ ((H.neighborFinset t) ∩ Sy2).Nonempty) ∨
          (((H.neighborFinset t) ∩ Sz1).Nonempty ∧ ((H.neighborFinset t) ∩ Sz2).Nonempty) := by
        intro t htP ht1
        have htS := (mem_filter.1 htP).1
        have hint0 : ((H.neighborFinset t) ∩ S1).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
          intro hne'; exact Finset.disjoint_left.1 hPI_disj htP (mem_filter.2 ⟨htS, hne'⟩)
        have hsp := hdeg_split t htS
        have hcr2 : ((H.neighborFinset t) ∩ (Y2 ∪ Z2)).card = 2 := by
          dsimp only [N3, Y2, Z2] at ht1 hsp ⊢; omega
        obtain ⟨hy1, hy2, hz1, hz2⟩ := hhalf_le1 t htS
        by_cases hY : ((H.neighborFinset t) ∩ Y2).Nonempty
        · left
          obtain ⟨wY, hwY⟩ := hY
          have hsub : (H.neighborFinset t) ∩ (Y2 ∪ Z2) ⊆
              ((H.neighborFinset t) ∩ Sy1) ∪ ((H.neighborFinset t) ∩ Sy2) := by
            intro w hw
            rcases mem_union.1 (mem_inter.1 hw).2 with hwY' | hwZ'
            · rcases mem_union.1 hwY' with h1 | h2
              · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h1⟩)
              · exact mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h2⟩)
            · exact (hno_YZ t htS wY (mem_inter.1 hwY).2 w hwZ'
                ((H.mem_neighborFinset t wY).1 (mem_inter.1 hwY).1)
                ((H.mem_neighborFinset t w).1 (mem_inter.1 hw).1)).elim
          have hsum := (card_le_card hsub).trans (Finset.card_union_le _ _)
          exact ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega)⟩
        · right
          rw [Finset.not_nonempty_iff_eq_empty] at hY
          have hsub : (H.neighborFinset t) ∩ (Y2 ∪ Z2) ⊆
              ((H.neighborFinset t) ∩ Sz1) ∪ ((H.neighborFinset t) ∩ Sz2) := by
            intro w hw
            rcases mem_union.1 (mem_inter.1 hw).2 with hwY' | hwZ'
            · exfalso; have : w ∈ (H.neighborFinset t) ∩ Y2 := mem_inter.2 ⟨(mem_inter.1 hw).1, hwY'⟩
              rw [hY] at this; simp at this
            · rcases mem_union.1 hwZ' with h1 | h2
              · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h1⟩)
              · exact mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h2⟩)
          have hsum := (card_le_card hsub).trans (Finset.card_union_le _ _)
          exact ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega)⟩
      have hblkY : ∀ {t t' w : W}, t ∈ S1 → t' ∈ S1 → t ≠ t' →
          ((H.neighborFinset t) ∩ Sy1).Nonempty → ((H.neighborFinset t) ∩ Sy2).Nonempty →
          w ∈ (H.neighborFinset t') ∩ Y2 → False := by
        intro t t' w htS ht'S htt' ⟨w1, hw1⟩ ⟨w2, hw2⟩ hw
        rcases mem_union.1 (mem_inter.1 hw).2 with h1 | h2
        · exact hno_opp_Y t' ht'S t htS htt'.symm w h1 w2 (mem_inter.1 hw2).2
            ((H.mem_neighborFinset t' w).1 (mem_inter.1 hw).1) ((H.mem_neighborFinset t w2).1 (mem_inter.1 hw2).1)
        · exact hno_opp_Y t htS t' ht'S htt' w1 (mem_inter.1 hw1).2 w h2
            ((H.mem_neighborFinset t w1).1 (mem_inter.1 hw1).1) ((H.mem_neighborFinset t' w).1 (mem_inter.1 hw).1)
      have hblkZ : ∀ {t t' w : W}, t ∈ S1 → t' ∈ S1 → t ≠ t' →
          ((H.neighborFinset t) ∩ Sz1).Nonempty → ((H.neighborFinset t) ∩ Sz2).Nonempty →
          w ∈ (H.neighborFinset t') ∩ Z2 → False := by
        intro t t' w htS ht'S htt' ⟨w1, hw1⟩ ⟨w2, hw2⟩ hw
        rcases mem_union.1 (mem_inter.1 hw).2 with h1 | h2
        · exact hno_opp_Z t' ht'S t htS htt'.symm w h1 w2 (mem_inter.1 hw2).2
            ((H.mem_neighborFinset t' w).1 (mem_inter.1 hw).1) ((H.mem_neighborFinset t w2).1 (mem_inter.1 hw2).1)
        · exact hno_opp_Z t htS t' ht'S htt' w1 (mem_inter.1 hw1).2 w h2
            ((H.mem_neighborFinset t w1).1 (mem_inter.1 hw1).1) ((H.mem_neighborFinset t' w).1 (mem_inter.1 hw).1)
      obtain ⟨wc, hwc⟩ := (mem_filter.1 hcP).2
      rcases hboth haP ha1 with ⟨haY1, haY2⟩ | ⟨haZ1, haZ2⟩ <;>
      rcases hboth hbP hb1 with ⟨hbY1, hbY2⟩ | ⟨hbZ1, hbZ2⟩
      · obtain ⟨w1, hw1⟩ := hbY1
        exact hblkY haS hbS hab haY1 haY2 (mem_inter.2 ⟨(mem_inter.1 hw1).1, mem_union_left _ (mem_inter.1 hw1).2⟩)
      · rcases mem_union.1 (mem_inter.1 hwc).2 with hwcY | hwcZ
        · exact hblkY haS hcS hac haY1 haY2 (mem_inter.2 ⟨(mem_inter.1 hwc).1, hwcY⟩)
        · exact hblkZ hbS hcS hbc hbZ1 hbZ2 (mem_inter.2 ⟨(mem_inter.1 hwc).1, hwcZ⟩)
      · rcases mem_union.1 (mem_inter.1 hwc).2 with hwcY | hwcZ
        · exact hblkY hbS hcS hbc hbY1 hbY2 (mem_inter.2 ⟨(mem_inter.1 hwc).1, hwcY⟩)
        · exact hblkZ haS hcS hac haZ1 haZ2 (mem_inter.2 ⟨(mem_inter.1 hwc).1, hwcZ⟩)
      · obtain ⟨w1, hw1⟩ := hbZ1
        exact hblkZ haS hbS hab haZ1 haZ2 (mem_inter.2 ⟨(mem_inter.1 hw1).1, mem_union_left _ (mem_inter.1 hw1).2⟩)
    have h1 := hP_ge1 u1 hu1P; have h2 := hP_ge1 u2 hu2P; have h3 := hP_ge1 u3 hu3P
    by_cases c1 : (N3 u1).card = 1
    · have c2 : (N3 u2).card ≠ 1 := fun h => hnot_two_ones hu1P hu2P hu3P h12 h13 h23 c1 h
      have c3 : (N3 u3).card ≠ 1 := fun h => hnot_two_ones hu1P hu3P hu2P h13 h12 h23.symm c1 h
      omega
    · by_cases c2 : (N3 u2).card = 1
      · have c3 : (N3 u3).card ≠ 1 := fun h => hnot_two_ones hu2P hu3P hu1P h23 h12.symm h13.symm c2 h
        omega
      · omega
  have hpi_card : Pi.card ≤ pi := by
    have h1 : ∑ _u ∈ Pi, (1 : ℕ) ≤ ∑ u ∈ Pi, (N3 u).card := Finset.sum_le_sum hP_ge1
    simpa using h1
  exact ⟨hbiUnion_card, hI_card, hcard_part, hpi_5, hpi_card⟩

/-- Pure inclusion-exclusion arithmetic for `corner_L3_bound`: combines two halves into `8 <= |L3X|`
(and `9 <= |L3X|` when both `I1, I2` have card 2). -/
private lemma corner_arith {L B1 B2 ov p1 p2 m1 m2 f1 f2 P1 P2 : ℕ}
    (hge1 : B1 ≤ L) (hge2 : B2 ≤ L) (hie : B1 + B2 = L + ov)
    (hov : ov ≤ f1 * f2 + f1 * m2 + m1 * f2)
    (hB1 : B1 = p1 + 2 * m1 + 3 * f1) (hB2 : B2 = p2 + 2 * m2 + 3 * f2)
    (hm1 : m1 = 0 ∨ m1 = 2) (hm2 : m2 = 0 ∨ m2 = 2)
    (hs1 : P1 + m1 + f1 = 3) (hs2 : P2 + m2 + f2 = 3)
    (hp1_5 : m1 = 0 → f1 = 0 → 5 ≤ p1) (hp2_5 : m2 = 0 → f2 = 0 → 5 ≤ p2)
    (hp1_le : P1 ≤ p1) (hp2_le : P2 ≤ p2) :
    8 ≤ L ∧ (m1 = 2 → m2 = 2 → 9 ≤ L) := by
  have h8 : 8 ≤ L := by
    rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
    · have hf1 : f1 ≤ 3 := by omega
      have hf2 : f2 ≤ 3 := by omega
      interval_cases f1 <;> interval_cases f2 <;>
        (try have := hp1_5 rfl rfl) <;> (try have := hp2_5 rfl rfl) <;> omega
    · have hf1 : f1 ≤ 3 := by omega
      have hf2 : f2 ≤ 1 := by omega
      interval_cases f1 <;> interval_cases f2 <;>
        (try have := hp1_5 rfl rfl) <;> omega
    · have hf1 : f1 ≤ 1 := by omega
      have hf2 : f2 ≤ 3 := by omega
      interval_cases f1 <;> interval_cases f2 <;>
        (try have := hp2_5 rfl rfl) <;> omega
    · have hf1 : f1 ≤ 1 := by omega
      have hf2 : f2 ≤ 1 := by omega
      interval_cases f1 <;> interval_cases f2 <;> omega
  refine ⟨h8, ?_⟩
  rintro rfl rfl
  have hf1 : f1 ≤ 1 := by omega
  have hf2 : f2 ≤ 1 := by omega
  interval_cases f1 <;> interval_cases f2 <;> omega

/-- Unified bound `8 <= |L3(X)|` (and `9 <= |L3(X)|` if every vertex lies in a triangle)
for a non-bowtie corner `x` of triangle `{x, y, z}`. -/
private theorem corner_L3_bound {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {x y z x1 x2 y1 y2 z1 z2 : W}
    (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hNx : H.neighborFinset x = {y, z, x1, x2})
    (hNy : H.neighborFinset y = {x, z, y1, y2})
    (hNz : H.neighborFinset z = {x, y, z1, z2})
    (hnd9 : ([x, y, z, x1, x2, y1, y2, z1, z2] : List W).Nodup)
    (hnx12 : ¬ H.Adj x1 x2) :
    let L01 : Finset W := {x, y, z, x1, x2, y1, y2, z1, z2}
    let S : W → Finset W := fun v => (H.neighborFinset v) \ L01
    let L012 := L01 ∪ ((S x1 ∪ S x2) ∪ (S y1 ∪ S y2) ∪ (S z1 ∪ S z2))
    let L3X := (S x1 ∪ S x2).biUnion (fun u => (H.neighborFinset u) \ L012)
    8 ≤ L3X.card ∧
    ((∀ v : W, ∃ p q : W, H.Adj v p ∧ H.Adj v q ∧ H.Adj p q) → 9 ≤ L3X.card) := by
  intro L01 S L012 L3X
  obtain ⟨hxL, hyL, hzL, hx1L, hx2L, hy1L, hy2L, hz1L, hz2L⟩ := mem_nine x y z x1 x2 y1 y2 z1 z2
  have hne : ∀ {i j : Fin 9}, i ≠ j →
      ([x, y, z, x1, x2, y1, y2, z1, z2] : List W)[i.val]'i.isLt ≠
      ([x, y, z, x1, x2, y1, y2, z1, z2] : List W)[j.val]'j.isLt := by
    intro i j hij h
    exact hij (Fin.ext (congrArg (@Fin.val 9) ((List.nodup_iff_injective_getElem.mp hnd9)
      (a₁ := ⟨i.val, i.isLt⟩) (a₂ := ⟨j.val, j.isLt⟩) h)))
  have hxx1 : H.Adj x x1 := (H.mem_neighborFinset x x1).1 (by rw [hNx]; simp)
  have hxx2 : H.Adj x x2 := (H.mem_neighborFinset x x2).1 (by rw [hNx]; simp)
  have hyy1 : H.Adj y y1 := (H.mem_neighborFinset y y1).1 (by rw [hNy]; simp)
  have hyy2 : H.Adj y y2 := (H.mem_neighborFinset y y2).1 (by rw [hNy]; simp)
  have hzz1 : H.Adj z z1 := (H.mem_neighborFinset z z1).1 (by rw [hNz]; simp)
  have hzz2 : H.Adj z z2 := (H.mem_neighborFinset z z2).1 (by rw [hNz]; simp)
  have hSx1_card : (S x1).card = 3 :=
    card_S_nonbow H h4 hc4 hxy hzx hNy hNz hxx1 hyy1 hyy2 hzz1 hzz2 hnd9 hnx12
  have hnd9_sw : ([x, y, z, x2, x1, y1, y2, z1, z2] : List W).Nodup :=
    nodup_idx9 hnd9 ([0, 1, 2, 4, 3, 5, 6, 7, 8] : List (Fin 9)) (by decide)
  have hSx2_card : (S x2).card = 3 := by
    have h1 := card_S_nonbow H h4 hc4 hxy hzx hNy hNz hxx2 hyy1 hyy2 hzz1 hzz2 hnd9_sw (fun h => hnx12 h.symm)
    have hLeq : ({x, y, z, x2, x1, y1, y2, z1, z2} : Finset W) = L01 := by
      ext v; simp only [L01, mem_insert, mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    rwa [hLeq] at h1
  -- All pairwise disjointness of S-sets
  have hd_x1x2 : Disjoint (S x1) (S x2) := disj_S_same hc4 hxL hxx1 hxx2 (hne (i := 3) (j := 4) (by decide))
  have hd_y1y2 : Disjoint (S y1) (S y2) := disj_S_same hc4 hyL hyy1 hyy2 (hne (i := 5) (j := 6) (by decide))
  have hd_z1z2 : Disjoint (S z1) (S z2) := disj_S_same hc4 hzL hzz1 hzz2 (hne (i := 7) (j := 8) (by decide))
  have hd_x1y1 : Disjoint (S x1) (S y1) :=
    disj_S_diff hno5 hxL hyL hx1L hy1L hxy hxx1 hyy1
      (nodup_idx9 hnd9 ([0, 3, 5, 1] : List (Fin 9)) (by decide))
  have hd_x1y2 : Disjoint (S x1) (S y2) :=
    disj_S_diff hno5 hxL hyL hx1L hy2L hxy hxx1 hyy2
      (nodup_idx9 hnd9 ([0, 3, 6, 1] : List (Fin 9)) (by decide))
  have hd_x2y1 : Disjoint (S x2) (S y1) :=
    disj_S_diff hno5 hxL hyL hx2L hy1L hxy hxx2 hyy1
      (nodup_idx9 hnd9 ([0, 4, 5, 1] : List (Fin 9)) (by decide))
  have hd_x2y2 : Disjoint (S x2) (S y2) :=
    disj_S_diff hno5 hxL hyL hx2L hy2L hxy hxx2 hyy2
      (nodup_idx9 hnd9 ([0, 4, 6, 1] : List (Fin 9)) (by decide))
  have hd_x1z1 : Disjoint (S x1) (S z1) :=
    disj_S_diff hno5 hxL hzL hx1L hz1L hzx.symm hxx1 hzz1
      (nodup_idx9 hnd9 ([0, 3, 7, 2] : List (Fin 9)) (by decide))
  have hd_x1z2 : Disjoint (S x1) (S z2) :=
    disj_S_diff hno5 hxL hzL hx1L hz2L hzx.symm hxx1 hzz2
      (nodup_idx9 hnd9 ([0, 3, 8, 2] : List (Fin 9)) (by decide))
  have hd_x2z1 : Disjoint (S x2) (S z1) :=
    disj_S_diff hno5 hxL hzL hx2L hz1L hzx.symm hxx2 hzz1
      (nodup_idx9 hnd9 ([0, 4, 7, 2] : List (Fin 9)) (by decide))
  have hd_x2z2 : Disjoint (S x2) (S z2) :=
    disj_S_diff hno5 hxL hzL hx2L hz2L hzx.symm hxx2 hzz2
      (nodup_idx9 hnd9 ([0, 4, 8, 2] : List (Fin 9)) (by decide))
  have hd_y1z1 : Disjoint (S y1) (S z1) :=
    disj_S_diff hno5 hyL hzL hy1L hz1L hyz hyy1 hzz1
      (nodup_idx9 hnd9 ([1, 5, 7, 2] : List (Fin 9)) (by decide))
  have hd_y1z2 : Disjoint (S y1) (S z2) :=
    disj_S_diff hno5 hyL hzL hy1L hz2L hyz hyy1 hzz2
      (nodup_idx9 hnd9 ([1, 5, 8, 2] : List (Fin 9)) (by decide))
  have hd_y2z1 : Disjoint (S y2) (S z1) :=
    disj_S_diff hno5 hyL hzL hy2L hz1L hyz hyy2 hzz1
      (nodup_idx9 hnd9 ([1, 6, 7, 2] : List (Fin 9)) (by decide))
  have hd_y2z2 : Disjoint (S y2) (S z2) :=
    disj_S_diff hno5 hyL hzL hy2L hz2L hyz hyy2 hzz2
      (nodup_idx9 hnd9 ([1, 6, 8, 2] : List (Fin 9)) (by decide))
  let Y2 := S y1 ∪ S y2
  let Z2 := S z1 ∪ S z2
  let N3 : W → Finset W := fun u => (H.neighborFinset u) \ L012
  have hno_YZ : ∀ u ∉ L01, ∀ w1 ∈ Y2, ∀ w2 ∈ Z2, H.Adj u w1 → ¬ H.Adj u w2 := by
    intro u huL w1 hw1 w2 hw2 h1 h2
    rcases mem_union.1 hw1 with hw1' | hw1' <;> rcases mem_union.1 hw2 with hw2' | hw2'
    · exact c8_no_common_two_corners hno8 hxL hyL hzL hy1L hz1L
        hxy hzx hyy1 hzz1 (nodup_idx9 hnd9 ([0, 1, 5, 7, 2] : List (Fin 9)) (by decide))
        hw1' hw2' hd_y1z1 huL h1 h2
    · exact c8_no_common_two_corners hno8 hxL hyL hzL hy1L hz2L
        hxy hzx hyy1 hzz2 (nodup_idx9 hnd9 ([0, 1, 5, 8, 2] : List (Fin 9)) (by decide))
        hw1' hw2' hd_y1z2 huL h1 h2
    · exact c8_no_common_two_corners hno8 hxL hyL hzL hy2L hz1L
        hxy hzx hyy2 hzz1 (nodup_idx9 hnd9 ([0, 1, 6, 7, 2] : List (Fin 9)) (by decide))
        hw1' hw2' hd_y2z1 huL h1 h2
    · exact c8_no_common_two_corners hno8 hxL hyL hzL hy2L hz2L
        hxy hzx hyy2 hzz2 (nodup_idx9 hnd9 ([0, 1, 6, 8, 2] : List (Fin 9)) (by decide))
        hw1' hw2' hd_y2z2 huL h1 h2
  -- Apply half_S_card3_summary to S x1 and S x2
  have hS1_sum := half_S_card3_summary H hc4 (L01 := L01) (L012 := L012)
    (S1 := S x1) (Sy1 := S y1) (Sy2 := S y2) (Sz1 := S z1) (Sz2 := S z2) (x1 := x1)
    hx1L subset_union_left hSx1_card
    (fun u hu => (H.mem_neighborFinset x1 u).1 (mem_sdiff.1 hu).1)
    (fun u hu => deg_split_in_S H h4 rfl hNx hNy hNz rfl rfl rfl rfl hx1L
      hd_x1x2 (Finset.disjoint_union_right.2 ⟨hd_x1y1, hd_x1y2⟩)
      (Finset.disjoint_union_right.2 ⟨hd_x1z1, hd_x1z2⟩)
      (fun a ha b hb => no_edge_same_corner_S hno5 hxL hx1L hx2L hxx1 hxx2 (hne (i := 3) (j := 4) (by decide)) ha hb)
      hu)
    (fun u hu => card_nbr_in_S_le_one hc4 hx1L (mem_sdiff.1 hu).2)
    (fun u hu => ⟨card_nbr_in_S_le_one hc4 hy1L (mem_sdiff.1 hu).2,
      card_nbr_in_S_le_one hc4 hy2L (mem_sdiff.1 hu).2,
      card_nbr_in_S_le_one hc4 hz1L (mem_sdiff.1 hu).2,
      card_nbr_in_S_le_one hc4 hz2L (mem_sdiff.1 hu).2⟩)
    (fun u hu w1 hw1 w2 hw2 h1 h2 => hno_YZ u (mem_sdiff.1 hu).2 w1 hw1 w2 hw2 h1 h2)
    (fun u hu u' hu' huu' w hw huw => by
      rcases mem_union.1 hw with hwY | hwZ
      · rcases mem_union.1 hwY with h1 | h2
        · exact c8_no_int_and_cross hno8 hxL hzL hyL hy1L hx1L
            hzx.symm hyz.symm hyy1 hxx1 (nodup_idx9 hnd9 ([0, 2, 1, 5, 3] : List (Fin 9)) (by decide))
            hu hu' h1 hd_x1y1 huu' huw
        · exact c8_no_int_and_cross hno8 hxL hzL hyL hy2L hx1L
            hzx.symm hyz.symm hyy2 hxx1 (nodup_idx9 hnd9 ([0, 2, 1, 6, 3] : List (Fin 9)) (by decide))
            hu hu' h2 hd_x1y2 huu' huw
      · rcases mem_union.1 hwZ with h1 | h2
        · exact c8_no_int_and_cross hno8 hxL hyL hzL hz1L hx1L
            hxy hyz hzz1 hxx1 (nodup_idx9 hnd9 ([0, 1, 2, 7, 3] : List (Fin 9)) (by decide))
            hu hu' h1 hd_x1z1 huu' huw
        · exact c8_no_int_and_cross hno8 hxL hyL hzL hz2L hx1L
            hxy hyz hzz2 hxx1 (nodup_idx9 hnd9 ([0, 1, 2, 8, 3] : List (Fin 9)) (by decide))
            hu hu' h2 hd_x1z2 huu' huw)
    (fun u1 hu1 u2 hu2 hu12 w1 hw1 w2 hw2 h1 h2 =>
      c8_no_two_touch_opp hno8 hx1L hyL hy1L hy2L hyy1 hyy2
        (nodup_idx9 hnd9 ([3, 5, 1, 6] : List (Fin 9)) (by decide))
        hu1 hu2 hu12 hw1 hw2 hd_x1y1 hd_x1y2 hd_y1y2 h1 h2)
    (fun u1 hu1 u2 hu2 hu12 w1 hw1 w2 hw2 h1 h2 =>
      c8_no_two_touch_opp hno8 hx1L hzL hz1L hz2L hzz1 hzz2
        (nodup_idx9 hnd9 ([3, 7, 2, 8] : List (Fin 9)) (by decide))
        hu1 hu2 hu12 hw1 hw2 hd_x1z1 hd_x1z2 hd_z1z2 h1 h2)
  have hS2_sum := half_S_card3_summary H hc4 (L01 := L01) (L012 := L012)
    (S1 := S x2) (Sy1 := S y1) (Sy2 := S y2) (Sz1 := S z1) (Sz2 := S z2) (x1 := x2)
    hx2L subset_union_left hSx2_card
    (fun u hu => (H.mem_neighborFinset x2 u).1 (mem_sdiff.1 hu).1)
    (fun u hu => by
      have hL01_sw : L01 = {x, y, z, x2, x1, y1, y2, z1, z2} := by
        ext v; simp only [L01, mem_insert, mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      have hNx_sw : H.neighborFinset x = {y, z, x2, x1} := by
        rw [hNx]; ext v; simp only [mem_insert, mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      have h := deg_split_in_S H h4 hL01_sw hNx_sw hNy hNz rfl rfl rfl rfl hx2L
        hd_x1x2.symm (Finset.disjoint_union_right.2 ⟨hd_x2y1, hd_x2y2⟩)
        (Finset.disjoint_union_right.2 ⟨hd_x2z1, hd_x2z2⟩)
        (fun a ha b hb h => no_edge_same_corner_S hno5 hxL hx1L hx2L hxx1 hxx2 (hne (i := 3) (j := 4) (by decide)) hb ha h.symm)
        hu
      have hL012_sw : L01 ∪ ((S x2 ∪ S x1) ∪ (S y1 ∪ S y2) ∪ (S z1 ∪ S z2)) = L012 := by
        dsimp only [L012]; rw [Finset.union_comm (S x2) (S x1)]
      rwa [hL012_sw] at h)
    (fun u hu => card_nbr_in_S_le_one hc4 hx2L (mem_sdiff.1 hu).2)
    (fun u hu => ⟨card_nbr_in_S_le_one hc4 hy1L (mem_sdiff.1 hu).2,
      card_nbr_in_S_le_one hc4 hy2L (mem_sdiff.1 hu).2,
      card_nbr_in_S_le_one hc4 hz1L (mem_sdiff.1 hu).2,
      card_nbr_in_S_le_one hc4 hz2L (mem_sdiff.1 hu).2⟩)
    (fun u hu w1 hw1 w2 hw2 h1 h2 => hno_YZ u (mem_sdiff.1 hu).2 w1 hw1 w2 hw2 h1 h2)
    (fun u hu u' hu' huu' w hw huw => by
      rcases mem_union.1 hw with hwY | hwZ
      · rcases mem_union.1 hwY with h1 | h2
        · exact c8_no_int_and_cross hno8 hxL hzL hyL hy1L hx2L
            hzx.symm hyz.symm hyy1 hxx2 (nodup_idx9 hnd9 ([0, 2, 1, 5, 4] : List (Fin 9)) (by decide))
            hu hu' h1 hd_x2y1 huu' huw
        · exact c8_no_int_and_cross hno8 hxL hzL hyL hy2L hx2L
            hzx.symm hyz.symm hyy2 hxx2 (nodup_idx9 hnd9 ([0, 2, 1, 6, 4] : List (Fin 9)) (by decide))
            hu hu' h2 hd_x2y2 huu' huw
      · rcases mem_union.1 hwZ with h1 | h2
        · exact c8_no_int_and_cross hno8 hxL hyL hzL hz1L hx2L
            hxy hyz hzz1 hxx2 (nodup_idx9 hnd9 ([0, 1, 2, 7, 4] : List (Fin 9)) (by decide))
            hu hu' h1 hd_x2z1 huu' huw
        · exact c8_no_int_and_cross hno8 hxL hyL hzL hz2L hx2L
            hxy hyz hzz2 hxx2 (nodup_idx9 hnd9 ([0, 1, 2, 8, 4] : List (Fin 9)) (by decide))
            hu hu' h2 hd_x2z2 huu' huw)
    (fun u1 hu1 u2 hu2 hu12 w1 hw1 w2 hw2 h1 h2 =>
      c8_no_two_touch_opp hno8 hx2L hyL hy1L hy2L hyy1 hyy2
        (nodup_idx9 hnd9 ([4, 5, 1, 6] : List (Fin 9)) (by decide))
        hu1 hu2 hu12 hw1 hw2 hd_x2y1 hd_x2y2 hd_y1y2 h1 h2)
    (fun u1 hu1 u2 hu2 hu12 w1 hw1 w2 hw2 h1 h2 =>
      c8_no_two_touch_opp hno8 hx2L hzL hz1L hz2L hzz1 hzz2
        (nodup_idx9 hnd9 ([4, 7, 2, 8] : List (Fin 9)) (by decide))
        hu1 hu2 hu12 hw1 hw2 hd_x2z1 hd_x2z2 hd_z1z2 h1 h2)
  -- Bound overlap |(S x1).biUnion N3 ∩ (S x2).biUnion N3|
  let I1 := (S x1).filter (fun u => ((H.neighborFinset u) ∩ S x1).Nonempty)
  let F1 := (S x1).filter (fun u => ¬ ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).Nonempty ∧ ¬ ((H.neighborFinset u) ∩ S x1).Nonempty)
  let I2 := (S x2).filter (fun u => ((H.neighborFinset u) ∩ S x2).Nonempty)
  let F2 := (S x2).filter (fun u => ¬ ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).Nonempty ∧ ¬ ((H.neighborFinset u) ∩ S x2).Nonempty)
  let B1 := (S x1).biUnion N3
  let B2 := (S x2).biUnion N3
  have hL3X_eq : L3X = B1 ∪ B2 := by dsimp only [L3X, B1, B2, N3]; exact Finset.union_biUnion
  have hov_le : (B1 ∩ B2).card ≤ F1.card * F2.card + F1.card * I2.card + I1.card * F2.card := by
    let T := (F1 ×ˢ F2) ∪ (F1 ×ˢ I2) ∪ (I1 ×ˢ F2)
    have hTcard : T.card ≤ F1.card * F2.card + F1.card * I2.card + I1.card * F2.card := by
      calc T.card
          ≤ ((F1 ×ˢ F2) ∪ (F1 ×ˢ I2)).card + (I1 ×ˢ F2).card := Finset.card_union_le _ _
        _ ≤ (F1 ×ˢ F2).card + (F1 ×ˢ I2).card + (I1 ×ˢ F2).card := by
            have := Finset.card_union_le (F1 ×ˢ F2) (F1 ×ˢ I2); omega
        _ = F1.card * F2.card + F1.card * I2.card + I1.card * F2.card := by simp [Finset.card_product]
    suffices (B1 ∩ B2).card ≤ T.card by omega
    have hex_pair : ∀ r ∈ B1 ∩ B2, ∃ p ∈ T, p.1 ∈ S x1 ∧ p.2 ∈ S x2 ∧ H.Adj p.1 r ∧ H.Adj p.2 r := by
      intro r hr
      obtain ⟨u, huS, hur⟩ := mem_biUnion.1 (mem_inter.1 hr).1
      obtain ⟨v, hvS, hvr⟩ := mem_biUnion.1 (mem_inter.1 hr).2
      have hur_adj := (H.mem_neighborFinset u r).1 (mem_sdiff.1 hur).1
      have hvr_adj := (H.mem_neighborFinset v r).1 (mem_sdiff.1 hvr).1
      have hr012 : r ∉ L012 := (mem_sdiff.1 hur).2
      have hrL : r ∉ L01 := fun h => hr012 (mem_union_left _ h)
      have hu_notP : ¬ ((H.neighborFinset u) ∩ (Y2 ∪ Z2)).Nonempty := by
        rintro ⟨w, hw⟩
        have huw := (H.mem_neighborFinset u w).1 (mem_inter.1 hw).1
        rcases mem_union.1 (mem_inter.1 hw).2 with hwY | hwZ
        · have hrw : r ≠ w := fun h => hr012 (mem_union_right _ (mem_union_left _ (mem_union_right _ (h ▸ hwY))))
          rcases mem_union.1 hwY with h1 | h2
          · exact c8_no_cross_and_shared hno8 hxL hx2L hyL hy1L
              hxx2 hxy hyy1 (nodup_idx9 hnd9 ([0, 4, 5, 1] : List (Fin 9)) (by decide))
              huS hvS h1 hd_x1x2 hd_x1y1 hd_x2y1 hrL hrw huw hur_adj hvr_adj
          · exact c8_no_cross_and_shared hno8 hxL hx2L hyL hy2L
              hxx2 hxy hyy2 (nodup_idx9 hnd9 ([0, 4, 6, 1] : List (Fin 9)) (by decide))
              huS hvS h2 hd_x1x2 hd_x1y2 hd_x2y2 hrL hrw huw hur_adj hvr_adj
        · have hrw : r ≠ w := fun h => hr012 (mem_union_right _ (mem_union_right _ (h ▸ hwZ)))
          rcases mem_union.1 hwZ with h1 | h2
          · exact c8_no_cross_and_shared hno8 hxL hx2L hzL hz1L
              hxx2 hzx.symm hzz1 (nodup_idx9 hnd9 ([0, 4, 7, 2] : List (Fin 9)) (by decide))
              huS hvS h1 hd_x1x2 hd_x1z1 hd_x2z1 hrL hrw huw hur_adj hvr_adj
          · exact c8_no_cross_and_shared hno8 hxL hx2L hzL hz2L
              hxx2 hzx.symm hzz2 (nodup_idx9 hnd9 ([0, 4, 8, 2] : List (Fin 9)) (by decide))
              huS hvS h2 hd_x1x2 hd_x1z2 hd_x2z2 hrL hrw huw hur_adj hvr_adj
      have hv_notP : ¬ ((H.neighborFinset v) ∩ (Y2 ∪ Z2)).Nonempty := by
        rintro ⟨w, hw⟩
        have hvw := (H.mem_neighborFinset v w).1 (mem_inter.1 hw).1
        rcases mem_union.1 (mem_inter.1 hw).2 with hwY | hwZ
        · have hrw : r ≠ w := fun h => hr012 (mem_union_right _ (mem_union_left _ (mem_union_right _ (h ▸ hwY))))
          rcases mem_union.1 hwY with h1 | h2
          · exact c8_no_cross_and_shared hno8 hxL hx1L hyL hy1L
              hxx1 hxy hyy1 (nodup_idx9 hnd9 ([0, 3, 5, 1] : List (Fin 9)) (by decide))
              hvS huS h1 hd_x1x2.symm hd_x2y1 hd_x1y1 hrL hrw hvw hvr_adj hur_adj
          · exact c8_no_cross_and_shared hno8 hxL hx1L hyL hy2L
              hxx1 hxy hyy2 (nodup_idx9 hnd9 ([0, 3, 6, 1] : List (Fin 9)) (by decide))
              hvS huS h2 hd_x1x2.symm hd_x2y2 hd_x1y2 hrL hrw hvw hvr_adj hur_adj
        · have hrw : r ≠ w := fun h => hr012 (mem_union_right _ (mem_union_right _ (h ▸ hwZ)))
          rcases mem_union.1 hwZ with h1 | h2
          · exact c8_no_cross_and_shared hno8 hxL hx1L hzL hz1L
              hxx1 hzx.symm hzz1 (nodup_idx9 hnd9 ([0, 3, 7, 2] : List (Fin 9)) (by decide))
              hvS huS h1 hd_x1x2.symm hd_x2z1 hd_x1z1 hrL hrw hvw hvr_adj hur_adj
          · exact c8_no_cross_and_shared hno8 hxL hx1L hzL hz2L
              hxx1 hzx.symm hzz2 (nodup_idx9 hnd9 ([0, 3, 8, 2] : List (Fin 9)) (by decide))
              hvS huS h2 hd_x1x2.symm hd_x2z2 hd_x1z2 hrL hrw hvw hvr_adj hur_adj
      by_cases huI : ((H.neighborFinset u) ∩ S x1).Nonempty
      · by_cases hvI : ((H.neighborFinset v) ∩ S x2).Nonempty
        · obtain ⟨u', hu'⟩ := huI; obtain ⟨v', hv'⟩ := hvI
          have hru' : r ≠ u' := fun h => hr012 (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (h ▸ (mem_inter.1 hu').2)))))
          have hrv' : r ≠ v' := fun h => hr012 (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (h ▸ (mem_inter.1 hv').2)))))
          exact (c8_no_two_int_shared hno8 hxL hx1L hx2L
            hxx1 hxx2 (hne (i := 3) (j := 4) (by decide)) huS (mem_inter.1 hu').2 hvS (mem_inter.1 hv').2
            hd_x1x2 hrL hru' hrv' ((H.mem_neighborFinset u u').1 (mem_inter.1 hu').1)
            ((H.mem_neighborFinset v v').1 (mem_inter.1 hv').1) hur_adj hvr_adj).elim
        · exact ⟨(u, v), mem_union_right _ (mem_product.2 ⟨mem_filter.2 ⟨huS, huI⟩, mem_filter.2 ⟨hvS, hv_notP, hvI⟩⟩), huS, hvS, hur_adj, hvr_adj⟩
      · by_cases hvI : ((H.neighborFinset v) ∩ S x2).Nonempty
        · exact ⟨(u, v), mem_union_left _ (mem_union_right _ (mem_product.2 ⟨mem_filter.2 ⟨huS, hu_notP, huI⟩, mem_filter.2 ⟨hvS, hvI⟩⟩)), huS, hvS, hur_adj, hvr_adj⟩
        · exact ⟨(u, v), mem_union_left _ (mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨huS, hu_notP, huI⟩, mem_filter.2 ⟨hvS, hv_notP, hvI⟩⟩)), huS, hvS, hur_adj, hvr_adj⟩
    classical
    let g : W → W × W := fun r => if hr : r ∈ B1 ∩ B2 then (hex_pair r hr).choose else (x, x)
    refine Finset.card_le_card_of_injOn g
      (fun r hr => by have hr' : r ∈ B1 ∩ B2 := mem_coe.1 hr; simp only [g, dif_pos hr', mem_coe]; exact (hex_pair r hr').choose_spec.1) ?_
    intro r1 hr1 r2 hr2 hge
    have hr1' : r1 ∈ B1 ∩ B2 := mem_coe.1 hr1
    have hr2' : r2 ∈ B1 ∩ B2 := mem_coe.1 hr2
    simp only [g, dif_pos hr1', dif_pos hr2'] at hge
    have hs1 := (hex_pair r1 hr1').choose_spec
    have hs2 := (hex_pair r2 hr2').choose_spec
    have h2a : H.Adj (hex_pair r1 hr1').choose.1 r2 := by rw [hge]; exact hs2.2.2.2.1
    have h2b : H.Adj (hex_pair r1 hr1').choose.2 r2 := by rw [hge]; exact hs2.2.2.2.2
    rcases hc4 (hex_pair r1 hr1').choose.1 r1 (hex_pair r1 hr1').choose.2 r2
      hs1.2.2.2.1 hs1.2.2.2.2.symm h2b h2a.symm with h | h
    · exact (ne_of_disj hd_x1x2 hs1.2.1 hs1.2.2.1 h).elim
    · exact h
  have harith := corner_arith (L := L3X.card)
    (by rw [hL3X_eq]; exact card_le_card subset_union_left)
    (by rw [hL3X_eq]; exact card_le_card subset_union_right)
    (by rw [hL3X_eq]; exact (Finset.card_union_add_card_inter B1 B2).symm)
    hov_le hS1_sum.1 hS2_sum.1 hS1_sum.2.1 hS2_sum.2.1
    hS1_sum.2.2.1 hS2_sum.2.2.1 hS1_sum.2.2.2.1 hS2_sum.2.2.2.1
    hS1_sum.2.2.2.2 hS2_sum.2.2.2.2
  refine ⟨harith.1, ?_⟩
  intro hall
  -- If every vertex lies in a triangle, both x1 and x2 have a triangle inside S x1 resp. S x2!
  have hall_I : ∀ {xi : W}, (xi = x1 ∨ xi = x2) →
      (S xi).card = 3 →
      ((S xi).filter (fun u => ((H.neighborFinset u) ∩ S xi).Nonempty)).card = 0 ∨
      ((S xi).filter (fun u => ((H.neighborFinset u) ∩ S xi).Nonempty)).card = 2 →
      ((S xi).filter (fun u => ((H.neighborFinset u) ∩ S xi).Nonempty)).card = 2 := by
    intro xi hxi _ h02
    obtain ⟨p, q, hxp, hxq, hpq⟩ := hall xi
    have hne_x : ∀ t : W, H.Adj xi t → ¬ H.Adj x t := by
      intro t hxit hxt
      have htN : t ∈ H.neighborFinset x := (H.mem_neighborFinset x t).2 hxt
      rw [hNx] at htN; simp only [mem_insert, mem_singleton] at htN
      rcases hxi with hxi_e | hxi_e <;> rcases htN with ht_e | ht_e | ht_e | ht_e
      · rw [hxi_e, ht_e] at hxit
        have : x1 ∈ H.neighborFinset y := (H.mem_neighborFinset y x1).2 hxit.symm
        rw [hNy] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h | h
        · exact hne (i := 3) (j := 0) (by decide) h
        · exact hne (i := 3) (j := 2) (by decide) h
        · exact hne (i := 3) (j := 5) (by decide) h
        · exact hne (i := 3) (j := 6) (by decide) h
      · rw [hxi_e, ht_e] at hxit
        have : x1 ∈ H.neighborFinset z := (H.mem_neighborFinset z x1).2 hxit.symm
        rw [hNz] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h | h
        · exact hne (i := 3) (j := 0) (by decide) h
        · exact hne (i := 3) (j := 1) (by decide) h
        · exact hne (i := 3) (j := 7) (by decide) h
        · exact hne (i := 3) (j := 8) (by decide) h
      · rw [hxi_e, ht_e] at hxit; exact H.loopless.irrefl _ hxit
      · rw [hxi_e, ht_e] at hxit; exact hnx12 hxit
      · rw [hxi_e, ht_e] at hxit
        have : x2 ∈ H.neighborFinset y := (H.mem_neighborFinset y x2).2 hxit.symm
        rw [hNy] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h | h
        · exact hne (i := 4) (j := 0) (by decide) h
        · exact hne (i := 4) (j := 2) (by decide) h
        · exact hne (i := 4) (j := 5) (by decide) h
        · exact hne (i := 4) (j := 6) (by decide) h
      · rw [hxi_e, ht_e] at hxit
        have : x2 ∈ H.neighborFinset z := (H.mem_neighborFinset z x2).2 hxit.symm
        rw [hNz] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h | h
        · exact hne (i := 4) (j := 0) (by decide) h
        · exact hne (i := 4) (j := 1) (by decide) h
        · exact hne (i := 4) (j := 7) (by decide) h
        · exact hne (i := 4) (j := 8) (by decide) h
      · rw [hxi_e, ht_e] at hxit; exact hnx12 hxit.symm
      · rw [hxi_e, ht_e] at hxit; exact H.loopless.irrefl _ hxit
    have hmem_S : ∀ t : W, H.Adj xi t → t ≠ x → t ∈ S xi := by
      intro t hxit htx
      refine mem_sdiff.2 ⟨(H.mem_neighborFinset xi t).2 hxit, ?_⟩
      intro htL
      have hxxi : H.Adj x xi := by rcases hxi with rfl | rfl <;> assumption
      have hcard_cap : ((H.neighborFinset xi) ∩ L01).card = 1 := by
        have htot := Finset.card_sdiff_add_card_inter (H.neighborFinset xi) L01
        rw [card_neighborFinset_eq_degree, h4 xi] at htot
        have hSc : (S xi).card = 3 := by rcases hxi with rfl | rfl <;> assumption
        dsimp only [S] at hSc; omega
      have hx_in : x ∈ (H.neighborFinset xi) ∩ L01 := mem_inter.2 ⟨(H.mem_neighborFinset xi x).2 hxxi.symm, hxL⟩
      have ht_in : t ∈ (H.neighborFinset xi) ∩ L01 := mem_inter.2 ⟨(H.mem_neighborFinset xi t).2 hxit, htL⟩
      exact htx (Finset.card_le_one.1 (by omega : ((H.neighborFinset xi) ∩ L01).card ≤ 1) t ht_in x hx_in)
    have hpS : p ∈ S xi := hmem_S p hxp (fun h => hne_x q hxq (h ▸ hpq))
    have hqS : q ∈ S xi := hmem_S q hxq (fun h => hne_x p hxp (h ▸ hpq.symm))
    have hpos : 0 < ((S xi).filter (fun u => ((H.neighborFinset u) ∩ S xi).Nonempty)).card :=
      Finset.card_pos.2 ⟨p, mem_filter.2 ⟨hpS, ⟨q, mem_inter.2 ⟨(H.mem_neighborFinset p q).2 hpq, hqS⟩⟩⟩⟩
    omega
  exact harith.2 (hall_I (Or.inl rfl) hSx1_card hS1_sum.2.1) (hall_I (Or.inr rfl) hSx2_card hS2_sum.2.1)

/-- Bowtie `L4` bound: given a vertex `u1 ∈ S ci` with `|N3 u1| = 1`, its unique neighbor `r ∈ N3 u1`
contributes at least 1 vertex to `L4`, and at least 2 if the opposite half `{v1, v2}` is adjacent. -/
private lemma bowtie_L4_from_one {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    {L01 L012 L3A L3B L3C C2 : Finset W} {ci u1 u2 v1 v2 : W}
    (hciL : ci ∈ L01) (hL01_sub : L01 ⊆ L012)
    (hC2_eq : C2 = {u1, u2, v1, v2}) (hC2_sub : C2 ⊆ L012)
    (hL3C_eq : L3C = C2.biUnion (fun u => (H.neighborFinset u) \ L012))
    (hL012_L3_disj : Disjoint L012 (L3A ∪ L3B ∪ L3C))
    (hu12 : u1 ≠ u2) (hv12 : v1 ≠ v2)
    (hu1_adj : H.Adj ci u1) (hu2_adj : H.Adj ci u2)
    (hu1L : u1 ∉ L01) (hu2L : u2 ∉ L01)
    (hN3_disj : (C2 : Set W).PairwiseDisjoint (fun u => (H.neighborFinset u) \ L012))
    (hr_capL012 : ∀ r ∈ (H.neighborFinset u1) \ L012, (H.neighborFinset r) ∩ L012 = {u1})
    (hno_L3C_AB : ∀ r1 ∈ L3C, ∀ r2 ∈ L3A ∪ L3B, ¬ H.Adj r1 r2)
    (hu1_card : ((H.neighborFinset u1) \ L012).card = 1) :
    let L4 := Finset.univ \ (L012 ∪ (L3A ∪ L3B ∪ L3C))
    1 ≤ L4.card ∧ (H.Adj v1 v2 → 2 ≤ L4.card) := by
  intro L4
  let N3 : W → Finset W := fun u => (H.neighborFinset u) \ L012
  let L3 := L3A ∪ L3B ∪ L3C
  have hu1C : u1 ∈ C2 := by rw [hC2_eq]; simp
  have hu2C : u2 ∈ C2 := by rw [hC2_eq]; simp
  have hv1C : v1 ∈ C2 := by rw [hC2_eq]; simp
  have hv2C : v2 ∈ C2 := by rw [hC2_eq]; simp
  obtain ⟨r, hrEq⟩ := Finset.card_eq_one.1 hu1_card
  have hrN : r ∈ N3 u1 := by dsimp only [N3]; rw [hrEq]; simp
  have hr_adj : H.Adj u1 r := (H.mem_neighborFinset u1 r).1 (mem_sdiff.1 hrN).1
  have hr012 : r ∉ L012 := (mem_sdiff.1 hrN).2
  have hrL : r ∉ L01 := fun h => hr012 (hL01_sub h)
  have hrL3C : r ∈ L3C := by rw [hL3C_eq]; exact mem_biUnion.2 ⟨u1, hu1C, hrN⟩
  have hr_no_u2 : (H.neighborFinset r) ∩ N3 u2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro r2 hr2
    have hrr2 := (H.mem_neighborFinset r r2).1 (mem_inter.1 hr2).1
    have hu2r2 := (H.mem_neighborFinset u2 r2).1 (mem_sdiff.1 (mem_inter.1 hr2).2).1
    have hr2012 : r2 ∉ L012 := (mem_sdiff.1 (mem_inter.1 hr2).2).2
    have hr2L : r2 ∉ L01 := fun h => hr2012 (hL01_sub h)
    have hnd5 : ([ci, u1, r, r2, u2] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, and_true, or_false, not_false_eq_true]
      exact ⟨⟨ne_of_mem_notMem hciL hu1L, ne_of_mem_notMem hciL hrL, ne_of_mem_notMem hciL hr2L, ne_of_mem_notMem hciL hu2L⟩,
        ⟨H.ne_of_adj hr_adj, ne_of_mem_notMem (hC2_sub hu1C) hr2012, hu12⟩,
        ⟨H.ne_of_adj hrr2, ne_of_notMem_mem hr012 (hC2_sub hu2C)⟩,
        H.ne_of_adj hu2r2.symm⟩
    exact hno5 (W2LeafTriNoC5.cycle5_of_adj hnd5 hu1_adj hr_adj hrr2 hu2r2.symm hu2_adj.symm)
  have hr_capL3_sub : (H.neighborFinset r) ∩ L3 ⊆ ((H.neighborFinset r) ∩ N3 v1) ∪ ((H.neighborFinset r) ∩ N3 v2) := by
    intro t ht
    have hrt := (H.mem_neighborFinset r t).1 (mem_inter.1 ht).1
    rcases mem_union.1 (mem_inter.1 ht).2 with htAB | htC
    · exact (hno_L3C_AB r hrL3C t htAB hrt).elim
    · rw [hL3C_eq] at htC
      obtain ⟨u, huC, htu⟩ := mem_biUnion.1 htC
      rw [hC2_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at huC
      rcases huC with hu_e | hu_e | hu_e | hu_e
      · rw [hu_e] at htu; rw [hrEq, mem_singleton] at htu; subst htu; exact (H.loopless.irrefl _ hrt).elim
      · exfalso; rw [hu_e] at htu; have : t ∈ (H.neighborFinset r) ∩ N3 u2 := mem_inter.2 ⟨(mem_inter.1 ht).1, htu⟩
        rw [hr_no_u2] at this; simp at this
      · rw [hu_e] at htu; exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 ht).1, htu⟩)
      · rw [hu_e] at htu; exact mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 ht).1, htu⟩)
  have hr_le1_v : ∀ {v : W}, v ∈ C2 → ((H.neighborFinset r) ∩ N3 v).card ≤ 1 := by
    intro v hvC; refine Finset.card_le_one.2 ?_
    intro t1 ht1 t2 ht2
    rcases hc4 r t1 v t2 ((H.mem_neighborFinset r t1).1 (mem_inter.1 ht1).1)
      ((H.mem_neighborFinset v t1).1 (mem_sdiff.1 (mem_inter.1 ht1).2).1).symm
      ((H.mem_neighborFinset v t2).1 (mem_sdiff.1 (mem_inter.1 ht2).2).1)
      ((H.mem_neighborFinset r t2).1 (mem_inter.1 ht2).1).symm with h | h
    · exact (hr012 (h ▸ hC2_sub hvC)).elim
    · exact h
  have hcard_r_L0123 : ((H.neighborFinset r) ∩ (L012 ∪ L3)).card = 1 + ((H.neighborFinset r) ∩ L3).card := by
    rw [Finset.inter_union_distrib_left,
      card_union_of_disjoint (Finset.disjoint_of_subset_left inter_subset_right
        (Finset.disjoint_of_subset_right inter_subset_right hL012_L3_disj)),
      hr_capL012 r hrN, card_singleton]
  have hL4_ge : (H.neighborFinset r \ (L012 ∪ L3)).card ≤ L4.card :=
    card_le_card (fun t ht => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 ht).2⟩)
  have htot_r := Finset.card_sdiff_add_card_inter (H.neighborFinset r) (L012 ∪ L3)
  rw [hcard_r_L0123, card_neighborFinset_eq_degree, h4 r] at htot_r
  have h1 := hr_le1_v hv1C; have h2 := hr_le1_v hv2C
  have hsub_card := (card_le_card hr_capL3_sub).trans (Finset.card_union_le _ _)
  refine ⟨by omega, ?_⟩
  intro hv12_adj
  have hnot_both : ¬ (((H.neighborFinset r) ∩ N3 v1).Nonempty ∧ ((H.neighborFinset r) ∩ N3 v2).Nonempty) := by
    rintro ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
    have hrt1 := (H.mem_neighborFinset r t1).1 (mem_inter.1 ht1).1
    have hrt2 := (H.mem_neighborFinset r t2).1 (mem_inter.1 ht2).1
    have hv1t1 := (H.mem_neighborFinset v1 t1).1 (mem_sdiff.1 (mem_inter.1 ht1).2).1
    have hv2t2 := (H.mem_neighborFinset v2 t2).1 (mem_sdiff.1 (mem_inter.1 ht2).2).1
    have ht12 : t1 ≠ t2 := ne_of_disj (hN3_disj hv1C hv2C hv12) (mem_inter.1 ht1).2 (mem_inter.1 ht2).2
    have hnd5 : ([r, t1, v1, v2, t2] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, and_true, or_false, not_false_eq_true]
      exact ⟨⟨H.ne_of_adj hrt1, ne_of_notMem_mem hr012 (hC2_sub hv1C), ne_of_notMem_mem hr012 (hC2_sub hv2C), H.ne_of_adj hrt2⟩,
        ⟨H.ne_of_adj hv1t1.symm, ne_of_notMem_mem (mem_sdiff.1 (mem_inter.1 ht1).2).2 (hC2_sub hv2C), ht12⟩,
        ⟨hv12, ne_of_mem_notMem (hC2_sub hv1C) (mem_sdiff.1 (mem_inter.1 ht2).2).2⟩,
        H.ne_of_adj hv2t2⟩
    exact hno5 (W2LeafTriNoC5.cycle5_of_adj hnd5 hrt1 hv1t1.symm hv12_adj hv2t2 hrt2.symm)
  have hcard_le1 : ((H.neighborFinset r) ∩ L3).card ≤ 1 := by
    by_cases he1 : ((H.neighborFinset r) ∩ N3 v1).Nonempty
    · have he2 : ((H.neighborFinset r) ∩ N3 v2) = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]; exact fun h => hnot_both ⟨he1, h⟩
      rw [he2, card_empty] at hsub_card; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at he1
      rw [he1, card_empty] at hsub_card; omega
  omega

/-- Abstract bowtie `|L3C| + |L4| >= 8` combinatorics for `S c1 = {x1, x2}`, `S c2 = {y1, y2}`. -/
private lemma bowtie_C_combinatorics {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {L012 Sa1 Sa2 Sb1 Sb2 Sc1 Sc2 : Finset W} {x1 x2 y1 y2 : W} {L3C_card L4_card : ℕ}
    (hSc1 : Sc1 = {x1, x2}) (hx12 : x1 ≠ x2)
    (hSc2 : Sc2 = {y1, y2}) (hy12 : y1 ≠ y2)
    (hd_c12 : Disjoint Sc1 Sc2)
    (hL3C_sum : L3C_card =
      ((H.neighborFinset x1) \ L012).card + ((H.neighborFinset x2) \ L012).card +
      ((H.neighborFinset y1) \ L012).card + ((H.neighborFinset y2) \ L012).card)
    (hdeg_c1 : ∀ u ∈ Sc1, ((H.neighborFinset u) ∩ Sc1).card +
      ((H.neighborFinset u) ∩ ((Sa1 ∪ Sa2) ∪ (Sb1 ∪ Sb2))).card + ((H.neighborFinset u) \ L012).card = 3)
    (hdeg_c2 : ∀ u ∈ Sc2, ((H.neighborFinset u) ∩ Sc2).card +
      ((H.neighborFinset u) ∩ ((Sa1 ∪ Sa2) ∪ (Sb1 ∪ Sb2))).card + ((H.neighborFinset u) \ L012).card = 3)
    (hint_c1 : ∀ u ∈ Sc1, ((H.neighborFinset u) ∩ Sc1).card ≤ 1)
    (hint_c2 : ∀ u ∈ Sc2, ((H.neighborFinset u) ∩ Sc2).card ≤ 1)
    (hno_ic1 : ∀ u ∈ Sc1, ∀ u' ∈ Sc1, H.Adj u u' → ∀ w ∈ (Sa1 ∪ Sa2) ∪ (Sb1 ∪ Sb2), ¬ H.Adj u w)
    (hno_ic2 : ∀ u ∈ Sc2, ∀ u' ∈ Sc2, H.Adj u u' → ∀ w ∈ (Sa1 ∪ Sa2) ∪ (Sb1 ∪ Sb2), ¬ H.Adj u w)
    (hhalf_le1 : ∀ u ∈ Sc1 ∪ Sc2,
      ((H.neighborFinset u) ∩ Sa1).card ≤ 1 ∧ ((H.neighborFinset u) ∩ Sa2).card ≤ 1 ∧
      ((H.neighborFinset u) ∩ Sb1).card ≤ 1 ∧ ((H.neighborFinset u) ∩ Sb2).card ≤ 1)
    (hno_AB : ∀ u ∈ Sc1 ∪ Sc2, ∀ w1 ∈ Sa1 ∪ Sa2, ∀ w2 ∈ Sb1 ∪ Sb2, H.Adj u w1 → ¬ H.Adj u w2)
    (hblk_A : ∀ u ∈ Sc1 ∪ Sc2, ∀ v ∈ Sc1 ∪ Sc2, u ≠ v →
      ((H.neighborFinset u) ∩ Sa1).Nonempty → ((H.neighborFinset u) ∩ Sa2).Nonempty →
      ∀ w ∈ (H.neighborFinset v) ∩ (Sa1 ∪ Sa2), False)
    (hblk_B : ∀ u ∈ Sc1 ∪ Sc2, ∀ v ∈ Sc1 ∪ Sc2, u ≠ v →
      ((H.neighborFinset u) ∩ Sb1).Nonempty → ((H.neighborFinset u) ∩ Sb2).Nonempty →
      ∀ w ∈ (H.neighborFinset v) ∩ (Sb1 ∪ Sb2), False)
    (hL4_x1 : ((H.neighborFinset x1) \ L012).card = 1 → 1 ≤ L4_card ∧ (H.Adj y1 y2 → 2 ≤ L4_card))
    (hL4_x2 : ((H.neighborFinset x2) \ L012).card = 1 → 1 ≤ L4_card ∧ (H.Adj y1 y2 → 2 ≤ L4_card))
    (hL4_y1 : ((H.neighborFinset y1) \ L012).card = 1 → 1 ≤ L4_card ∧ (H.Adj x1 x2 → 2 ≤ L4_card))
    (hL4_y2 : ((H.neighborFinset y2) \ L012).card = 1 → 1 ≤ L4_card ∧ (H.Adj x1 x2 → 2 ≤ L4_card)) :
    8 ≤ L3C_card + L4_card := by
  let A2 := Sa1 ∪ Sa2
  let B2 := Sb1 ∪ Sb2
  let N3 : W → Finset W := fun u => (H.neighborFinset u) \ L012
  have hx1S : x1 ∈ Sc1 := by rw [hSc1]; simp
  have hx2S : x2 ∈ Sc1 := by rw [hSc1]; simp
  have hy1S : y1 ∈ Sc2 := by rw [hSc2]; simp
  have hy2S : y2 ∈ Sc2 := by rw [hSc2]; simp
  have hcr_le2 : ∀ u ∈ Sc1 ∪ Sc2, ((H.neighborFinset u) ∩ (A2 ∪ B2)).card ≤ 2 := by
    intro u hu; obtain ⟨ha1, ha2, hb1, hb2⟩ := hhalf_le1 u hu
    by_cases hA : ((H.neighborFinset u) ∩ A2).Nonempty
    · obtain ⟨wA, hwA⟩ := hA
      have hsub : (H.neighborFinset u) ∩ (A2 ∪ B2) ⊆
          ((H.neighborFinset u) ∩ Sa1) ∪ ((H.neighborFinset u) ∩ Sa2) := by
        intro w hw; rcases mem_union.1 (mem_inter.1 hw).2 with hwA' | hwB'
        · rcases mem_union.1 hwA' with h1 | h2
          · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h1⟩)
          · exact mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h2⟩)
        · exact (hno_AB u hu wA (mem_inter.1 hwA).2 w hwB'
            ((H.mem_neighborFinset u wA).1 (mem_inter.1 hwA).1)
            ((H.mem_neighborFinset u w).1 (mem_inter.1 hw).1)).elim
      exact (card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      have hsub : (H.neighborFinset u) ∩ (A2 ∪ B2) ⊆
          ((H.neighborFinset u) ∩ Sb1) ∪ ((H.neighborFinset u) ∩ Sb2) := by
        intro w hw; rcases mem_union.1 (mem_inter.1 hw).2 with hwA' | hwB'
        · exfalso; have : w ∈ (H.neighborFinset u) ∩ A2 := mem_inter.2 ⟨(mem_inter.1 hw).1, hwA'⟩
          rw [hA] at this; simp at this
        · rcases mem_union.1 hwB' with h1 | h2
          · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h1⟩)
          · exact mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h2⟩)
      exact (card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hge1 : ∀ u ∈ Sc1 ∪ Sc2, 1 ≤ (N3 u).card := by
    intro u hu
    have hcr := hcr_le2 u hu
    rcases mem_union.1 hu with hu1 | hu2
    · have hsp := hdeg_c1 u hu1; have hle := hint_c1 u hu1
      by_cases hi : ((H.neighborFinset u) ∩ Sc1).Nonempty
      · obtain ⟨u', hu'⟩ := hi
        have hcr0 : ((H.neighborFinset u) ∩ (A2 ∪ B2)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact hno_ic1 u hu1 u' (mem_inter.1 hu').2 ((H.mem_neighborFinset u u').1 (mem_inter.1 hu').1)
            w (mem_inter.1 hw).2 ((H.mem_neighborFinset u w).1 (mem_inter.1 hw).1)
        dsimp only [N3, A2, B2] at *; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hi; rw [hi, card_empty] at hsp; dsimp only [N3, A2, B2] at *; omega
    · have hsp := hdeg_c2 u hu2; have hle := hint_c2 u hu2
      by_cases hi : ((H.neighborFinset u) ∩ Sc2).Nonempty
      · obtain ⟨u', hu'⟩ := hi
        have hcr0 : ((H.neighborFinset u) ∩ (A2 ∪ B2)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact hno_ic2 u hu2 u' (mem_inter.1 hu').2 ((H.mem_neighborFinset u u').1 (mem_inter.1 hu').1)
            w (mem_inter.1 hw).2 ((H.mem_neighborFinset u w).1 (mem_inter.1 hw).1)
        dsimp only [N3, A2, B2] at *; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hi; rw [hi, card_empty] at hsp; dsimp only [N3, A2, B2] at *; omega
  have hone_char : ∀ u ∈ Sc1 ∪ Sc2, (N3 u).card = 1 →
      (u ∈ Sc1 → (H.neighborFinset u) ∩ Sc1 = ∅) ∧
      (u ∈ Sc2 → (H.neighborFinset u) ∩ Sc2 = ∅) ∧
      ((((H.neighborFinset u) ∩ Sa1).Nonempty ∧ ((H.neighborFinset u) ∩ Sa2).Nonempty) ∨
       (((H.neighborFinset u) ∩ Sb1).Nonempty ∧ ((H.neighborFinset u) ∩ Sb2).Nonempty)) := by
    intro u hu hu1
    have hi1 : u ∈ Sc1 → (H.neighborFinset u) ∩ Sc1 = ∅ := by
      intro huS; by_contra hne; obtain ⟨u', hu'⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hcr0 : ((H.neighborFinset u) ∩ (A2 ∪ B2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact hno_ic1 u huS u' (mem_inter.1 hu').2 ((H.mem_neighborFinset u u').1 (mem_inter.1 hu').1)
          w (mem_inter.1 hw).2 ((H.mem_neighborFinset u w).1 (mem_inter.1 hw).1)
      have hsp := hdeg_c1 u huS; have hle := hint_c1 u huS; dsimp only [N3, A2, B2] at hu1 hcr0 hsp ⊢; omega
    have hi2 : u ∈ Sc2 → (H.neighborFinset u) ∩ Sc2 = ∅ := by
      intro huS; by_contra hne; obtain ⟨u', hu'⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hcr0 : ((H.neighborFinset u) ∩ (A2 ∪ B2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact hno_ic2 u huS u' (mem_inter.1 hu').2 ((H.mem_neighborFinset u u').1 (mem_inter.1 hu').1)
          w (mem_inter.1 hw).2 ((H.mem_neighborFinset u w).1 (mem_inter.1 hw).1)
      have hsp := hdeg_c2 u huS; have hle := hint_c2 u huS; dsimp only [N3, A2, B2] at hu1 hcr0 hsp ⊢; omega
    have hcr2 : ((H.neighborFinset u) ∩ (A2 ∪ B2)).card = 2 := by
      rcases mem_union.1 hu with huS | huS
      · have hsp := hdeg_c1 u huS; rw [hi1 huS, card_empty] at hsp; dsimp only [N3, A2, B2] at hu1 hsp ⊢; omega
      · have hsp := hdeg_c2 u huS; rw [hi2 huS, card_empty] at hsp; dsimp only [N3, A2, B2] at hu1 hsp ⊢; omega
    obtain ⟨ha1, ha2, hb1, hb2⟩ := hhalf_le1 u hu
    refine ⟨hi1, hi2, ?_⟩
    by_cases hA : ((H.neighborFinset u) ∩ A2).Nonempty
    · left; obtain ⟨wA, hwA⟩ := hA
      have hsub : (H.neighborFinset u) ∩ (A2 ∪ B2) ⊆
          ((H.neighborFinset u) ∩ Sa1) ∪ ((H.neighborFinset u) ∩ Sa2) := by
        intro w hw; rcases mem_union.1 (mem_inter.1 hw).2 with hwA' | hwB'
        · rcases mem_union.1 hwA' with h1 | h2
          · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h1⟩)
          · exact mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h2⟩)
        · exact (hno_AB u hu wA (mem_inter.1 hwA).2 w hwB'
            ((H.mem_neighborFinset u wA).1 (mem_inter.1 hwA).1)
            ((H.mem_neighborFinset u w).1 (mem_inter.1 hw).1)).elim
      have hsum := (card_le_card hsub).trans (Finset.card_union_le _ _)
      exact ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega)⟩
    · right; rw [Finset.not_nonempty_iff_eq_empty] at hA
      have hsub : (H.neighborFinset u) ∩ (A2 ∪ B2) ⊆
          ((H.neighborFinset u) ∩ Sb1) ∪ ((H.neighborFinset u) ∩ Sb2) := by
        intro w hw; rcases mem_union.1 (mem_inter.1 hw).2 with hwA' | hwB'
        · exfalso; have : w ∈ (H.neighborFinset u) ∩ A2 := mem_inter.2 ⟨(mem_inter.1 hw).1, hwA'⟩
          rw [hA] at this; simp at this
        · rcases mem_union.1 hwB' with h1 | h2
          · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h1⟩)
          · exact mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 hw).1, h2⟩)
      have hsum := (card_le_card hsub).trans (Finset.card_union_le _ _)
      exact ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega)⟩
  have htwo_kill : ∀ {u v w : W}, u ∈ Sc1 ∪ Sc2 → v ∈ Sc1 ∪ Sc2 → w ∈ Sc1 ∪ Sc2 →
      u ≠ v → u ≠ w → v ≠ w → (N3 u).card = 1 → (N3 v).card = 1 →
      ((H.neighborFinset w) ∩ (A2 ∪ B2)).card = 0 := by
    intro u v w hu hv hw huv huw hvw hu1 hv1
    rcases (hone_char u hu hu1).2.2 with ⟨huA1, huA2⟩ | ⟨huB1, huB2⟩ <;>
    rcases (hone_char v hv hv1).2.2 with ⟨hvA1, hvA2⟩ | ⟨hvB1, hvB2⟩
    · obtain ⟨w1, hw1⟩ := hvA1
      exact (hblk_A u hu v hv huv huA1 huA2 w1 (mem_inter.2 ⟨(mem_inter.1 hw1).1, mem_union_left _ (mem_inter.1 hw1).2⟩)).elim
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
      rcases mem_union.1 (mem_inter.1 hz).2 with hzA | hzB
      · exact hblk_A u hu w hw huw huA1 huA2 z (mem_inter.2 ⟨(mem_inter.1 hz).1, hzA⟩)
      · exact hblk_B v hv w hw hvw hvB1 hvB2 z (mem_inter.2 ⟨(mem_inter.1 hz).1, hzB⟩)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
      rcases mem_union.1 (mem_inter.1 hz).2 with hzA | hzB
      · exact hblk_A v hv w hw hvw hvA1 hvA2 z (mem_inter.2 ⟨(mem_inter.1 hz).1, hzA⟩)
      · exact hblk_B u hu w hw huw huB1 huB2 z (mem_inter.2 ⟨(mem_inter.1 hz).1, hzB⟩)
    · obtain ⟨w1, hw1⟩ := hvB1
      exact (hblk_B u hu v hv huv huB1 huB2 w1 (mem_inter.2 ⟨(mem_inter.1 hw1).1, mem_union_left _ (mem_inter.1 hw1).2⟩)).elim
  have hx1_ge1 := hge1 x1 (mem_union_left _ hx1S)
  have hx2_ge1 := hge1 x2 (mem_union_left _ hx2S)
  have hy1_ge1 := hge1 y1 (mem_union_right _ hy1S)
  have hy2_ge1 := hge1 y2 (mem_union_right _ hy2S)
  by_cases h8 : 8 ≤ L3C_card
  · omega
  · by_cases h7 : L3C_card = 7
    · have hone : (N3 x1).card = 1 ∨ (N3 x2).card = 1 ∨ (N3 y1).card = 1 ∨ (N3 y2).card = 1 := by
        dsimp only [N3] at *; omega
      rcases hone with h | h | h | h
      · have := (hL4_x1 h).1; omega
      · have := (hL4_x2 h).1; omega
      · have := (hL4_y1 h).1; omega
      · have := (hL4_y2 h).1; omega
    · have hx1y1 : x1 ≠ y1 := ne_of_disj hd_c12 hx1S hy1S
      have hx1y2 : x1 ≠ y2 := ne_of_disj hd_c12 hx1S hy2S
      have hx2y1 : x2 ≠ y1 := ne_of_disj hd_c12 hx2S hy1S
      have hx2y2 : x2 ≠ y2 := ne_of_disj hd_c12 hx2S hy2S
      -- Helper: if u1 ∈ Sc1 and v1 ∈ Sc2 both have |N3| = 1 -> contradiction (gives L3C >= 8)!
      have hopp_contra : ∀ {u1 u2 v1 v2 : W}, Sc1 = {u1, u2} → Sc2 = {v1, v2} →
          u1 ≠ u2 → v1 ≠ v2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 →
          (N3 u1).card = 1 → (N3 v1).card = 1 → (N3 u2).card = 3 ∧ (N3 v2).card = 3 := by
        intro u1 u2 v1 v2 h1 h2 hu12' hv12' h11 h12' h21 h22 hu1 hv1
        have hu1S : u1 ∈ Sc1 := by rw [h1]; simp
        have hu2S : u2 ∈ Sc1 := by rw [h1]; simp
        have hv1S : v1 ∈ Sc2 := by rw [h2]; simp
        have hv2S : v2 ∈ Sc2 := by rw [h2]; simp
        have hu2_cr0 := htwo_kill (mem_union_left _ hu1S) (mem_union_right _ hv1S) (mem_union_left _ hu2S) h11 hu12' h21.symm hu1 hv1
        have hv2_cr0 := htwo_kill (mem_union_left _ hu1S) (mem_union_right _ hv1S) (mem_union_right _ hv2S) h11 h12' hv12' hu1 hv1
        have hu1_i0 := (hone_char u1 (mem_union_left _ hu1S) hu1).1 hu1S
        have hv1_i0 := (hone_char v1 (mem_union_right _ hv1S) hv1).2.1 hv1S
        have hu2_i0 : ((H.neighborFinset u2) ∩ Sc1).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro t ht
          have htu := (H.mem_neighborFinset u2 t).1 (mem_inter.1 ht).1
          have htS := (mem_inter.1 ht).2; rw [h1, mem_insert, mem_singleton] at htS
          rcases htS with ht_e | ht_e
          · rw [ht_e] at htu
            have : u2 ∈ (H.neighborFinset u1) ∩ Sc1 := mem_inter.2 ⟨(H.mem_neighborFinset u1 u2).2 htu.symm, hu2S⟩
            rw [hu1_i0] at this; simp at this
          · rw [ht_e] at htu; exact H.loopless.irrefl _ htu
        have hv2_i0 : ((H.neighborFinset v2) ∩ Sc2).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro t ht
          have htv := (H.mem_neighborFinset v2 t).1 (mem_inter.1 ht).1
          have htS := (mem_inter.1 ht).2; rw [h2, mem_insert, mem_singleton] at htS
          rcases htS with ht_e | ht_e
          · rw [ht_e] at htv
            have : v2 ∈ (H.neighborFinset v1) ∩ Sc2 := mem_inter.2 ⟨(H.mem_neighborFinset v1 v2).2 htv.symm, hv2S⟩
            rw [hv1_i0] at this; simp at this
          · rw [ht_e] at htv; exact H.loopless.irrefl _ htv
        have hsp1 := hdeg_c1 u2 hu2S; have hsp2 := hdeg_c2 v2 hv2S
        dsimp only [N3, A2, B2] at hu2_cr0 hv2_cr0 hsp1 hsp2 ⊢; omega
      -- Check the 6 pairs of two vertices with |N3| = 1
      by_cases hx1_1 : (N3 x1).card = 1
      · by_cases hx2_1 : (N3 x2).card = 1
        · have hy1_cr0 := htwo_kill (mem_union_left _ hx1S) (mem_union_left _ hx2S) (mem_union_right _ hy1S) hx12 hx1y1 hx2y1 hx1_1 hx2_1
          have hy2_cr0 := htwo_kill (mem_union_left _ hx1S) (mem_union_left _ hx2S) (mem_union_right _ hy2S) hx12 hx1y2 hx2y2 hx1_1 hx2_1
          have hsp1 := hdeg_c2 y1 hy1S; have hsp2 := hdeg_c2 y2 hy2S
          have hi1 := hint_c2 y1 hy1S; have hi2 := hint_c2 y2 hy2S
          by_cases hadj : H.Adj y1 y2
          · have := (hL4_x1 hx1_1).2 hadj; dsimp only [N3, A2, B2] at hx1_1 hx2_1 hy1_cr0 hy2_cr0 hsp1 hsp2; omega
          · have h01 : ((H.neighborFinset y1) ∩ Sc2).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro t ht
              have hty := (H.mem_neighborFinset y1 t).1 (mem_inter.1 ht).1
              have htS := (mem_inter.1 ht).2; rw [hSc2, mem_insert, mem_singleton] at htS
              rcases htS with ht_e | ht_e
              · rw [ht_e] at hty; exact H.loopless.irrefl _ hty
              · rw [ht_e] at hty; exact hadj hty
            have h02 : ((H.neighborFinset y2) ∩ Sc2).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro t ht
              have hty := (H.mem_neighborFinset y2 t).1 (mem_inter.1 ht).1
              have htS := (mem_inter.1 ht).2; rw [hSc2, mem_insert, mem_singleton] at htS
              rcases htS with ht_e | ht_e
              · rw [ht_e] at hty; exact hadj hty.symm
              · rw [ht_e] at hty; exact H.loopless.irrefl _ hty
            dsimp only [N3, A2, B2] at hx1_1 hx2_1 hy1_cr0 hy2_cr0 hsp1 hsp2; omega
        · by_cases hy1_1 : (N3 y1).card = 1
          · have := hopp_contra hSc1 hSc2 hx12 hy12 hx1y1 hx1y2 hx2y1 hx2y2 hx1_1 hy1_1
            dsimp only [N3] at this hx1_1 hy1_1; omega
          · have hy2_1 : (N3 y2).card = 1 := by dsimp only [N3] at *; omega
            have := hopp_contra hSc1 (by rw [hSc2, pair_comm]) hx12 hy12.symm hx1y2 hx1y1 hx2y2 hx2y1 hx1_1 hy2_1
            dsimp only [N3] at this hx1_1 hy2_1; omega
      · by_cases hx2_1 : (N3 x2).card = 1
        · by_cases hy1_1 : (N3 y1).card = 1
          · have := hopp_contra (by rw [hSc1, pair_comm]) hSc2 hx12.symm hy12 hx2y1 hx2y2 hx1y1 hx1y2 hx2_1 hy1_1
            dsimp only [N3] at this hx2_1 hy1_1; omega
          · have hy2_1 : (N3 y2).card = 1 := by dsimp only [N3] at *; omega
            have := hopp_contra (by rw [hSc1, pair_comm]) (by rw [hSc2, pair_comm]) hx12.symm hy12.symm hx2y2 hx2y1 hx1y2 hx1y1 hx2_1 hy2_1
            dsimp only [N3] at this hx2_1 hy2_1; omega
        · have hy1_1 : (N3 y1).card = 1 := by dsimp only [N3] at *; omega
          have hy2_1 : (N3 y2).card = 1 := by dsimp only [N3] at *; omega
          have hx1_cr0 := htwo_kill (mem_union_right _ hy1S) (mem_union_right _ hy2S) (mem_union_left _ hx1S) hy12 hx1y1.symm hx1y2.symm hy1_1 hy2_1
          have hx2_cr0 := htwo_kill (mem_union_right _ hy1S) (mem_union_right _ hy2S) (mem_union_left _ hx2S) hy12 hx2y1.symm hx2y2.symm hy1_1 hy2_1
          have hsp1 := hdeg_c1 x1 hx1S; have hsp2 := hdeg_c1 x2 hx2S
          have hi1 := hint_c1 x1 hx1S; have hi2 := hint_c1 x2 hx2S
          by_cases hadj : H.Adj x1 x2
          · have := (hL4_y1 hy1_1).2 hadj; dsimp only [N3, A2, B2] at hy1_1 hy2_1 hx1_cr0 hx2_cr0 hsp1 hsp2; omega
          · have h01 : ((H.neighborFinset x1) ∩ Sc1).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro t ht
              have htx := (H.mem_neighborFinset x1 t).1 (mem_inter.1 ht).1
              have htS := (mem_inter.1 ht).2; rw [hSc1, mem_insert, mem_singleton] at htS
              rcases htS with ht_e | ht_e
              · rw [ht_e] at htx; exact H.loopless.irrefl _ htx
              · rw [ht_e] at htx; exact hadj htx
            have h02 : ((H.neighborFinset x2) ∩ Sc1).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro t ht
              have htx := (H.mem_neighborFinset x2 t).1 (mem_inter.1 ht).1
              have htS := (mem_inter.1 ht).2; rw [hSc1, mem_insert, mem_singleton] at htS
              rcases htS with ht_e | ht_e
              · rw [ht_e] at htx; exact hadj htx.symm
              · rw [ht_e] at htx; exact H.loopless.irrefl _ htx
            dsimp only [N3, A2, B2] at hy1_1 hy2_1 hx1_cr0 hx2_cr0 hsp1 hsp2; omega

/-- Main Layer-3/4 structural and order bound around a leaf or isolated triangle `{a, b, c}`
in a 4-regular `C4, C5, C8`-free graph:
1. Diameter is at least 4 (`∃ u v, ∀ p : H.Walk u v, 4 ≤ p.length`);
2. `49 ≤ Fintype.card W` unconditionally;
3. `51 ≤ Fintype.card W` if `c` also lies in no second triangle;
4. `51 ≤ Fintype.card W` if every vertex lies in a triangle. -/
theorem leaf_triangle_layer3_bounds {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (ha2 : ∀ x y : W, H.Adj a x → H.Adj a y → x ≠ b → x ≠ c → y ≠ b → y ≠ c → ¬ H.Adj x y)
    (hb2 : ∀ x y : W, H.Adj b x → H.Adj b y → x ≠ a → x ≠ c → y ≠ a → y ≠ c → ¬ H.Adj x y) :
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) ∧
    49 ≤ Fintype.card W ∧
    ((∀ x y : W, H.Adj c x → H.Adj c y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → ¬ H.Adj x y) →
      51 ≤ Fintype.card W) ∧
    ((∀ v : W, ∃ p q : W, H.Adj v p ∧ H.Adj v q ∧ H.Adj p q) →
      51 ≤ Fintype.card W) := by
  classical
  obtain ⟨a1, a2, ha12, ha1a, ha2a, ha1b, ha2b, ha1c, ha2c, haa1, haa2, hNa⟩ :=
    outer_pair_of_tri H h4 hab hbc hca
  obtain ⟨b1, b2, hb12, hb1b, hb2b, hb1a, hb2a, hb1c, hb2c, hbb1, hbb2, hNb⟩ :=
    outer_pair_of_tri H h4 hab.symm hca.symm hbc.symm
  obtain ⟨c1, c2, hc12, hc1c, hc2c, hc1a, hc2a, hc1b, hc2b, hcc1, hcc2, hNc⟩ :=
    outer_pair_of_tri H h4 hca hab hbc
  have hab_ne : a ≠ b := H.ne_of_adj hab
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  have hca_ne : c ≠ a := H.ne_of_adj hca
  have hne_ab : ∀ {p q : W}, H.Adj a p → H.Adj b q → p ≠ c → q ≠ c → p ≠ q := by
    intro p q hap hbq hpc _ h; subst h
    rcases hc4 a p b c hap hbq.symm hbc hca with h1 | h1; exact hab_ne h1; exact hpc h1
  have hne_ac : ∀ {p q : W}, H.Adj a p → H.Adj c q → p ≠ b → q ≠ b → p ≠ q := by
    intro p q hap hcq hpb _ h; subst h
    rcases hc4 a p c b hap hcq.symm hbc.symm hab.symm with h1 | h1; exact hca_ne.symm h1; exact hpb h1
  have hne_bc : ∀ {p q : W}, H.Adj b p → H.Adj c q → p ≠ a → q ≠ a → p ≠ q := by
    intro p q hbp hcq hpa _ h; subst h
    rcases hc4 b p c a hbp hcq.symm hca hab with h1 | h1; exact hbc_ne h1; exact hpa h1
  have hnd9 : ([a, b, c, a1, a2, b1, b2, c1, c2] : List W).Nodup := by
    have ha1b1 := hne_ab haa1 hbb1 ha1c hb1c; have ha1b2 := hne_ab haa1 hbb2 ha1c hb2c
    have ha2b1 := hne_ab haa2 hbb1 ha2c hb1c; have ha2b2 := hne_ab haa2 hbb2 ha2c hb2c
    have ha1c1 := hne_ac haa1 hcc1 ha1b hc1b; have ha1c2 := hne_ac haa1 hcc2 ha1b hc2b
    have ha2c1 := hne_ac haa2 hcc1 ha2b hc1b; have ha2c2 := hne_ac haa2 hcc2 ha2b hc2b
    have hb1c1 := hne_bc hbb1 hcc1 hb1a hc1a; have hb1c2 := hne_bc hbb1 hcc2 hb1a hc2a
    have hb2c1 := hne_bc hbb2 hcc1 hb2a hc1a; have hb2c2 := hne_bc hbb2 hcc2 hb2a hc2a
    simp [hab_ne, hca_ne.symm, ha1a.symm, ha2a.symm, hb1a.symm, hb2a.symm, hc1a.symm, hc2a.symm,
      hbc_ne, ha1b.symm, ha2b.symm, hb1b.symm, hb2b.symm, hc1b.symm, hc2b.symm,
      ha1c.symm, ha2c.symm, hb1c.symm, hb2c.symm, hc1c.symm, hc2c.symm,
      ha12, ha1b1, ha1b2, ha1c1, ha1c2, ha2b1, ha2b2, ha2c1, ha2c2,
      hb12, hb1c1, hb1c2, hb2c1, hb2c2, hc12]
  have hna12 : ¬ H.Adj a1 a2 := ha2 a1 a2 haa1 haa2 ha1b ha1c ha2b ha2c
  have hnb12 : ¬ H.Adj b1 b2 := hb2 b1 b2 hbb1 hbb2 hb1a hb1c hb2a hb2c
  let L01 : Finset W := {a, b, c, a1, a2, b1, b2, c1, c2}
  obtain ⟨haL, hbL, hcL, ha1L, ha2L, hb1L, hb2L, hc1L, hc2L⟩ := mem_nine a b c a1 a2 b1 b2 c1 c2
  let S : W → Finset W := fun v => (H.neighborFinset v) \ L01
  let A2 := S a1 ∪ S a2
  let B2 := S b1 ∪ S b2
  let C2 := S c1 ∪ S c2
  let L012 := L01 ∪ (A2 ∪ B2 ∪ C2)
  let N3 : W → Finset W := fun u => (H.neighborFinset u) \ L012
  let L3A := A2.biUnion N3
  let L3B := B2.biUnion N3
  let L3C := C2.biUnion N3
  have hL01_card : L01.card = 9 := by
    have h1 : ([a, b, c, a1, a2, b1, b2, c1, c2] : List W).toFinset = L01 := by ext x; simp [L01]
    rw [← h1, List.toFinset_card_of_nodup hnd9]; rfl
  -- Permuted nodup lists for b and c
  have hnd9_b : ([b, a, c, b1, b2, a1, a2, c1, c2] : List W).Nodup :=
    nodup_idx9 hnd9 ([1, 0, 2, 5, 6, 3, 4, 7, 8] : List (Fin 9)) (by decide)
  have hnd9_c : ([c, a, b, c1, c2, a1, a2, b1, b2] : List W).Nodup :=
    nodup_idx9 hnd9 ([2, 0, 1, 7, 8, 3, 4, 5, 6] : List (Fin 9)) (by decide)
  have hL01_b : L01 = {b, a, c, b1, b2, a1, a2, c1, c2} := by
    ext v; simp only [L01, mem_insert, mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  have hL01_c : L01 = {c, a, b, c1, c2, a1, a2, b1, b2} := by
    ext v; simp only [L01, mem_insert, mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  -- Cardinalities of S a1, S a2, S b1, S b2
  have hSa1_card : (S a1).card = 3 :=
    card_S_nonbow H h4 hc4 hab hca hNb hNc haa1 hbb1 hbb2 hcc1 hcc2 hnd9 hna12
  have hSa2_card : (S a2).card = 3 := by
    have hnd' : ([a, b, c, a2, a1, b1, b2, c1, c2] : List W).Nodup :=
      nodup_idx9 hnd9 ([0, 1, 2, 4, 3, 5, 6, 7, 8] : List (Fin 9)) (by decide)
    have h := card_S_nonbow H h4 hc4 hab hca hNb hNc haa2 hbb1 hbb2 hcc1 hcc2 hnd' (fun h => hna12 h.symm)
    have hL : ({a, b, c, a2, a1, b1, b2, c1, c2} : Finset W) = L01 := by
      ext v; simp only [L01, mem_insert, mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    rwa [hL] at h
  have hSb1_card : (S b1).card = 3 := by
    have h := card_S_nonbow H h4 hc4 hab.symm hbc.symm hNa (by rw [hNc, Finset.insert_comm a b]) hbb1 haa1 haa2 hcc1 hcc2 hnd9_b hnb12
    rwa [← hL01_b] at h
  have hSb2_card : (S b2).card = 3 := by
    have hnd' : ([b, a, c, b2, b1, a1, a2, c1, c2] : List W).Nodup :=
      nodup_idx9 hnd9 ([1, 0, 2, 6, 5, 3, 4, 7, 8] : List (Fin 9)) (by decide)
    have h := card_S_nonbow H h4 hc4 hab.symm hbc.symm hNa (by rw [hNc, Finset.insert_comm a b]) hbb2 haa1 haa2 hcc1 hcc2 hnd' (fun h => hnb12 h.symm)
    have hL : ({b, a, c, b2, b1, a1, a2, c1, c2} : Finset W) = L01 := by
      ext v; simp only [L01, mem_insert, mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    rwa [hL] at h
  -- Disjointness of all 6 S-sets
  have hd_a1a2 : Disjoint (S a1) (S a2) := disj_S_same hc4 haL haa1 haa2 ha12
  have hd_b1b2 : Disjoint (S b1) (S b2) := disj_S_same hc4 hbL hbb1 hbb2 hb12
  have hd_c1c2 : Disjoint (S c1) (S c2) := disj_S_same hc4 hcL hcc1 hcc2 hc12
  have hd_a1b1 : Disjoint (S a1) (S b1) := disj_S_diff hno5 haL hbL ha1L hb1L hab haa1 hbb1 (nodup_idx9 hnd9 ([0, 3, 5, 1] : List (Fin 9)) (by decide))
  have hd_a1b2 : Disjoint (S a1) (S b2) := disj_S_diff hno5 haL hbL ha1L hb2L hab haa1 hbb2 (nodup_idx9 hnd9 ([0, 3, 6, 1] : List (Fin 9)) (by decide))
  have hd_a2b1 : Disjoint (S a2) (S b1) := disj_S_diff hno5 haL hbL ha2L hb1L hab haa2 hbb1 (nodup_idx9 hnd9 ([0, 4, 5, 1] : List (Fin 9)) (by decide))
  have hd_a2b2 : Disjoint (S a2) (S b2) := disj_S_diff hno5 haL hbL ha2L hb2L hab haa2 hbb2 (nodup_idx9 hnd9 ([0, 4, 6, 1] : List (Fin 9)) (by decide))
  have hd_a1c1 : Disjoint (S a1) (S c1) := disj_S_diff hno5 haL hcL ha1L hc1L hca.symm haa1 hcc1 (nodup_idx9 hnd9 ([0, 3, 7, 2] : List (Fin 9)) (by decide))
  have hd_a1c2 : Disjoint (S a1) (S c2) := disj_S_diff hno5 haL hcL ha1L hc2L hca.symm haa1 hcc2 (nodup_idx9 hnd9 ([0, 3, 8, 2] : List (Fin 9)) (by decide))
  have hd_a2c1 : Disjoint (S a2) (S c1) := disj_S_diff hno5 haL hcL ha2L hc1L hca.symm haa2 hcc1 (nodup_idx9 hnd9 ([0, 4, 7, 2] : List (Fin 9)) (by decide))
  have hd_a2c2 : Disjoint (S a2) (S c2) := disj_S_diff hno5 haL hcL ha2L hc2L hca.symm haa2 hcc2 (nodup_idx9 hnd9 ([0, 4, 8, 2] : List (Fin 9)) (by decide))
  have hd_b1c1 : Disjoint (S b1) (S c1) := disj_S_diff hno5 hbL hcL hb1L hc1L hbc hbb1 hcc1 (nodup_idx9 hnd9 ([1, 5, 7, 2] : List (Fin 9)) (by decide))
  have hd_b1c2 : Disjoint (S b1) (S c2) := disj_S_diff hno5 hbL hcL hb1L hc2L hbc hbb1 hcc2 (nodup_idx9 hnd9 ([1, 5, 8, 2] : List (Fin 9)) (by decide))
  have hd_b2c1 : Disjoint (S b2) (S c1) := disj_S_diff hno5 hbL hcL hb2L hc1L hbc hbb2 hcc1 (nodup_idx9 hnd9 ([1, 6, 7, 2] : List (Fin 9)) (by decide))
  have hd_b2c2 : Disjoint (S b2) (S c2) := disj_S_diff hno5 hbL hcL hb2L hc2L hbc hbb2 hcc2 (nodup_idx9 hnd9 ([1, 6, 8, 2] : List (Fin 9)) (by decide))
  have hd_AB : Disjoint A2 B2 := by
    simp only [A2, B2, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hd_a1b1, hd_a2b1⟩, ⟨hd_a1b2, hd_a2b2⟩⟩
  have hd_AC : Disjoint A2 C2 := by
    simp only [A2, C2, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hd_a1c1, hd_a2c1⟩, ⟨hd_a1c2, hd_a2c2⟩⟩
  have hd_BC : Disjoint B2 C2 := by
    simp only [B2, C2, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hd_b1c1, hd_b2c1⟩, ⟨hd_b1c2, hd_b2c2⟩⟩
  have hA2_card : A2.card = 6 := by rw [card_union_of_disjoint hd_a1a2, hSa1_card, hSa2_card]
  have hB2_card : B2.card = 6 := by rw [card_union_of_disjoint hd_b1b2, hSb1_card, hSb2_card]
  -- No vertex outside L01 is adjacent to two distinct corners
  have hno_AB : ∀ {w u1 u2 : W}, w ∉ L01 → u1 ∈ A2 → u2 ∈ B2 → H.Adj w u1 → ¬ H.Adj w u2 := by
    intro w u1 u2 hwL hu1 hu2 h1 h2
    rcases mem_union.1 hu1 with ha' | ha' <;> rcases mem_union.1 hu2 with hb' | hb'
    · exact c8_no_common_two_corners hno8 hcL haL hbL ha1L hb1L hca hbc haa1 hbb1 (nodup_idx9 hnd9 ([2, 0, 3, 5, 1] : List (Fin 9)) (by decide)) ha' hb' hd_a1b1 hwL h1 h2
    · exact c8_no_common_two_corners hno8 hcL haL hbL ha1L hb2L hca hbc haa1 hbb2 (nodup_idx9 hnd9 ([2, 0, 3, 6, 1] : List (Fin 9)) (by decide)) ha' hb' hd_a1b2 hwL h1 h2
    · exact c8_no_common_two_corners hno8 hcL haL hbL ha2L hb1L hca hbc haa2 hbb1 (nodup_idx9 hnd9 ([2, 0, 4, 5, 1] : List (Fin 9)) (by decide)) ha' hb' hd_a2b1 hwL h1 h2
    · exact c8_no_common_two_corners hno8 hcL haL hbL ha2L hb2L hca hbc haa2 hbb2 (nodup_idx9 hnd9 ([2, 0, 4, 6, 1] : List (Fin 9)) (by decide)) ha' hb' hd_a2b2 hwL h1 h2
  have hno_AC : ∀ {w u1 u2 : W}, w ∉ L01 → u1 ∈ A2 → u2 ∈ C2 → H.Adj w u1 → ¬ H.Adj w u2 := by
    intro w u1 u2 hwL hu1 hu2 h1 h2
    rcases mem_union.1 hu1 with ha' | ha' <;> rcases mem_union.1 hu2 with hc' | hc'
    · exact c8_no_common_two_corners hno8 hbL haL hcL ha1L hc1L hab.symm hbc.symm haa1 hcc1 (nodup_idx9 hnd9 ([1, 0, 3, 7, 2] : List (Fin 9)) (by decide)) ha' hc' hd_a1c1 hwL h1 h2
    · exact c8_no_common_two_corners hno8 hbL haL hcL ha1L hc2L hab.symm hbc.symm haa1 hcc2 (nodup_idx9 hnd9 ([1, 0, 3, 8, 2] : List (Fin 9)) (by decide)) ha' hc' hd_a1c2 hwL h1 h2
    · exact c8_no_common_two_corners hno8 hbL haL hcL ha2L hc1L hab.symm hbc.symm haa2 hcc1 (nodup_idx9 hnd9 ([1, 0, 4, 7, 2] : List (Fin 9)) (by decide)) ha' hc' hd_a2c1 hwL h1 h2
    · exact c8_no_common_two_corners hno8 hbL haL hcL ha2L hc2L hab.symm hbc.symm haa2 hcc2 (nodup_idx9 hnd9 ([1, 0, 4, 8, 2] : List (Fin 9)) (by decide)) ha' hc' hd_a2c2 hwL h1 h2
  have hno_BC : ∀ {w u1 u2 : W}, w ∉ L01 → u1 ∈ B2 → u2 ∈ C2 → H.Adj w u1 → ¬ H.Adj w u2 := by
    intro w u1 u2 hwL hu1 hu2 h1 h2
    rcases mem_union.1 hu1 with hb' | hb' <;> rcases mem_union.1 hu2 with hc' | hc'
    · exact c8_no_common_two_corners hno8 haL hbL hcL hb1L hc1L hab hca hbb1 hcc1 (nodup_idx9 hnd9 ([0, 1, 5, 7, 2] : List (Fin 9)) (by decide)) hb' hc' hd_b1c1 hwL h1 h2
    · exact c8_no_common_two_corners hno8 haL hbL hcL hb1L hc2L hab hca hbb1 hcc2 (nodup_idx9 hnd9 ([0, 1, 5, 8, 2] : List (Fin 9)) (by decide)) hb' hc' hd_b1c2 hwL h1 h2
    · exact c8_no_common_two_corners hno8 haL hbL hcL hb2L hc1L hab hca hbb2 hcc1 (nodup_idx9 hnd9 ([0, 1, 6, 7, 2] : List (Fin 9)) (by decide)) hb' hc' hd_b2c1 hwL h1 h2
    · exact c8_no_common_two_corners hno8 haL hbL hcL hb2L hc2L hab hca hbb2 hcc2 (nodup_idx9 hnd9 ([0, 1, 6, 8, 2] : List (Fin 9)) (by decide)) hb' hc' hd_b2c2 hwL h1 h2
  -- Pairwise disjointness of L3A, L3B, L3C
  have hd_L3AB : Disjoint L3A L3B := by
    rw [Finset.disjoint_left]; intro r hrA hrB
    obtain ⟨u, huA, hur⟩ := mem_biUnion.1 hrA; obtain ⟨v, hvB, hvr⟩ := mem_biUnion.1 hrB
    exact hno_AB (fun h => (mem_sdiff.1 hur).2 (mem_union_left _ h)) huA hvB
      ((H.mem_neighborFinset u r).1 (mem_sdiff.1 hur).1).symm ((H.mem_neighborFinset v r).1 (mem_sdiff.1 hvr).1).symm
  have hd_L3AC : Disjoint L3A L3C := by
    rw [Finset.disjoint_left]; intro r hrA hrC
    obtain ⟨u, huA, hur⟩ := mem_biUnion.1 hrA; obtain ⟨v, hvC, hvr⟩ := mem_biUnion.1 hrC
    exact hno_AC (fun h => (mem_sdiff.1 hur).2 (mem_union_left _ h)) huA hvC
      ((H.mem_neighborFinset u r).1 (mem_sdiff.1 hur).1).symm ((H.mem_neighborFinset v r).1 (mem_sdiff.1 hvr).1).symm
  have hd_L3BC : Disjoint L3B L3C := by
    rw [Finset.disjoint_left]; intro r hrB hrC
    obtain ⟨u, huB, hur⟩ := mem_biUnion.1 hrB; obtain ⟨v, hvC, hvr⟩ := mem_biUnion.1 hrC
    exact hno_BC (fun h => (mem_sdiff.1 hur).2 (mem_union_left _ h)) huB hvC
      ((H.mem_neighborFinset u r).1 (mem_sdiff.1 hur).1).symm ((H.mem_neighborFinset v r).1 (mem_sdiff.1 hvr).1).symm
  -- Apply corner_L3_bound to A and B
  have hL3A_raw := corner_L3_bound H h4 hc4 hno5 hno8 hab hbc hca hNa hNb hNc hnd9 hna12
  have hL3A_ge8 : 8 ≤ L3A.card := hL3A_raw.1
  have hL3A_all9 : (∀ v : W, ∃ p q : W, H.Adj v p ∧ H.Adj v q ∧ H.Adj p q) → 9 ≤ L3A.card := hL3A_raw.2
  have hL3B_raw := corner_L3_bound H h4 hc4 hno5 hno8 hab.symm hca.symm hbc.symm hNb hNa (by rw [hNc, Finset.insert_comm a b]) hnd9_b hnb12
  have hL012_b : ({b, a, c, b1, b2, a1, a2, c1, c2} : Finset W) ∪
      (((H.neighborFinset b1 \ {b, a, c, b1, b2, a1, a2, c1, c2}) ∪ (H.neighborFinset b2 \ {b, a, c, b1, b2, a1, a2, c1, c2})) ∪
       ((H.neighborFinset a1 \ {b, a, c, b1, b2, a1, a2, c1, c2}) ∪ (H.neighborFinset a2 \ {b, a, c, b1, b2, a1, a2, c1, c2})) ∪
       ((H.neighborFinset c1 \ {b, a, c, b1, b2, a1, a2, c1, c2}) ∪ (H.neighborFinset c2 \ {b, a, c, b1, b2, a1, a2, c1, c2}))) = L012 := by
    rw [← hL01_b]
    dsimp only [L012, A2, B2, C2, S]
    rw [Finset.union_comm (H.neighborFinset b1 \ L01 ∪ H.neighborFinset b2 \ L01)]
  have hL3B_ge8 : 8 ≤ L3B.card := by
    have h1 := hL3B_raw.1
    dsimp only at h1
    rw [hL012_b, ← hL01_b] at h1
    exact h1
  have hL3B_all9 : (∀ v : W, ∃ p q : W, H.Adj v p ∧ H.Adj v q ∧ H.Adj p q) → 9 ≤ L3B.card := by
    intro hall
    have h1 := hL3B_raw.2 hall
    dsimp only at h1
    rw [hL012_b, ← hL01_b] at h1
    exact h1
  have hNa_sub : H.neighborFinset a ⊆ L01 := by
    rw [hNa]; intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl; exact hbL; exact hcL; exact ha1L; exact ha2L
  have hNb_sub : H.neighborFinset b ⊆ L01 := by
    rw [hNb]; intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl; exact haL; exact hcL; exact hb1L; exact hb2L
  have hNc_sub : H.neighborFinset c ⊆ L01 := by
    rw [hNc]; intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl; exact haL; exact hbL; exact hc1L; exact hc2L
  -- Helper: any r ∉ L012 has no neighbors in L01
  have hno_L01_of_notL012 : ∀ {r : W}, r ∉ L012 → ∀ v ∈ L01, ¬ H.Adj r v := by
    intro r hr012 v hvL hrv
    have hrL : r ∉ L01 := fun h => hr012 (mem_union_left _ h)
    simp only [L01, mem_insert, mem_singleton] at hvL
    rcases hvL with h | h | h | h | h | h | h | h | h
    · rw [h] at hrv; exact hrL (hNa_sub ((H.mem_neighborFinset a r).2 hrv.symm))
    · rw [h] at hrv; exact hrL (hNb_sub ((H.mem_neighborFinset b r).2 hrv.symm))
    · rw [h] at hrv; exact hrL (hNc_sub ((H.mem_neighborFinset c r).2 hrv.symm))
    · rw [h] at hrv; exact hr012 (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨(H.mem_neighborFinset a1 r).2 hrv.symm, hrL⟩)))))
    · rw [h] at hrv; exact hr012 (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨(H.mem_neighborFinset a2 r).2 hrv.symm, hrL⟩)))))
    · rw [h] at hrv; exact hr012 (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨(H.mem_neighborFinset b1 r).2 hrv.symm, hrL⟩)))))
    · rw [h] at hrv; exact hr012 (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨(H.mem_neighborFinset b2 r).2 hrv.symm, hrL⟩)))))
    · rw [h] at hrv; exact hr012 (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨(H.mem_neighborFinset c1 r).2 hrv.symm, hrL⟩))))
    · rw [h] at hrv; exact hr012 (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨(H.mem_neighborFinset c2 r).2 hrv.symm, hrL⟩))))
  -- Diameter >= 4 using z0 ∈ L3A and b
  have hdiam4 : ∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length := by
    obtain ⟨z0, hz0⟩ := Finset.card_pos.1 (by omega : 0 < L3A.card)
    obtain ⟨u0, hu0A, hz0N⟩ := mem_biUnion.1 hz0
    have hz0_012 : z0 ∉ L012 := (mem_sdiff.1 hz0N).2
    have hz0_adj := (H.mem_neighborFinset u0 z0).1 (mem_sdiff.1 hz0N).1
    have hz0_L : z0 ∉ L01 := fun h => hz0_012 (mem_union_left _ h)
    refine ⟨z0, b, fun p => ?_⟩
    cases p with
    | nil => exact (hz0_L hbL).elim
    | @cons _ v1 _ h1 p1 =>
      cases p1 with
      | nil => exact (hno_L01_of_notL012 hz0_012 b hbL h1).elim
      | @cons _ v2 _ h2 p2 =>
        cases p2 with
        | nil =>
          exact (hno_L01_of_notL012 hz0_012 v1 (hNb_sub ((H.mem_neighborFinset b v1).2 h2.symm)) h1).elim
        | @cons _ v3 _ h3 p3 =>
          cases p3 with
          | nil =>
            have hv2N : v2 ∈ H.neighborFinset b := (H.mem_neighborFinset b v2).2 h3.symm
            rw [hNb] at hv2N; simp only [mem_insert, mem_singleton] at hv2N
            rcases hv2N with h | h | h | h
            · rw [h] at h2; exact (hno_L01_of_notL012 hz0_012 v1 (hNa_sub ((H.mem_neighborFinset a v1).2 h2.symm)) h1).elim
            · rw [h] at h2; exact (hno_L01_of_notL012 hz0_012 v1 (hNc_sub ((H.mem_neighborFinset c v1).2 h2.symm)) h1).elim
            · rw [h] at h2; by_cases hv1L : v1 ∈ L01
              · exact (hno_L01_of_notL012 hz0_012 v1 hv1L h1).elim
              · exact (hno_AB hz0_L hu0A (mem_union_left _ (mem_sdiff.2 ⟨(H.mem_neighborFinset b1 v1).2 h2.symm, hv1L⟩)) hz0_adj.symm h1).elim
            · rw [h] at h2; by_cases hv1L : v1 ∈ L01
              · exact (hno_L01_of_notL012 hz0_012 v1 hv1L h1).elim
              · exact (hno_AB hz0_L hu0A (mem_union_right _ (mem_sdiff.2 ⟨(H.mem_neighborFinset b2 v1).2 h2.symm, hv1L⟩)) hz0_adj.symm h1).elim
          | cons _ _ => simp only [Walk.length_cons]; omega
  -- Total cardinality decomposition
  let L3 := L3A ∪ L3B ∪ L3C
  let L4 := Finset.univ \ (L012 ∪ L3)
  have hL01_L2_disj : Disjoint L01 (A2 ∪ B2 ∪ C2) := by
    rw [Finset.disjoint_right]; intro u hu
    rcases mem_union.1 hu with huAB | huC
    · rcases mem_union.1 huAB with huA | huB
      · rcases mem_union.1 huA with h | h <;> exact (mem_sdiff.1 h).2
      · rcases mem_union.1 huB with h | h <;> exact (mem_sdiff.1 h).2
    · rcases mem_union.1 huC with h | h <;> exact (mem_sdiff.1 h).2
  have hL012_L3_disj : Disjoint L012 L3 := by
    rw [Finset.disjoint_right]; intro r hr
    rcases mem_union.1 hr with hrAB | hrC
    · rcases mem_union.1 hrAB with hrA | hrB
      · obtain ⟨_, _, h⟩ := mem_biUnion.1 hrA; exact (mem_sdiff.1 h).2
      · obtain ⟨_, _, h⟩ := mem_biUnion.1 hrB; exact (mem_sdiff.1 h).2
    · obtain ⟨_, _, h⟩ := mem_biUnion.1 hrC; exact (mem_sdiff.1 h).2
  have hcard_total :
      L01.card + A2.card + B2.card + C2.card + L3A.card + L3B.card + L3C.card + L4.card =
        Fintype.card W := by
    have hL2 : (A2 ∪ B2 ∪ C2).card = A2.card + B2.card + C2.card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd_AC, hd_BC⟩), card_union_of_disjoint hd_AB]
    have hL012 : L012.card = L01.card + A2.card + B2.card + C2.card := by
      dsimp only [L012]; rw [card_union_of_disjoint hL01_L2_disj, hL2]; omega
    have hL3 : L3.card = L3A.card + L3B.card + L3C.card := by
      dsimp only [L3]; rw [card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd_L3AC, hd_L3BC⟩), card_union_of_disjoint hd_L3AB]
    have hU := Finset.card_sdiff_add_card_inter (Finset.univ : Finset W) (L012 ∪ L3)
    rw [Finset.univ_inter, Finset.card_univ, card_union_of_disjoint hL012_L3_disj] at hU
    dsimp only [L4]; omega
  -- Case split on H.Adj c1 c2
  by_cases hc12_adj : H.Adj c1 c2
  · have hSc1_card : (S c1).card = 2 := by
      have h := card_S_bow H h4 hc4 hca hbc hNa hNb hcc1 haa1 haa2 hbb1 hbb2 hnd9_c hc12_adj
      rwa [← hL01_c] at h
    have hSc2_card : (S c2).card = 2 := by
      have hnd' : ([c, a, b, c2, c1, a1, a2, b1, b2] : List W).Nodup :=
        nodup_idx9 hnd9 ([2, 0, 1, 8, 7, 3, 4, 5, 6] : List (Fin 9)) (by decide)
      have h := card_S_bow H h4 hc4 hca hbc hNa hNb hcc2 haa1 haa2 hbb1 hbb2 hnd' hc12_adj.symm
      have hL : ({c, a, b, c2, c1, a1, a2, b1, b2} : Finset W) = L01 := by
        ext v; simp only [L01, mem_insert, mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      rwa [hL] at h
    have hC2_card : C2.card = 4 := by rw [card_union_of_disjoint hd_c1c2, hSc1_card, hSc2_card]
    obtain ⟨x1, x2, hx12, hSc1_eq⟩ := Finset.card_eq_two.mp hSc1_card
    obtain ⟨y1, y2, hy12, hSc2_eq⟩ := Finset.card_eq_two.mp hSc2_card
    have hN3C_disj : (C2 : Set W).PairwiseDisjoint N3 := by
      intro u1 hu1 u2 hu2 hne12
      show Disjoint (N3 u1) (N3 u2)
      rw [Finset.disjoint_left]; intro r hr1 hr2
      have h1 := (H.mem_neighborFinset u1 r).1 (mem_sdiff.1 hr1).1
      have h2 := (H.mem_neighborFinset u2 r).1 (mem_sdiff.1 hr2).1
      have hrL : r ∉ L01 := fun h => (mem_sdiff.1 hr1).2 (mem_union_left _ h)
      rcases mem_union.1 hu1 with hu1' | hu1' <;> rcases mem_union.1 hu2 with hu2' | hu2'
      · rcases hc4 c1 u1 r u2 ((H.mem_neighborFinset c1 u1).1 (mem_sdiff.1 hu1').1) h1 h2.symm ((H.mem_neighborFinset c1 u2).1 (mem_sdiff.1 hu2').1).symm with h | h
        · exact hrL (h ▸ hc1L)
        · exact hne12 h
      · have hnd5' : ([c1, u1, r, u2, c2] : List W).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            not_or, and_true, or_false, not_false_eq_true]
          exact ⟨⟨ne_of_mem_notMem hc1L (mem_sdiff.1 hu1').2, ne_of_mem_notMem hc1L hrL, ne_of_mem_notMem hc1L (mem_sdiff.1 hu2').2, hc12⟩,
            ⟨H.ne_of_adj h1, hne12, ne_of_notMem_mem (mem_sdiff.1 hu1').2 hc2L⟩,
            ⟨H.ne_of_adj h2.symm, ne_of_notMem_mem hrL hc2L⟩,
            ne_of_notMem_mem (mem_sdiff.1 hu2').2 hc2L⟩
        exact hno5 (W2LeafTriNoC5.cycle5_of_adj hnd5' ((H.mem_neighborFinset c1 u1).1 (mem_sdiff.1 hu1').1) h1 h2.symm ((H.mem_neighborFinset c2 u2).1 (mem_sdiff.1 hu2').1).symm hc12_adj.symm)
      · have hnd5' : ([c2, u1, r, u2, c1] : List W).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            not_or, and_true, or_false, not_false_eq_true]
          exact ⟨⟨ne_of_mem_notMem hc2L (mem_sdiff.1 hu1').2, ne_of_mem_notMem hc2L hrL, ne_of_mem_notMem hc2L (mem_sdiff.1 hu2').2, hc12.symm⟩,
            ⟨H.ne_of_adj h1, hne12, ne_of_notMem_mem (mem_sdiff.1 hu1').2 hc1L⟩,
            ⟨H.ne_of_adj h2.symm, ne_of_notMem_mem hrL hc1L⟩,
            ne_of_notMem_mem (mem_sdiff.1 hu2').2 hc1L⟩
        exact hno5 (W2LeafTriNoC5.cycle5_of_adj hnd5' ((H.mem_neighborFinset c2 u1).1 (mem_sdiff.1 hu1').1) h1 h2.symm ((H.mem_neighborFinset c1 u2).1 (mem_sdiff.1 hu2').1).symm hc12_adj)
      · rcases hc4 c2 u1 r u2 ((H.mem_neighborFinset c2 u1).1 (mem_sdiff.1 hu1').1) h1 h2.symm ((H.mem_neighborFinset c2 u2).1 (mem_sdiff.1 hu2').1).symm with h | h
        · exact hrL (h ▸ hc2L)
        · exact hne12 h
    have hL3C_sum : L3C.card = (N3 x1).card + (N3 x2).card + (N3 y1).card + (N3 y2).card := by
      dsimp only [L3C]; rw [Finset.card_biUnion hN3C_disj]; dsimp only [C2]
      rw [Finset.sum_union hd_c1c2, hSc1_eq, hSc2_eq, sum_pair hx12, sum_pair hy12]; omega
    have hno_L3C_AB : ∀ r1 ∈ L3C, ∀ r2 ∈ L3A ∪ L3B, ¬ H.Adj r1 r2 := by
      intro r1 hr1 r2 hr2 h12
      obtain ⟨u, huC, hr1u⟩ := mem_biUnion.1 hr1
      have hr1L : r1 ∉ L01 := fun h => (mem_sdiff.1 hr1u).2 (mem_union_left _ h)
      have hur1 := (H.mem_neighborFinset u r1).1 (mem_sdiff.1 hr1u).1
      rcases mem_union.1 hr2 with hr2A | hr2B
      · obtain ⟨w, hwA, hr2w⟩ := mem_biUnion.1 hr2A
        have hwr2 := (H.mem_neighborFinset w r2).1 (mem_sdiff.1 hr2w).1
        have hr2L : r2 ∉ L01 := fun h => (mem_sdiff.1 hr2w).2 (mem_union_left _ h)
        have hr1w : r1 ≠ w := fun h => (mem_sdiff.1 hr1u).2 (mem_union_right _ (mem_union_left _ (mem_union_left _ (h ▸ hwA))))
        have hr2u : r2 ≠ u := fun h => (mem_sdiff.1 hr2w).2 (mem_union_right _ (mem_union_right _ (h ▸ huC)))
        rcases mem_union.1 huC with hu1 | hu2 <;> rcases mem_union.1 hwA with hw1 | hw2
        · exact c8_no_L3_cross_edge hno8 hcL hc1L haL ha1L hca hcc1 haa1 (nodup_idx9 hnd9 ([2, 7, 3, 0] : List (Fin 9)) (by decide)) hu1 hw1 hd_a1c1.symm hr1L hr2L hr1w hr2u hur1 hwr2 h12
        · exact c8_no_L3_cross_edge hno8 hcL hc1L haL ha2L hca hcc1 haa2 (nodup_idx9 hnd9 ([2, 7, 4, 0] : List (Fin 9)) (by decide)) hu1 hw2 hd_a2c1.symm hr1L hr2L hr1w hr2u hur1 hwr2 h12
        · exact c8_no_L3_cross_edge hno8 hcL hc2L haL ha1L hca hcc2 haa1 (nodup_idx9 hnd9 ([2, 8, 3, 0] : List (Fin 9)) (by decide)) hu2 hw1 hd_a1c2.symm hr1L hr2L hr1w hr2u hur1 hwr2 h12
        · exact c8_no_L3_cross_edge hno8 hcL hc2L haL ha2L hca hcc2 haa2 (nodup_idx9 hnd9 ([2, 8, 4, 0] : List (Fin 9)) (by decide)) hu2 hw2 hd_a2c2.symm hr1L hr2L hr1w hr2u hur1 hwr2 h12
      · obtain ⟨w, hwB, hr2w⟩ := mem_biUnion.1 hr2B
        have hwr2 := (H.mem_neighborFinset w r2).1 (mem_sdiff.1 hr2w).1
        have hr2L : r2 ∉ L01 := fun h => (mem_sdiff.1 hr2w).2 (mem_union_left _ h)
        have hr1w : r1 ≠ w := fun h => (mem_sdiff.1 hr1u).2 (mem_union_right _ (mem_union_left _ (mem_union_right _ (h ▸ hwB))))
        have hr2u : r2 ≠ u := fun h => (mem_sdiff.1 hr2w).2 (mem_union_right _ (mem_union_right _ (h ▸ huC)))
        rcases mem_union.1 huC with hu1 | hu2 <;> rcases mem_union.1 hwB with hw1 | hw2
        · exact c8_no_L3_cross_edge hno8 hcL hc1L hbL hb1L hbc.symm hcc1 hbb1 (nodup_idx9 hnd9 ([2, 7, 5, 1] : List (Fin 9)) (by decide)) hu1 hw1 hd_b1c1.symm hr1L hr2L hr1w hr2u hur1 hwr2 h12
        · exact c8_no_L3_cross_edge hno8 hcL hc1L hbL hb2L hbc.symm hcc1 hbb2 (nodup_idx9 hnd9 ([2, 7, 6, 1] : List (Fin 9)) (by decide)) hu1 hw2 hd_b2c1.symm hr1L hr2L hr1w hr2u hur1 hwr2 h12
        · exact c8_no_L3_cross_edge hno8 hcL hc2L hbL hb1L hbc.symm hcc2 hbb1 (nodup_idx9 hnd9 ([2, 8, 5, 1] : List (Fin 9)) (by decide)) hu2 hw1 hd_b1c2.symm hr1L hr2L hr1w hr2u hur1 hwr2 h12
        · exact c8_no_L3_cross_edge hno8 hcL hc2L hbL hb2L hbc.symm hcc2 hbb2 (nodup_idx9 hnd9 ([2, 8, 6, 1] : List (Fin 9)) (by decide)) hu2 hw2 hd_b2c2.symm hr1L hr2L hr1w hr2u hur1 hwr2 h12
    have hcap_r : ∀ {u r : W}, u ∈ C2 → r ∈ N3 u → (H.neighborFinset r) ∩ L012 = {u} := by
      intro u r huC hrN
      have hr012 : r ∉ L012 := (mem_sdiff.1 hrN).2
      have hrL : r ∉ L01 := fun h => hr012 (mem_union_left _ h)
      have hur := (H.mem_neighborFinset u r).1 (mem_sdiff.1 hrN).1
      ext t; simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hrt, htL⟩
        by_contra htu
        rcases mem_union.1 htL with htL01 | htL2
        · exact hno_L01_of_notL012 hr012 t htL01 hrt
        · rcases mem_union.1 htL2 with htAB | htC
          · rcases mem_union.1 htAB with htA | htB
            · exact hno_AC hrL htA huC hrt hur.symm
            · exact hno_BC hrL htB huC hrt hur.symm
          · exact Finset.disjoint_left.1 (hN3C_disj htC huC htu) (mem_sdiff.2 ⟨(H.mem_neighborFinset t r).2 hrt.symm, hr012⟩) hrN
      · rintro rfl; exact ⟨hur.symm, mem_union_right _ (mem_union_right _ huC)⟩
    have hC2_sub : C2 ⊆ L012 := fun u hu => mem_union_right _ (mem_union_right _ hu)
    have hx1S : x1 ∈ S c1 := by rw [hSc1_eq]; simp
    have hx2S : x2 ∈ S c1 := by rw [hSc1_eq]; simp
    have hy1S : y1 ∈ S c2 := by rw [hSc2_eq]; simp
    have hy2S : y2 ∈ S c2 := by rw [hSc2_eq]; simp
    have hC2_eq1 : C2 = {x1, x2, y1, y2} := by
      dsimp only [C2]; rw [hSc1_eq, hSc2_eq]; ext t; simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hC2_eq2 : C2 = {x2, x1, y1, y2} := by rw [hC2_eq1, Finset.insert_comm x1 x2]
    have hC2_eq3 : C2 = {y1, y2, x1, x2} := by
      rw [hC2_eq1]; ext t; simp only [mem_insert, mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
    have hC2_eq4 : C2 = {y2, y1, x1, x2} := by rw [hC2_eq3, Finset.insert_comm y1 y2]
    have hL4_x1 := fun h => bowtie_L4_from_one H h4 hc4 hno5 (L01 := L01) (L012 := L012) (L3A := L3A) (L3B := L3B) (L3C := L3C) (C2 := C2)
      hc1L subset_union_left hC2_eq1 hC2_sub rfl hL012_L3_disj
      hx12 hy12 ((H.mem_neighborFinset c1 x1).1 (mem_sdiff.1 hx1S).1) ((H.mem_neighborFinset c1 x2).1 (mem_sdiff.1 hx2S).1)
      (mem_sdiff.1 hx1S).2 (mem_sdiff.1 hx2S).2 hN3C_disj (fun r hr => hcap_r (mem_union_left _ hx1S) hr) hno_L3C_AB h
    have hL4_x2 := fun h => bowtie_L4_from_one H h4 hc4 hno5 (L01 := L01) (L012 := L012) (L3A := L3A) (L3B := L3B) (L3C := L3C) (C2 := C2)
      hc1L subset_union_left hC2_eq2 hC2_sub rfl hL012_L3_disj
      hx12.symm hy12 ((H.mem_neighborFinset c1 x2).1 (mem_sdiff.1 hx2S).1) ((H.mem_neighborFinset c1 x1).1 (mem_sdiff.1 hx1S).1)
      (mem_sdiff.1 hx2S).2 (mem_sdiff.1 hx1S).2 hN3C_disj (fun r hr => hcap_r (mem_union_left _ hx2S) hr) hno_L3C_AB h
    have hL4_y1 := fun h => bowtie_L4_from_one H h4 hc4 hno5 (L01 := L01) (L012 := L012) (L3A := L3A) (L3B := L3B) (L3C := L3C) (C2 := C2)
      hc2L subset_union_left hC2_eq3 hC2_sub rfl hL012_L3_disj
      hy12 hx12 ((H.mem_neighborFinset c2 y1).1 (mem_sdiff.1 hy1S).1) ((H.mem_neighborFinset c2 y2).1 (mem_sdiff.1 hy2S).1)
      (mem_sdiff.1 hy1S).2 (mem_sdiff.1 hy2S).2 hN3C_disj (fun r hr => hcap_r (mem_union_right _ hy1S) hr) hno_L3C_AB h
    have hL4_y2 := fun h => bowtie_L4_from_one H h4 hc4 hno5 (L01 := L01) (L012 := L012) (L3A := L3A) (L3B := L3B) (L3C := L3C) (C2 := C2)
      hc2L subset_union_left hC2_eq4 hC2_sub rfl hL012_L3_disj
      hy12.symm hx12 ((H.mem_neighborFinset c2 y2).1 (mem_sdiff.1 hy2S).1) ((H.mem_neighborFinset c2 y1).1 (mem_sdiff.1 hy1S).1)
      (mem_sdiff.1 hy2S).2 (mem_sdiff.1 hy1S).2 hN3C_disj (fun r hr => hcap_r (mem_union_right _ hy2S) hr) hno_L3C_AB h
    have hL012_c1 : L01 ∪ ((S c1 ∪ S c2) ∪ (S a1 ∪ S a2) ∪ (S b1 ∪ S b2)) = L012 := by
      dsimp only [L012, A2, B2, C2]
      rw [Finset.union_assoc (S c1 ∪ S c2), Finset.union_comm (S c1 ∪ S c2)]
    have hL012_c2 : L01 ∪ ((S c2 ∪ S c1) ∪ (S a1 ∪ S a2) ∪ (S b1 ∪ S b2)) = L012 := by
      rw [Finset.union_comm (S c2) (S c1)]; exact hL012_c1
    have hL3C_L4_ge8 : 8 ≤ L3C.card + L4.card := bowtie_C_combinatorics H
      (L012 := L012) (Sa1 := S a1) (Sa2 := S a2) (Sb1 := S b1) (Sb2 := S b2) (Sc1 := S c1) (Sc2 := S c2)
      hSc1_eq hx12 hSc2_eq hy12 hd_c1c2 hL3C_sum
      (fun u hu => by
        have h := deg_split_in_S H h4 hL01_c hNc (by rw [hNa, Finset.insert_comm b c]) (by rw [hNb, Finset.insert_comm a c]) rfl rfl rfl rfl hc1L
          hd_c1c2 (Finset.disjoint_union_right.2 ⟨hd_a1c1.symm, hd_a2c1.symm⟩)
          (Finset.disjoint_union_right.2 ⟨hd_b1c1.symm, hd_b2c1.symm⟩)
          (fun p hp q hq => no_edge_same_corner_S hno5 hcL hc1L hc2L hcc1 hcc2 hc12 hp hq) hu
        rwa [hL012_c1] at h)
      (fun u hu => by
        have hL' : L01 = {c, a, b, c2, c1, a1, a2, b1, b2} := by
          ext v; simp only [L01, mem_insert, mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        have hNc' : H.neighborFinset c = {a, b, c2, c1} := by
          rw [hNc]; ext v; simp only [mem_insert, mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        have h := deg_split_in_S H h4 hL' hNc' (by rw [hNa, Finset.insert_comm b c]) (by rw [hNb, Finset.insert_comm a c]) rfl rfl rfl rfl hc2L
          hd_c1c2.symm (Finset.disjoint_union_right.2 ⟨hd_a1c2.symm, hd_a2c2.symm⟩)
          (Finset.disjoint_union_right.2 ⟨hd_b1c2.symm, hd_b2c2.symm⟩)
          (fun p hp q hq h => no_edge_same_corner_S hno5 hcL hc1L hc2L hcc1 hcc2 hc12 hq hp h.symm) hu
        rwa [hL012_c2] at h)
      (fun u hu => card_nbr_in_S_le_one hc4 hc1L (mem_sdiff.1 hu).2)
      (fun u hu => card_nbr_in_S_le_one hc4 hc2L (mem_sdiff.1 hu).2)
      (fun u hu u' hu' huu' w hw huw => by
        rcases mem_union.1 hw with hwA | hwB
        · rcases mem_union.1 hwA with h1 | h2
          · exact c8_no_int_and_cross hno8 hcL hbL haL ha1L hc1L hbc.symm hab.symm haa1 hcc1 (nodup_idx9 hnd9 ([2, 1, 0, 3, 7] : List (Fin 9)) (by decide)) hu hu' h1 hd_a1c1.symm huu' huw
          · exact c8_no_int_and_cross hno8 hcL hbL haL ha2L hc1L hbc.symm hab.symm haa2 hcc1 (nodup_idx9 hnd9 ([2, 1, 0, 4, 7] : List (Fin 9)) (by decide)) hu hu' h2 hd_a2c1.symm huu' huw
        · rcases mem_union.1 hwB with h1 | h2
          · exact c8_no_int_and_cross hno8 hcL haL hbL hb1L hc1L hca hab hbb1 hcc1 (nodup_idx9 hnd9 ([2, 0, 1, 5, 7] : List (Fin 9)) (by decide)) hu hu' h1 hd_b1c1.symm huu' huw
          · exact c8_no_int_and_cross hno8 hcL haL hbL hb2L hc1L hca hab hbb2 hcc1 (nodup_idx9 hnd9 ([2, 0, 1, 6, 7] : List (Fin 9)) (by decide)) hu hu' h2 hd_b2c1.symm huu' huw)
      (fun u hu u' hu' huu' w hw huw => by
        rcases mem_union.1 hw with hwA | hwB
        · rcases mem_union.1 hwA with h1 | h2
          · exact c8_no_int_and_cross hno8 hcL hbL haL ha1L hc2L hbc.symm hab.symm haa1 hcc2 (nodup_idx9 hnd9 ([2, 1, 0, 3, 8] : List (Fin 9)) (by decide)) hu hu' h1 hd_a1c2.symm huu' huw
          · exact c8_no_int_and_cross hno8 hcL hbL haL ha2L hc2L hbc.symm hab.symm haa2 hcc2 (nodup_idx9 hnd9 ([2, 1, 0, 4, 8] : List (Fin 9)) (by decide)) hu hu' h2 hd_a2c2.symm huu' huw
        · rcases mem_union.1 hwB with h1 | h2
          · exact c8_no_int_and_cross hno8 hcL haL hbL hb1L hc2L hca hab hbb1 hcc2 (nodup_idx9 hnd9 ([2, 0, 1, 5, 8] : List (Fin 9)) (by decide)) hu hu' h1 hd_b1c2.symm huu' huw
          · exact c8_no_int_and_cross hno8 hcL haL hbL hb2L hc2L hca hab hbb2 hcc2 (nodup_idx9 hnd9 ([2, 0, 1, 6, 8] : List (Fin 9)) (by decide)) hu hu' h2 hd_b2c2.symm huu' huw)
      (fun u hu => by
        have huL : u ∉ L01 := by rcases mem_union.1 hu with h | h <;> exact (mem_sdiff.1 h).2
        exact ⟨card_nbr_in_S_le_one hc4 ha1L huL, card_nbr_in_S_le_one hc4 ha2L huL,
          card_nbr_in_S_le_one hc4 hb1L huL, card_nbr_in_S_le_one hc4 hb2L huL⟩)
      (fun u hu w1 hw1 w2 hw2 h1 h2 => hno_AB (by rcases mem_union.1 hu with h | h <;> exact (mem_sdiff.1 h).2) hw1 hw2 h1 h2)
      (fun u hu v hv huv ⟨w1, hw1⟩ ⟨w2, hw2⟩ w hw => by
        have h1 := (H.mem_neighborFinset u w1).1 (mem_inter.1 hw1).1
        have h2 := (H.mem_neighborFinset u w2).1 (mem_inter.1 hw2).1
        have h3 := (H.mem_neighborFinset v w).1 (mem_inter.1 hw).1
        rcases mem_union.1 (mem_inter.1 hw).2 with hwA1 | hwA2
        · rcases mem_union.1 hu with hu1 | hu2 <;> rcases mem_union.1 hv with hv1 | hv2
          · exact c8_no_two_touch_opp hno8 hc1L haL ha1L ha2L haa1 haa2 (nodup_idx9 hnd9 ([7, 3, 0, 4] : List (Fin 9)) (by decide)) hv1 hu1 huv.symm hwA1 (mem_inter.1 hw2).2 hd_a1c1.symm hd_a2c1.symm hd_a1a2 h3 h2
          · exact c8_bowtie_opp_no_same_S hno5 hno8 hcL hc1L hc2L ha1L hcc1 hcc2 hc12_adj (nodup_idx9 hnd9 ([7, 2, 8, 3] : List (Fin 9)) (by decide)) hu1 hv2 (mem_inter.1 hw1).2 hwA1 hd_c1c2 hd_a1c1.symm hd_a1c2.symm h1 h3
          · exact c8_bowtie_opp_no_same_S hno5 hno8 hcL hc1L hc2L ha1L hcc1 hcc2 hc12_adj (nodup_idx9 hnd9 ([7, 2, 8, 3] : List (Fin 9)) (by decide)) hv1 hu2 hwA1 (mem_inter.1 hw1).2 hd_c1c2 hd_a1c1.symm hd_a1c2.symm h3 h1
          · exact c8_no_two_touch_opp hno8 hc2L haL ha1L ha2L haa1 haa2 (nodup_idx9 hnd9 ([8, 3, 0, 4] : List (Fin 9)) (by decide)) hv2 hu2 huv.symm hwA1 (mem_inter.1 hw2).2 hd_a1c2.symm hd_a2c2.symm hd_a1a2 h3 h2
        · rcases mem_union.1 hu with hu1 | hu2 <;> rcases mem_union.1 hv with hv1 | hv2
          · exact c8_no_two_touch_opp hno8 hc1L haL ha1L ha2L haa1 haa2 (nodup_idx9 hnd9 ([7, 3, 0, 4] : List (Fin 9)) (by decide)) hu1 hv1 huv (mem_inter.1 hw1).2 hwA2 hd_a1c1.symm hd_a2c1.symm hd_a1a2 h1 h3
          · exact c8_bowtie_opp_no_same_S hno5 hno8 hcL hc1L hc2L ha2L hcc1 hcc2 hc12_adj (nodup_idx9 hnd9 ([7, 2, 8, 4] : List (Fin 9)) (by decide)) hu1 hv2 (mem_inter.1 hw2).2 hwA2 hd_c1c2 hd_a2c1.symm hd_a2c2.symm h2 h3
          · exact c8_bowtie_opp_no_same_S hno5 hno8 hcL hc1L hc2L ha2L hcc1 hcc2 hc12_adj (nodup_idx9 hnd9 ([7, 2, 8, 4] : List (Fin 9)) (by decide)) hv1 hu2 hwA2 (mem_inter.1 hw2).2 hd_c1c2 hd_a2c1.symm hd_a2c2.symm h3 h2
          · exact c8_no_two_touch_opp hno8 hc2L haL ha1L ha2L haa1 haa2 (nodup_idx9 hnd9 ([8, 3, 0, 4] : List (Fin 9)) (by decide)) hu2 hv2 huv (mem_inter.1 hw1).2 hwA2 hd_a1c2.symm hd_a2c2.symm hd_a1a2 h1 h3)
      (fun u hu v hv huv ⟨w1, hw1⟩ ⟨w2, hw2⟩ w hw => by
        have h1 := (H.mem_neighborFinset u w1).1 (mem_inter.1 hw1).1
        have h2 := (H.mem_neighborFinset u w2).1 (mem_inter.1 hw2).1
        have h3 := (H.mem_neighborFinset v w).1 (mem_inter.1 hw).1
        rcases mem_union.1 (mem_inter.1 hw).2 with hwB1 | hwB2
        · rcases mem_union.1 hu with hu1 | hu2 <;> rcases mem_union.1 hv with hv1 | hv2
          · exact c8_no_two_touch_opp hno8 hc1L hbL hb1L hb2L hbb1 hbb2 (nodup_idx9 hnd9 ([7, 5, 1, 6] : List (Fin 9)) (by decide)) hv1 hu1 huv.symm hwB1 (mem_inter.1 hw2).2 hd_b1c1.symm hd_b2c1.symm hd_b1b2 h3 h2
          · exact c8_bowtie_opp_no_same_S hno5 hno8 hcL hc1L hc2L hb1L hcc1 hcc2 hc12_adj (nodup_idx9 hnd9 ([7, 2, 8, 5] : List (Fin 9)) (by decide)) hu1 hv2 (mem_inter.1 hw1).2 hwB1 hd_c1c2 hd_b1c1.symm hd_b1c2.symm h1 h3
          · exact c8_bowtie_opp_no_same_S hno5 hno8 hcL hc1L hc2L hb1L hcc1 hcc2 hc12_adj (nodup_idx9 hnd9 ([7, 2, 8, 5] : List (Fin 9)) (by decide)) hv1 hu2 hwB1 (mem_inter.1 hw1).2 hd_c1c2 hd_b1c1.symm hd_b1c2.symm h3 h1
          · exact c8_no_two_touch_opp hno8 hc2L hbL hb1L hb2L hbb1 hbb2 (nodup_idx9 hnd9 ([8, 5, 1, 6] : List (Fin 9)) (by decide)) hv2 hu2 huv.symm hwB1 (mem_inter.1 hw2).2 hd_b1c2.symm hd_b2c2.symm hd_b1b2 h3 h2
        · rcases mem_union.1 hu with hu1 | hu2 <;> rcases mem_union.1 hv with hv1 | hv2
          · exact c8_no_two_touch_opp hno8 hc1L hbL hb1L hb2L hbb1 hbb2 (nodup_idx9 hnd9 ([7, 5, 1, 6] : List (Fin 9)) (by decide)) hu1 hv1 huv (mem_inter.1 hw1).2 hwB2 hd_b1c1.symm hd_b2c1.symm hd_b1b2 h1 h3
          · exact c8_bowtie_opp_no_same_S hno5 hno8 hcL hc1L hc2L hb2L hcc1 hcc2 hc12_adj (nodup_idx9 hnd9 ([7, 2, 8, 6] : List (Fin 9)) (by decide)) hu1 hv2 (mem_inter.1 hw2).2 hwB2 hd_c1c2 hd_b2c1.symm hd_b2c2.symm h2 h3
          · exact c8_bowtie_opp_no_same_S hno5 hno8 hcL hc1L hc2L hb2L hcc1 hcc2 hc12_adj (nodup_idx9 hnd9 ([7, 2, 8, 6] : List (Fin 9)) (by decide)) hv1 hu2 hwB2 (mem_inter.1 hw2).2 hd_c1c2 hd_b2c1.symm hd_b2c2.symm h3 h2
          · exact c8_no_two_touch_opp hno8 hc2L hbL hb1L hb2L hbb1 hbb2 (nodup_idx9 hnd9 ([8, 5, 1, 6] : List (Fin 9)) (by decide)) hu2 hv2 huv (mem_inter.1 hw1).2 hwB2 hd_b1c2.symm hd_b2c2.symm hd_b1b2 h1 h3)
      hL4_x1 hL4_x2 hL4_y1 hL4_y2
    refine ⟨hdiam4, by omega, fun hc2 => (hc2 c1 c2 hcc1 hcc2 hc1a hc1b hc2a hc2b hc12_adj).elim, fun hall => ?_⟩
    have hA9 := hL3A_all9 hall
    have hB9 := hL3B_all9 hall
    omega
  · -- Isolated triangle: ¬ H.Adj c1 c2
    have hSc1_card : (S c1).card = 3 := by
      have h := card_S_nonbow H h4 hc4 hca hbc (by rw [hNa, Finset.insert_comm b c]) (by rw [hNb, Finset.insert_comm a c]) hcc1 haa1 haa2 hbb1 hbb2 hnd9_c hc12_adj
      rwa [← hL01_c] at h
    have hSc2_card : (S c2).card = 3 := by
      have hnd' : ([c, a, b, c2, c1, a1, a2, b1, b2] : List W).Nodup :=
        nodup_idx9 hnd9 ([2, 0, 1, 8, 7, 3, 4, 5, 6] : List (Fin 9)) (by decide)
      have h := card_S_nonbow H h4 hc4 hca hbc (by rw [hNa, Finset.insert_comm b c]) (by rw [hNb, Finset.insert_comm a c]) hcc2 haa1 haa2 hbb1 hbb2 hnd' (fun h => hc12_adj h.symm)
      have hL : ({c, a, b, c2, c1, a1, a2, b1, b2} : Finset W) = L01 := by
        ext v; simp only [L01, mem_insert, mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      rwa [hL] at h
    have hC2_card : C2.card = 6 := by rw [card_union_of_disjoint hd_c1c2, hSc1_card, hSc2_card]
    have hL3C_raw := corner_L3_bound H h4 hc4 hno5 hno8 hca hab hbc hNc (by rw [hNa, Finset.insert_comm b c]) (by rw [hNb, Finset.insert_comm a c]) hnd9_c hc12_adj
    have hL012_c : ({c, a, b, c1, c2, a1, a2, b1, b2} : Finset W) ∪
        (((H.neighborFinset c1 \ {c, a, b, c1, c2, a1, a2, b1, b2}) ∪ (H.neighborFinset c2 \ {c, a, b, c1, c2, a1, a2, b1, b2})) ∪
         ((H.neighborFinset a1 \ {c, a, b, c1, c2, a1, a2, b1, b2}) ∪ (H.neighborFinset a2 \ {c, a, b, c1, c2, a1, a2, b1, b2})) ∪
         ((H.neighborFinset b1 \ {c, a, b, c1, c2, a1, a2, b1, b2}) ∪ (H.neighborFinset b2 \ {c, a, b, c1, c2, a1, a2, b1, b2}))) = L012 := by
      rw [← hL01_c]
      dsimp only [L012, A2, B2, C2, S]
      rw [Finset.union_assoc (H.neighborFinset c1 \ L01 ∪ H.neighborFinset c2 \ L01),
        Finset.union_comm (H.neighborFinset c1 \ L01 ∪ H.neighborFinset c2 \ L01)]
    have hL3C_ge8 : 8 ≤ L3C.card := by
      have h1 := hL3C_raw.1
      dsimp only at h1
      rw [hL012_c, ← hL01_c] at h1
      exact h1
    exact ⟨hdiam4, by omega, fun _ => by omega, fun _ => by omega⟩

/-- Component reduction for 4-regular `C4, C5`-free graphs with a triangle. -/
theorem component_reduction_no_c5 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a0 b0 c0 : V} (hab : G.Adj a0 b0) (hbc : G.Adj b0 c0) (hca : G.Adj c0 a0)
    (h4 : ∀ v : V, G.degree v = 4)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) :
    let S : Set V := {x | G.Reachable a0 x}
    ∀ [Fintype S] [DecidableRel (G.induce S).Adj],
    let H := G.induce S
    H.Connected ∧
    (∀ v : S, H.degree v = 4) ∧
    (∀ a x b y : S, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) ∧
    (∃ a b c : S, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) ∧
    (∀ m : ℕ, SimpleGraph.cycleGraph m ⊑ H → SimpleGraph.cycleGraph m ⊑ G) := by
  classical
  intro S _ _ H
  let r : S := ⟨a0, Reachable.refl a0⟩
  have : Nonempty S := ⟨r⟩
  have hreach_r : ∀ x : S, H.Reachable r x := by
    intro x
    obtain ⟨p⟩ := x.property
    have hmem : ∀ z ∈ p.support, z ∈ S := fun z hz => (p.takeUntil z hz).reachable
    exact ⟨p.induce S hmem⟩
  have hconn : H.Connected := SimpleGraph.Connected.mk (fun x y => (hreach_r x).symm.trans (hreach_r y))
  have h4H : ∀ v : S, H.degree v = 4 := by
    intro v
    have hsub : G.neighborSet v.val ⊆ S := fun y hy => v.property.trans hy.reachable
    have h1 := SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (s := S) hsub
    convert h1.trans (h4 v.val)
  have hc4H : ∀ a x b y : S, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y := by
    intro a x b y h1 h2 h3 h4'
    rcases hc4 a.1 x.1 b.1 y.1 h1 h2 h3 h4' with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have htriH : ∃ a b c : S, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a :=
    ⟨r, ⟨b0, hab.reachable⟩, ⟨c0, hca.symm.reachable⟩, hab, hbc, hca⟩
  have hlift : ∀ m : ℕ, SimpleGraph.cycleGraph m ⊑ H → SimpleGraph.cycleGraph m ⊑ G := by
    intro m ⟨f⟩
    exact ⟨(SimpleGraph.Embedding.induce S).toCopy.comp f⟩
  exact ⟨hconn, h4H, hc4H, htriH, hlift⟩

end W2LeafTriLayer3

namespace W2RationalTraceMoore

private lemma not_sq_rat_of_nat (m : ℕ) (hm : ∀ k : ℕ, k ^ 2 ≠ m) (q : ℚ) :
    q ^ 2 ≠ (m : ℚ) := by
  intro hq
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hqnum : (q.num : ℚ) ^ 2 = (m : ℚ) * (q.den : ℚ) ^ 2 := by
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = (m : ℚ) := by
      rwa [Rat.num_div_den]
    rw [div_pow] at h1
    exact (div_eq_iff (pow_ne_zero 2 hden0)).mp h1
  have hint : q.num ^ 2 = (m : ℤ) * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hqnum
  have hnat : q.num.natAbs ^ 2 = m * q.den ^ 2 := by
    have h := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h
  have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨m, by rw [hnat, mul_comm]⟩
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) :=
    (q.reduced.symm.pow_left 2).pow_right 2
  have hden1 : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  rw [hden1, mul_one] at hnat
  exact hm q.num.natAbs hnat

private lemma trace_add_of_isCompl
    {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    {S U : Submodule ℚ E} (hSU : IsCompl S U) (T : E →ₗ[ℚ] E) :
    LinearMap.trace ℚ E T =
      LinearMap.trace ℚ S (S.projectionOnto U hSU ∘ₗ T ∘ₗ S.subtype) +
      LinearMap.trace ℚ U (U.projectionOnto S hSU.symm ∘ₗ T ∘ₗ U.subtype) := by
  have hid :
      S.subtype ∘ₗ S.projectionOnto U hSU + U.subtype ∘ₗ U.projectionOnto S hSU.symm =
        LinearMap.id := by
    ext x
    have hx : x ∈ S ⊔ U := by
      rw [hSU.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.id_apply, map_add]
    have hpa : S.projectionOnto U hSU a = ⟨a, ha⟩ :=
      Submodule.projectionOnto_apply_left hSU ⟨a, ha⟩
    have hpb : S.projectionOnto U hSU b = 0 :=
      Submodule.projectionOnto_apply_right hSU ⟨b, hb⟩
    have hqa : U.projectionOnto S hSU.symm a = 0 :=
      Submodule.projectionOnto_apply_right hSU.symm ⟨a, ha⟩
    have hqb : U.projectionOnto S hSU.symm b = ⟨b, hb⟩ :=
      Submodule.projectionOnto_apply_left hSU.symm ⟨b, hb⟩
    simp [hpa, hpb, hqa, hqb]
  have hT :
      T = (T ∘ₗ S.subtype) ∘ₗ S.projectionOnto U hSU +
          (T ∘ₗ U.subtype) ∘ₗ U.projectionOnto S hSU.symm := by
    calc
      T = T ∘ₗ LinearMap.id := (LinearMap.comp_id T).symm
      _ = T ∘ₗ (S.subtype ∘ₗ S.projectionOnto U hSU +
          U.subtype ∘ₗ U.projectionOnto S hSU.symm) := by rw [hid]
      _ = (T ∘ₗ S.subtype) ∘ₗ S.projectionOnto U hSU +
          (T ∘ₗ U.subtype) ∘ₗ U.projectionOnto S hSU.symm := by
        rw [LinearMap.comp_add, LinearMap.comp_assoc, LinearMap.comp_assoc]
  conv_lhs => rw [hT]
  rw [map_add,
    LinearMap.trace_comp_comm' (S.projectionOnto U hSU) (T ∘ₗ S.subtype),
    LinearMap.trace_comp_comm' (U.projectionOnto S hSU.symm) (T ∘ₗ U.subtype)]

private lemma trace_eq_zero_of_sq_eq_nonsquare_smul_aux :
    ∀ (n : ℕ) {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E],
      Module.finrank ℚ E ≤ n →
      ∀ (T : E →ₗ[ℚ] E) (d : ℚ), (∀ q : ℚ, q ^ 2 ≠ d) →
        T ∘ₗ T = d • LinearMap.id → LinearMap.trace ℚ E T = 0
  | 0, E, _, _, _, hfin, T, _, _, _ => by
    have h0 : Module.finrank ℚ E = 0 := Nat.eq_zero_of_le_zero hfin
    have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have hT0 : T = 0 := Subsingleton.elim T 0
    simp [hT0]
  | n + 1, E, _, _, _, hfin, T, d, hd, hsq => by
    by_cases hsub : Subsingleton E
    · have : Subsingleton E := hsub
      have hT0 : T = 0 := Subsingleton.elim T 0
      simp [hT0]
    · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hTT : ∀ x : E, T (T x) = d • x := fun x => by
        have h := congrArg (fun f : E →ₗ[ℚ] E => f x) hsq
        simpa using h
      have hlin : ∀ a b : ℚ, a • v + b • T v = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        by_cases hb : b = 0
        · subst hb
          simp only [zero_smul, add_zero] at hab
          exact ⟨(smul_eq_zero.mp hab).resolve_right hv, rfl⟩
        · exfalso
          have hTv : T v = (-a / b) • v := by
            have h1 : b • T v = (-a) • v := by
              rw [neg_smul]
              exact eq_neg_of_add_eq_zero_right hab
            calc
              T v = b⁻¹ • (b • T v) := by rw [inv_smul_smul₀ hb]
              _ = b⁻¹ • ((-a) • v) := by rw [h1]
              _ = (-a / b) • v := by rw [smul_smul, div_eq_inv_mul]
          have h2 : ((-a / b) ^ 2 - d) • v = 0 := by
            rw [sub_smul, pow_two, mul_smul, ← hTv, ← map_smul, ← hTv, hTT v, sub_self]
          have h3 : (-a / b) ^ 2 - d = 0 := (smul_eq_zero.mp h2).resolve_right hv
          exact hd (-a / b) (sub_eq_zero.mp h3)
      let S : Submodule ℚ E := Submodule.span ℚ ({v, T v} : Set E)
      have hvS : v ∈ S := Submodule.subset_span (Set.mem_insert v {T v})
      have hTvS : T v ∈ S := Submodule.subset_span (Set.mem_insert_of_mem v rfl)
      have hSinv : ∀ x ∈ S, T x ∈ S := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro y hy
          rcases Set.mem_insert_iff.mp hy with rfl | hy'
          · exact hTvS
          · rw [Set.mem_singleton_iff.mp hy', hTT v]
            exact S.smul_mem d hvS
        · simp
        · intro x y _ _ hx' hy'
          rw [map_add]
          exact S.add_mem hx' hy'
        · intro c x _ hx'
          rw [map_smul]
          exact S.smul_mem c hx'
      let f : (Fin 2 → ℚ) →ₗ[ℚ] S :=
        { toFun := fun c => ⟨c 0 • v + c 1 • T v, S.add_mem (S.smul_mem _ hvS) (S.smul_mem _ hTvS)⟩
          map_add' := fun c1 c2 => by
            apply Subtype.ext
            simp only [Pi.add_apply, Submodule.coe_add, add_smul]
            abel
          map_smul' := fun r c => by
            apply Subtype.ext
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul,
              smul_add, mul_smul] }
      have hfinj : Function.Injective f := by
        intro c1 c2 hc
        have hval : (c1 0 - c2 0) • v + (c1 1 - c2 1) • T v = 0 := by
          have h := congrArg Subtype.val hc
          dsimp [f] at h
          rw [sub_smul, sub_smul]
          have h0 : (c1 0 • v + c1 1 • T v) - (c2 0 • v + c2 1 • T v) = 0 := sub_eq_zero.mpr h
          rw [← h0]
          abel
        have ⟨h0, h1⟩ := hlin _ _ hval
        ext i
        fin_cases i
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1
      have hfsurj : Function.Surjective f := by
        intro ⟨x, hx⟩
        have hle : S ≤ LinearMap.range (S.subtype ∘ₗ f) := by
          rw [Submodule.span_le]
          intro y hy
          rcases Set.mem_insert_iff.mp hy with rfl | hy'
          · refine ⟨![1, 0], ?_⟩
            simp [f]
          · rw [Set.mem_singleton_iff.mp hy']
            refine ⟨![0, 1], ?_⟩
            simp [f]
        rcases hle hx with ⟨c, hc⟩
        exact ⟨c, Subtype.ext hc⟩
      let e : (Fin 2 → ℚ) ≃ₗ[ℚ] S := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
      obtain ⟨U, hSU⟩ := Submodule.exists_isCompl S
      let pS := S.projectionOnto U hSU
      let pU := U.projectionOnto S hSU.symm
      let TS : S →ₗ[ℚ] S := pS ∘ₗ T ∘ₗ S.subtype
      let TU : U →ₗ[ℚ] U := pU ∘ₗ T ∘ₗ U.subtype
      have htrS : LinearMap.trace ℚ S TS = 0 := by
        let M : Matrix (Fin 2) (Fin 2) ℚ := !![0, d; 1, 0]
        have hconj : e.symm.conj TS = Matrix.toLin' M := by
          apply LinearMap.ext
          intro c
          apply e.injective
          simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.symm_symm,
            LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
          apply Subtype.ext
          have hTS : TS (e c) = ⟨T (e c : E), hSinv (e c : E) (e c).2⟩ :=
            Submodule.projectionOnto_apply_left hSU ⟨T (e c : E), hSinv (e c : E) (e c).2⟩
          have he : ∀ x : Fin 2 → ℚ, (e x : E) = x 0 • v + x 1 • T v := fun _ => rfl
          have hM0 : (Matrix.toLin' M c) 0 = d * c 1 := by
            simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
          have hM1 : (Matrix.toLin' M c) 1 = c 0 := by
            simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
          rw [hTS]
          change T (e c : E) = (e ((Matrix.toLin' M) c) : E)
          rw [he c, he ((Matrix.toLin' M) c), hM0, hM1, map_add, map_smul, map_smul,
            hTT v, smul_smul, mul_comm d (c 1), add_comm]
        rw [← LinearMap.trace_conj' TS e.symm, hconj,
          LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)),
          LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
        simp [M, Matrix.trace, Matrix.diag]
      have hfinS : Module.finrank ℚ S = 2 := by
        rw [← e.finrank_eq, Module.finrank_fin_fun]
      have hfinU : Module.finrank ℚ U ≤ n := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hSU
        omega
      have hTU_sq : TU ∘ₗ TU = d • LinearMap.id := by
        apply LinearMap.ext
        intro u
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, TU,
          Submodule.coe_subtype]
        have hsplit : (pS (T (u : E)) : E) + (pU (T (u : E)) : E) = T (u : E) := by
          have hx : T (u : E) ∈ S ⊔ U := by
            rw [hSU.sup_eq_top]
            trivial
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
          rw [← hab, map_add, map_add]
          have hpa : pS a = ⟨a, ha⟩ := Submodule.projectionOnto_apply_left hSU ⟨a, ha⟩
          have hpb : pS b = 0 := Submodule.projectionOnto_apply_right hSU ⟨b, hb⟩
          have hqa : pU a = 0 := Submodule.projectionOnto_apply_right hSU.symm ⟨a, ha⟩
          have hqb : pU b = ⟨b, hb⟩ := Submodule.projectionOnto_apply_left hSU.symm ⟨b, hb⟩
          simp [hpa, hpb, hqa, hqb]
        have hTsplit : T (pS (T (u : E)) : E) + T (pU (T (u : E)) : E) = d • (u : E) := by
          rw [← map_add, hsplit, hTT (u : E)]
        have hzero : pU (T (pS (T (u : E)) : E)) = 0 :=
          Submodule.projectionOnto_apply_right hSU.symm
            ⟨T (pS (T (u : E)) : E), hSinv _ (pS (T (u : E))).2⟩
        have hres := congrArg pU hTsplit
        rw [map_add, hzero, zero_add, map_smul,
          Submodule.projectionOnto_apply_left hSU.symm u] at hres
        exact hres
      have htrU : LinearMap.trace ℚ U TU = 0 :=
        trace_eq_zero_of_sq_eq_nonsquare_smul_aux n hfinU TU d hd hTU_sq
      rw [trace_add_of_isCompl hSU T]
      change LinearMap.trace ℚ S TS + LinearMap.trace ℚ U TU = 0
      rw [htrS, htrU, add_zero]

private lemma trace_eq_zero_of_sq_eq_nonsquare_smul_idem
    {V : Type*} [Fintype V] [DecidableEq V]
    (T R : Matrix V V ℚ) (d : ℚ) (hd : ∀ q : ℚ, q ^ 2 ≠ d)
    (hR : R * R = R) (hTR : T * R = T) (hRT : R * T = T)
    (hsq : T * T = d • R) :
    T.trace = 0 := by
  let r : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' R
  let t : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' T
  have hrr : ∀ x, r (r x) = r x := fun x => by
    have h : r ∘ₗ r = r := by
      dsimp [r]
      rw [← Matrix.toLin'_mul, hR]
    exact congrArg (fun f : (V → ℚ) →ₗ[ℚ] (V → ℚ) => f x) h
  have htr : ∀ x, t (r x) = t x := fun x => by
    have h : t ∘ₗ r = t := by
      dsimp [t, r]
      rw [← Matrix.toLin'_mul, hTR]
    exact congrArg (fun f : (V → ℚ) →ₗ[ℚ] (V → ℚ) => f x) h
  have hrt : ∀ x, r (t x) = t x := fun x => by
    have h : r ∘ₗ t = t := by
      dsimp [t, r]
      rw [← Matrix.toLin'_mul, hRT]
    exact congrArg (fun f : (V → ℚ) →ₗ[ℚ] (V → ℚ) => f x) h
  have htt : ∀ x, t (t x) = d • r x := fun x => by
    have h : t ∘ₗ t = d • r := by
      dsimp [t, r]
      rw [← Matrix.toLin'_mul, hsq, map_smul]
    exact congrArg (fun f : (V → ℚ) →ₗ[ℚ] (V → ℚ) => f x) h
  let E : Submodule ℚ (V → ℚ) := LinearMap.range r
  let K : Submodule ℚ (V → ℚ) := LinearMap.ker r
  have hEK : IsCompl E K := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxE hxK
      rcases hxE with ⟨y, rfl⟩
      rw [← hrr y]
      exact hxK
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨r x, ⟨x, rfl⟩, x - r x, ?_, ?_⟩
      · show r (x - r x) = 0
        rw [map_sub, hrr x, sub_self]
      · abel
  let tE : E →ₗ[ℚ] E := E.projectionOnto K hEK ∘ₗ t ∘ₗ E.subtype
  let tK : K →ₗ[ℚ] K := K.projectionOnto E hEK.symm ∘ₗ t ∘ₗ K.subtype
  have htK : tK = 0 := by
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    have hrx : r x = 0 := hx
    simp only [tK, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply]
    rw [← htr x, hrx, map_zero, map_zero]
  have htE_sq : tE ∘ₗ tE = d • LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    have hrx : r x = x := by
      rcases hx with ⟨y, rfl⟩
      exact hrr y
    have htxE : t x ∈ E := ⟨t x, hrt x⟩
    have hstep1 : tE ⟨x, hx⟩ = ⟨t x, htxE⟩ :=
      Submodule.projectionOnto_apply_left hEK ⟨t x, htxE⟩
    have httxE : t (t x) ∈ E := ⟨t (t x), hrt (t x)⟩
    have hstep2 : tE ⟨t x, htxE⟩ = ⟨t (t x), httxE⟩ :=
      Submodule.projectionOnto_apply_left hEK ⟨t (t x), httxE⟩
    simp only [LinearMap.comp_apply, hstep1, hstep2, LinearMap.smul_apply, LinearMap.id_apply]
    apply Subtype.ext
    change t (t x) = d • x
    rw [htt x, hrx]
  have htrE : LinearMap.trace ℚ E tE = 0 :=
    trace_eq_zero_of_sq_eq_nonsquare_smul_aux (Module.finrank ℚ E) le_rfl tE d hd htE_sq
  have htrT : T.trace = LinearMap.trace ℚ (V → ℚ) t := by
    rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ V) t,
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rw [htrT, trace_add_of_isCompl hEK t]
  change LinearMap.trace ℚ E tE + LinearMap.trace ℚ K tK = 0
  rw [htrE, htK, map_zero, add_zero]

private lemma ball2_card_eq_37
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (h6 : ∀ v : V, Q.degree v = 6)
    (htri : ∀ a b c : V, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc4 : ∀ a x b y : V, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y)
    (u : V) :
    (insert u (Q.neighborFinset u ∪
      (Q.neighborFinset u).biUnion (fun w => (Q.neighborFinset w).erase u))).card = 37 := by
  let L1 := Q.neighborFinset u
  let L2 := L1.biUnion (fun w => (Q.neighborFinset w).erase u)
  have huL1 : u ∉ L1 := by
    simp [L1]
  have huL2 : u ∉ L2 := by
    simp [L2]
  have hdisj12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [SimpleGraph.mem_neighborFinset] at hz1
    rcases Finset.mem_biUnion.mp hz2 with ⟨w, hw1, hwz⟩
    rw [SimpleGraph.mem_neighborFinset] at hw1
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hwz
    exact htri u w z hw1 hwz.2 hz1.symm
  have hpair : (L1 : Set V).PairwiseDisjoint (fun w => (Q.neighborFinset w).erase u) := by
    intro w1 hw1 w2 hw2 hne
    change Disjoint ((Q.neighborFinset w1).erase u) ((Q.neighborFinset w2).erase u)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw1 hw2
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz1 hz2
    rcases hc4 u w1 z w2 hw1 hz1.2 hz2.2.symm hw2.symm with h | h
    · exact hz1.1 h.symm
    · exact hne h
  have hL1card : L1.card = 6 := by
    simpa [L1, SimpleGraph.card_neighborFinset_eq_degree] using h6 u
  have hL2card : L2.card = 30 := by
    rw [Finset.card_biUnion hpair]
    have hterm : ∀ w ∈ L1, ((Q.neighborFinset w).erase u).card = 5 := by
      intro w hw
      have huw : u ∈ Q.neighborFinset w := by
        rw [SimpleGraph.mem_neighborFinset]
        exact ((SimpleGraph.mem_neighborFinset Q u w).mp hw).symm
      rw [Finset.card_erase_of_mem huw, SimpleGraph.card_neighborFinset_eq_degree, h6 w]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hL1card]
    rfl
  change (insert u (L1 ∪ L2)).card = 37
  rw [Finset.card_insert_of_notMem (by simp [huL1, huL2]),
    Finset.card_union_of_disjoint hdisj12, hL1card, hL2card]

private lemma thirty_seven_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    [Nonempty V]
    (h6 : ∀ v : V, Q.degree v = 6)
    (htri : ∀ a b c : V, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc4 : ∀ a x b y : V, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y) :
    37 ≤ Fintype.card V := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have h37 := ball2_card_eq_37 Q h6 htri hc4 u
  calc
    37 = (insert u (Q.neighborFinset u ∪
        (Q.neighborFinset u).biUnion (fun w => (Q.neighborFinset w).erase u))).card := h37.symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

private lemma adj_sq_add_adj_entry
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (h6 : ∀ v : V, Q.degree v = 6)
    (htri : ∀ a b c : V, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc4 : ∀ a x b y : V, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y)
    (A : Matrix V V ℚ) (hA : ∀ x y, A x y = if Q.Adj x y then 1 else 0)
    (u v : V) :
    (A * A + A) u v =
      (if u = v then (5 : ℚ) else 0) +
      (if v ∈ insert u (Q.neighborFinset u ∪
        (Q.neighborFinset u).biUnion (fun w => (Q.neighborFinset w).erase u))
       then (1 : ℚ) else 0) := by
  have hAA : (A * A) u v = ((Q.neighborFinset u ∩ Q.neighborFinset v).card : ℚ) := by
    rw [Matrix.mul_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      ← Finset.univ_inter (Q.neighborFinset u ∩ Q.neighborFinset v),
      ← Finset.sum_ite_mem Finset.univ (Q.neighborFinset u ∩ Q.neighborFinset v)]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [hA u w, hA w v]
    by_cases h1 : Q.Adj u w <;> by_cases h2 : Q.Adj w v
    · have hmem : w ∈ Q.neighborFinset u ∩ Q.neighborFinset v := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨h1, h2.symm⟩
      simp [h1, h2, hmem]
    · have hmem : w ∉ Q.neighborFinset u ∩ Q.neighborFinset v := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact fun h => h2 h.2.symm
      simp [h1, h2, hmem]
    · have hmem : w ∉ Q.neighborFinset u ∩ Q.neighborFinset v := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact fun h => h1 h.1
      simp [h1, h2, hmem]
    · have hmem : w ∉ Q.neighborFinset u ∩ Q.neighborFinset v := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact fun h => h1 h.1
      simp [h1, h2, hmem]
  rw [Matrix.add_apply, hAA, hA u v]
  by_cases huv : u = v
  · subst huv
    have hinter : Q.neighborFinset u ∩ Q.neighborFinset u = Q.neighborFinset u := Finset.inter_self _
    rw [hinter, SimpleGraph.card_neighborFinset_eq_degree, h6 u]
    simp
    norm_num
  · by_cases hadj : Q.Adj u v
    · have hinter : Q.neighborFinset u ∩ Q.neighborFinset v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
        exact htri u w v hw.1 hw.2.symm hadj.symm
      have hmem : v ∈ insert u (Q.neighborFinset u ∪
          (Q.neighborFinset u).biUnion (fun w => (Q.neighborFinset w).erase u)) := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left
        exact (SimpleGraph.mem_neighborFinset Q u v).mpr hadj
      rw [hinter]
      simp [huv, hadj, hmem]
    · by_cases hL2 : v ∈ (Q.neighborFinset u).biUnion (fun w => (Q.neighborFinset w).erase u)
      · rcases Finset.mem_biUnion.mp hL2 with ⟨w0, hw0u, hw0v⟩
        rw [SimpleGraph.mem_neighborFinset] at hw0u
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw0v
        have hinter : Q.neighborFinset u ∩ Q.neighborFinset v = {w0} := by
          ext w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro ⟨hwu, hwv⟩
            rcases hc4 u w v w0 hwu hwv.symm hw0v.2.symm hw0u.symm with h | h
            · exact (huv h).elim
            · exact h
          · rintro rfl
            exact ⟨hw0u, hw0v.2.symm⟩
        have hmem : v ∈ insert u (Q.neighborFinset u ∪
            (Q.neighborFinset u).biUnion (fun w => (Q.neighborFinset w).erase u)) := by
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_right
          exact hL2
        rw [hinter]
        simp [huv, hadj, hmem]
      · have hinter : Q.neighborFinset u ∩ Q.neighborFinset v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
          apply hL2
          refine Finset.mem_biUnion.mpr ⟨w, (SimpleGraph.mem_neighborFinset Q u w).mpr hw.1, ?_⟩
          rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨Ne.symm huv, hw.2.symm⟩
        have hmem : v ∉ insert u (Q.neighborFinset u ∪
            (Q.neighborFinset u).biUnion (fun w => (Q.neighborFinset w).erase u)) := by
          simp only [Finset.mem_insert, Finset.mem_union, SimpleGraph.mem_neighborFinset]
          rintro (h | h | h)
          · exact huv h.symm
          · exact hadj h
          · exact hL2 h
        rw [hinter]
        simp [huv, hadj, hmem]

private lemma adj_mul_J
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (h6 : ∀ v : V, Q.degree v = 6)
    (A J : Matrix V V ℚ)
    (hA : ∀ x y, A x y = if Q.Adj x y then 1 else 0)
    (hJ : ∀ x y, J x y = 1) :
    A * J = (6 : ℚ) • J ∧ J * A = (6 : ℚ) • J := by
  constructor
  · ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hJ u v, mul_one]
    have hsum : (∑ w : V, A u w * J w v) = ((Q.neighborFinset u).card : ℚ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
        ← Finset.univ_inter (Q.neighborFinset u),
        ← Finset.sum_ite_mem Finset.univ (Q.neighborFinset u)]
      refine Finset.sum_congr rfl ?_
      intro w _
      rw [hA u w, hJ w v, mul_one]
      simp [SimpleGraph.mem_neighborFinset]
    rw [hsum, SimpleGraph.card_neighborFinset_eq_degree, h6 u]
    norm_num
  · ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hJ u v, mul_one]
    have hsum : (∑ w : V, J u w * A w v) = ((Q.neighborFinset v).card : ℚ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
        ← Finset.univ_inter (Q.neighborFinset v),
        ← Finset.sum_ite_mem Finset.univ (Q.neighborFinset v)]
      refine Finset.sum_congr rfl ?_
      intro w _
      rw [hJ u w, hA w v, one_mul]
      simp [SimpleGraph.mem_neighborFinset, Q.adj_comm]
    rw [hsum, SimpleGraph.card_neighborFinset_eq_degree, h6 v]
    norm_num

private lemma ne_thirty_seven
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (h6 : ∀ v : V, Q.degree v = 6)
    (htri : ∀ a b c : V, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc4 : ∀ a x b y : V, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y) :
    Fintype.card V ≠ 37 := by
  intro hcard
  let A : Matrix V V ℚ := Matrix.of (fun x y => if Q.Adj x y then 1 else 0)
  let J : Matrix V V ℚ := Matrix.of (fun _ _ => 1)
  have hA : ∀ x y, A x y = if Q.Adj x y then 1 else 0 := fun _ _ => rfl
  have hJ : ∀ x y, J x y = 1 := fun _ _ => rfl
  have hAA : A * A + A = (5 : ℚ) • (1 : Matrix V V ℚ) + J := by
    ext u v
    have hball : insert u (Q.neighborFinset u ∪
        (Q.neighborFinset u).biUnion (fun w => (Q.neighborFinset w).erase u)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard]
      exact ball2_card_eq_37 Q h6 htri hc4 u
    have hent := adj_sq_add_adj_entry Q h6 htri hc4 A hA u v
    rw [hball] at hent
    rw [hent, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hJ u v]
    by_cases huv : u = v <;> simp [huv]
  have ⟨hAJ, hJA⟩ := adj_mul_J Q h6 A J hA hJ
  have hJJ : J * J = (37 : ℚ) • J := by
    ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hJ u v, mul_one]
    simp only [hJ, mul_one, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  let R : Matrix V V ℚ := 1 - (1 / 37 : ℚ) • J
  let T : Matrix V V ℚ := ((2 : ℚ) • A + 1) * R
  have hJR : J * R = 0 := by
    dsimp [R]
    rw [mul_sub, mul_one, Matrix.mul_smul, hJJ, smul_smul]
    norm_num
  have hRR : R * R = R := by
    conv_lhs => rw [show R = 1 - (1 / 37 : ℚ) • J from rfl]
    rw [sub_mul, one_mul, Matrix.smul_mul, hJR, smul_zero, sub_zero]
  have hAR : A * R = R * A := by
    dsimp [R]
    rw [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, hAJ, hJA]
  have hBR : ((2 : ℚ) • A + 1) * R = R * ((2 : ℚ) • A + 1) := by
    rw [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hAR]
  have hTR : T * R = T := by
    dsimp [T]
    rw [Matrix.mul_assoc, hRR]
  have hRT : R * T = T := by
    dsimp [T]
    rw [← Matrix.mul_assoc, ← hBR, Matrix.mul_assoc, hRR]
  have hBsq : ((2 : ℚ) • A + 1) * ((2 : ℚ) • A + 1) = (21 : ℚ) • (1 : Matrix V V ℚ) + (4 : ℚ) • J := by
    have h1 : ((2 : ℚ) • A + 1) * ((2 : ℚ) • A + 1) = (4 : ℚ) • (A * A + A) + 1 := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_add]
      norm_num
      module
    rw [h1, hAA, smul_add, smul_smul]
    norm_num
    module
  have hTsq : T * T = (21 : ℚ) • R := by
    calc
      T * T = ((2 : ℚ) • A + 1) * (R * ((2 : ℚ) • A + 1)) * R := by
        dsimp [T]
        simp only [Matrix.mul_assoc]
      _ = ((2 : ℚ) • A + 1) * (((2 : ℚ) • A + 1) * R) * R := by rw [← hBR]
      _ = (((2 : ℚ) • A + 1) * ((2 : ℚ) • A + 1)) * (R * R) := by
        simp only [Matrix.mul_assoc]
      _ = ((21 : ℚ) • (1 : Matrix V V ℚ) + (4 : ℚ) • J) * R := by rw [hBsq, hRR]
      _ = (21 : ℚ) • R := by
        rw [add_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul, hJR, smul_zero, add_zero]
  have h21 : ∀ q : ℚ, q ^ 2 ≠ 21 := by
    have hnat : ∀ k : ℕ, k ^ 2 ≠ 21 := by
      intro k hk
      rcases le_or_gt k 4 with h | h <;> nlinarith
    simpa using not_sq_rat_of_nat 21 hnat
  have htr0 : T.trace = 0 :=
    trace_eq_zero_of_sq_eq_nonsquare_smul_idem T R 21 h21 hRR hTR hRT hTsq
  have hTexpand : T = (2 : ℚ) • A + 1 - (13 / 37 : ℚ) • J := by
    dsimp [T, R]
    rw [mul_sub, mul_one, Matrix.mul_smul, add_mul, Matrix.smul_mul, hAJ, one_mul,
      smul_add, smul_smul]
    module
  have htrA : A.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, hA]
  have htr1 : (1 : Matrix V V ℚ).trace = 37 := by
    simp [Matrix.trace, Matrix.diag, hcard]
  have htrJ : J.trace = 37 := by
    simp [Matrix.trace, Matrix.diag, hJ, hcard]
  have htr24 : T.trace = 24 := by
    rw [hTexpand, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      htrA, htr1, htrJ]
    norm_num
  rw [htr24] at htr0
  norm_num at htr0

private lemma ne_thirty_eight
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (h6 : ∀ v : V, Q.degree v = 6)
    (htri : ∀ a b c : V, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc4 : ∀ a x b y : V, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y) :
    Fintype.card V ≠ 38 := by
  intro hcard
  let B : V → Finset V := fun u =>
    insert u (Q.neighborFinset u ∪
      (Q.neighborFinset u).biUnion (fun w => (Q.neighborFinset w).erase u))
  have hBsymm : ∀ u v : V, v ∈ B u ↔ u ∈ B v := by
    intro u v
    have hiff : ∀ x y : V, y ∈ B x ↔ y = x ∨ Q.Adj x y ∨ ∃ w : V, Q.Adj x w ∧ Q.Adj w y := by
      intro x y
      simp only [B, Finset.mem_insert, Finset.mem_union, SimpleGraph.mem_neighborFinset,
        Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro (rfl | h | ⟨w, hw1, hne, hw2⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨w, hw1, hw2⟩)
      · rintro (rfl | h | ⟨w, hw1, hw2⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr (Or.inr ⟨w, hw1, hyx, hw2⟩)
    rw [hiff u v, hiff v u]
    constructor
    · rintro (h | h | ⟨w, hw1, hw2⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr ⟨w, hw2.symm, hw1.symm⟩)
    · rintro (h | h | ⟨w, hw1, hw2⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr ⟨w, hw2.symm, hw1.symm⟩)
  have hex : ∀ u : V, ∃ z : V, (B u)ᶜ = {z} := by
    intro u
    apply Finset.card_eq_one.mp
    rw [Finset.card_compl, hcard, ball2_card_eq_37 Q h6 htri hc4 u]
  let σ : V → V := fun u => Classical.choose (hex u)
  have hσ_eq : ∀ u : V, (B u)ᶜ = {σ u} := fun u => Classical.choose_spec (hex u)
  have hσ_iff : ∀ u v : V, v ∉ B u ↔ v = σ u := by
    intro u v
    rw [← Finset.mem_compl, hσ_eq u, Finset.mem_singleton]
  have hσ_inv : ∀ u : V, σ (σ u) = u := by
    intro u
    have h1 : σ u ∉ B u := (hσ_iff u (σ u)).mpr rfl
    have h2 : u ∉ B (σ u) := fun h => h1 ((hBsymm u (σ u)).mpr h)
    exact ((hσ_iff (σ u) u).mp h2).symm
  have hσ_ne : ∀ u : V, σ u ≠ u := by
    intro u heq
    have h1 : σ u ∉ B u := (hσ_iff u (σ u)).mpr rfl
    rw [heq] at h1
    exact h1 (Finset.mem_insert_self u _)
  have hσ_nadj : ∀ u : V, ¬ Q.Adj u (σ u) := by
    intro u hadj
    have h1 : σ u ∉ B u := (hσ_iff u (σ u)).mpr rfl
    apply h1
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    exact (SimpleGraph.mem_neighborFinset Q u (σ u)).mpr hadj
  let A : Matrix V V ℚ := Matrix.of (fun x y => if Q.Adj x y then 1 else 0)
  let J : Matrix V V ℚ := Matrix.of (fun _ _ => 1)
  let P : Matrix V V ℚ := Matrix.of (fun x y => if y = σ x then 1 else 0)
  have hA : ∀ x y, A x y = if Q.Adj x y then 1 else 0 := fun _ _ => rfl
  have hJ : ∀ x y, J x y = 1 := fun _ _ => rfl
  have hP : ∀ x y, P x y = if y = σ x then 1 else 0 := fun _ _ => rfl
  have hAA : A * A + A + P = (5 : ℚ) • (1 : Matrix V V ℚ) + J := by
    ext u v
    have hent : (A * A + A) u v = (if u = v then (5 : ℚ) else 0) + (if v ∈ B u then 1 else 0) :=
      adj_sq_add_adj_entry Q h6 htri hc4 A hA u v
    rw [Matrix.add_apply, hent, hP u v, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, hJ u v]
    by_cases hmem : v ∈ B u
    · have hne : v ≠ σ u := fun h => ((hσ_iff u v).mpr h) hmem
      rw [if_pos hmem, if_neg hne]
      by_cases huv : u = v <;> simp [huv]
    · have heq : v = σ u := (hσ_iff u v).mp hmem
      rw [if_neg hmem, if_pos heq]
      by_cases huv : u = v <;> simp [huv]
  have ⟨hAJ, hJA⟩ := adj_mul_J Q h6 A J hA hJ
  have hJJ : J * J = (38 : ℚ) • J := by
    ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hJ u v, mul_one]
    simp only [hJ, mul_one, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  have hPP : P * P = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [hP]
    rw [Finset.sum_eq_single (σ u)]
    · simp only [↓reduceIte, one_mul, hσ_inv u]
      by_cases h : u = v
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro w _ hw
      simp [hw]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hPJ : P * J = J := by
    ext u v
    rw [Matrix.mul_apply, hJ u v]
    simp only [hP, hJ, mul_one]
    rw [Finset.sum_eq_single (σ u)]
    · simp
    · intro w _ hw
      simp [hw]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hJP : J * P = J := by
    ext u v
    rw [Matrix.mul_apply, hJ u v]
    simp only [hP, hJ, one_mul]
    rw [Finset.sum_eq_single (σ v)]
    · simp [hσ_inv v]
    · intro w _ hw
      have hne : v ≠ σ w := by
        intro heq
        apply hw
        rw [heq, hσ_inv w]
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hPexpr : P = (5 : ℚ) • (1 : Matrix V V ℚ) + J - A * A - A := by
    have h := congrArg (fun M => M - A * A - A) hAA
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  have hAP : A * P = P * A := by
    rw [hPexpr]
    simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, hAJ, hJA, Matrix.mul_assoc]
  let R : Matrix V V ℚ := (1 / 2 : ℚ) • ((1 : Matrix V V ℚ) + P) - (1 / 38 : ℚ) • J
  let T : Matrix V V ℚ := ((2 : ℚ) • A + 1) * R
  have hPR : P * R = R := by
    dsimp [R]
    rw [mul_sub, Matrix.mul_smul, mul_add, mul_one, hPP, Matrix.mul_smul, hPJ, add_comm P 1]
  have hJR : J * R = 0 := by
    dsimp [R]
    rw [mul_sub, Matrix.mul_smul, mul_add, mul_one, hJP, Matrix.mul_smul, hJJ, smul_smul]
    module
  have hRR : R * R = R := by
    conv_lhs => rw [show R = (1 / 2 : ℚ) • ((1 : Matrix V V ℚ) + P) - (1 / 38 : ℚ) • J from rfl]
    rw [sub_mul, Matrix.smul_mul, add_mul, one_mul, hPR, Matrix.smul_mul, hJR, smul_zero, sub_zero]
    module
  have hAR : A * R = R * A := by
    dsimp [R]
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, one_mul,
      hAP, Matrix.mul_smul, Matrix.smul_mul, hAJ, hJA]
  have hBR : ((2 : ℚ) • A + 1) * R = R * ((2 : ℚ) • A + 1) := by
    rw [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hAR]
  have hTR : T * R = T := by
    dsimp [T]
    rw [Matrix.mul_assoc, hRR]
  have hRT : R * T = T := by
    dsimp [T]
    rw [← Matrix.mul_assoc, ← hBR, Matrix.mul_assoc, hRR]
  have hBsq : ((2 : ℚ) • A + 1) * ((2 : ℚ) • A + 1) =
      (21 : ℚ) • (1 : Matrix V V ℚ) + (4 : ℚ) • J - (4 : ℚ) • P := by
    have h1 : ((2 : ℚ) • A + 1) * ((2 : ℚ) • A + 1) = (4 : ℚ) • (A * A + A) + 1 := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_add]
      norm_num
      module
    have h2 : A * A + A = (5 : ℚ) • (1 : Matrix V V ℚ) + J - P := by
      exact eq_sub_of_add_eq hAA
    rw [h1, h2, smul_sub, smul_add, smul_smul]
    norm_num
    module
  have hTsq : T * T = (17 : ℚ) • R := by
    calc
      T * T = ((2 : ℚ) • A + 1) * (R * ((2 : ℚ) • A + 1)) * R := by
        dsimp [T]
        simp only [Matrix.mul_assoc]
      _ = ((2 : ℚ) • A + 1) * (((2 : ℚ) • A + 1) * R) * R := by rw [← hBR]
      _ = (((2 : ℚ) • A + 1) * ((2 : ℚ) • A + 1)) * (R * R) := by
        simp only [Matrix.mul_assoc]
      _ = ((21 : ℚ) • (1 : Matrix V V ℚ) + (4 : ℚ) • J - (4 : ℚ) • P) * R := by rw [hBsq, hRR]
      _ = (17 : ℚ) • R := by
        rw [sub_mul, add_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul, hJR, smul_zero,
          add_zero, Matrix.smul_mul, hPR]
        module
  have h17 : ∀ q : ℚ, q ^ 2 ≠ 17 := by
    have hnat : ∀ k : ℕ, k ^ 2 ≠ 17 := by
      intro k hk
      rcases le_or_gt k 4 with h | h <;> nlinarith
    simpa using not_sq_rat_of_nat 17 hnat
  have htr0 : T.trace = 0 :=
    trace_eq_zero_of_sq_eq_nonsquare_smul_idem T R 17 h17 hRR hTR hRT hTsq
  have hTexpand :
      T = A + A * P + (1 / 2 : ℚ) • (1 : Matrix V V ℚ) + (1 / 2 : ℚ) • P - (13 / 38 : ℚ) • J := by
    dsimp [T, R]
    rw [mul_sub, Matrix.mul_smul, mul_add, add_mul, Matrix.smul_mul, mul_one, one_mul,
      add_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul, add_mul,
      Matrix.smul_mul, hAJ, one_mul]
    module
  have htrA : A.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, hA]
  have htrP : P.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, hP, Ne.symm (hσ_ne _)]
  have htrAP : (A * P).trace = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero ?_
    intro u _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [hA, hP]
    rw [Finset.sum_eq_single (σ u)]
    · simp [hσ_nadj u]
    · intro w _ hw
      have hne : u ≠ σ w := by
        intro heq
        apply hw
        rw [heq, hσ_inv w]
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have htr1 : (1 : Matrix V V ℚ).trace = 38 := by
    simp [Matrix.trace, Matrix.diag, hcard]
  have htrJ : J.trace = 38 := by
    simp [Matrix.trace, Matrix.diag, hJ, hcard]
  have htr6 : T.trace = 6 := by
    rw [hTexpand, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      htrA, htrAP, htr1, htrP, htrJ]
    norm_num
  rw [htr6] at htr0
  norm_num at htr0

theorem thirty_nine_of_six_regular_girth_five
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    [Nonempty V]
    (h6 : ∀ v : V, Q.degree v = 6)
    (htri : ∀ a b c : V, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc4 : ∀ a x b y : V, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y) :
    39 ≤ Fintype.card V := by
  have h37 : 37 ≤ Fintype.card V := thirty_seven_le Q h6 htri hc4
  have hne37 : Fintype.card V ≠ 37 := ne_thirty_seven Q h6 htri hc4
  have hne38 : Fintype.card V ≠ 38 := ne_thirty_eight Q h6 htri hc4
  omega

end W2RationalTraceMoore

namespace W2CycleLiftH1

open SimpleGraph Finset

private theorem cycle_copy_of_fin_adj
    {W : Type*} {H : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → W) (hf_inj : Function.Injective f)
    (hf_step : ∀ i : Fin n,
      H.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    SimpleGraph.cycleGraph n ⊑ H := by
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rw [cycleGraph_adj'] at hab
  have hsub1 : ∀ x y : Fin n, (x - y).val = 1 → (y.val + 1) % n = x.val := by
    intro x y h
    rcases le_or_gt y x with hle | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hle
      have h2 : y.val ≤ x.val := hle
      have hx := x.isLt
      rw [show y.val + 1 = x.val by omega, Nat.mod_eq_of_lt hx]
    · have h1 := Fin.coe_sub_iff_lt.mpr hgt
      have h2 : x.val < y.val := hgt
      have hy := y.isLt
      have hx0 : x.val = 0 := by omega
      have hy1 : y.val + 1 = n := by omega
      rw [hy1, Nat.mod_self, hx0]
  rcases hab with h | h
  · have hmod := hsub1 a b h
    have hadj := hf_step b
    rw [show (⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a from Fin.ext hmod] at hadj
    exact hadj.symm
  · have hmod := hsub1 b a h
    have hadj := hf_step a
    rw [show (⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b from Fin.ext hmod] at hadj
    exact hadj

private theorem cycle_copy_of_chain
    {W : Type*} {H : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (L : List W) (hne : L ≠ []) (hlen : L.length = n) (hnd : L.Nodup)
    (hchain : L.IsChain H.Adj)
    (hwrap : H.Adj (L.getLast hne) (L.head hne)) :
    SimpleGraph.cycleGraph n ⊑ H := by
  let f : Fin n → W := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hval := congrArg Fin.val
      (hinj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext hval
  have hf_step : ∀ i : Fin n,
      H.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [f, hmod]
      exact hchain.getElem i.val (by omega)
    · have hilast : i.val = n - 1 := by omega
      have hmod : (i.val + 1) % n = 0 := by
        rw [show i.val + 1 = n by omega, Nat.mod_self]
      have h1 : f i = L.getLast hne := by
        rw [List.getLast_eq_getElem]
        simp only [f]
        congr 1
        omega
      have h2 : f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = L.head hne := by
        rw [List.head_eq_getElem_zero]
        simp only [f, hmod]
      rw [h1, h2]
      exact hwrap
  exact cycle_copy_of_fin_adj hn f hf_inj hf_step

private theorem cycle_copy_of_isCycle
    {W : Type*} {G : SimpleGraph W} {v : W} (w : G.Walk v v) (hw : w.IsCycle) :
    SimpleGraph.cycleGraph w.length ⊑ G := by
  have hn : 3 ≤ w.length := hw.three_le_length
  let n : ℕ := w.length
  let f : Fin n → W := fun i => w.getVert i.val
  have hsup_len : w.support.length = n + 1 := Walk.length_support w
  have htail : w.support.tail.Nodup := hw.support_nodup
  have htail_len : w.support.tail.length = n := by simp [hsup_len]
  have htail_get : ∀ k (hk : k < n), w.support.tail[k]'(by omega) = w.getVert (k + 1) := by
    intro k hk
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem w (by omega)]
  have hlast : w.getVert n = w.getVert 0 := by
    rw [Walk.getVert_zero, Walk.getVert_length]
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · exfalso
      have hget : w.support.tail[j.val - 1]'(by omega) = w.support.tail[n - 1]'(by omega) := by
        rw [htail_get (j.val - 1) (by omega), htail_get (n - 1) (by omega),
          show j.val - 1 + 1 = j.val by omega, show n - 1 + 1 = n by omega, hlast]
        exact hij.symm.trans (congrArg w.getVert hi0)
      have hfin := (List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨j.val - 1, by omega⟩) (a₂ := ⟨n - 1, by omega⟩) hget
      have := congrArg Fin.val hfin
      dsimp at this
      omega
    · exfalso
      have hget : w.support.tail[i.val - 1]'(by omega) = w.support.tail[n - 1]'(by omega) := by
        rw [htail_get (i.val - 1) (by omega), htail_get (n - 1) (by omega),
          show i.val - 1 + 1 = i.val by omega, show n - 1 + 1 = n by omega, hlast]
        exact hij.trans (congrArg w.getVert hj0)
      have hfin := (List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨n - 1, by omega⟩) hget
      have := congrArg Fin.val hfin
      dsimp at this
      omega
    · have hget : w.support.tail[i.val - 1]'(by omega) = w.support.tail[j.val - 1]'(by omega) := by
        rw [htail_get (i.val - 1) (by omega), htail_get (j.val - 1) (by omega),
          show i.val - 1 + 1 = i.val by omega, show j.val - 1 + 1 = j.val by omega]
        exact hij
      have hfin := (List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨j.val - 1, by omega⟩) hget
      have := congrArg Fin.val hfin
      dsimp at this
      omega
  have hf_step : ∀ i : Fin n,
      G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    dsimp only [f]
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
      exact w.adj_getVert_succ (by omega)
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self, ← hlast]
      simpa [heq] using w.adj_getVert_succ (i := i.val) (by omega)
  exact cycle_copy_of_fin_adj hn f hf_inj hf_step

private theorem no_cycleGraph4_of_hc4
    {W : Type*} {H : SimpleGraph W}
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) :
    ¬ SimpleGraph.cycleGraph 4 ⊑ H := by
  rintro ⟨f⟩
  have e01 : H.Adj (f 0) (f 1) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e12 : H.Adj (f 1) (f 2) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e23 : H.Adj (f 2) (f 3) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e30 : H.Adj (f 3) (f 0) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  rcases hc4 _ _ _ _ e01 e12 e23 e30 with h | h
  · exact absurd (f.injective h) (by decide)
  · exact absurd (f.injective h) (by decide)

private theorem uniq_tri_of_degT_eq_two
    {W : Type*} [Fintype W] [DecidableEq W]
    {H T : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hdeg : ∀ v : W, T.degree v = 2) (v : W) :
    ∃ a b : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b ∧
      ∀ c d : W, H.Adj v c → H.Adj v d → H.Adj c d → (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hcard : (T.neighborFinset v).card = 2 := by rw [card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, hab_ne, hNeq⟩ := Finset.card_eq_two.mp hcard
  have haT : T.Adj v a := (T.mem_neighborFinset v a).1 (by rw [hNeq]; simp)
  have hbT : T.Adj v b := (T.mem_neighborFinset v b).1 (by rw [hNeq]; simp)
  obtain ⟨hva, w, hvw, hwa⟩ := (hT v a).1 haT
  obtain ⟨hvb, _⟩ := (hT v b).1 hbT
  have hwT : w ∈ T.neighborFinset v :=
    (T.mem_neighborFinset v w).2 ((hT v w).2 ⟨hvw, a, hva, hwa.symm⟩)
  rw [hNeq, mem_insert, mem_singleton] at hwT
  have hwb : w = b := by
    rcases hwT with rfl | rfl
    · exact (H.loopless.irrefl _ hwa).elim
    · rfl
  have hab : H.Adj a b := hwb ▸ hwa.symm
  refine ⟨a, b, hva, hvb, hab, fun c d hvc hvd hcd => ?_⟩
  have hcT : c ∈ T.neighborFinset v :=
    (T.mem_neighborFinset v c).2 ((hT v c).2 ⟨hvc, d, hvd, hcd.symm⟩)
  have hdT : d ∈ T.neighborFinset v :=
    (T.mem_neighborFinset v d).2 ((hT v d).2 ⟨hvd, c, hvc, hcd⟩)
  rw [hNeq, mem_insert, mem_singleton] at hcT hdT
  have hcd_ne : c ≠ d := H.ne_of_adj hcd
  rcases hcT with rfl | rfl <;> rcases hdT with rfl | rfl
  · exact (hcd_ne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hcd_ne rfl).elim

/-- Any cycle of `r ≥ 3` pairwise-disjoint triangles in `H` with `s` switching triangles
(where entry and exit vertices differ) lifts to a simple cycle of EVERY length `L` in the
closed interval `[r + s, r + 2 * s]`. -/
theorem cycle_lift_interval
    {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) {r : ℕ} (hr : 3 ≤ r)
    (a b c : Fin r → W)
    (hab : ∀ i : Fin r, H.Adj (a i) (b i))
    (hbc : ∀ i : Fin r, H.Adj (b i) (c i))
    (hca : ∀ i : Fin r, H.Adj (c i) (a i))
    (hdisj : ∀ i j : Fin r, i ≠ j →
      ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} = ∅)
    (x y : Fin r → W)
    (hx : ∀ i : Fin r, x i ∈ ({a i, b i, c i} : Finset W))
    (hy : ∀ i : Fin r, y i ∈ ({a i, b i, c i} : Finset W))
    (hnext : ∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (L : ℕ)
    (hL_lo : r + (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card ≤ L)
    (hL_hi : L ≤ r + 2 * (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card) :
    SimpleGraph.cycleGraph L ⊑ H := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => x i ≠ y i)
  change r + S.card ≤ L at hL_lo
  change L ≤ r + 2 * S.card at hL_hi
  have hdiff_le : L - (r + S.card) ≤ S.card := by omega
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hdiff_le
  have hxy_adj : ∀ i : Fin r, x i ≠ y i → H.Adj (x i) (y i) := by
    intro i hne
    have hxi := hx i
    have hyi := hy i
    simp only [mem_insert, mem_singleton] at hxi hyi
    rcases hxi with hx1 | hx2 | hx3 <;> rcases hyi with hy1 | hy2 | hy3
    · exact (hne (hx1.trans hy1.symm)).elim
    · exact hx1.symm ▸ hy2.symm ▸ hab i
    · exact hx1.symm ▸ hy3.symm ▸ (hca i).symm
    · exact hx2.symm ▸ hy1.symm ▸ (hab i).symm
    · exact (hne (hx2.trans hy2.symm)).elim
    · exact hx2.symm ▸ hy3.symm ▸ hbc i
    · exact hx3.symm ▸ hy1.symm ▸ hca i
    · exact hx3.symm ▸ hy2.symm ▸ (hbc i).symm
    · exact (hne (hx3.trans hy3.symm)).elim
  have hex_z : ∀ i : Fin r, ∃ w : W, x i ≠ y i →
      w ∈ ({a i, b i, c i} : Finset W) ∧ w ≠ x i ∧ w ≠ y i ∧ H.Adj (x i) w ∧ H.Adj w (y i) := by
    intro i
    by_cases hne : x i = y i
    · exact ⟨a i, fun h => (h hne).elim⟩
    · have hxi := hx i
      have hyi := hy i
      simp only [mem_insert, mem_singleton] at hxi hyi
      rcases hxi with hx1 | hx2 | hx3 <;> rcases hyi with hy1 | hy2 | hy3
      · exact (hne (hx1.trans hy1.symm)).elim
      · refine ⟨c i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx1]; exact H.ne_of_adj (hca i)
        · rw [hy2]; exact (H.ne_of_adj (hbc i)).symm
        · rw [hx1]; exact (hca i).symm
        · rw [hy2]; exact (hbc i).symm
      · refine ⟨b i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx1]; exact (H.ne_of_adj (hab i)).symm
        · rw [hy3]; exact H.ne_of_adj (hbc i)
        · rw [hx1]; exact hab i
        · rw [hy3]; exact hbc i
      · refine ⟨c i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx2]; exact (H.ne_of_adj (hbc i)).symm
        · rw [hy1]; exact H.ne_of_adj (hca i)
        · rw [hx2]; exact hbc i
        · rw [hy1]; exact hca i
      · exact (hne (hx2.trans hy2.symm)).elim
      · refine ⟨a i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx2]; exact H.ne_of_adj (hab i)
        · rw [hy3]; exact (H.ne_of_adj (hca i)).symm
        · rw [hx2]; exact (hab i).symm
        · rw [hy3]; exact (hca i).symm
      · refine ⟨b i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx3]; exact H.ne_of_adj (hbc i)
        · rw [hy1]; exact (H.ne_of_adj (hab i)).symm
        · rw [hx3]; exact (hbc i).symm
        · rw [hy1]; exact (hab i).symm
      · refine ⟨a i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx3]; exact (H.ne_of_adj (hca i)).symm
        · rw [hy2]; exact H.ne_of_adj (hab i)
        · rw [hx3]; exact hca i
        · rw [hy2]; exact hab i
      · exact (hne (hx3.trans hy3.symm)).elim
  choose z hz using hex_z
  let seg : Fin r → List W := fun i =>
    if x i = y i then [x i]
    else if i ∈ S' then [x i, z i, y i]
    else [x i, y i]
  have hseg_ne : ∀ i : Fin r, seg i ≠ [] := by
    intro i; dsimp only [seg]; split_ifs <;> simp
  have hseg_head : ∀ i : Fin r, (seg i).head (hseg_ne i) = x i := by
    intro i; dsimp only [seg]; split_ifs <;> rfl
  have hseg_last : ∀ i : Fin r, (seg i).getLast (hseg_ne i) = y i := by
    intro i
    dsimp only [seg]
    split_ifs with h1 h2
    · simpa using h1
    · rfl
    · rfl
  have hseg_nd : ∀ i : Fin r, (seg i).Nodup := by
    intro i
    dsimp only [seg]
    split_ifs with h1 h2
    · exact List.nodup_singleton (x i)
    · obtain ⟨_, hzx, hzy, _, _⟩ := hz i h1
      simp [hzx.symm, h1, hzy]
    · simp [h1]
  have hseg_chain : ∀ i : Fin r, (seg i).IsChain H.Adj := by
    intro i
    dsimp only [seg]
    split_ifs with h1 h2
    · exact List.isChain_singleton (x i)
    · obtain ⟨_, _, _, hxz, hzy⟩ := hz i h1
      exact List.IsChain.cons_cons hxz (List.IsChain.cons_cons hzy (List.isChain_singleton (y i)))
    · exact List.IsChain.cons_cons (hxy_adj i h1) (List.isChain_singleton (y i))
  have hseg_mem : ∀ i : Fin r, ∀ w ∈ seg i, w ∈ ({a i, b i, c i} : Finset W) := by
    intro i w hw
    dsimp only [seg] at hw
    split_ifs at hw with h1 h2
    · simp only [List.mem_singleton] at hw
      exact hw ▸ hx i
    · obtain ⟨hzm, _, _, _, _⟩ := hz i h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx i
      · exact hzm
      · exact hy i
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hx i
      · exact hy i
  have hseg_len : ∀ i : Fin r,
      (seg i).length = 1 + (if i ∈ S then 1 else 0) + (if i ∈ S' then 1 else 0) := by
    intro i
    dsimp only [seg]
    by_cases h1 : x i = y i
    · have hiS : i ∉ S := by simp [S, h1]
      have hiS' : i ∉ S' := fun h => hiS (hS'_sub h)
      simp [h1, hiS, hiS']
    · have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ i, h1⟩
      by_cases h2 : i ∈ S'
      · simp [h1, h2, hiS]
      · simp [h1, h2, hiS]
  let Llist : List W := (List.finRange r).flatMap seg
  have hLlist_len : Llist.length = L := by
    have hflat : Llist.length = ((List.finRange r).map (fun i => (seg i).length)).sum := by
      simp [Llist, List.length_flatMap]
    rw [hflat, ← Fin.sum_univ_def]
    have hsum : ∑ i : Fin r, (seg i).length =
        ∑ i : Fin r, (1 + (if i ∈ S then 1 else 0) + (if i ∈ S' then 1 else 0)) :=
      Finset.sum_congr rfl (fun i _ => hseg_len i)
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Finset.sum_boole, Finset.sum_boole]
    have hfiltS : (Finset.univ.filter fun i : Fin r => i ∈ S) = S := by
      ext i; simp
    have hfiltS' : (Finset.univ.filter fun i : Fin r => i ∈ S') = S' := by
      ext i; simp
    rw [hfiltS, hfiltS']
    simp only [Nat.cast_id]
    omega
  have hLlist_nd : Llist.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => hseg_nd i, ?_⟩
    apply List.Pairwise.imp_of_mem _ (List.nodup_finRange r)
    intro i j _ _ hij w hwi hwj
    have hmem : w ∈ ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} :=
      mem_inter.mpr ⟨hseg_mem i w hwi, hseg_mem j w hwj⟩
    rw [hdisj i j hij] at hmem
    exact Finset.notMem_empty w hmem
  have hpref : ∀ n : ℕ, (hn : n ≤ r) → (hpos : 0 < n) →
      let P := ((List.finRange r).take n).flatMap seg
      ∃ hne : P ≠ [], P.head hne = x ⟨0, by omega⟩ ∧
        P.IsChain H.Adj ∧ P.getLast hne = y ⟨n - 1, by omega⟩ := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        have htake : (List.finRange r).take 1 = [⟨0, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        dsimp only
        rw [htake, List.flatMap_singleton]
        exact ⟨hseg_ne _, hseg_head _, hseg_chain _, hseg_last _⟩
      · obtain ⟨hne_m, hhead_m, hchain_m, hlast_m⟩ := ih (by omega) (by omega)
        have htake : (List.finRange r).take (m + 1) =
            (List.finRange r).take m ++ [⟨m, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        dsimp only
        rw [htake, List.flatMap_append, List.flatMap_singleton]
        set Pm := ((List.finRange r).take m).flatMap seg
        set sm := seg ⟨m, by omega⟩
        have hne_app : Pm ++ sm ≠ [] := List.append_ne_nil_of_left_ne_nil hne_m _
        refine ⟨hne_app, ?_, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hne_m]
          exact hhead_m
        · rw [List.isChain_append]
          refine ⟨hchain_m, hseg_chain _, ?_⟩
          intro u hu v hv
          have hu_eq : u = Pm.getLast hne_m := by
            rw [List.getLast?_eq_some_getLast hne_m] at hu
            exact Option.some.inj hu.symm
          have hv_eq : v = sm.head (hseg_ne _) := by
            rw [List.head?_eq_some_head (hseg_ne _)] at hv
            exact Option.some.inj hv.symm
          rw [hu_eq, hv_eq, hlast_m, hseg_head]
          have hstep := hnext ⟨m - 1, by omega⟩
          have hmod : (m - 1 + 1) % r = m := by
            rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
          simpa [hmod] using hstep
        · rw [List.getLast_append_of_ne_nil _ (hseg_ne _)]
          simpa using hseg_last ⟨m, by omega⟩
  obtain ⟨hL_ne, hL_head, hL_chain, hL_last⟩ := hpref r (le_refl r) (by omega)
  have htake_all : (List.finRange r).take r = List.finRange r := by
    rw [List.take_of_length_le (by simp)]
  simp only [htake_all] at hL_ne hL_head hL_chain hL_last
  have hwrap : H.Adj (Llist.getLast hL_ne) (Llist.head hL_ne) := by
    rw [hL_last, hL_head]
    have hstep := hnext ⟨r - 1, by omega⟩
    have hmod : (r - 1 + 1) % r = 0 := by
      rw [show r - 1 + 1 = r by omega, Nat.mod_self]
    simpa [hmod] using hstep
  exact cycle_copy_of_chain (by omega) Llist hL_ne hLlist_len hLlist_nd hL_chain hwrap

/-- For a 5-cycle of pairwise-disjoint triangles in a `C₅, C₈`-free graph, the number `s` of
switching triangles satisfies `s ∈ {1, 4, 5}`. -/
theorem c5_quotient_switch_allowed
    {W : Type*} [DecidableEq W]
    (H : SimpleGraph W)
    (a b c : Fin 5 → W)
    (hab : ∀ i : Fin 5, H.Adj (a i) (b i))
    (hbc : ∀ i : Fin 5, H.Adj (b i) (c i))
    (hca : ∀ i : Fin 5, H.Adj (c i) (a i))
    (hdisj : ∀ i j : Fin 5, i ≠ j →
      ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} = ∅)
    (x y : Fin 5 → W)
    (hx : ∀ i : Fin 5, x i ∈ ({a i, b i, c i} : Finset W))
    (hy : ∀ i : Fin 5, y i ∈ ({a i, b i, c i} : Finset W))
    (hnext : ∀ i : Fin 5, H.Adj (y i) (x ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H) :
    let s := (Finset.univ.filter (fun i : Fin 5 => x i ≠ y i)).card
    s = 1 ∨ s = 4 ∨ s = 5 := by
  intro s
  have hs_le : s ≤ 5 := by
    calc s ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
      _ = 5 := by simp
  have hlift := fun L h1 h2 =>
    cycle_lift_interval H (by decide) a b c hab hbc hca hdisj x y hx hy hnext L h1 h2
  by_contra hnot
  have hcases : s = 0 ∨ s = 2 ∨ s = 3 := by omega
  rcases hcases with h0 | h2 | h3
  · exact hno5 (hlift 5 (by omega) (by omega))
  · exact hno8 (hlift 8 (by omega) (by omega))
  · exact hno8 (hlift 8 (by omega) (by omega))

/-- For a 6-cycle of pairwise-disjoint triangles in a `C₈, C₁₆`-free graph, the number `s` of
switching triangles satisfies `s ∈ {0, 3, 4}`. -/
theorem c6_quotient_switch_allowed
    {W : Type*} [DecidableEq W]
    (H : SimpleGraph W)
    (a b c : Fin 6 → W)
    (hab : ∀ i : Fin 6, H.Adj (a i) (b i))
    (hbc : ∀ i : Fin 6, H.Adj (b i) (c i))
    (hca : ∀ i : Fin 6, H.Adj (c i) (a i))
    (hdisj : ∀ i j : Fin 6, i ≠ j →
      ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} = ∅)
    (x y : Fin 6 → W)
    (hx : ∀ i : Fin 6, x i ∈ ({a i, b i, c i} : Finset W))
    (hy : ∀ i : Fin 6, y i ∈ ({a i, b i, c i} : Finset W))
    (hnext : ∀ i : Fin 6, H.Adj (y i) (x ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩))
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (hno16 : ¬ SimpleGraph.cycleGraph 16 ⊑ H) :
    let s := (Finset.univ.filter (fun i : Fin 6 => x i ≠ y i)).card
    s = 0 ∨ s = 3 ∨ s = 4 := by
  intro s
  have hs_le : s ≤ 6 := by
    calc s ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_filter_le _ _
      _ = 6 := by simp
  have hlift := fun L h1 h2 =>
    cycle_lift_interval H (by decide) a b c hab hbc hca hdisj x y hx hy hnext L h1 h2
  by_contra hnot
  have hcases : s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 := by omega
  rcases hcases with h1 | h2 | h5 | h6
  · exact hno8 (hlift 8 (by omega) (by omega))
  · exact hno8 (hlift 8 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))

/-- For a 7-cycle of pairwise-disjoint triangles in a `C₈, C₁₆`-free graph, the number `s` of
switching triangles satisfies `s ∈ {0, 2, 3, 4}`. -/
theorem c7_quotient_switch_allowed
    {W : Type*} [DecidableEq W]
    (H : SimpleGraph W)
    (a b c : Fin 7 → W)
    (hab : ∀ i : Fin 7, H.Adj (a i) (b i))
    (hbc : ∀ i : Fin 7, H.Adj (b i) (c i))
    (hca : ∀ i : Fin 7, H.Adj (c i) (a i))
    (hdisj : ∀ i j : Fin 7, i ≠ j →
      ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} = ∅)
    (x y : Fin 7 → W)
    (hx : ∀ i : Fin 7, x i ∈ ({a i, b i, c i} : Finset W))
    (hy : ∀ i : Fin 7, y i ∈ ({a i, b i, c i} : Finset W))
    (hnext : ∀ i : Fin 7, H.Adj (y i) (x ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩))
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (hno16 : ¬ SimpleGraph.cycleGraph 16 ⊑ H) :
    let s := (Finset.univ.filter (fun i : Fin 7 => x i ≠ y i)).card
    s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by
  intro s
  have hs_le : s ≤ 7 := by
    calc s ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_filter_le _ _
      _ = 7 := by simp
  have hlift := fun L h1 h2 =>
    cycle_lift_interval H (by decide) a b c hab hbc hca hdisj x y hx hy hnext L h1 h2
  by_contra hnot
  have hcases : s = 1 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hcases with h1 | h5 | h6 | h7
  · exact hno8 (hlift 8 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))

/-- For an 8-cycle of pairwise-disjoint triangles in a `C₈, C₁₆`-free graph, the number `s` of
switching triangles satisfies `s ∈ {1, 2, 3}`. -/
theorem c8_quotient_switch_allowed
    {W : Type*} [DecidableEq W]
    (H : SimpleGraph W)
    (a b c : Fin 8 → W)
    (hab : ∀ i : Fin 8, H.Adj (a i) (b i))
    (hbc : ∀ i : Fin 8, H.Adj (b i) (c i))
    (hca : ∀ i : Fin 8, H.Adj (c i) (a i))
    (hdisj : ∀ i j : Fin 8, i ≠ j →
      ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} = ∅)
    (x y : Fin 8 → W)
    (hx : ∀ i : Fin 8, x i ∈ ({a i, b i, c i} : Finset W))
    (hy : ∀ i : Fin 8, y i ∈ ({a i, b i, c i} : Finset W))
    (hnext : ∀ i : Fin 8, H.Adj (y i) (x ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩))
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (hno16 : ¬ SimpleGraph.cycleGraph 16 ⊑ H) :
    let s := (Finset.univ.filter (fun i : Fin 8 => x i ≠ y i)).card
    s = 1 ∨ s = 2 ∨ s = 3 := by
  intro s
  have hs_le : s ≤ 8 := by
    calc s ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_filter_le _ _
      _ = 8 := by simp
  have hlift := fun L h1 h2 =>
    cycle_lift_interval H (by decide) a b c hab hbc hca hdisj x y hx hy hnext L h1 h2
  by_contra hnot
  have hcases : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases hcases with h0 | h4 | h5 | h6 | h7 | h8
  · exact hno8 (hlift 8 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))
  · exact hno16 (hlift 16 (by omega) (by omega))

/-- Every simple cycle in the non-triangle edge subgraph `U` of a `C₄, C₅, C_{2^k}`-free
graph (`k ≥ 3`) has length at least 6 and not equal to any power of 2. -/
theorem u_cycle_length_bounds
    {W : Type*}
    (H U : SimpleGraph W)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hU : ∀ u v : W, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w : W, H.Adj u w ∧ H.Adj w v)
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    (hnopow : ∀ k : ℕ, 3 ≤ k → ¬ SimpleGraph.cycleGraph (2 ^ k) ⊑ H)
    {v : W} (w : U.Walk v v) (hw : w.IsCycle) :
    6 ≤ w.length ∧ ∀ k : ℕ, w.length ≠ 2 ^ k := by
  have hw3 : 3 ≤ w.length := hw.three_le_length
  have hcopyU : SimpleGraph.cycleGraph w.length ⊑ U := cycle_copy_of_isCycle w hw
  have hcopyH : SimpleGraph.cycleGraph w.length ⊑ H := by
    obtain ⟨f⟩ := hcopyU
    exact ⟨⟨⟨f.toHom.toFun, fun h => ((hU _ _).1 (f.toHom.map_rel h)).1⟩, f.injective⟩⟩
  have hne3 : w.length ≠ 3 := by
    intro h3
    rw [h3] at hcopyU
    obtain ⟨f⟩ := hcopyU
    have e01 : U.Adj (f 0) (f 1) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
    have e12 : U.Adj (f 1) (f 2) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
    have e20 : U.Adj (f 2) (f 0) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
    exact ((hU _ _).1 e01).2 ⟨f 2, ((hU _ _).1 e20).1.symm, ((hU _ _).1 e12).1.symm⟩
  have hne4 : w.length ≠ 4 := by
    intro h4
    rw [h4] at hcopyH
    exact no_cycleGraph4_of_hc4 hc4 hcopyH
  have hne5 : w.length ≠ 5 := by
    intro h5
    rw [h5] at hcopyH
    exact hno5 hcopyH
  have hge6 : 6 ≤ w.length := by omega
  refine ⟨hge6, fun k hk => ?_⟩
  by_cases hk3 : 3 ≤ k
  · rw [hk] at hcopyH
    exact hnopow k hk3 hcopyH
  · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> norm_num at hk <;> omega

/-- In the `H1` setup (every vertex in a unique triangle, `deg_T = deg_U = 2`, no `C₄`, `C₅`,
or `C_{2^k}` for `k ≥ 3`), contracting the disjoint triangles gives a 6-regular girth-5
quotient graph `Q` with unique `U`-edge lifts, full cycle-lift interval and switching-count
restrictions on `C₅, C₆, C₇, C₈` cycles of `Q`, and length bounds on all `U`-cycles. -/
theorem exists_quotient_with_cycle_switch_bounds
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (H T U : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hdeg2 : ∀ v : W, T.degree v = 2 ∧ U.degree v = 2)
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    (hnopow : ∀ k : ℕ, 3 ≤ k → ¬ SimpleGraph.cycleGraph (2 ^ k) ⊑ H) :
    ∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj) (q : W → Fin m),
      0 < m ∧
      3 * m = Fintype.card W ∧
      (∀ i : Fin m, (Finset.univ.filter fun x : W => q x = i).card = 3) ∧
      (∀ i : Fin m, Q.degree i = 6) ∧
      (∀ a b c : Fin m, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a) ∧
      (∀ a x b y : Fin m, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y) ∧
      (∀ i j : Fin m, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ U.Adj u v) ∧
      (∀ i j : Fin m, Q.Adj i j → ∃! p : W × W, q p.1 = i ∧ q p.2 = j ∧ U.Adj p.1 p.2) ∧
      (∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
        ∀ (x y : Fin r → W),
          (∀ i : Fin r, q (x i) = f i) →
          (∀ i : Fin r, q (y i) = f i) →
          (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
          let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
          (∀ L : ℕ, r + s ≤ L → L ≤ r + 2 * s → SimpleGraph.cycleGraph L ⊑ H) ∧
          (r = 5 → s = 1 ∨ s = 4 ∨ s = 5) ∧
          (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
          (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4) ∧
          (r = 8 → s = 1 ∨ s = 2 ∨ s = 3)) ∧
      (∀ (v : W) (w : U.Walk v v), w.IsCycle → 6 ≤ w.length ∧ ∀ k : ℕ, w.length ≠ 2 ^ k) := by
  classical
  have hno4 : ¬ SimpleGraph.cycleGraph 4 ⊑ H := no_cycleGraph4_of_hc4 hc4
  have hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H := hnopow 3 (by decide)
  have hno16 : ¬ SimpleGraph.cycleGraph 16 ⊑ H := hnopow 4 (by decide)
  have huniq := uniq_tri_of_degT_eq_two hT (fun v => (hdeg2 v).1)
  let rel : W → W → Prop := fun u v => u = v ∨ (H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
    · rintro u v (rfl | ⟨huv, w, huw, hwv⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨huv.symm, w, hwv.symm, huw.symm⟩
    · rintro u v z huv hvz
      rcases huv with rfl | ⟨huv_adj, w1, huw1, hw1v⟩
      · exact hvz
      · rcases hvz with rfl | ⟨hvz_adj, w2, hvw2, hw2z⟩
        · exact Or.inr ⟨huv_adj, w1, huw1, hw1v⟩
        · by_cases huz : u = z
          · exact Or.inl huz
          · obtain ⟨a, b, hva, hvb, hab, hv_uniq⟩ := huniq v
            have h1 := hv_uniq u w1 huv_adj.symm hw1v.symm huw1
            have h2 := hv_uniq z w2 hvz_adj hvw2 hw2z.symm
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (huz rfl).elim
            · exact Or.inr ⟨hab, v, hva.symm, hvb⟩
            · exact Or.inr ⟨hab.symm, v, hvb.symm, hva⟩
            · exact (huz rfl).elim
  let st : Setoid W := ⟨rel, hrel_equiv⟩
  let Q0 := Quotient st
  let m : ℕ := Fintype.card Q0
  let e : Q0 ≃ Fin m := Fintype.equivFin Q0
  let q : W → Fin m := fun u => e (Quotient.mk st u)
  have hq_iff : ∀ u v : W, q u = q v ↔ rel u v := by
    intro u v
    constructor
    · intro h
      exact Quotient.exact (e.injective h)
    · intro h
      exact congrArg e (Quotient.sound h)
  have hq_surj : Function.Surjective q := e.surjective.comp Quotient.mk_surjective
  have hclass_adj : ∀ {u v : W}, q u = q v → u ≠ v → H.Adj u v := by
    intro u v hq huv
    rcases (hq_iff u v).mp hq with rfl | ⟨hadj, _⟩
    · exact (huv rfl).elim
    · exact hadj
  have htri_same : ∀ {u v w : W}, H.Adj u v → H.Adj v w → H.Adj w u → q u = q v := by
    intro u v w huv hvw hwu
    exact (hq_iff u v).mpr (Or.inr ⟨huv, w, hwu.symm, hvw.symm⟩)
  have hfiber_tri : ∀ i : Fin m, ∃ a b c : W,
      H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      (univ.filter fun x : W => q x = i) = {a, b, c} := by
    intro i
    obtain ⟨u, rfl⟩ := hq_surj i
    obtain ⟨a, b, hua, hub, hab, hu_uniq⟩ := huniq u
    refine ⟨u, a, b, hua, hab, hub.symm, ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [eq_comm, hq_iff u x]
    constructor
    · rintro (rfl | ⟨hux, w, huw, hwx⟩)
      · exact Or.inl rfl
      · rcases hu_uniq x w hux huw hwx.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨hua, b, hub, hab.symm⟩
      · exact Or.inr ⟨hub, a, hua, hab⟩
  have hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3 := by
    intro i
    obtain ⟨a, b, c, hab, hbc, hca, hset⟩ := hfiber_tri i
    rw [hset]
    have hab_ne : a ≠ b := H.ne_of_adj hab
    have hac_ne : a ≠ c := (H.ne_of_adj hca).symm
    have hbc_ne : b ≠ c := H.ne_of_adj hbc
    rw [card_insert_of_notMem (by simp [hab_ne, hac_ne]),
      card_insert_of_notMem (by simp [hbc_ne]), card_singleton]
  have hm_pos : 0 < m := by
    obtain ⟨w0⟩ := ‹Nonempty W›
    have := (q w0).isLt
    omega
  have hcard_eq : 3 * m = Fintype.card W := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := q) (s := (univ : Finset W)) (t := (univ : Finset (Fin m)))
      (fun _ _ => mem_univ _)
    rw [Finset.card_univ] at hsum
    rw [hsum]
    have hterm : ∀ i ∈ (univ : Finset (Fin m)), (univ.filter fun x : W => q x = i).card = 3 :=
      fun i _ => hfiber_card i
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  have hH_iff_U : ∀ {u v : W}, q u ≠ q v → (H.Adj u v ↔ U.Adj u v) := by
    intro u v hne
    rw [hU]
    refine ⟨fun huv => ⟨huv, fun ⟨w, huw, hwv⟩ => hne (htri_same huv hwv.symm huw.symm)⟩, And.left⟩
  let Q : SimpleGraph (Fin m) := {
    Adj := fun i j => i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ H.Adj u v
    symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ => ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  have hedge_uniq : ∀ {i j : Fin m}, i ≠ j → ∀ {u1 u2 v1 v2 : W},
      q u1 = i → q u2 = i → q v1 = j → q v2 = j →
      H.Adj u1 v1 → H.Adj u2 v2 → u1 = u2 ∧ v1 = v2 := by
    intro i j hij u1 u2 v1 v2 hu1 hu2 hv1 hv2 e1 e2
    by_cases hu : u1 = u2
    · subst hu
      refine ⟨rfl, ?_⟩
      by_contra hv
      have hv_adj : H.Adj v1 v2 := hclass_adj (hv1.trans hv2.symm) hv
      have hsame : q u1 = q v1 := htri_same e1 hv_adj e2.symm
      exact hij (hu1.symm.trans (hsame.trans hv1))
    · by_cases hv : v1 = v2
      · subst hv
        exfalso
        have hu_adj : H.Adj u1 u2 := hclass_adj (hu1.trans hu2.symm) hu
        have hsame : q u1 = q v1 := htri_same e1 e2.symm hu_adj.symm
        exact hij (hu1.symm.trans (hsame.trans hv1))
      · exfalso
        have hu_adj : H.Adj u1 u2 := hclass_adj (hu1.trans hu2.symm) hu
        have hv_adj : H.Adj v1 v2 := hclass_adj (hv1.trans hv2.symm) hv
        rcases hc4 u1 u2 v2 v1 hu_adj e2 hv_adj.symm e1.symm with h | h
        · exact hij (hu1.symm.trans ((congrArg q h).trans hv2))
        · exact hij (hu2.symm.trans ((congrArg q h).trans hv1))
  have hQ_deg : ∀ i : Fin m, Q.degree i = 6 := by
    intro i
    let C : Finset W := univ.filter fun x => q x = i
    have hC_card : C.card = 3 := hfiber_card i
    let E := C.sigma fun x => (H.neighborFinset x) \ C
    let g : (Σ _x : W, W) → Fin m := fun p => q p.2
    have hE_card : E.card = 6 := by
      rw [card_sigma]
      have hterm : ∀ x ∈ C, ((H.neighborFinset x) \ C).card = 2 := by
        intro x hx
        have hqx : q x = i := (mem_filter.mp hx).2
        have hsub : C.erase x ⊆ H.neighborFinset x := by
          intro y hy
          obtain ⟨hyx, hyC⟩ := mem_erase.mp hy
          have hqy : q y = i := (mem_filter.mp hyC).2
          exact (mem_neighborFinset H x y).2 (hclass_adj (hqx.trans hqy.symm) hyx.symm)
        have hsdiff : (H.neighborFinset x) \ C = (H.neighborFinset x) \ (C.erase x) := by
          ext y
          simp only [mem_sdiff, mem_erase, mem_neighborFinset]
          constructor
          · rintro ⟨hxy, hyC⟩
            exact ⟨hxy, fun ⟨_, h⟩ => hyC h⟩
          · rintro ⟨hxy, hnot⟩
            exact ⟨hxy, fun hyC => hnot ⟨(H.ne_of_adj hxy).symm, hyC⟩⟩
        rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
          h4 x, card_erase_of_mem hx, hC_card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hC_card, smul_eq_mul]
    have hE_inj : Set.InjOn g (E : Set _) := by
      rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      change q y1 = q y2 at heq
      simp only [E, C, mem_coe, mem_sigma, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_neighborFinset] at h1 h2
      have hij : i ≠ q y1 := fun h => h1.2.2 h.symm
      obtain ⟨rfl, rfl⟩ := hedge_uniq hij h1.1 h2.1 rfl heq.symm h1.2.1 h2.2.1
      rfl
    have hE_img : E.image g = Q.neighborFinset i := by
      ext j
      simp only [mem_image, mem_sigma, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_neighborFinset, E, C, g]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hxy, hyi⟩, rfl⟩
        exact ⟨fun h => hyi h.symm, x, y, hx, rfl, hxy⟩
      · rintro ⟨hij, x, y, hx, rfl, hxy⟩
        exact ⟨⟨x, y⟩, ⟨hx, hxy, hij.symm⟩, rfl⟩
    rw [← card_neighborFinset_eq_degree, ← hE_img, card_image_of_injOn hE_inj, hE_card]
  -- Lift any cycle of r >= 3 distinct quotient vertices via cycle_lift_interval
  have hlift_q : ∀ (r : ℕ) (hr : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        ∀ L : ℕ, r + s ≤ L → L ≤ r + 2 * s → SimpleGraph.cycleGraph L ⊑ H := by
    intro r hr f hf_inj x y hqx hqy hnext s L hL_lo hL_hi
    have htri_f : ∀ i : Fin r, ∃ a b c : W,
        H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
        (univ.filter fun w : W => q w = f i) = {a, b, c} :=
      fun i => hfiber_tri (f i)
    choose a b c hab hbc hca hset using htri_f
    have hdisj : ∀ i j : Fin r, i ≠ j →
        ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} = ∅ := by
      intro i j hij
      rw [← hset i, ← hset j]
      ext w
      simp only [mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨hi, hj⟩
      exact hij (hf_inj (hi.symm.trans hj))
    have hx_mem : ∀ i : Fin r, x i ∈ ({a i, b i, c i} : Finset W) := by
      intro i
      rw [← hset i]
      exact mem_filter.mpr ⟨mem_univ _, hqx i⟩
    have hy_mem : ∀ i : Fin r, y i ∈ ({a i, b i, c i} : Finset W) := by
      intro i
      rw [← hset i]
      exact mem_filter.mpr ⟨mem_univ _, hqy i⟩
    exact cycle_lift_interval H hr a b c hab hbc hca hdisj x y hx_mem hy_mem hnext L hL_lo hL_hi
  have hQ_tri : ∀ i1 i2 i3 : Fin m, Q.Adj i1 i2 → Q.Adj i2 i3 → ¬ Q.Adj i3 i1 := by
    intro i1 i2 i3 h12_q h23_q h31_q
    obtain ⟨h12, a1, b2, ha1, hb2, e12⟩ := h12_q
    obtain ⟨h23, c2, d3, hc2, hd3, e23⟩ := h23_q
    obtain ⟨h31, e3, f1, he3, hf1, e31⟩ := h31_q
    let f : Fin 3 → Fin m := ![i1, i2, i3]
    have hf_inj : Function.Injective f := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp [f] at huv ⊢
      · exact (h12 huv).elim
      · exact (h31 huv.symm).elim
      · exact (h12 huv.symm).elim
      · exact (h23 huv).elim
      · exact (h31 huv).elim
      · exact (h23 huv.symm).elim
    let x : Fin 3 → W := ![f1, b2, d3]
    let y : Fin 3 → W := ![a1, c2, e3]
    have hqx : ∀ i : Fin 3, q (x i) = f i := by
      intro i; fin_cases i <;> simp [x, f, hf1, hb2, hd3]
    have hqy : ∀ i : Fin 3, q (y i) = f i := by
      intro i; fin_cases i <;> simp [y, f, ha1, hc2, he3]
    have hnext : ∀ i : Fin 3, H.Adj (y i) (x ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) := by
      intro i; fin_cases i <;> simpa [x, y] using (by first | exact e12 | exact e23 | exact e31)
    let s : ℕ := (Finset.univ.filter (fun i : Fin 3 => x i ≠ y i)).card
    have hs_le : s ≤ 3 := by
      calc s ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
        _ = 3 := by simp
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · have hall : ∀ i : Fin 3, x i = y i := by
        intro i
        by_contra hne
        have hpos : 0 < s := Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hne⟩⟩
        omega
      have eq0 : f1 = a1 := hall 0
      have eq1 : b2 = c2 := hall 1
      have eq2 : d3 = e3 := hall 2
      subst eq0 eq1 eq2
      exact h12 (ha1.symm.trans ((htri_same e12 e23 e31).trans hb2))
    · exact hno4 (hlift_q 3 (by decide) f hf_inj x y hqx hqy hnext 4 (by omega) (by omega))
    · exact hno5 (hlift_q 3 (by decide) f hf_inj x y hqx hqy hnext 5 (by omega) (by omega))
    · exact hno8 (hlift_q 3 (by decide) f hf_inj x y hqx hqy hnext 8 (by omega) (by omega))
  have hQ_c4 : ∀ i1 i2 i3 i4 : Fin m,
      Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i4 → Q.Adj i4 i1 → i1 = i3 ∨ i2 = i4 := by
    intro i1 i2 i3 i4 h12_q h23_q h34_q h41_q
    by_contra hnot
    have h13 : i1 ≠ i3 := fun h => hnot (Or.inl h)
    have h24 : i2 ≠ i4 := fun h => hnot (Or.inr h)
    obtain ⟨h12, a1, b2, ha1, hb2, e12⟩ := h12_q
    obtain ⟨h23, c2, d3, hc2, hd3, e23⟩ := h23_q
    obtain ⟨h34, e3, f4, he3, hf4, e34⟩ := h34_q
    obtain ⟨h41, g4, h1, hg4, hh1, e41⟩ := h41_q
    let f : Fin 4 → Fin m := ![i1, i2, i3, i4]
    have hf_inj : Function.Injective f := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp [f] at huv ⊢
      · exact (h12 huv).elim
      · exact (h13 huv).elim
      · exact (h41 huv.symm).elim
      · exact (h12 huv.symm).elim
      · exact (h23 huv).elim
      · exact (h24 huv).elim
      · exact (h13 huv.symm).elim
      · exact (h23 huv.symm).elim
      · exact (h34 huv).elim
      · exact (h41 huv).elim
      · exact (h24 huv.symm).elim
      · exact (h34 huv.symm).elim
    let x : Fin 4 → W := ![h1, b2, d3, f4]
    let y : Fin 4 → W := ![a1, c2, e3, g4]
    have hqx : ∀ i : Fin 4, q (x i) = f i := by
      intro i; fin_cases i <;> simp [x, f, hh1, hb2, hd3, hf4]
    have hqy : ∀ i : Fin 4, q (y i) = f i := by
      intro i; fin_cases i <;> simp [y, f, ha1, hc2, he3, hg4]
    have hnext : ∀ i : Fin 4, H.Adj (y i) (x ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by
      intro i
      fin_cases i <;> simpa [x, y] using
        (by first | exact e12 | exact e23 | exact e34 | exact e41)
    let s : ℕ := (Finset.univ.filter (fun i : Fin 4 => x i ≠ y i)).card
    have hs_le : s ≤ 4 := by
      calc s ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
        _ = 4 := by simp
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hcases with h0 | h1' | h2' | h3' | h4'
    · exact hno4 (hlift_q 4 (by decide) f hf_inj x y hqx hqy hnext 4 (by omega) (by omega))
    · exact hno5 (hlift_q 4 (by decide) f hf_inj x y hqx hqy hnext 5 (by omega) (by omega))
    · exact hno8 (hlift_q 4 (by decide) f hf_inj x y hqx hqy hnext 8 (by omega) (by omega))
    · exact hno8 (hlift_q 4 (by decide) f hf_inj x y hqx hqy hnext 8 (by omega) (by omega))
    · exact hno8 (hlift_q 4 (by decide) f hf_inj x y hqx hqy hnext 8 (by omega) (by omega))
  have hQ_adj_U : ∀ i j : Fin m, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ U.Adj u v := by
    intro i j
    constructor
    · rintro ⟨hij, u, v, hu, hv, huv⟩
      exact ⟨hij, u, v, hu, hv, (hH_iff_U (by rw [hu, hv]; exact hij)).1 huv⟩
    · rintro ⟨hij, u, v, hu, hv, huv⟩
      exact ⟨hij, u, v, hu, hv, ((hU u v).1 huv).1⟩
  have hQ_uniq_U : ∀ i j : Fin m, Q.Adj i j →
      ∃! p : W × W, q p.1 = i ∧ q p.2 = j ∧ U.Adj p.1 p.2 := by
    intro i j hqij
    obtain ⟨hij, u, v, hu, hv, huv⟩ := (hQ_adj_U i j).1 hqij
    refine ⟨(u, v), ⟨hu, hv, huv⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu', hv', huv'⟩
    obtain ⟨rfl, rfl⟩ := hedge_uniq hij hu' hu hv' hv ((hU u' v').1 huv').1 ((hU u v).1 huv).1
    rfl
  refine ⟨m, Q, inferInstance, q, hm_pos, hcard_eq, hfiber_card, hQ_deg, hQ_tri, hQ_c4,
    hQ_adj_U, hQ_uniq_U, ?_, ?_⟩
  · intro r hr f hf_inj x y hqx hqy hnext
    dsimp only
    let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
    have hlift := hlift_q r hr f hf_inj x y hqx hqy hnext
    have hs_le : s ≤ r := by
      calc s ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
        _ = r := by simp
    refine ⟨hlift, ?_, ?_, ?_, ?_⟩
    · intro hr5
      by_contra hnot
      have hcases : s = 0 ∨ s = 2 ∨ s = 3 := by omega
      rcases hcases with h0 | h2 | h3
      · exact hno5 (hlift 5 (by omega) (by omega))
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno8 (hlift 8 (by omega) (by omega))
    · intro hr6
      by_contra hnot
      have hcases : s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 := by omega
      rcases hcases with h1 | h2 | h5 | h6
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
    · intro hr7
      by_contra hnot
      have hcases : s = 1 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
      rcases hcases with h1 | h5 | h6 | h7
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
    · intro hr8
      by_contra hnot
      have hcases : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
      rcases hcases with h0 | h4' | h5 | h6 | h7 | h8
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
  · intro v w hw
    exact u_cycle_length_bounds H U hc4 hU hno5 hnopow w hw

end W2CycleLiftH1

namespace W2MatchingSubcubicH1

open SimpleGraph Finset

private lemma walk_of_nodup_cycle_list
    {W : Type*} {G : SimpleGraph W} {L : ℕ} (hL : 3 ≤ L)
    (f : ℕ → W) (hper : f L = f 0)
    (hinj : ∀ i j, i < L → j < L → f i = f j → i = j)
    (hstep : ∀ i, i < L → G.Adj (f i) (f (i + 1))) :
    ∃ w : G.Walk (f 0) (f 0), w.IsCycle ∧ w.length = L := by
  have hbuild : ∀ (k : ℕ), k ≤ L →
      ∃ p : G.Walk (f (L - k)) (f L),
        p.length = k ∧
        p.support = (List.range (k + 1)).map (fun t => f (L - k + t)) ∧
        p.edges = (List.range k).map (fun t => s(f (L - k + t), f (L - k + t + 1))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨SimpleGraph.Walk.nil, rfl, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, hlen, hsupp, hedges⟩ := ih (by omega)
      have hidx : L - (k + 1) + 1 = L - k := by omega
      have hadj : G.Adj (f (L - (k + 1))) (f (L - k)) := by
        rw [← hidx]
        exact hstep (L - (k + 1)) (by omega)
      refine ⟨SimpleGraph.Walk.cons hadj p, by simp [hlen], ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons, hsupp]
        conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp) ?_
        refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_apply]
        congr 1
        omega
      · rw [SimpleGraph.Walk.edges_cons, hedges]
        conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        · simp only [Nat.add_zero, hidx]
        · refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp_apply]
          have h1 : L - k + t = L - (k + 1) + (t + 1) := by omega
          rw [h1]
  obtain ⟨p, hlen, hsupp, hedges⟩ := hbuild L le_rfl
  let w : G.Walk (f 0) (f 0) := p.copy (by rw [Nat.sub_self]) hper
  have hw_len : w.length = L := by simp [w, hlen]
  have hw_supp : w.support = (List.range (L + 1)).map f := by
    simp [w, hsupp]
  have hw_edges : w.edges = (List.range L).map (fun t => s(f t, f (t + 1))) := by
    simp [w, hedges]
  have hw_tail : w.support.tail.Nodup := by
    rw [hw_supp, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    simp only [Function.comp_apply] at hab
    by_cases haL : a + 1 = L
    · by_cases hbL : b + 1 = L
      · omega
      · exfalso
        have h1 : f (a + 1) = f 0 := haL ▸ hper
        have h0 := hinj 0 (b + 1) (by omega) (by omega) (h1.symm.trans hab)
        omega
    · by_cases hbL : b + 1 = L
      · exfalso
        have h1 : f (b + 1) = f 0 := hbL ▸ hper
        have h0 := hinj (a + 1) 0 (by omega) (by omega) (hab.trans h1)
        omega
      · have h0 := hinj (a + 1) (b + 1) (by omega) (by omega) hab
        omega
  have hw_cyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, hw_tail⟩
    · rw [SimpleGraph.Walk.isTrail_def, hw_edges, List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      simp only [List.mem_range] at ha hb
      rw [Sym2.eq_iff] at hab
      have hfn : ∀ i, i ≤ L → f i = f (i % L) := by
        intro i hi
        by_cases hlt : i < L
        · rw [Nat.mod_eq_of_lt hlt]
        · have hiL : i = L := by omega
          rw [hiL, Nat.mod_self, hper]
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj a b ha hb h1
      · exfalso
        have ha1 : f (a + 1) = f ((a + 1) % L) := hfn (a + 1) (by omega)
        have hb1 : f (b + 1) = f ((b + 1) % L) := hfn (b + 1) (by omega)
        have h1' : a = (b + 1) % L := hinj a ((b + 1) % L) ha (Nat.mod_lt _ (by omega)) (h1.trans hb1)
        have h2' : (a + 1) % L = b := hinj ((a + 1) % L) b (Nat.mod_lt _ (by omega)) hb (ha1.symm.trans h2)
        by_cases ha' : a + 1 < L <;> by_cases hb' : b + 1 < L
        · rw [Nat.mod_eq_of_lt ha'] at h2'
          rw [Nat.mod_eq_of_lt hb'] at h1'
          omega
        · rw [Nat.mod_eq_of_lt ha'] at h2'
          have hbL : b + 1 = L := by omega
          rw [hbL, Nat.mod_self] at h1'
          omega
        · have haL : a + 1 = L := by omega
          rw [haL, Nat.mod_self] at h2'
          rw [Nat.mod_eq_of_lt hb'] at h1'
          omega
        · have haL : a + 1 = L := by omega
          have hbL : b + 1 = L := by omega
          rw [haL, Nat.mod_self] at h2'
          rw [hbL, Nat.mod_self] at h1'
          omega
    · intro hnil
      have := congrArg SimpleGraph.Walk.length hnil
      simp [hw_len] at this
      omega
  exact ⟨w, hw_cyc, hw_len⟩

private lemma exists_cycle_component_of_two_regular
    {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj]
    (hU2 : ∀ v : W, U.degree v = 2)
    (hU6 : ∀ (v : W) (w : U.Walk v v), w.IsCycle → 6 ≤ w.length)
    (v0 : W) :
    ∃ (L : ℕ) (f : ℕ → W),
      6 ≤ L ∧ f 0 = v0 ∧ f L = v0 ∧
      (∀ i j, i < L → j < L → f i = f j → i = j) ∧
      (∀ i, i < L → U.Adj (f i) (f (i + 1))) ∧
      (∀ i, i < L → ∀ w, U.Adj (f i) w → ∃ j, j < L ∧ w = f j) := by
  classical
  have hpick_init : ∃ v1 : W, U.Adj v0 v1 := by
    have hpos : 0 < (U.neighborFinset v0).card := by
      rw [card_neighborFinset_eq_degree, hU2 v0]; omega
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp hpos
    exact ⟨v1, (U.mem_neighborFinset v0 v1).mp hv1⟩
  obtain ⟨v1, hv01⟩ := hpick_init
  have hnext_ex : ∀ (prev cur : W), U.Adj prev cur → ∃ nxt : W, U.Adj cur nxt ∧ nxt ≠ prev := by
    intro prev cur hpc
    have hcard : ((U.neighborFinset cur).erase prev).card = 1 := by
      rw [card_erase_of_mem ((U.mem_neighborFinset cur prev).mpr hpc.symm),
        card_neighborFinset_eq_degree, hU2 cur]
    obtain ⟨nxt, hnxt⟩ := Finset.card_pos.mp (by omega : 0 < ((U.neighborFinset cur).erase prev).card)
    obtain ⟨hne, hadj⟩ := mem_erase.mp hnxt
    exact ⟨nxt, (U.mem_neighborFinset cur nxt).mp hadj, hne⟩
  let hnext_step : { x : W × W // U.Adj x.1 x.2 } → { x : W × W // U.Adj x.1 x.2 } := fun p =>
    let hex := hnext_ex p.1.1 p.1.2 p.2
    ⟨(p.1.2, Classical.choose hex), (Classical.choose_spec hex).1⟩
  let seqP : ℕ → { x : W × W // U.Adj x.1 x.2 } := fun n => Nat.iterate hnext_step n ⟨(v0, v1), hv01⟩
  have hseqP_succ : ∀ n, seqP (n + 1) = hnext_step (seqP n) := fun n =>
    Function.iterate_succ_apply' hnext_step n ⟨(v0, v1), hv01⟩
  let f : ℕ → W := fun n => (seqP n).1.1
  have hf0 : f 0 = v0 := rfl
  have hf_succ : ∀ n, (seqP n).1.2 = f (n + 1) := fun n => by
    dsimp only [f]
    rw [hseqP_succ n]
  have hf_adj : ∀ n, U.Adj (f n) (f (n + 1)) := fun n => by
    rw [← hf_succ n]
    exact (seqP n).2
  have hf_noback : ∀ n, f (n + 2) ≠ f n := fun n => by
    dsimp only [f]
    rw [hseqP_succ (n + 1), hseqP_succ n]
    exact (Classical.choose_spec (hnext_ex (seqP n).1.1 (seqP n).1.2 (seqP n).2)).2
  have hf_nbrs : ∀ n w, U.Adj (f (n + 1)) w → w = f n ∨ w = f (n + 2) := by
    intro n w hw
    have ha : f n ∈ U.neighborFinset (f (n + 1)) := (U.mem_neighborFinset _ _).mpr (hf_adj n).symm
    have hb : f (n + 2) ∈ U.neighborFinset (f (n + 1)) := (U.mem_neighborFinset _ _).mpr (hf_adj (n + 1))
    have hsub : ({f n, f (n + 2)} : Finset W) ⊆ U.neighborFinset (f (n + 1)) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard : ({f n, f (n + 2)} : Finset W).card = (U.neighborFinset (f (n + 1))).card := by
      rw [card_pair (hf_noback n).symm, card_neighborFinset_eq_degree, hU2]
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hw' : w ∈ ({f n, f (n + 2)} : Finset W) := heq ▸ (U.mem_neighborFinset _ _).mpr hw
    simpa only [mem_insert, mem_singleton] using hw'
  have hrep : ∃ j : ℕ, 0 < j ∧ ∃ i : ℕ, i < j ∧ f i = f j := by
    have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card W + 1) => f k.val) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.val, by omega, a.val, hlt, hab⟩
    · exact ⟨a.val, by omega, b.val, hgt, hab.symm⟩
  let L := Nat.find hrep
  have hL_spec : 0 < L ∧ ∃ i : ℕ, i < L ∧ f i = f L := Nat.find_spec hrep
  have hL_min : ∀ j, 0 < j → j < L → ∀ i, i < j → f i ≠ f j := by
    intro j hjpos hjlt i hilt heq
    exact Nat.find_min hrep hjlt ⟨hjpos, i, hilt, heq⟩
  obtain ⟨hL_pos, i0, hi0_lt, hi0_eq⟩ := hL_spec
  have hi0_zero : i0 = 0 := by
    by_contra hi0_pos
    have hi0_ge1 : 1 ≤ i0 := by omega
    have hL_ge2 : 2 ≤ L := by omega
    have hpred_adj : U.Adj (f i0) (f (L - 1)) := by
      rw [hi0_eq]
      have := (hf_adj (L - 1)).symm
      rwa [show L - 1 + 1 = L by omega] at this
    have hcases := hf_nbrs (i0 - 1) (f (L - 1)) (by rwa [show i0 - 1 + 1 = i0 by omega])
    rcases hcases with h1 | h2
    · by_cases heq_idx : i0 - 1 = L - 1
      · omega
      · exact hL_min (L - 1) (by omega) (by omega) (i0 - 1) (by omega) h1.symm
    · have hidx2 : i0 - 1 + 2 = i0 + 1 := by omega
      rw [hidx2] at h2
      by_cases heq_idx : i0 + 1 = L - 1
      · exact hf_noback (L - 2) (by
          rw [show L - 2 + 2 = L by omega, show L - 2 = i0 by omega]; exact hi0_eq.symm)
      · rcases lt_or_gt_of_ne heq_idx with hlt | hgt
        · exact hL_min (L - 1) (by omega) (by omega) (i0 + 1) hlt h2.symm
        · have : i0 + 1 = L := by omega
          exact U.ne_of_adj (hf_adj i0) (by rw [this]; exact hi0_eq)
  subst hi0_zero
  have hfL : f L = v0 := hi0_eq.symm.trans hf0
  have hinj : ∀ i j, i < L → j < L → f i = f j → i = j := by
    intro i j hi hj heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hL_min j (by omega) hj i hlt heq).elim
    · rfl
    · exact (hL_min i (by omega) hi j hgt heq.symm).elim
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with h1 | h2
    · have h01 : f 0 = f 1 := by rw [← h1]; exact hi0_eq
      exact U.ne_of_adj (hf_adj 0) h01
    · have h20 : f 2 = f 0 := by rw [← h2]; exact hi0_eq.symm
      exact hf_noback 0 h20
  obtain ⟨wcyc, hcyc, hwlen⟩ := walk_of_nodup_cycle_list hL_ge3 f (hfL.trans hf0.symm) hinj
    (fun i _ => hf_adj i)
  have hL_ge6 : 6 ≤ L := by have := hU6 (f 0) wcyc hcyc; omega
  have hclosed : ∀ i, i < L → ∀ w, U.Adj (f i) w → ∃ j, j < L ∧ w = f j := by
    intro i hi w hw
    by_cases hi0 : i = 0
    · subst hi0
      have ha : f 1 ∈ U.neighborFinset (f 0) := (U.mem_neighborFinset _ _).mpr (hf_adj 0)
      have hb : f (L - 1) ∈ U.neighborFinset (f 0) := by
        rw [U.mem_neighborFinset, hi0_eq]
        have := (hf_adj (L - 1)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      have hne1 : f 1 ≠ f (L - 1) := fun h => by
        have := hinj 1 (L - 1) (by omega) (by omega) h; omega
      have hsub : ({f 1, f (L - 1)} : Finset W) ⊆ U.neighborFinset (f 0) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : ({f 1, f (L - 1)} : Finset W).card = (U.neighborFinset (f 0)).card := by
        rw [card_pair hne1, card_neighborFinset_eq_degree, hU2]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hw' : w ∈ ({f 1, f (L - 1)} : Finset W) := heq ▸ (U.mem_neighborFinset _ _).mpr hw
      simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨L - 1, by omega, rfl⟩
    · have hcases := hf_nbrs (i - 1) w (by rwa [show i - 1 + 1 = i by omega])
      rcases hcases with rfl | rfl
      · exact ⟨i - 1, by omega, rfl⟩
      · by_cases hilast : i + 1 = L
        · refine ⟨0, by omega, ?_⟩
          rw [show i - 1 + 2 = L by omega, hfL, hf0]
        · exact ⟨i + 1, by omega, by congr 1; omega⟩
  exact ⟨L, f, hL_ge6, hf0, hfL, hinj, fun i _ => hf_adj i, hclosed⟩

private lemma exists_large_matching_on_closed
    {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj]
    (hU2 : ∀ v : W, U.degree v = 2)
    (hU6 : ∀ (v : W) (w : U.Walk v v), w.IsCycle → 6 ≤ w.length) :
    ∀ (n : ℕ) (S : Finset W), S.card ≤ n →
      (∀ u ∈ S, ∀ v : W, U.Adj u v → v ∈ S) →
      ∃ (M : SimpleGraph W) (_ : DecidableRel M.Adj),
        M ≤ U ∧
        (∀ u v, M.Adj u v → u ∈ S ∧ v ∈ S) ∧
        (∀ v : W, M.degree v ≤ 1) ∧
        6 * S.card ≤ 7 * ∑ v ∈ S, M.degree v := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hSc _
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSc)
    subst hS0
    refine ⟨⊥, inferInstance, bot_le, ?_, ?_, ?_⟩
    · intro _ _ h; exact h.elim
    · intro v; simp
    · simp
  | succ n ih =>
    intro S hSc hSclosed
    by_cases hSemp : S = ∅
    · subst hSemp
      refine ⟨⊥, inferInstance, bot_le, ?_, ?_, ?_⟩
      · intro _ _ h; exact h.elim
      · intro v; simp
      · simp
    · obtain ⟨v0, hv0S⟩ := Finset.nonempty_iff_ne_empty.mpr hSemp
      obtain ⟨L, f, hL6, hf0, hfL, hinj, hstep, hclosed⟩ :=
        exists_cycle_component_of_two_regular U hU2 hU6 v0
      let C : Finset W := (Finset.univ : Finset (Fin L)).image (fun i => f i.val)
      have hC_card : C.card = L := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (hinj a.val b.val a.isLt b.isLt hab)
      have hf_in_S : ∀ i, i < L → f i ∈ S := by
        intro i
        induction i with
        | zero => intro _; rw [hf0]; exact hv0S
        | succ i ihi =>
          intro hi
          exact hSclosed (f i) (ihi (by omega)) (f (i + 1)) (hstep i (by omega))
      have hC_sub_S : C ⊆ S := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hf_in_S i.val i.isLt
      have hC_closed : ∀ u ∈ C, ∀ v : W, U.Adj u v → v ∈ C := by
        intro u hu v huv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hj, rfl⟩ := hclosed i.val i.isLt v huv
        exact Finset.mem_image.mpr ⟨⟨j, hj⟩, mem_univ _, rfl⟩
      let S' : Finset W := S \ C
      have hS'_closed : ∀ u ∈ S', ∀ v : W, U.Adj u v → v ∈ S' := by
        intro u hu v huv
        obtain ⟨huS, huC⟩ := mem_sdiff.mp hu
        refine mem_sdiff.mpr ⟨hSclosed u huS v huv, fun hvC => huC (hC_closed v hvC u huv.symm)⟩
      have hS'_card : S'.card ≤ n := by
        rw [card_sdiff, inter_eq_left.mpr hC_sub_S, hC_card]; omega
      obtain ⟨M', instM', hM'le, hM'supp, hM'deg, hM'sum⟩ := ih S' hS'_card hS'_closed
      let MC : SimpleGraph W := {
        Adj := fun x y => ∃ k : ℕ, 2 * k + 1 < L ∧
          ((x = f (2 * k) ∧ y = f (2 * k + 1)) ∨ (x = f (2 * k + 1) ∧ y = f (2 * k)))
        symm := ⟨fun x y ⟨k, hk, h⟩ =>
          ⟨k, hk, h.elim (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩)⟩⟩
        loopless := ⟨fun x ⟨k, hk, h⟩ => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Nat.ne_of_lt (Nat.lt_succ_self (2 * k))
              (hinj (2 * k) (2 * k + 1) (by omega) hk (h1.symm.trans h2))
          · exact Nat.ne_of_gt (Nat.lt_succ_self (2 * k))
              (hinj (2 * k + 1) (2 * k) hk (by omega) (h1.symm.trans h2))⟩
      }
      have hMC_le : MC ≤ U := by
        rintro x y ⟨k, hk, h⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hstep (2 * k) (by omega)
        · exact (hstep (2 * k) (by omega)).symm
      have hMC_supp : ∀ x y, MC.Adj x y → x ∈ C ∧ y ∈ C := by
        rintro x y ⟨k, hk, h⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨mem_image.mpr ⟨⟨2 * k, by omega⟩, mem_univ _, rfl⟩,
            mem_image.mpr ⟨⟨2 * k + 1, hk⟩, mem_univ _, rfl⟩⟩
        · exact ⟨mem_image.mpr ⟨⟨2 * k + 1, hk⟩, mem_univ _, rfl⟩,
            mem_image.mpr ⟨⟨2 * k, by omega⟩, mem_univ _, rfl⟩⟩
      have hMC_deg_pair : ∀ k : ℕ, 2 * k + 1 < L →
          MC.degree (f (2 * k)) = 1 ∧ MC.degree (f (2 * k + 1)) = 1 := by
        intro k hk
        constructor
        · have hN : MC.neighborFinset (f (2 * k)) = {f (2 * k + 1)} := by
            ext y
            simp only [MC.mem_neighborFinset, mem_singleton]
            constructor
            · rintro ⟨k', hk', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
              · have := hinj (2 * k) (2 * k') (by omega) (by omega) h1
                congr 1; omega
              · have := hinj (2 * k) (2 * k' + 1) (by omega) (by omega) h1
                omega
            · rintro rfl
              exact ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩
          rw [← card_neighborFinset_eq_degree, hN, card_singleton]
        · have hN : MC.neighborFinset (f (2 * k + 1)) = {f (2 * k)} := by
            ext y
            simp only [MC.mem_neighborFinset, mem_singleton]
            constructor
            · rintro ⟨k', hk', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
              · have := hinj (2 * k + 1) (2 * k') (by omega) (by omega) h1
                omega
              · have := hinj (2 * k + 1) (2 * k' + 1) (by omega) (by omega) h1
                congr 1; omega
            · rintro rfl
              exact ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩
          rw [← card_neighborFinset_eq_degree, hN, card_singleton]
      have hMC_deg_le1 : ∀ v : W, MC.degree v ≤ 1 := by
        intro v
        by_cases hv : ∃ w, MC.Adj v w
        · obtain ⟨w, k, hk, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := hv
          · rw [(hMC_deg_pair k hk).1]
          · rw [(hMC_deg_pair k hk).2]
        · have hN : MC.neighborFinset v = ∅ := by
            ext w; simp only [MC.mem_neighborFinset, notMem_empty, iff_false]
            exact fun h => hv ⟨w, h⟩
          rw [← card_neighborFinset_eq_degree, hN, card_empty]; omega
      have hMC_sum : 2 * (L / 2) ≤ ∑ v ∈ C, MC.degree v := by
        let paired : Finset (Fin L) := univ.filter (fun i : Fin L => i.val < 2 * (L / 2))
        have hpaired_card : paired.card = 2 * (L / 2) := by
          have hbij : paired = (Finset.range (2 * (L / 2))).attach.image
              (fun x => (⟨x.1, by have := List.mem_range.mp x.2; omega⟩ : Fin L)) := by
            ext i
            simp only [paired, mem_filter, mem_univ, true_and, mem_image, mem_attach]
            constructor
            · intro hi
              exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
            · rintro ⟨⟨x, hx⟩, hxi⟩
              have := congrArg Fin.val hxi
              simp only at this
              rw [← this]
              exact Finset.mem_range.mp hx
          rw [hbij, card_image_of_injective]
          · rw [card_attach, card_range]
          · intro a b hab
            have := congrArg Fin.val hab
            exact Subtype.ext this
        have hdeg1 : ∀ i ∈ paired, MC.degree (f i.val) = 1 := by
          intro i hi
          have hilt : i.val < 2 * (L / 2) := (mem_filter.mp hi).2
          by_cases hev : i.val % 2 = 0
          · have hk : 2 * (i.val / 2) + 1 < L := by omega
            have heq : i.val = 2 * (i.val / 2) := by omega
            rw [heq]; exact (hMC_deg_pair (i.val / 2) hk).1
          · have hk : 2 * (i.val / 2) + 1 < L := by omega
            have heq : i.val = 2 * (i.val / 2) + 1 := by omega
            rw [heq]; exact (hMC_deg_pair (i.val / 2) hk).2
        have hsumC : ∑ v ∈ C, MC.degree v = ∑ i : Fin L, MC.degree (f i.val) := by
          dsimp only [C]
          rw [Finset.sum_image (fun a _ b _ hab => Fin.ext (hinj a.val b.val a.isLt b.isLt hab))]
        rw [hsumC]
        calc 2 * (L / 2) = ∑ _i ∈ paired, 1 := by rw [sum_const, hpaired_card, smul_eq_mul, mul_one]
          _ = ∑ i ∈ paired, MC.degree (f i.val) := Finset.sum_congr rfl (fun i hi => (hdeg1 i hi).symm)
          _ ≤ ∑ i : Fin L, MC.degree (f i.val) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      let M : SimpleGraph W := MC ⊔ M'
      have hM_le : M ≤ U := sup_le hMC_le hM'le
      have hM_supp : ∀ x y, M.Adj x y → x ∈ S ∧ y ∈ S := by
        intro x y h
        rcases h with h1 | h2
        · exact ⟨hC_sub_S (hMC_supp x y h1).1, hC_sub_S (hMC_supp x y h1).2⟩
        · exact ⟨(mem_sdiff.mp (hM'supp x y h2).1).1, (mem_sdiff.mp (hM'supp x y h2).2).1⟩
      have hM_deg_C : ∀ v ∈ C, M.degree v = MC.degree v := by
        intro v hvC
        have hN : M.neighborFinset v = MC.neighborFinset v := by
          ext w
          simp only [M, MC.mem_neighborFinset, SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj]
          constructor
          · rintro (h | h)
            · exact h
            · exact ((mem_sdiff.mp (hM'supp v w h).1).2 hvC).elim
          · exact Or.inl
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hN]
      have hM_deg_S' : ∀ v ∈ S', M.degree v = M'.degree v := by
        intro v hvS'
        have hvC : v ∉ C := (mem_sdiff.mp hvS').2
        have hN : M.neighborFinset v = M'.neighborFinset v := by
          ext w
          simp only [M, M'.mem_neighborFinset, SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj]
          constructor
          · rintro (h | h)
            · exact (hvC (hMC_supp v w h).1).elim
            · exact h
          · exact Or.inr
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hN]
      have hM_deg_le1 : ∀ v : W, M.degree v ≤ 1 := by
        intro v
        by_cases hvC : v ∈ C
        · rw [hM_deg_C v hvC]; exact hMC_deg_le1 v
        · by_cases hvS' : v ∈ S'
          · rw [hM_deg_S' v hvS']; exact hM'deg v
          · have hN : M.neighborFinset v = ∅ := by
              ext w; simp only [M, SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, notMem_empty, iff_false]
              rintro (h | h)
              · exact hvC (hMC_supp v w h).1
              · exact hvS' (hM'supp v w h).1
            rw [← card_neighborFinset_eq_degree, hN, card_empty]; omega
      have hS_split : S = C ∪ S' := (Finset.union_sdiff_of_subset hC_sub_S).symm
      have hdisjCS' : Disjoint C S' := disjoint_sdiff
      have hM_sum : 6 * S.card ≤ 7 * ∑ v ∈ S, M.degree v := by
        rw [hS_split, card_union_of_disjoint hdisjCS', Finset.sum_union hdisjCS']
        have hs1 : ∑ v ∈ C, M.degree v = ∑ v ∈ C, MC.degree v :=
          Finset.sum_congr rfl (fun v hv => hM_deg_C v hv)
        have hs2 : ∑ v ∈ S', M.degree v = ∑ v ∈ S', M'.degree v :=
          Finset.sum_congr rfl (fun v hv => hM_deg_S' v hv)
        rw [hs1, hs2, hC_card]
        omega
      exact ⟨M, inferInstance, hM_le, hM_supp, hM_deg_le1, hM_sum⟩

/-- In the bowtie-free all-triangle branch (`H1`), contracting the disjoint triangles yields
a 6-regular girth-5 quotient `Q` on `m` vertices (`3 * m = |W|`), and taking a maximum-size
matching inside the 2-regular non-triangle subgraph `U` projects to a spanning subcubic
subgraph `QM ≤ Q` with `18 * m ≤ 7 * ∑ v, QM.degree v` that forbids EVERY cycle length
`r ≥ 3` whose lifted interval `[2*r, 3*r]` contains a power of 2 (`2^k` with `k ≥ 2`). -/
theorem exists_subcubic_matching_subgraph
    {W : Type*} [Fintype W] [DecidableEq W]
    (H U : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hcard_eq : 3 * m = Fintype.card W)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hU2 : ∀ v : W, U.degree v = 2)
    (hU_sub : ∀ u v, U.Adj u v → H.Adj u v)
    (hU_cross : ∀ u v, U.Adj u v → q u ≠ q v)
    (hQ_adj_U : ∀ i j : Fin m, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ U.Adj u v)
    (hQ_uniq_U : ∀ i j : Fin m, Q.Adj i j →
      ∃! p : W × W, q p.1 = i ∧ q p.2 = j ∧ U.Adj p.1 p.2)
    (hlift_q : ∀ (r : ℕ) (hr : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W), (∀ i, q (x i) = f i) → (∀ i, q (y i) = f i) →
      (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
      ∀ L : ℕ, r + (univ.filter (fun i : Fin r => x i ≠ y i)).card ≤ L →
        L ≤ r + 2 * (univ.filter (fun i : Fin r => x i ≠ y i)).card →
        cycleGraph L ⊑ H)
    (hU6 : ∀ (v : W) (w : U.Walk v v), w.IsCycle → 6 ≤ w.length)
    (hnopow2 : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ H) :
    ∃ (QM : SimpleGraph (Fin m)) (_ : DecidableRel QM.Adj),
      QM ≤ Q ∧
      (∀ v : Fin m, QM.degree v ≤ 3) ∧
      18 * m ≤ 7 * ∑ v : Fin m, QM.degree v ∧
      (∀ r : ℕ, 3 ≤ r → (∃ k : ℕ, 2 ≤ k ∧ 2 * r ≤ 2 ^ k ∧ 2 ^ k ≤ 3 * r) →
        ¬ cycleGraph r ⊑ QM) := by
  classical
  obtain ⟨M, instM, hMleU, _, hMdeg, hMsum⟩ :=
    exists_large_matching_on_closed U hU2 hU6 (Fintype.card W) Finset.univ
      (by simp) (fun _ _ _ _ => mem_univ _)
  let QM : SimpleGraph (Fin m) := {
    Adj := fun i j => i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ M.Adj u v
    symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hM⟩ => ⟨hne.symm, v, u, hv, hu, hM.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  have hQM_le : QM ≤ Q := by
    intro i j ⟨hne, u, v, hu, hv, hM⟩
    exact (hQ_adj_U i j).mpr ⟨hne, u, v, hu, hv, hMleU hM⟩
  have hQM_deg_eq : ∀ i : Fin m, QM.degree i = ∑ u ∈ univ.filter (fun x : W => q x = i), M.degree u := by
    intro i
    let C : Finset W := univ.filter fun x => q x = i
    let active : Finset W := C.filter fun u => M.degree u = 1
    have hact_sum : ∑ u ∈ C, M.degree u = active.card := by
      have hsplit : ∑ u ∈ C, M.degree u = ∑ u ∈ C, if M.degree u = 1 then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hle := hMdeg u
        by_cases h1 : M.degree u = 1
        · simp [h1]
        · have h0 : M.degree u = 0 := by omega
          simp [h0]
      rw [hsplit, Finset.sum_boole, Nat.cast_id]
    rw [hact_sum, ← card_neighborFinset_eq_degree]
    have hM_uniq_nbr : ∀ u ∈ active, ∃ v : W, M.Adj u v := by
      intro u hu
      have h1 : (M.neighborFinset u).card = 1 := by
        rw [card_neighborFinset_eq_degree]; exact (mem_filter.mp hu).2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset u).card)
      exact ⟨v, (M.mem_neighborFinset u v).mp hv⟩
    let mate : W → W := fun u => if h : u ∈ active then Classical.choose (hM_uniq_nbr u h) else u
    have hmate_adj : ∀ u ∈ active, M.Adj u (mate u) := by
      intro u hu; simp only [mate, dif_pos hu]; exact Classical.choose_spec (hM_uniq_nbr u hu)
    have hM_adj_eq : ∀ {u v1 v2 : W}, M.Adj u v1 → M.Adj u v2 → v1 = v2 := by
      intro u v1 v2 h1 h2
      have hle := hMdeg u
      rw [← card_neighborFinset_eq_degree] at hle
      exact Finset.card_le_one.mp hle v1 ((M.mem_neighborFinset u v1).mpr h1)
        v2 ((M.mem_neighborFinset u v2).mpr h2)
    have himg : active.image (fun u => q (mate u)) = QM.neighborFinset i := by
      ext j
      simp only [mem_image, QM.mem_neighborFinset]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hqu : q u = i := (mem_filter.mp (mem_filter.mp hu).1).2
        have hMadj : M.Adj u (mate u) := hmate_adj u hu
        exact ⟨hqu ▸ hU_cross u (mate u) (hMleU hMadj), u, mate u, hqu, rfl, hMadj⟩
      · rintro ⟨hij, u, v, hqu, hqv, hMadj⟩
        have hu1 : M.degree u = 1 := by
          have hpos : 0 < M.degree u := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, (M.mem_neighborFinset u v).mpr hMadj⟩
          have hle := hMdeg u
          omega
        have hu_act : u ∈ active := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ u, hqu⟩, hu1⟩
        have hmv : mate u = v := hM_adj_eq (hmate_adj u hu_act) hMadj
        exact ⟨u, hu_act, hmv.symm ▸ hqv⟩
    have hinj : Set.InjOn (fun u => q (mate u)) (active : Set W) := by
      intro u1 hu1 u2 hu2 heq
      have hqu1 : q u1 = i := (mem_filter.mp (mem_filter.mp hu1).1).2
      have hqu2 : q u2 = i := (mem_filter.mp (mem_filter.mp hu2).1).2
      have hM1 : M.Adj u1 (mate u1) := hmate_adj u1 hu1
      have hM2 : M.Adj u2 (mate u2) := hmate_adj u2 hu2
      have hij : i ≠ q (mate u1) := hqu1 ▸ hU_cross u1 (mate u1) (hMleU hM1)
      have hQij : Q.Adj i (q (mate u1)) :=
        (hQ_adj_U i _).mpr ⟨hij, u1, mate u1, hqu1, rfl, hMleU hM1⟩
      obtain ⟨p, _, hpuniq⟩ := hQ_uniq_U i (q (mate u1)) hQij
      have hp1 : (u1, mate u1) = p := hpuniq (u1, mate u1) ⟨hqu1, rfl, hMleU hM1⟩
      have hp2 : (u2, mate u2) = p := hpuniq (u2, mate u2) ⟨hqu2, heq.symm, hMleU hM2⟩
      exact congrArg Prod.fst (hp1.trans hp2.symm)
    rw [← himg, card_image_of_injOn hinj]
  have hQM_deg_le3 : ∀ i : Fin m, QM.degree i ≤ 3 := by
    intro i
    rw [hQM_deg_eq i]
    calc ∑ u ∈ univ.filter (fun x : W => q x = i), M.degree u
        ≤ ∑ _u ∈ univ.filter (fun x : W => q x = i), 1 := Finset.sum_le_sum (fun u _ => hMdeg u)
      _ = (univ.filter fun x : W => q x = i).card := by rw [sum_const, smul_eq_mul, mul_one]
      _ = 3 := hfiber_card i
  have hQM_sum : 18 * m ≤ 7 * ∑ i : Fin m, QM.degree i := by
    have hsum_eq : ∑ i : Fin m, QM.degree i = ∑ u : W, M.degree u := by
      simp_rw [hQM_deg_eq]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) (fun u => M.degree u)
    rw [hsum_eq]
    rw [Finset.card_univ] at hMsum
    omega
  have hQM_nocyc : ∀ r : ℕ, 3 ≤ r → (∃ k : ℕ, 2 ≤ k ∧ 2 * r ≤ 2 ^ k ∧ 2 ^ k ≤ 3 * r) →
      ¬ cycleGraph r ⊑ QM := by
    rintro r hr ⟨k, hk2, hlo, hhi⟩ ⟨emb⟩
    let f : Fin r → Fin m := fun i => emb i
    have hf_inj : Function.Injective f := emb.injective
    have hf_adj : ∀ i : Fin r, QM.Adj (f i) (f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      refine emb.toHom.map_rel ?_
      rw [cycleGraph_adj']
      right
      have h1 : (⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ - i : Fin r).val = 1 := by
        rw [Fin.val_sub]
        simp only
        by_cases hlt : i.val + 1 < r
        · rw [Nat.mod_eq_of_lt hlt]
          have : r - i.val + (i.val + 1) = r + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hi : i.val = r - 1 := by omega
          rw [show i.val + 1 = r by omega, Nat.mod_self, hi]
          have : r - (r - 1) + 0 = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      exact h1
    have hex_edge : ∀ i : Fin r, ∃ p : W × W,
        q p.1 = f i ∧ q p.2 = f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ ∧ M.Adj p.1 p.2 := by
      intro i
      obtain ⟨_, u, v, hu, hv, hM⟩ := hf_adj i
      exact ⟨(u, v), hu, hv, hM⟩
    choose e he1 he2 heM using hex_edge
    let y : Fin r → W := fun i => (e i).1
    let prev : Fin r → Fin r := fun i => ⟨(i.val + r - 1) % r, Nat.mod_lt _ (by omega)⟩
    have hnext_prev : ∀ i : Fin r,
        (⟨((prev i).val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i := by
      intro i
      apply Fin.ext
      dsimp only [prev]
      by_cases hi0 : i.val = 0
      · rw [hi0]; simp [Nat.mod_eq_of_lt (by omega : r - 1 < r), show r - 1 + 1 = r by omega]
      · have h1 : (i.val + r - 1) % r = i.val - 1 := by
          have : i.val + r - 1 = r + (i.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    have hprev_next : ∀ i : Fin r,
        prev ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ = i := by
      intro i
      apply Fin.ext
      dsimp only [prev]
      by_cases hlt : i.val + 1 < r
      · rw [Nat.mod_eq_of_lt hlt]
        have : i.val + 1 + r - 1 = r + i.val := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
      · have hi : i.val = r - 1 := by omega
        rw [show i.val + 1 = r by omega, Nat.mod_self, hi]
        have : 0 + r - 1 = r - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    let x : Fin r → W := fun i => (e (prev i)).2
    have hqx : ∀ i : Fin r, q (x i) = f i := fun i => by
      dsimp only [x]
      rw [he2 (prev i), hnext_prev i]
    have hqy : ∀ i : Fin r, q (y i) = f i := fun i => he1 i
    have hnext : ∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      dsimp only [x, y]
      rw [hprev_next i]
      exact hU_sub _ _ (hMleU (heM i))
    have hall_switch : ∀ i : Fin r, x i ≠ y i := by
      intro i hxy
      have hM1 : M.Adj (x i) (y (prev i)) := (heM (prev i)).symm
      have hM2 : M.Adj (x i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
        rw [hxy]; dsimp only [x, y]; rw [hprev_next i]; exact heM i
      have hle := hMdeg (x i)
      rw [← card_neighborFinset_eq_degree] at hle
      have heq_nbr : y (prev i) = x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ :=
        Finset.card_le_one.mp hle _ ((M.mem_neighborFinset _ _).mpr hM1)
          _ ((M.mem_neighborFinset _ _).mpr hM2)
      have hfq := congrArg q heq_nbr
      rw [hqy (prev i), hqx] at hfq
      have hidx := congrArg Fin.val (hf_inj hfq)
      dsimp only [prev] at hidx
      by_cases hi0 : i.val = 0
      · rw [hi0] at hidx
        simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r),
          Nat.mod_eq_of_lt (by omega : 1 < r)] at hidx
        omega
      · by_cases hlt : i.val + 1 < r
        · have h1 : (i.val + r - 1) % r = i.val - 1 := by
            have : i.val + r - 1 = r + (i.val - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.mod_eq_of_lt hlt] at hidx
          omega
        · have hi : i.val = r - 1 := by omega
          rw [hi] at hidx
          have h1 : (r - 1 + r - 1) % r = r - 2 := by
            have : r - 1 + r - 1 = r + (r - 2) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show r - 1 + 1 = r by omega, Nat.mod_self] at hidx
          omega
    have hs_eq : (univ.filter (fun i : Fin r => x i ≠ y i)).card = r := by
      have hfilt : univ.filter (fun i : Fin r => x i ≠ y i) = univ :=
        Finset.filter_true_of_mem (fun i _ => hall_switch i)
      rw [hfilt, card_univ, Fintype.card_fin]
    exact hnopow2 k hk2 (hlift_q r hr f hf_inj x y hqx hqy hnext (2 ^ k) (by omega) (by omega))
  exact ⟨QM, inferInstance, hQM_le, hQM_deg_le3, hQM_sum, hQM_nocyc⟩

end W2MatchingSubcubicH1

namespace W2MixedQuotient

open SimpleGraph Finset

private theorem no_cycleGraph4_of_hc4
    {W : Type*} {H : SimpleGraph W}
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) :
    ¬ cycleGraph 4 ⊑ H := by
  rintro ⟨f⟩
  have e01 : H.Adj (f 0) (f 1) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e12 : H.Adj (f 1) (f 2) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e23 : H.Adj (f 2) (f 3) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e30 : H.Adj (f 3) (f 0) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  rcases hc4 _ _ _ _ e01 e12 e23 e30 with h | h
  · exact absurd (f.injective h) (by decide)
  · exact absurd (f.injective h) (by decide)

private theorem cycle_copy_of_chain
    {W : Type*} {H : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (L : List W) (hne : L ≠ []) (hlen : L.length = n) (hnd : L.Nodup)
    (hchain : L.IsChain H.Adj)
    (hwrap : H.Adj (L.getLast hne) (L.head hne)) :
    cycleGraph n ⊑ H := by
  let f : Fin n → W := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hval := congrArg Fin.val
      (hinj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext hval
  have hf_step : ∀ i : Fin n,
      H.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [f, hmod]
      exact hchain.getElem i.val (by omega)
    · have hilast : i.val = n - 1 := by omega
      have hmod : (i.val + 1) % n = 0 := by
        rw [show i.val + 1 = n by omega, Nat.mod_self]
      have h1 : f i = L.getLast hne := by
        rw [List.getLast_eq_getElem]
        simp only [f]
        congr 1
        omega
      have h2 : f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = L.head hne := by
        rw [List.head_eq_getElem_zero]
        simp only [f, hmod]
      rw [h1, h2]
      exact hwrap
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rw [cycleGraph_adj'] at hab
  have hsub1 : ∀ x y : Fin n, (x - y).val = 1 → (y.val + 1) % n = x.val := by
    intro x y h
    rcases le_or_gt y x with hle | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hle
      have h2 : y.val ≤ x.val := hle
      have hx := x.isLt
      rw [show y.val + 1 = x.val by omega, Nat.mod_eq_of_lt hx]
    · have h1 := Fin.coe_sub_iff_lt.mpr hgt
      have h2 : x.val < y.val := hgt
      have hy := y.isLt
      have hx0 : x.val = 0 := by omega
      have hy1 : y.val + 1 = n := by omega
      rw [hy1, Nat.mod_self, hx0]
  rcases hab with h | h
  · have hmod := hsub1 a b h
    have hadj := hf_step b
    rw [show (⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a from Fin.ext hmod] at hadj
    exact hadj.symm
  · have hmod := hsub1 b a h
    have hadj := hf_step a
    rw [show (⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b from Fin.ext hmod] at hadj
    exact hadj

private theorem append_chain
    {W : Type*} {H : SimpleGraph W} {L1 L2 : List W}
    (h1 : L1 ≠ []) (h2 : L2 ≠ [])
    (hc1 : L1.IsChain H.Adj) (hc2 : L2.IsChain H.Adj)
    (hedge : H.Adj (L1.getLast h1) (L2.head h2)) :
    (L1 ++ L2).IsChain H.Adj := by
  rw [List.isChain_append]
  refine ⟨hc1, hc2, ?_⟩
  intro a ha b hb
  rw [List.getLast?_eq_some_getLast h1] at ha
  rw [List.head?_eq_some_head h2] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]
  exact hedge

private theorem seg_exists
    {W : Type*} {H : SimpleGraph W} {m : ℕ} {q : W → Fin m}
    (hadj : ∀ {u v : W}, q u = q v → u ≠ v → H.Adj u v)
    (hthird : ∀ {u v : W}, q u = q v → u ≠ v →
      ∃ w : W, q w = q u ∧ w ≠ u ∧ w ≠ v ∧ H.Adj u w ∧ H.Adj w v)
    {i : Fin m} {u v : W} (hu : q u = i) (hv : q v = i) (len : ℕ)
    (hlen : (u = v ∧ len = 1) ∨ (u ≠ v ∧ (len = 2 ∨ len = 3))) :
    ∃ (L : List W) (hne : L ≠ []),
      L.length = len ∧
      L.head hne = u ∧
      L.getLast hne = v ∧
      L.Nodup ∧
      L.IsChain H.Adj ∧
      ∀ x ∈ L, q x = i := by
  rcases hlen with ⟨rfl, rfl⟩ | ⟨huv, rfl | rfl⟩
  · refine ⟨[u], List.cons_ne_nil _ _, rfl, rfl, rfl, List.nodup_singleton u,
      List.isChain_singleton u, ?_⟩
    intro x hx
    rw [List.mem_singleton] at hx
    exact hx ▸ hu
  · refine ⟨[u, v], List.cons_ne_nil _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [huv]
    · exact List.IsChain.cons_cons (hadj (hu.trans hv.symm) huv) (List.isChain_singleton v)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hv
  · obtain ⟨w, hqw, hwu, hwv, huw, hwv_adj⟩ := hthird (hu.trans hv.symm) huv
    refine ⟨[u, w, v], List.cons_ne_nil _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [hwu.symm, huv, hwv]
    · exact List.IsChain.cons_cons huw
        (List.IsChain.cons_cons hwv_adj (List.isChain_singleton v))
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu
      · exact hqw.trans hu
      · exact hv

private theorem cycle_of_three_segs
    {W : Type*} {H : SimpleGraph W} {m : ℕ} {q : W → Fin m}
    {i1 i2 i3 : Fin m} (h12 : i1 ≠ i2) (h23 : i2 ≠ i3) (h31 : i3 ≠ i1)
    {L1 L2 L3 : List W} {l1 l2 l3 : ℕ}
    (hne1 : L1 ≠ []) (hne2 : L2 ≠ []) (hne3 : L3 ≠ [])
    (hlen1 : L1.length = l1) (hlen2 : L2.length = l2) (hlen3 : L3.length = l3)
    (hge3 : 3 ≤ l1 + l2 + l3)
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup) (hnd3 : L3.Nodup)
    (hc1 : L1.IsChain H.Adj) (hc2 : L2.IsChain H.Adj) (hc3 : L3.IsChain H.Adj)
    (hq1 : ∀ x ∈ L1, q x = i1) (hq2 : ∀ x ∈ L2, q x = i2) (hq3 : ∀ x ∈ L3, q x = i3)
    (e12 : H.Adj (L1.getLast hne1) (L2.head hne2))
    (e23 : H.Adj (L2.getLast hne2) (L3.head hne3))
    (e31 : H.Adj (L3.getLast hne3) (L1.head hne1)) :
    cycleGraph (l1 + l2 + l3) ⊑ H := by
  have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
  have hne123 : (L1 ++ L2) ++ L3 ≠ [] := List.append_ne_nil_of_left_ne_nil hne12 _
  have hlen : ((L1 ++ L2) ++ L3).length = l1 + l2 + l3 := by
    simp [hlen1, hlen2, hlen3]
    omega
  have hnd12 : (L1 ++ L2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun x hx1 y hx2 hxy => h12 ?_⟩
    rw [← hq1 x hx1, hxy, hq2 y hx2]
  have hnd123 : ((L1 ++ L2) ++ L3).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd12, hnd3, fun x hx12 y hx3 hxy => ?_⟩
    rw [List.mem_append] at hx12
    rcases hx12 with hx1 | hx2
    · exact h31 ((hq3 y hx3).symm.trans (hxy ▸ hq1 x hx1))
    · exact h23 ((hq2 x hx2).symm.trans (hxy.symm ▸ hq3 y hx3))
  have hc12 : (L1 ++ L2).IsChain H.Adj := append_chain hne1 hne2 hc1 hc2 e12
  have hc123 : ((L1 ++ L2) ++ L3).IsChain H.Adj := by
    refine append_chain hne12 hne3 hc12 hc3 ?_
    rwa [List.getLast_append_of_ne_nil _ hne2]
  have hwrap : H.Adj (((L1 ++ L2) ++ L3).getLast hne123) (((L1 ++ L2) ++ L3).head hne123) := by
    rw [List.getLast_append_of_ne_nil _ hne3, List.head_append_of_ne_nil hne12,
      List.head_append_of_ne_nil hne1]
    exact e31
  exact cycle_copy_of_chain hge3 ((L1 ++ L2) ++ L3) hne123 hlen hnd123 hc123 hwrap

private theorem cycle_of_four_segs
    {W : Type*} {H : SimpleGraph W} {m : ℕ} {q : W → Fin m}
    {i1 i2 i3 i4 : Fin m}
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4)
    {L1 L2 L3 L4 : List W} {l1 l2 l3 l4 : ℕ}
    (hne1 : L1 ≠ []) (hne2 : L2 ≠ []) (hne3 : L3 ≠ []) (hne4 : L4 ≠ [])
    (hlen1 : L1.length = l1) (hlen2 : L2.length = l2)
    (hlen3 : L3.length = l3) (hlen4 : L4.length = l4)
    (hge3 : 3 ≤ l1 + l2 + l3 + l4)
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup) (hnd3 : L3.Nodup) (hnd4 : L4.Nodup)
    (hc1 : L1.IsChain H.Adj) (hc2 : L2.IsChain H.Adj)
    (hc3 : L3.IsChain H.Adj) (hc4_c : L4.IsChain H.Adj)
    (hq1 : ∀ x ∈ L1, q x = i1) (hq2 : ∀ x ∈ L2, q x = i2)
    (hq3 : ∀ x ∈ L3, q x = i3) (hq4 : ∀ x ∈ L4, q x = i4)
    (e12 : H.Adj (L1.getLast hne1) (L2.head hne2))
    (e23 : H.Adj (L2.getLast hne2) (L3.head hne3))
    (e34 : H.Adj (L3.getLast hne3) (L4.head hne4))
    (e41 : H.Adj (L4.getLast hne4) (L1.head hne1)) :
    cycleGraph (l1 + l2 + l3 + l4) ⊑ H := by
  have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
  have hne123 : (L1 ++ L2) ++ L3 ≠ [] := List.append_ne_nil_of_left_ne_nil hne12 _
  have hne1234 : ((L1 ++ L2) ++ L3) ++ L4 ≠ [] := List.append_ne_nil_of_left_ne_nil hne123 _
  have hlen : (((L1 ++ L2) ++ L3) ++ L4).length = l1 + l2 + l3 + l4 := by
    simp [hlen1, hlen2, hlen3, hlen4]
    omega
  have hnd12 : (L1 ++ L2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun x hx1 y hx2 hxy => h12 ?_⟩
    rw [← hq1 x hx1, hxy, hq2 y hx2]
  have hnd123 : ((L1 ++ L2) ++ L3).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd12, hnd3, fun x hx12 y hx3 hxy => ?_⟩
    rw [List.mem_append] at hx12
    rcases hx12 with hx1 | hx2
    · exact h13 ((hq1 x hx1).symm.trans (hxy.symm ▸ hq3 y hx3))
    · exact h23 ((hq2 x hx2).symm.trans (hxy.symm ▸ hq3 y hx3))
  have hnd1234 : (((L1 ++ L2) ++ L3) ++ L4).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd123, hnd4, fun x hx123 y hx4 hxy => ?_⟩
    rw [List.mem_append, List.mem_append] at hx123
    rcases hx123 with (hx1 | hx2) | hx3
    · exact h14 ((hq1 x hx1).symm.trans (hxy.symm ▸ hq4 y hx4))
    · exact h24 ((hq2 x hx2).symm.trans (hxy.symm ▸ hq4 y hx4))
    · exact h34 ((hq3 x hx3).symm.trans (hxy.symm ▸ hq4 y hx4))
  have hc12 : (L1 ++ L2).IsChain H.Adj := append_chain hne1 hne2 hc1 hc2 e12
  have hc123 : ((L1 ++ L2) ++ L3).IsChain H.Adj := by
    refine append_chain hne12 hne3 hc12 hc3 ?_
    rwa [List.getLast_append_of_ne_nil _ hne2]
  have hc1234 : (((L1 ++ L2) ++ L3) ++ L4).IsChain H.Adj := by
    refine append_chain hne123 hne4 hc123 hc4_c ?_
    rwa [List.getLast_append_of_ne_nil _ hne3]
  have hwrap : H.Adj ((((L1 ++ L2) ++ L3) ++ L4).getLast hne1234)
      ((((L1 ++ L2) ++ L3) ++ L4).head hne1234) := by
    rw [List.getLast_append_of_ne_nil _ hne4, List.head_append_of_ne_nil hne123,
      List.head_append_of_ne_nil hne12, List.head_append_of_ne_nil hne1]
    exact e41
  exact cycle_copy_of_chain hge3 (((L1 ++ L2) ++ L3) ++ L4) hne1234 hlen hnd1234 hc1234 hwrap

private theorem reachable_map_quotient
    {W : Type*} {H : SimpleGraph W} {m : ℕ} {Q : SimpleGraph (Fin m)}
    (q : W → Fin m)
    (hstep : ∀ u v : W, H.Adj u v → q u = q v ∨ Q.Adj (q u) (q v))
    {u v : W} (h : H.Reachable u v) : Q.Reachable (q u) (q v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hstep a b hab with heq | hadj
    · rwa [heq]
    · exact hadj.reachable.trans ih

private theorem girth5_mixed_card_ge_25
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (hdeg : ∀ v : Fin m, Q.degree v = 4 ∨ Q.degree v = 6)
    (h6 : ∃ v : Fin m, Q.degree v = 6)
    (htri : ∀ a b c : Fin m, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc4 : ∀ a x b y : Fin m, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y) :
    25 ≤ m := by
  classical
  obtain ⟨v0, hv0⟩ := h6
  let N1 := Q.neighborFinset v0
  have hN1 : N1.card = 6 := by rw [card_neighborFinset_eq_degree, hv0]
  have hv0N : v0 ∉ N1 := by simp [N1, mem_neighborFinset]
  let B := insert v0 N1
  have hB : B.card = 7 := by rw [card_insert_of_notMem hv0N, hN1]
  let E : Fin m → Finset (Fin m) := fun u => Q.neighborFinset u \ B
  have hE : ∀ u ∈ N1, 3 ≤ (E u).card := by
    intro u hu
    have hv0u : Q.Adj v0 u := (Q.mem_neighborFinset v0 u).mp hu
    have honly : Q.neighborFinset u ∩ B = {v0} := by
      ext w
      simp only [B, mem_inter, Q.mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨huw, rfl | hwN1⟩
        · rfl
        · exfalso
          exact htri v0 u w hv0u huw ((Q.mem_neighborFinset v0 w).mp hwN1).symm
      · rintro rfl
        exact ⟨hv0u.symm, Or.inl rfl⟩
    have hadd := card_inter_add_card_sdiff (Q.neighborFinset u) B
    dsimp [E]
    rw [honly, card_singleton, card_neighborFinset_eq_degree] at hadd
    rcases hdeg u with hd | hd <;> omega
  have hdisj : (N1 : Set (Fin m)).PairwiseDisjoint E := by
    intro u1 hu1 u2 hu2 hne12
    change Disjoint (E u1) (E u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hu1w := (Q.mem_neighborFinset u1 w).mp h1.1
    have hu2w := (Q.mem_neighborFinset u2 w).mp h2.1
    have hv1 := (Q.mem_neighborFinset v0 u1).mp hu1
    have hv2 := (Q.mem_neighborFinset v0 u2).mp hu2
    rcases hc4 v0 u1 w u2 hv1 hu1w hu2w.symm hv2.symm with h | h
    · exact h2.2 (h ▸ mem_insert_self _ _)
    · exact hne12 h
  have hdisjB : Disjoint B (N1.biUnion E) := by
    rw [Finset.disjoint_right]
    intro w hwU hwB
    obtain ⟨u, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwB
  have hsum : 18 ≤ (N1.biUnion E).card := by
    rw [card_biUnion hdisj]
    calc 18 = ∑ _u ∈ N1, 3 := by rw [sum_const, hN1]; rfl
      _ ≤ ∑ u ∈ N1, (E u).card := sum_le_sum hE
  have hle : (B ∪ N1.biUnion E).card ≤ m := by
    simpa [Fintype.card_fin] using card_le_univ (B ∪ N1.biUnion E)
  rw [card_union_of_disjoint hdisjB, hB] at hle
  omega

/-- Contracting all pairwise vertex-disjoint triangles in a connected 4-regular
`C₄, C₅, C₈`-free bowtie-free mixed graph (containing both a triangle and a
triangle-free vertex) yields a connected girth-at-least-5 quotient graph `Q`
on `m ≥ 25` vertices with degrees in `{4, 6}`, `3 * |deg=6| + |deg=4| = |W|`,
and no 5-cycle contained in the degree-4 vertices. -/
theorem exists_mixed_quotient_girth_five
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ SimpleGraph.cycleGraph 5 ⊑ H)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (hno_bow : ∀ v a b c d : W,
      H.Adj v a → H.Adj v b → H.Adj a b →
      H.Adj v c → H.Adj v d → H.Adj c d →
      (c = a ∧ d = b) ∨ (c = b ∧ d = a))
    (htri : ∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)
    (htfv : ∃ v : W, ∀ a b : W, H.Adj v a → H.Adj v b → ¬ H.Adj a b) :
    ∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj),
      25 ≤ m ∧
      Q.Connected ∧
      (∀ v : Fin m, Q.degree v = 4 ∨ Q.degree v = 6) ∧
      (∃ v : Fin m, Q.degree v = 6) ∧
      (∃ v : Fin m, Q.degree v = 4) ∧
      3 * (univ.filter fun v : Fin m => Q.degree v = 6).card +
        (univ.filter fun v : Fin m => Q.degree v = 4).card = Fintype.card W ∧
      (∀ a b c : Fin m, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a) ∧
      (∀ a x b y : Fin m, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y) ∧
      (∀ v0 v1 v2 v3 v4 : Fin m, [v0, v1, v2, v3, v4].Nodup →
        Q.Adj v0 v1 → Q.Adj v1 v2 → Q.Adj v2 v3 → Q.Adj v3 v4 → Q.Adj v4 v0 →
        Q.degree v0 = 6 ∨ Q.degree v1 = 6 ∨ Q.degree v2 = 6 ∨ Q.degree v3 = 6 ∨ Q.degree v4 = 6) := by
  classical
  have hno4 : ¬ cycleGraph 4 ⊑ H := no_cycleGraph4_of_hc4 hc4
  let rel : W → W → Prop := fun u v => u = v ∨ (H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
    · rintro u v (rfl | ⟨huv, w, huw, hwv⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨huv.symm, w, hwv.symm, huw.symm⟩
    · rintro u v z huv hvz
      rcases huv with rfl | ⟨huv_adj, w1, huw1, hw1v⟩
      · exact hvz
      · rcases hvz with rfl | ⟨hvz_adj, w2, hvw2, hw2z⟩
        · exact Or.inr ⟨huv_adj, w1, huw1, hw1v⟩
        · by_cases huz : u = z
          · exact Or.inl huz
          · rcases hno_bow v u w1 z w2 huv_adj.symm hw1v.symm huw1 hvz_adj hvw2 hw2z.symm with
              ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact (huz rfl).elim
            · exact Or.inr ⟨huw1, v, huv_adj, hw1v.symm⟩
  let st : Setoid W := ⟨rel, hrel_equiv⟩
  let Q0 := Quotient st
  let m : ℕ := Fintype.card Q0
  let e : Q0 ≃ Fin m := Fintype.equivFin Q0
  let q : W → Fin m := fun u => e (Quotient.mk st u)
  have hq_iff : ∀ u v : W, q u = q v ↔ rel u v := by
    intro u v
    constructor
    · intro h
      exact Quotient.exact (e.injective h)
    · intro h
      exact congrArg e (Quotient.sound h)
  have hq_surj : Function.Surjective q := e.surjective.comp Quotient.mk_surjective
  have hclass_adj : ∀ {u v : W}, q u = q v → u ≠ v → H.Adj u v := by
    intro u v hq huv
    rcases (hq_iff u v).mp hq with rfl | ⟨hadj, _⟩
    · exact (huv rfl).elim
    · exact hadj
  have hclass_third : ∀ {u v : W}, q u = q v → u ≠ v →
      ∃ w : W, q w = q u ∧ w ≠ u ∧ w ≠ v ∧ H.Adj u w ∧ H.Adj w v := by
    intro u v hq huv
    rcases (hq_iff u v).mp hq with rfl | ⟨hadj, w, huw, hwv⟩
    · exact (huv rfl).elim
    · refine ⟨w, ?_, (H.ne_of_adj huw).symm, H.ne_of_adj hwv, huw, hwv⟩
      exact (hq_iff w u).mpr (Or.inr ⟨huw.symm, v, hwv, hadj.symm⟩)
  have htri_same : ∀ {u v w : W}, H.Adj u v → H.Adj v w → H.Adj w u → q u = q v := by
    intro u v w huv hvw hwu
    exact (hq_iff u v).mpr (Or.inr ⟨huv, w, hwu.symm, hvw.symm⟩)
  have hfiber_dich : ∀ i : Fin m,
      (univ.filter fun x : W => q x = i).card = 1 ∨
      (univ.filter fun x : W => q x = i).card = 3 := by
    intro i
    obtain ⟨u, rfl⟩ := hq_surj i
    by_cases htu : ∃ a b : W, H.Adj u a ∧ H.Adj u b ∧ H.Adj a b
    · right
      obtain ⟨a, b, hua, hub, hab⟩ := htu
      have hset : (univ.filter fun x : W => q x = q u) = {u, a, b} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        rw [eq_comm, hq_iff u x]
        constructor
        · rintro (rfl | ⟨hux, w, huw, hwx⟩)
          · exact Or.inl rfl
          · rcases hno_bow u a b x w hua hub hab hux huw hwx.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨hua, b, hub, hab.symm⟩
          · exact Or.inr ⟨hub, a, hua, hab⟩
      rw [hset]
      have hua_ne : u ≠ a := H.ne_of_adj hua
      have hub_ne : u ≠ b := H.ne_of_adj hub
      have hab_ne : a ≠ b := H.ne_of_adj hab
      rw [card_insert_of_notMem (by simp [hua_ne, hub_ne]),
        card_insert_of_notMem (by simp [hab_ne]), card_singleton]
    · left
      have hset : (univ.filter fun x : W => q x = q u) = {u} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        rw [eq_comm, hq_iff u x]
        constructor
        · rintro (rfl | ⟨hux, w, huw, hwx⟩)
          · rfl
          · exact (htu ⟨x, w, hux, huw, hwx.symm⟩).elim
        · rintro rfl
          exact Or.inl rfl
      rw [hset, card_singleton]
  let Q : SimpleGraph (Fin m) := {
    Adj := fun i j => i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ H.Adj u v
    symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ => ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  have hedge_uniq : ∀ {i j : Fin m}, i ≠ j → ∀ {u1 u2 v1 v2 : W},
      q u1 = i → q u2 = i → q v1 = j → q v2 = j →
      H.Adj u1 v1 → H.Adj u2 v2 → u1 = u2 ∧ v1 = v2 := by
    intro i j hij u1 u2 v1 v2 hu1 hu2 hv1 hv2 e1 e2
    by_cases hu : u1 = u2
    · subst hu
      refine ⟨rfl, ?_⟩
      by_contra hv
      have hv_adj : H.Adj v1 v2 := hclass_adj (hv1.trans hv2.symm) hv
      have hsame : q u1 = q v1 := htri_same e1 hv_adj e2.symm
      exact hij (hu1.symm.trans (hsame.trans hv1))
    · by_cases hv : v1 = v2
      · subst hv
        exfalso
        have hu_adj : H.Adj u1 u2 := hclass_adj (hu1.trans hu2.symm) hu
        have hsame : q u1 = q v1 := htri_same e1 e2.symm hu_adj.symm
        exact hij (hu1.symm.trans (hsame.trans hv1))
      · exfalso
        have hu_adj : H.Adj u1 u2 := hclass_adj (hu1.trans hu2.symm) hu
        have hv_adj : H.Adj v1 v2 := hclass_adj (hv1.trans hv2.symm) hv
        rcases hc4 u1 u2 v2 v1 hu_adj e2 hv_adj.symm e1.symm with h | h
        · exact hij (hu1.symm.trans ((congrArg q h).trans hv2))
        · exact hij (hu2.symm.trans ((congrArg q h).trans hv1))
  have hQ_deg_of_fiber : ∀ i : Fin m,
      ((univ.filter fun x : W => q x = i).card = 1 → Q.degree i = 4) ∧
      ((univ.filter fun x : W => q x = i).card = 3 → Q.degree i = 6) := by
    intro i
    let C : Finset W := univ.filter fun x => q x = i
    let E := C.sigma fun x => (H.neighborFinset x) \ C
    let f : (Σ _x : W, W) → Fin m := fun p => q p.2
    have hE_inj : Set.InjOn f (E : Set _) := by
      rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      change q y1 = q y2 at heq
      simp only [E, C, mem_coe, mem_sigma, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_neighborFinset] at h1 h2
      have hij : i ≠ q y1 := fun h => h1.2.2 h.symm
      obtain ⟨rfl, rfl⟩ := hedge_uniq hij h1.1 h2.1 rfl heq.symm h1.2.1 h2.2.1
      rfl
    have hE_img : E.image f = Q.neighborFinset i := by
      ext j
      simp only [mem_image, mem_sigma, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_neighborFinset, E, C, f]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hxy, hyi⟩, rfl⟩
        exact ⟨fun h => hyi h.symm, x, y, hx, rfl, hxy⟩
      · rintro ⟨hij, x, y, hx, rfl, hxy⟩
        exact ⟨⟨x, y⟩, ⟨hx, hxy, hij.symm⟩, rfl⟩
    have hdeg_eq : Q.degree i = E.card := by
      rw [← card_neighborFinset_eq_degree, ← hE_img, card_image_of_injOn hE_inj]
    have hterm_general : ∀ x ∈ C, ((H.neighborFinset x) \ C).card = 5 - C.card := by
      intro x hx
      have hqx : q x = i := (mem_filter.mp hx).2
      have hsub : C.erase x ⊆ H.neighborFinset x := by
        intro y hy
        obtain ⟨hyx, hyC⟩ := mem_erase.mp hy
        have hqy : q y = i := (mem_filter.mp hyC).2
        exact (mem_neighborFinset H x y).2 (hclass_adj (hqx.trans hqy.symm) hyx.symm)
      have hsdiff : (H.neighborFinset x) \ C = (H.neighborFinset x) \ (C.erase x) := by
        ext y
        simp only [mem_sdiff, mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨hxy, hyC⟩
          exact ⟨hxy, fun ⟨_, h⟩ => hyC h⟩
        · rintro ⟨hxy, hnot⟩
          exact ⟨hxy, fun hyC => hnot ⟨(H.ne_of_adj hxy).symm, hyC⟩⟩
      rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
        h4 x, card_erase_of_mem hx]
      have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    constructor
    · intro hC1
      rw [hdeg_eq, card_sigma]
      have hsum : ∑ x ∈ C, ((H.neighborFinset x) \ C).card = ∑ _x ∈ C, 4 :=
        Finset.sum_congr rfl (fun x hx => by rw [hterm_general x hx, hC1])
      rw [hsum, sum_const, hC1, smul_eq_mul]
    · intro hC3
      rw [hdeg_eq, card_sigma]
      have hsum : ∑ x ∈ C, ((H.neighborFinset x) \ C).card = ∑ _x ∈ C, 2 :=
        Finset.sum_congr rfl (fun x hx => by rw [hterm_general x hx, hC3])
      rw [hsum, sum_const, hC3, smul_eq_mul]
  have hQ_deg : ∀ i : Fin m, Q.degree i = 4 ∨ Q.degree i = 6 := by
    intro i
    rcases hfiber_dich i with h1 | h3
    · exact Or.inl ((hQ_deg_of_fiber i).1 h1)
    · exact Or.inr ((hQ_deg_of_fiber i).2 h3)
  have hfiber_iff_deg6 : ∀ i : Fin m,
      Q.degree i = 6 ↔ (univ.filter fun x : W => q x = i).card = 3 := by
    intro i
    constructor
    · intro hd
      rcases hfiber_dich i with h1 | h3
      · have := (hQ_deg_of_fiber i).1 h1; omega
      · exact h3
    · exact (hQ_deg_of_fiber i).2
  have hfiber_iff_deg4 : ∀ i : Fin m,
      Q.degree i = 4 ↔ (univ.filter fun x : W => q x = i).card = 1 := by
    intro i
    constructor
    · intro hd
      rcases hfiber_dich i with h1 | h3
      · exact h1
      · have := (hQ_deg_of_fiber i).2 h3; omega
    · exact (hQ_deg_of_fiber i).1
  have hQ_has6 : ∃ i : Fin m, Q.degree i = 6 := by
    obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
    refine ⟨q a, (hfiber_iff_deg6 (q a)).2 ?_⟩
    rcases hfiber_dich (q a) with h1 | h3
    · exfalso
      have ha : a ∈ univ.filter fun x : W => q x = q a := by simp
      have hb : b ∈ univ.filter fun x : W => q x = q a := by
        simp [eq_comm, htri_same hab hbc hca]
      have heq : a = b := Finset.card_le_one.mp (by omega) a ha b hb
      exact H.ne_of_adj hab heq
    · exact h3
  have hQ_has4 : ∃ i : Fin m, Q.degree i = 4 := by
    obtain ⟨v, hv⟩ := htfv
    refine ⟨q v, (hfiber_iff_deg4 (q v)).2 ?_⟩
    have hset : (univ.filter fun x : W => q x = q v) = {v} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [eq_comm, hq_iff v x]
      constructor
      · rintro (rfl | ⟨hvx, w, hvw, hwx⟩)
        · rfl
        · exact (hv x w hvx hvw hwx.symm).elim
      · rintro rfl
        exact Or.inl rfl
    rw [hset, card_singleton]
  have hQ_conn : Q.Connected := by
    have hneQ : Nonempty (Fin m) := by
      obtain ⟨i, _⟩ := hQ_has6
      exact ⟨i⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨u, rfl⟩ := hq_surj i
    obtain ⟨v, rfl⟩ := hq_surj j
    exact reachable_map_quotient q (fun a b hab => by
      by_cases heq : q a = q b
      · exact Or.inl heq
      · exact Or.inr ⟨heq, a, b, rfl, rfl, hab⟩) (hconn u v)
  have hcard_eq :
      3 * (univ.filter fun v : Fin m => Q.degree v = 6).card +
        (univ.filter fun v : Fin m => Q.degree v = 4).card = Fintype.card W := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := q) (s := (univ : Finset W)) (t := (univ : Finset (Fin m)))
      (fun _ _ => mem_univ _)
    rw [Finset.card_univ] at hsum
    have hpart : (univ : Finset (Fin m)) =
        (univ.filter fun v : Fin m => Q.degree v = 6) ∪
        (univ.filter fun v : Fin m => Q.degree v = 4) := by
      ext v
      simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
      rcases hQ_deg v with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hdisj64 : Disjoint (univ.filter fun v : Fin m => Q.degree v = 6)
        (univ.filter fun v : Fin m => Q.degree v = 4) := by
      rw [Finset.disjoint_left]
      intro v hv6 hv4
      have h6 := (mem_filter.mp hv6).2
      have h4' := (mem_filter.mp hv4).2
      omega
    have hs6 : ∑ i ∈ univ.filter (fun v : Fin m => Q.degree v = 6),
        (univ.filter fun x : W => q x = i).card =
        3 * (univ.filter fun v : Fin m => Q.degree v = 6).card := by
      rw [Finset.sum_congr rfl (fun i hi => (hfiber_iff_deg6 i).1 (mem_filter.mp hi).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs4 : ∑ i ∈ univ.filter (fun v : Fin m => Q.degree v = 4),
        (univ.filter fun x : W => q x = i).card =
        (univ.filter fun v : Fin m => Q.degree v = 4).card := by
      rw [Finset.sum_congr rfl (fun i hi => (hfiber_iff_deg4 i).1 (mem_filter.mp hi).2),
        Finset.sum_const, smul_eq_mul, mul_one]
    calc
      3 * (univ.filter fun v : Fin m => Q.degree v = 6).card +
          (univ.filter fun v : Fin m => Q.degree v = 4).card
          = ∑ i ∈ univ.filter (fun v : Fin m => Q.degree v = 6),
              (univ.filter fun x : W => q x = i).card +
            ∑ i ∈ univ.filter (fun v : Fin m => Q.degree v = 4),
              (univ.filter fun x : W => q x = i).card := by rw [hs6, hs4]
      _ = ∑ i ∈ (univ.filter fun v : Fin m => Q.degree v = 6) ∪
              (univ.filter fun v : Fin m => Q.degree v = 4),
              (univ.filter fun x : W => q x = i).card := (Finset.sum_union hdisj64).symm
      _ = ∑ i ∈ (univ : Finset (Fin m)), (univ.filter fun x : W => q x = i).card := by rw [← hpart]
      _ = Fintype.card W := hsum.symm
  have hQ_tri : ∀ i1 i2 i3 : Fin m, Q.Adj i1 i2 → Q.Adj i2 i3 → ¬ Q.Adj i3 i1 := by
    intro i1 i2 i3 h12_q h23_q h31_q
    obtain ⟨h12, a1, b2, ha1, hb2, e12⟩ := h12_q
    obtain ⟨h23, c2, d3, hc2, hd3, e23⟩ := h23_q
    obtain ⟨h31, e3, f1, he3, hf1, e31⟩ := h31_q
    have hseg3 : ∀ l1 l2 l3 : ℕ,
        ((f1 = a1 ∧ l1 = 1) ∨ (f1 ≠ a1 ∧ (l1 = 2 ∨ l1 = 3))) →
        ((b2 = c2 ∧ l2 = 1) ∨ (b2 ≠ c2 ∧ (l2 = 2 ∨ l2 = 3))) →
        ((d3 = e3 ∧ l3 = 1) ∨ (d3 ≠ e3 ∧ (l3 = 2 ∨ l3 = 3))) →
        3 ≤ l1 + l2 + l3 →
        cycleGraph (l1 + l2 + l3) ⊑ H := by
      intro l1 l2 l3 hl1 hl2 hl3 hge3
      obtain ⟨L1, hne1, hlen1, hh1, hl1', hnd1, hch1, hq1⟩ :=
        seg_exists hclass_adj hclass_third hf1 ha1 l1 hl1
      obtain ⟨L2, hne2, hlen2, hh2, hl2', hnd2, hch2, hq2⟩ :=
        seg_exists hclass_adj hclass_third hb2 hc2 l2 hl2
      obtain ⟨L3, hne3, hlen3, hh3, hl3', hnd3, hch3, hq3⟩ :=
        seg_exists hclass_adj hclass_third hd3 he3 l3 hl3
      exact cycle_of_three_segs h12 h23 h31 hne1 hne2 hne3 hlen1 hlen2 hlen3 hge3
        hnd1 hnd2 hnd3 hch1 hch2 hch3 hq1 hq2 hq3
        (by rw [hl1', hh2]; exact e12)
        (by rw [hl2', hh3]; exact e23)
        (by rw [hl3', hh1]; exact e31)
    let k1 : ℕ := if f1 = a1 then 0 else 1
    let k2 : ℕ := if b2 = c2 then 0 else 1
    let k3 : ℕ := if d3 = e3 then 0 else 1
    have hv1 : (f1 = a1 ∧ 1 + k1 = 1) ∨ (f1 ≠ a1 ∧ (1 + k1 = 2 ∨ 1 + k1 = 3)) := by
      by_cases h : f1 = a1 <;> simp [k1, h]
    have hv2 : (b2 = c2 ∧ 1 + k2 = 1) ∨ (b2 ≠ c2 ∧ (1 + k2 = 2 ∨ 1 + k2 = 3)) := by
      by_cases h : b2 = c2 <;> simp [k2, h]
    have hv3 : (d3 = e3 ∧ 1 + k3 = 1) ∨ (d3 ≠ e3 ∧ (1 + k3 = 2 ∨ 1 + k3 = 3)) := by
      by_cases h : d3 = e3 <;> simp [k3, h]
    have hk1 : k1 ≤ 1 := by by_cases h : f1 = a1 <;> simp [k1, h]
    have hk2 : k2 ≤ 1 := by by_cases h : b2 = c2 <;> simp [k2, h]
    have hk3 : k3 ≤ 1 := by by_cases h : d3 = e3 <;> simp [k3, h]
    have hD : k1 + k2 + k3 = 0 ∨ k1 + k2 + k3 = 1 ∨ k1 + k2 + k3 = 2 ∨ k1 + k2 + k3 = 3 := by
      omega
    rcases hD with hD0 | hD1 | hD2 | hD3
    · have eq1 : f1 = a1 := by by_contra h; simp [k1, h] at hD0
      have eq2 : b2 = c2 := by by_contra h; simp [k2, h] at hD0
      have eq3 : d3 = e3 := by by_contra h; simp [k3, h] at hD0
      subst eq1 eq2 eq3
      exact h12 (ha1.symm.trans ((htri_same e12 e23 e31).trans hb2))
    · have hsum : (1 + k1) + (1 + k2) + (1 + k3) = 4 := by omega
      have hcyc := hseg3 (1 + k1) (1 + k2) (1 + k3) hv1 hv2 hv3 (by omega)
      rw [hsum] at hcyc
      exact hno4 hcyc
    · have hsum : (1 + k1) + (1 + k2) + (1 + k3) = 5 := by omega
      have hcyc := hseg3 (1 + k1) (1 + k2) (1 + k3) hv1 hv2 hv3 (by omega)
      rw [hsum] at hcyc
      exact hno5 hcyc
    · have ne1 : f1 ≠ a1 := by intro h; simp [k1, h] at hD3; omega
      have ne2 : b2 ≠ c2 := by intro h; simp [k2, h] at hD3; omega
      have ne3 : d3 ≠ e3 := by intro h; simp [k3, h] at hD3; omega
      exact hno8 (hseg3 3 3 2 (Or.inr ⟨ne1, Or.inr rfl⟩) (Or.inr ⟨ne2, Or.inr rfl⟩)
        (Or.inr ⟨ne3, Or.inl rfl⟩) (by omega))
  have hQ_c4 : ∀ i1 i2 i3 i4 : Fin m,
      Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i4 → Q.Adj i4 i1 → i1 = i3 ∨ i2 = i4 := by
    intro i1 i2 i3 i4 h12_q h23_q h34_q h41_q
    by_contra hnot
    have h13 : i1 ≠ i3 := fun h => hnot (Or.inl h)
    have h24 : i2 ≠ i4 := fun h => hnot (Or.inr h)
    obtain ⟨h12, a1, b2, ha1, hb2, e12⟩ := h12_q
    obtain ⟨h23, c2, d3, hc2, hd3, e23⟩ := h23_q
    obtain ⟨h34, e3, f4, he3, hf4, e34⟩ := h34_q
    obtain ⟨h41, g4, h1, hg4, hh1, e41⟩ := h41_q
    have hseg4 : ∀ l1 l2 l3 l4 : ℕ,
        ((h1 = a1 ∧ l1 = 1) ∨ (h1 ≠ a1 ∧ (l1 = 2 ∨ l1 = 3))) →
        ((b2 = c2 ∧ l2 = 1) ∨ (b2 ≠ c2 ∧ (l2 = 2 ∨ l2 = 3))) →
        ((d3 = e3 ∧ l3 = 1) ∨ (d3 ≠ e3 ∧ (l3 = 2 ∨ l3 = 3))) →
        ((f4 = g4 ∧ l4 = 1) ∨ (f4 ≠ g4 ∧ (l4 = 2 ∨ l4 = 3))) →
        3 ≤ l1 + l2 + l3 + l4 →
        cycleGraph (l1 + l2 + l3 + l4) ⊑ H := by
      intro l1 l2 l3 l4 hl1 hl2 hl3 hl4 hge3
      obtain ⟨L1, hne1, hlen1, hh1', hl1', hnd1, hch1, hq1⟩ :=
        seg_exists hclass_adj hclass_third hh1 ha1 l1 hl1
      obtain ⟨L2, hne2, hlen2, hh2', hl2', hnd2, hch2, hq2⟩ :=
        seg_exists hclass_adj hclass_third hb2 hc2 l2 hl2
      obtain ⟨L3, hne3, hlen3, hh3', hl3', hnd3, hch3, hq3⟩ :=
        seg_exists hclass_adj hclass_third hd3 he3 l3 hl3
      obtain ⟨L4, hne4, hlen4, hh4', hl4', hnd4, hch4, hq4⟩ :=
        seg_exists hclass_adj hclass_third hf4 hg4 l4 hl4
      exact cycle_of_four_segs h12 h13 h41.symm h23 h24 h34
        hne1 hne2 hne3 hne4 hlen1 hlen2 hlen3 hlen4 hge3
        hnd1 hnd2 hnd3 hnd4 hch1 hch2 hch3 hch4 hq1 hq2 hq3 hq4
        (by rw [hl1', hh2']; exact e12)
        (by rw [hl2', hh3']; exact e23)
        (by rw [hl3', hh4']; exact e34)
        (by rw [hl4', hh1']; exact e41)
    let k1 : ℕ := if h1 = a1 then 0 else 1
    let k2 : ℕ := if b2 = c2 then 0 else 1
    let k3 : ℕ := if d3 = e3 then 0 else 1
    let k4 : ℕ := if f4 = g4 then 0 else 1
    have hv1 : (h1 = a1 ∧ 1 + k1 = 1) ∨ (h1 ≠ a1 ∧ (1 + k1 = 2 ∨ 1 + k1 = 3)) := by
      by_cases h : h1 = a1 <;> simp [k1, h]
    have hv2 : (b2 = c2 ∧ 1 + k2 = 1) ∨ (b2 ≠ c2 ∧ (1 + k2 = 2 ∨ 1 + k2 = 3)) := by
      by_cases h : b2 = c2 <;> simp [k2, h]
    have hv3 : (d3 = e3 ∧ 1 + k3 = 1) ∨ (d3 ≠ e3 ∧ (1 + k3 = 2 ∨ 1 + k3 = 3)) := by
      by_cases h : d3 = e3 <;> simp [k3, h]
    have hv4 : (f4 = g4 ∧ 1 + k4 = 1) ∨ (f4 ≠ g4 ∧ (1 + k4 = 2 ∨ 1 + k4 = 3)) := by
      by_cases h : f4 = g4 <;> simp [k4, h]
    have hk1 : k1 ≤ 1 := by by_cases h : h1 = a1 <;> simp [k1, h]
    have hk2 : k2 ≤ 1 := by by_cases h : b2 = c2 <;> simp [k2, h]
    have hk3 : k3 ≤ 1 := by by_cases h : d3 = e3 <;> simp [k3, h]
    have hk4 : k4 ≤ 1 := by by_cases h : f4 = g4 <;> simp [k4, h]
    have hD : k1 + k2 + k3 + k4 = 0 ∨ k1 + k2 + k3 + k4 = 1 ∨
        k1 + k2 + k3 + k4 = 2 ∨ k1 + k2 + k3 + k4 = 3 ∨ k1 + k2 + k3 + k4 = 4 := by
      omega
    rcases hD with hD0 | hD1 | hD2 | hD3 | hD4
    · have hsum : (1 + k1) + (1 + k2) + (1 + k3) + (1 + k4) = 4 := by omega
      have hcyc := hseg4 (1 + k1) (1 + k2) (1 + k3) (1 + k4) hv1 hv2 hv3 hv4 (by omega)
      rw [hsum] at hcyc
      exact hno4 hcyc
    · have hsum : (1 + k1) + (1 + k2) + (1 + k3) + (1 + k4) = 5 := by omega
      have hcyc := hseg4 (1 + k1) (1 + k2) (1 + k3) (1 + k4) hv1 hv2 hv3 hv4 (by omega)
      rw [hsum] at hcyc
      exact hno5 hcyc
    · have hw1 : (h1 = a1 ∧ 1 + 2 * k1 = 1) ∨ (h1 ≠ a1 ∧ (1 + 2 * k1 = 2 ∨ 1 + 2 * k1 = 3)) := by
        by_cases h : h1 = a1 <;> simp [k1, h]
      have hw2 : (b2 = c2 ∧ 1 + 2 * k2 = 1) ∨ (b2 ≠ c2 ∧ (1 + 2 * k2 = 2 ∨ 1 + 2 * k2 = 3)) := by
        by_cases h : b2 = c2 <;> simp [k2, h]
      have hw3 : (d3 = e3 ∧ 1 + 2 * k3 = 1) ∨ (d3 ≠ e3 ∧ (1 + 2 * k3 = 2 ∨ 1 + 2 * k3 = 3)) := by
        by_cases h : d3 = e3 <;> simp [k3, h]
      have hw4 : (f4 = g4 ∧ 1 + 2 * k4 = 1) ∨ (f4 ≠ g4 ∧ (1 + 2 * k4 = 2 ∨ 1 + 2 * k4 = 3)) := by
        by_cases h : f4 = g4 <;> simp [k4, h]
      have hsum : (1 + 2 * k1) + (1 + 2 * k2) + (1 + 2 * k3) + (1 + 2 * k4) = 8 := by omega
      have hcyc := hseg4 (1 + 2 * k1) (1 + 2 * k2) (1 + 2 * k3) (1 + 2 * k4)
        hw1 hw2 hw3 hw4 (by omega)
      rw [hsum] at hcyc
      exact hno8 hcyc
    · by_cases h1eq : h1 = a1
      · have ne2 : b2 ≠ c2 := by intro h; simp [k1, k2, h1eq, h] at hD3; omega
        have ne3 : d3 ≠ e3 := by intro h; simp [k1, k3, h1eq, h] at hD3; omega
        have ne4 : f4 ≠ g4 := by intro h; simp [k1, k4, h1eq, h] at hD3; omega
        exact hno8 (hseg4 1 3 2 2 (Or.inl ⟨h1eq, rfl⟩) (Or.inr ⟨ne2, Or.inr rfl⟩)
          (Or.inr ⟨ne3, Or.inl rfl⟩) (Or.inr ⟨ne4, Or.inl rfl⟩) (by omega))
      · have hk1_eq : k1 = 1 := by simp [k1, h1eq]
        have hsum : 3 + (1 + k2) + (1 + k3) + (1 + k4) = 8 := by omega
        have hcyc := hseg4 3 (1 + k2) (1 + k3) (1 + k4)
          (Or.inr ⟨h1eq, Or.inr rfl⟩) hv2 hv3 hv4 (by omega)
        rw [hsum] at hcyc
        exact hno8 hcyc
    · have ne1 : h1 ≠ a1 := by intro h; simp [k1, h] at hD4; omega
      have ne2 : b2 ≠ c2 := by intro h; simp [k2, h] at hD4; omega
      have ne3 : d3 ≠ e3 := by intro h; simp [k3, h] at hD4; omega
      have ne4 : f4 ≠ g4 := by intro h; simp [k4, h] at hD4; omega
      exact hno8 (hseg4 2 2 2 2 (Or.inr ⟨ne1, Or.inl rfl⟩) (Or.inr ⟨ne2, Or.inl rfl⟩)
        (Or.inr ⟨ne3, Or.inl rfl⟩) (Or.inr ⟨ne4, Or.inl rfl⟩) (by omega))
  have hm_ge25 : 25 ≤ m := girth5_mixed_card_ge_25 Q hQ_deg hQ_has6 hQ_tri hQ_c4
  have hQ_c5_has6 : ∀ v0 v1 v2 v3 v4 : Fin m, [v0, v1, v2, v3, v4].Nodup →
      Q.Adj v0 v1 → Q.Adj v1 v2 → Q.Adj v2 v3 → Q.Adj v3 v4 → Q.Adj v4 v0 →
      Q.degree v0 = 6 ∨ Q.degree v1 = 6 ∨ Q.degree v2 = 6 ∨ Q.degree v3 = 6 ∨ Q.degree v4 = 6 := by
    intro v0 v1 v2 v3 v4 hnd e01 e12 e23 e34 e40
    by_contra hnot
    have hd0 : Q.degree v0 ≠ 6 := fun h => hnot (Or.inl h)
    have hd1 : Q.degree v1 ≠ 6 := fun h => hnot (Or.inr (Or.inl h))
    have hd2 : Q.degree v2 ≠ 6 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
    have hd3 : Q.degree v3 ≠ 6 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hd4 : Q.degree v4 ≠ 6 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hf0 : (univ.filter fun x : W => q x = v0).card = 1 :=
      (hfiber_iff_deg4 v0).1 (Or.resolve_right (hQ_deg v0) hd0)
    have hf1 : (univ.filter fun x : W => q x = v1).card = 1 :=
      (hfiber_iff_deg4 v1).1 (Or.resolve_right (hQ_deg v1) hd1)
    have hf2 : (univ.filter fun x : W => q x = v2).card = 1 :=
      (hfiber_iff_deg4 v2).1 (Or.resolve_right (hQ_deg v2) hd2)
    have hf3 : (univ.filter fun x : W => q x = v3).card = 1 :=
      (hfiber_iff_deg4 v3).1 (Or.resolve_right (hQ_deg v3) hd3)
    have hf4 : (univ.filter fun x : W => q x = v4).card = 1 :=
      (hfiber_iff_deg4 v4).1 (Or.resolve_right (hQ_deg v4) hd4)
    have uniq_fib : ∀ {i : Fin m} {x y : W},
        (univ.filter fun z : W => q z = i).card = 1 → q x = i → q y = i → x = y := by
      intro i x y hc hx hy
      exact Finset.card_le_one.mp (le_of_eq hc) x (by simp [hx]) y (by simp [hy])
    obtain ⟨_, a0, b1, ha0, hb1, he01⟩ := e01
    obtain ⟨_, a1, b2, ha1, hb2, he12⟩ := e12
    obtain ⟨_, a2, b3, ha2, hb3, he23⟩ := e23
    obtain ⟨_, a3, b4, ha3, hb4, he34⟩ := e34
    obtain ⟨_, a4, b0, ha4, hb0, he40⟩ := e40
    have h0 : b0 = a0 := uniq_fib hf0 hb0 ha0
    have h1 : b1 = a1 := uniq_fib hf1 hb1 ha1
    have h2 : b2 = a2 := uniq_fib hf2 hb2 ha2
    have h3 : b3 = a3 := uniq_fib hf3 hb3 ha3
    have h4' : b4 = a4 := uniq_fib hf4 hb4 ha4
    subst h0 h1 h2 h3 h4'
    have hndW : ([b0, b1, b2, b3, b4] : List W).Nodup := by
      have hmap : ([b0, b1, b2, b3, b4].map q) = [v0, v1, v2, v3, v4] := by
        simp [hb0, hb1, hb2, hb3, hb4]
      exact List.Nodup.of_map q (hmap ▸ hnd)
    have hch : ([b0, b1, b2, b3, b4] : List W).IsChain H.Adj :=
      List.IsChain.cons_cons he01
        (List.IsChain.cons_cons he12
          (List.IsChain.cons_cons he23
            (List.IsChain.cons_cons he34 (List.isChain_singleton b4))))
    exact hno5 (cycle_copy_of_chain (by omega) [b0, b1, b2, b3, b4] (by simp) rfl hndW hch he40)
  exact ⟨m, Q, inferInstance, hm_ge25, hQ_conn, hQ_deg, hQ_has6, hQ_has4,
    hcard_eq, hQ_tri, hQ_c4, hQ_c5_has6⟩

/-- In any girth-at-least-5 graph `Q` on `m` vertices with degrees in `{4, 6}`
and `51 ≤ 3 * |deg=6| + |deg=4|`, we must have `29 ≤ m`. -/
theorem girth5_mixed_card_ge_29
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (hdeg : ∀ v : Fin m, Q.degree v = 4 ∨ Q.degree v = 6)
    (htri : ∀ a b c : Fin m, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc4 : ∀ a x b y : Fin m, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y)
    (h51 : 51 ≤ 3 * (univ.filter fun v : Fin m => Q.degree v = 6).card +
      (univ.filter fun v : Fin m => Q.degree v = 4).card) :
    29 ≤ m := by
  classical
  by_contra hlt
  have hm_le28 : m ≤ 28 := by omega
  let A : Finset (Fin m) := univ.filter fun v => Q.degree v = 6
  let B : Finset (Fin m) := univ.filter fun v => Q.degree v = 4
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h6 := (mem_filter.mp hvA).2
    have h4 := (mem_filter.mp hvB).2
    omega
  have hunionAB : A ∪ B = univ := by
    ext v
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases hdeg v with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hAB_sum : A.card + B.card = m := by
    rw [← card_union_of_disjoint hdisjAB, hunionAB, card_univ, Fintype.card_fin]
  have hA_ge12 : 12 ≤ A.card := by
    change 51 ≤ 3 * A.card + B.card at h51
    omega
  have hB_le16 : B.card ≤ 16 := by omega
  have hdeg6_nbr_A_le1 : ∀ x ∈ A, ((Q.neighborFinset x) ∩ A).card ≤ 1 := by
    intro x hxA
    have hx6 : Q.degree x = 6 := (mem_filter.mp hxA).2
    let N1 := Q.neighborFinset x
    have hN1 : N1.card = 6 := by rw [card_neighborFinset_eq_degree, hx6]
    have hxN : x ∉ N1 := by simp [N1, mem_neighborFinset]
    let Ball1 := insert x N1
    have hBall1 : Ball1.card = 7 := by rw [card_insert_of_notMem hxN, hN1]
    let E : Fin m → Finset (Fin m) := fun u => Q.neighborFinset u \ Ball1
    have hE_card : ∀ u ∈ N1, (E u).card = Q.degree u - 1 := by
      intro u hu
      have hxu : Q.Adj x u := (Q.mem_neighborFinset x u).mp hu
      have honly : Q.neighborFinset u ∩ Ball1 = {x} := by
        ext w
        simp only [Ball1, mem_inter, Q.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨huw, rfl | hwN1⟩
          · rfl
          · exact (htri x u w hxu huw ((Q.mem_neighborFinset x w).mp hwN1).symm).elim
        · rintro rfl
          exact ⟨hxu.symm, Or.inl rfl⟩
      have hadd := card_inter_add_card_sdiff (Q.neighborFinset u) Ball1
      dsimp [E]
      rw [honly, card_singleton, card_neighborFinset_eq_degree] at hadd
      omega
    have hdisjE : (N1 : Set (Fin m)).PairwiseDisjoint E := by
      intro u1 hu1 u2 hu2 hne12
      change Disjoint (E u1) (E u2)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := mem_sdiff.mp hw1
      have h2 := mem_sdiff.mp hw2
      rcases hc4 x u1 w u2 ((Q.mem_neighborFinset x u1).mp hu1)
          ((Q.mem_neighborFinset u1 w).mp h1.1)
          ((Q.mem_neighborFinset u2 w).mp h2.1).symm
          ((Q.mem_neighborFinset x u2).mp hu2).symm with h | h
      · exact h2.2 (h ▸ mem_insert_self _ _)
      · exact hne12 h
    have hdisjBall : Disjoint Ball1 (N1.biUnion E) := by
      rw [Finset.disjoint_right]
      intro w hwU hwB
      obtain ⟨u, _, hwE⟩ := mem_biUnion.mp hwU
      exact (mem_sdiff.mp hwE).2 hwB
    have hpartN : N1 = (N1 ∩ A) ∪ (N1 ∩ B) := by
      ext u
      simp only [mem_union, mem_inter]
      constructor
      · intro hu
        have huU : u ∈ A ∪ B := by rw [hunionAB]; exact mem_univ u
        rcases mem_union.mp huU with hA | hB
        · exact Or.inl ⟨hu, hA⟩
        · exact Or.inr ⟨hu, hB⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hdisjNAB : Disjoint (N1 ∩ A) (N1 ∩ B) :=
      Disjoint.mono inter_subset_right inter_subset_right hdisjAB
    have hN1_sum : (N1 ∩ A).card + (N1 ∩ B).card = 6 := by
      rw [← card_union_of_disjoint hdisjNAB, ← hpartN, hN1]
    have hL2_sum : (N1.biUnion E).card = 5 * (N1 ∩ A).card + 3 * (N1 ∩ B).card := by
      rw [card_biUnion hdisjE]
      have hcongr : ∑ u ∈ N1, (E u).card = ∑ u ∈ (N1 ∩ A) ∪ (N1 ∩ B), (E u).card := by
        rw [← hpartN]
      rw [hcongr, Finset.sum_union hdisjNAB]
      have hsA : ∑ u ∈ N1 ∩ A, (E u).card = 5 * (N1 ∩ A).card := by
        have ht : ∀ u ∈ N1 ∩ A, (E u).card = 5 := fun u hu => by
          have h1 := hE_card u (mem_inter.mp hu).1
          have h2 : Q.degree u = 6 := (mem_filter.mp (mem_inter.mp hu).2).2
          omega
        rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm]
      have hsB : ∑ u ∈ N1 ∩ B, (E u).card = 3 * (N1 ∩ B).card := by
        have ht : ∀ u ∈ N1 ∩ B, (E u).card = 3 := fun u hu => by
          have h1 := hE_card u (mem_inter.mp hu).1
          have h2 : Q.degree u = 4 := (mem_filter.mp (mem_inter.mp hu).2).2
          omega
        rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsA, hsB]
    have hle : (Ball1 ∪ N1.biUnion E).card ≤ m := by
      simpa [Fintype.card_fin] using card_le_univ (Ball1 ∪ N1.biUnion E)
    rw [card_union_of_disjoint hdisjBall, hBall1, hL2_sum] at hle
    dsimp only [N1] at hN1_sum hle
    omega
  have hdeg6_nbr_B_ge5 : ∀ x ∈ A, 5 ≤ ((Q.neighborFinset x) ∩ B).card := by
    intro x hxA
    have hx6 : (Q.neighborFinset x).card = 6 := by
      rw [card_neighborFinset_eq_degree]; exact (mem_filter.mp hxA).2
    have hpart : Q.neighborFinset x = (Q.neighborFinset x ∩ A) ∪ (Q.neighborFinset x ∩ B) := by
      ext u
      simp only [mem_union, mem_inter]
      constructor
      · intro hu
        have huU : u ∈ A ∪ B := by rw [hunionAB]; exact mem_univ u
        rcases mem_union.mp huU with hA | hB
        · exact Or.inl ⟨hu, hA⟩
        · exact Or.inr ⟨hu, hB⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hdisj : Disjoint (Q.neighborFinset x ∩ A) (Q.neighborFinset x ∩ B) :=
      Disjoint.mono inter_subset_right inter_subset_right hdisjAB
    have hsum : (Q.neighborFinset x ∩ A).card + (Q.neighborFinset x ∩ B).card = 6 := by
      rw [← card_union_of_disjoint hdisj, ← hpart, hx6]
    have hle1 := hdeg6_nbr_A_le1 x hxA
    omega
  have hdouble :
      ∑ x ∈ A, ((Q.neighborFinset x) ∩ B).card = ∑ b ∈ B, ((Q.neighborFinset b) ∩ A).card := by
    have hL : ∑ x ∈ A, ((Q.neighborFinset x) ∩ B).card =
        ∑ x ∈ A, ∑ b ∈ B, if Q.Adj x b then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_boole]
      congr 1
      ext b
      simp only [mem_inter, Q.mem_neighborFinset, mem_filter]
      tauto
    have hR : ∑ b ∈ B, ((Q.neighborFinset b) ∩ A).card =
        ∑ b ∈ B, ∑ x ∈ A, if Q.Adj x b then 1 else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_boole]
      congr 1
      ext x
      simp only [mem_inter, Q.mem_neighborFinset, mem_filter, Q.adj_comm]
      tauto
    rw [hL, hR, Finset.sum_comm]
  have hsum_ge60 : 60 ≤ ∑ b ∈ B, ((Q.neighborFinset b) ∩ A).card := by
    rw [← hdouble]
    calc 60 ≤ 5 * A.card := by omega
      _ = ∑ _x ∈ A, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ A, ((Q.neighborFinset x) ∩ B).card := Finset.sum_le_sum hdeg6_nbr_B_ge5
  have hex_b0 : ∃ b0 ∈ B, 4 ≤ ((Q.neighborFinset b0) ∩ A).card := by
    by_contra hno
    have hle3 : ∀ b ∈ B, ((Q.neighborFinset b) ∩ A).card ≤ 3 := by
      intro b hb
      by_contra hgt
      exact hno ⟨b, hb, by omega⟩
    have hle48 : ∑ b ∈ B, ((Q.neighborFinset b) ∩ A).card ≤ 48 := by
      calc ∑ b ∈ B, ((Q.neighborFinset b) ∩ A).card
          ≤ ∑ _b ∈ B, 3 := Finset.sum_le_sum hle3
        _ = 3 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 48 := by omega
    omega
  obtain ⟨b0, hb0B, hb0_ge4⟩ := hex_b0
  let N0 := Q.neighborFinset b0 ∩ A
  have hN0_card : N0.card = 4 := by
    have hle4 : N0.card ≤ 4 := by
      calc N0.card ≤ (Q.neighborFinset b0).card := card_le_card inter_subset_left
        _ = Q.degree b0 := card_neighborFinset_eq_degree Q b0
        _ = 4 := (mem_filter.mp hb0B).2
    dsimp only [N0] at hle4 ⊢
    omega
  let F : Fin m → Finset (Fin m) := fun x => ((Q.neighborFinset x) ∩ B).erase b0
  have hF_ge4 : ∀ x ∈ N0, 4 ≤ (F x).card := by
    intro x hx
    have hxA : x ∈ A := (mem_inter.mp hx).2
    have hge5 := hdeg6_nbr_B_ge5 x hxA
    have hb0_mem : b0 ∈ Q.neighborFinset x ∩ B :=
      mem_inter.mpr ⟨(Q.mem_neighborFinset x b0).mpr ((Q.mem_neighborFinset b0 x).mp (mem_inter.mp hx).1).symm, hb0B⟩
    dsimp only [F]
    rw [card_erase_of_mem hb0_mem]
    omega
  have hF_disj : (N0 : Set (Fin m)).PairwiseDisjoint F := by
    intro x1 hx1 x2 hx2 hne12
    change Disjoint (F x1) (F x2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hne_wb0 : w ≠ b0 := (mem_erase.mp hw1).1
    have h1 := (Q.mem_neighborFinset x1 w).mp (mem_inter.mp (mem_erase.mp hw1).2).1
    have h2 := (Q.mem_neighborFinset x2 w).mp (mem_inter.mp (mem_erase.mp hw2).2).1
    have hb1 := (Q.mem_neighborFinset b0 x1).mp (mem_inter.mp hx1).1
    have hb2 := (Q.mem_neighborFinset b0 x2).mp (mem_inter.mp hx2).1
    rcases hc4 b0 x1 w x2 hb1 h1 h2.symm hb2.symm with h | h
    · exact hne_wb0 h.symm
    · exact hne12 h
  have hF_sub : insert b0 (N0.biUnion F) ⊆ B := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hwU
    · exact hb0B
    · obtain ⟨x, _, hwF⟩ := mem_biUnion.mp hwU
      exact (mem_inter.mp (mem_erase.mp hwF).2).2
  have hb0_not_in : b0 ∉ N0.biUnion F := by
    intro h
    obtain ⟨x, _, hwF⟩ := mem_biUnion.mp h
    exact (mem_erase.mp hwF).1 rfl
  have hB_ge17 : 17 ≤ B.card := by
    have h1 : 16 ≤ (N0.biUnion F).card := by
      rw [card_biUnion hF_disj]
      calc 16 = ∑ _x ∈ N0, 4 := by rw [Finset.sum_const, hN0_card]; rfl
        _ ≤ ∑ x ∈ N0, (F x).card := Finset.sum_le_sum hF_ge4
    have h2 := card_le_card hF_sub
    rw [card_insert_of_notMem hb0_not_in] at h2
    omega
  omega

end W2MixedQuotient

namespace W2CactusQuotient

open SimpleGraph Finset

private lemma exists_pow2_in_interval :
    ∀ a : ℕ, 3 ≤ a → ∃ k : ℕ, 2 ≤ k ∧ a ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * a - 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases h4 : a ≤ 4
    · exact ⟨2, le_rfl, by omega, by omega⟩
    · have hhalf_ge : 3 ≤ (a + 1) / 2 := by omega
      have hhalf_lt : (a + 1) / 2 < a := by omega
      obtain ⟨k, hk2, hlo, hhi⟩ := ih ((a + 1) / 2) hhalf_lt hhalf_ge
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega

private theorem cycle_copy_of_chain
    {W : Type*} {H : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (L : List W) (hne : L ≠ []) (hlen : L.length = n) (hnd : L.Nodup)
    (hchain : L.IsChain H.Adj)
    (hwrap : H.Adj (L.getLast hne) (L.head hne)) :
    cycleGraph n ⊑ H := by
  let f : Fin n → W := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hval := congrArg Fin.val
      (hinj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext hval
  have hf_step : ∀ i : Fin n,
      H.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [f, hmod]
      exact hchain.getElem i.val (by omega)
    · have hilast : i.val = n - 1 := by omega
      have hmod : (i.val + 1) % n = 0 := by
        rw [show i.val + 1 = n by omega, Nat.mod_self]
      have h1 : f i = L.getLast hne := by
        rw [List.getLast_eq_getElem]
        simp only [f]
        congr 1
        omega
      have h2 : f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = L.head hne := by
        rw [List.head_eq_getElem_zero]
        simp only [f, hmod]
      rw [h1, h2]
      exact hwrap
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rw [cycleGraph_adj'] at hab
  have hsub1 : ∀ x y : Fin n, (x - y).val = 1 → (y.val + 1) % n = x.val := by
    intro x y h
    rcases le_or_gt y x with hle | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hle
      have h2 : y.val ≤ x.val := hle
      have hx := x.isLt
      rw [show y.val + 1 = x.val by omega, Nat.mod_eq_of_lt hx]
    · have h1 := Fin.coe_sub_iff_lt.mpr hgt
      have h2 : x.val < y.val := hgt
      have hy := y.isLt
      have hx0 : x.val = 0 := by omega
      have hy1 : y.val + 1 = n := by omega
      rw [hy1, Nat.mod_self, hx0]
  rcases hab with h | h
  · have hmod := hsub1 a b h
    have hadj := hf_step b
    rw [show (⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a from Fin.ext hmod] at hadj
    exact hadj.symm
  · have hmod := hsub1 b a h
    have hadj := hf_step a
    rw [show (⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b from Fin.ext hmod] at hadj
    exact hadj

private lemma list_chain_of_walk
    {W : Type*} {G : SimpleGraph W} {u v : W} (p : G.Walk u v) :
    ∃ (L : List W) (hne : L ≠ []),
      L.head hne = u ∧ L.getLast hne = v ∧ L.IsChain G.Adj := by
  induction p with
  | @nil a =>
    exact ⟨[a], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton a⟩
  | @cons a b c hab q ih =>
    obtain ⟨L, hne, hhead, hlast, hch⟩ := ih
    refine ⟨a :: L, List.cons_ne_nil _ _, rfl, ?_, ?_⟩
    · rw [List.getLast_cons hne]; exact hlast
    · rw [List.isChain_cons]
      refine ⟨?_, hch⟩
      intro x hx
      rw [List.head?_eq_some_head hne] at hx
      rw [← Option.some.inj hx, hhead]
      exact hab

private lemma reachable_of_chain_mem
    {W : Type*} {G : SimpleGraph W} :
    ∀ {L : List W} (hne : L ≠ []), L.IsChain G.Adj →
      ∀ x ∈ L, G.Reachable (L.head hne) x := by
  intro L
  induction L with
  | nil => intro hne; exact (hne rfl).elim
  | cons a t ih =>
    intro _ hch x hx
    simp only [List.head_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact SimpleGraph.Reachable.refl x
    · cases t with
      | nil => exact (List.not_mem_nil hxt).elim
      | cons b t' =>
        rw [List.isChain_cons_cons] at hch
        have hreach := ih (List.cons_ne_nil b t') hch.2 x hxt
        simp only [List.head_cons] at hreach
        exact hch.1.reachable.trans hreach

private lemma isChain_take
    {W : Type*} {R : W → W → Prop} {L : List W} (hch : L.IsChain R) (k : ℕ) :
    (L.take k).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlt2 : i + 1 < L.length := by simp at hi; omega
  simp only [List.getElem_take]
  exact hch.getElem i hlt2

private lemma isChain_drop
    {W : Type*} {R : W → W → Prop} {L : List W} (hch : L.IsChain R) (k : ℕ) :
    (L.drop k).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlt : k + i + 1 < L.length := by simp at hi; omega
  simp only [List.getElem_drop]
  have h := hch.getElem (k + i) hlt
  convert h using 2
  omega

private lemma append_chain_list
    {W : Type*} {R : W → W → Prop} {L1 L2 : List W}
    (h1 : L1 ≠ []) (h2 : L2 ≠ [])
    (hc1 : L1.IsChain R) (hc2 : L2.IsChain R)
    (hedge : R (L1.getLast h1) (L2.head h2)) :
    (L1 ++ L2).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hc1, hc2, ?_⟩
  intro a ha b hb
  rw [List.getLast?_eq_some_getLast h1] at ha
  rw [List.head?_eq_some_head h2] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]
  exact hedge

private lemma take_getLast_eq
    {W : Type*} {L : List W} {i : ℕ} (hi : i < L.length)
    (hne : L.take (i + 1) ≠ []) :
    (L.take (i + 1)).getLast hne = L[i]'hi := by
  rw [List.getLast_eq_getElem, List.getElem_take]
  congr 1
  rw [List.length_take_of_le (by omega)]
  omega

private lemma drop_getLast_eq
    {W : Type*} {L : List W} {j : ℕ} (hj : j < L.length)
    (hne : L.drop j ≠ []) (hneL : L ≠ []) :
    (L.drop j).getLast hne = L.getLast hneL := by
  rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
  congr 1
  rw [List.length_drop]
  omega

private lemma drop_head_eq
    {W : Type*} {L : List W} {j : ℕ} (hj : j < L.length)
    (hne : L.drop j ≠ []) :
    (L.drop j).head hne = L[j]'hj := by
  rw [List.head_eq_getElem_zero, List.getElem_drop]
  congr 1

private lemma take_head_eq
    {W : Type*} {L : List W} {i : ℕ}
    (hne : L.take (i + 1) ≠ []) (hneL : L ≠ []) :
    (L.take (i + 1)).head hne = L.head hneL := by
  rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]

private lemma exists_detour_expanded_chain
    {W : Type*} (H T : SimpleGraph W)
    (hTsub : ∀ a b, T.Adj a b → H.Adj a b)
    (hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {u v : W} (hreach : T.Reachable u v) :
    ∃ r : ℕ, (u ≠ v → 1 ≤ r) ∧ (¬ T.Adj u v → u ≠ v → 2 ≤ r) ∧
      ∀ k : ℕ, k ≤ r →
        ∃ (M : List W) (hne : M ≠ []),
          M.length = r + 1 + k ∧
          M.head hne = u ∧
          M.getLast hne = v ∧
          M.Nodup ∧
          M.IsChain H.Adj ∧
          (∀ x ∈ M, T.Reachable u x) := by
  classical
  have hex : ∃ n : ℕ, ∃ (L : List W) (hne : L ≠ []),
      L.length = n ∧ L.head hne = u ∧ L.getLast hne = v ∧ L.IsChain T.Adj := by
    obtain ⟨p⟩ := hreach
    obtain ⟨L, hne, hh, hl, hch⟩ := list_chain_of_walk p
    exact ⟨L.length, L, hne, rfl, hh, hl, hch⟩
  let n := Nat.find hex
  obtain ⟨L, hne, hlen, hhead, hlast, hch⟩ := Nat.find_spec hex
  have hmin : ∀ (L' : List W) (hne' : L' ≠ []),
      L'.head hne' = u → L'.getLast hne' = v → L'.IsChain T.Adj → n ≤ L'.length := by
    intro L' hne' hh' hl' hch'
    exact Nat.find_min' hex ⟨L', hne', rfl, hh', hl', hch'⟩
  have hn_pos : 1 ≤ n := by
    have : 0 < L.length := List.length_pos_of_ne_nil hne
    omega
  have hnd_lt : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → L[i]'hi ≠ L[j]'hj := by
    intro i j hi hj hlt heq
    let L1 := L.take (i + 1)
    let L2 := L.drop (j + 1)
    have hL1_len : L1.length = i + 1 := List.length_take_of_le (by omega)
    have hL1_ne : L1 ≠ [] := by intro h; rw [h] at hL1_len; simp at hL1_len
    have hL1_head : L1.head hL1_ne = u := (take_head_eq hL1_ne hne).trans hhead
    by_cases hjlast : j + 1 = L.length
    · have hL1_last : L1.getLast hL1_ne = v := by
        rw [take_getLast_eq hi hL1_ne, heq, ← hlast, List.getLast_eq_getElem]
        congr 1; omega
      have hge := hmin L1 hL1_ne hL1_head hL1_last (isChain_take hch (i + 1))
      omega
    · have hj1 : j + 1 < L.length := by omega
      have hL2_len : L2.length = L.length - (j + 1) := List.length_drop
      have hL2_ne : L2 ≠ [] := by intro h; rw [h] at hL2_len; simp at hL2_len; omega
      have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1_ne _
      have hh12 : (L1 ++ L2).head hne12 = u := by
        rw [List.head_append_of_ne_nil hL1_ne]; exact hL1_head
      have hl12 : (L1 ++ L2).getLast hne12 = v := by
        rw [List.getLast_append_of_ne_nil _ hL2_ne]
        exact (drop_getLast_eq hj1 hL2_ne hne).trans hlast
      have hedge : T.Adj (L1.getLast hL1_ne) (L2.head hL2_ne) := by
        rw [take_getLast_eq hi hL1_ne, drop_head_eq hj1 hL2_ne, heq]
        exact hch.getElem j hj1
      have hch12 := append_chain_list hL1_ne hL2_ne (isChain_take hch (i + 1)) (isChain_drop hch (j + 1)) hedge
      have hge := hmin (L1 ++ L2) hne12 hh12 hl12 hch12
      rw [List.length_append, hL1_len, hL2_len] at hge
      omega
  have hnd : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hnd_lt i j hi hj hlt heq).elim
    · rfl
    · exact (hnd_lt j i hj hi hgt heq.symm).elim
  have hno_chord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i + 1 < j → ¬ T.Adj (L[i]'hi) (L[j]'hj) := by
    intro i j hi hj hij hadj
    let L1 := L.take (i + 1)
    let L2 := L.drop j
    have hL1_len : L1.length = i + 1 := List.length_take_of_le (by omega)
    have hL1_ne : L1 ≠ [] := by intro h; rw [h] at hL1_len; simp at hL1_len
    have hL2_len : L2.length = L.length - j := List.length_drop
    have hL2_ne : L2 ≠ [] := by intro h; rw [h] at hL2_len; simp at hL2_len; omega
    have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1_ne _
    have hh12 : (L1 ++ L2).head hne12 = u := by
      rw [List.head_append_of_ne_nil hL1_ne]
      exact (take_head_eq hL1_ne hne).trans hhead
    have hl12 : (L1 ++ L2).getLast hne12 = v := by
      rw [List.getLast_append_of_ne_nil _ hL2_ne]
      exact (drop_getLast_eq hj hL2_ne hne).trans hlast
    have hedge : T.Adj (L1.getLast hL1_ne) (L2.head hL2_ne) := by
      rw [take_getLast_eq hi hL1_ne, drop_head_eq hj hL2_ne]
      exact hadj
    have hch12 := append_chain_list hL1_ne hL2_ne (isChain_take hch (i + 1)) (isChain_drop hch j) hedge
    have hge := hmin (L1 ++ L2) hne12 hh12 hl12 hch12
    rw [List.length_append, hL1_len, hL2_len] at hge
    omega
  let r := n - 1
  have hr_eq : r + 1 = n := by omega
  have hstep : ∀ i : Fin r, T.Adj (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)) :=
    fun i => hch.getElem i.val (by omega)
  have hz_ex : ∀ i : Fin r, ∃ z : W,
      T.Adj (L[i.val]'(by omega)) z ∧ T.Adj z (L[i.val + 1]'(by omega)) :=
    fun i => hTtri _ _ (hstep i)
  choose z hz1 hz2 using hz_ex
  have hz_not_mem : ∀ i : Fin r, z i ∉ L := by
    intro i hmem
    obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp hmem
    have ha1 : T.Adj (L[i.val]'(by omega)) (L[j]'hj) := hzj ▸ hz1 i
    have ha2 : T.Adj (L[j]'hj) (L[i.val + 1]'(by omega)) := hzj ▸ hz2 i
    rcases lt_trichotomy j i.val with hlt | heq | hgt
    · by_cases hji : j + 1 = i.val
      · exact hno_chord j (i.val + 1) hj (by omega) (by omega) ha2
      · exact hno_chord j i.val hj (by omega) (by omega) ha1.symm
    · subst heq; exact T.ne_of_adj ha1 rfl
    · by_cases hji1 : j = i.val + 1
      · subst hji1; exact T.ne_of_adj ha2 rfl
      · exact hno_chord i.val j (by omega) hj (by omega) ha1
  have hz_ne_lt : ∀ i j : Fin r, i.val < j.val → z i ≠ z j := by
    intro i j hlt heq
    by_cases hji : j.val = i.val + 1
    · have hLj_eq : (L[j.val]'(by omega)) = L[i.val + 1]'(by omega) := by congr 1
      have ha1 : H.Adj (L[i.val]'(by omega)) (z i) := hTsub _ _ (hz1 i)
      have ha2 : H.Adj (z i) (L[j.val + 1]'(by omega)) := hTsub _ _ (heq ▸ hz2 j)
      have ha3 : H.Adj (L[j.val + 1]'(by omega)) (L[i.val + 1]'(by omega)) :=
        hTsub _ _ (hLj_eq ▸ (hstep j).symm)
      have ha4 : H.Adj (L[i.val + 1]'(by omega)) (L[i.val]'(by omega)) :=
        hTsub _ _ (hstep i).symm
      rcases hc4 _ _ _ _ ha1 ha2 ha3 ha4 with h | h
      · exact hnd_lt i.val (j.val + 1) (by omega) (by omega) (by omega) h
      · exact H.ne_of_adj (hTsub _ _ (hz2 i)) h
    · let L1 := L.take (i.val + 1)
      let L2 := z i :: L.drop (j.val + 1)
      have hL1_len : L1.length = i.val + 1 := List.length_take_of_le (by omega)
      have hL1_ne : L1 ≠ [] := by intro h; rw [h] at hL1_len; simp at hL1_len
      have hL2_ne : L2 ≠ [] := List.cons_ne_nil _ _
      have hj1 : j.val + 1 < L.length := by omega
      have hdrop_len : (L.drop (j.val + 1)).length = L.length - (j.val + 1) := List.length_drop
      have hdrop_ne : L.drop (j.val + 1) ≠ [] := by
        intro h; rw [h] at hdrop_len; simp at hdrop_len; omega
      have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1_ne _
      have hh12 : (L1 ++ L2).head hne12 = u := by
        rw [List.head_append_of_ne_nil hL1_ne]
        exact (take_head_eq hL1_ne hne).trans hhead
      have hl12 : (L1 ++ L2).getLast hne12 = v := by
        rw [List.getLast_append_of_ne_nil _ hL2_ne, List.getLast_cons hdrop_ne]
        exact (drop_getLast_eq hj1 hdrop_ne hne).trans hlast
      have hch2 : L2.IsChain T.Adj := by
        rw [List.isChain_cons]
        refine ⟨?_, isChain_drop hch (j.val + 1)⟩
        intro x hx
        rw [List.head?_eq_some_head hdrop_ne] at hx
        rw [← Option.some.inj hx, drop_head_eq hj1 hdrop_ne]
        exact heq ▸ hz2 j
      have hedge : T.Adj (L1.getLast hL1_ne) (L2.head hL2_ne) := by
        rw [take_getLast_eq (by omega) hL1_ne]
        exact hz1 i
      have hch12 := append_chain_list hL1_ne hL2_ne (isChain_take hch (i.val + 1)) hch2 hedge
      have hge := hmin (L1 ++ L2) hne12 hh12 hl12 hch12
      rw [List.length_append, List.length_cons, hL1_len, hdrop_len] at hge
      omega
  have hz_inj : Function.Injective z := by
    intro i j heq
    rcases lt_trichotomy i.val j.val with hlt | heqv | hgt
    · exact (hz_ne_lt i j hlt heq).elim
    · exact Fin.ext heqv
    · exact (hz_ne_lt j i hgt heq.symm).elim
  refine ⟨r, ?_, ?_, ?_⟩
  · intro huv
    by_contra hr0
    have hn1 : L.length = 1 := by omega
    have h0 : L.head hne = L[0]'(by omega) := List.head_eq_getElem_zero hne
    have h1 : L.getLast hne = L[0]'(by omega) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    exact huv (hhead.symm.trans (h0.trans (h1.symm.trans hlast)))
  · intro hnoT huv
    by_contra hrlt
    have hr1 : r = 1 := by
      by_contra hrne
      have hn1 : L.length = 1 := by omega
      have h0 : L.head hne = L[0]'(by omega) := List.head_eq_getElem_zero hne
      have h1 : L.getLast hne = L[0]'(by omega) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      exact huv (hhead.symm.trans (h0.trans (h1.symm.trans hlast)))
    have hn2 : L.length = 2 := by omega
    have hu0 : u = L[0]'(by omega) := hhead.symm.trans (List.head_eq_getElem_zero hne)
    have hv1 : v = L[1]'(by omega) := by
      calc v = L.getLast hne := hlast.symm
        _ = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
        _ = L[1]'(by omega) := by congr 1; omega
    have hadj01 : T.Adj (L[0]'(by omega)) (L[1]'(by omega)) := hch.getElem 0 (by omega)
    exact hnoT (by convert hadj01)
  · intro k hk
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin r))) (n := k) (by simpa using hk)
    let block : Fin r → List W := fun i =>
      if i ∈ S then [L[i.val]'(by omega), z i] else [L[i.val]'(by omega)]
    let prefixM : List W := (List.finRange r).flatMap block
    let M : List W := prefixM ++ [L[r]'(by omega)]
    have hM_ne : M ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hM_len : M.length = r + 1 + k := by
      have hpref : prefixM.length = ∑ i : Fin r, (block i).length := by
        dsimp only [prefixM]
        rw [List.length_flatMap, Fin.sum_univ_def]
      have hsum : ∑ i : Fin r, (block i).length = r + S.card := by
        have hterm : ∀ i : Fin r, (block i).length = 1 + if i ∈ S then 1 else 0 := by
          intro i; dsimp only [block]; split_ifs <;> rfl
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      simp only [M, List.length_append, List.length_singleton, hpref, hsum, hScard]
      omega
    have hM_last : M.getLast hM_ne = v := by
      simp only [M, List.getLast_append_singleton]
      calc L[r]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
        _ = L.getLast hne := (List.getLast_eq_getElem hne).symm
        _ = v := hlast
    have hM_mem_block : ∀ x ∈ prefixM,
        (∃ i : Fin r, x = L[i.val]'(by omega)) ∨ (∃ i : Fin r, x = z i) := by
      intro x hx
      obtain ⟨i, _, hxb⟩ := List.mem_flatMap.mp hx
      dsimp only [block] at hxb
      split_ifs at hxb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
        rcases hxb with rfl | rfl
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      · simp only [List.mem_singleton] at hxb
        exact Or.inl ⟨i, hxb⟩
    have hpref_nd : prefixM.Nodup := by
      dsimp only [prefixM]
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro i _
        dsimp only [block]
        split_ifs
        · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          intro heq
          exact hz_not_mem i (heq ▸ List.getElem_mem _)
        · exact List.nodup_singleton _
      · exact (List.nodup_finRange r).pairwise_of_forall_ne (fun i _ j _ hij => by
          intro x hxi hxj
          have hx1 : x = L[i.val]'(by omega) ∨ x = z i := by
            dsimp only [block] at hxi
            split_ifs at hxi <;> simp at hxi <;> tauto
          have hx2 : x = L[j.val]'(by omega) ∨ x = z j := by
            dsimp only [block] at hxj
            split_ifs at hxj <;> simp at hxj <;> tauto
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · have hinj := List.nodup_iff_injective_getElem.mp hnd
            have hv := congrArg Fin.val (hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h)
            simp only at hv
            exact hij (Fin.ext hv)
          · exact hz_not_mem j (h ▸ List.getElem_mem _)
          · exact hz_not_mem i (h.symm ▸ List.getElem_mem _)
          · exact hij (hz_inj h))
    have hM_nd : M.Nodup := by
      rw [List.nodup_append]
      refine ⟨hpref_nd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
      rw [List.mem_singleton] at hy
      subst hy hxy
      rcases hM_mem_block _ hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hv := congrArg Fin.val (hinj (a₁ := ⟨r, by omega⟩) (a₂ := ⟨i.val, by omega⟩) hi)
        simp only at hv
        have hilt := i.isLt
        omega
      · exact hz_not_mem i (hi ▸ List.getElem_mem _)
    have hM_reach : ∀ x ∈ M, T.Reachable u x := by
      intro x hx
      have hLreach : ∀ w ∈ L, T.Reachable u w := fun w hw => hhead ▸ reachable_of_chain_mem hne hch w hw
      rcases List.mem_append.mp hx with hxp | hxs
      · rcases hM_mem_block x hxp with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hLreach _ (List.getElem_mem _)
        · exact (hLreach _ (List.getElem_mem _)).trans (hz1 i).reachable
      · rw [List.mem_singleton] at hxs
        subst hxs
        exact hLreach _ (List.getElem_mem _)
    have haux : ∀ m : ℕ, (hm : m ≤ r) →
        ∃ hne_m : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] ≠ [],
          (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).head hne_m = L[m]'(by omega) ∧
          (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).IsChain H.Adj := by
      intro m hm
      have hgen : ∀ d : ℕ, ∀ m : ℕ, d = r - m → (hm : m ≤ r) →
          ∃ hne_m : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] ≠ [],
            (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).head hne_m = L[m]'(by omega) ∧
            (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).IsChain H.Adj := by
        intro d
        induction d with
        | zero =>
          intro m hd hm
          have hmr : m = r := by omega
          subst hmr
          have hdrop : (List.finRange r).drop r = [] := List.drop_eq_nil_of_le (by simp)
          refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_⟩
          · simp [hdrop]
          · simp [hdrop]
        | succ d ih =>
          intro m hd hm
          have hmlt : m < r := by omega
          obtain ⟨hne_next, hhead_next, hch_next⟩ := ih (m + 1) (by omega) (by omega)
          have hdrop_eq : (List.finRange r).drop m = ⟨m, hmlt⟩ :: (List.finRange r).drop (m + 1) := by
            rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
            simp
          let tailL := ((List.finRange r).drop (m + 1)).flatMap block ++ [L[r]'(by omega)]
          have hfull_eq : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] =
              block ⟨m, hmlt⟩ ++ tailL := by
            rw [hdrop_eq, List.flatMap_cons, List.append_assoc]
          have hne_cur : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] ≠ [] :=
            List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          refine ⟨hne_cur, ?_, ?_⟩
          · have hb_ne : block ⟨m, hmlt⟩ ≠ [] := by
              dsimp only [block]; split_ifs <;> exact List.cons_ne_nil _ _
            have hhead_b : (block ⟨m, hmlt⟩).head hb_ne = L[m]'(by omega) := by
              dsimp only [block]; split_ifs <;> rfl
            calc
              (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).head hne_cur
                  = (block ⟨m, hmlt⟩ ++ tailL).head (List.append_ne_nil_of_left_ne_nil hb_ne _) := by
                congr 1
              _ = (block ⟨m, hmlt⟩).head hb_ne := List.head_append_of_ne_nil hb_ne
              _ = L[m]'(by omega) := hhead_b
          · rw [hfull_eq]
            dsimp only [block]
            split_ifs
            · change (L[m]'(by omega) :: z ⟨m, hmlt⟩ :: tailL).IsChain H.Adj
              rw [List.isChain_cons_cons, List.isChain_cons]
              refine ⟨hTsub _ _ (hz1 ⟨m, hmlt⟩), ?_, hch_next⟩
              intro x hx
              rw [List.head?_eq_some_head hne_next] at hx
              rw [← Option.some.inj hx, hhead_next]
              exact hTsub _ _ (hz2 ⟨m, hmlt⟩)
            · change (L[m]'(by omega) :: tailL).IsChain H.Adj
              rw [List.isChain_cons]
              refine ⟨?_, hch_next⟩
              intro x hx
              rw [List.head?_eq_some_head hne_next] at hx
              rw [← Option.some.inj hx, hhead_next]
              exact hTsub _ _ (hstep ⟨m, hmlt⟩)
      exact hgen (r - m) m rfl hm
    obtain ⟨hne0, hhead0, hchain0⟩ := haux 0 (Nat.zero_le r)
    have hM_head : M.head hM_ne = u := by
      have h1 : M.head hM_ne = L[0]'(by omega) := by simpa [M, prefixM] using hhead0
      rw [h1, ← List.head_eq_getElem_zero hne, hhead]
    have hM_chain : M.IsChain H.Adj := by simpa [M, prefixM] using hchain0
    exact ⟨M, hM_ne, hM_len, hM_head, hM_last, hM_nd, hM_chain, hM_reach⟩

/-- In a `C₄`-free graph with no `2^k`-cycle (`k ≥ 2`), no non-triangle edge (`U`-edge)
can connect two vertices in the same connected component of the triangle-edge subgraph `T`. -/
theorem no_U_edge_within_T_component
    {W : Type*} (H T U : SimpleGraph W)
    (hTdef : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hUdef : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hnopow2 : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ H) :
    ∀ u v : W, T.Reachable u v → ¬ U.Adj u v := by
  intro u v hreach hU
  have hHuv : H.Adj u v := (hUdef u v).1 hU |>.1
  have hnoT : ¬ T.Adj u v := fun hT => ((hUdef u v).1 hU).2 ((hTdef u v).1 hT).2
  have huv : u ≠ v := H.ne_of_adj hHuv
  have hTsub : ∀ a b, T.Adj a b → H.Adj a b := fun a b h => ((hTdef a b).1 h).1
  have hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b := by
    intro a b h
    obtain ⟨hab, z, haz, hzb⟩ := (hTdef a b).1 h
    exact ⟨z, (hTdef a z).2 ⟨haz, b, hab, hzb.symm⟩, (hTdef z b).2 ⟨hzb, a, haz.symm, hab⟩⟩
  obtain ⟨r, _, hr2, hexp⟩ := exists_detour_expanded_chain H T hTsub hTtri hc4 hreach
  have hr_ge2 : 2 ≤ r := hr2 hnoT huv
  obtain ⟨m, hm2, hlo, hhi⟩ := exists_pow2_in_interval (r + 1) (by omega)
  obtain ⟨M, hne, hlen, hh, hl, hnd, hch, _⟩ := hexp (2 ^ m - (r + 1)) (by omega)
  have hlen' : M.length = 2 ^ m := by omega
  have hwrap : H.Adj (M.getLast hne) (M.head hne) := by rw [hl, hh]; exact hHuv.symm
  have hge3 : 3 ≤ 2 ^ m := by
    have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega
  exact hnopow2 m hm2 (cycle_copy_of_chain hge3 M hne hlen' hnd hch hwrap)

/-- In a `C₄`-free graph with no `2^k`-cycle (`k ≥ 2`), at most one non-triangle edge (`U`-edge)
connects any two distinct connected components of `T`. -/
theorem unique_U_edge_between_T_components
    {W : Type*} (H T U : SimpleGraph W)
    (hTdef : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hUdef : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hnopow2 : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ H) :
    ∀ u1 u2 v1 v2 : W,
      ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2 := by
  intro u1 u2 v1 v2 hdisj hu12 hv12 hU1 hU2
  by_contra hnot
  have hH1 : H.Adj u1 v1 := ((hUdef u1 v1).1 hU1).1
  have hH2 : H.Adj u2 v2 := ((hUdef u2 v2).1 hU2).1
  have hTsub : ∀ a b, T.Adj a b → H.Adj a b := fun a b h => ((hTdef a b).1 h).1
  have hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b := by
    intro a b h
    obtain ⟨hab, z, haz, hzb⟩ := (hTdef a b).1 h
    exact ⟨z, (hTdef a z).2 ⟨haz, b, hab, hzb.symm⟩, (hTdef z b).2 ⟨hzb, a, haz.symm, hab⟩⟩
  obtain ⟨r1, hr1_ne, _, hexp1⟩ := exists_detour_expanded_chain H T hTsub hTtri hc4 hu12
  obtain ⟨r2, hr2_ne, _, hexp2⟩ := exists_detour_expanded_chain H T hTsub hTtri hc4 hv12.symm
  have hs_pos : 1 ≤ r1 + r2 := by
    by_cases hu : u1 = u2
    · have hv : v1 ≠ v2 := fun h => hnot ⟨hu, h⟩
      have := hr2_ne hv.symm; omega
    · have := hr1_ne hu; omega
  obtain ⟨m, hm2, hlo, hhi⟩ := exists_pow2_in_interval (r1 + r2 + 2) (by omega)
  let delta := 2 ^ m - (r1 + r2 + 2)
  have hdelta_le : delta ≤ r1 + r2 := by omega
  let k1 := min delta r1
  let k2 := delta - k1
  have hk1 : k1 ≤ r1 := Nat.min_le_right _ _
  have hk2 : k2 ≤ r2 := by omega
  obtain ⟨M1, hne1, hlen1, hh1, hl1, hnd1, hch1, hrch1⟩ := hexp1 k1 hk1
  obtain ⟨M2, hne2, hlen2, hh2, hl2, hnd2, hch2, hrch2⟩ := hexp2 k2 hk2
  have hne12 : M1 ++ M2 ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
  have hlen12 : (M1 ++ M2).length = 2 ^ m := by
    rw [List.length_append, hlen1, hlen2]; omega
  have hnd12 : (M1 ++ M2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun x hx1 y hx2 hxy => ?_⟩
    subst hxy
    exact hdisj ((hrch1 x hx1).trans ((hv12.trans (hrch2 x hx2)).symm))
  have hch12 : (M1 ++ M2).IsChain H.Adj := by
    refine append_chain_list hne1 hne2 hch1 hch2 ?_
    rw [hl1, hh2]; exact hH2
  have hwrap : H.Adj ((M1 ++ M2).getLast hne12) ((M1 ++ M2).head hne12) := by
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1, hl2, hh1]
    exact hH1.symm
  have hge3 : 3 ≤ 2 ^ m := by
    have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega
  exact hnopow2 m hm2 (cycle_copy_of_chain hge3 (M1 ++ M2) hne12 hlen12 hnd12 hch12 hwrap)

end W2CactusQuotient

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H2_R1

open SimpleGraph Finset

private lemma nonbow_of_degT_eq_two {W : Type*} [Fintype W] [DecidableEq W]
    {H T : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (hdeg : T.degree a = 2) :
    ∀ x y : W, H.Adj a x → H.Adj a y → x ≠ b → x ≠ c → y ≠ b → y ≠ c → ¬ H.Adj x y := by
  intro x y hax hay hxb hxc _ _ hxy
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  have hbT : b ∈ T.neighborFinset a := (T.mem_neighborFinset a b).2 ((hT a b).2 ⟨hab, c, hca.symm, hbc.symm⟩)
  have hcT : c ∈ T.neighborFinset a := (T.mem_neighborFinset a c).2 ((hT a c).2 ⟨hca.symm, b, hab, hbc⟩)
  have hxT : x ∈ T.neighborFinset a := (T.mem_neighborFinset a x).2 ((hT a x).2 ⟨hax, y, hay, hxy.symm⟩)
  have hsub : ({x, b, c} : Finset W) ⊆ T.neighborFinset a := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hcard : ({x, b, c} : Finset W).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxb, hxc]), card_pair hbc_ne]
  have hle := card_le_card hsub
  rw [hcard, card_neighborFinset_eq_degree, hdeg] at hle
  omega

private lemma no_bowtie_of_degT_le_two {W : Type*} [Fintype W] [DecidableEq W]
    {H T : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hdeg : ∀ v : W, T.degree v = 0 ∨ T.degree v = 2) :
    ∀ v a b c d : W,
      H.Adj v a → H.Adj v b → H.Adj a b →
      H.Adj v c → H.Adj v d → H.Adj c d →
      (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  intro v a b c d hva hvb hab hvc hvd hcd
  have haT : a ∈ T.neighborFinset v := (T.mem_neighborFinset v a).2 ((hT v a).2 ⟨hva, b, hvb, hab.symm⟩)
  have hbT : b ∈ T.neighborFinset v := (T.mem_neighborFinset v b).2 ((hT v b).2 ⟨hvb, a, hva, hab⟩)
  have hcT : c ∈ T.neighborFinset v := (T.mem_neighborFinset v c).2 ((hT v c).2 ⟨hvc, d, hvd, hcd.symm⟩)
  have hdT : d ∈ T.neighborFinset v := (T.mem_neighborFinset v d).2 ((hT v d).2 ⟨hvd, c, hvc, hcd⟩)
  have hpos : 0 < T.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨a, haT⟩
  have hdeg2 : T.degree v = 2 := (hdeg v).resolve_left (by omega)
  have hsub : ({a, b} : Finset W) ⊆ T.neighborFinset v := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset W).card = (T.neighborFinset v).card := by
    rw [card_pair (H.ne_of_adj hab), card_neighborFinset_eq_degree, hdeg2]
  have heq : ({a, b} : Finset W) = T.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  rw [← heq, mem_insert, mem_singleton] at hcT hdT
  have hcd_ne : c ≠ d := H.ne_of_adj hcd
  rcases hcT with rfl | rfl <;> rcases hdT with rfl | rfl
  · exact (hcd_ne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hcd_ne rfl).elim

private lemma hole_ge_six_and_p5 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ cycleGraph 5 ⊑ H) :
    (∃ (k : ℕ) (f : Fin k → W), 6 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) ∧
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) := by
  obtain ⟨k, f, hk5, hinj, hadj⟩ :=
    W2HoleP5.exists_hole_ge_five (G := H) (fun v => by have := h4 v; omega)
      (W2QuarticTri.no_cycle4_of_quad hc4)
  have hk6 : 6 ≤ k := by
    by_contra hlt
    have hk_eq5 : k = 5 := by omega
    subst hk_eq5
    have hnd5 : ([f 0, f 1, f 2, f 3, f 4] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩,
        ⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩,
        ⟨hinj.ne (by decide), hinj.ne (by decide)⟩, hinj.ne (by decide)⟩
    exact hno5 (W2LeafTriNoC5.cycle5_of_adj hnd5
      ((hadj 0 1).2 (Or.inl rfl)) ((hadj 1 2).2 (Or.inl rfl)) ((hadj 2 3).2 (Or.inl rfl))
      ((hadj 3 4).2 (Or.inl rfl)) ((hadj 4 0).2 (Or.inl rfl)))
  refine ⟨⟨k, f, hk6, hinj, hadj⟩, ?_⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let i3 : Fin k := ⟨3, by omega⟩
  let i4 : Fin k := ⟨4, by omega⟩
  have hstep : ∀ a b : Fin k, a.val + 1 = b.val → H.Adj (f a) (f b) := fun a b h =>
    (hadj a b).2 (Or.inl (by rw [h, Nat.mod_eq_of_lt b.isLt]))
  have hnon : ∀ a b : Fin k, a.val + 2 ≤ b.val → b.val + 1 < k → ¬ H.Adj (f a) (f b) := by
    intro a b h1 h2 h
    rcases (hadj a b).1 h with hm | hm
    · rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
  refine ⟨f i0, f i1, f i2, f i3, f i4, ?_,
    hstep i0 i1 rfl, hstep i1 i2 rfl, hstep i2 i3 rfl, hstep i3 i4 rfl,
    hnon i0 i2 (by simp [i0, i2]) (by simp [i2]; omega),
    hnon i0 i3 (by simp [i0, i3]) (by simp [i3]; omega),
    hnon i0 i4 (by simp [i0, i4]) (by simp [i4]; omega),
    hnon i1 i3 (by simp [i1, i3]) (by simp [i3]; omega),
    hnon i1 i4 (by simp [i1, i4]) (by simp [i4]; omega),
    hnon i2 i4 (by simp [i2, i4]) (by simp [i4]; omega)⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hinj.ne (by simp [i0, i1, Fin.ext_iff]), hinj.ne (by simp [i0, i2, Fin.ext_iff]),
    hinj.ne (by simp [i0, i3, Fin.ext_iff]), hinj.ne (by simp [i0, i4, Fin.ext_iff])⟩,
    ⟨hinj.ne (by simp [i1, i2, Fin.ext_iff]), hinj.ne (by simp [i1, i3, Fin.ext_iff]),
    hinj.ne (by simp [i1, i4, Fin.ext_iff])⟩,
    ⟨hinj.ne (by simp [i2, i3, Fin.ext_iff]), hinj.ne (by simp [i2, i4, Fin.ext_iff])⟩,
    hinj.ne (by simp [i3, i4, Fin.ext_iff])⟩


/-- Connected bridgeless 4-regular `C₄, C₅, C₈, C₁₆`-free branch where every vertex lies in
a unique triangle: contracting the disjoint triangles gives a 6-regular girth-5 quotient
graph `Q` on `m ≥ 39` vertices (`3 ∣ |W|`, `117 ≤ |W|`, via O'Keefe-Wong pure rational trace
algebra ruling out 37, 38, and 39), together with a spanning subcubic matching subgraph
`QM ≤ Q` with `18 * m ≤ 7 * ∑ v, QM.degree v` forbidding every cycle length `r ≥ 3` whose
lifted interval `[2*r, 3*r]` contains a power of 2, plus `diam ≥ 4`, induced hole `≥ 6`,
induced `P₅`, and target lifted to `5 ≤ k`. -/
def H1 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, T.degree v = 2 ∧ U.degree v = 2) →
    3 ∣ Fintype.card W → 117 ≤ Fintype.card W →
    (∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj),
      39 ≤ m ∧ 3 * m = Fintype.card W ∧ (∀ v, Q.degree v = 6) ∧
      (∀ a b c, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a) ∧
      (∀ a x b y, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y) ∧
      (∃ (QM : SimpleGraph (Fin m)) (_ : DecidableRel QM.Adj),
        QM ≤ Q ∧ (∀ v, QM.degree v ≤ 3) ∧ 18 * m ≤ 7 * ∑ v, QM.degree v ∧
        (∀ r : ℕ, 3 ≤ r → (∃ k : ℕ, 2 ≤ k ∧ 2 * r ≤ 2 ^ k ∧ 2 ^ k ≤ 3 * r) →
          ¬ cycleGraph r ⊑ QM))) →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ (k : ℕ) (f : Fin k → W), 6 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless bowtie-free 4-regular `C₄, C₅, C₈, C₁₆`-free branch containing both
an isolated triangle and a triangle-free vertex: layer-3 counting gives `51 ≤ |W|` and
`diam ≥ 4`, and contracting all disjoint triangles yields a connected girth-5 mixed quotient
graph `Q` on `m ≥ 29` vertices with degrees in `{4, 6}`, `3 * |deg=6| + |deg=4| = |W|`, and
no `C₅` inside the degree-4 vertices, with induced hole `≥ 6`, induced `P₅`, and `5 ≤ k`. -/
def H2 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, (T.degree v = 0 ∧ U.degree v = 4) ∨ (T.degree v = 2 ∧ U.degree v = 2)) →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      T.degree a = 2 ∧ T.degree b = 2 ∧ T.degree c = 2) →
    (∃ v : W, T.degree v = 0 ∧ U.degree v = 4) →
    51 ≤ Fintype.card W →
    (∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj),
      29 ≤ m ∧ Q.Connected ∧ (∀ v, Q.degree v = 4 ∨ Q.degree v = 6) ∧
      (∃ v, Q.degree v = 6) ∧ (∃ v, Q.degree v = 4) ∧
      3 * (univ.filter fun v : Fin m => Q.degree v = 6).card +
        (univ.filter fun v : Fin m => Q.degree v = 4).card = Fintype.card W ∧
      (∀ a b c, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a) ∧
      (∀ a x b y, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y) ∧
      (∀ v0 v1 v2 v3 v4 : Fin m, [v0, v1, v2, v3, v4].Nodup →
        Q.Adj v0 v1 → Q.Adj v1 v2 → Q.Adj v2 v3 → Q.Adj v3 v4 → Q.Adj v4 v0 →
        Q.degree v0 = 6 ∨ Q.degree v1 = 6 ∨ Q.degree v2 = 6 ∨ Q.degree v3 = 6 ∨ Q.degree v4 = 6)) →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ (k : ℕ) (f : Fin k → W), 6 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless bowtie-containing 4-regular `C₄, C₅, C₈, C₁₆`-free branch where
every vertex lies in a triangle: `T` is a triangular cactus with an explicit leaf triangle,
no `U`-edge lies within a `T`-component and at most one `U`-edge joins any two distinct
`T`-components, and layer-3/4 counting yields `51 ≤ |W|` and `diam ≥ 4`, with induced hole
`≥ 6`, induced `P₅`, and target lifted to `5 ≤ k`. -/
def H3 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, (T.degree v = 2 ∧ U.degree v = 2) ∨ (T.degree v = 4 ∧ U.degree v = 0)) →
    (∀ (v : W) (w : T.Walk v v), w.IsCycle → w.length = 3) →
    (∀ u v, T.Reachable u v → ¬ U.Adj u v) →
    (∀ u1 u2 v1 v2, ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2) →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      T.degree a = 2 ∧ T.degree b = 2 ∧ T.degree c = 4) →
    51 ≤ Fintype.card W →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ (k : ℕ) (f : Fin k → W), 6 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless bowtie-containing 4-regular `C₄, C₅, C₈, C₁₆`-free branch containing
both a bowtie and a triangle-free vertex: `T` is a triangular cactus with an explicit leaf
triangle, no `U`-edge lies within a `T`-component and at most one `U`-edge joins any two
distinct `T`-components, and layer-3/4 counting yields `49 ≤ |W|` and `diam ≥ 4`, with
induced hole `≥ 6`, induced `P₅`, and target lifted to `5 ≤ k`. -/
def H4 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, (T.degree v = 0 ∧ U.degree v = 4) ∨ (T.degree v = 2 ∧ U.degree v = 2) ∨
      (T.degree v = 4 ∧ U.degree v = 0)) →
    (∀ (v : W) (w : T.Walk v v), w.IsCycle → w.length = 3) →
    (∀ u v, T.Reachable u v → ¬ U.Adj u v) →
    (∀ u1 u2 v1 v2, ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2) →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      T.degree a = 2 ∧ T.degree b = 2 ∧ T.degree c = 4) →
    (∃ v : W, T.degree v = 0 ∧ U.degree v = 4) →
    49 ≤ Fintype.card W →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ (k : ℕ) (f : Fin k → W), 6 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4_hyp W0 H0 _ _ _ h4_0 hc4_0 htri_0 hno5_0 _hcard21
  classical
  obtain ⟨a0, b0, c0, hab0, hbc0, hca0⟩ := htri_0
  let S : Set W0 := {x | H0.Reachable a0 x}
  let H := H0.induce S
  obtain ⟨hconn, h4, hc4, htri, hlift⟩ :=
    W2LeafTriLayer3.component_reduction_no_c5 H0 hab0 hbc0 hca0 h4_0 hc4_0
  have : Nonempty S := ⟨⟨a0, Reachable.refl a0⟩⟩
  have hno5 : ¬ cycleGraph 5 ⊑ H := fun hc => hno5_0 (hlift 5 hc)
  by_cases hpow : ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H
  · obtain ⟨k, hk, hc⟩ := hpow
    exact ⟨k, hk, hlift (2 ^ k) hc⟩
  · have hnopow : ∀ k : ℕ, 3 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ H :=
      fun k hk hc => hpow ⟨k, hk, hc⟩
    have hnopow2 : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ H := by
      intro k hk
      by_cases hk2 : k = 2
      · subst hk2
        rintro ⟨f⟩
        have e01 : H.Adj (f 0) (f 1) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
        have e12 : H.Adj (f 1) (f 2) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
        have e23 : H.Adj (f 2) (f 3) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
        have e30 : H.Adj (f 3) (f 0) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
        rcases hc4 _ _ _ _ e01 e12 e23 e30 with h | h
        · exact absurd (f.injective h) (by decide)
        · exact absurd (f.injective h) (by decide)
      · exact hnopow k (by omega)
    have hno8 : ¬ cycleGraph 8 ⊑ H := hnopow 3 (by decide)
    have hno16 : ¬ cycleGraph 16 ⊑ H := hnopow 4 (by decide)
    have hbridge : ∀ ⦃u v : S⦄, H.Adj u v → ¬ H.IsBridge s(u, v) :=
      W2LeafTriNoC5.bridgeless_of_four_regular H h4
    obtain ⟨T, U, hT, hU⟩ := W2QuarticTri.exists_tri_nontri_graphs (G := H)
    have htrich : ∀ v : S, (T.degree v = 0 ∧ U.degree v = 4) ∨
        (T.degree v = 2 ∧ U.degree v = 2) ∨ (T.degree v = 4 ∧ U.degree v = 0) := by
      intro v
      rcases W2LeafTriNoC5.vertex_trichotomy H T U h4 hc4 hT hU v with
        ⟨h0, h4', _⟩ | ⟨h2a, h2b, _⟩ | ⟨h4', h0, _⟩
      · exact Or.inl ⟨h0, h4'⟩
      · exact Or.inr (Or.inl ⟨h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨h4', h0⟩)
    have hTcac : ∀ (v : S) (w : T.Walk v v), w.IsCycle → w.length = 3 :=
      W2LeafTriNoC5.no_cycle_ge_four_in_T_of_no_pow2 H T hc4 hT hnopow
    have hno_U_in : ∀ u v : S, T.Reachable u v → ¬ U.Adj u v :=
      W2CactusQuotient.no_U_edge_within_T_component H T U hT hU hc4 hnopow2
    have huniq_U_bet : ∀ u1 u2 v1 v2 : S,
        ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
        U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2 :=
      W2CactusQuotient.unique_U_edge_between_T_components H T U hT hU hc4 hnopow2
    obtain ⟨hhole, hp5⟩ := hole_ge_six_and_p5 H h4 hc4 hno5
    by_cases hbow : ∃ b : S, T.degree b = 4
    · obtain ⟨a, b, c, hab, hbc, hca, hda, hdb, hdc⟩ :=
        W2LeafTriNoC5.exists_leaf_triangle_of_bowtie_general H T U h4 hc4 hT hU hnopow hbow
      have ha2 := nonbow_of_degT_eq_two hT hab hbc hca hda
      have hb2 := nonbow_of_degT_eq_two hT hab.symm hca.symm hbc.symm hdb
      obtain ⟨hdiam, h49, _, h51_all⟩ :=
        W2LeafTriLayer3.leaf_triangle_layer3_bounds H h4 hc4 hno5 hno8 hab hbc hca ha2 hb2
      by_cases htf : ∃ v : S, T.degree v = 0 ∧ U.degree v = 4
      · obtain ⟨k, hk, hc⟩ := h4_hyp S H T U hconn h4 hc4 hno5 hno8 hno16 hbridge hT hU htrich hTcac
          hno_U_in huniq_U_bet ⟨a, b, c, hab, hbc, hca, hda, hdb, hdc⟩ htf h49 hdiam hhole hp5
        exact ⟨k, by omega, hlift (2 ^ k) hc⟩
      · have hno0 : ∀ v : S, (T.degree v = 2 ∧ U.degree v = 2) ∨ (T.degree v = 4 ∧ U.degree v = 0) := by
          intro v; rcases htrich v with h0 | h2' | h4'
          · exact (htf ⟨v, h0⟩).elim
          · exact Or.inl h2'
          · exact Or.inr h4'
        have hall_tri : ∀ v : S, ∃ p q : S, H.Adj v p ∧ H.Adj v q ∧ H.Adj p q := by
          intro v
          have hpos : 0 < (T.neighborFinset v).card := by
            rw [card_neighborFinset_eq_degree]; rcases hno0 v with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos
          obtain ⟨hvp, q, hvq, hqp⟩ := (hT v p).1 ((T.mem_neighborFinset v p).1 hp)
          exact ⟨p, q, hvp, hvq, hqp.symm⟩
        have h51 := h51_all hall_tri
        obtain ⟨k, hk, hc⟩ := h3 S H T U hconn h4 hc4 hno5 hno8 hno16 hbridge hT hU hno0 hTcac
          hno_U_in huniq_U_bet ⟨a, b, c, hab, hbc, hca, hda, hdb, hdc⟩ h51 hdiam hhole hp5
        exact ⟨k, by omega, hlift (2 ^ k) hc⟩
    · have hnobow : ∀ v : S, (T.degree v = 0 ∧ U.degree v = 4) ∨ (T.degree v = 2 ∧ U.degree v = 2) := by
        intro v; rcases htrich v with h0 | h2' | ⟨h4', _⟩
        · exact Or.inl h0
        · exact Or.inr h2'
        · exact (hbow ⟨v, h4'⟩).elim
      obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
      have hdeg2_tri : ∀ {x y z : S}, H.Adj x y → H.Adj y z → H.Adj z x → T.degree x = 2 := by
        intro x y z hxy hyz hzx
        have hpos : 0 < T.degree x := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.2 ⟨y, (T.mem_neighborFinset x y).2 ((hT x y).2 ⟨hxy, z, hzx.symm, hyz.symm⟩)⟩
        rcases hnobow x with ⟨h0, _⟩ | ⟨h2', _⟩ <;> omega
      have hda := hdeg2_tri hab hbc hca
      have hdb := hdeg2_tri hab.symm hca.symm hbc.symm
      have hdc := hdeg2_tri hca hab hbc
      have ha2 := nonbow_of_degT_eq_two hT hab hbc hca hda
      have hb2 := nonbow_of_degT_eq_two hT hab.symm hca.symm hbc.symm hdb
      have hc2 := nonbow_of_degT_eq_two hT hca hab hbc hdc
      obtain ⟨hdiam, _, h51_iso, _⟩ :=
        W2LeafTriLayer3.leaf_triangle_layer3_bounds H h4 hc4 hno5 hno8 hab hbc hca ha2 hb2
      have h51 := h51_iso hc2
      by_cases htf : ∃ v : S, T.degree v = 0 ∧ U.degree v = 4
      · have hno_bow_rel := no_bowtie_of_degT_le_two hT (fun v => by
          rcases hnobow v with ⟨h0, _⟩ | ⟨h2', _⟩
          · exact Or.inl h0
          · exact Or.inr h2')
        have htfv_rel : ∃ v : S, ∀ x y : S, H.Adj v x → H.Adj v y → ¬ H.Adj x y := by
          obtain ⟨v, hv0, _⟩ := htf
          refine ⟨v, fun x y hvx hvy hxy => ?_⟩
          have hxT : x ∈ T.neighborFinset v :=
            (T.mem_neighborFinset v x).2 ((hT v x).2 ⟨hvx, y, hvy, hxy.symm⟩)
          have hpos : 0 < T.degree v := by
            rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.2 ⟨x, hxT⟩
          omega
        obtain ⟨m, Q, instQ, _, hQconn, hQdeg, hQ6, hQ4, hQcard, hQtri, hQc4, hQc5⟩ :=
          W2MixedQuotient.exists_mixed_quotient_girth_five H hconn h4 hc4 hno5 hno8 hno_bow_rel
            ⟨a, b, c, hab, hbc, hca⟩ htfv_rel
        have hm29 : 29 ≤ m :=
          W2MixedQuotient.girth5_mixed_card_ge_29 Q hQdeg hQtri hQc4 (hQcard.symm ▸ h51)
        obtain ⟨k, hk, hc⟩ := h2 S H T U hconn h4 hc4 hno5 hno8 hno16 hbridge hT hU hnobow
          ⟨a, b, c, hab, hbc, hca, hda, hdb, hdc⟩ htf h51
          ⟨m, Q, instQ, hm29, hQconn, hQdeg, hQ6, hQ4, hQcard, hQtri, hQc4, hQc5⟩ hdiam hhole hp5
        exact ⟨k, by omega, hlift (2 ^ k) hc⟩
      · have hall2 : ∀ v : S, T.degree v = 2 ∧ U.degree v = 2 := by
          intro v; rcases hnobow v with h0 | h2'
          · exact (htf ⟨v, h0⟩).elim
          · exact h2'
        obtain ⟨m, Q, instQ, q, hmpos, h3m, hfib, hQ6, hQ3, hQ4, hQadjU, hQuniqU, hcyc_sw, hUcyc⟩ :=
          W2CycleLiftH1.exists_quotient_with_cycle_switch_bounds H T U h4 hc4 hT hU hall2 hno5 hnopow
        have : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
        have hm39 : 39 ≤ m := by
          have h39 := W2RationalTraceMoore.thirty_nine_of_six_regular_girth_five Q hQ6 hQ3 hQ4
          simpa using h39
        have hm40 : 39 ≤ m := hm39
        have hUcross : ∀ u v : S, U.Adj u v → q u ≠ q v := by
          intro u v hUuv hquv
          by_cases huv : u = v
          · exact U.loopless.irrefl u (huv ▸ hUuv)
          · have hTuv : T.Adj u v := by
              have hcard3 : (univ.filter fun x : S => q x = q u).card = 3 := hfib (q u)
              -- If q u = q v and u ≠ v, u and v are in the same triangle fiber; use hQadjU?
              -- Actually easier: no_U_edge_within_T_component! Wait: q u = q v implies T.Reachable u v!
              -- Even simpler: prove T.Adj u v directly from hQadjU or fiber!
              -- Wait: if q u = q v, u and v share a triangle, contradicting hUuv!
              by_contra hnoT
              have hHuv := ((hU u v).1 hUuv).1
              have hnotri := ((hU u v).1 hUuv).2
              -- Actually use hUuv → Q.Adj (q u) (q v) if q u ≠ q v, wait: we have q u = q v!
              -- Let's check: does hfib give a triangle? Look at T.neighborFinset u (card 2):
              -- Every w ∈ T.neighborFinset u has U.Adj u w false, and q u = q w?
              -- Actually: let's prove ∀ x y, U.Adj x y → q x ≠ q y using hQ6 and hU2!
              -- Wait: ∑_{i} Q.degree i = 6*m = 2*|W| = ∑_{x} U.degree x!
              -- If ANY U.Adj u v had q u = q v, then at i = q u, the 3 vertices of fiber i have
              -- 6 U-incidences, of which at least 2 stay inside fiber i, so Q.degree i ≤ 4 < 6!
              have hQdeg6 : (Q.neighborFinset (q u)).card = 6 := by
                rw [card_neighborFinset_eq_degree, hQ6 (q u)]
              let C := univ.filter fun x : S => q x = q u
              have hC3 : C.card = 3 := hfib (q u)
              have huC : u ∈ C := by simp [C]
              have hvC : v ∈ C := by simp [C, hquv]
              let E := C.sigma fun x => (U.neighborFinset x) \ C
              have hE_le : E.card ≤ 4 := by
                rw [card_sigma]
                have hle_u : ((U.neighborFinset u) \ C).card ≤ 1 := by
                  have hvNu : v ∈ U.neighborFinset u := (U.mem_neighborFinset u v).2 hUuv
                  have hsub : (U.neighborFinset u) \ C ⊆ (U.neighborFinset u).erase v := by
                    intro w hw
                    obtain ⟨hwN, hwC⟩ := mem_sdiff.1 hw
                    exact mem_erase.2 ⟨fun h => hwC (h ▸ hvC), hwN⟩
                  have := card_le_card hsub
                  rw [card_erase_of_mem hvNu, card_neighborFinset_eq_degree, (hall2 u).2] at this
                  omega
                have hle_v : ((U.neighborFinset v) \ C).card ≤ 1 := by
                  have huNv : u ∈ U.neighborFinset v := (U.mem_neighborFinset v u).2 hUuv.symm
                  have hsub : (U.neighborFinset v) \ C ⊆ (U.neighborFinset v).erase u := by
                    intro w hw
                    obtain ⟨hwN, hwC⟩ := mem_sdiff.1 hw
                    exact mem_erase.2 ⟨fun h => hwC (h ▸ huC), hwN⟩
                  have := card_le_card hsub
                  rw [card_erase_of_mem huNv, card_neighborFinset_eq_degree, (hall2 v).2] at this
                  omega
                have hle_all : ∀ x ∈ C, ((U.neighborFinset x) \ C).card ≤ 2 := fun x _ => by
                  calc ((U.neighborFinset x) \ C).card ≤ (U.neighborFinset x).card := card_le_card sdiff_subset
                    _ = U.degree x := card_neighborFinset_eq_degree U x
                    _ = 2 := (hall2 x).2
                have hsplit : ∑ x ∈ C, ((U.neighborFinset x) \ C).card =
                    ((U.neighborFinset u) \ C).card + ((U.neighborFinset v) \ C).card +
                    ∑ x ∈ (C.erase u).erase v, ((U.neighborFinset x) \ C).card := by
                  have hv_er : v ∈ C.erase u := mem_erase.2 ⟨Ne.symm huv, hvC⟩
                  rw [← Finset.add_sum_erase C _ huC, ← Finset.add_sum_erase (C.erase u) _ hv_er]
                  omega
                have hrest : ∑ x ∈ (C.erase u).erase v, ((U.neighborFinset x) \ C).card ≤ 2 := by
                  have hc1 : ((C.erase u).erase v).card = 1 := by
                    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm huv, hvC⟩), card_erase_of_mem huC, hC3]
                  calc ∑ x ∈ (C.erase u).erase v, ((U.neighborFinset x) \ C).card
                      ≤ ∑ _x ∈ (C.erase u).erase v, 2 := Finset.sum_le_sum (fun x hx =>
                        hle_all x (mem_of_mem_erase (mem_of_mem_erase hx)))
                    _ = 2 := by rw [sum_const, hc1]; rfl
                omega
              have hsubQ : Q.neighborFinset (q u) ⊆ E.image (fun p => q p.2) := by
                intro j hj
                obtain ⟨hne, x, y, hqx, hqy, hUxy⟩ := (hQadjU (q u) j).1 ((Q.mem_neighborFinset _ _).1 hj)
                refine mem_image.2 ⟨⟨x, y⟩, ?_, hqy⟩
                refine mem_sigma.2 ⟨by simp [C, hqx], mem_sdiff.2 ⟨(U.mem_neighborFinset x y).2 hUxy, ?_⟩⟩
                simp only [C, mem_filter, mem_univ, true_and]
                exact fun h => hne (h.symm.trans hqy)
              have h6le := (card_le_card hsubQ).trans card_image_le
              omega
            exact ((hU u v).1 hUuv).2 ((hT u v).1 hTuv).2
        obtain ⟨QM, instQM, hQM_le, hQM_deg, hQM_sum, hQM_nocyc⟩ :=
          W2MatchingSubcubicH1.exists_subcubic_matching_subgraph H U Q q h3m hfib
            (fun v => (hall2 v).2) (fun u v h => ((hU u v).1 h).1) hUcross hQadjU hQuniqU
            (fun r hr f hfi x y hqx hqy hnx L hL1 hL2 =>
              (hcyc_sw r hr f hfi x y hqx hqy hnx).1 L hL1 hL2)
            (fun v w hw => (hUcyc v w hw).1) hnopow2
        have hdvd3 : 3 ∣ Fintype.card S := ⟨m, h3m.symm⟩
        have h120 : 117 ≤ Fintype.card S := by omega
        obtain ⟨k, hk, hc⟩ := h1 S H T U hconn h4 hc4 hno5 hno8 hno16 hbridge hT hU hall2
          hdvd3 h120 ⟨m, Q, instQ, hm40, h3m, hQ6, hQ3, hQ4, ⟨QM, instQM, hQM_le, hQM_deg, hQM_sum, hQM_nocyc⟩⟩
          hdiam hhole hp5
        exact ⟨k, by omega, hlift (2 ^ k) hc⟩

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H2_R1
