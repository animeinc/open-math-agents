import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2
import Mathlib

/-!
# Structural 4-way reduction of 4-regular girth ≥ 5 Erdős–Gyárfás graphs

Reduction `Erdos64.erdos_64.R2.H2.R1.H1.R2.H1.R2` of step `Erdos64.erdos_64.R2.H2.R1.H1.R2.H1`:
splits 4-regular, triangle-free, `C₄`-free graphs into four branches, all lifting the target
power-of-two cycle exponent to `k ≥ 5` (excluding `C₈` and `C₁₆`), with induced holes,
induced `P₅`, diameter `≥ 4`, and tight analytic order lower bounds:
- `H1`: girth 5 (`C₅` present), `|W| ≥ 40`, `diam ≥ 4`;
- `H2`: bipartite (girth `≥ 6`), balanced `|W₀| = |W₁| ≥ 26`, `|W| ≥ 52`, girth-10 `|W| ≥ 242`, even hole `≥ 6`;
- `H3`: non-bipartite girth 6 (`C₆` present), `|W| ≥ 51`, `diam ≥ 4` from every vertex, hole `≥ 6`;
- `H4`: non-bipartite girth `≥ 7`, `|W| ≥ 125` (`|W| ≥ 161` if girth `≥ 9`), `diam ≥ 4` from every vertex, hole `≥ 7`.

Credit: @animeinc
-/

-- ===== Begin HoleAndP5.lean =====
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

/-- Gao & Shan (2022), Theorem 1.1:
every finite nonempty `P₅`-free graph with minimum degree at least 3 contains a 4-cycle. -/
theorem c4_of_p5_free [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Nonempty V]
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hp5 : ¬ ∃ v0 v1 v2 v3 v4 : V,
      [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  classical
  by_contra no4
  obtain ⟨k, f, hk5, hinj, hadj⟩ := exists_hole_ge_five (G := G) hdeg no4
  by_cases hk6 : 6 ≤ k
  · -- Any hole of length ≥ 6 immediately yields an induced P₅ on f 0, f 1, f 2, f 3, f 4!
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let i2 : Fin k := ⟨2, by omega⟩
    let i3 : Fin k := ⟨3, by omega⟩
    let i4 : Fin k := ⟨4, by omega⟩
    have e01 : G.Adj (f i0) (f i1) := (hadj i0 i1).2 (Or.inl (by simp [i0, i1, Nat.mod_eq_of_lt (by omega : 1 < k)]))
    have e12 : G.Adj (f i1) (f i2) := (hadj i1 i2).2 (Or.inl (by simp [i1, i2, Nat.mod_eq_of_lt (by omega : 2 < k)]))
    have e23 : G.Adj (f i2) (f i3) := (hadj i2 i3).2 (Or.inl (by simp [i2, i3, Nat.mod_eq_of_lt (by omega : 3 < k)]))
    have e34 : G.Adj (f i3) (f i4) := (hadj i3 i4).2 (Or.inl (by simp [i3, i4, Nat.mod_eq_of_lt (by omega : 4 < k)]))
    have n02 : ¬ G.Adj (f i0) (f i2) := fun h => by
      rcases (hadj i0 i2).1 h with h1 | h1 <;> simp [i0, i2] at h1 <;> rw [Nat.mod_eq_of_lt (by omega)] at h1 <;> omega
    have n03 : ¬ G.Adj (f i0) (f i3) := fun h => by
      rcases (hadj i0 i3).1 h with h1 | h1 <;> simp [i0, i3] at h1 <;> rw [Nat.mod_eq_of_lt (by omega)] at h1 <;> omega
    have n04 : ¬ G.Adj (f i0) (f i4) := fun h => by
      rcases (hadj i0 i4).1 h with h1 | h1 <;> simp [i0, i4] at h1 <;> rw [Nat.mod_eq_of_lt (by omega)] at h1 <;> omega
    have n13 : ¬ G.Adj (f i1) (f i3) := fun h => by
      rcases (hadj i1 i3).1 h with h1 | h1 <;> simp [i1, i3] at h1 <;> rw [Nat.mod_eq_of_lt (by omega)] at h1 <;> omega
    have n14 : ¬ G.Adj (f i1) (f i4) := fun h => by
      rcases (hadj i1 i4).1 h with h1 | h1 <;> simp [i1, i4] at h1 <;> rw [Nat.mod_eq_of_lt (by omega)] at h1 <;> omega
    have n24 : ¬ G.Adj (f i2) (f i4) := fun h => by
      rcases (hadj i2 i4).1 h with h1 | h1 <;> simp [i2, i4] at h1 <;> rw [Nat.mod_eq_of_lt (by omega)] at h1 <;> omega
    apply hp5
    refine ⟨f i0, f i1, f i2, f i3, f i4, ?_, e01, e12, e23, e34, n02, n03, n04, n13, n14, n24⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    refine ⟨⟨hinj.ne (by simp [i0, i1, Fin.ext_iff]), hinj.ne (by simp [i0, i2, Fin.ext_iff]),
      hinj.ne (by simp [i0, i3, Fin.ext_iff]), hinj.ne (by simp [i0, i4, Fin.ext_iff])⟩,
      ⟨hinj.ne (by simp [i1, i2, Fin.ext_iff]), hinj.ne (by simp [i1, i3, Fin.ext_iff]),
      hinj.ne (by simp [i1, i4, Fin.ext_iff])⟩,
      ⟨hinj.ne (by simp [i2, i3, Fin.ext_iff]), hinj.ne (by simp [i2, i4, Fin.ext_iff])⟩,
      hinj.ne (by simp [i3, i4, Fin.ext_iff])⟩
  · -- k = 5: pick an external neighbour w of f 0 (exists since deg(f 0) ≥ 3).
    have hk5eq : k = 5 := by omega
    subst hk5eq
    have e01 : G.Adj (f 0) (f 1) := (hadj 0 1).2 (Or.inl rfl)
    have e12 : G.Adj (f 1) (f 2) := (hadj 1 2).2 (Or.inl rfl)
    have e23 : G.Adj (f 2) (f 3) := (hadj 2 3).2 (Or.inl rfl)
    have e34 : G.Adj (f 3) (f 4) := (hadj 3 4).2 (Or.inl rfl)
    have e40 : G.Adj (f 4) (f 0) := (hadj 4 0).2 (Or.inl rfl)
    have n02 : ¬ G.Adj (f 0) (f 2) := fun h => by rcases (hadj 0 2).1 h with h1 | h1 <;> simp at h1
    have n03 : ¬ G.Adj (f 0) (f 3) := fun h => by rcases (hadj 0 3).1 h with h1 | h1 <;> simp at h1
    have n13 : ¬ G.Adj (f 1) (f 3) := fun h => by rcases (hadj 1 3).1 h with h1 | h1 <;> simp at h1
    have n14 : ¬ G.Adj (f 1) (f 4) := fun h => by rcases (hadj 1 4).1 h with h1 | h1 <;> simp at h1
    have n24 : ¬ G.Adj (f 2) (f 4) := fun h => by rcases (hadj 2 4).1 h with h1 | h1 <;> simp at h1
    have hcard : 3 ≤ (G.neighborFinset (f 0)).card := by
      rw [card_neighborFinset_eq_degree]; exact hdeg (f 0)
    have hsub_ne : ((G.neighborFinset (f 0)) \ {f 1, f 4}).Nonempty := by
      apply Finset.card_pos.mp
      have h1 : ({f 1, f 4} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      have h2 := card_sdiff_add_card_inter (G.neighborFinset (f 0)) ({f 1, f 4} : Finset V)
      have h3 : ((G.neighborFinset (f 0)) ∩ {f 1, f 4}).card ≤ ({f 1, f 4} : Finset V).card :=
        card_le_card inter_subset_right
      omega
    obtain ⟨w, hw⟩ := hsub_ne
    obtain ⟨hw0, hw14⟩ := mem_sdiff.mp hw
    have ef0w : G.Adj (f 0) w := (G.mem_neighborFinset _ _).1 hw0
    have hw_ne0 : w ≠ f 0 := ef0w.ne.symm
    have hw_ne1 : w ≠ f 1 := fun eq => hw14 (by simp [eq])
    have hw_ne4 : w ≠ f 4 := fun eq => hw14 (by simp [eq])
    have hw_ne2 : w ≠ f 2 := fun eq => n02 (eq ▸ ef0w)
    have hw_ne3 : w ≠ f 3 := fun eq => n03 (eq ▸ ef0w)
    have nw2 : ¬ G.Adj w (f 2) := fun e =>
      no4 (cycle4 (hinj.ne (by decide)) (hinj.ne (by decide)) hw_ne0.symm
        (hinj.ne (by decide)) hw_ne1.symm hw_ne2.symm e01 e12 e.symm ef0w.symm)
    have nw3 : ¬ G.Adj w (f 3) := fun e =>
      no4 (cycle4 hw_ne0.symm (hinj.ne (by decide)) (hinj.ne (by decide))
        hw_ne3 hw_ne4 (hinj.ne (by decide)) ef0w e e34 e40)
    apply hp5
    by_cases ew1 : G.Adj w (f 1)
    · have nw4 : ¬ G.Adj w (f 4) := fun e =>
        no4 (cycle4 (hinj.ne (by decide)) hw_ne0.symm (hinj.ne (by decide))
          hw_ne1.symm (hinj.ne (by decide)) hw_ne4 e01 ew1.symm e e40)
      refine ⟨w, f 1, f 2, f 3, f 4, ?_, ew1, e12, e23, e34, nw2, nw3, nw4, n13, n14, n24⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨hw_ne1, hw_ne2, hw_ne3, hw_ne4⟩,
        ⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩,
        ⟨hinj.ne (by decide), hinj.ne (by decide)⟩, hinj.ne (by decide)⟩
    · by_cases ew4 : G.Adj w (f 4)
      · refine ⟨w, f 4, f 3, f 2, f 1, ?_, ew4, e34.symm, e23.symm, e12.symm,
          nw3, nw2, ew1, fun e => n24 e.symm, fun e => n14 e.symm, fun e => n13 e.symm⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨hw_ne4, hw_ne3, hw_ne2, hw_ne1⟩,
          ⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩,
          ⟨hinj.ne (by decide), hinj.ne (by decide)⟩, hinj.ne (by decide)⟩
      · refine ⟨w, f 0, f 1, f 2, f 3, ?_, ef0w.symm, e01, e12, e23,
          ew1, nw2, nw3, n02, n03, n13⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨hw_ne0, hw_ne1, hw_ne2, hw_ne3⟩,
          ⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩,
          ⟨hinj.ne (by decide), hinj.ne (by decide)⟩, hinj.ne (by decide)⟩

end W2HoleP5
-- ===== End HoleAndP5.lean =====

-- ===== Begin GirthTen.lean =====
namespace W2GirthTen

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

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

private theorem cycle6 {a b c d e f : V}
    (hnd : [b, c, d, e, f, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d)
    (e4 : G.Adj d e) (e5 : G.Adj e f) (e6 : G.Adj f a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 .nil))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private theorem cycle8 {a b c d e f g h : V}
    (hnd : [b, c, d, e, f, g, h, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e)
    (e5 : G.Adj e f) (e6 : G.Adj f g) (e7 : G.Adj g h) (e8 : G.Adj h a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4
    (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma nodup_bipart6 {s : V → Fin 2} {x1 x2 x3 y1 y2 y3 : V}
    (hx1 : s x1 = s x2) (hx2 : s x1 = s x3)
    (hy1 : s y1 ≠ s x1) (hy2 : s y2 ≠ s x1) (hy3 : s y3 ≠ s x1)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k23 : y2 ≠ y3) :
    [y1, x2, y2, x3, y3, x1].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false]
  repeat' apply And.intro
  all_goals grind

private lemma nodup_bipart8 {s : V → Fin 2} {x1 x2 x3 x4 y1 y2 y3 y4 : V}
    (hx2 : s x2 = s x1) (hx3 : s x3 = s x1) (hx4 : s x4 = s x1)
    (hy1 : s y1 ≠ s x1) (hy2 : s y2 ≠ s x1) (hy3 : s y3 ≠ s x1) (hy4 : s y4 ≠ s x1)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k14 : y1 ≠ y4)
    (k23 : y2 ≠ y3) (k24 : y2 ≠ y4) (k34 : y3 ≠ y4) :
    [y1, x2, y2, x3, y3, x4, y4, x1].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false]
  repeat' apply And.intro
  all_goals grind

private lemma same_of_adj2 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    {x u y : V} (h1 : G.Adj x u) (h2 : G.Adj u y) : s y = s x := by
  have c1 := hc h1; have c2 := hc h2; omega

private lemma diff_of_adj3 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    {x u v w : V} (h1 : G.Adj x u) (h2 : G.Adj u v) (h3 : G.Adj v w) : s w ≠ s x := by
  have c1 := hc h1; have c2 := hc h2; have c3 := hc h3; omega

private lemma unique_walk2 (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x u1 u2 y : V} (hy : y ≠ x)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 y) (k1 : G.Adj x u2) (k2 : G.Adj u2 y) :
    u1 = u2 := by
  by_contra hne
  exact no4 (cycle4 h1.ne hy.symm k1.ne h2.ne hne k2.ne.symm h1 h2 k2.symm k1.symm)

private lemma no_loop4 (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x u v w : V} (hvx : v ≠ x) (hwu : w ≠ u)
    (h1 : G.Adj x u) (h2 : G.Adj u v) (h3 : G.Adj v w) (h4 : G.Adj w x) : False :=
  no4 (cycle4 h1.ne hvx.symm h4.ne.symm h2.ne hwu.symm h3.ne h1 h2 h3 h4)

private lemma no_walk2_walk4 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    {x u1 u2 v2 w2 y : V} (hyx : y ≠ x) (hv2x : v2 ≠ x) (hw2u2 : w2 ≠ u2) (hyv2 : y ≠ v2)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 y)
    (k1 : G.Adj x u2) (k2 : G.Adj u2 v2) (k3 : G.Adj v2 w2) (k4 : G.Adj w2 y) : False := by
  by_cases hu : u1 = u2
  · subst hu
    exact no4 (cycle4 h2.ne hw2u2.symm k2.ne k4.ne.symm hyv2 k3.ne.symm h2 k4.symm k3.symm k2.symm)
  by_cases hw : u1 = w2
  · subst hw
    exact no4 (cycle4 h1.ne hv2x.symm k1.ne k3.ne.symm hu k2.ne.symm h1 k3.symm k2.symm k1.symm)
  have sxv2 : s x = s v2 := (same_of_adj2 hc k1 k2).symm
  have sxy : s x = s y := (same_of_adj2 hc h1 h2).symm
  have hnd : [u1, y, w2, v2, u2, x].Nodup :=
    nodup_bipart6 sxy sxv2 (hc h1).symm (diff_of_adj3 hc k1 k2 k3) (hc k1).symm
      hyx.symm hv2x.symm hyv2 hw hu hw2u2
  exact no6 (cycle6 hnd h1 h2 k4.symm k3.symm k2.symm k1.symm)

private lemma unique_walk3 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    {x u1 v1 u2 v2 w : V} (hv1x : v1 ≠ x) (hwu1 : w ≠ u1) (hv2x : v2 ≠ x) (hwu2 : w ≠ u2)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 v1) (h3 : G.Adj v1 w)
    (k1 : G.Adj x u2) (k2 : G.Adj u2 v2) (k3 : G.Adj v2 w) :
    u1 = u2 ∧ v1 = v2 := by
  by_cases hu : u1 = u2
  · subst hu
    have hv : v1 = v2 := unique_walk2 no4 hwu1 h2 h3 k2 k3
    exact ⟨rfl, hv⟩
  by_cases hv : v1 = v2
  · subst hv
    exact (hu (unique_walk2 no4 hv1x h1 h2 k1 k2)).elim
  have hnd : [u1, v1, w, v2, u2, x].Nodup :=
    nodup_bipart6 (same_of_adj2 hc h1 h2).symm (same_of_adj2 hc k1 k2).symm
      (hc h1).symm (diff_of_adj3 hc h1 h2 h3) (hc k1).symm
      hv1x.symm hv2x.symm hv hwu1.symm hu hwu2
  exact (no6 (cycle6 hnd h1 h2 h3 k3.symm k2.symm k1.symm)).elim

private lemma unique_walk4 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {x u1 v1 w1 u2 v2 w2 y : V}
    (hv1x : v1 ≠ x) (hw1u1 : w1 ≠ u1) (hyv1 : y ≠ v1)
    (hv2x : v2 ≠ x) (hw2u2 : w2 ≠ u2) (hyv2 : y ≠ v2)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 v1) (h3 : G.Adj v1 w1) (h4 : G.Adj w1 y)
    (k1 : G.Adj x u2) (k2 : G.Adj u2 v2) (k3 : G.Adj v2 w2) (k4 : G.Adj w2 y) :
    u1 = u2 ∧ v1 = v2 ∧ w1 = w2 := by
  by_cases hyx : y = x
  · subst hyx
    exact (no_loop4 no4 hv1x hw1u1 h1 h2 h3 h4).elim
  by_cases hu : u1 = u2
  · subst hu
    by_cases hv : v1 = v2
    · subst hv
      exact ⟨rfl, rfl, unique_walk2 no4 hyv1 h3 h4 k3 k4⟩
    · have hnd : [v1, w1, y, w2, v2, u1].Nodup := by
        by_cases hw : w1 = w2
        · subst hw
          exact (hv (unique_walk2 no4 hw1u1 h2 h3 k2 k3)).elim
        have hsy : s y = s x := (same_of_adj2 hc h1 h2).symm ▸ same_of_adj2 hc h3 h4
        have hsv1 : s v1 = s x := same_of_adj2 hc h1 h2
        have hsv2 : s v2 = s x := same_of_adj2 hc k1 k2
        have hsu1 : s u1 ≠ s x := (hc h1).symm
        have hsw1 : s w1 ≠ s x := diff_of_adj3 hc h1 h2 h3
        have hsw2 : s w2 ≠ s x := diff_of_adj3 hc k1 k2 k3
        have : s w1 = s u1 := by omega
        have : s w2 = s u1 := by omega
        have : s v1 ≠ s u1 := by omega
        have : s y ≠ s u1 := by omega
        have : s v2 ≠ s u1 := by omega
        exact nodup_bipart6 (s := s) (by omega) (by omega) (by omega) (by omega) (by omega)
          hw1u1.symm hw2u2.symm hw hyv1.symm hv hyv2
      exact (no6 (cycle6 hnd h2 h3 h4 k4.symm k3.symm k2.symm)).elim
  by_cases hv : v1 = v2
  · subst hv
    exact (hu (unique_walk2 no4 hv1x h1 h2 k1 k2)).elim
  by_cases hw : w1 = w2
  · subst hw
    exact (hu (unique_walk3 hc no4 no6 hv1x hw1u1 hv2x hw2u2 h1 h2 h3 k1 k2 k3).1).elim
  by_cases hw1u2 : w1 = u2
  · subst hw1u2
    exact (no_loop4 no4 hv1x (Ne.symm hu) h1 h2 h3 k1.symm).elim
  by_cases hw2u1 : w2 = u1
  · subst hw2u1
    exact (no_loop4 no4 hv2x hu k1 k2 k3 h1.symm).elim
  have hsv1 : s v1 = s x := same_of_adj2 hc h1 h2
  have hsv2 : s v2 = s x := same_of_adj2 hc k1 k2
  have hsy : s y = s x := hsv1 ▸ same_of_adj2 hc h3 h4
  have hsu1 : s u1 ≠ s x := (hc h1).symm
  have hsu2 : s u2 ≠ s x := (hc k1).symm
  have hsw1 : s w1 ≠ s x := diff_of_adj3 hc h1 h2 h3
  have hsw2 : s w2 ≠ s x := diff_of_adj3 hc k1 k2 k3
  have hnd : [u1, v1, w1, y, w2, v2, u2, x].Nodup :=
    nodup_bipart8 hsv1 hsy hsv2 hsu1 hsw1 hsw2 hsu2
      hv1x.symm (Ne.symm hyx) hv2x.symm hyv1.symm hv hyv2
      hw1u1.symm (Ne.symm hw2u1) hu hw hw1u2 hw2u2
  exact (no8 (cycle8 hnd h1 h2 h3 h4 k4.symm k3.symm k2.symm k1.symm)).elim

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem moore_layers {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (x : V) :
    let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
    let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
    let P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
    1 + P2.card + P4.card ≤ (univ.filter fun z => s z = s x).card := by
  classical
  let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
  let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
  let P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
  let S := univ.filter fun z => s z = s x
  let f2 : (Σ _u : V, V) → V := fun p => p.2
  let f4 : (Σ _q : (Σ _p : (Σ _u : V, V), V), V) → V := fun r => r.2
  have inj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨u1, y1⟩ h1 ⟨u2, y2⟩ h2 eq
    change y1 = y2 at eq
    subst eq
    simp only [P2, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    have hu := unique_walk2 no4 h1.2.1 h1.1 h1.2.2 h2.1 h2.2.2
    subst hu; rfl
  have inj4 : Set.InjOn f4 (P4 : Set _) := by
    rintro ⟨⟨⟨u1, v1⟩, w1⟩, y1⟩ h1 ⟨⟨⟨u2, v2⟩, w2⟩, y2⟩ h2 eq
    change y1 = y2 at eq
    subst eq
    simp only [P4, P3, P2, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    obtain ⟨hu, hv, hw⟩ := unique_walk4 hc no4 no6 no8
      h1.1.1.2.1 h1.1.2.1 h1.2.1 h2.1.1.2.1 h2.1.2.1 h2.2.1
      h1.1.1.1 h1.1.1.2.2 h1.1.2.2 h1.2.2 h2.1.1.1 h2.1.1.2.2 h2.1.2.2 h2.2.2
    subst hu; subst hv; subst hw; rfl
  let A0 : Finset V := {x}
  let A2 : Finset V := P2.image f2
  let A4 : Finset V := P4.image f4
  have hA0 : A0 ⊆ S := by intro z hz; simp [A0, S] at hz ⊢; exact hz ▸ rfl
  have hA2 : A2 ⊆ S := by
    intro z hz
    obtain ⟨⟨u, y⟩, hp, rfl⟩ := mem_image.mp hz
    simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    simp only [S, mem_filter, mem_univ, true_and, f2]
    exact same_of_adj2 hc hp.1 hp.2.2
  have hA4 : A4 ⊆ S := by
    intro z hz
    obtain ⟨⟨⟨⟨u, v⟩, w⟩, y⟩, hp, rfl⟩ := mem_image.mp hz
    simp only [P4, P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    simp only [S, mem_filter, mem_univ, true_and, f4]
    exact (same_of_adj2 hc hp.1.1.1 hp.1.1.2.2) ▸ same_of_adj2 hc hp.1.2.2 hp.2.2
  have d02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    have hzx : z = x := by simpa [A0] using hz0
    obtain ⟨⟨u, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy
    simp only [P2, mem_sigma, mem_erase] at hp
    exact hp.2.1 (hy.trans hzx)
  have d04 : Disjoint A0 A4 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz4
    have hzx : z = x := by simpa [A0] using hz0
    obtain ⟨⟨⟨⟨u, v⟩, w⟩, y⟩, hp, hy⟩ := mem_image.mp hz4
    change y = z at hy
    have hyx : y = x := hy.trans hzx
    subst hyx
    simp only [P4, P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    exact no_loop4 no4 hp.1.1.2.1 hp.1.2.1 hp.1.1.1 hp.1.1.2.2 hp.1.2.2 hp.2.2
  have d24 : Disjoint A2 A4 := by
    rw [Finset.disjoint_left]
    intro z hz2 hz4
    obtain ⟨⟨u1, y1⟩, hp1, rfl⟩ := mem_image.mp hz2
    obtain ⟨⟨⟨⟨u2, v2⟩, w2⟩, y2⟩, hp2, eq⟩ := mem_image.mp hz4
    change y2 = y1 at eq
    subst eq
    simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp1
    simp only [P4, P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hp2
    exact no_walk2_walk4 hc no4 no6 hp1.2.1 hp2.1.1.2.1 hp2.1.2.1 hp2.2.1
      hp1.1 hp1.2.2 hp2.1.1.1 hp2.1.1.2.2 hp2.1.2.2 hp2.2.2
  have hsub : A0 ∪ (A2 ∪ A4) ⊆ S := union_subset hA0 (union_subset hA2 hA4)
  have hcard := Finset.card_le_card hsub
  rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d02, d04⟩),
      card_union_of_disjoint d24,
      Finset.card_image_of_injOn inj2, Finset.card_image_of_injOn inj4] at hcard
  have cA0 : A0.card = 1 := card_singleton x
  change 1 + P2.card + P4.card ≤ S.card
  omega

/-- If a bipartite graph with two non-adjacent degree-2 terminals and all other
vertices of degree 3 avoids 4-, 6-, and 8-cycles, then each colour class has at
least 31 vertices (so the full graph has at least 62 vertices, matching the
girth-10 Moore bound). -/
theorem thirty_one_of_no_six {a b : V} (s : V → Fin 2)
    (hc : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (diff : s a ≠ s b)
    (da : G.degree a = 2) (db : G.degree b = 2) (far : ¬ G.Adj a b)
    (cubic : ∀ x, x ≠ a → x ≠ b → G.degree x = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    31 ≤ (univ.filter fun x => s x = s a).card := by
  classical
  let S := univ.filter fun x => s x = s a
  have deg_of_color_a {v : V} (hv : s v = s a) (hva : v ≠ a) : G.degree v = 3 :=
    cubic v hva (fun eq => diff (hv.symm.trans (congrArg s eq)))
  have deg_of_color_b {v : V} (hv : s v ≠ s a) (hvb : v ≠ b) : G.degree v = 3 :=
    cubic v (fun eq => hv (congrArg s eq)) hvb
  have eraseCard {u v : V} (h : G.Adj u v) : ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 h), card_neighborFinset_eq_degree]
  -- Pass 1: Moore layers from `a` give |S| >= 20.
  have twenty : 20 ≤ S.card := by
    have hml := moore_layers (G := G) hc no4 no6 no8 a
    set P2 := (G.neighborFinset a).sigma fun u => (G.neighborFinset u).erase a
    set P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
    set P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
    have cP2 : P2.card = 4 := by
      rw [card_sigma]
      have h1 : ∀ u ∈ G.neighborFinset a, ((G.neighborFinset u).erase a).card = 2 := by
        intro u hu
        have hau := (G.mem_neighborFinset _ _).1 hu
        rw [eraseCard hau.symm, deg_of_color_b (hc hau).symm (fun eq => far (eq ▸ hau))]
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, da]
    have cP3 : P3.card = 8 := by
      rw [card_sigma]
      have h1 : ∀ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card = 2 := by
        rintro ⟨u, v⟩ hp
        simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
        rw [eraseCard hp.2.2.symm, deg_of_color_a (same_of_adj2 hc hp.1 hp.2.2) hp.2.1]
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, cP2]
    have inj3 : Set.InjOn (fun q : (Σ _p : (Σ _u : V, V), V) => q.2) (P3 : Set _) := by
      rintro ⟨⟨u1, v1⟩, w1⟩ h1 ⟨⟨u2, v2⟩, w2⟩ h2 eq
      change w1 = w2 at eq
      subst eq
      simp only [P3, P2, mem_sigma, mem_coe, mem_neighborFinset, mem_erase] at h1 h2
      obtain ⟨hu, hv⟩ := unique_walk3 hc no4 no6 h1.1.2.1 h1.2.1 h2.1.2.1 h2.2.1
        h1.1.1 h1.1.2.2 h1.2.2 h2.1.1 h2.1.2.2 h2.2.2
      subst hu; subst hv; rfl
    have hbad : (P3.filter fun q => q.2 = b).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro q1 hq1 q2 hq2
      exact inj3 (mem_filter.mp hq1).1 (mem_filter.mp hq2).1
        ((mem_filter.mp hq1).2.trans (mem_filter.mp hq2).2.symm)
    have cP4 : 15 ≤ P4.card := by
      rw [card_sigma]
      have hstep (q : Σ _p : (Σ _u : V, V), V) (hq : q ∈ P3) :
          (if q.2 = b then 1 else 2) ≤ ((G.neighborFinset q.2).erase q.1.2).card := by
        rcases q with ⟨⟨u, v⟩, w⟩
        simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq
        rw [eraseCard hq.2.2.symm]
        by_cases hwb : w = b
        · subst hwb; simp [db]
        · rw [deg_of_color_b (diff_of_adj3 hc hq.1.1 hq.1.2.2 hq.2.2) hwb]; simp [hwb]
      have hsum := Finset.sum_le_sum hstep
      have hsplit : (∑ q ∈ P3, if q.2 = b then 1 else 2) + (P3.filter fun q => q.2 = b).card =
          2 * P3.card := by
        have h2 : ∀ q ∈ P3, (if q.2 = b then 1 else 2) + (if q.2 = b then 1 else 0) = 2 := by
          intro q _; split_ifs <;> omega
        calc
          _ = (∑ q ∈ P3, if q.2 = b then 1 else 2) + ∑ q ∈ P3, (if q.2 = b then 1 else 0) := by
            simp [Finset.sum_boole]
          _ = ∑ q ∈ P3, ((if q.2 = b then 1 else 2) + (if q.2 = b then 1 else 0)) :=
            (Finset.sum_add_distrib).symm
          _ = ∑ _q ∈ P3, 2 := sum_congr rfl h2
          _ = 2 * P3.card := by simp [Nat.mul_comm]
      omega
    change 1 + P2.card + P4.card ≤ S.card at hml
    omega
  -- Pass 2: Pick x in S avoiding {a} ∪ N1(b) ∪ N2(a) ∪ N3(b) (size <= 15 < 20).
  have maxDeg (v : V) : G.degree v ≤ 3 := by
    by_cases hva : v = a
    · subst hva; omega
    by_cases hvb : v = b
    · subst hvb; omega
    exact (cubic v hva hvb).le
  have eraseLe {u v : V} (h : G.Adj u v) : ((G.neighborFinset u).erase v).card ≤ 2 := by
    rw [eraseCard h]; have := maxDeg u; omega
  let E0 : Finset V := {a}
  let E1 : Finset V := G.neighborFinset b
  let E2 : Finset V := (G.neighborFinset a).biUnion fun u => (G.neighborFinset u).erase a
  let E3 : Finset V := (G.neighborFinset b).biUnion fun u =>
    ((G.neighborFinset u).erase b).biUnion fun v => (G.neighborFinset v).erase u
  have cE1 : E1.card = 2 := by rw [card_neighborFinset_eq_degree, db]
  have cE2 : E2.card ≤ 4 := calc
    E2.card ≤ ∑ u ∈ G.neighborFinset a, ((G.neighborFinset u).erase a).card := card_biUnion_le
    _ ≤ ∑ _u ∈ G.neighborFinset a, 2 := sum_le_sum fun u hu => eraseLe ((G.mem_neighborFinset _ _).1 hu).symm
    _ = 4 := by simp [card_neighborFinset_eq_degree, da]
  have cE3 : E3.card ≤ 8 := calc
    E3.card ≤ ∑ u ∈ G.neighborFinset b, (((G.neighborFinset u).erase b).biUnion fun v => (G.neighborFinset v).erase u).card :=
      card_biUnion_le
    _ ≤ ∑ u ∈ G.neighborFinset b, ∑ v ∈ (G.neighborFinset u).erase b, ((G.neighborFinset v).erase u).card :=
      sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ u ∈ G.neighborFinset b, ∑ _v ∈ (G.neighborFinset u).erase b, 2 :=
      sum_le_sum fun _ _ => sum_le_sum fun v hv => eraseLe ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hv)).symm
    _ ≤ ∑ _u ∈ G.neighborFinset b, 4 := by
      refine sum_le_sum fun u hu => ?_
      simp only [sum_const, smul_eq_mul]
      have := eraseLe ((G.mem_neighborFinset _ _).1 hu).symm
      omega
    _ = 8 := by simp [card_neighborFinset_eq_degree, db]
  let E := E0 ∪ (E1 ∪ (E2 ∪ E3))
  have cE : E.card ≤ 15 := by
    have h1 := card_union_le E0 (E1 ∪ (E2 ∪ E3))
    have h2 := card_union_le E1 (E2 ∪ E3)
    have h3 := card_union_le E2 E3
    have cE0 : E0.card = 1 := card_singleton a
    change (E0 ∪ (E1 ∪ (E2 ∪ E3))).card ≤ 15
    omega
  have hne : (S \ E).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter S E
    have hinter : (S ∩ E).card ≤ E.card := Finset.card_le_card inter_subset_right
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxS, hxE⟩ := mem_sdiff.mp hx
  have hcx : s x = s a := (mem_filter.mp hxS).2
  have hxa : x ≠ a := fun eq => hxE (mem_union_left _ (by simp [E0, eq]))
  have hxb1 : x ∉ E1 := fun h => hxE (mem_union_right _ (mem_union_left _ h))
  have hxa2 : x ∉ E2 := fun h => hxE (mem_union_right _ (mem_union_right _ (mem_union_left _ h)))
  have hxb3 : x ∉ E3 := fun h => hxE (mem_union_right _ (mem_union_right _ (mem_union_right _ h)))
  have hml := moore_layers (G := G) hc no4 no6 no8 x
  set P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
  set P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
  set P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
  have hdx : G.degree x = 3 := deg_of_color_a hcx hxa
  have cP2 : P2.card = 6 := by
    rw [card_sigma]
    have h1 : ∀ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card = 2 := by
      intro u hu
      have hxu := (G.mem_neighborFinset _ _).1 hu
      have hub : u ≠ b := fun eq => hxb1 ((G.mem_neighborFinset _ _).2 (eq ▸ hxu).symm)
      rw [eraseCard hxu.symm, deg_of_color_b (hcx ▸ (hc hxu).symm) hub]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hdx]
  have cP3 : P3.card = 12 := by
    rw [card_sigma]
    have h1 : ∀ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card = 2 := by
      rintro ⟨u, v⟩ hp
      simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
      have hva : v ≠ a := by
        rintro rfl
        exact hxa2 (mem_biUnion.mpr ⟨u, (G.mem_neighborFinset _ _).2 hp.2.2.symm,
          mem_erase.mpr ⟨hp.2.1.symm, (G.mem_neighborFinset _ _).2 hp.1.symm⟩⟩)
      rw [eraseCard hp.2.2.symm, deg_of_color_a (hcx ▸ same_of_adj2 hc hp.1 hp.2.2) hva]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, cP2]
  have cP4 : P4.card = 24 := by
    rw [card_sigma]
    have h1 : ∀ q ∈ P3, ((G.neighborFinset q.2).erase q.1.2).card = 2 := by
      rintro ⟨⟨u, v⟩, w⟩ hq
      simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq
      have hwb : w ≠ b := by
        rintro rfl
        exact hxb3 (mem_biUnion.mpr ⟨v, (G.mem_neighborFinset _ _).2 hq.2.2.symm,
          mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hq.2.1.symm, (G.mem_neighborFinset _ _).2 hq.1.2.2.symm⟩,
            mem_erase.mpr ⟨hq.1.2.1.symm, (G.mem_neighborFinset _ _).2 hq.1.1.symm⟩⟩⟩)
      rw [eraseCard hq.2.2.symm, deg_of_color_b (hcx ▸ diff_of_adj3 hc hq.1.1 hq.1.2.2 hq.2.2) hwb]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, cP3]
  have hS : (univ.filter fun z => s z = s x) = S := by
    ext z; simp [S, hcx]
  rw [hS] at hml
  change 1 + P2.card + P4.card ≤ S.card at hml
  change 31 ≤ S.card
  omega

end W2GirthTen
-- ===== End GirthTen.lean =====

-- ===== Begin QuarticStruct.lean =====
namespace W2QuarticStruct

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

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
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨hbc, hbd, hab.symm⟩, ⟨hcd, hac.symm⟩, had.symm⟩
  · simp

private theorem cycle5 {a b c d e : V}
    (hnd : [b, c, d, e, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e) (e5 : G.Adj e a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private theorem cycle6 {a b c d e f : V}
    (hnd : [b, c, d, e, f, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d)
    (e4 : G.Adj d e) (e5 : G.Adj e f) (e6 : G.Adj f a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 .nil))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private theorem cycle8 {a b c d e f g h : V}
    (hnd : [b, c, d, e, f, g, h, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e)
    (e5 : G.Adj e f) (e6 : G.Adj f g) (e7 : G.Adj g h) (e8 : G.Adj h a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4
    (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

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
      simpa [hilast] using hadj
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rw [cycleGraph_adj'] at hab
  have hsub1 : ∀ x y : Fin n, (x - y).val = 1 → (y.val + 1) % n = x.val := by
    intro x y h
    rw [Fin.val_sub] at h
    have hx := x.isLt; have hy := y.isLt
    by_cases hlt : n - y.val + x.val < n
    · rw [Nat.mod_eq_of_lt hlt] at h
      have hy_last : y.val = n - 1 := by omega
      have hx0 : x.val = 0 := by omega
      rw [hy_last, hx0, show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases hab with h | h
  · have heq : a = ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (hsub1 a b h).symm
    rw [heq]; exact (hf_step b).symm
  · have heq : b = ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (hsub1 b a h).symm
    rw [heq]; exact hf_step a

/-- Passing to the connected component of `v0` preserves all degrees, `C₄`-freeness, and
triangle-freeness of `v0`, while lifting any subgraph copy back to `G`. -/
theorem component_reduction [Fintype V] [DecidableRel G.Adj] (v0 : V)
    (h4 : ∀ x, G.degree x = 4)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b : V, G.Adj v0 a → G.Adj v0 b → ¬ G.Adj a b) :
    let S : Set V := {x | G.Reachable v0 x}
    ∀ [Fintype S] [DecidableRel (G.induce S).Adj],
    let H := G.induce S
    let r : S := ⟨v0, Reachable.refl v0⟩
    H.Connected ∧
    (∀ x : S, H.degree x = 4) ∧
    (∀ a x b y : S, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) ∧
    (∀ a b : S, H.Adj r a → H.Adj r b → ¬ H.Adj a b) ∧
    (∀ n : ℕ, cycleGraph n ⊑ H → cycleGraph n ⊑ G) := by
  classical
  intro S _ _ H r
  have : Nonempty S := ⟨r⟩
  have hreach_r : ∀ x : S, H.Reachable r x := by
    intro x
    obtain ⟨p⟩ := x.property
    have hmem : ∀ z ∈ p.support, z ∈ S := fun z hz => (p.takeUntil z hz).reachable
    exact ⟨p.induce S hmem⟩
  have hconn : H.Connected := by
    refine SimpleGraph.Connected.mk ?_
    intro x y
    exact (hreach_r x).symm.trans (hreach_r y)
  have hdeg : ∀ x : S, H.degree x = 4 := by
    intro x
    have hsub : G.neighborSet x.val ⊆ S := fun y hy => x.property.trans hy.reachable
    have h1 := SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (s := S) hsub
    convert h1.trans (h4 x.val)
  have hc4' : ∀ a x b y : S, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y := by
    intro a x b y e1 e2 e3 e4
    rcases hc4 a.val x.val b.val y.val e1 e2 e3 e4 with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  have htf' : ∀ a b : S, H.Adj r a → H.Adj r b → ¬ H.Adj a b :=
    fun a b ha hb hab => htf a.val b.val ha hb hab
  have hlift : ∀ n : ℕ, cycleGraph n ⊑ H → cycleGraph n ⊑ G := by
    intro n ⟨f⟩
    exact ⟨(Embedding.induce S).toCopy.comp f⟩
  exact ⟨hconn, hdeg, hc4', htf', hlift⟩

/-- Unconditional 2-ball lower bound around a triangle-free vertex `v0` in a 4-regular `C₄`-free
graph: `1 + 4 + 12 = 17 ≤ Fintype.card V`. -/
theorem seventeen_of_tri_free_vertex [Fintype V] [DecidableRel G.Adj] (v0 : V)
    (h4 : ∀ x, G.degree x = 4)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (htf : ∀ a b : V, G.Adj v0 a → G.Adj v0 b → ¬ G.Adj a b) :
    17 ≤ Fintype.card V := by
  classical
  let A0 : Finset V := {v0}
  let A1 : Finset V := G.neighborFinset v0
  let P2 := A1.sigma fun a => (G.neighborFinset a).erase v0
  let f2 : (Σ _a : V, V) → V := fun p => p.2
  have inj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨a1, y1⟩ h1 ⟨a2, y2⟩ h2 eq
    change y1 = y2 at eq; subst eq
    simp only [P2, A1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    by_contra hne
    have ha12 : a1 ≠ a2 := fun eq => hne (by subst eq; rfl)
    exact no4 (cycle4 h1.1.ne h1.2.1.symm h2.1.ne h1.2.2.ne ha12 h2.2.2.ne.symm
      h1.1 h1.2.2 h2.2.2.symm h2.1.symm)
  let A2 : Finset V := P2.image f2
  have cA0 : A0.card = 1 := card_singleton v0
  have cA1 : A1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 v0]
  have cP2 : P2.card = 12 := by
    rw [card_sigma]
    have hterm : ∀ a ∈ A1, ((G.neighborFinset a).erase v0).card = 3 := by
      intro a ha
      have e : G.Adj v0 a := (G.mem_neighborFinset _ _).1 ha
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 e.symm), card_neighborFinset_eq_degree, h4 a]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, cA1]
  have cA2 : A2.card = 12 := by rw [card_image_of_injOn inj2, cP2]
  have d01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    have : z = v0 := by simpa [A0] using hz0
    subst this; exact (G.mem_neighborFinset _ _).1 hz1 |>.ne rfl
  have d02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]; intro z hz0 hz2
    have hzu : z = v0 := by simpa [A0] using hz0
    obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy
    simp only [P2, mem_sigma, mem_erase] at hp
    exact hp.2.1 (hy.trans hzu)
  have d12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy; subst hy
    simp only [P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp hz1
    exact htf a y hp.1 hz1 hp.2.2
  have hcard := Finset.card_le_card (show A0 ∪ (A1 ∪ A2) ⊆ univ from subset_univ _)
  rw [card_univ, card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d01, d02⟩),
    card_union_of_disjoint d12, cA0, cA1, cA2] at hcard
  omega

/-- Intersecting-pairs bound for 4-regular bipartite 4-step midpoints:
if `|A| = 4`, `|B| = 4`, `|A ∩ B| ≤ 1`, and `E ⊆ (A ×ˢ B)` avoids diagonal pairs and has every
two pairs sharing a coordinate (in any position), then `E.card ≤ 6`. -/
private lemma intersecting_pairs_le_six [DecidableEq V] {A B : Finset V}
    (cA : A.card = 4) (cB : B.card = 4) (cI : (A ∩ B).card ≤ 1)
    {E : Finset (V × V)}
    (hEsub : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≠ p.2)
    (hint : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 = q.2 ∨ p.2 = q.1) :
    E.card ≤ 6 := by
  classical
  -- Helper for disjoint sets X, Y: any family of coordinate-intersecting pairs has card ≤ max |X| |Y|.
  have disj_bound : ∀ (X Y : Finset V) (F : Finset (V × V)),
      Disjoint X Y →
      (∀ p ∈ F, p.1 ∈ X ∧ p.2 ∈ Y) →
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 ∨ p.2 = q.2) →
      F.card ≤ max X.card Y.card := by
    intro X Y F _ hFsub hFint
    by_cases hemp : F = ∅
    · simp [hemp]
    obtain ⟨⟨a0, b0⟩, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    by_cases hall1 : ∀ p ∈ F, p.1 = a0
    · have hsub : F ⊆ ({a0} : Finset V) ×ˢ Y := by
        intro p hp
        exact mem_product.mpr ⟨mem_singleton.mpr (hall1 p hp), (hFsub p hp).2⟩
      have hle := card_le_card hsub
      rw [card_product, card_singleton, one_mul] at hle
      exact hle.trans (le_max_right _ _)
    · push Not at hall1
      obtain ⟨⟨a1, b1⟩, hp1, ha10⟩ := hall1
      have hb10 : b1 = b0 := by
        rcases hFint _ hp1 _ hp0 with h | h
        · exact (ha10 h).elim
        · exact h
      have hall2 : ∀ q ∈ F, q.2 = b0 := by
        intro q hq
        by_contra hq2
        have h1 : q.1 = a0 := (hFint q hq _ hp0).resolve_right hq2
        have h2 : q.1 = a1 := (hFint q hq _ hp1).resolve_right (hb10 ▸ hq2)
        exact ha10 (h2.symm.trans h1)
      have hsub : F ⊆ X ×ˢ ({b0} : Finset V) := by
        intro q hq
        exact mem_product.mpr ⟨(hFsub q hq).1, mem_singleton.mpr (hall2 q hq)⟩
      have hle := card_le_card hsub
      rw [card_product, card_singleton, mul_one] at hle
      exact hle.trans (le_max_left _ _)
  by_cases hI0 : A ∩ B = ∅
  · have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hI0
    have hle := disj_bound A B E hdisj (fun p hp => ⟨(hEsub p hp).1, (hEsub p hp).2.1⟩) (fun p hp q hq => by
      rcases hint p hp q hq with h | h | h | h
      · left; exact h
      · right; exact h
      · exact (Finset.disjoint_left.mp hdisj (hEsub p hp).1 (h ▸ (hEsub q hq).2.1)).elim
      · exact (Finset.disjoint_left.mp hdisj (hEsub q hq).1 (h.symm ▸ (hEsub p hp).2.1)).elim)
    rw [cA, cB] at hle; omega
  · have cI1 : (A ∩ B).card = 1 := by
      have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)
      omega
    obtain ⟨c, hcI⟩ := Finset.card_eq_one.mp cI1
    have hcA : c ∈ A := (mem_inter.mp (by rw [hcI]; simp)).1
    have hcB : c ∈ B := (mem_inter.mp (by rw [hcI]; simp)).2
    have hdisj : Disjoint (A.erase c) (B.erase c) := by
      rw [Finset.disjoint_left]; intro z hzA hzB
      have hzI : z ∈ A ∩ B := mem_inter.mpr ⟨mem_of_mem_erase hzA, mem_of_mem_erase hzB⟩
      rw [hcI, mem_singleton] at hzI
      exact (mem_erase.mp hzA).1 hzI
    let Ehit := E.filter fun p => p.1 = c ∨ p.2 = c
    let Emiss := E.filter fun p => ¬ (p.1 = c ∨ p.2 = c)
    have hsplit : Ehit.card + Emiss.card = E.card :=
      card_filter_add_card_filter_not (s := E) (p := fun p => p.1 = c ∨ p.2 = c)
    have hEmiss_le : Emiss.card ≤ 3 := by
      have hsub : ∀ p ∈ Emiss, p.1 ∈ A.erase c ∧ p.2 ∈ B.erase c := by
        intro p hp
        obtain ⟨hpE, hnc⟩ := mem_filter.mp hp
        push Not at hnc
        exact ⟨mem_erase.mpr ⟨hnc.1, (hEsub p hpE).1⟩, mem_erase.mpr ⟨hnc.2, (hEsub p hpE).2.1⟩⟩
      have hle := disj_bound (A.erase c) (B.erase c) Emiss hdisj hsub (fun p hp q hq => by
        rcases hint p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 with h | h | h | h
        · left; exact h
        · right; exact h
        · exact (Finset.disjoint_left.mp hdisj (hsub p hp).1 (h ▸ (hsub q hq).2)).elim
        · exact (Finset.disjoint_left.mp hdisj (hsub q hq).1 (h.symm ▸ (hsub p hp).2)).elim)
      rw [card_erase_of_mem hcA, card_erase_of_mem hcB, cA, cB] at hle
      omega
    by_cases hmiss0 : Emiss = ∅
    · have hEhit_le : Ehit.card ≤ 6 := by
        have hsub : Ehit ⊆ (({c} : Finset V) ×ˢ B.erase c) ∪ (A.erase c ×ˢ ({c} : Finset V)) := by
          intro p hp
          obtain ⟨hpE, hc12⟩ := mem_filter.mp hp
          obtain ⟨hpA, hpB, hpne⟩ := hEsub p hpE
          rcases hc12 with h1 | h2
          · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h1, mem_erase.mpr ⟨h1 ▸ hpne.symm, hpB⟩⟩)
          · exact mem_union_right _ (mem_product.mpr ⟨mem_erase.mpr ⟨h2 ▸ hpne, hpA⟩, mem_singleton.mpr h2⟩)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_product, card_product, card_singleton, card_erase_of_mem hcA,
          card_erase_of_mem hcB, cA, cB] at hle
        omega
      rw [hmiss0, card_empty] at hsplit; omega
    · obtain ⟨⟨a0, b0⟩, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hmiss0
      obtain ⟨hp0E, hp0nc⟩ := mem_filter.mp hp0
      push Not at hp0nc
      have ha0A : a0 ∈ A.erase c := mem_erase.mpr ⟨hp0nc.1, (hEsub _ hp0E).1⟩
      have hb0B : b0 ∈ B.erase c := mem_erase.mpr ⟨hp0nc.2, (hEsub _ hp0E).2.1⟩
      have hEhit_le2 : Ehit.card ≤ 2 := by
        have hsub : Ehit ⊆ {(c, b0), (a0, c)} := by
          intro ⟨u, v⟩ hq
          obtain ⟨hqE, hqc⟩ := mem_filter.mp hq
          obtain ⟨huA, hvB, huv⟩ := hEsub _ hqE
          have hi := hint (u, v) hqE (a0, b0) hp0E
          dsimp only at hi huA hvB huv hqc
          rcases hqc with hu_eq | hv_eq
          · rw [hu_eq] at hi huv ⊢
            have hv_ne : v ≠ c := huv.symm
            have hv_a0 : v ≠ a0 := fun eq => Finset.disjoint_left.mp hdisj ha0A (mem_erase.mpr ⟨hp0nc.1, eq ▸ hvB⟩)
            have hv_b0 : v = b0 := by
              rcases hi with h | h | h | h
              · exact (hp0nc.1 h.symm).elim
              · exact h
              · exact (hp0nc.2 h.symm).elim
              · exact (hv_a0 h).elim
            rw [hv_b0]; simp
          · rw [hv_eq] at hi huv ⊢
            have hu_ne : u ≠ c := huv
            have hu_b0 : u ≠ b0 := fun eq => Finset.disjoint_left.mp hdisj (mem_erase.mpr ⟨hu_ne, huA⟩) (eq ▸ hb0B)
            have hu_a0 : u = a0 := by
              rcases hi with h | h | h | h
              · exact h
              · exact (hp0nc.2 h.symm).elim
              · exact (hu_b0 h).elim
              · exact (hp0nc.1 h.symm).elim
            rw [hu_a0]; simp
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
      omega

/-- Bipartite 4-regular bounds (avoiding `C₄` and `C₈`):
- equal colour classes `|W_0| = |W_1|`,
- `19 ≤ |W_i|` and `38 ≤ |W|` (via the `≤ 6` intersecting-pairs 4-step midpoint counting bound,
  eliminating `PG(2,3)` on 26 vertices and all orders `≤ 36`),
- `∀ x, ∃ w, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length` (`diam ≥ 4` from every vertex),
- exact girth-10 Moore bound `121 ≤ |W_i|` and `242 ≤ |W|` when 6-cycles are absent. -/
theorem bipartite_quartic_bounds [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (h4 : ∀ x, G.degree x = 4)
    (c : V → Fin 2) (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    (univ.filter fun v => c v = 0).card = (univ.filter fun v => c v = 1).card ∧
    (∀ i : Fin 2, 19 ≤ (univ.filter fun v => c v = i).card) ∧
    38 ≤ Fintype.card V ∧
    (∀ x : V, ∃ w : V, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length) ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      (∀ i : Fin 2, 121 ≤ (univ.filter fun v => c v = i).card) ∧ 242 ≤ Fintype.card V) := by
  classical
  -- Step 1: Equal colour classes by double counting edges.
  have heq : (univ.filter fun v => c v = 0).card = (univ.filter fun v => c v = 1).card := by
    let A := univ.filter fun v => c v = 0
    let B := univ.filter fun v => c v = 1
    have hA : ∑ v ∈ A, (B.filter fun w => G.Adj v w).card = 4 * A.card := by
      have hterm : ∀ v ∈ A, (B.filter fun w => G.Adj v w).card = 4 := by
        intro v hv
        have hv0 : c v = 0 := (mem_filter.mp hv).2
        have hfeq : B.filter (fun w => G.Adj v w) = G.neighborFinset v := by
          ext w; simp only [B, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨by have := hc h; omega, h⟩⟩
        rw [hfeq, card_neighborFinset_eq_degree, h4 v]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    have hB : ∑ w ∈ B, (A.filter fun v => G.Adj v w).card = 4 * B.card := by
      have hterm : ∀ w ∈ B, (A.filter fun v => G.Adj v w).card = 4 := by
        intro w hw
        have hw1 : c w = 1 := (mem_filter.mp hw).2
        have hfeq : A.filter (fun v => G.Adj v w) = G.neighborFinset w := by
          ext v; simp only [A, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨fun h => h.2.symm, fun h => ⟨by have := hc h; omega, h.symm⟩⟩
        rw [hfeq, card_neighborFinset_eq_degree, h4 w]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ v ∈ A, (B.filter fun w => G.Adj v w).card =
        ∑ w ∈ B, (A.filter fun v => G.Adj v w).card := by
      simp only [card_filter]; exact sum_comm
    change A.card = B.card; omega
  have hpart : (univ.filter fun v => c v = 0).card + (univ.filter fun v => c v = 1).card =
      Fintype.card V := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset V)) (p := fun v => c v = 0)
    have hfeq : (univ.filter fun v => ¬ c v = 0) = (univ.filter fun v => c v = 1) := by
      ext v; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfeq, card_univ] at h1; exact h1
  -- Step 2: 19 ≤ |S| for each colour class S via 108 * |S| ≤ 6 * |S| * (|S| - 1).
  have h19_side : ∀ col : Fin 2, 19 ≤ (univ.filter fun v => c v = col).card := by
    intro col
    let S := univ.filter fun v => c v = col
    have hSne : 0 < S.card := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
      change 0 < (univ.filter fun v => c v = col).card
      rcases (show col = 0 ∨ col = 1 by omega) with rfl | rfl <;> omega
    let P : V → Finset (V × V) := fun x =>
      (G.neighborFinset x).offDiag.biUnion fun ij =>
        ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)
    -- Each P x has cardinality 12 * 9 = 108 and is a subset of S.offDiag.
    have hP_card : ∀ x ∈ S, (P x).card = 108 := by
      intro x _
      have hdisj : ((G.neighborFinset x).offDiag : Set (V × V)).PairwiseDisjoint
          (fun ij => ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)) := by
        intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨p, q⟩ hp1 hp2
        obtain ⟨hi1, hj1, _⟩ := mem_offDiag.mp h1
        obtain ⟨hi2, hj2, _⟩ := mem_offDiag.mp h2
        obtain ⟨hp1', hq1'⟩ := mem_product.mp hp1
        obtain ⟨hp2', hq2'⟩ := mem_product.mp hp2
        have hpx : p ≠ x := (mem_erase.mp hp1').1
        have hqx : q ≠ x := (mem_erase.mp hq1').1
        have hi_eq : i1 = i2 := by
          by_contra hne_i
          exact no4 (cycle4 ((G.mem_neighborFinset _ _).1 hi1).ne hpx.symm
            ((G.mem_neighborFinset _ _).1 hi2).ne
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp1')).ne hne_i
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp2')).ne.symm
            ((G.mem_neighborFinset _ _).1 hi1)
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp1'))
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp2')).symm
            ((G.mem_neighborFinset _ _).1 hi2).symm)
        have hj_eq : j1 = j2 := by
          by_contra hne_j
          exact no4 (cycle4 ((G.mem_neighborFinset _ _).1 hj1).ne hqx.symm
            ((G.mem_neighborFinset _ _).1 hj2).ne
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq1')).ne hne_j
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq2')).ne.symm
            ((G.mem_neighborFinset _ _).1 hj1)
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq1'))
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq2')).symm
            ((G.mem_neighborFinset _ _).1 hj2).symm)
        exact hne (Prod.ext hi_eq hj_eq)
      rw [card_biUnion hdisj]
      have hterm : ∀ ij ∈ (G.neighborFinset x).offDiag,
          (((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card = 9 := by
        intro ⟨i, j⟩ hij
        obtain ⟨hi, hj, _⟩ := mem_offDiag.mp hij
        rw [card_product,
          card_erase_of_mem ((G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hi).symm),
          card_erase_of_mem ((G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hj).symm),
          card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, h4 i, h4 j]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, offDiag_card,
        card_neighborFinset_eq_degree, h4 x]
    have hP_sub : ∀ x ∈ S, P x ⊆ S.offDiag := by
      intro x hx pq hpq
      obtain ⟨⟨i, j⟩, hij, hpq'⟩ := mem_biUnion.mp hpq
      obtain ⟨hi, hj, hij_ne⟩ := mem_offDiag.mp hij
      obtain ⟨hp, hq⟩ := mem_product.mp hpq'
      have exi : G.Adj x i := (G.mem_neighborFinset _ _).1 hi
      have exj : G.Adj x j := (G.mem_neighborFinset _ _).1 hj
      have eip : G.Adj i pq.1 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp)
      have ejq : G.Adj j pq.2 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq)
      have hpx : pq.1 ≠ x := (mem_erase.mp hp).1
      have hcx : c x = col := (mem_filter.mp hx).2
      have hcp : c pq.1 = col := by have := hc exi; have := hc eip; omega
      have hcq : c pq.2 = col := by have := hc exj; have := hc ejq; omega
      have hpq_ne : pq.1 ≠ pq.2 := by
        intro eq
        exact no4 (cycle4 exi.ne hpx.symm exj.ne eip.ne hij_ne (eq ▸ ejq.ne.symm)
          exi eip (eq ▸ ejq.symm) exj.symm)
      exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcp⟩, mem_filter.mpr ⟨mem_univ _, hcq⟩, hpq_ne⟩
    -- Each (p, q) ∈ S.offDiag belongs to at most 6 sets P x (via intersecting_pairs_le_six!).
    have hmid_le6 : ∀ pq ∈ S.offDiag, (S.filter fun x => pq ∈ P x).card ≤ 6 := by
      intro ⟨p, q⟩ hpq
      obtain ⟨hpS, hqS, hpq_ne⟩ := mem_offDiag.mp hpq
      have hcp : c p = col := (mem_filter.mp hpS).2
      have hcq : c q = col := (mem_filter.mp hqS).2
      let M := S.filter fun x => (p, q) ∈ P x
      -- For each x ∈ M, extract its unique pair (i, j) ∈ N(p) × N(q) with i ≠ j and x ~ i, x ~ j.
      have hex_ij : ∀ x ∈ M, ∃ i j : V,
          G.Adj x i ∧ G.Adj x j ∧ i ≠ j ∧ G.Adj i p ∧ G.Adj j q ∧ x ≠ p ∧ x ≠ q := by
        intro x hx
        obtain ⟨_, hmem⟩ := mem_filter.mp hx
        obtain ⟨⟨i, j⟩, hij, hpq'⟩ := mem_biUnion.mp hmem
        obtain ⟨hi, hj, hij_ne⟩ := mem_offDiag.mp hij
        obtain ⟨hp', hq'⟩ := mem_product.mp hpq'
        exact ⟨i, j, (G.mem_neighborFinset _ _).1 hi, (G.mem_neighborFinset _ _).1 hj, hij_ne,
          (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp'),
          (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq'),
          (mem_erase.mp hp').1.symm, (mem_erase.mp hq').1.symm⟩
      let phi : V → V × V := fun x =>
        if hx : x ∈ M then
          let i := Classical.choose (hex_ij x hx)
          let j := Classical.choose (Classical.choose_spec (hex_ij x hx))
          (i, j)
        else (p, q)
      have hphi_spec : ∀ x ∈ M,
          G.Adj x (phi x).1 ∧ G.Adj x (phi x).2 ∧ (phi x).1 ≠ (phi x).2 ∧
          G.Adj (phi x).1 p ∧ G.Adj (phi x).2 q ∧ x ≠ p ∧ x ≠ q := by
        intro x hx
        dsimp only [phi]
        rw [dif_pos hx]
        exact Classical.choose_spec (Classical.choose_spec (hex_ij x hx))
      have hphi_inj : Set.InjOn phi (M : Set V) := by
        intro x1 hx1 x2 hx2 heq
        by_contra h12
        obtain ⟨ex1i, ex1j, hij, _, _, _, _⟩ := hphi_spec x1 hx1
        obtain ⟨ex2i, ex2j, _, _, _, _, _⟩ := hphi_spec x2 hx2
        have h1 : (phi x2).1 = (phi x1).1 := congrArg Prod.fst heq.symm
        have h2 : (phi x2).2 = (phi x1).2 := congrArg Prod.snd heq.symm
        rw [h1] at ex2i
        rw [h2] at ex2j
        exact no4 (cycle4 ex1i.ne h12 ex1j.ne ex2i.ne.symm hij ex2j.ne ex1i ex2i.symm ex2j ex1j.symm)
      let E := M.image phi
      have hEM : E.card = M.card := card_image_of_injOn hphi_inj
      rw [← hEM]
      have cI : ((G.neighborFinset p) ∩ (G.neighborFinset q)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro z1 hz1 z2 hz2
        by_contra h12
        have e1p : G.Adj p z1 := (G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).1
        have e1q : G.Adj q z1 := (G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2
        have e2p : G.Adj p z2 := (G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).1
        have e2q : G.Adj q z2 := (G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).2
        exact no4 (cycle4 e1p.ne hpq_ne e2p.ne e1q.ne.symm h12 e2q.ne e1p e1q.symm e2q e2p.symm)
      apply intersecting_pairs_le_six (A := G.neighborFinset p) (B := G.neighborFinset q)
        (by rw [card_neighborFinset_eq_degree, h4 p])
        (by rw [card_neighborFinset_eq_degree, h4 q]) cI
      · intro r hr
        obtain ⟨x, hxM, rfl⟩ := mem_image.mp hr
        obtain ⟨_, _, hij, eip, ejq, _, _⟩ := hphi_spec x hxM
        exact ⟨(G.mem_neighborFinset _ _).2 eip.symm, (G.mem_neighborFinset _ _).2 ejq.symm, hij⟩
      · intro r1 hr1 r2 hr2
        obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hr1
        obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hr2
        by_cases h12 : x1 = x2
        · subst h12; left; rfl
        by_contra hdisj
        push Not at hdisj
        obtain ⟨hi12, hj12, hi1j2, hj1i2⟩ := hdisj
        obtain ⟨ex1i1, ex1j1, hi1j1, ei1p, ej1q, hx1p, hx1q⟩ := hphi_spec x1 hx1
        obtain ⟨ex2i2, ex2j2, hi2j2, ei2p, ej2q, hx2p, hx2q⟩ := hphi_spec x2 hx2
        have hcx1 : c x1 = col := (mem_filter.mp (mem_filter.mp hx1).1).2
        have hcx2 : c x2 = col := (mem_filter.mp (mem_filter.mp hx2).1).2
        have hci1 : c (phi x1).1 ≠ col := by have := hc ei1p; omega
        have hcj1 : c (phi x1).2 ≠ col := by have := hc ej1q; omega
        have hci2 : c (phi x2).1 ≠ col := by have := hc ei2p; omega
        have hcj2 : c (phi x2).2 ≠ col := by have := hc ej2q; omega
        -- Build C₈: p - i1 - x1 - j1 - q - j2 - x2 - i2 - p!
        have hnd : [(phi x1).1, x1, (phi x1).2, q, (phi x2).2, x2, (phi x2).1, p].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          refine ⟨⟨fun h => hci1 ((congrArg c h).trans hcx1), hi1j1, fun h => hci1 ((congrArg c h).trans hcq), hi1j2,
            fun h => hci1 ((congrArg c h).trans hcx2), hi12, fun h => hci1 ((congrArg c h).trans hcp)⟩,
            ⟨fun h => hcj1 ((congrArg c h.symm).trans hcx1), hx1q, fun h => hcj2 ((congrArg c h.symm).trans hcx1), h12,
              fun h => hci2 ((congrArg c h.symm).trans hcx1), hx1p⟩,
            ⟨fun h => hcj1 ((congrArg c h).trans hcq), hj12, fun h => hcj1 ((congrArg c h).trans hcx2), hj1i2,
              fun h => hcj1 ((congrArg c h).trans hcp)⟩,
            ⟨fun h => hcj2 ((congrArg c h.symm).trans hcq), hx2q.symm, fun h => hci2 ((congrArg c h.symm).trans hcq),
              hpq_ne.symm⟩,
            ⟨fun h => hcj2 ((congrArg c h).trans hcx2), hi2j2.symm, fun h => hcj2 ((congrArg c h).trans hcp)⟩,
            ⟨fun h => hci2 ((congrArg c h.symm).trans hcx2), hx2p⟩, fun h => hci2 ((congrArg c h).trans hcp)⟩
        exact no8 (cycle8 hnd ei1p.symm ex1i1.symm ex1j1 ej1q ej2q.symm ex2j2.symm ex2i2 ei2p)
    -- Double count pairs (x, pq) ∈ S × S.offDiag with pq ∈ P x.
    have hleft : ∑ x ∈ S, (S.offDiag.filter fun pq => pq ∈ P x).card = 108 * S.card := by
      have hterm : ∀ x ∈ S, (S.offDiag.filter fun pq => pq ∈ P x).card = 108 := by
        intro x hx
        have hfeq : S.offDiag.filter (fun pq => pq ∈ P x) = P x := by
          ext pq; simp only [mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hP_sub x hx h, h⟩⟩
        rw [hfeq, hP_card x hx]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ x ∈ S, (S.offDiag.filter fun pq => pq ∈ P x).card =
        ∑ pq ∈ S.offDiag, (S.filter fun x => pq ∈ P x).card := by
      simp only [card_filter]; exact sum_comm
    have hright : ∑ pq ∈ S.offDiag, (S.filter fun x => pq ∈ P x).card ≤ 6 * S.offDiag.card := by
      calc ∑ pq ∈ S.offDiag, (S.filter fun x => pq ∈ P x).card
          ≤ ∑ _pq ∈ S.offDiag, 6 := sum_le_sum hmid_le6
        _ = 6 * S.offDiag.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hbound : 108 * S.card ≤ 6 * (S.card * S.card - S.card) := by
      rw [offDiag_card] at hright; omega
    have hdiv : 18 * S.card ≤ S.card * S.card - S.card := by omega
    have hmul : 19 * S.card ≤ S.card * S.card := by omega
    have hge19 : 19 ≤ S.card := by nlinarith
    exact hge19
  have h38 : 38 ≤ Fintype.card V := by
    have h0 := h19_side 0; have h1 := h19_side 1; omega
  -- Step 3: Diameter ≥ 4 from every vertex x (at most 1 + 12 = 13 < 19 same-colour vertices within dist ≤ 3).
  have hdist4 : ∀ x : V, ∃ w : V, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length := by
    intro x
    let Ball2 : Finset V := insert x ((G.neighborFinset x).biUnion fun u => (G.neighborFinset u).erase x)
    have hBall2_le : Ball2.card ≤ 13 := by
      have hbi : ((G.neighborFinset x).biUnion fun u => (G.neighborFinset u).erase x).card ≤ 12 := by
        calc ((G.neighborFinset x).biUnion fun u => (G.neighborFinset u).erase x).card
            ≤ ∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card := card_biUnion_le
          _ = ∑ _u ∈ G.neighborFinset x, 3 := by
            apply sum_congr rfl; intro u hu
            have hxu : G.Adj x u := (G.mem_neighborFinset _ _).1 hu
            rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hxu.symm),
              card_neighborFinset_eq_degree, h4 u]
          _ = 12 := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, h4 x]
      exact (card_insert_le _ _).trans (by omega)
    have hex_far : ∃ w : V, c w = c x ∧ w ∉ Ball2 := by
      by_contra hnone; push Not at hnone
      have hsub : (univ.filter fun z => c z = c x) ⊆ Ball2 := fun z hz => hnone z (mem_filter.mp hz).2
      have := card_le_card hsub; have := h19_side (c x); omega
    obtain ⟨w, hcw, hw_not⟩ := hex_far
    refine ⟨w, hcw, fun p => ?_⟩
    by_contra hlt; apply hw_not
    match p with
    | .nil => exact mem_insert_self x _
    | .cons h1 .nil => exact (hc h1 hcw.symm).elim
    | .cons h1 (.cons h2 .nil) =>
      by_cases hwx : w = x
      · rw [hwx]; exact mem_insert_self x _
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).2 h1,
          mem_erase.mpr ⟨hwx, (G.mem_neighborFinset _ _).2 h2⟩⟩)
    | .cons h1 (.cons h2 (.cons h3 .nil)) =>
      have c1 := hc h1; have c2 := hc h2; have c3 := hc h3; omega
    | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
      simp only [Walk.length_cons] at hlt; omega
  -- Step 4: Exact girth-10 Moore bound 121 ≤ |W_i| and 242 ≤ |W| when 6-cycles are absent!
  have hg10 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      (∀ i : Fin 2, 121 ≤ (univ.filter fun v => c v = i).card) ∧ 242 ≤ Fintype.card V := by
    intro no6
    have h121 : ∀ i : Fin 2, 121 ≤ (univ.filter fun v => c v = i).card := by
      intro i
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := h19_side i; omega :
        0 < (univ.filter fun v => c v = i).card)
      have hcx : c x = i := (mem_filter.mp hx).2
      rw [← hcx]
      -- Directly count Moore layers P0 (1), P2 (12), P4 (108) from x!
      let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
      let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
      let P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
      have erase3 : ∀ {a b : V}, G.Adj a b → ((G.neighborFinset a).erase b).card = 3 := by
        intro a b hab
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab), card_neighborFinset_eq_degree, h4 a]
      have cP2 : P2.card = 12 := by
        rw [show P2.card = ∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card from card_sigma _ _]
        rw [sum_congr rfl (fun u hu => erase3 ((G.mem_neighborFinset _ _).1 hu).symm),
          sum_const, smul_eq_mul, card_neighborFinset_eq_degree, h4 x]
      have cP3 : P3.card = 36 := by
        rw [show P3.card = ∑ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card from card_sigma _ _]
        rw [sum_congr rfl (fun p hp => by
          simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
          exact erase3 hp.2.2.symm), sum_const, smul_eq_mul, cP2]
      have cP4 : P4.card = 108 := by
        rw [show P4.card = ∑ q ∈ P3, ((G.neighborFinset q.2).erase q.1.2).card from card_sigma _ _]
        rw [sum_congr rfl (fun q hq => by
          simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq
          exact erase3 hq.2.2.symm), sum_const, smul_eq_mul, cP3]
      have hml : 1 + P2.card + P4.card ≤ (univ.filter fun z => c z = c x).card :=
        W2GirthTen.moore_layers (G := G) hc no4 no6 no8 x
      omega
    have h0 := h121 0; have h1 := h121 1
    exact ⟨h121, by omega⟩
  exact ⟨heq, h19_side, h38, hdist4, hg10⟩

/-- Triangle-free 4-regular bounds:
1. With diameter `≥ 3` (and `no3`, `no4`), `18 ≤ |V|` (eliminating the 17-vertex Moore bound).
2. With girth `≥ 7` (`no5`, `no6`), `1 + 4 + 12 + 36 = 53 ≤ |V|` (exact girth-7 Moore bound). -/
theorem tri_free_quartic_bounds [Fintype V] [DecidableRel G.Adj]
    (h4 : ∀ x, G.degree x = 4)
    (no3 : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam3 : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) :
    18 ≤ Fintype.card V ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 5 ∨ w.length = 6)) →
      53 ≤ Fintype.card V) := by
  classical
  obtain ⟨u, v, huv⟩ := diam3
  have erase3 : ∀ {a b : V}, G.Adj a b → ((G.neighborFinset a).erase b).card = 3 := by
    intro a b hab
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab), card_neighborFinset_eq_degree, h4 a]
  let A0 : Finset V := {u}
  let A1 : Finset V := G.neighborFinset u
  let P2 := A1.sigma fun a => (G.neighborFinset a).erase u
  let f2 : (Σ _a : V, V) → V := fun p => p.2
  have inj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨a1, y1⟩ h1 ⟨a2, y2⟩ h2 eq
    change y1 = y2 at eq; subst eq
    simp only [P2, A1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    by_contra hne
    have ha12 : a1 ≠ a2 := fun eq => hne (by subst eq; rfl)
    exact no4 (cycle4 h1.1.ne h1.2.1.symm h2.1.ne h1.2.2.ne ha12 h2.2.2.ne.symm
      h1.1 h1.2.2 h2.2.2.symm h2.1.symm)
  let A2 : Finset V := P2.image f2
  have cA0 : A0.card = 1 := card_singleton u
  have cA1 : A1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 u]
  have cP2 : P2.card = 12 := by
    rw [card_sigma]
    rw [sum_congr rfl (fun a ha => erase3 ((G.mem_neighborFinset _ _).1 ha).symm),
      sum_const, smul_eq_mul, cA1]
  have cA2 : A2.card = 12 := by rw [card_image_of_injOn inj2, cP2]
  have d01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    have : z = u := by simpa [A0] using hz0
    subst this; exact (G.mem_neighborFinset _ _).1 hz1 |>.ne rfl
  have d02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]; intro z hz0 hz2
    have hzu : z = u := by simpa [A0] using hz0
    obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy
    simp only [P2, mem_sigma, mem_erase] at hp
    exact hp.2.1 (hy.trans hzu)
  have d12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy; subst hy
    simp only [P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp hz1
    exact no3 ⟨u, a, y, hp.1, hp.2.2, hz1.symm⟩
  have h18 : 18 ≤ Fintype.card V := by
    have hv_not : v ∉ A0 ∪ (A1 ∪ A2) := by
      simp only [mem_union, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; have : v = u := by simpa [A0] using h
        subst this; have := huv .nil; simp at this
      · intro h; have := huv (.cons ((G.mem_neighborFinset _ _).1 h) .nil); simp at this
      · intro h
        obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp h
        change y = v at hy; subst hy
        simp only [P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp
        have := huv (.cons hp.1 (.cons hp.2.2 .nil)); simp at this
    have hcard := Finset.card_le_card (show insert v (A0 ∪ (A1 ∪ A2)) ⊆ univ from subset_univ _)
    rw [card_univ, card_insert_of_notMem hv_not,
      card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d01, d02⟩),
      card_union_of_disjoint d12, cA0, cA1, cA2] at hcard
    omega
  refine ⟨h18, ?_⟩
  intro no56
  have no5 : ¬ ∃ (z : V) (w : G.Walk z z), w.IsCycle ∧ w.length = 5 :=
    fun ⟨z, w, hw, hl⟩ => no56 ⟨z, w, hw, Or.inl hl⟩
  have no6 : ¬ ∃ (z : V) (w : G.Walk z z), w.IsCycle ∧ w.length = 6 :=
    fun ⟨z, w, hw, hl⟩ => no56 ⟨z, w, hw, Or.inr hl⟩
  let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
  let f3 : (Σ _p : (Σ _a : V, V), V) → V := fun q => q.2
  have cP3 : P3.card = 36 := by
    rw [show P3.card = ∑ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card from card_sigma _ _]
    rw [sum_congr rfl (fun p hp => by
      simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
      exact erase3 hp.2.2.symm), sum_const, smul_eq_mul, cP2]
  have inj3 : Set.InjOn f3 (P3 : Set _) := by
    rintro ⟨⟨a1, b1⟩, z1⟩ h1 ⟨⟨a2, b2⟩, z2⟩ h2 eq
    change z1 = z2 at eq; subst eq
    simp only [P3, P2, A1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    obtain ⟨⟨ea1, hb1u, eb1⟩, hz1a1, ez1⟩ := h1
    obtain ⟨⟨ea2, hb2u, eb2⟩, hz1a2, ez2⟩ := h2
    have ha12 : a1 = a2 := by
      by_contra hne_a
      have hb12 : b1 ≠ b2 := fun eq => hne_a (by
        subst eq
        by_contra hne_a'
        exact no4 (cycle4 ea1.ne hb1u.symm ea2.ne eb1.ne hne_a' eb2.ne.symm ea1 eb1 eb2.symm ea2.symm))
      have hb1a2 : b1 ≠ a2 := fun eq => no3 ⟨u, a1, a2, ea1, eq ▸ eb1, ea2.symm⟩
      have hb2a1 : b2 ≠ a1 := fun eq => no3 ⟨u, a2, a1, ea2, eq ▸ eb2, ea1.symm⟩
      have hzu : z1 ≠ u := fun eq => no3 ⟨u, a1, b1, ea1, eb1, eq ▸ ez1⟩
      have hnd : [a1, b1, z1, b2, a2, u].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨eb1.ne, hz1a1.symm, hb2a1.symm, hne_a, ea1.ne.symm⟩,
          ⟨ez1.ne, hb12, hb1a2, hb1u⟩, ⟨ez2.ne.symm, hz1a2, hzu⟩, ⟨eb2.ne.symm, hb2u⟩, ea2.ne.symm⟩
      exact no6 (cycle6 hnd ea1 eb1 ez1 ez2.symm eb2.symm ea2.symm)
    subst ha12
    have hb12 : b1 = b2 := by
      by_contra hne_b
      exact no4 (cycle4 eb1.ne hz1a1.symm eb2.ne ez1.ne hne_b ez2.ne.symm eb1 ez1 ez2.symm eb2.symm)
    subst hb12; rfl
  let A3 : Finset V := P3.image f3
  have cA3 : A3.card = 36 := by rw [card_image_of_injOn inj3, cP3]
  have d03 : Disjoint A0 A3 := by
    rw [Finset.disjoint_left]; intro z hz0 hz3
    have hzu : z = u := by simpa [A0] using hz0
    obtain ⟨⟨⟨a, b⟩, y⟩, hp, hy⟩ := mem_image.mp hz3
    change y = z at hy; have hyu : y = u := hy.trans hzu
    simp only [P3, P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp
    exact no3 ⟨u, a, b, hp.1.1, hp.1.2.2, hyu ▸ hp.2.2⟩
  have d13 : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]; intro z hz1 hz3
    obtain ⟨⟨⟨a, b⟩, y⟩, hp, hy⟩ := mem_image.mp hz3
    change y = z at hy; subst hy
    simp only [P3, P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp hz1
    exact no4 (cycle4 hp.1.1.ne hp.1.2.1.symm hz1.ne hp.1.2.2.ne hp.2.1.symm hp.2.2.ne
      hp.1.1 hp.1.2.2 hp.2.2 hz1.symm)
  have d23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    obtain ⟨⟨a1, y1⟩, hp1, hy1⟩ := mem_image.mp hz2
    change y1 = z at hy1
    obtain ⟨⟨⟨a2, b2⟩, y2⟩, hp2, hy2⟩ := mem_image.mp hz3
    change y2 = z at hy2
    simp only [P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp1
    simp only [P3, P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp2
    obtain ⟨ea1, hy1u, ey1⟩ := hp1
    obtain ⟨⟨ea2, hb2u, eb2⟩, hy2a2, ey2⟩ := hp2
    rw [hy1] at hy1u ey1
    rw [hy2] at hy2a2 ey2
    by_cases ha : a1 = a2
    · subst ha; exact no3 ⟨a1, b2, z, eb2, ey2, ey1.symm⟩
    · have hb2a1 : b2 ≠ a1 := fun eq => no3 ⟨u, a2, a1, ea2, eq ▸ eb2, ea1.symm⟩
      have hnd : [a1, z, b2, a2, u].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨ey1.ne, hb2a1.symm, ha, ea1.ne.symm⟩,
          ⟨ey2.ne.symm, hy2a2, hy1u⟩, ⟨eb2.ne.symm, hb2u⟩, ea2.ne.symm⟩
      exact no5 (cycle5 hnd ea1 ey1 ey2.symm eb2.symm ea2.symm)
  have hcard := Finset.card_le_card (show A0 ∪ (A1 ∪ (A2 ∪ A3)) ⊆ univ from subset_univ _)
  rw [card_univ,
    card_union_of_disjoint (Finset.disjoint_union_right.mpr
      ⟨d01, Finset.disjoint_union_right.mpr ⟨d02, d03⟩⟩),
    card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d12, d13⟩),
    card_union_of_disjoint d23, cA0, cA1, cA2, cA3] at hcard
  omega

end W2QuarticStruct
-- ===== End QuarticStruct.lean =====

-- ===== Begin Girth7Order125.lean =====
namespace W2Girth7Order125

open SimpleGraph Finset

private lemma cycle5 {W : Type*} {H : SimpleGraph W} {a b c d e : W}
    (hnd : [b, c, d, e, a].Nodup)
    (e1 : H.Adj a b) (e2 : H.Adj b c) (e3 : H.Adj c d)
    (e4 : H.Adj d e) (e5 : H.Adj e a) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma cycle6 {W : Type*} {H : SimpleGraph W} {a b c d e f : W}
    (hnd : [b, c, d, e, f, a].Nodup)
    (e1 : H.Adj a b) (e2 : H.Adj b c) (e3 : H.Adj c d)
    (e4 : H.Adj d e) (e5 : H.Adj e f) (e6 : H.Adj f a) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 6 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 .nil))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma cycle7 {W : Type*} {H : SimpleGraph W} {a b c d e f g : W}
    (hnd : [b, c, d, e, f, g, a].Nodup)
    (e1 : H.Adj a b) (e2 : H.Adj b c) (e3 : H.Adj c d) (e4 : H.Adj d e)
    (e5 : H.Adj e f) (e6 : H.Adj f g) (e7 : H.Adj g a) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 7 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil)))))),
    ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma cycle8 {W : Type*} {H : SimpleGraph W} {a b c d e f g h : W}
    (hnd : [b, c, d, e, f, g, h, a].Nodup)
    (e1 : H.Adj a b) (e2 : H.Adj b c) (e3 : H.Adj c d) (e4 : H.Adj d e)
    (e5 : H.Adj e f) (e6 : H.Adj f g) (e7 : H.Adj g h) (e8 : H.Adj h a) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil))))))),
    ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private theorem layer_analysis
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : W)
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5)
    (hno6 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 6)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) :
    (125 ≤ Fintype.card W ∧ ∃ z : W, ∀ p : H.Walk r z, 4 ≤ p.length) ∧
    ((¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 7) → 161 ≤ Fintype.card W) := by
  have ne_of_disj : ∀ {A B : Finset W} {x y : W}, Disjoint A B → x ∈ A → y ∈ B → x ≠ y :=
    fun h hx hy he => Finset.disjoint_left.mp h hx (he ▸ hy)
  -- Layer 0 and Layer 1
  let L0 : Finset W := {r}
  let L1 : Finset W := H.neighborFinset r
  have hr0 : r ∈ L0 := mem_singleton_self r
  have hL1_card : L1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 r]
  have h01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_singleton_left, mem_neighborFinset]
    exact H.loopless.irrefl r
  -- Layer 2
  let P2 : Finset (Σ _a : W, W) := L1.sigma fun a => (H.neighborFinset a).erase r
  let f2 : (Σ _a : W, W) → W := fun p => p.2
  have hinj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨a1, u1⟩ h1 ⟨a2, u2⟩ h2 heq
    change u1 = u2 at heq
    subst heq
    simp only [P2, L1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    rcases hc4 r a1 u1 a2 h1.1 h1.2.2 h2.2.2.symm h2.1.symm with hru | ha
    · exact absurd hru.symm h1.2.1
    · subst ha; rfl
  let L2 : Finset W := P2.image f2
  have hP2_card : P2.card = 12 := by
    rw [card_sigma]
    have hterm : ∀ a ∈ L1, ((H.neighborFinset a).erase r).card = 3 := by
      intro a ha
      have hra : H.Adj r a := (mem_neighborFinset H r a).1 ha
      rw [card_erase_of_mem ((mem_neighborFinset H a r).2 hra.symm),
        card_neighborFinset_eq_degree, h4 a]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hL1_card]
  have hL2_card : L2.card = 12 := by rw [card_image_of_injOn hinj2, hP2_card]
  have h02 : Disjoint L0 L2 := by
    rw [Finset.disjoint_singleton_left]
    intro h
    obtain ⟨⟨a, u⟩, hm, heq⟩ := mem_image.mp h
    change u = r at heq
    simp only [P2, mem_sigma, mem_erase] at hm
    exact hm.2.1 heq
  have h12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨⟨a, u⟩, hm, rfl⟩ := mem_image.mp hy2
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    exact htri r a u hm.1 hm.2.2 ((mem_neighborFinset H r u).1 hy1).symm
  -- L2 is independent
  have hL2_indep : ∀ u1 ∈ L2, ∀ u2 ∈ L2, ¬ H.Adj u1 u2 := by
    intro u1 hu1 u2 hu2 hadj
    obtain ⟨⟨b1, u1'⟩, hm1, rfl⟩ := mem_image.mp hu1
    obtain ⟨⟨b2, u2'⟩, hm2, rfl⟩ := mem_image.mp hu2
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm1 hm2
    have hb1 : b1 ∈ L1 := (mem_neighborFinset H r b1).2 hm1.1
    have hb2 : b2 ∈ L1 := (mem_neighborFinset H r b2).2 hm2.1
    by_cases hb : b1 = b2
    · subst hb
      exact htri b1 u1' u2' hm1.2.2 hadj hm2.2.2.symm
    · have hnd : [b1, u1', u2', b2, r].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨ne_of_disj h12 hb1 hu1, ne_of_disj h12 hb1 hu2, hb, (ne_of_disj h01 hr0 hb1).symm⟩,
          ⟨H.ne_of_adj hadj, (ne_of_disj h12 hb2 hu1).symm, (ne_of_disj h02 hr0 hu1).symm⟩,
          ⟨(ne_of_disj h12 hb2 hu2).symm, (ne_of_disj h02 hr0 hu2).symm⟩,
          (ne_of_disj h01 hr0 hb2).symm⟩
      exact hno5 (cycle5 hnd hm1.1 hm1.2.2 hadj hm2.2.2.symm hm2.1.symm)
  -- Layer 3
  let P3 : Finset (Σ _bu : (Σ _a : W, W), W) :=
    P2.sigma fun bu => (H.neighborFinset bu.2).erase bu.1
  let f3 : (Σ _bu : (Σ _a : W, W), W) → W := fun t => t.2
  let L3 : Finset W := P3.image f3
  have h03 : Disjoint L0 L3 := by
    rw [Finset.disjoint_singleton_left]
    intro h
    obtain ⟨⟨⟨b, u⟩, y⟩, hm, heq⟩ := mem_image.mp h
    change y = r at heq
    subst y
    simp only [P3, P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    exact htri r b u hm.1.1 hm.1.2.2 hm.2.2
  have h13 : Disjoint L1 L3 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy3
    obtain ⟨⟨⟨b, u⟩, y'⟩, hm, rfl⟩ := mem_image.mp hy3
    simp only [P3, P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    have hry : H.Adj r y' := (mem_neighborFinset H r y').1 hy1
    rcases hc4 r b u y' hm.1.1 hm.1.2.2 hm.2.2 hry.symm with hru | hby
    · exact hm.1.2.1 hru.symm
    · exact hm.2.1 hby.symm
  have h23 : Disjoint L2 L3 := by
    rw [Finset.disjoint_left]
    intro y hy2 hy3
    obtain ⟨⟨⟨b, u⟩, y'⟩, hm, rfl⟩ := mem_image.mp hy3
    have hu2 : u ∈ L2 := mem_image.mpr ⟨⟨b, u⟩, (mem_sigma.mp hm).1, rfl⟩
    simp only [P3, mem_sigma, mem_erase, mem_neighborFinset] at hm
    exact hL2_indep u hu2 y' hy2 hm.2.2
  have hinj3 : Set.InjOn f3 (P3 : Set _) := by
    rintro ⟨⟨b1, u1⟩, y1⟩ h1 ⟨⟨b2, u2⟩, y2⟩ h2 heq
    change y1 = y2 at heq
    subst heq
    have hy3 : y1 ∈ L3 := mem_image.mpr ⟨⟨⟨b1, u1⟩, y1⟩, mem_coe.mp h1, rfl⟩
    have hu1_L2 : u1 ∈ L2 := mem_image.mpr ⟨⟨b1, u1⟩, (mem_sigma.mp (mem_coe.mp h1)).1, rfl⟩
    have hu2_L2 : u2 ∈ L2 := mem_image.mpr ⟨⟨b2, u2⟩, (mem_sigma.mp (mem_coe.mp h2)).1, rfl⟩
    have hp1 : (⟨b1, u1⟩ : Σ _a : W, W) ∈ P2 := (mem_sigma.mp (mem_coe.mp h1)).1
    have hp2 : (⟨b2, u2⟩ : Σ _a : W, W) ∈ P2 := (mem_sigma.mp (mem_coe.mp h2)).1
    simp only [P3, P2, L1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    have hb1 : b1 ∈ L1 := (mem_neighborFinset H r b1).2 h1.1.1
    have hb2 : b2 ∈ L1 := (mem_neighborFinset H r b2).2 h2.1.1
    have hu_eq : u1 = u2 := by
      by_contra hu_ne
      by_cases hb : b1 = b2
      · subst hb
        rcases hc4 b1 u1 y1 u2 h1.1.2.2 h1.2.2 h2.2.2.symm h2.1.2.2.symm with hby | huu
        · exact h1.2.1 hby.symm
        · exact hu_ne huu
      · have hnd : [b1, u1, y1, u2, b2, r].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h12 hb1 hu1_L2, ne_of_disj h13 hb1 hy3,
              ne_of_disj h12 hb1 hu2_L2, hb, (ne_of_disj h01 hr0 hb1).symm⟩,
            ⟨ne_of_disj h23 hu1_L2 hy3, hu_ne, (ne_of_disj h12 hb2 hu1_L2).symm,
              (ne_of_disj h02 hr0 hu1_L2).symm⟩,
            ⟨(ne_of_disj h23 hu2_L2 hy3).symm, (ne_of_disj h13 hb2 hy3).symm,
              (ne_of_disj h03 hr0 hy3).symm⟩,
            ⟨(ne_of_disj h12 hb2 hu2_L2).symm, (ne_of_disj h02 hr0 hu2_L2).symm⟩,
            (ne_of_disj h01 hr0 hb2).symm⟩
        exact hno6 (cycle6 hnd h1.1.1 h1.1.2.2 h1.2.2 h2.2.2.symm h2.1.2.2.symm h2.1.1.symm)
    have hbu_eq : (⟨b1, u1⟩ : Σ _a : W, W) = ⟨b2, u2⟩ := hinj2 hp1 hp2 hu_eq
    cases hbu_eq
    rfl
  have hL3_card : L3.card = 36 := by
    rw [card_image_of_injOn hinj3, card_sigma]
    have hterm : ∀ bu ∈ P2, ((H.neighborFinset bu.2).erase bu.1).card = 3 := by
      intro bu hbu
      simp only [P2, mem_sigma, mem_erase, mem_neighborFinset] at hbu
      rw [card_erase_of_mem ((mem_neighborFinset H bu.2 bu.1).2 hbu.2.2.symm),
        card_neighborFinset_eq_degree, h4 bu.2]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hP2_card]
  -- Layer 4
  let B3 : Finset W := L0 ∪ L1 ∪ L2 ∪ L3
  let L4 : Finset W := Finset.univ \ B3
  have hB3_card : B3.card = 53 := by
    have c01 : (L0 ∪ L1).card = 5 := by
      rw [card_union_of_disjoint h01, card_singleton, hL1_card]
    have c012 : (L0 ∪ L1 ∪ L2).card = 17 := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩), c01, hL2_card]
    rw [show B3 = L0 ∪ L1 ∪ L2 ∪ L3 from rfl,
      card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩), c012, hL3_card]
  have hcard_total : Fintype.card W = 53 + L4.card := by
    have h1 := card_sdiff_add_card_eq_card (Finset.subset_univ B3)
    rw [hB3_card, card_univ] at h1
    change L4.card + 53 = Fintype.card W at h1
    omega
  have hL34_disj : Disjoint L3 L4 := by
    rw [Finset.disjoint_left]
    intro x hx3 hx4
    exact (mem_sdiff.mp hx4).2 (mem_union_right _ hx3)
  -- Key shared lemma: every v in L3 union L4 has at most one neighbor in L3
  have hL3_deg_le1 : ∀ v ∈ L3 ∪ L4, (H.neighborFinset v ∩ L3).card ≤ 1 := by
    intro v hv
    have hv0 : v ∉ L0 := by
      rcases mem_union.mp hv with hv3 | hv4
      · exact fun h => Finset.disjoint_left.mp h03 h hv3
      · exact fun h => (mem_sdiff.mp hv4).2 (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have hv1 : v ∉ L1 := by
      rcases mem_union.mp hv with hv3 | hv4
      · exact fun h => Finset.disjoint_left.mp h13 h hv3
      · exact fun h => (mem_sdiff.mp hv4).2 (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    have hv2 : v ∉ L2 := by
      rcases mem_union.mp hv with hv3 | hv4
      · exact fun h => Finset.disjoint_left.mp h23 h hv3
      · exact fun h => (mem_sdiff.mp hv4).2 (mem_union_left _ (mem_union_right _ h))
    rw [Finset.card_le_one]
    intro y1 hy1 y2 hy2
    by_contra hy_ne
    obtain ⟨hvy1, hy1_L3⟩ := mem_inter.mp hy1
    obtain ⟨hvy2, hy2_L3⟩ := mem_inter.mp hy2
    have e_vy1 : H.Adj v y1 := (mem_neighborFinset H v y1).1 hvy1
    have e_vy2 : H.Adj v y2 := (mem_neighborFinset H v y2).1 hvy2
    obtain ⟨⟨⟨b1, u1⟩, y1'⟩, hm1, rfl⟩ := mem_image.mp hy1_L3
    obtain ⟨⟨⟨b2, u2⟩, y2'⟩, hm2, rfl⟩ := mem_image.mp hy2_L3
    have hu1_L2 : u1 ∈ L2 := mem_image.mpr ⟨⟨b1, u1⟩, (mem_sigma.mp hm1).1, rfl⟩
    have hu2_L2 : u2 ∈ L2 := mem_image.mpr ⟨⟨b2, u2⟩, (mem_sigma.mp hm2).1, rfl⟩
    simp only [P3, P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm1 hm2
    have hb1 : b1 ∈ L1 := (mem_neighborFinset H r b1).2 hm1.1.1
    have hb2 : b2 ∈ L1 := (mem_neighborFinset H r b2).2 hm2.1.1
    by_cases hu : u1 = u2
    · subst hu
      rcases hc4 u1 y1' v y2' hm1.2.2 e_vy1.symm e_vy2 hm2.2.2.symm with huv | hyy
      · exact hv2 (huv ▸ hu1_L2)
      · exact hy_ne hyy
    · by_cases hb : b1 = b2
      · subst hb
        have hnd : [u1, y1', v, y2', u2, b1].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h23 hu1_L2 hy1_L3, fun h => hv2 (h ▸ hu1_L2),
              ne_of_disj h23 hu1_L2 hy2_L3, hu, (ne_of_disj h12 hb1 hu1_L2).symm⟩,
            ⟨(H.ne_of_adj e_vy1).symm, hy_ne, (ne_of_disj h23 hu2_L2 hy1_L3).symm,
              (ne_of_disj h13 hb1 hy1_L3).symm⟩,
            ⟨H.ne_of_adj e_vy2, fun h => hv2 (h.symm ▸ hu2_L2), fun h => hv1 (h.symm ▸ hb1)⟩,
            ⟨(ne_of_disj h23 hu2_L2 hy2_L3).symm, (ne_of_disj h13 hb1 hy2_L3).symm⟩,
            (ne_of_disj h12 hb1 hu2_L2).symm⟩
        exact hno6 (cycle6 hnd hm1.1.2.2 hm1.2.2 e_vy1.symm e_vy2 hm2.2.2.symm hm2.1.2.2.symm)
      · have hnd : [b1, u1, y1', v, y2', u2, b2, r].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h12 hb1 hu1_L2, ne_of_disj h13 hb1 hy1_L3,
              fun h => hv1 (h ▸ hb1), ne_of_disj h13 hb1 hy2_L3,
              ne_of_disj h12 hb1 hu2_L2, hb, (ne_of_disj h01 hr0 hb1).symm⟩,
            ⟨ne_of_disj h23 hu1_L2 hy1_L3, fun h => hv2 (h ▸ hu1_L2),
              ne_of_disj h23 hu1_L2 hy2_L3, hu, (ne_of_disj h12 hb2 hu1_L2).symm,
              (ne_of_disj h02 hr0 hu1_L2).symm⟩,
            ⟨(H.ne_of_adj e_vy1).symm, hy_ne, (ne_of_disj h23 hu2_L2 hy1_L3).symm,
              (ne_of_disj h13 hb2 hy1_L3).symm, (ne_of_disj h03 hr0 hy1_L3).symm⟩,
            ⟨H.ne_of_adj e_vy2, fun h => hv2 (h.symm ▸ hu2_L2),
              fun h => hv1 (h.symm ▸ hb2), fun h => hv0 (h.symm ▸ hr0)⟩,
            ⟨(ne_of_disj h23 hu2_L2 hy2_L3).symm, (ne_of_disj h13 hb2 hy2_L3).symm,
              (ne_of_disj h03 hr0 hy2_L3).symm⟩,
            ⟨(ne_of_disj h12 hb2 hu2_L2).symm, (ne_of_disj h02 hr0 hu2_L2).symm⟩,
            (ne_of_disj h01 hr0 hb2).symm⟩
        exact hno8 (cycle8 hnd hm1.1.1 hm1.1.2.2 hm1.2.2 e_vy1.symm e_vy2
          hm2.2.2.symm hm2.1.2.2.symm hm2.1.1.symm)
  -- For every y in L3, its 3 non-parent neighbors lie in L3 union L4
  have hL3_split : ∀ y ∈ L3,
      (H.neighborFinset y ∩ L3).card + (H.neighborFinset y ∩ L4).card = 3 := by
    intro y hy
    obtain ⟨⟨⟨b, u⟩, y'⟩, hm, rfl⟩ := mem_image.mp hy
    have hu_L2 : u ∈ L2 := mem_image.mpr ⟨⟨b, u⟩, (mem_sigma.mp hm).1, rfl⟩
    have hm_coe : (⟨⟨b, u⟩, y'⟩ : Σ _bu : (Σ _a : W, W), W) ∈ P3 := hm
    simp only [P3, P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    have heq_set : (H.neighborFinset y').erase u =
        (H.neighborFinset y' ∩ L3) ∪ (H.neighborFinset y' ∩ L4) := by
      ext x
      simp only [mem_erase, mem_neighborFinset, mem_union, mem_inter]
      constructor
      · rintro ⟨hxu, hyx⟩
        by_cases hx3 : x ∈ L3
        · exact Or.inl ⟨hyx, hx3⟩
        · refine Or.inr ⟨hyx, mem_sdiff.mpr ⟨mem_univ x, ?_⟩⟩
          intro hxB
          have hx012 : x ∈ L0 ∨ x ∈ L1 ∨ x ∈ L2 := by
            simp only [B3, mem_union] at hxB
            tauto
          rcases hx012 with hx0 | hx1 | hx2
          · have hxr : x = r := mem_singleton.mp hx0
            rw [hxr] at hyx
            exact Finset.disjoint_left.mp h13 ((mem_neighborFinset H r y').2 hyx.symm) hy
          · have hyr : y' ≠ r := (ne_of_disj h03 hr0 hy).symm
            have hy2 : y' ∈ L2 := mem_image.mpr ⟨⟨x, y'⟩,
              mem_sigma.mpr ⟨hx1, mem_erase.mpr ⟨hyr, (mem_neighborFinset H x y').2 hyx.symm⟩⟩,
              rfl⟩
            exact Finset.disjoint_left.mp h23 hy2 hy
          · obtain ⟨⟨b', x'⟩, hmx, rfl⟩ := mem_image.mp hx2
            have hb' : b' ∈ L1 := (mem_sigma.mp hmx).1
            have hyb' : y' ≠ b' := (ne_of_disj h13 hb' hy).symm
            have hm' : (⟨⟨b', x'⟩, y'⟩ : Σ _bu : (Σ _a : W, W), W) ∈ P3 :=
              mem_sigma.mpr ⟨hmx, mem_erase.mpr ⟨hyb', (mem_neighborFinset H x' y').2 hyx.symm⟩⟩
            have heq_t : (⟨⟨b', x'⟩, y'⟩ : Σ _bu : (Σ _a : W, W), W) = ⟨⟨b, u⟩, y'⟩ :=
              hinj3 hm' hm_coe rfl
            have hxu_eq : x' = u := by
              have hbu := congrArg Sigma.fst heq_t
              exact congrArg Sigma.snd hbu
            exact hxu hxu_eq
      · rintro (⟨hyx, hx3⟩ | ⟨hyx, hx4⟩)
        · exact ⟨(ne_of_disj h23 hu_L2 hx3).symm, hyx⟩
        · refine ⟨fun h => (mem_sdiff.mp hx4).2 ?_, hyx⟩
          subst h
          exact mem_union_left _ (mem_union_right _ hu_L2)
    have hdisj : Disjoint (H.neighborFinset y' ∩ L3) (H.neighborFinset y' ∩ L4) :=
      Disjoint.mono inter_subset_right inter_subset_right hL34_disj
    rw [← card_union_of_disjoint hdisj, ← heq_set,
      card_erase_of_mem ((mem_neighborFinset H y' u).2 hm.2.2.symm),
      card_neighborFinset_eq_degree, h4 y']
  -- Double counting edges between L3 and L4
  have hdouble : ∑ y ∈ L3, (H.neighborFinset y ∩ L4).card ≤ L4.card := by
    have hcomm : ∀ (v : W) (S : Finset W), H.neighborFinset v ∩ S = S.filter (H.Adj v) := by
      intro v S; ext x
      simp only [mem_inter, mem_neighborFinset, mem_filter, and_comm]
    have heq_sum : ∑ y ∈ L3, (H.neighborFinset y ∩ L4).card =
        ∑ z ∈ L4, (H.neighborFinset z ∩ L3).card := by
      simp_rw [hcomm, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : H.Adj y z
      · simp [h, h.symm]
      · have h' : ¬ H.Adj z y := fun e => h e.symm
        simp [h, h']
    rw [heq_sum]
    calc ∑ z ∈ L4, (H.neighborFinset z ∩ L3).card
        ≤ ∑ _z ∈ L4, 1 := Finset.sum_le_sum fun z hz => hL3_deg_le1 z (mem_union_right _ hz)
      _ = L4.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  constructor
  · -- Part 1: 125 <= card W and vertex at distance >= 4 from r
    have hL4_ge72 : 72 ≤ L4.card := by
      have h72 : 72 ≤ ∑ y ∈ L3, (H.neighborFinset y ∩ L4).card := by
        calc 72 = L3.card * 2 := by rw [hL3_card]
          _ = ∑ _y ∈ L3, 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ y ∈ L3, (H.neighborFinset y ∩ L4).card := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hle1 := hL3_deg_le1 y (mem_union_left _ hy)
              have hsp := hL3_split y hy
              omega
      omega
    refine ⟨by omega, ?_⟩
    have hL4_ne : L4.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz4⟩ := hL4_ne
    have hzB : z ∉ B3 := (mem_sdiff.mp hz4).2
    have hz0 : z ∉ L0 := fun h => hzB (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have hz1 : z ∉ L1 := fun h => hzB (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    have hz2 : z ∉ L2 := fun h => hzB (mem_union_left _ (mem_union_right _ h))
    have hz3 : z ∉ L3 := fun h => hzB (mem_union_right _ h)
    refine ⟨z, fun p => ?_⟩
    match p with
    | .nil => exact absurd hr0 hz0
    | .cons h1 .nil => exact absurd ((mem_neighborFinset H r z).2 h1) hz1
    | .cons h1 (.cons h2 .nil) =>
      rename_i a
      by_cases hzr : z = r
      · exact absurd (mem_singleton.2 hzr) hz0
      · have hmem : z ∈ L2 := mem_image.2 ⟨⟨a, z⟩,
          mem_sigma.2 ⟨(mem_neighborFinset H r a).2 h1,
            mem_erase.2 ⟨hzr, (mem_neighborFinset H a z).2 h2⟩⟩, rfl⟩
        exact absurd hmem hz2
    | .cons h1 (.cons h2 (.cons h3 .nil)) =>
      rename_i a u
      by_cases hur : u = r
      · rw [hur] at h3
        exact absurd ((mem_neighborFinset H r z).2 h3) hz1
      · by_cases hza : z = a
        · rw [← hza] at h1
          exact absurd ((mem_neighborFinset H r z).2 h1) hz1
        · have hmem : z ∈ L3 := mem_image.2 ⟨⟨⟨a, u⟩, z⟩,
            mem_sigma.2 ⟨mem_sigma.2 ⟨(mem_neighborFinset H r a).2 h1,
                mem_erase.2 ⟨hur, (mem_neighborFinset H a u).2 h2⟩⟩,
              mem_erase.2 ⟨hza, (mem_neighborFinset H u z).2 h3⟩⟩, rfl⟩
          exact absurd hmem hz3
    | .cons _ (.cons _ (.cons _ (.cons _ q))) =>
      simp only [Walk.length_cons]
      omega
  · -- Part 2: with no C7, L3 is independent and 161 <= card W
    intro hno7
    have hL3_indep : ∀ y ∈ L3, (H.neighborFinset y ∩ L3).card = 0 := by
      intro y1 hy1
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y2 hy2
      obtain ⟨h12_adj, hy2_L3⟩ := mem_inter.mp hy2
      have e12 : H.Adj y1 y2 := (mem_neighborFinset H y1 y2).1 h12_adj
      obtain ⟨⟨⟨b1, u1⟩, y1'⟩, hm1, rfl⟩ := mem_image.mp hy1
      obtain ⟨⟨⟨b2, u2⟩, y2'⟩, hm2, rfl⟩ := mem_image.mp hy2_L3
      have hu1_L2 : u1 ∈ L2 := mem_image.mpr ⟨⟨b1, u1⟩, (mem_sigma.mp hm1).1, rfl⟩
      have hu2_L2 : u2 ∈ L2 := mem_image.mpr ⟨⟨b2, u2⟩, (mem_sigma.mp hm2).1, rfl⟩
      simp only [P3, P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm1 hm2
      have hb1 : b1 ∈ L1 := (mem_neighborFinset H r b1).2 hm1.1.1
      have hb2 : b2 ∈ L1 := (mem_neighborFinset H r b2).2 hm2.1.1
      by_cases hu : u1 = u2
      · subst hu
        exact htri u1 y1' y2' hm1.2.2 e12 hm2.2.2.symm
      · by_cases hb : b1 = b2
        · subst hb
          have hnd : [u1, y1', y2', u2, b1].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
              not_or, not_false_eq_true, and_true, or_false]
            exact ⟨⟨ne_of_disj h23 hu1_L2 hy1, ne_of_disj h23 hu1_L2 hy2_L3,
                hu, (ne_of_disj h12 hb1 hu1_L2).symm⟩,
              ⟨H.ne_of_adj e12, (ne_of_disj h23 hu2_L2 hy1).symm,
                (ne_of_disj h13 hb1 hy1).symm⟩,
              ⟨(ne_of_disj h23 hu2_L2 hy2_L3).symm, (ne_of_disj h13 hb1 hy2_L3).symm⟩,
              (ne_of_disj h12 hb1 hu2_L2).symm⟩
          exact hno5 (cycle5 hnd hm1.1.2.2 hm1.2.2 e12 hm2.2.2.symm hm2.1.2.2.symm)
        · have hnd : [b1, u1, y1', y2', u2, b2, r].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
              not_or, not_false_eq_true, and_true, or_false]
            exact ⟨⟨ne_of_disj h12 hb1 hu1_L2, ne_of_disj h13 hb1 hy1,
                ne_of_disj h13 hb1 hy2_L3, ne_of_disj h12 hb1 hu2_L2,
                hb, (ne_of_disj h01 hr0 hb1).symm⟩,
              ⟨ne_of_disj h23 hu1_L2 hy1, ne_of_disj h23 hu1_L2 hy2_L3,
                hu, (ne_of_disj h12 hb2 hu1_L2).symm, (ne_of_disj h02 hr0 hu1_L2).symm⟩,
              ⟨H.ne_of_adj e12, (ne_of_disj h23 hu2_L2 hy1).symm,
                (ne_of_disj h13 hb2 hy1).symm, (ne_of_disj h03 hr0 hy1).symm⟩,
              ⟨(ne_of_disj h23 hu2_L2 hy2_L3).symm, (ne_of_disj h13 hb2 hy2_L3).symm,
                (ne_of_disj h03 hr0 hy2_L3).symm⟩,
              ⟨(ne_of_disj h12 hb2 hu2_L2).symm, (ne_of_disj h02 hr0 hu2_L2).symm⟩,
              (ne_of_disj h01 hr0 hb2).symm⟩
          exact hno7 (cycle7 hnd hm1.1.1 hm1.1.2.2 hm1.2.2 e12
            hm2.2.2.symm hm2.1.2.2.symm hm2.1.1.symm)
    have hL4_ge108 : 108 ≤ L4.card := by
      have h108 : 108 ≤ ∑ y ∈ L3, (H.neighborFinset y ∩ L4).card := by
        calc 108 = L3.card * 3 := by rw [hL3_card]
          _ = ∑ _y ∈ L3, 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ y ∈ L3, (H.neighborFinset y ∩ L4).card := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hz0 := hL3_indep y hy
              have hsp := hL3_split y hy
              omega
      omega
    omega

theorem one_twenty_five_and_diam4_of_girth7_no_c8
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    [Nonempty W]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5)
    (hno6 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 6)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) :
    125 ≤ Fintype.card W ∧ (∀ r : W, ∃ z : W, ∀ p : H.Walk r z, 4 ≤ p.length) := by
  refine ⟨?_, fun r => (layer_analysis H r h4 htri hc4 hno5 hno6 hno8).1.2⟩
  obtain ⟨r0⟩ := ‹Nonempty W›
  exact (layer_analysis H r0 h4 htri hc4 hno5 hno6 hno8).1.1

theorem one_sixty_one_of_girth9
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    [Nonempty W]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5)
    (hno6 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 6)
    (hno7 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 7)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) :
    161 ≤ Fintype.card W := by
  obtain ⟨r0⟩ := ‹Nonempty W›
  exact (layer_analysis H r0 h4 htri hc4 hno5 hno6 hno8).2 hno7

end W2Girth7Order125
-- ===== End Girth7Order125.lean =====

-- ===== Begin Girth6Order51.lean =====
namespace W2Girth6Order51

open SimpleGraph Finset

private lemma cycle5 {W : Type*} {H : SimpleGraph W} {a b c d e : W}
    (hnd : [b, c, d, e, a].Nodup)
    (e1 : H.Adj a b) (e2 : H.Adj b c) (e3 : H.Adj c d) (e4 : H.Adj d e) (e5 : H.Adj e a) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma cycle8 {W : Type*} {H : SimpleGraph W} {v1 v2 v3 v4 v5 v6 v7 v8 : W}
    (hnd : [v2, v3, v4, v5, v6, v7, v8, v1].Nodup)
    (e1 : H.Adj v1 v2) (e2 : H.Adj v2 v3) (e3 : H.Adj v3 v4) (e4 : H.Adj v4 v5)
    (e5 : H.Adj v5 v6) (e6 : H.Adj v6 v7) (e7 : H.Adj v7 v8) (e8 : H.Adj v8 v1) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨v1, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil))))))),
    ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma double_count_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (A B : Finset W) :
    ∑ a ∈ A, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, (H.neighborFinset b ∩ A).card := by
  have hL : ∀ a ∈ A, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, if H.Adj a b then 1 else 0 := by
    intro a _
    rw [← Finset.card_filter]
    congr 1
    ext b
    simp [mem_neighborFinset, and_comm]
  have hR : ∀ b ∈ B, (H.neighborFinset b ∩ A).card = ∑ a ∈ A, if H.Adj b a then 1 else 0 := by
    intro b _
    rw [← Finset.card_filter]
    congr 1
    ext a
    simp [mem_neighborFinset, and_comm]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : H.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ H.Adj b a := fun hba => h hba.symm
    simp [h, h']

private lemma degree_split_three {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {A B C : Finset W} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {x : W} (hsub : H.neighborFinset x ⊆ A ∪ B ∪ C) :
    (H.neighborFinset x ∩ A).card + (H.neighborFinset x ∩ B).card +
      (H.neighborFinset x ∩ C).card = H.degree x := by
  have hdAB : Disjoint (H.neighborFinset x ∩ A) (H.neighborFinset x ∩ B) :=
    hAB.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdAC : Disjoint (H.neighborFinset x ∩ A) (H.neighborFinset x ∩ C) :=
    hAC.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdBC : Disjoint (H.neighborFinset x ∩ B) (H.neighborFinset x ∩ C) :=
    hBC.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion :
      (H.neighborFinset x ∩ A) ∪ (H.neighborFinset x ∩ B) ∪ (H.neighborFinset x ∩ C) =
        H.neighborFinset x := by
    ext y
    simp only [mem_union, mem_inter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hy
      have hmem := hsub hy
      simp only [mem_union] at hmem
      rcases hmem with (hA | hB) | hC
      · exact Or.inl (Or.inl ⟨hy, hA⟩)
      · exact Or.inl (Or.inr ⟨hy, hB⟩)
      · exact Or.inr ⟨hy, hC⟩
  rw [← card_union_of_disjoint hdAB,
    ← card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩),
    hunion, card_neighborFinset_eq_degree]

private lemma no_c8_shared_mid {W : Type*} [DecidableEq W]
    {H : SimpleGraph W}
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    {L0 L1 L2 L3 : Finset W}
    (h01 : Disjoint L0 L1) (h02 : Disjoint L0 L2) (h03 : Disjoint L0 L3)
    (h12 : Disjoint L1 L2) (h13 : Disjoint L1 L3) (h23 : Disjoint L2 L3)
    {r b c u v1 v2 x1 x2 : W}
    (hr : r ∈ L0) (hb : b ∈ L1) (hc : c ∈ L1) (hbc : b ≠ c)
    (hu : u ∈ L2) (hv1 : v1 ∈ L2) (hv2 : v2 ∈ L2)
    (huv1 : u ≠ v1) (huv2 : u ≠ v2) (hv12 : v1 ≠ v2)
    (hx1 : x1 ∈ L3) (hx2 : x2 ∈ L3) (hx12 : x1 ≠ x2)
    (e1 : H.Adj r b) (e2 : H.Adj b v1) (e3 : H.Adj v1 x1) (e4 : H.Adj x1 u)
    (e5 : H.Adj u x2) (e6 : H.Adj x2 v2) (e7 : H.Adj v2 c) (e8 : H.Adj c r) :
    False := by
  have hnd : [b, v1, x1, u, x2, v2, c, r].Nodup := by
    have d01 : ∀ p ∈ L0, ∀ q ∈ L1, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h01 hp (h ▸ hq)
    have d02 : ∀ p ∈ L0, ∀ q ∈ L2, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h02 hp (h ▸ hq)
    have d03 : ∀ p ∈ L0, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h03 hp (h ▸ hq)
    have d12 : ∀ p ∈ L1, ∀ q ∈ L2, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h12 hp (h ▸ hq)
    have d13 : ∀ p ∈ L1, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h13 hp (h ▸ hq)
    have d23 : ∀ p ∈ L2, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h23 hp (h ▸ hq)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨d12 b hb v1 hv1, d13 b hb x1 hx1, d12 b hb u hu, d13 b hb x2 hx2,
        d12 b hb v2 hv2, hbc, (d01 r hr b hb).symm⟩,
      ⟨d23 v1 hv1 x1 hx1, huv1.symm, d23 v1 hv1 x2 hx2, hv12,
        (d12 c hc v1 hv1).symm, (d02 r hr v1 hv1).symm⟩,
      ⟨(d23 u hu x1 hx1).symm, hx12, (d23 v2 hv2 x1 hx1).symm,
        (d13 c hc x1 hx1).symm, (d03 r hr x1 hx1).symm⟩,
      ⟨d23 u hu x2 hx2, huv2, (d12 c hc u hu).symm, (d02 r hr u hu).symm⟩,
      ⟨(d23 v2 hv2 x2 hx2).symm, (d13 c hc x2 hx2).symm, (d03 r hr x2 hx2).symm⟩,
      ⟨(d12 c hc v2 hv2).symm, (d02 r hr v2 hv2).symm⟩,
      (d01 r hr c hc).symm⟩
  exact hno8 (cycle8 hnd e1 e2 e3 e4 e5 e6 e7 e8)

private lemma no_c8_two_branches {W : Type*} [DecidableEq W]
    {H : SimpleGraph W}
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    {L1 L2 L3 : Finset W}
    (h12 : Disjoint L1 L2) (h13 : Disjoint L1 L3) (h23 : Disjoint L2 L3)
    {a b u1 u2 v1 v2 x1 x2 : W}
    (ha : a ∈ L1) (hb : b ∈ L1) (hab : a ≠ b)
    (hu1 : u1 ∈ L2) (hu2 : u2 ∈ L2) (hv1 : v1 ∈ L2) (hv2 : v2 ∈ L2)
    (hu12 : u1 ≠ u2) (hv12 : v1 ≠ v2)
    (hu1v1 : u1 ≠ v1) (hu1v2 : u1 ≠ v2) (hu2v1 : u2 ≠ v1) (hu2v2 : u2 ≠ v2)
    (hx1 : x1 ∈ L3) (hx2 : x2 ∈ L3) (hx12 : x1 ≠ x2)
    (e1 : H.Adj a u1) (e2 : H.Adj u1 x1) (e3 : H.Adj x1 v1) (e4 : H.Adj v1 b)
    (e5 : H.Adj b v2) (e6 : H.Adj v2 x2) (e7 : H.Adj x2 u2) (e8 : H.Adj u2 a) :
    False := by
  have hnd : [u1, x1, v1, b, v2, x2, u2, a].Nodup := by
    have d12 : ∀ p ∈ L1, ∀ q ∈ L2, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h12 hp (h ▸ hq)
    have d13 : ∀ p ∈ L1, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h13 hp (h ▸ hq)
    have d23 : ∀ p ∈ L2, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h23 hp (h ▸ hq)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨d23 u1 hu1 x1 hx1, hu1v1, (d12 b hb u1 hu1).symm, hu1v2,
        d23 u1 hu1 x2 hx2, hu12, (d12 a ha u1 hu1).symm⟩,
      ⟨(d23 v1 hv1 x1 hx1).symm, (d13 b hb x1 hx1).symm, (d23 v2 hv2 x1 hx1).symm,
        hx12, (d23 u2 hu2 x1 hx1).symm, (d13 a ha x1 hx1).symm⟩,
      ⟨(d12 b hb v1 hv1).symm, hv12, d23 v1 hv1 x2 hx2, hu2v1.symm, (d12 a ha v1 hv1).symm⟩,
      ⟨d12 b hb v2 hv2, d13 b hb x2 hx2, d12 b hb u2 hu2, hab.symm⟩,
      ⟨d23 v2 hv2 x2 hx2, hu2v2.symm, (d12 a ha v2 hv2).symm⟩,
      ⟨(d23 u2 hu2 x2 hx2).symm, (d13 a ha x2 hx2).symm⟩,
      (d12 a ha u2 hu2).symm⟩
  exact hno8 (cycle8 hnd e1 e2 e3 e4 e5 e6 e7 e8)

private lemma no_c8_same_branch {W : Type*} [DecidableEq W]
    {H : SimpleGraph W}
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    {L0 L1 L2 L34 : Finset W}
    (h01 : Disjoint L0 L1) (h02 : Disjoint L0 L2) (h034 : Disjoint L0 L34)
    (h12 : Disjoint L1 L2) (h134 : Disjoint L1 L34) (h234 : Disjoint L2 L34)
    {r a b u1 u2 y1 y2 z : W}
    (hr : r ∈ L0) (ha : a ∈ L1) (hb : b ∈ L1) (hab : a ≠ b)
    (hu1 : u1 ∈ L2) (hu2 : u2 ∈ L2) (hu12 : u1 ≠ u2)
    (hy1 : y1 ∈ L34) (hy2 : y2 ∈ L34) (hz : z ∈ L34)
    (hy12 : y1 ≠ y2)
    (e1 : H.Adj r a) (e2 : H.Adj a u1) (e3 : H.Adj u1 y1) (e4 : H.Adj y1 z)
    (e5 : H.Adj z y2) (e6 : H.Adj y2 u2) (e7 : H.Adj u2 b) (e8 : H.Adj b r) :
    False := by
  have hnd : [a, u1, y1, z, y2, u2, b, r].Nodup := by
    have d01 : ∀ p ∈ L0, ∀ q ∈ L1, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h01 hp (h ▸ hq)
    have d02 : ∀ p ∈ L0, ∀ q ∈ L2, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h02 hp (h ▸ hq)
    have d034 : ∀ p ∈ L0, ∀ q ∈ L34, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h034 hp (h ▸ hq)
    have d12 : ∀ p ∈ L1, ∀ q ∈ L2, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h12 hp (h ▸ hq)
    have d134 : ∀ p ∈ L1, ∀ q ∈ L34, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h134 hp (h ▸ hq)
    have d234 : ∀ p ∈ L2, ∀ q ∈ L34, p ≠ q := fun p hp q hq h =>
      Finset.disjoint_left.mp h234 hp (h ▸ hq)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨d12 a ha u1 hu1, d134 a ha y1 hy1, d134 a ha z hz, d134 a ha y2 hy2,
        d12 a ha u2 hu2, hab, (d01 r hr a ha).symm⟩,
      ⟨d234 u1 hu1 y1 hy1, d234 u1 hu1 z hz, d234 u1 hu1 y2 hy2, hu12,
        (d12 b hb u1 hu1).symm, (d02 r hr u1 hu1).symm⟩,
      ⟨H.ne_of_adj e4, hy12, (d234 u2 hu2 y1 hy1).symm,
        (d134 b hb y1 hy1).symm, (d034 r hr y1 hy1).symm⟩,
      ⟨H.ne_of_adj e5, (d234 u2 hu2 z hz).symm,
        (d134 b hb z hz).symm, (d034 r hr z hz).symm⟩,
      ⟨(d234 u2 hu2 y2 hy2).symm, (d134 b hb y2 hy2).symm, (d034 r hr y2 hy2).symm⟩,
      ⟨(d12 b hb u2 hu2).symm, (d02 r hr u2 hu2).symm⟩,
      (d01 r hr b hb).symm⟩
  exact hno8 (cycle8 hnd e1 e2 e3 e4 e5 e6 e7 e8)

private lemma no_two_high_deg_layers
    {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    {L0 L1 L2 L3 : Finset W}
    (h01 : Disjoint L0 L1) (h02 : Disjoint L0 L2) (h03 : Disjoint L0 L3)
    (h12 : Disjoint L1 L2) (h13 : Disjoint L1 L3) (h23 : Disjoint L2 L3)
    {r : W} (hr : r ∈ L0)
    (hL1_card : 3 ≤ L1.card)
    (hL1_adj : ∀ a ∈ L1, H.Adj r a)
    (hL2_par : ∀ u ∈ L2, ∃ a ∈ L1, H.Adj a u)
    (hL2_uniq : ∀ u ∈ L2, ∀ a1 ∈ L1, ∀ a2 ∈ L1, H.Adj a1 u → H.Adj a2 u → a1 = a2)
    {x1 x2 : W} (hx1 : x1 ∈ L3) (hx2 : x2 ∈ L3) (hx12 : x1 ≠ x2)
    (hsum : L1.card + 2 ≤ (H.neighborFinset x1 ∩ L2).card + (H.neighborFinset x2 ∩ L2).card) :
    False := by
  let B1 : Finset W := L1.filter (fun a => ∃ u ∈ H.neighborFinset x1 ∩ L2, H.Adj a u)
  let B2 : Finset W := L1.filter (fun a => ∃ u ∈ H.neighborFinset x2 ∩ L2, H.Adj a u)
  have hB_card : ∀ x ∈ L3,
      (L1.filter (fun a => ∃ u ∈ H.neighborFinset x ∩ L2, H.Adj a u)).card =
        (H.neighborFinset x ∩ L2).card := by
    intro x hx
    let Bx := L1.filter (fun a => ∃ u ∈ H.neighborFinset x ∩ L2, H.Adj a u)
    have hdc := double_count_adj H Bx (H.neighborFinset x ∩ L2)
    have hL : ∑ a ∈ Bx, (H.neighborFinset a ∩ (H.neighborFinset x ∩ L2)).card = Bx.card := by
      calc ∑ a ∈ Bx, (H.neighborFinset a ∩ (H.neighborFinset x ∩ L2)).card
          = ∑ _a ∈ Bx, 1 := by
              apply Finset.sum_congr rfl
              intro a ha
              obtain ⟨ha1, u, hu, hau⟩ := mem_filter.mp ha
              have heq : H.neighborFinset a ∩ (H.neighborFinset x ∩ L2) = {u} := by
                ext v
                simp only [mem_inter, mem_neighborFinset, mem_singleton]
                constructor
                · rintro ⟨hav, hxv, _⟩
                  have hxu := (mem_neighborFinset H x u).1 (mem_inter.mp hu).1
                  rcases hc4 a u x v hau hxu.symm hxv hav.symm with hax | huv
                  · exact False.elim (Finset.disjoint_left.mp h13 ha1 (hax ▸ hx))
                  · exact huv.symm
                · rintro rfl
                  exact ⟨hau, (mem_neighborFinset H x v).1 (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
              rw [heq, card_singleton]
        _ = Bx.card := by simp
    have hR : ∑ u ∈ H.neighborFinset x ∩ L2, (H.neighborFinset u ∩ Bx).card =
        (H.neighborFinset x ∩ L2).card := by
      calc ∑ u ∈ H.neighborFinset x ∩ L2, (H.neighborFinset u ∩ Bx).card
          = ∑ _u ∈ H.neighborFinset x ∩ L2, 1 := by
              apply Finset.sum_congr rfl
              intro u hu
              have hu2 : u ∈ L2 := (mem_inter.mp hu).2
              obtain ⟨a, ha1, hau⟩ := hL2_par u hu2
              have heq : H.neighborFinset u ∩ Bx = {a} := by
                ext a'
                simp only [mem_inter, mem_neighborFinset, mem_singleton]
                constructor
                · rintro ⟨hua', ha'B⟩
                  exact hL2_uniq u hu2 a' (mem_filter.mp ha'B).1 a ha1 hua'.symm hau
                · rintro rfl
                  exact ⟨hau.symm, mem_filter.mpr ⟨ha1, u, hu, hau⟩⟩
              rw [heq, card_singleton]
        _ = (H.neighborFinset x ∩ L2).card := by simp
    exact hL.symm.trans (hdc.trans hR)
  have hB1_card : B1.card = (H.neighborFinset x1 ∩ L2).card := hB_card x1 hx1
  have hB2_card : B2.card = (H.neighborFinset x2 ∩ L2).card := hB_card x2 hx2
  have hB1_sub : B1 ⊆ L1 := Finset.filter_subset _ _
  have hB2_sub : B2 ⊆ L1 := Finset.filter_subset _ _
  have hU_le : (B1 ∪ B2).card ≤ L1.card := Finset.card_le_card (Finset.union_subset hB1_sub hB2_sub)
  have hI_ge2 : 2 ≤ (B1 ∩ B2).card := by
    have h := Finset.card_union_add_card_inter B1 B2
    omega
  obtain ⟨a1, ha1I, a2, ha2I, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (B1 ∩ B2).card)
  obtain ⟨ha1_1, ha1_2⟩ := mem_inter.mp ha1I
  obtain ⟨ha2_1, ha2_2⟩ := mem_inter.mp ha2I
  obtain ⟨ha1_L1, u1, hu1_m, ha1u1⟩ := mem_filter.mp ha1_1
  obtain ⟨_, u2, hu2_m, ha1u2⟩ := mem_filter.mp ha1_2
  obtain ⟨ha2_L1, v1, hv1_m, ha2v1⟩ := mem_filter.mp ha2_1
  obtain ⟨_, v2, hv2_m, ha2v2⟩ := mem_filter.mp ha2_2
  obtain ⟨hx1u1, hu1_L2⟩ := mem_inter.mp hu1_m
  obtain ⟨hx2u2, hu2_L2⟩ := mem_inter.mp hu2_m
  obtain ⟨hx1v1, hv1_L2⟩ := mem_inter.mp hv1_m
  obtain ⟨hx2v2, hv2_L2⟩ := mem_inter.mp hv2_m
  rw [mem_neighborFinset] at hx1u1 hx2u2 hx1v1 hx2v2
  have hshare : ∃ a ∈ B1 ∩ B2, ∃ u ∈ L2, H.Adj a u ∧ H.Adj x1 u ∧ H.Adj x2 u := by
    by_cases hu : u1 = u2
    · exact ⟨a1, ha1I, u1, hu1_L2, ha1u1, hx1u1, hu ▸ hx2u2⟩
    · by_cases hv : v1 = v2
      · exact ⟨a2, ha2I, v1, hv1_L2, ha2v1, hx1v1, hv ▸ hx2v2⟩
      · have hu1v1 : u1 ≠ v1 := fun h => ha12 (hL2_uniq u1 hu1_L2 a1 ha1_L1 a2 ha2_L1 ha1u1 (h ▸ ha2v1))
        have hu1v2 : u1 ≠ v2 := fun h => ha12 (hL2_uniq u1 hu1_L2 a1 ha1_L1 a2 ha2_L1 ha1u1 (h ▸ ha2v2))
        have hu2v1 : u2 ≠ v1 := fun h => ha12 (hL2_uniq u2 hu2_L2 a1 ha1_L1 a2 ha2_L1 ha1u2 (h ▸ ha2v1))
        have hu2v2 : u2 ≠ v2 := fun h => ha12 (hL2_uniq u2 hu2_L2 a1 ha1_L1 a2 ha2_L1 ha1u2 (h ▸ ha2v2))
        exact False.elim (no_c8_two_branches hno8 h12 h13 h23 ha1_L1 ha2_L1 ha12
          hu1_L2 hu2_L2 hv1_L2 hv2_L2 hu hv hu1v1 hu1v2 hu2v1 hu2v2 hx1 hx2 hx12
          ha1u1 hx1u1.symm hx1v1 ha2v1.symm ha2v2 hx2v2.symm hx2u2 ha1u2.symm)
  obtain ⟨a, haI, u, hu_L2, hau, hx1u, hx2u⟩ := hshare
  obtain ⟨haB1, haB2⟩ := mem_inter.mp haI
  have haL1 : a ∈ L1 := hB1_sub haB1
  have hB1_le : B1.card ≤ L1.card := Finset.card_le_card hB1_sub
  have hB2_le : B2.card ≤ L1.card := Finset.card_le_card hB2_sub
  have hE1 : (B1.erase a).card = B1.card - 1 := card_erase_of_mem haB1
  have hE2 : (B2.erase a).card = B2.card - 1 := card_erase_of_mem haB2
  have hbc_ex : ∃ b ∈ B1.erase a, ∃ c ∈ B2.erase a, b ≠ c := by
    have hsumE : 3 ≤ (B1.erase a).card + (B2.erase a).card := by omega
    have hpos1 : 1 ≤ (B1.erase a).card := by omega
    have hpos2 : 1 ≤ (B2.erase a).card := by omega
    by_cases h1 : 2 ≤ (B1.erase a).card
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (B2.erase a).card)
      have hpos : 0 < ((B1.erase a).erase c).card := by
        have := Finset.card_erase_le (s := B1.erase a) (a := c)
        by_cases hcm : c ∈ B1.erase a
        · rw [card_erase_of_mem hcm]; omega
        · rw [erase_eq_of_notMem hcm]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      exact ⟨b, (mem_erase.mp hb).2, c, hc, (mem_erase.mp hb).1⟩
    · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (B1.erase a).card)
      have h2 : 2 ≤ (B2.erase a).card := by omega
      have hpos : 0 < ((B2.erase a).erase b).card := by
        by_cases hbm : b ∈ B2.erase a
        · rw [card_erase_of_mem hbm]; omega
        · rw [erase_eq_of_notMem hbm]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      exact ⟨b, hb, c, (mem_erase.mp hc).2, (mem_erase.mp hc).1.symm⟩
  obtain ⟨b, hbE, c, hcE, hbc⟩ := hbc_ex
  obtain ⟨hba, hbB1⟩ := mem_erase.mp hbE
  obtain ⟨hca, hcB2⟩ := mem_erase.mp hcE
  obtain ⟨hbL1, w1, hw1_m, hbw1⟩ := mem_filter.mp hbB1
  obtain ⟨hcL1, w2, hw2_m, hcw2⟩ := mem_filter.mp hcB2
  obtain ⟨hx1w1, hw1_L2⟩ := mem_inter.mp hw1_m
  obtain ⟨hx2w2, hw2_L2⟩ := mem_inter.mp hw2_m
  rw [mem_neighborFinset] at hx1w1 hx2w2
  have huw1 : u ≠ w1 := fun h => hba.symm (hL2_uniq u hu_L2 a haL1 b hbL1 hau (h ▸ hbw1))
  have huw2 : u ≠ w2 := fun h => hca.symm (hL2_uniq u hu_L2 a haL1 c hcL1 hau (h ▸ hcw2))
  have hw12 : w1 ≠ w2 := fun h => hbc (hL2_uniq w1 hw1_L2 b hbL1 c hcL1 hbw1 (h ▸ hcw2))
  exact no_c8_shared_mid hno8 h01 h02 h03 h12 h13 h23 hr hbL1 hcL1 hbc
    hu_L2 hw1_L2 hw2_L2 huw1 huw2 hw12 hx1 hx2 hx12
    (hL1_adj b hbL1) hbw1 hx1w1.symm hx1u hx2u.symm hx2w2 hcw2.symm (hL1_adj c hcL1).symm

private lemma bfs_caseA
    {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5)
    {L1 L2 L3 L4 : Finset W}
    (h12 : Disjoint L1 L2) (h13 : Disjoint L1 L3) (h23 : Disjoint L2 L3)
    (h24 : Disjoint L2 L4) (h34 : Disjoint L3 L4)
    (hL1_card : L1.card = 4)
    (hL2_par : ∀ u ∈ L2, ∃ a ∈ L1, H.Adj a u)
    (hL2_uniq : ∀ u ∈ L2, ∀ a1 ∈ L1, ∀ a2 ∈ L1, H.Adj a1 u → H.Adj a2 u → a1 = a2)
    (hL2_branch_card : ∀ a ∈ L1, (L2.filter (H.Adj a)).card = 3)
    (hL2_to_L3 : ∀ u ∈ L2, (H.neighborFinset u ∩ L3).card = 3)
    (h_sum_d2 : ∑ x ∈ L3, (H.neighborFinset x ∩ L2).card = 36)
    (h_tot : 17 + L3.card + L4.card = Fintype.card W)
    (h_L3_sub : ∀ x ∈ L3, H.neighborFinset x ⊆ L2 ∪ L3 ∪ L4)
    (h_same_branch : ∀ z ∈ L3 ∪ L4, ∀ y1 ∈ L3, ∀ y2 ∈ L3, y1 ≠ y2 → H.Adj y1 z → H.Adj z y2 →
      ∀ a1 ∈ L1, ∀ a2 ∈ L1, ∀ u1 ∈ L2, ∀ u2 ∈ L2,
        H.Adj a1 u1 → H.Adj y1 u1 → H.Adj a2 u2 → H.Adj y2 u2 → a1 = a2)
    {x0 : W} (hx0 : x0 ∈ L3) (hd0 : (H.neighborFinset x0 ∩ L2).card = 4)
    (h_other_d1 : ∀ y ∈ L3, y ≠ x0 → (H.neighborFinset y ∩ L2).card = 1) :
    51 ≤ Fintype.card W ∧ L4.Nonempty := by
  have hL3_card : L3.card = 33 := by
    have hsplit : ∑ x ∈ L3, (H.neighborFinset x ∩ L2).card =
        (H.neighborFinset x0 ∩ L2).card + ∑ x ∈ L3.erase x0, (H.neighborFinset x ∩ L2).card := by
      rw [← Finset.add_sum_erase _ _ hx0]
    have hrem : ∑ x ∈ L3.erase x0, (H.neighborFinset x ∩ L2).card = (L3.erase x0).card := by
      calc ∑ x ∈ L3.erase x0, (H.neighborFinset x ∩ L2).card
          = ∑ _x ∈ L3.erase x0, 1 := by
              apply Finset.sum_congr rfl
              intro y hy
              exact h_other_d1 y (mem_erase.mp hy).2 (mem_erase.mp hy).1
        _ = (L3.erase x0).card := by simp
    have herase : (L3.erase x0).card = L3.card - 1 := card_erase_of_mem hx0
    have hpos : 1 ≤ L3.card := Finset.card_pos.mpr ⟨x0, hx0⟩
    omega
  let U0 : Finset W := H.neighborFinset x0 ∩ L2
  have hU0_card : U0.card = 4 := hd0
  have hU0_every_branch : ∀ b ∈ L1, ∃ u ∈ U0, H.Adj b u := by
    let B0 : Finset W := L1.filter (fun b => ∃ u ∈ U0, H.Adj b u)
    have hB0_card : B0.card = 4 := by
      have hdc := double_count_adj H B0 U0
      have hL : ∑ b ∈ B0, (H.neighborFinset b ∩ U0).card = B0.card := by
        calc ∑ b ∈ B0, (H.neighborFinset b ∩ U0).card
            = ∑ _b ∈ B0, 1 := by
                apply Finset.sum_congr rfl
                intro b hb
                obtain ⟨hb1, u, hu, hbu⟩ := mem_filter.mp hb
                have heq : H.neighborFinset b ∩ U0 = {u} := by
                  ext v
                  simp only [mem_inter, mem_neighborFinset, mem_singleton]
                  constructor
                  · rintro ⟨hbv, hv0⟩
                    have hx0v := (mem_neighborFinset H x0 v).1 (mem_inter.mp hv0).1
                    have hx0u := (mem_neighborFinset H x0 u).1 (mem_inter.mp hu).1
                    rcases hc4 b u x0 v hbu hx0u.symm hx0v hbv.symm with hbx | huv
                    · exact False.elim (Finset.disjoint_left.mp h13 hb1 (hbx ▸ hx0))
                    · exact huv.symm
                  · rintro rfl; exact ⟨hbu, hu⟩
                rw [heq, card_singleton]
          _ = B0.card := by simp
      have hR : ∑ u ∈ U0, (H.neighborFinset u ∩ B0).card = U0.card := by
        calc ∑ u ∈ U0, (H.neighborFinset u ∩ B0).card
            = ∑ _u ∈ U0, 1 := by
                apply Finset.sum_congr rfl
                intro u hu
                have hu2 : u ∈ L2 := (mem_inter.mp hu).2
                obtain ⟨b, hb1, hbu⟩ := hL2_par u hu2
                have heq : H.neighborFinset u ∩ B0 = {b} := by
                  ext b'
                  simp only [mem_inter, mem_neighborFinset, mem_singleton]
                  constructor
                  · rintro ⟨hub', hb'0⟩
                    exact hL2_uniq u hu2 b' (mem_filter.mp hb'0).1 b hb1 hub'.symm hbu
                  · rintro rfl; exact ⟨hbu.symm, mem_filter.mpr ⟨hb1, u, hu, hbu⟩⟩
                rw [heq, card_singleton]
          _ = U0.card := by simp
      omega
    have hB0_eq : B0 = L1 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    intro b hb
    have hb0 : b ∈ B0 := hB0_eq ▸ hb
    exact (mem_filter.mp hb0).2
  let S0 : Finset W := U0.biUnion (fun u => (H.neighborFinset u ∩ L3).erase x0)
  have hS0_disj : Set.PairwiseDisjoint (U0 : Set W) (fun u => (H.neighborFinset u ∩ L3).erase x0) := by
    intro u1 hu1 u2 hu2 hu12
    have hu1' : u1 ∈ U0 := mem_coe.mp hu1
    have hu2' : u2 ∈ U0 := mem_coe.mp hu2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨hyx0, hy1'⟩ := mem_erase.mp hy1
    obtain ⟨_, hy2'⟩ := mem_erase.mp hy2
    obtain ⟨hu1y, hy3⟩ := mem_inter.mp hy1'
    obtain ⟨hu2y, _⟩ := mem_inter.mp hy2'
    rw [mem_neighborFinset] at hu1y hu2y
    have h1 : (H.neighborFinset y ∩ L2).card = 1 := h_other_d1 y hy3 hyx0
    have hm1 : u1 ∈ H.neighborFinset y ∩ L2 :=
      mem_inter.mpr ⟨(mem_neighborFinset H y u1).2 hu1y.symm, (mem_inter.mp hu1').2⟩
    have hm2 : u2 ∈ H.neighborFinset y ∩ L2 :=
      mem_inter.mpr ⟨(mem_neighborFinset H y u2).2 hu2y.symm, (mem_inter.mp hu2').2⟩
    exact hu12 (Finset.card_le_one.mp (by omega) u1 hm1 u2 hm2)
  have hS0_card : S0.card = 8 := by
    rw [Finset.card_biUnion hS0_disj]
    have hterm : ∀ u ∈ U0, ((H.neighborFinset u ∩ L3).erase x0).card = 2 := by
      intro u hu
      have hx0_mem : x0 ∈ H.neighborFinset u ∩ L3 :=
        mem_inter.mpr ⟨(mem_neighborFinset H u x0).2 ((mem_neighborFinset H x0 u).1 (mem_inter.mp hu).1).symm, hx0⟩
      rw [card_erase_of_mem hx0_mem, hL2_to_L3 u (mem_inter.mp hu).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hU0_card]
  have hS0_to_L4 : ∀ y ∈ S0, 1 ≤ (H.neighborFinset y ∩ L4).card := by
    intro y hy
    obtain ⟨u_a, hu_a0, hy_ea⟩ := mem_biUnion.mp hy
    obtain ⟨hyx0, hy_a'⟩ := mem_erase.mp hy_ea
    obtain ⟨hu_ay, hy3⟩ := mem_inter.mp hy_a'
    rw [mem_neighborFinset] at hu_ay
    have hu_a2 : u_a ∈ L2 := (mem_inter.mp hu_a0).2
    have hx0u_a : H.Adj x0 u_a := (mem_neighborFinset H x0 u_a).1 (mem_inter.mp hu_a0).1
    obtain ⟨a, ha1, hau_a⟩ := hL2_par u_a hu_a2
    have hy_not_x0 : ¬ H.Adj y x0 := fun hyx => htri y x0 u_a hyx hx0u_a hu_ay
    have hy_d1 : (H.neighborFinset y ∩ L2).card = 1 := h_other_d1 y hy3 hyx0
    have hy_L3_le2 : (H.neighborFinset y ∩ L3).card ≤ 2 := by
      by_cases hne : (H.neighborFinset y ∩ L3).Nonempty
      · obtain ⟨w0, hw0m⟩ := hne
        obtain ⟨hyw0, hw03⟩ := mem_inter.mp hw0m
        rw [mem_neighborFinset] at hyw0
        have hw0_ne_x0 : w0 ≠ x0 := fun h => hy_not_x0 (h ▸ hyw0)
        have hw0_d1 : (H.neighborFinset w0 ∩ L2).card = 1 := h_other_d1 w0 hw03 hw0_ne_x0
        obtain ⟨v0, hv0m⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ L2).card)
        obtain ⟨hw0v0, hv02⟩ := mem_inter.mp hv0m
        rw [mem_neighborFinset] at hw0v0
        obtain ⟨b, hb1, hbv0⟩ := hL2_par v0 hv02
        have hba : b ≠ a := by
          intro hba_eq
          subst hba_eq
          by_cases huv : u_a = v0
          · subst huv; exact htri u_a y w0 hu_ay hyw0 hw0v0
          · have hnd5 : [u_a, y, w0, v0, b].Nodup := by
              have d12 : ∀ p ∈ L1, ∀ q ∈ L2, p ≠ q := fun p hp q hq h =>
                Finset.disjoint_left.mp h12 hp (h ▸ hq)
              have d13 : ∀ p ∈ L1, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
                Finset.disjoint_left.mp h13 hp (h ▸ hq)
              have d23 : ∀ p ∈ L2, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
                Finset.disjoint_left.mp h23 hp (h ▸ hq)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
                not_or, not_false_eq_true, and_true, or_false]
              exact ⟨⟨d23 u_a hu_a2 y hy3, d23 u_a hu_a2 w0 hw03, huv, (d12 b hb1 u_a hu_a2).symm⟩,
                ⟨H.ne_of_adj hyw0, (d23 v0 hv02 y hy3).symm, (d13 b hb1 y hy3).symm⟩,
                ⟨(d23 v0 hv02 w0 hw03).symm, (d13 b hb1 w0 hw03).symm⟩,
                (d12 b hb1 v0 hv02).symm⟩
            exact hno5 (cycle5 hnd5 hau_a hu_ay hyw0 hw0v0 hbv0.symm)
        obtain ⟨u_b, hu_b0, hbu_b⟩ := hU0_every_branch b hb1
        have hu_b2 : u_b ∈ L2 := (mem_inter.mp hu_b0).2
        have hx0u_b : H.Adj x0 u_b := (mem_neighborFinset H x0 u_b).1 (mem_inter.mp hu_b0).1
        let Target : Finset W := (L2.filter (H.Adj b)).erase u_b
        have hT_card : Target.card = 2 := by
          have hm : u_b ∈ L2.filter (H.Adj b) := mem_filter.mpr ⟨hu_b2, hbu_b⟩
          rw [card_erase_of_mem hm, hL2_branch_card b hb1]
        have hdc := double_count_adj H (H.neighborFinset y ∩ L3) Target
        have hL_ge : (H.neighborFinset y ∩ L3).card ≤
            ∑ w ∈ H.neighborFinset y ∩ L3, (H.neighborFinset w ∩ Target).card := by
          calc (H.neighborFinset y ∩ L3).card
              = ∑ _w ∈ H.neighborFinset y ∩ L3, 1 := by simp
            _ ≤ ∑ w ∈ H.neighborFinset y ∩ L3, (H.neighborFinset w ∩ Target).card := by
                apply Finset.sum_le_sum
                intro w hw
                obtain ⟨hyw, hw3⟩ := mem_inter.mp hw
                rw [mem_neighborFinset] at hyw
                have hw_ne_x0 : w ≠ x0 := fun h => hy_not_x0 (h ▸ hyw)
                have hw_d1 : (H.neighborFinset w ∩ L2).card = 1 := h_other_d1 w hw3 hw_ne_x0
                obtain ⟨v, hvm⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ L2).card)
                obtain ⟨hwv, hv2⟩ := mem_inter.mp hvm
                rw [mem_neighborFinset] at hwv
                obtain ⟨b', hb'1, hb'v⟩ := hL2_par v hv2
                have hb'_eq : b' = b := by
                  by_cases hww0 : w = w0
                  · subst hww0
                    have hv_eq : v = v0 := Finset.card_le_one.mp (by omega) v hvm v0 hv0m
                    subst hv_eq
                    exact hL2_uniq v hv2 b' hb'1 b hb1 hb'v hbv0
                  · exact h_same_branch y (mem_union_left _ hy3) w hw3 w0 hw03 hww0
                      hyw.symm hyw0 b' hb'1 b hb1 v hv2 v0 hv02 hb'v hwv hbv0 hw0v0
                rw [hb'_eq] at hb'v
                have hv_ne_ub : v ≠ u_b := by
                  intro hveq
                  subst hveq
                  have hu_ab : u_a ≠ v := fun h => hba.symm (hL2_uniq u_a hu_a2 a ha1 b hb1 hau_a (h ▸ hbu_b))
                  have hnd5 : [y, w, v, x0, u_a].Nodup := by
                    have d23 : ∀ p ∈ L2, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
                      Finset.disjoint_left.mp h23 hp (h ▸ hq)
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
                      not_or, not_false_eq_true, and_true, or_false]
                    exact ⟨⟨H.ne_of_adj hyw, (d23 v hv2 y hy3).symm, hyx0, (d23 u_a hu_a2 y hy3).symm⟩,
                      ⟨(d23 v hv2 w hw3).symm, hw_ne_x0, (d23 u_a hu_a2 w hw3).symm⟩,
                      ⟨d23 v hv2 x0 hx0, hu_ab.symm⟩,
                      (d23 u_a hu_a2 x0 hx0).symm⟩
                  exact hno5 (cycle5 hnd5 hu_ay hyw hwv hx0u_b.symm hx0u_a)
                exact Finset.card_pos.mpr ⟨v, mem_inter.mpr ⟨(mem_neighborFinset H w v).2 hwv,
                  mem_erase.mpr ⟨hv_ne_ub, mem_filter.mpr ⟨hv2, hb'v⟩⟩⟩⟩
        have hR_le : ∑ v ∈ Target, (H.neighborFinset v ∩ (H.neighborFinset y ∩ L3)).card ≤ Target.card := by
          calc ∑ v ∈ Target, (H.neighborFinset v ∩ (H.neighborFinset y ∩ L3)).card
              ≤ ∑ _v ∈ Target, 1 := by
                  apply Finset.sum_le_sum
                  intro v hv
                  have hv2 : v ∈ L2 := (mem_filter.mp (mem_erase.mp hv).2).1
                  apply Finset.card_le_one.mpr
                  intro w1 hw1 w2 hw2
                  obtain ⟨hvw1, hw1m⟩ := mem_inter.mp hw1
                  obtain ⟨hvw2, hw2m⟩ := mem_inter.mp hw2
                  rw [mem_neighborFinset] at hvw1 hvw2
                  have hyw1 := (mem_neighborFinset H y w1).1 (mem_inter.mp hw1m).1
                  have hyw2 := (mem_neighborFinset H y w2).1 (mem_inter.mp hw2m).1
                  rcases hc4 v w1 y w2 hvw1 hyw1.symm hyw2 hvw2.symm with hvy | hw12
                  · exact False.elim (Finset.disjoint_left.mp h23 hv2 (hvy ▸ hy3))
                  · exact hw12
            _ = Target.card := by simp
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
    have hdeg := degree_split_three H h23 h24 h34 (h_L3_sub y hy3)
    rw [h4 y] at hdeg
    omega
  have hL4_from_S0 : ∀ z ∈ L4, (H.neighborFinset z ∩ S0).card ≤ 1 := by
    intro z hz
    apply Finset.card_le_one.mpr
    intro y1 hy1 y2 hy2
    by_contra hy12
    obtain ⟨hzy1, hy1S⟩ := mem_inter.mp hy1
    obtain ⟨hzy2, hy2S⟩ := mem_inter.mp hy2
    rw [mem_neighborFinset] at hzy1 hzy2
    obtain ⟨u1, hu10, hy1e⟩ := mem_biUnion.mp hy1S
    obtain ⟨u2, hu20, hy2e⟩ := mem_biUnion.mp hy2S
    obtain ⟨_, hy1m⟩ := mem_erase.mp hy1e
    obtain ⟨_, hy2m⟩ := mem_erase.mp hy2e
    obtain ⟨hu1y1, hy13⟩ := mem_inter.mp hy1m
    obtain ⟨hu2y2, hy23⟩ := mem_inter.mp hy2m
    rw [mem_neighborFinset] at hu1y1 hu2y2
    have hu1_L2 : u1 ∈ L2 := (mem_inter.mp hu10).2
    have hu2_L2 : u2 ∈ L2 := (mem_inter.mp hu20).2
    have hx0u1 : H.Adj x0 u1 := (mem_neighborFinset H x0 u1).1 (mem_inter.mp hu10).1
    have hx0u2 : H.Adj x0 u2 := (mem_neighborFinset H x0 u2).1 (mem_inter.mp hu20).1
    obtain ⟨a1, ha11, ha1u1⟩ := hL2_par u1 hu1_L2
    obtain ⟨a2, ha21, ha2u2⟩ := hL2_par u2 hu2_L2
    have ha12 : a1 = a2 := h_same_branch z (mem_union_right _ hz) y1 hy13 y2 hy23 hy12
      hzy1.symm hzy2 a1 ha11 a2 ha21 u1 hu1_L2 u2 hu2_L2 ha1u1 hu1y1.symm ha2u2 hu2y2.symm
    subst ha12
    have hu12 : u1 = u2 := by
      rcases hc4 a1 u1 x0 u2 ha1u1 hx0u1.symm hx0u2 ha2u2.symm with hax | huu
      · exact False.elim (Finset.disjoint_left.mp h13 ha11 (hax ▸ hx0))
      · exact huu
    subst hu12
    rcases hc4 u1 y1 z y2 hu1y1 hzy1.symm hzy2 hu2y2.symm with huz | hyy
    · exact Finset.disjoint_left.mp h24 hu1_L2 (huz ▸ hz)
    · exact hy12 hyy
  have hS0_le_L4 : S0.card ≤ L4.card := by
    have hdc := double_count_adj H S0 L4
    have h1 : S0.card ≤ ∑ y ∈ S0, (H.neighborFinset y ∩ L4).card := by
      calc S0.card = ∑ _y ∈ S0, 1 := by simp
        _ ≤ ∑ y ∈ S0, (H.neighborFinset y ∩ L4).card := Finset.sum_le_sum hS0_to_L4
    have h2 : ∑ z ∈ L4, (H.neighborFinset z ∩ S0).card ≤ L4.card := by
      calc ∑ z ∈ L4, (H.neighborFinset z ∩ S0).card
          ≤ ∑ _z ∈ L4, 1 := Finset.sum_le_sum hL4_from_S0
        _ = L4.card := by simp
    omega
  exact ⟨by omega, Finset.card_pos.mp (by omega : 0 < L4.card)⟩

private lemma bfs_caseBC
    {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    {L2 L3 L4 : Finset W}
    (h23 : Disjoint L2 L3) (h24 : Disjoint L2 L4) (h34 : Disjoint L3 L4)
    (h_d2_ge1 : ∀ x ∈ L3, 1 ≤ (H.neighborFinset x ∩ L2).card)
    (h_d2_le3 : ∀ x ∈ L3, (H.neighborFinset x ∩ L2).card ≤ 3)
    (h_sum_d2 : ∑ x ∈ L3, (H.neighborFinset x ∩ L2).card = 36)
    (h_tot : 17 + L3.card + L4.card = Fintype.card W)
    (h_L3_sub : ∀ x ∈ L3, H.neighborFinset x ⊆ L2 ∪ L3 ∪ L4)
    (h_sep : ∀ x ∈ L3, 2 ≤ (H.neighborFinset x ∩ L2).card →
      ∀ z ∈ L3 ∪ L4, H.Adj x z → ∀ y ∈ L3, H.Adj z y → y = x)
    (h_a3_le1 : (L3.filter (fun x => (H.neighborFinset x ∩ L2).card = 3)).card ≤ 1) :
    51 ≤ Fintype.card W ∧
      ((L3.filter (fun x => 2 ≤ (H.neighborFinset x ∩ L2).card)).Nonempty → L4.Nonempty) := by
  let H1 : Finset W := L3.filter (fun x => (H.neighborFinset x ∩ L2).card = 1)
  let H2 : Finset W := L3.filter (fun x => (H.neighborFinset x ∩ L2).card = 2)
  let H3 : Finset W := L3.filter (fun x => (H.neighborFinset x ∩ L2).card = 3)
  let Hge : Finset W := L3.filter (fun x => 2 ≤ (H.neighborFinset x ∩ L2).card)
  have hH12 : Disjoint H1 H2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; omega
  have hH13 : Disjoint H1 H3 := by
    rw [Finset.disjoint_left]; intro x h1 h3
    have e1 := (mem_filter.mp h1).2; have e3 := (mem_filter.mp h3).2; omega
  have hH23 : Disjoint H2 H3 := by
    rw [Finset.disjoint_left]; intro x h2 h3
    have e2 := (mem_filter.mp h2).2; have e3 := (mem_filter.mp h3).2; omega
  have hHge_eq : Hge = H2 ∪ H3 := by
    ext x; simp only [Hge, H2, H3, mem_union, mem_filter]
    constructor
    · rintro ⟨hx, hge⟩
      have hle := h_d2_le3 x hx
      by_cases h2 : (H.neighborFinset x ∩ L2).card = 2
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, h2⟩ | ⟨hx, h3⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hx, by omega⟩
  have hH1_Hge : Disjoint H1 Hge := by
    rw [hHge_eq]; exact Finset.disjoint_union_right.mpr ⟨hH12, hH13⟩
  have hL3_part : L3 = H1 ∪ Hge := by
    ext x; simp only [H1, Hge, mem_union, mem_filter]
    constructor
    · intro hx
      have h1 := h_d2_ge1 x hx
      by_cases h : (H.neighborFinset x ∩ L2).card = 1
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hL3_card : L3.card = H1.card + H2.card + H3.card := by
    rw [hL3_part, card_union_of_disjoint hH1_Hge, hHge_eq, card_union_of_disjoint hH23]
    omega
  have hsum_parts : H1.card + 2 * H2.card + 3 * H3.card = 36 := by
    have h1 : ∑ x ∈ H1, (H.neighborFinset x ∩ L2).card = H1.card := by
      calc ∑ x ∈ H1, (H.neighborFinset x ∩ L2).card
          = ∑ _x ∈ H1, 1 := Finset.sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
        _ = H1.card := by simp
    have h2 : ∑ x ∈ H2, (H.neighborFinset x ∩ L2).card = 2 * H2.card := by
      calc ∑ x ∈ H2, (H.neighborFinset x ∩ L2).card
          = ∑ _x ∈ H2, 2 := Finset.sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
        _ = 2 * H2.card := by simp [mul_comm]
    have h3 : ∑ x ∈ H3, (H.neighborFinset x ∩ L2).card = 3 * H3.card := by
      calc ∑ x ∈ H3, (H.neighborFinset x ∩ L2).card
          = ∑ _x ∈ H3, 3 := Finset.sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
        _ = 3 * H3.card := by simp [mul_comm]
    have htot := h_sum_d2
    rw [hL3_part, Finset.sum_union hH1_Hge, hHge_eq, Finset.sum_union hH23, h1, h2, h3] at htot
    omega
  let Hmatch : Finset W := Hge.filter (fun x => (H.neighborFinset x ∩ Hge).Nonempty)
  let Hiso : Finset W := Hge \ Hmatch
  have hHmatch_sub : Hmatch ⊆ Hge := Finset.filter_subset _ _
  have hHge_split : Hge = Hmatch ∪ Hiso := (Finset.union_sdiff_of_subset hHmatch_sub).symm
  have hHmatch_iso : Disjoint Hmatch Hiso := Finset.disjoint_sdiff
  let L4priv : Finset W := L4.filter (fun z => (H.neighborFinset z ∩ Hge).Nonempty)
  let L4rem : Finset W := L4 \ L4priv
  have hL4priv_sub : L4priv ⊆ L4 := Finset.filter_subset _ _
  have hL4_split : L4 = L4priv ∪ L4rem := (Finset.union_sdiff_of_subset hL4priv_sub).symm
  have hL4_disj : Disjoint L4priv L4rem := Finset.disjoint_sdiff
  have hL4_card : L4.card = L4priv.card + L4rem.card := by
    rw [hL4_split, card_union_of_disjoint hL4_disj]
  let H1hit : Finset W := H1.filter (fun y => (H.neighborFinset y ∩ Hge).Nonempty)
  have hH1hit_sub : H1hit ⊆ H1 := Finset.filter_subset _ _
  have h_match_bound : 2 * (Hmatch ∩ H2).card ≤
      ∑ x ∈ Hmatch, 2 * (H.neighborFinset x ∩ L4).card := by
    have hleft : 2 * (Hmatch ∩ H2).card = ∑ x ∈ Hmatch, if x ∈ H2 then 2 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 2
    rw [hleft]
    apply Finset.sum_le_sum
    intro x hx
    split_ifs with hx2
    · obtain ⟨hxge, y, hym⟩ := mem_filter.mp hx
      obtain ⟨hxy, hyge⟩ := mem_inter.mp hym
      rw [mem_neighborFinset] at hxy
      obtain ⟨hy3, hyd2⟩ := mem_filter.mp hyge
      have hx3 : x ∈ L3 := (mem_filter.mp hxge).1
      have hL3_eq : H.neighborFinset x ∩ L3 = {y} := by
        ext w
        simp only [mem_inter, mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨hxw, hw3⟩
          exact h_sep y hy3 hyd2 x (mem_union_left _ hx3) hxy.symm w hw3 hxw
        · rintro rfl; exact ⟨hxy, hy3⟩
      have hdeg := degree_split_three H h23 h24 h34 (h_L3_sub x hx3)
      rw [hL3_eq, card_singleton, (mem_filter.mp hx2).2, h4 x] at hdeg
      omega
    · omega
  have h_iso_bound : 2 * (Hiso ∩ H2).card + (Hiso ∩ H3).card ≤
      ∑ x ∈ Hiso, (H.neighborFinset x ∩ H1).card +
        ∑ x ∈ Hiso, 2 * (H.neighborFinset x ∩ L4).card := by
    have hleft : 2 * (Hiso ∩ H2).card + (Hiso ∩ H3).card =
        ∑ x ∈ Hiso, if x ∈ H2 then 2 else 1 := by
      have hsplit : Hiso = (Hiso ∩ H2) ∪ (Hiso ∩ H3) := by
        ext x
        simp only [mem_union, mem_inter]
        constructor
        · intro hx
          have hxge : x ∈ Hge := (mem_sdiff.mp hx).1
          rw [hHge_eq, mem_union] at hxge
          rcases hxge with h2 | h3
          · exact Or.inl ⟨hx, h2⟩
          · exact Or.inr ⟨hx, h3⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hd : Disjoint (Hiso ∩ H2) (Hiso ∩ H3) :=
        hH23.mono Finset.inter_subset_right Finset.inter_subset_right
      conv_rhs => rw [hsplit, Finset.sum_union hd]
      have s2 : ∑ x ∈ Hiso ∩ H2, (if x ∈ H2 then 2 else 1) = 2 * (Hiso ∩ H2).card := by
        calc ∑ x ∈ Hiso ∩ H2, (if x ∈ H2 then 2 else 1)
            = ∑ _x ∈ Hiso ∩ H2, 2 := Finset.sum_congr rfl (fun x hx => by simp [(mem_inter.mp hx).2])
          _ = 2 * (Hiso ∩ H2).card := by simp [mul_comm]
      have s3 : ∑ x ∈ Hiso ∩ H3, (if x ∈ H2 then 2 else 1) = (Hiso ∩ H3).card := by
        calc ∑ x ∈ Hiso ∩ H3, (if x ∈ H2 then 2 else 1)
            = ∑ _x ∈ Hiso ∩ H3, 1 := Finset.sum_congr rfl (fun x hx => by
                have hnot2 : x ∉ H2 := fun h2 => Finset.disjoint_left.mp hH23 h2 (mem_inter.mp hx).2
                simp [hnot2])
          _ = (Hiso ∩ H3).card := by simp
      rw [s2, s3]
    rw [hleft, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    have hxge : x ∈ Hge := (mem_sdiff.mp hx).1
    have hxnotm : x ∉ Hmatch := (mem_sdiff.mp hx).2
    have hx3 : x ∈ L3 := (mem_filter.mp hxge).1
    have hno_ge : H.neighborFinset x ∩ Hge = ∅ := by
      by_contra hne
      exact hxnotm (mem_filter.mpr ⟨hxge, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    have hL3_eq_H1 : H.neighborFinset x ∩ L3 = H.neighborFinset x ∩ H1 := by
      ext y
      simp only [mem_inter]
      constructor
      · rintro ⟨hxy, hy3⟩
        rw [hL3_part, mem_union] at hy3
        rcases hy3 with hy1 | hyge
        · exact ⟨hxy, hy1⟩
        · exfalso
          have : y ∈ H.neighborFinset x ∩ Hge := mem_inter.mpr ⟨hxy, hyge⟩
          rw [hno_ge] at this
          exact Finset.notMem_empty y this
      · rintro ⟨hxy, hy1⟩
        exact ⟨hxy, (mem_filter.mp hy1).1⟩
    have hdeg := degree_split_three H h23 h24 h34 (h_L3_sub x hx3)
    rw [hL3_eq_H1, h4 x] at hdeg
    split_ifs with hx2
    · have hd2 := (mem_filter.mp hx2).2; omega
    · have hx3' : x ∈ H3 := by
        rw [hHge_eq, mem_union] at hxge
        exact hxge.resolve_left hx2
      have hd3 := (mem_filter.mp hx3').2; omega
  have hH2_split : (Hmatch ∩ H2).card + (Hiso ∩ H2).card = H2.card := by
    have hd : Disjoint (Hmatch ∩ H2) (Hiso ∩ H2) :=
      hHmatch_iso.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← card_union_of_disjoint hd]
    congr 1
    ext x
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact h2
    · intro hx2
      have hxge : x ∈ Hge := by rw [hHge_eq]; exact mem_union_left _ hx2
      rw [hHge_split, mem_union] at hxge
      rcases hxge with hm | hi
      · exact Or.inl ⟨hm, hx2⟩
      · exact Or.inr ⟨hi, hx2⟩
  have hL4priv_sum : ∑ x ∈ Hge, (H.neighborFinset x ∩ L4).card = L4priv.card := by
    rw [double_count_adj H Hge L4, hL4_split, Finset.sum_union hL4_disj]
    have hpriv : ∑ z ∈ L4priv, (H.neighborFinset z ∩ Hge).card = L4priv.card := by
      calc ∑ z ∈ L4priv, (H.neighborFinset z ∩ Hge).card
          = ∑ _z ∈ L4priv, 1 := by
              apply Finset.sum_congr rfl
              intro z hz
              obtain ⟨hz4, x, hxm⟩ := mem_filter.mp hz
              obtain ⟨hzx, hxge⟩ := mem_inter.mp hxm
              rw [mem_neighborFinset] at hzx
              obtain ⟨hx3, hxd2⟩ := mem_filter.mp hxge
              have heq : H.neighborFinset z ∩ Hge = {x} := by
                ext y
                simp only [mem_inter, mem_neighborFinset, mem_singleton]
                constructor
                · rintro ⟨hzy, hyge⟩
                  exact h_sep x hx3 hxd2 z (mem_union_right _ hz4) hzx.symm y (mem_filter.mp hyge).1 hzy
                · rintro rfl; exact ⟨hzx, hxge⟩
              rw [heq, card_singleton]
        _ = L4priv.card := by simp
    have hrem : ∑ z ∈ L4rem, (H.neighborFinset z ∩ Hge).card = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      obtain ⟨hz4, hnotp⟩ := mem_sdiff.mp hz
      by_contra hne
      exact hnotp (mem_filter.mpr ⟨hz4, Finset.card_pos.mp (by omega)⟩)
    rw [hpriv, hrem, add_zero]
  have hH1hit_sum : ∑ x ∈ Hge, (H.neighborFinset x ∩ H1).card = H1hit.card := by
    rw [double_count_adj H Hge H1]
    have hH1_split : H1 = H1hit ∪ (H1 \ H1hit) := (Finset.union_sdiff_of_subset hH1hit_sub).symm
    rw [hH1_split, Finset.sum_union Finset.disjoint_sdiff]
    have hhit : ∑ y ∈ H1hit, (H.neighborFinset y ∩ Hge).card = H1hit.card := by
      calc ∑ y ∈ H1hit, (H.neighborFinset y ∩ Hge).card
          = ∑ _y ∈ H1hit, 1 := by
              apply Finset.sum_congr rfl
              intro y hy
              obtain ⟨hy1, x, hxm⟩ := mem_filter.mp hy
              obtain ⟨hyx, hxge⟩ := mem_inter.mp hxm
              rw [mem_neighborFinset] at hyx
              obtain ⟨hx3, hxd2⟩ := mem_filter.mp hxge
              have hy3 : y ∈ L3 := (mem_filter.mp hy1).1
              have heq : H.neighborFinset y ∩ Hge = {x} := by
                ext w
                simp only [mem_inter, mem_neighborFinset, mem_singleton]
                constructor
                · rintro ⟨hyw, hwge⟩
                  exact h_sep x hx3 hxd2 y (mem_union_left _ hy3) hyx.symm w (mem_filter.mp hwge).1 hyw
                · rintro rfl; exact ⟨hyx, hxge⟩
              rw [heq, card_singleton]
        _ = H1hit.card := by simp
    have hmiss : ∑ y ∈ H1 \ H1hit, (H.neighborFinset y ∩ Hge).card = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      obtain ⟨hy1, hnoth⟩ := mem_sdiff.mp hy
      by_contra hne
      exact hnoth (mem_filter.mpr ⟨hy1, Finset.card_pos.mp (by omega)⟩)
    rw [hhit, hmiss, add_zero]
  have hH1hit_le_2rem : H1hit.card ≤ 2 * L4rem.card := by
    have hdc := double_count_adj H H1hit L4rem
    have hL : ∑ y ∈ H1hit, (H.neighborFinset y ∩ L4rem).card = 2 * H1hit.card := by
      calc ∑ y ∈ H1hit, (H.neighborFinset y ∩ L4rem).card
          = ∑ _y ∈ H1hit, 2 := by
              apply Finset.sum_congr rfl
              intro y hy
              obtain ⟨hy1, x, hxm⟩ := mem_filter.mp hy
              obtain ⟨hyx, hxge⟩ := mem_inter.mp hxm
              rw [mem_neighborFinset] at hyx
              obtain ⟨hx3, hxd2⟩ := mem_filter.mp hxge
              have hy3 : y ∈ L3 := (mem_filter.mp hy1).1
              have hL3_eq : H.neighborFinset y ∩ L3 = {x} := by
                ext w
                simp only [mem_inter, mem_neighborFinset, mem_singleton]
                constructor
                · rintro ⟨hyw, hw3⟩
                  exact h_sep x hx3 hxd2 y (mem_union_left _ hy3) hyx.symm w hw3 hyw
                · rintro rfl; exact ⟨hyx, hx3⟩
              have hdeg := degree_split_three H h23 h24 h34 (h_L3_sub y hy3)
              rw [hL3_eq, card_singleton, (mem_filter.mp hy1).2, h4 y] at hdeg
              have hL4_eq : H.neighborFinset y ∩ L4rem = H.neighborFinset y ∩ L4 := by
                ext z
                simp only [mem_inter, L4rem, mem_sdiff]
                constructor
                · rintro ⟨hyz, hz4, _⟩; exact ⟨hyz, hz4⟩
                · rintro ⟨hyz, hz4⟩
                  refine ⟨hyz, hz4, ?_⟩
                  intro hzp
                  obtain ⟨_, x', hx'm⟩ := mem_filter.mp hzp
                  obtain ⟨hzx', hx'ge⟩ := mem_inter.mp hx'm
                  rw [mem_neighborFinset] at hzx'
                  obtain ⟨hx'3, hx'd2⟩ := mem_filter.mp hx'ge
                  have hyz' : H.Adj y z := (mem_neighborFinset H y z).1 hyz
                  have hy_eq := h_sep x' hx'3 hx'd2 z (mem_union_right _ hz4) hzx'.symm y hy3 hyz'.symm
                  exact Finset.disjoint_left.mp hH1_Hge hy1 (hy_eq ▸ hx'ge)
              rw [hL4_eq]; omega
        _ = 2 * H1hit.card := by simp [mul_comm]
    have hR : ∑ z ∈ L4rem, (H.neighborFinset z ∩ H1hit).card ≤ 4 * L4rem.card := by
      calc ∑ z ∈ L4rem, (H.neighborFinset z ∩ H1hit).card
          ≤ ∑ z ∈ L4rem, (H.neighborFinset z).card :=
              Finset.sum_le_sum (fun z _ => Finset.card_le_card Finset.inter_subset_left)
        _ = ∑ _z ∈ L4rem, 4 :=
              Finset.sum_congr rfl (fun z _ => by rw [card_neighborFinset_eq_degree, h4 z])
        _ = 4 * L4rem.card := by simp [mul_comm]
    omega
  have hmain_ineq : 2 * H2.card + (Hiso ∩ H3).card ≤ 2 * L4.card := by
    have hsum_L4 : ∑ x ∈ Hmatch, 2 * (H.neighborFinset x ∩ L4).card +
        ∑ x ∈ Hiso, 2 * (H.neighborFinset x ∩ L4).card = 2 * L4priv.card := by
      rw [← Finset.sum_union hHmatch_iso, ← hHge_split, ← Finset.mul_sum, hL4priv_sum]
    have hsum_H1 : ∑ x ∈ Hiso, (H.neighborFinset x ∩ H1).card ≤ H1hit.card := by
      rw [← hH1hit_sum]
      exact Finset.sum_le_sum_of_subset Finset.sdiff_subset
    omega
  have hH3_le1 : H3.card ≤ 1 := h_a3_le1
  refine ⟨by omega, ?_⟩
  intro hge_ne
  by_cases hH2_pos : 0 < H2.card
  · exact Finset.card_pos.mp (by omega : 0 < L4.card)
  · have hH2_zero : H2.card = 0 := by omega
    have hH2_emp : H2 = ∅ := Finset.card_eq_zero.mp hH2_zero
    have hHge_eq_H3 : Hge = H3 := by rw [hHge_eq, hH2_emp, Finset.empty_union]
    have hH3_pos : 0 < H3.card := by rw [← hHge_eq_H3]; exact Finset.card_pos.mpr hge_ne
    have hH3_eq1 : H3.card = 1 := by omega
    have hHmatch_emp : Hmatch = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨hxge, y, hym⟩ := mem_filter.mp hx
      obtain ⟨hxy, hyge⟩ := mem_inter.mp hym
      rw [mem_neighborFinset] at hxy
      have hxy_ne : x ≠ y := H.ne_of_adj hxy
      have hcard_ge2 : 2 ≤ Hge.card := Finset.one_lt_card.mpr ⟨x, hxge, y, hyge, hxy_ne⟩
      rw [hHge_eq_H3] at hcard_ge2
      omega
    have hHiso_H3 : Hiso ∩ H3 = H3 := by
      simp [Hiso, hHmatch_emp, hHge_eq_H3]
    rw [hHiso_H3, hH3_eq1] at hmain_ineq
    exact Finset.card_pos.mp (by omega : 0 < L4.card)

private lemma bfs_no_all_d1_empty_L4
    {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    {L1 L2 L3 L4 : Finset W}
    (h12 : Disjoint L1 L2) (h13 : Disjoint L1 L3) (h23 : Disjoint L2 L3)
    (h24 : Disjoint L2 L4) (h34 : Disjoint L3 L4)
    (hL1_card : L1.card = 4)
    (hL2_par : ∀ u ∈ L2, ∃ a ∈ L1, H.Adj a u)
    (hL2_uniq : ∀ u ∈ L2, ∀ a1 ∈ L1, ∀ a2 ∈ L1, H.Adj a1 u → H.Adj a2 u → a1 = a2)
    (hL2_branch_card : ∀ a ∈ L1, (L2.filter (H.Adj a)).card = 3)
    (hL2_to_L3 : ∀ u ∈ L2, (H.neighborFinset u ∩ L3).card = 3)
    (h_L3_sub : ∀ x ∈ L3, H.neighborFinset x ⊆ L2 ∪ L3 ∪ L4)
    (h_same_branch : ∀ z ∈ L3 ∪ L4, ∀ y1 ∈ L3, ∀ y2 ∈ L3, y1 ≠ y2 → H.Adj y1 z → H.Adj z y2 →
      ∀ a1 ∈ L1, ∀ a2 ∈ L1, ∀ u1 ∈ L2, ∀ u2 ∈ L2,
        H.Adj a1 u1 → H.Adj y1 u1 → H.Adj a2 u2 → H.Adj y2 u2 → a1 = a2)
    (h_all_d1 : ∀ x ∈ L3, (H.neighborFinset x ∩ L2).card = 1)
    (hL4_emp : L4 = ∅) :
    False := by
  have hL3_deg3 : ∀ x ∈ L3, (H.neighborFinset x ∩ L3).card = 3 := by
    intro x hx
    have hdeg := degree_split_three H h23 h24 h34 (h_L3_sub x hx)
    rw [h_all_d1 x hx, hL4_emp, Finset.inter_empty, card_empty, h4 x] at hdeg
    omega
  have hL3_branch_card : ∀ a ∈ L1,
      (L3.filter (fun x => ∃ u ∈ L2.filter (H.Adj a), H.Adj u x)).card = 9 := by
    intro a ha
    let Ba : Finset W := L2.filter (H.Adj a)
    have hEq : L3.filter (fun x => ∃ u ∈ Ba, H.Adj u x) =
        Ba.biUnion (fun u => H.neighborFinset u ∩ L3) := by
      ext x
      simp only [mem_filter, mem_biUnion, mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hx3, u, huB, hux⟩; exact ⟨u, huB, hux, hx3⟩
      · rintro ⟨u, huB, hux, hx3⟩; exact ⟨hx3, u, huB, hux⟩
    have hdisj : Set.PairwiseDisjoint (Ba : Set W) (fun u => H.neighborFinset u ∩ L3) := by
      intro u1 hu1 u2 hu2 hu12
      have hu1' : u1 ∈ Ba := mem_coe.mp hu1
      have hu2' : u2 ∈ Ba := mem_coe.mp hu2
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨hu1x, hx3⟩ := mem_inter.mp hx1
      obtain ⟨hu2x, _⟩ := mem_inter.mp hx2
      rw [mem_neighborFinset] at hu1x hu2x
      have hm1 : u1 ∈ H.neighborFinset x ∩ L2 :=
        mem_inter.mpr ⟨(mem_neighborFinset H x u1).2 hu1x.symm, (mem_filter.mp hu1').1⟩
      have hm2 : u2 ∈ H.neighborFinset x ∩ L2 :=
        mem_inter.mpr ⟨(mem_neighborFinset H x u2).2 hu2x.symm, (mem_filter.mp hu2').1⟩
      exact hu12 (Finset.card_le_one.mp (by rw [h_all_d1 x hx3]) u1 hm1 u2 hm2)
    rw [hEq, Finset.card_biUnion hdisj]
    have hterm : ∀ u ∈ Ba, (H.neighborFinset u ∩ L3).card = 3 :=
      fun u hu => hL2_to_L3 u (mem_filter.mp hu).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hL2_branch_card a ha]
  have h_branch_uniq : ∀ x ∈ L3, ∀ a1 ∈ L1, ∀ a2 ∈ L1,
      (∃ u1 ∈ L2.filter (H.Adj a1), H.Adj u1 x) →
      (∃ u2 ∈ L2.filter (H.Adj a2), H.Adj u2 x) → a1 = a2 := by
    rintro x hx3 a1 ha1 a2 ha2 ⟨u1, hu1, hu1x⟩ ⟨u2, hu2, hu2x⟩
    have hu1m : u1 ∈ H.neighborFinset x ∩ L2 :=
      mem_inter.mpr ⟨(mem_neighborFinset H x u1).2 hu1x.symm, (mem_filter.mp hu1).1⟩
    have hu2m : u2 ∈ H.neighborFinset x ∩ L2 :=
      mem_inter.mpr ⟨(mem_neighborFinset H x u2).2 hu2x.symm, (mem_filter.mp hu2).1⟩
    have hu12 : u1 = u2 := Finset.card_le_one.mp (by rw [h_all_d1 x hx3]) u1 hu1m u2 hu2m
    subst hu12
    exact hL2_uniq u1 (mem_filter.mp hu1).1 a1 ha1 a2 ha2 (mem_filter.mp hu1).2 (mem_filter.mp hu2).2
  have h_branch_ex : ∀ x ∈ L3, ∃ a ∈ L1, ∃ u ∈ L2.filter (H.Adj a), H.Adj u x := by
    intro x hx3
    obtain ⟨u, hum⟩ := Finset.card_pos.mp (by rw [h_all_d1 x hx3]; omega : 0 < (H.neighborFinset x ∩ L2).card)
    obtain ⟨hxu, hu2⟩ := mem_inter.mp hum
    rw [mem_neighborFinset] at hxu
    obtain ⟨a, ha1, hau⟩ := hL2_par u hu2
    exact ⟨a, ha1, u, mem_filter.mpr ⟨hu2, hau⟩, hxu.symm⟩
  have h_no_intra : ∀ a ∈ L1, ∀ y ∈ L3, ∀ w ∈ L3,
      (∃ u ∈ L2.filter (H.Adj a), H.Adj u y) →
      (∃ v ∈ L2.filter (H.Adj a), H.Adj v w) → ¬ H.Adj y w := by
    rintro a ha1 y hy3 w hw3 ⟨u, hu, huy⟩ ⟨v, hv, hvw⟩ hyw
    obtain ⟨hu2, hau⟩ := mem_filter.mp hu
    obtain ⟨hv2, hav⟩ := mem_filter.mp hv
    by_cases huv : u = v
    · subst huv; exact htri u y w huy hyw hvw.symm
    · have hnd5 : [u, y, w, v, a].Nodup := by
        have d12 : ∀ p ∈ L1, ∀ q ∈ L2, p ≠ q := fun p hp q hq h =>
          Finset.disjoint_left.mp h12 hp (h ▸ hq)
        have d13 : ∀ p ∈ L1, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
          Finset.disjoint_left.mp h13 hp (h ▸ hq)
        have d23 : ∀ p ∈ L2, ∀ q ∈ L3, p ≠ q := fun p hp q hq h =>
          Finset.disjoint_left.mp h23 hp (h ▸ hq)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨d23 u hu2 y hy3, d23 u hu2 w hw3, huv, (d12 a ha1 u hu2).symm⟩,
          ⟨H.ne_of_adj hyw, (d23 v hv2 y hy3).symm, (d13 a ha1 y hy3).symm⟩,
          ⟨(d23 v hv2 w hw3).symm, (d13 a ha1 w hw3).symm⟩,
          (d12 a ha1 v hv2).symm⟩
      exact hno5 (cycle5 hnd5 hau huy hyw hvw.symm hav.symm)
  obtain ⟨a, ha1⟩ := Finset.card_pos.mp (by omega : 0 < L1.card)
  let L3a : Finset W := L3.filter (fun x => ∃ u ∈ L2.filter (H.Adj a), H.Adj u x)
  have hL3a_card : L3a.card = 9 := hL3_branch_card a ha1
  obtain ⟨y0, hy0a⟩ := Finset.card_pos.mp (by omega : 0 < L3a.card)
  have hy03 : y0 ∈ L3 := (mem_filter.mp hy0a).1
  let N1' : Finset W := H.neighborFinset y0 ∩ L3
  have hN1'_card : N1'.card = 3 := hL3_deg3 y0 hy03
  obtain ⟨w0, hw0N1⟩ := Finset.card_pos.mp (by omega : 0 < N1'.card)
  obtain ⟨hy0w0, hw03⟩ := mem_inter.mp hw0N1
  rw [mem_neighborFinset] at hy0w0
  obtain ⟨b, hb1, v0, hv0b, hv0w0⟩ := h_branch_ex w0 hw03
  have hab : a ≠ b := by
    intro heq; subst heq
    exact h_no_intra a ha1 y0 hy03 w0 hw03 (mem_filter.mp hy0a).2 ⟨v0, hv0b, hv0w0⟩ hy0w0
  let L3b : Finset W := L3.filter (fun x => ∃ u ∈ L2.filter (H.Adj b), H.Adj u x)
  have hL3b_card : L3b.card = 9 := hL3_branch_card b hb1
  have hL3ab_disj : Disjoint L3a L3b := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab (h_branch_uniq x (mem_filter.mp hxa).1 a ha1 b hb1 (mem_filter.mp hxa).2 (mem_filter.mp hxb).2)
  have hN1'_sub_b : N1' ⊆ L3b := by
    intro w hw
    obtain ⟨hy0w, hw3⟩ := mem_inter.mp hw
    rw [mem_neighborFinset] at hy0w
    obtain ⟨b', hb'1, v, hvb', hvw⟩ := h_branch_ex w hw3
    have hb'_eq : b' = b := by
      by_cases hww0 : w = w0
      · subst hww0
        exact h_branch_uniq w hw3 b' hb'1 b hb1 ⟨v, hvb', hvw⟩ ⟨v0, hv0b, hv0w0⟩
      · exact h_same_branch y0 (mem_union_left _ hy03) w hw3 w0 hw03 hww0
          hy0w.symm hy0w0 b' hb'1 b hb1 v (mem_filter.mp hvb').1 v0 (mem_filter.mp hv0b).1
          (mem_filter.mp hvb').2 hvw.symm (mem_filter.mp hv0b).2 hv0w0.symm
    subst hb'_eq
    exact mem_filter.mpr ⟨hw3, v, hvb', hvw⟩
  have hN1'_nbrs_in_a : ∀ w ∈ N1', H.neighborFinset w ∩ L3 ⊆ L3a := by
    intro w hw v hv
    obtain ⟨hy0w, hw3⟩ := mem_inter.mp hw
    obtain ⟨hwv, hv3⟩ := mem_inter.mp hv
    rw [mem_neighborFinset] at hy0w hwv
    obtain ⟨a', ha'1, u, hua', huv⟩ := h_branch_ex v hv3
    have ha'_eq : a' = a := by
      by_cases hvy0 : v = y0
      · subst hvy0
        exact h_branch_uniq v hv3 a' ha'1 a ha1 ⟨u, hua', huv⟩ (mem_filter.mp hy0a).2
      · obtain ⟨u0, hu0a, hu0y0⟩ := (mem_filter.mp hy0a).2
        exact h_same_branch w (mem_union_left _ hw3) v hv3 y0 hy03 hvy0
          hwv.symm hy0w.symm a' ha'1 a ha1 u (mem_filter.mp hua').1 u0 (mem_filter.mp hu0a).1
          (mem_filter.mp hua').2 huv.symm (mem_filter.mp hu0a).2 hu0y0.symm
    subst ha'_eq
    exact mem_filter.mpr ⟨hv3, u, hua', huv⟩
  let N2' : Finset W := N1'.biUnion (fun w => (H.neighborFinset w ∩ L3).erase y0)
  have hN2'_disj : Set.PairwiseDisjoint (N1' : Set W) (fun w => (H.neighborFinset w ∩ L3).erase y0) := by
    intro w1 hw1 w2 hw2 hw12
    have hw1' : w1 ∈ N1' := mem_coe.mp hw1
    have hw2' : w2 ∈ N1' := mem_coe.mp hw2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨hvy0, hv1'⟩ := mem_erase.mp hv1
    obtain ⟨_, hv2'⟩ := mem_erase.mp hv2
    have hw1v := (mem_neighborFinset H w1 v).1 (mem_inter.mp hv1').1
    have hw2v := (mem_neighborFinset H w2 v).1 (mem_inter.mp hv2').1
    have hy0w1 := (mem_neighborFinset H y0 w1).1 (mem_inter.mp hw1').1
    have hy0w2 := (mem_neighborFinset H y0 w2).1 (mem_inter.mp hw2').1
    rcases hc4 y0 w1 v w2 hy0w1 hw1v hw2v.symm hy0w2.symm with hy0v | hww
    · exact hvy0 hy0v.symm
    · exact hw12 hww
  have hN2'_card : N2'.card = 6 := by
    rw [Finset.card_biUnion hN2'_disj]
    have hterm : ∀ w ∈ N1', ((H.neighborFinset w ∩ L3).erase y0).card = 2 := by
      intro w hw
      have hy0m : y0 ∈ H.neighborFinset w ∩ L3 :=
        mem_inter.mpr ⟨(mem_neighborFinset H w y0).2 ((mem_neighborFinset H y0 w).1 (mem_inter.mp hw).1).symm, hy03⟩
      rw [card_erase_of_mem hy0m, hL3_deg3 w (mem_inter.mp hw).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hN1'_card]
  have hN2'_sub_a : N2' ⊆ L3a := by
    intro v hv
    obtain ⟨w, hw1, hve⟩ := mem_biUnion.mp hv
    exact hN1'_nbrs_in_a w hw1 (mem_erase.mp hve).2
  have hy0_not_N2' : y0 ∉ N2' := by
    intro hy0m
    obtain ⟨w, _, hve⟩ := mem_biUnion.mp hy0m
    exact (mem_erase.mp hve).1 rfl
  let Rb : Finset W := L3b \ N1'
  have hRb_card : Rb.card = 6 := by
    have h := card_sdiff_add_card_eq_card hN1'_sub_b
    change Rb.card + N1'.card = L3b.card at h
    omega
  have hN2'_par : ∀ v ∈ N2', ∃ w ∈ N1', H.Adj w v := by
    intro v hv
    obtain ⟨w, hw1, hve⟩ := mem_biUnion.mp hv
    exact ⟨w, hw1, (mem_neighborFinset H w v).1 (mem_inter.mp (mem_erase.mp hve).2).1⟩
  have hN2'_uniq : ∀ v ∈ N2', ∀ w1 ∈ N1', ∀ w2 ∈ N1', H.Adj w1 v → H.Adj w2 v → w1 = w2 := by
    intro v hv w1 hw1 w2 hw2 hw1v hw2v
    have hy0w1 := (mem_neighborFinset H y0 w1).1 (mem_inter.mp hw1).1
    have hy0w2 := (mem_neighborFinset H y0 w2).1 (mem_inter.mp hw2).1
    rcases hc4 y0 w1 v w2 hy0w1 hw1v hw2v.symm hy0w2.symm with hy0v | hww
    · exact False.elim (hy0_not_N2' (hy0v ▸ hv))
    · exact hww
  have hN2'_to_Rb : ∀ v ∈ N2', (H.neighborFinset v ∩ Rb).card = 2 := by
    intro v hv
    obtain ⟨w, hw1, hwv⟩ := hN2'_par v hv
    have hv3 : v ∈ L3 := (mem_filter.mp (hN2'_sub_a hv)).1
    have hnbrs_sub_b : H.neighborFinset v ∩ L3 ⊆ L3b := by
      intro z hz
      obtain ⟨hvz, hz3⟩ := mem_inter.mp hz
      rw [mem_neighborFinset] at hvz
      obtain ⟨b', hb'1, u, hub', huz⟩ := h_branch_ex z hz3
      have hb'_eq : b' = b := by
        by_cases hzw : z = w
        · subst hzw
          exact h_branch_uniq z hz3 b' hb'1 b hb1 ⟨u, hub', huz⟩ (mem_filter.mp (hN1'_sub_b hw1)).2
        · obtain ⟨u_w, hu_wb, hu_ww⟩ := (mem_filter.mp (hN1'_sub_b hw1)).2
          exact h_same_branch v (mem_union_left _ hv3) z hz3 w (mem_inter.mp hw1).2 hzw
            hvz.symm hwv.symm b' hb'1 b hb1 u (mem_filter.mp hub').1 u_w (mem_filter.mp hu_wb).1
            (mem_filter.mp hub').2 huz.symm (mem_filter.mp hu_wb).2 hu_ww.symm
      subst hb'_eq
      exact mem_filter.mpr ⟨hz3, u, hub', huz⟩
    have hRb_eq : H.neighborFinset v ∩ Rb = (H.neighborFinset v ∩ L3).erase w := by
      ext z
      simp only [mem_inter, Rb, mem_sdiff, mem_erase]
      constructor
      · rintro ⟨hvz, hz_b, hz_not_N1⟩
        exact ⟨fun h => hz_not_N1 (h ▸ hw1), hvz, (mem_filter.mp hz_b).1⟩
      · rintro ⟨hzw, hvz, hz3⟩
        refine ⟨hvz, hnbrs_sub_b (mem_inter.mpr ⟨hvz, hz3⟩), ?_⟩
        intro hzN1
        exact hzw (hN2'_uniq v hv z hzN1 w hw1 ((mem_neighborFinset H v z).1 hvz).symm hwv)
    have hwm : w ∈ H.neighborFinset v ∩ L3 :=
      mem_inter.mpr ⟨(mem_neighborFinset H v w).2 hwv.symm, (mem_inter.mp hw1).2⟩
    rw [hRb_eq, card_erase_of_mem hwm, hL3_deg3 v hv3]
  have hsum_d' : ∑ z ∈ Rb, (H.neighborFinset z ∩ N2').card = 12 := by
    rw [double_count_adj H Rb N2']
    rw [Finset.sum_congr rfl hN2'_to_Rb, Finset.sum_const, smul_eq_mul, hN2'_card]
  have hd01 : Disjoint ({y0} : Finset W) N1' := by
    rw [Finset.disjoint_singleton_left]; intro h
    exact H.loopless.irrefl y0 ((mem_neighborFinset H y0 y0).1 (mem_inter.mp h).1)
  have hd02 : Disjoint ({y0} : Finset W) N2' := by
    rw [Finset.disjoint_singleton_left]; exact hy0_not_N2'
  have hd03 : Disjoint ({y0} : Finset W) Rb := by
    rw [Finset.disjoint_singleton_left]; intro h
    exact Finset.disjoint_left.mp hL3ab_disj hy0a (mem_sdiff.mp h).1
  have hd12 : Disjoint N1' N2' :=
    hL3ab_disj.symm.mono hN1'_sub_b hN2'_sub_a
  have hd13 : Disjoint N1' Rb := Finset.disjoint_sdiff
  have hd23 : Disjoint N2' Rb :=
    hL3ab_disj.mono hN2'_sub_a Finset.sdiff_subset
  have hy0_adj_N1' : ∀ w ∈ N1', H.Adj y0 w := fun w hw => (mem_neighborFinset H y0 w).1 (mem_inter.mp hw).1
  have hd'_le3 : ∀ z ∈ Rb, (H.neighborFinset z ∩ N2').card ≤ 3 := by
    intro z hz
    have hdc := double_count_adj H (H.neighborFinset z ∩ N2') N1'
    have hL : (H.neighborFinset z ∩ N2').card ≤
        ∑ v ∈ H.neighborFinset z ∩ N2', (H.neighborFinset v ∩ N1').card := by
      calc (H.neighborFinset z ∩ N2').card
          = ∑ _v ∈ H.neighborFinset z ∩ N2', 1 := by simp
        _ ≤ ∑ v ∈ H.neighborFinset z ∩ N2', (H.neighborFinset v ∩ N1').card := by
            apply Finset.sum_le_sum
            intro v hv
            obtain ⟨w, hw1, hwv⟩ := hN2'_par v (mem_inter.mp hv).2
            exact Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(mem_neighborFinset H v w).2 hwv.symm, hw1⟩⟩
    have hR : ∑ w ∈ N1', (H.neighborFinset w ∩ (H.neighborFinset z ∩ N2')).card ≤ N1'.card := by
      calc ∑ w ∈ N1', (H.neighborFinset w ∩ (H.neighborFinset z ∩ N2')).card
          ≤ ∑ _w ∈ N1', 1 := by
              apply Finset.sum_le_sum
              intro w hw
              apply Finset.card_le_one.mpr
              intro v1 hv1 v2 hv2
              obtain ⟨hwv1, hv1m⟩ := mem_inter.mp hv1
              obtain ⟨hwv2, hv2m⟩ := mem_inter.mp hv2
              rw [mem_neighborFinset] at hwv1 hwv2
              have hzv1 := (mem_neighborFinset H z v1).1 (mem_inter.mp hv1m).1
              have hzv2 := (mem_neighborFinset H z v2).1 (mem_inter.mp hv2m).1
              rcases hc4 w v1 z v2 hwv1 hzv1.symm hzv2 hwv2.symm with hwz | hv12
              · exact False.elim (Finset.disjoint_left.mp hd13 hw (hwz ▸ hz))
              · exact hv12
        _ = N1'.card := by simp
    omega
  by_cases hex3 : ∃ z0 ∈ Rb, (H.neighborFinset z0 ∩ N2').card = 3
  · obtain ⟨z0, hz0, hd0⟩ := hex3
    have hother : ∀ z ∈ Rb.erase z0, (H.neighborFinset z ∩ N2').card ≤ 1 := by
      intro z hz
      obtain ⟨hzz0, hzRb⟩ := mem_erase.mp hz
      by_contra hgt
      exact no_two_high_deg_layers hc4 hno8 hd01 hd02 hd03 hd12 hd13 hd23
        (mem_singleton_self y0) (by omega : 3 ≤ N1'.card) hy0_adj_N1' hN2'_par hN2'_uniq
        hz0 hzRb hzz0.symm (by omega)
    have hsplit : ∑ z ∈ Rb, (H.neighborFinset z ∩ N2').card =
        (H.neighborFinset z0 ∩ N2').card + ∑ z ∈ Rb.erase z0, (H.neighborFinset z ∩ N2').card := by
      rw [← Finset.add_sum_erase _ _ hz0]
    have hrem : ∑ z ∈ Rb.erase z0, (H.neighborFinset z ∩ N2').card ≤ (Rb.erase z0).card := by
      calc ∑ z ∈ Rb.erase z0, (H.neighborFinset z ∩ N2').card
          ≤ ∑ _z ∈ Rb.erase z0, 1 := Finset.sum_le_sum hother
        _ = (Rb.erase z0).card := by simp
    have herase : (Rb.erase z0).card = Rb.card - 1 := card_erase_of_mem hz0
    omega
  · have h_all_le2 : ∀ z ∈ Rb, (H.neighborFinset z ∩ N2').card ≤ 2 := by
      intro z hz
      have hle3 := hd'_le3 z hz
      have hne3 : (H.neighborFinset z ∩ N2').card ≠ 3 := fun h => hex3 ⟨z, hz, h⟩
      omega
    have h_all_eq2 : ∀ z ∈ Rb, (H.neighborFinset z ∩ N2').card = 2 := by
      intro z hz
      by_contra hne
      have hle1 : (H.neighborFinset z ∩ N2').card ≤ 1 := by
        have := h_all_le2 z hz; omega
      have hsplit : ∑ x ∈ Rb, (H.neighborFinset x ∩ N2').card =
          (H.neighborFinset z ∩ N2').card + ∑ x ∈ Rb.erase z, (H.neighborFinset x ∩ N2').card := by
        rw [← Finset.add_sum_erase _ _ hz]
      have hrem : ∑ x ∈ Rb.erase z, (H.neighborFinset x ∩ N2').card ≤ 2 * (Rb.erase z).card := by
        calc ∑ x ∈ Rb.erase z, (H.neighborFinset x ∩ N2').card
            ≤ ∑ _x ∈ Rb.erase z, 2 := Finset.sum_le_sum (fun x hx => h_all_le2 x (mem_erase.mp hx).2)
          _ = 2 * (Rb.erase z).card := by simp [mul_comm]
      have herase : (Rb.erase z).card = Rb.card - 1 := card_erase_of_mem hz
      omega
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < Rb.card)
    obtain ⟨v1, hv1m, u1, hu1m, hv1u1⟩ :=
      Finset.one_lt_card.mp (by rw [h_all_eq2 z1 hz1]; omega : 1 < (H.neighborFinset z1 ∩ N2').card)
    obtain ⟨hz1v1, hv1N2⟩ := mem_inter.mp hv1m
    obtain ⟨hz1u1, hu1N2⟩ := mem_inter.mp hu1m
    rw [mem_neighborFinset] at hz1v1 hz1u1
    obtain ⟨w1, hw1N1, hw1v1⟩ := hN2'_par v1 hv1N2
    obtain ⟨w2, hw2N1, hw2u1⟩ := hN2'_par u1 hu1N2
    have hw12 : w1 ≠ w2 := by
      intro heq; subst heq
      rcases hc4 w1 v1 z1 u1 hw1v1 hz1v1.symm hz1u1 hw2u1.symm with hwz | hvu
      · exact Finset.disjoint_left.mp hd13 hw1N1 (hwz ▸ hz1)
      · exact hv1u1 hvu
    have hpos_z2 : 0 < ((H.neighborFinset v1 ∩ Rb).erase z1).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset H v1 z1).2 hz1v1.symm, hz1⟩),
        hN2'_to_Rb v1 hv1N2]; omega
    obtain ⟨z2, hz2e⟩ := Finset.card_pos.mp hpos_z2
    obtain ⟨hz21, hz2m⟩ := mem_erase.mp hz2e
    obtain ⟨hv1z2, hz2Rb⟩ := mem_inter.mp hz2m
    rw [mem_neighborFinset] at hv1z2
    have hpos_u2 : 0 < ((H.neighborFinset z2 ∩ N2').erase v1).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset H z2 v1).2 hv1z2.symm, hv1N2⟩),
        h_all_eq2 z2 hz2Rb]; omega
    obtain ⟨u2, hu2e⟩ := Finset.card_pos.mp hpos_u2
    obtain ⟨hu2v1, hu2m⟩ := mem_erase.mp hu2e
    obtain ⟨hz2u2, hu2N2⟩ := mem_inter.mp hu2m
    rw [mem_neighborFinset] at hz2u2
    obtain ⟨wu2, hwu2N1, hwu2u2⟩ := hN2'_par u2 hu2N2
    have hwu2_ne_w1 : wu2 ≠ w1 := by
      intro heq; subst heq
      rcases hc4 wu2 v1 z2 u2 hw1v1 hv1z2 hz2u2 hwu2u2.symm with hwz | hvu
      · exact Finset.disjoint_left.mp hd13 hw1N1 (hwz ▸ hz2Rb)
      · exact hu2v1 hvu.symm
    have hwu2_eq_w2 : wu2 = w2 := by
      by_contra hne
      have hu1u2 : u1 ≠ u2 := fun h => hne (hN2'_uniq u1 hu1N2 wu2 hwu2N1 w2 hw2N1 (h ▸ hwu2u2) hw2u1)
      exact no_c8_shared_mid hno8 hd01 hd02 hd03 hd12 hd13 hd23
        (mem_singleton_self y0) hw2N1 hwu2N1 (Ne.symm hne)
        hv1N2 hu1N2 hu2N2 hv1u1 hu2v1.symm hu1u2 hz1 hz2Rb hz21.symm
        (hy0_adj_N1' w2 hw2N1) hw2u1 hz1u1.symm hz1v1 hv1z2 hz2u2 hwu2u2.symm (hy0_adj_N1' wu2 hwu2N1).symm
    subst hwu2_eq_w2
    have hu2u1 : u2 ≠ u1 := by
      intro heq; subst heq
      rcases hc4 z1 v1 z2 u2 hz1v1 hv1z2 hz2u2 hz1u1.symm with hzz | hvu
      · exact hz21 hzz.symm
      · exact hv1u1 hvu
    have hpos_z3 : 0 < ((H.neighborFinset u1 ∩ Rb).erase z1).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset H u1 z1).2 hz1u1.symm, hz1⟩),
        hN2'_to_Rb u1 hu1N2]; omega
    obtain ⟨z3, hz3e⟩ := Finset.card_pos.mp hpos_z3
    obtain ⟨hz31, hz3m⟩ := mem_erase.mp hz3e
    obtain ⟨hu1z3, hz3Rb⟩ := mem_inter.mp hz3m
    rw [mem_neighborFinset] at hu1z3
    have hz32 : z3 ≠ z2 := by
      intro heq; subst heq
      rcases hc4 z1 v1 z3 u1 hz1v1 hv1z2 hu1z3.symm hz1u1.symm with hzz | hvu
      · exact hz31 hzz.symm
      · exact hv1u1 hvu
    have hpos_v3 : 0 < ((H.neighborFinset z3 ∩ N2').erase u1).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset H z3 u1).2 hu1z3.symm, hu1N2⟩),
        h_all_eq2 z3 hz3Rb]; omega
    obtain ⟨v3, hv3e⟩ := Finset.card_pos.mp hpos_v3
    obtain ⟨hv3u1, hv3m⟩ := mem_erase.mp hv3e
    obtain ⟨hz3v3, hv3N2⟩ := mem_inter.mp hv3m
    rw [mem_neighborFinset] at hz3v3
    obtain ⟨wv3, hwv3N1, hwv3v3⟩ := hN2'_par v3 hv3N2
    have hwv3_ne_w2 : wv3 ≠ wu2 := by
      intro heq; subst heq
      rcases hc4 wv3 u1 z3 v3 hw2u1 hu1z3 hz3v3 hwv3v3.symm with hwz | huv
      · exact Finset.disjoint_left.mp hd13 hw2N1 (hwz ▸ hz3Rb)
      · exact hv3u1 huv.symm
    have hwv3_eq_w1 : wv3 = w1 := by
      by_contra hne
      have hv1v3 : v1 ≠ v3 := fun h => hne (hN2'_uniq v1 hv1N2 wv3 hwv3N1 w1 hw1N1 (h ▸ hwv3v3) hw1v1)
      exact no_c8_shared_mid hno8 hd01 hd02 hd03 hd12 hd13 hd23
        (mem_singleton_self y0) hw1N1 hwv3N1 (Ne.symm hne)
        hu1N2 hv1N2 hv3N2 hv1u1.symm hv3u1.symm hv1v3 hz1 hz3Rb hz31.symm
        (hy0_adj_N1' w1 hw1N1) hw1v1 hz1v1.symm hz1u1 hu1z3 hz3v3 hwv3v3.symm (hy0_adj_N1' wv3 hwv3N1).symm
    subst hwv3_eq_w1
    have hv3v1 : v3 ≠ v1 := by
      intro heq; subst heq
      rcases hc4 z1 v3 z3 u1 hz1v1 hz3v3.symm hu1z3.symm hz1u1.symm with hzz | hvu
      · exact hz31 hzz.symm
      · exact hv1u1 hvu
    have hv3u2 : v3 ≠ u2 := fun h => hw12 (hN2'_uniq v3 hv3N2 wv3 hw1N1 wu2 hwu2N1 hwv3v3 (h ▸ hwu2u2))
    exact no_c8_two_branches hno8 hd12 hd13 hd23 hw1N1 hwu2N1 hw12
      hv1N2 hv3N2 hu2N2 hu1N2 hv3v1.symm hu2u1 hu2v1.symm hv1u1 hv3u2 hv3u1 hz2Rb hz3Rb hz32.symm
      hw1v1 hv1z2 hz2u2 hwu2u2.symm hw2u1 hu1z3 hz3v3 hwv3v3.symm

private lemma root_order_and_diam4
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (r : W) :
    51 ≤ Fintype.card W ∧ ∃ z : W, ∀ p : H.Walk r z, 4 ≤ p.length := by
  let L0 : Finset W := {r}
  let L1 : Finset W := H.neighborFinset r
  let L2 : Finset W := L1.biUnion (fun a => (H.neighborFinset a).erase r)
  let B2 : Finset W := L0 ∪ L1 ∪ L2
  let L3 : Finset W := (Finset.univ \ B2).filter (fun x => (H.neighborFinset x ∩ L2).Nonempty)
  let L4 : Finset W := Finset.univ \ (B2 ∪ L3)
  have hL1_card : L1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 r]
  have hL1_adj : ∀ a ∈ L1, H.Adj r a := fun a ha => (mem_neighborFinset H r a).1 ha
  have hL2_pd : Set.PairwiseDisjoint (L1 : Set W) (fun a => (H.neighborFinset a).erase r) := by
    intro a1 ha1 a2 ha2 ha12
    have ha1' : a1 ∈ L1 := mem_coe.mp ha1
    have ha2' : a2 ∈ L1 := mem_coe.mp ha2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨hur, ha1u⟩ := mem_erase.mp hu1
    obtain ⟨_, ha2u⟩ := mem_erase.mp hu2
    rw [mem_neighborFinset] at ha1u ha2u
    rcases hc4 r a1 u a2 (hL1_adj a1 ha1') ha1u ha2u.symm (hL1_adj a2 ha2').symm with hru | haa
    · exact hur hru.symm
    · exact ha12 haa
  have hL2_card : L2.card = 12 := by
    rw [Finset.card_biUnion hL2_pd]
    have hterm : ∀ a ∈ L1, ((H.neighborFinset a).erase r).card = 3 := by
      intro a ha
      rw [card_erase_of_mem ((mem_neighborFinset H a r).2 (hL1_adj a ha).symm),
        card_neighborFinset_eq_degree, h4 a]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hL1_card]
  have h01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_singleton_left, mem_neighborFinset]; exact H.loopless.irrefl r
  have h02 : Disjoint L0 L2 := by
    rw [Finset.disjoint_singleton_left]; intro h
    obtain ⟨a, _, hm⟩ := mem_biUnion.mp h
    exact (mem_erase.mp hm).1 rfl
  have h12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    obtain ⟨a, ha1, hm⟩ := mem_biUnion.mp hu2
    exact htri r a u (hL1_adj a ha1) ((mem_neighborFinset H a u).1 (mem_erase.mp hm).2) (hL1_adj u hu1).symm
  have hB2_card : B2.card = 17 := by
    have c01 : (L0 ∪ L1).card = 5 := by rw [card_union_of_disjoint h01, card_singleton, hL1_card]
    rw [show B2 = (L0 ∪ L1) ∪ L2 from rfl,
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩), c01, hL2_card]
  have hB2_3 : Disjoint B2 L3 := by
    rw [Finset.disjoint_left]; intro x hxB hx3
    exact (mem_sdiff.mp (mem_filter.mp hx3).1).2 hxB
  have h03 : Disjoint L0 L3 := hB2_3.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)
  have h13 : Disjoint L1 L3 := hB2_3.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)
  have h23 : Disjoint L2 L3 := hB2_3.mono_left Finset.subset_union_right
  have hB23_4 : Disjoint (B2 ∪ L3) L4 := Finset.disjoint_sdiff
  have hB2_4 : Disjoint B2 L4 := hB23_4.mono_left Finset.subset_union_left
  have h04 : Disjoint L0 L4 := hB2_4.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)
  have h14 : Disjoint L1 L4 := hB2_4.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)
  have h24 : Disjoint L2 L4 := hB2_4.mono_left Finset.subset_union_right
  have h34 : Disjoint L3 L4 := hB23_4.mono_left Finset.subset_union_right
  have h_tot : 17 + L3.card + L4.card = Fintype.card W := by
    have hU : (B2 ∪ L3) ∪ L4 = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc : ((B2 ∪ L3) ∪ L4).card = Fintype.card W := by rw [hU, Finset.card_univ]
    rw [card_union_of_disjoint hB23_4, card_union_of_disjoint hB2_3, hB2_card] at hc
    exact hc
  have hL2_par : ∀ u ∈ L2, ∃ a ∈ L1, H.Adj a u := by
    intro u hu
    obtain ⟨a, ha1, hm⟩ := mem_biUnion.mp hu
    exact ⟨a, ha1, (mem_neighborFinset H a u).1 (mem_erase.mp hm).2⟩
  have hL2_uniq : ∀ u ∈ L2, ∀ a1 ∈ L1, ∀ a2 ∈ L1, H.Adj a1 u → H.Adj a2 u → a1 = a2 := by
    intro u hu a1 ha1 a2 ha2 h1 h2
    rcases hc4 r a1 u a2 (hL1_adj a1 ha1) h1 h2.symm (hL1_adj a2 ha2).symm with hru | haa
    · exact False.elim (Finset.disjoint_left.mp h02 (mem_singleton_self r) (hru ▸ hu))
    · exact haa
  have hL2_branch_card : ∀ a ∈ L1, (L2.filter (H.Adj a)).card = 3 := by
    intro a ha
    have heq : L2.filter (H.Adj a) = (H.neighborFinset a).erase r := by
      ext u
      simp only [mem_filter, mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨hu2, hau⟩
        exact ⟨fun h => Finset.disjoint_left.mp h02 (mem_singleton_self r) (h ▸ hu2), hau⟩
      · rintro ⟨hur, hau⟩
        exact ⟨mem_biUnion.mpr ⟨a, ha, mem_erase.mpr ⟨hur, (mem_neighborFinset H a u).2 hau⟩⟩, hau⟩
    rw [heq, card_erase_of_mem ((mem_neighborFinset H a r).2 (hL1_adj a ha).symm),
      card_neighborFinset_eq_degree, h4 a]
  have hL2_to_L3 : ∀ u ∈ L2, (H.neighborFinset u ∩ L3).card = 3 := by
    intro u hu
    obtain ⟨a, ha1, hau⟩ := hL2_par u hu
    have heq : H.neighborFinset u ∩ L3 = (H.neighborFinset u).erase a := by
      ext v
      simp only [mem_inter, mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨huv, hv3⟩
        exact ⟨fun h => Finset.disjoint_left.mp h13 ha1 (h ▸ hv3), huv⟩
      · rintro ⟨hva, huv⟩
        refine ⟨huv, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, ?_⟩,
          ⟨u, mem_inter.mpr ⟨(mem_neighborFinset H v u).2 huv.symm, hu⟩⟩⟩⟩
        intro hvB2
        simp only [B2, mem_union] at hvB2
        rcases hvB2 with (hv0 | hv1) | hv2
        · rw [mem_singleton.mp hv0] at huv
          exact htri r a u (hL1_adj a ha1) hau huv
        · exact hva (hL2_uniq u hu v hv1 a ha1 huv.symm hau)
        · obtain ⟨b, hb1, hbv⟩ := hL2_par v hv2
          by_cases hab : a = b
          · subst hab; exact htri a u v hau huv hbv.symm
          · have hnd5 : [a, u, v, b, r].Nodup := by
              have d01 : ∀ p ∈ L0, ∀ q ∈ L1, p ≠ q := fun p hp q hq h =>
                Finset.disjoint_left.mp h01 hp (h ▸ hq)
              have d02 : ∀ p ∈ L0, ∀ q ∈ L2, p ≠ q := fun p hp q hq h =>
                Finset.disjoint_left.mp h02 hp (h ▸ hq)
              have d12 : ∀ p ∈ L1, ∀ q ∈ L2, p ≠ q := fun p hp q hq h =>
                Finset.disjoint_left.mp h12 hp (h ▸ hq)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
                not_or, not_false_eq_true, and_true, or_false]
              exact ⟨⟨d12 a ha1 u hu, d12 a ha1 v hv2, hab, (d01 r (mem_singleton_self r) a ha1).symm⟩,
                ⟨H.ne_of_adj huv, (d12 b hb1 u hu).symm, (d02 r (mem_singleton_self r) u hu).symm⟩,
                ⟨(d12 b hb1 v hv2).symm, (d02 r (mem_singleton_self r) v hv2).symm⟩,
                (d01 r (mem_singleton_self r) b hb1).symm⟩
            exact hno5 (cycle5 hnd5 (hL1_adj a ha1) hau huv hbv.symm (hL1_adj b hb1).symm)
    rw [heq, card_erase_of_mem ((mem_neighborFinset H u a).2 hau.symm),
      card_neighborFinset_eq_degree, h4 u]
  have h_sum_d2 : ∑ x ∈ L3, (H.neighborFinset x ∩ L2).card = 36 := by
    rw [double_count_adj H L3 L2, Finset.sum_congr rfl hL2_to_L3, Finset.sum_const, smul_eq_mul, hL2_card]
  have h_L3_sub : ∀ x ∈ L3, H.neighborFinset x ⊆ L2 ∪ L3 ∪ L4 := by
    intro x hx y hy
    have hxy : H.Adj x y := (mem_neighborFinset H x y).1 hy
    have hxnotB : x ∉ B2 := (mem_sdiff.mp (mem_filter.mp hx).1).2
    by_cases hy2 : y ∈ L2
    · exact mem_union_left _ (mem_union_left _ hy2)
    · by_cases hy3 : y ∈ L3
      · exact mem_union_left _ (mem_union_right _ hy3)
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_univ y, ?_⟩)
        intro hyB3
        rcases mem_union.mp hyB3 with hyB | hy3'
        · simp only [B2, mem_union] at hyB
          rcases hyB with (hy0 | hy1) | hy2'
          · rw [mem_singleton.mp hy0] at hxy
            exact hxnotB (mem_union_left _ (mem_union_right _ ((mem_neighborFinset H r x).2 hxy.symm)))
          · have hxr : x ≠ r := fun h => hxnotB (mem_union_left _ (mem_union_left _ (mem_singleton.mpr h)))
            exact hxnotB (mem_union_right _ (mem_biUnion.mpr ⟨y, hy1,
              mem_erase.mpr ⟨hxr, (mem_neighborFinset H y x).2 hxy.symm⟩⟩))
          · exact hy2 hy2'
        · exact hy3 hy3'
  have h_d2_ge1 : ∀ x ∈ L3, 1 ≤ (H.neighborFinset x ∩ L2).card := fun x hx =>
    Finset.card_pos.mpr (mem_filter.mp hx).2
  have h_d2_le4 : ∀ x ∈ L3, (H.neighborFinset x ∩ L2).card ≤ 4 := by
    intro x _
    calc (H.neighborFinset x ∩ L2).card ≤ (H.neighborFinset x).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = 4 := by rw [card_neighborFinset_eq_degree, h4 x]
  have h034 : Disjoint L0 (L3 ∪ L4) := Finset.disjoint_union_right.mpr ⟨h03, h04⟩
  have h134 : Disjoint L1 (L3 ∪ L4) := Finset.disjoint_union_right.mpr ⟨h13, h14⟩
  have h234 : Disjoint L2 (L3 ∪ L4) := Finset.disjoint_union_right.mpr ⟨h23, h24⟩
  have h_same_branch : ∀ z ∈ L3 ∪ L4, ∀ y1 ∈ L3, ∀ y2 ∈ L3, y1 ≠ y2 → H.Adj y1 z → H.Adj z y2 →
      ∀ a1 ∈ L1, ∀ a2 ∈ L1, ∀ u1 ∈ L2, ∀ u2 ∈ L2,
        H.Adj a1 u1 → H.Adj y1 u1 → H.Adj a2 u2 → H.Adj y2 u2 → a1 = a2 := by
    intro z hz y1 hy1 y2 hy2 hy12 hy1z hzy2 a1 ha1 a2 ha2 u1 hu1 u2 hu2 ha1u1 hy1u1 ha2u2 hy2u2
    by_contra ha12
    have hu12 : u1 ≠ u2 := fun h => ha12 (hL2_uniq u1 hu1 a1 ha1 a2 ha2 ha1u1 (h ▸ ha2u2))
    exact no_c8_same_branch hno8 h01 h02 h034 h12 h134 h234 (mem_singleton_self r)
      ha1 ha2 ha12 hu1 hu2 hu12 (mem_union_left _ hy1) (mem_union_left _ hy2) hz hy12
      (hL1_adj a1 ha1) ha1u1 hy1u1.symm hy1z hzy2 hy2u2 ha2u2.symm (hL1_adj a2 ha2).symm
  have h_sep : ∀ x ∈ L3, 2 ≤ (H.neighborFinset x ∩ L2).card →
      ∀ z ∈ L3 ∪ L4, H.Adj x z → ∀ y ∈ L3, H.Adj z y → y = x := by
    intro x hx hd2 z hz hxz y hy hzy
    by_contra hyx
    obtain ⟨u1, hu1m, u2, hu2m, hu12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset x ∩ L2).card)
    obtain ⟨hxu1, hu1_2⟩ := mem_inter.mp hu1m
    obtain ⟨hxu2, hu2_2⟩ := mem_inter.mp hu2m
    rw [mem_neighborFinset] at hxu1 hxu2
    obtain ⟨a1, ha1, ha1u1⟩ := hL2_par u1 hu1_2
    obtain ⟨a2, ha2, ha2u2⟩ := hL2_par u2 hu2_2
    have ha12 : a1 ≠ a2 := by
      intro heq; subst heq
      rcases hc4 a1 u1 x u2 ha1u1 hxu1.symm hxu2 ha2u2.symm with hax | huu
      · exact Finset.disjoint_left.mp h13 ha1 (hax ▸ hx)
      · exact hu12 huu
    obtain ⟨v, hvm⟩ := Finset.card_pos.mp (by have := h_d2_ge1 y hy; omega : 0 < (H.neighborFinset y ∩ L2).card)
    obtain ⟨hyv, hv2⟩ := mem_inter.mp hvm
    rw [mem_neighborFinset] at hyv
    obtain ⟨c, hc1, hcv⟩ := hL2_par v hv2
    have h1 : a1 = c := h_same_branch z hz x hx y hy (Ne.symm hyx) hxz hzy
      a1 ha1 c hc1 u1 hu1_2 v hv2 ha1u1 hxu1 hcv hyv
    have h2 : a2 = c := h_same_branch z hz x hx y hy (Ne.symm hyx) hxz hzy
      a2 ha2 c hc1 u2 hu2_2 v hv2 ha2u2 hxu2 hcv hyv
    exact ha12 (h1.trans h2.symm)
  have h_main : 51 ≤ Fintype.card W ∧ L4.Nonempty := by
    by_cases hex4 : ∃ x0 ∈ L3, (H.neighborFinset x0 ∩ L2).card = 4
    · obtain ⟨x0, hx0, hd0⟩ := hex4
      have h_other_d1 : ∀ y ∈ L3, y ≠ x0 → (H.neighborFinset y ∩ L2).card = 1 := by
        intro y hy hyx0
        have hge1 := h_d2_ge1 y hy
        by_contra hne1
        exact no_two_high_deg_layers hc4 hno8 h01 h02 h03 h12 h13 h23
          (mem_singleton_self r) (by omega : 3 ≤ L1.card) hL1_adj hL2_par hL2_uniq
          hx0 hy hyx0.symm (by omega)
      exact bfs_caseA h4 htri hc4 hno5 h12 h13 h23 h24 h34 hL1_card hL2_par hL2_uniq
        hL2_branch_card hL2_to_L3 h_sum_d2 h_tot h_L3_sub h_same_branch hx0 hd0 h_other_d1
    · have h_d2_le3 : ∀ x ∈ L3, (H.neighborFinset x ∩ L2).card ≤ 3 := by
        intro x hx
        have hle4 := h_d2_le4 x hx
        have hne4 : (H.neighborFinset x ∩ L2).card ≠ 4 := fun h => hex4 ⟨x, hx, h⟩
        omega
      have h_a3_le1 : (L3.filter (fun x => (H.neighborFinset x ∩ L2).card = 3)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x1 hx1 x2 hx2
        by_contra hx12
        obtain ⟨hx1_3, hd1⟩ := mem_filter.mp hx1
        obtain ⟨hx2_3, hd2⟩ := mem_filter.mp hx2
        exact no_two_high_deg_layers hc4 hno8 h01 h02 h03 h12 h13 h23
          (mem_singleton_self r) (by omega : 3 ≤ L1.card) hL1_adj hL2_par hL2_uniq
          hx1_3 hx2_3 hx12 (by omega)
      have hBC := bfs_caseBC h4 h23 h24 h34 h_d2_ge1 h_d2_le3 h_sum_d2 h_tot h_L3_sub h_sep h_a3_le1
      refine ⟨hBC.1, ?_⟩
      by_cases hge_ne : (L3.filter (fun x => 2 ≤ (H.neighborFinset x ∩ L2).card)).Nonempty
      · exact hBC.2 hge_ne
      · by_contra hL4_not
        have hL4_emp : L4 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL4_not
        have h_all_d1 : ∀ x ∈ L3, (H.neighborFinset x ∩ L2).card = 1 := by
          intro x hx
          have hge1 := h_d2_ge1 x hx
          by_contra hne1
          exact hge_ne ⟨x, mem_filter.mpr ⟨hx, by omega⟩⟩
        exact bfs_no_all_d1_empty_L4 h4 htri hc4 hno5 hno8 h12 h13 h23 h24 h34
          hL1_card hL2_par hL2_uniq hL2_branch_card hL2_to_L3 h_L3_sub h_same_branch h_all_d1 hL4_emp
  refine ⟨h_main.1, ?_⟩
  obtain ⟨z, hz4⟩ := h_main.2
  refine ⟨z, ?_⟩
  have hz_not_B3 : z ∉ B2 ∪ L3 := (mem_sdiff.mp hz4).2
  have hz_not_B2 : z ∉ B2 := fun h => hz_not_B3 (mem_union_left _ h)
  have hz_not_L3 : z ∉ L3 := fun h => hz_not_B3 (mem_union_right _ h)
  have hz_not_L0 : z ∉ L0 := fun h => hz_not_B2 (mem_union_left _ (mem_union_left _ h))
  have hz_not_L1 : z ∉ L1 := fun h => hz_not_B2 (mem_union_left _ (mem_union_right _ h))
  have hz_not_L2 : z ∉ L2 := fun h => hz_not_B2 (mem_union_right _ h)
  intro p
  match p with
  | .nil => exfalso; exact hz_not_L0 (mem_singleton_self r)
  | .cons h1 .nil => exfalso; exact hz_not_L1 ((mem_neighborFinset H r z).2 h1)
  | .cons (v := a) h1 (.cons h2 .nil) =>
      exfalso
      by_cases hzr : z = r
      · exact hz_not_L0 (mem_singleton.mpr hzr)
      · exact hz_not_L2 (mem_biUnion.mpr ⟨a, (mem_neighborFinset H r a).2 h1,
          mem_erase.mpr ⟨hzr, (mem_neighborFinset H a z).2 h2⟩⟩)
  | .cons (v := a) h1 (.cons (v := u) h2 (.cons h3 .nil)) =>
      exfalso
      by_cases hur : u = r
      · rw [hur] at h3; exact hz_not_L1 ((mem_neighborFinset H r z).2 h3)
      · have hu2 : u ∈ L2 := mem_biUnion.mpr ⟨a, (mem_neighborFinset H r a).2 h1,
          mem_erase.mpr ⟨hur, (mem_neighborFinset H a u).2 h2⟩⟩
        exact hz_not_L3 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, hz_not_B2⟩,
          ⟨u, mem_inter.mpr ⟨(mem_neighborFinset H z u).2 h3.symm, hu2⟩⟩⟩)
  | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
      simp only [Walk.length_cons]
      omega

theorem fifty_one_and_diam4_of_girth6_no_c8
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    [Nonempty W]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) :
    51 ≤ Fintype.card W ∧ (∀ r : W, ∃ z : W, ∀ p : H.Walk r z, 4 ≤ p.length) := by
  refine ⟨?_, fun r => (root_order_and_diam4 H h4 htri hc4 hno5 hno8 r).2⟩
  obtain ⟨r0⟩ := ‹Nonempty W›
  exact (root_order_and_diam4 H h4 htri hc4 hno5 hno8 r0).1

end W2Girth6Order51
-- ===== End Girth6Order51.lean =====

-- ===== Begin Girth5C5Bound.lean =====
namespace W2Girth5C5Bound

open SimpleGraph Finset

private lemma cycle8 {W : Type*} {H : SimpleGraph W}
    {v0 v1 v2 v3 v4 v5 v6 v7 : W}
    (hnd : [v1, v2, v3, v4, v5, v6, v7, v0].Nodup)
    (e0 : H.Adj v0 v1) (e1 : H.Adj v1 v2) (e2 : H.Adj v2 v3) (e3 : H.Adj v3 v4)
    (e4 : H.Adj v4 v5) (e5 : H.Adj v5 v6) (e6 : H.Adj v6 v7) (e7 : H.Adj v7 v0) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3
    (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma nodup8 {W : Type*} {a b c d e f g h : W}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g) (hah : a ≠ h)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g) (hbh : b ≠ h)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hde : d ≠ e) (hdf : d ≠ f) (hdg : d ≠ g) (hdh : d ≠ h)
    (hef : e ≠ f) (heg : e ≠ g) (heh : e ≠ h)
    (hfg : f ≠ g) (hfh : f ≠ h)
    (hgh : g ≠ h) :
    [a, b, c, d, e, f, g, h].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hab, hac, had, hae, haf, hag, hah⟩,
    ⟨hbc, hbd, hbe, hbf, hbg, hbh⟩,
    ⟨hcd, hce, hcf, hcg, hch⟩,
    ⟨hde, hdf, hdg, hdh⟩,
    ⟨hef, heg, heh⟩,
    ⟨hfg, hfh⟩,
    hgh⟩

private lemma fin5_adj_cases (i j : Fin 5) :
    j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fin5_diag_avoid_p2 (p i j : Fin 5)
    (hd : j = i + 2 ∨ j = i + 3) (hi : i ≠ p + 2) (hj : j ≠ p + 2) :
    (i = p + 1 ∧ j = p + 3) ∨ (i = p + 3 ∧ j = p + 1) ∨
    (i = p + 4 ∧ j = p + 1) ∨ (i = p + 1 ∧ j = p + 4) ∨
    (i = p ∧ j = p + 3) ∨ (i = p + 3 ∧ j = p) := by
  revert hd hi hj; fin_cases p <;> fin_cases i <;> fin_cases j <;> decide

private lemma fin5_diag_avoid_p (p i j : Fin 5)
    (hd : j = i + 2 ∨ j = i + 3) (hi : i ≠ p) (hj : j ≠ p) :
    (i = p + 1 ∧ j = p + 3) ∨ (i = p + 3 ∧ j = p + 1) ∨
    (i = p + 4 ∧ j = p + 1) ∨ (i = p + 1 ∧ j = p + 4) ∨
    (i = p + 2 ∧ j = p + 4) ∨ (i = p + 4 ∧ j = p + 2) := by
  revert hd hi hj; fin_cases p <;> fin_cases i <;> fin_cases j <;> decide

private lemma fin5_pair_eq_iff (t1 t2 : Fin 5)
    (h : ({t1, t1 + 2} : Finset (Fin 5)) = {t2, t2 + 2}) : t1 = t2 := by
  have h1 : t1 ∈ ({t2, t2 + 2} : Finset (Fin 5)) := h ▸ by simp
  have h2 : t1 + 2 ∈ ({t2, t2 + 2} : Finset (Fin 5)) := h ▸ by simp
  revert h1 h2; fin_cases t1 <;> fin_cases t2 <;> decide

private lemma fin5_not_dist2_pair (t j : Fin 5)
    (h1 : j ≠ t + 2 ∧ j ≠ t + 3)
    (h2 : j ≠ t + 2 + 2 ∧ j ≠ t + 2 + 3) : j = t + 1 := by
  revert h1 h2; fin_cases t <;> fin_cases j <;> decide

private lemma fin5_pair_has_dist2 (t1 t2 : Fin 5) :
    ∃ i ∈ ({t1, t1 + 2} : Finset (Fin 5)), ∃ j ∈ ({t2, t2 + 2} : Finset (Fin 5)),
      j = i + 2 ∨ j = i + 3 := by
  fin_cases t1 <;> fin_cases t2 <;> decide

private lemma fin5_sum5 (f : Fin 5 → ℕ) (p : Fin 5) :
    ∑ t : Fin 5, f t = f p + f (p + 1) + f (p + 2) + f (p + 3) + f (p + 4) := by
  fin_cases p <;> simp [Fin.sum_univ_five] <;> omega

private lemma fin5_cycle_adj {W : Type*} {H : SimpleGraph W}
    (hc5 : cycleGraph 5 ⊑ H) :
    ∃ c : Fin 5 → W, Function.Injective c ∧ ∀ i : Fin 5, H.Adj (c i) (c (i + 1)) := by
  obtain ⟨f⟩ := hc5
  refine ⟨fun i => f i, f.injective, fun i => ?_⟩
  apply f.toHom.map_adj
  rw [cycleGraph_adj']
  right
  fin_cases i <;> decide

private lemma fin5_no_chord {W : Type*} {H : SimpleGraph W}
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    {c : Fin 5 → W} (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    {i j : Fin 5} (hadj : H.Adj (c i) (c j)) :
    j = i + 1 ∨ j = i + 4 := by
  rcases fin5_adj_cases i j with h | h | h | h | h
  · rw [h] at hadj; exact absurd hadj (H.loopless.irrefl _)
  · left; exact h
  · exfalso
    rw [h] at hadj
    have h2 : H.Adj (c (i + 1)) (c (i + 2)) := by
      have e : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      simpa [e] using hc_adj (i + 1)
    exact htri (c i) (c (i + 1)) (c (i + 2)) (hc_adj i) h2 hadj.symm
  · exfalso
    rw [h] at hadj
    have h1 : H.Adj (c (i + 3)) (c (i + 4)) := by
      have e : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      simpa [e] using hc_adj (i + 3)
    have h2 : H.Adj (c (i + 4)) (c i) := by
      have e : i + 4 + 1 = i := by fin_cases i <;> decide
      simpa [e] using hc_adj (i + 4)
    exact htri (c (i + 3)) (c (i + 4)) (c i) h1 h2 hadj
  · right; exact h

private lemma fin5_card_two_other {W : Type*} [DecidableEq W]
    {S : Finset W} (hS : S.card = 2) {a : W} (ha : a ∈ S) :
    ∃ b ∈ S, b ≠ a ∧ S = {a, b} := by
  have h1 : (S.erase a).card = 1 := by rw [card_erase_of_mem ha, hS]
  obtain ⟨b, hb⟩ := card_eq_one.mp h1
  have hbmem : b ∈ S.erase a := by rw [hb]; exact mem_singleton_self b
  refine ⟨b, mem_of_mem_erase hbmem, (mem_erase.mp hbmem).1, ?_⟩
  ext x
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · left; exact hxa
    · right
      have : x ∈ S.erase a := mem_erase.mpr ⟨hxa, hx⟩
      rw [hb] at this
      exact mem_singleton.mp this
  · rintro (rfl | rfl)
    · exact ha
    · exact mem_of_mem_erase hbmem

private lemma fin5_indep_card_le_two (S : Finset (Fin 5))
    (hind : ∀ i ∈ S, i + 1 ∉ S) : S.card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
  have hcard1 : 2 ≤ (S.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp (by omega : 1 < (S.erase a).card)
  have hba : b ≠ a := (mem_erase.mp hb).1
  have hca : c ≠ a := (mem_erase.mp hc).1
  have hbS : b ∈ S := mem_of_mem_erase hb
  have hcS : c ∈ S := mem_of_mem_erase hc
  have ha1 := hind a ha
  have hb1 := hind b hbS
  have hc1 := hind c hcS
  have hne : ∀ x y : Fin 5, x ∈ S → y ∉ S → x ≠ y := fun x y hx hy hxy => hy (hxy ▸ hx)
  have h1 := hne b (a + 1) hbS ha1
  have h2 := hne c (a + 1) hcS ha1
  have h3 := hne a (b + 1) ha hb1
  have h4 := hne c (b + 1) hcS hb1
  have h5 := hne a (c + 1) ha hc1
  have h6 := hne b (c + 1) hbS hc1
  have hfin : ∀ x y z : Fin 5, y ≠ x → z ≠ x → y ≠ z →
      y ≠ x + 1 → z ≠ x + 1 → x ≠ y + 1 → z ≠ y + 1 → x ≠ z + 1 → y ≠ z + 1 → False := by
    decide
  exact hfin a b c hba hca hbc h1 h2 h3 h4 h5 h6

private lemma fin5_indep_pair {S : Finset (Fin 5)}
    (hind : ∀ i ∈ S, i + 1 ∉ S) (h2 : S.card = 2) :
    ∃ t : Fin 5, S = {t, t + 2} := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨b', _, _, heq⟩ := fin5_card_two_other h2 ha
  have hbb' : b = b' := by
    have : b ∈ ({a, b'} : Finset (Fin 5)) := heq ▸ hb
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left hab.symm
  have hS : S = {a, b} := hbb' ▸ heq
  have ha1 := hind a ha
  have hb1 := hind b hb
  rcases fin5_adj_cases a b with h | h | h | h | h
  · exact absurd h.symm hab
  · rw [h] at hb; exact absurd hb ha1
  · rw [h] at hS; exact ⟨a, hS⟩
  · refine ⟨a + 3, ?_⟩
    rw [h] at hS; rw [hS]
    have e : a + 3 + 2 = a := by fin_cases a <;> decide
    rw [e, pair_comm]
  · exfalso
    rw [h] at hb1
    have e : a + 4 + 1 = a := by fin_cases a <;> decide
    rw [e] at hb1
    exact hb1 ha

private lemma double_count_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (A B : Finset W) :
    ∑ a ∈ A, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, (H.neighborFinset b ∩ A).card := by
  have hA : ∀ a ∈ A, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, if H.Adj a b then 1 else 0 := by
    intro a _
    rw [← card_filter]; congr 1; ext b; simp [mem_neighborFinset, and_comm]
  have hB : ∀ b ∈ B, (H.neighborFinset b ∩ A).card = ∑ a ∈ A, if H.Adj a b then 1 else 0 := by
    intro b _
    rw [← card_filter]; congr 1; ext a; simp [mem_neighborFinset, H.adj_comm, and_comm]
  rw [sum_congr rfl hA, sum_congr rfl hB, sum_comm]

private lemma card_sdiff_eq_of_inter {W : Type*} [DecidableEq W] (A B : Finset W) :
    (A \ B).card + (A ∩ B).card = A.card := by
  rw [add_comm, card_inter_add_card_sdiff]

-- =========================================================================
-- Modular C8 obstruction lemmas (each tiny, zero local bloat!)
-- =========================================================================

private lemma c8_L1_deg2 {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i : Fin 5) {v w2 w3 : W}
    (hv : v ∈ N1 i) (hw2 : w2 ∈ N1 (i + 2)) (hw3 : w3 ∈ N1 (i + 3))
    (e2 : H.Adj v w2) (e3 : H.Adj v w3) : False := by
  have hne_c : ∀ a b : Fin 5, a ≠ b → c a ≠ c b := fun a b hab h => hab (hc_inj h)
  have h12 : H.Adj (c (i + 1)) (c (i + 2)) := by
    have e : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 1)
  have h34 : H.Adj (c (i + 3)) (c (i + 4)) := by
    have e : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 3)
  have h40 : H.Adj (c (i + 4)) (c i) := by
    have e : i + 4 + 1 = i := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 4)
  refine hno8 (cycle8 (v0 := c (i + 3)) (v1 := w3) (v2 := v) (v3 := w2)
    (v4 := c (i + 2)) (v5 := c (i + 1)) (v6 := c i) (v7 := c (i + 4)) ?_
    (hN1_adj _ _ hw3) e3.symm e2 (hN1_adj _ _ hw2).symm h12.symm (hc_adj i).symm h40.symm h34.symm)
  refine nodup8
    (hN1_disj _ _ (by fin_cases i <;> decide) _ hw3 _ hv)
    (hN1_disj _ _ (by fin_cases i <;> decide) _ hw3 _ hw2)
    (hN1_notC _ _ hw3 _) (hN1_notC _ _ hw3 _) (hN1_notC _ _ hw3 _) (hN1_notC _ _ hw3 _) (hN1_notC _ _ hw3 _)
    (hN1_disj _ _ (by fin_cases i <;> decide) _ hv _ hw2)
    (hN1_notC _ _ hv _) (hN1_notC _ _ hv _) (hN1_notC _ _ hv _) (hN1_notC _ _ hv _) (hN1_notC _ _ hv _)
    (hN1_notC _ _ hw2 _) (hN1_notC _ _ hw2 _) (hN1_notC _ _ hw2 _) (hN1_notC _ _ hw2 _) (hN1_notC _ _ hw2 _)
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide))

private lemma c8_L1_cross {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (a : Fin 5) {u0 v2 u1 v3 : W}
    (hu0 : u0 ∈ N1 a) (hv2 : v2 ∈ N1 (a + 2)) (hu1 : u1 ∈ N1 (a + 1)) (hv3 : v3 ∈ N1 (a + 3))
    (e1 : H.Adj u0 v2) (e2 : H.Adj u1 v3) : False := by
  have hne_c : ∀ p q : Fin 5, p ≠ q → c p ≠ c q := fun p q hpq h => hpq (hc_inj h)
  have h23 : H.Adj (c (a + 2)) (c (a + 3)) := by
    have e : a + 2 + 1 = a + 3 := by fin_cases a <;> decide
    simpa [e] using hc_adj (a + 2)
  refine hno8 (cycle8 (v0 := c a) (v1 := u0) (v2 := v2) (v3 := c (a + 2))
    (v4 := c (a + 3)) (v5 := v3) (v6 := u1) (v7 := c (a + 1)) ?_
    (hN1_adj _ _ hu0) e1 (hN1_adj _ _ hv2).symm h23 (hN1_adj _ _ hv3) e2.symm (hN1_adj _ _ hu1).symm (hc_adj a).symm)
  refine nodup8
    (hN1_disj _ _ (by fin_cases a <;> decide) _ hu0 _ hv2)
    (hN1_notC _ _ hu0 _) (hN1_notC _ _ hu0 _)
    (hN1_disj _ _ (by fin_cases a <;> decide) _ hu0 _ hv3)
    (hN1_disj _ _ (by fin_cases a <;> decide) _ hu0 _ hu1)
    (hN1_notC _ _ hu0 _) (hN1_notC _ _ hu0 _)
    (hN1_notC _ _ hv2 _) (hN1_notC _ _ hv2 _)
    (hN1_disj _ _ (by fin_cases a <;> decide) _ hv2 _ hv3)
    (hN1_disj _ _ (by fin_cases a <;> decide) _ hv2 _ hu1)
    (hN1_notC _ _ hv2 _) (hN1_notC _ _ hv2 _)
    (hne_c _ _ (by fin_cases a <;> decide))
    (hN1_notC _ _ hv3 _).symm (hN1_notC _ _ hu1 _).symm
    (hne_c _ _ (by fin_cases a <;> decide)) (hne_c _ _ (by fin_cases a <;> decide))
    (hN1_notC _ _ hv3 _).symm (hN1_notC _ _ hu1 _).symm
    (hne_c _ _ (by fin_cases a <;> decide)) (hne_c _ _ (by fin_cases a <;> decide))
    (hN1_disj _ _ (by fin_cases a <;> decide) _ hv3 _ hu1)
    (hN1_notC _ _ hv3 _) (hN1_notC _ _ hv3 _)
    (hN1_notC _ _ hu1 _) (hN1_notC _ _ hu1 _)
    (hne_c _ _ (by fin_cases a <;> decide))

private lemma c8_L2_adj_type {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i : Fin 5) {x u v : W}
    (hxC : ∀ j, x ≠ c j) (hxL1 : ∀ j a, a ∈ N1 j → x ≠ a)
    (hu : u ∈ N1 i) (hv : v ∈ N1 (i + 1)) (hxu : H.Adj x u) (hxv : H.Adj x v) : False := by
  have hne_c : ∀ p q : Fin 5, p ≠ q → c p ≠ c q := fun p q hpq h => hpq (hc_inj h)
  have h12 : H.Adj (c (i + 1)) (c (i + 2)) := by
    have e : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 1)
  have h23 : H.Adj (c (i + 2)) (c (i + 3)) := by
    have e : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 2)
  have h34 : H.Adj (c (i + 3)) (c (i + 4)) := by
    have e : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 3)
  have h40 : H.Adj (c (i + 4)) (c i) := by
    have e : i + 4 + 1 = i := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 4)
  refine hno8 (cycle8 (v0 := c i) (v1 := u) (v2 := x) (v3 := v)
    (v4 := c (i + 1)) (v5 := c (i + 2)) (v6 := c (i + 3)) (v7 := c (i + 4)) ?_
    (hN1_adj _ _ hu) hxu.symm hxv (hN1_adj _ _ hv).symm h12 h23 h34 h40)
  refine nodup8
    (hxL1 _ _ hu).symm (hN1_disj _ _ (by fin_cases i <;> decide) _ hu _ hv)
    (hN1_notC _ _ hu _) (hN1_notC _ _ hu _) (hN1_notC _ _ hu _) (hN1_notC _ _ hu _) (hN1_notC _ _ hu _)
    (hxL1 _ _ hv) (hxC _) (hxC _) (hxC _) (hxC _) (hxC _)
    (hN1_notC _ _ hv _) (hN1_notC _ _ hv _) (hN1_notC _ _ hv _) (hN1_notC _ _ hv _) (hN1_notC _ _ hv _)
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide))

private lemma c8_RuleA {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i : Fin 5) {x y u v : W}
    (hxC : ∀ j, x ≠ c j) (hxL1 : ∀ j a, a ∈ N1 j → x ≠ a)
    (hyC : ∀ j, y ≠ c j) (hyL1 : ∀ j a, a ∈ N1 j → y ≠ a)
    (hu : u ∈ N1 i) (hv : v ∈ N1 (i + 2)) (hxu : H.Adj x u) (hxy : H.Adj x y) (hyv : H.Adj y v) : False := by
  have hne_c : ∀ p q : Fin 5, p ≠ q → c p ≠ c q := fun p q hpq h => hpq (hc_inj h)
  have h23 : H.Adj (c (i + 2)) (c (i + 3)) := by
    have e : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 2)
  have h34 : H.Adj (c (i + 3)) (c (i + 4)) := by
    have e : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 3)
  have h40 : H.Adj (c (i + 4)) (c i) := by
    have e : i + 4 + 1 = i := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 4)
  refine hno8 (cycle8 (v0 := c i) (v1 := u) (v2 := x) (v3 := y)
    (v4 := v) (v5 := c (i + 2)) (v6 := c (i + 3)) (v7 := c (i + 4)) ?_
    (hN1_adj _ _ hu) hxu.symm hxy hyv (hN1_adj _ _ hv).symm h23 h34 h40)
  refine nodup8
    (hxL1 _ _ hu).symm (hyL1 _ _ hu).symm (hN1_disj _ _ (by fin_cases i <;> decide) _ hu _ hv)
    (hN1_notC _ _ hu _) (hN1_notC _ _ hu _) (hN1_notC _ _ hu _) (hN1_notC _ _ hu _)
    (H.ne_of_adj hxy) (hxL1 _ _ hv) (hxC _) (hxC _) (hxC _) (hxC _)
    (hyL1 _ _ hv) (hyC _) (hyC _) (hyC _) (hyC _)
    (hN1_notC _ _ hv _) (hN1_notC _ _ hv _) (hN1_notC _ _ hv _) (hN1_notC _ _ hv _)
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide))

private lemma c8_RuleC {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i : Fin 5) {z x y u v : W}
    (hzC : ∀ j, z ≠ c j) (hzL1 : ∀ j a, a ∈ N1 j → z ≠ a)
    (hxC : ∀ j, x ≠ c j) (hxL1 : ∀ j a, a ∈ N1 j → x ≠ a)
    (hyC : ∀ j, y ≠ c j) (hyL1 : ∀ j a, a ∈ N1 j → y ≠ a)
    (hxy : x ≠ y) (hu : u ∈ N1 i) (hv : v ∈ N1 (i + 2))
    (hxu : H.Adj x u) (hzx : H.Adj z x) (hzy : H.Adj z y) (hyv : H.Adj y v) : False := by
  have hne_c : ∀ p q : Fin 5, p ≠ q → c p ≠ c q := fun p q hpq h => hpq (hc_inj h)
  have h12 : H.Adj (c (i + 1)) (c (i + 2)) := by
    have e : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    simpa [e] using hc_adj (i + 1)
  refine hno8 (cycle8 (v0 := c i) (v1 := u) (v2 := x) (v3 := z)
    (v4 := y) (v5 := v) (v6 := c (i + 2)) (v7 := c (i + 1)) ?_
    (hN1_adj _ _ hu) hxu.symm hzx.symm hzy hyv (hN1_adj _ _ hv).symm h12.symm (hc_adj i).symm)
  refine nodup8
    (hxL1 _ _ hu).symm (hzL1 _ _ hu).symm (hyL1 _ _ hu).symm
    (hN1_disj _ _ (by fin_cases i <;> decide) _ hu _ hv)
    (hN1_notC _ _ hu _) (hN1_notC _ _ hu _) (hN1_notC _ _ hu _)
    (H.ne_of_adj hzx).symm hxy (hxL1 _ _ hv) (hxC _) (hxC _) (hxC _)
    (H.ne_of_adj hzy) (hzL1 _ _ hv) (hzC _) (hzC _) (hzC _)
    (hyL1 _ _ hv) (hyC _) (hyC _) (hyC _)
    (hN1_notC _ _ hv _) (hN1_notC _ _ hv _) (hN1_notC _ _ hv _)
    (hne_c _ _ (by fin_cases i <;> decide)) (hne_c _ _ (by fin_cases i <;> decide))
    (hne_c _ _ (by fin_cases i <;> decide))

private lemma c8_P2_match {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c)
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (t : Fin 5) {x1 x2 u1 v1 u2 v2 : W}
    (hx1C : ∀ j, x1 ≠ c j) (hx1L1 : ∀ j a, a ∈ N1 j → x1 ≠ a)
    (hx2C : ∀ j, x2 ≠ c j) (hx2L1 : ∀ j a, a ∈ N1 j → x2 ≠ a)
    (hne12 : x1 ≠ x2) (hu12 : u1 ≠ u2) (hv12 : v1 ≠ v2)
    (hu1 : u1 ∈ N1 t) (hv1 : v1 ∈ N1 (t + 2)) (hu2 : u2 ∈ N1 t) (hv2 : v2 ∈ N1 (t + 2))
    (e1a : H.Adj x1 u1) (e1b : H.Adj x1 v1) (e2a : H.Adj x2 u2) (e2b : H.Adj x2 v2) : False := by
  have hne_c : ∀ p q : Fin 5, p ≠ q → c p ≠ c q := fun p q hpq h => hpq (hc_inj h)
  refine hno8 (cycle8 (v0 := c t) (v1 := u1) (v2 := x1) (v3 := v1)
    (v4 := c (t + 2)) (v5 := v2) (v6 := x2) (v7 := u2) ?_
    (hN1_adj _ _ hu1) e1a.symm e1b (hN1_adj _ _ hv1).symm
    (hN1_adj _ _ hv2) e2b.symm e2a (hN1_adj _ _ hu2).symm)
  refine nodup8
    (hx1L1 _ _ hu1).symm (hN1_disj _ _ (by fin_cases t <;> decide) _ hu1 _ hv1)
    (hN1_notC _ _ hu1 _) (hN1_disj _ _ (by fin_cases t <;> decide) _ hu1 _ hv2)
    (hx2L1 _ _ hu1).symm hu12 (hN1_notC _ _ hu1 _)
    (hx1L1 _ _ hv1) (hx1C _) (hx1L1 _ _ hv2) hne12 (hx1L1 _ _ hu2) (hx1C _)
    (hN1_notC _ _ hv1 _) hv12 (hx2L1 _ _ hv1).symm
    (hN1_disj _ _ (by fin_cases t <;> decide) _ hv1 _ hu2) (hN1_notC _ _ hv1 _)
    (hN1_notC _ _ hv2 _).symm (hx2C _).symm (hN1_notC _ _ hu2 _).symm
    (hne_c _ _ (by fin_cases t <;> decide))
    (hx2L1 _ _ hv2).symm (hN1_disj _ _ (by fin_cases t <;> decide) _ hv2 _ hu2) (hN1_notC _ _ hv2 _)
    (hx2L1 _ _ hu2) (hx2C _) (hN1_notC _ _ hu2 _)

private lemma c8_L1_excl_b2 {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (p : Fin 5) {a0 a2 b2 u4 x : W}
    (hxC : ∀ j, x ≠ c j) (hxL1 : ∀ j a, a ∈ N1 j → x ≠ a)
    (ha0 : a0 ∈ N1 p) (ha2 : a2 ∈ N1 (p + 2)) (hb2 : b2 ∈ N1 (p + 2)) (hba2 : b2 ≠ a2)
    (hu4 : u4 ∈ N1 (p + 4)) (ha02 : H.Adj a0 a2) (hb2x : H.Adj b2 x) (hxu4 : H.Adj x u4) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  have h40 : H.Adj (c (p + 4)) (c p) := by
    have e : p + 4 + 1 = p := by fin_cases p <;> decide
    simpa [e] using hc_adj (p + 4)
  refine hno8 (cycle8 (v0 := c p) (v1 := a0) (v2 := a2) (v3 := c (p + 2))
    (v4 := b2) (v5 := x) (v6 := u4) (v7 := c (p + 4)) ?_
    (hN1_adj _ _ ha0) ha02 (hN1_adj _ _ ha2).symm (hN1_adj _ _ hb2)
    hb2x hxu4 (hN1_adj _ _ hu4).symm h40)
  refine nodup8
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha0 _ ha2) (hN1_notC _ _ ha0 _)
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha0 _ hb2) (hxL1 _ _ ha0).symm
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha0 _ hu4) (hN1_notC _ _ ha0 _) (hN1_notC _ _ ha0 _)
    (hN1_notC _ _ ha2 _) hba2.symm (hxL1 _ _ ha2).symm
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha2 _ hu4) (hN1_notC _ _ ha2 _) (hN1_notC _ _ ha2 _)
    (hN1_notC _ _ hb2 _).symm (hxC _).symm (hN1_notC _ _ hu4 _).symm
    (hne_c _ _ (by fin_cases p <;> decide)) (hne_c _ _ (by fin_cases p <;> decide))
    (hxL1 _ _ hb2).symm (hN1_disj _ _ (by fin_cases p <;> decide) _ hb2 _ hu4)
    (hN1_notC _ _ hb2 _) (hN1_notC _ _ hb2 _)
    (hxL1 _ _ hu4) (hxC _) (hxC _)
    (hN1_notC _ _ hu4 _) (hN1_notC _ _ hu4 _)
    (hne_c _ _ (by fin_cases p <;> decide))

private lemma c8_L1_excl_b0 {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (p : Fin 5) {a0 a2 b0 u3 x : W}
    (hxC : ∀ j, x ≠ c j) (hxL1 : ∀ j a, a ∈ N1 j → x ≠ a)
    (ha0 : a0 ∈ N1 p) (ha2 : a2 ∈ N1 (p + 2)) (hb0 : b0 ∈ N1 p) (hba0 : b0 ≠ a0)
    (hu3 : u3 ∈ N1 (p + 3)) (ha02 : H.Adj a0 a2) (hb0x : H.Adj b0 x) (hxu3 : H.Adj x u3) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  have h23 : H.Adj (c (p + 2)) (c (p + 3)) := by
    have e : p + 2 + 1 = p + 3 := by fin_cases p <;> decide
    simpa [e] using hc_adj (p + 2)
  refine hno8 (cycle8 (v0 := c p) (v1 := a0) (v2 := a2) (v3 := c (p + 2))
    (v4 := c (p + 3)) (v5 := u3) (v6 := x) (v7 := b0) ?_
    (hN1_adj _ _ ha0) ha02 (hN1_adj _ _ ha2).symm h23
    (hN1_adj _ _ hu3) hxu3.symm hb0x.symm (hN1_adj _ _ hb0).symm)
  refine nodup8
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha0 _ ha2) (hN1_notC _ _ ha0 _) (hN1_notC _ _ ha0 _)
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha0 _ hu3) (hxL1 _ _ ha0).symm hba0.symm (hN1_notC _ _ ha0 _)
    (hN1_notC _ _ ha2 _) (hN1_notC _ _ ha2 _)
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha2 _ hu3) (hxL1 _ _ ha2).symm
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha2 _ hb0) (hN1_notC _ _ ha2 _)
    (hne_c _ _ (by fin_cases p <;> decide))
    (hN1_notC _ _ hu3 _).symm (hxC _).symm (hN1_notC _ _ hb0 _).symm (hne_c _ _ (by fin_cases p <;> decide))
    (hN1_notC _ _ hu3 _).symm (hxC _).symm (hN1_notC _ _ hb0 _).symm (hne_c _ _ (by fin_cases p <;> decide))
    (hxL1 _ _ hu3).symm (hN1_disj _ _ (by fin_cases p <;> decide) _ hu3 _ hb0) (hN1_notC _ _ hu3 _)
    (hxL1 _ _ hb0) (hxC _) (hN1_notC _ _ hb0 _)

private lemma c8_par_cross {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (p : Fin 5) {a a' b b' z : W}
    (hzC : ∀ j, z ≠ c j) (hzL1 : ∀ j u, u ∈ N1 j → z ≠ u)
    (ha : a ∈ N1 p) (ha' : a' ∈ N1 p) (haa' : a' ≠ a)
    (hb : b ∈ N1 (p + 2)) (hb' : b' ∈ N1 (p + 2)) (hbb' : b' ≠ b)
    (hab : H.Adj a b) (ha'b' : H.Adj a' b') (hza : H.Adj z a) (hzb' : H.Adj z b') : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  have h12 : H.Adj (c (p + 1)) (c (p + 2)) := by
    have e : p + 1 + 1 = p + 2 := by fin_cases p <;> decide
    simpa [e] using hc_adj (p + 1)
  refine hno8 (cycle8 (v0 := c p) (v1 := a') (v2 := b') (v3 := z)
    (v4 := a) (v5 := b) (v6 := c (p + 2)) (v7 := c (p + 1)) ?_
    (hN1_adj _ _ ha') ha'b' hzb'.symm hza hab (hN1_adj _ _ hb).symm h12.symm (hc_adj p).symm)
  refine nodup8
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha' _ hb') (hzL1 _ _ ha').symm haa'
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha' _ hb)
    (hN1_notC _ _ ha' _) (hN1_notC _ _ ha' _) (hN1_notC _ _ ha' _)
    (hzL1 _ _ hb').symm (hN1_disj _ _ (by fin_cases p <;> decide) _ hb' _ ha) hbb'
    (hN1_notC _ _ hb' _) (hN1_notC _ _ hb' _) (hN1_notC _ _ hb' _)
    (hzL1 _ _ ha) (hzL1 _ _ hb) (hzC _) (hzC _) (hzC _)
    (hN1_disj _ _ (by fin_cases p <;> decide) _ ha _ hb)
    (hN1_notC _ _ ha _) (hN1_notC _ _ ha _) (hN1_notC _ _ ha _)
    (hN1_notC _ _ hb _) (hN1_notC _ _ hb _) (hN1_notC _ _ hb _)
    (hne_c _ _ (by fin_cases p <;> decide)) (hne_c _ _ (by fin_cases p <;> decide))
    (hne_c _ _ (by fin_cases p <;> decide))

private lemma c8_V_pin_0a {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i0 : Fin 5) {x0 y0 y2 y3 z : W}
    (hzC : ∀ j, z ≠ c j) (hzL1 : ∀ j u, u ∈ N1 j → z ≠ u)
    (hx0 : x0 ∈ N1 i0) (hy0 : y0 ∈ N1 i0) (hyx0 : y0 ≠ x0)
    (hy2 : y2 ∈ N1 (i0 + 2)) (hy3 : y3 ∈ N1 (i0 + 3))
    (ey03 : H.Adj y0 y3) (hzu0 : H.Adj z x0) (hzu2 : H.Adj z y2) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  have h23 : H.Adj (c (i0 + 2)) (c (i0 + 3)) := by
    have e : i0 + 2 + 1 = i0 + 3 := by fin_cases i0 <;> decide
    simpa [e] using hc_adj (i0 + 2)
  refine hno8 (cycle8 (v0 := c i0) (v1 := y0) (v2 := y3) (v3 := c (i0 + 3))
    (v4 := c (i0 + 2)) (v5 := y2) (v6 := z) (v7 := x0) ?_
    (hN1_adj _ _ hy0) ey03 (hN1_adj _ _ hy3).symm h23.symm
    (hN1_adj _ _ hy2) hzu2.symm hzu0 (hN1_adj _ _ hx0).symm)
  refine nodup8
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hy3)
    (hN1_notC _ _ hy0 _) (hN1_notC _ _ hy0 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hy2) (hzL1 _ _ hy0).symm hyx0 (hN1_notC _ _ hy0 _)
    (hN1_notC _ _ hy3 _) (hN1_notC _ _ hy3 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hy2) (hzL1 _ _ hy3).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hx0) (hN1_notC _ _ hy3 _)
    (hne_c _ _ (by fin_cases i0 <;> decide))
    (hN1_notC _ _ hy2 _).symm (hzC _).symm (hN1_notC _ _ hx0 _).symm (hne_c _ _ (by fin_cases i0 <;> decide))
    (hN1_notC _ _ hy2 _).symm (hzC _).symm (hN1_notC _ _ hx0 _).symm (hne_c _ _ (by fin_cases i0 <;> decide))
    (hzL1 _ _ hy2).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy2 _ hx0) (hN1_notC _ _ hy2 _)
    (hzL1 _ _ hx0) (hzC _) (hN1_notC _ _ hx0 _)

private lemma c8_V_pin_0b {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i0 : Fin 5) {x0 y0 x2 y3 z : W}
    (hzC : ∀ j, z ≠ c j) (hzL1 : ∀ j u, u ∈ N1 j → z ≠ u)
    (hx0 : x0 ∈ N1 i0) (hy0 : y0 ∈ N1 i0) (hyx0 : y0 ≠ x0)
    (hx2 : x2 ∈ N1 (i0 + 2)) (hy3 : y3 ∈ N1 (i0 + 3))
    (ex02 : H.Adj x0 x2) (ey03 : H.Adj y0 y3) (hzu0 : H.Adj z y0) (hzu2 : H.Adj z x2) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  have h34 : H.Adj (c (i0 + 3)) (c (i0 + 4)) := by
    have e : i0 + 3 + 1 = i0 + 4 := by fin_cases i0 <;> decide
    simpa [e] using hc_adj (i0 + 3)
  have h40 : H.Adj (c (i0 + 4)) (c i0) := by
    have e : i0 + 4 + 1 = i0 := by fin_cases i0 <;> decide
    simpa [e] using hc_adj (i0 + 4)
  refine hno8 (cycle8 (v0 := c i0) (v1 := x0) (v2 := x2) (v3 := z)
    (v4 := y0) (v5 := y3) (v6 := c (i0 + 3)) (v7 := c (i0 + 4)) ?_
    (hN1_adj _ _ hx0) ex02 hzu2.symm hzu0 ey03 (hN1_adj _ _ hy3).symm h34 h40)
  refine nodup8
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx0 _ hx2) (hzL1 _ _ hx0).symm hyx0.symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx0 _ hy3)
    (hN1_notC _ _ hx0 _) (hN1_notC _ _ hx0 _) (hN1_notC _ _ hx0 _)
    (hzL1 _ _ hx2).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx2 _ hy0)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx2 _ hy3)
    (hN1_notC _ _ hx2 _) (hN1_notC _ _ hx2 _) (hN1_notC _ _ hx2 _)
    (hzL1 _ _ hy0) (hzL1 _ _ hy3) (hzC _) (hzC _) (hzC _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hy3)
    (hN1_notC _ _ hy0 _) (hN1_notC _ _ hy0 _) (hN1_notC _ _ hy0 _)
    (hN1_notC _ _ hy3 _) (hN1_notC _ _ hy3 _) (hN1_notC _ _ hy3 _)
    (hne_c _ _ (by fin_cases i0 <;> decide)) (hne_c _ _ (by fin_cases i0 <;> decide))
    (hne_c _ _ (by fin_cases i0 <;> decide))

private lemma c8_V_pin_3a {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i0 : Fin 5) {x0 y0 x2 y3 z : W}
    (hzC : ∀ j, z ≠ c j) (hzL1 : ∀ j u, u ∈ N1 j → z ≠ u)
    (hx0 : x0 ∈ N1 i0) (hy0 : y0 ∈ N1 i0) (hyx0 : y0 ≠ x0)
    (hx2 : x2 ∈ N1 (i0 + 2)) (hy3 : y3 ∈ N1 (i0 + 3))
    (ex02 : H.Adj x0 x2) (ey03 : H.Adj y0 y3) (hzu0 : H.Adj z x0) (hzu3 : H.Adj z y3) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  have h12 : H.Adj (c (i0 + 1)) (c (i0 + 2)) := by
    have e : i0 + 1 + 1 = i0 + 2 := by fin_cases i0 <;> decide
    simpa [e] using hc_adj (i0 + 1)
  refine hno8 (cycle8 (v0 := c i0) (v1 := y0) (v2 := y3) (v3 := z)
    (v4 := x0) (v5 := x2) (v6 := c (i0 + 2)) (v7 := c (i0 + 1)) ?_
    (hN1_adj _ _ hy0) ey03 hzu3.symm hzu0 ex02 (hN1_adj _ _ hx2).symm h12.symm (hc_adj i0).symm)
  refine nodup8
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hy3) (hzL1 _ _ hy0).symm hyx0
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hx2)
    (hN1_notC _ _ hy0 _) (hN1_notC _ _ hy0 _) (hN1_notC _ _ hy0 _)
    (hzL1 _ _ hy3).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hx0)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hx2)
    (hN1_notC _ _ hy3 _) (hN1_notC _ _ hy3 _) (hN1_notC _ _ hy3 _)
    (hzL1 _ _ hx0) (hzL1 _ _ hx2) (hzC _) (hzC _) (hzC _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx0 _ hx2)
    (hN1_notC _ _ hx0 _) (hN1_notC _ _ hx0 _) (hN1_notC _ _ hx0 _)
    (hN1_notC _ _ hx2 _) (hN1_notC _ _ hx2 _) (hN1_notC _ _ hx2 _)
    (hne_c _ _ (by fin_cases i0 <;> decide)) (hne_c _ _ (by fin_cases i0 <;> decide))
    (hne_c _ _ (by fin_cases i0 <;> decide))

private lemma c8_V_pin_1 {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i0 : Fin 5) {y0 y3 x3 u1 z : W}
    (hzC : ∀ j, z ≠ c j) (hzL1 : ∀ j u, u ∈ N1 j → z ≠ u)
    (hy0 : y0 ∈ N1 i0) (hy3 : y3 ∈ N1 (i0 + 3)) (hx3 : x3 ∈ N1 (i0 + 3)) (hxy3 : x3 ≠ y3)
    (hu1 : u1 ∈ N1 (i0 + 1)) (ey03 : H.Adj y0 y3) (hzu3 : H.Adj z x3) (hzu1 : H.Adj z u1) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  refine hno8 (cycle8 (v0 := c i0) (v1 := y0) (v2 := y3) (v3 := c (i0 + 3))
    (v4 := x3) (v5 := z) (v6 := u1) (v7 := c (i0 + 1)) ?_
    (hN1_adj _ _ hy0) ey03 (hN1_adj _ _ hy3).symm (hN1_adj _ _ hx3)
    hzu3.symm hzu1 (hN1_adj _ _ hu1).symm (hc_adj i0).symm)
  refine nodup8
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hy3) (hN1_notC _ _ hy0 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hx3) (hzL1 _ _ hy0).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hu1) (hN1_notC _ _ hy0 _) (hN1_notC _ _ hy0 _)
    (hN1_notC _ _ hy3 _) hxy3.symm (hzL1 _ _ hy3).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hu1) (hN1_notC _ _ hy3 _) (hN1_notC _ _ hy3 _)
    (hN1_notC _ _ hx3 _).symm (hzC _).symm (hN1_notC _ _ hu1 _).symm
    (hne_c _ _ (by fin_cases i0 <;> decide)) (hne_c _ _ (by fin_cases i0 <;> decide))
    (hzL1 _ _ hx3).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx3 _ hu1)
    (hN1_notC _ _ hx3 _) (hN1_notC _ _ hx3 _)
    (hzL1 _ _ hu1) (hzC _) (hzC _)
    (hN1_notC _ _ hu1 _) (hN1_notC _ _ hu1 _)
    (hne_c _ _ (by fin_cases i0 <;> decide))

private lemma c8_V_confA01 {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i0 : Fin 5) {y0 y2 y3 u1 z0 z1 : W}
    (hz0C : ∀ j, z0 ≠ c j) (hz0L1 : ∀ j u, u ∈ N1 j → z0 ≠ u)
    (hz1C : ∀ j, z1 ≠ c j) (hz1L1 : ∀ j u, u ∈ N1 j → z1 ≠ u) (hne01 : z0 ≠ z1)
    (hy0 : y0 ∈ N1 i0) (hy2 : y2 ∈ N1 (i0 + 2)) (hy3 : y3 ∈ N1 (i0 + 3)) (hu1 : u1 ∈ N1 (i0 + 1))
    (ey03 : H.Adj y0 y3) (ez0y0 : H.Adj z0 y0) (ez0y2 : H.Adj z0 y2)
    (ez1u1 : H.Adj z1 u1) (ez1y3 : H.Adj z1 y3) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  have h12 : H.Adj (c (i0 + 1)) (c (i0 + 2)) := by
    have e : i0 + 1 + 1 = i0 + 2 := by fin_cases i0 <;> decide
    simpa [e] using hc_adj (i0 + 1)
  refine hno8 (cycle8 (v0 := y0) (v1 := y3) (v2 := z1) (v3 := u1)
    (v4 := c (i0 + 1)) (v5 := c (i0 + 2)) (v6 := y2) (v7 := z0) ?_
    ey03 ez1y3.symm ez1u1 (hN1_adj _ _ hu1).symm h12 (hN1_adj _ _ hy2) ez0y2.symm ez0y0)
  refine nodup8
    (hz1L1 _ _ hy3).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hu1)
    (hN1_notC _ _ hy3 _) (hN1_notC _ _ hy3 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hy2) (hz0L1 _ _ hy3).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hy0)
    (hz1L1 _ _ hu1) (hz1C _) (hz1C _) (hz1L1 _ _ hy2) hne01.symm (hz1L1 _ _ hy0)
    (hN1_notC _ _ hu1 _) (hN1_notC _ _ hu1 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hu1 _ hy2) (hz0L1 _ _ hu1).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hu1 _ hy0)
    (hne_c _ _ (by fin_cases i0 <;> decide))
    (hN1_notC _ _ hy2 _).symm (hz0C _).symm (hN1_notC _ _ hy0 _).symm
    (hN1_notC _ _ hy2 _).symm (hz0C _).symm (hN1_notC _ _ hy0 _).symm
    (hz0L1 _ _ hy2).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy2 _ hy0)
    (hz0L1 _ _ hy0)

private lemma c8_V_confA32 {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i0 : Fin 5) {x0 x2 x3 u4 z3 z2 : W}
    (hz3C : ∀ j, z3 ≠ c j) (hz3L1 : ∀ j u, u ∈ N1 j → z3 ≠ u)
    (hz2C : ∀ j, z2 ≠ c j) (hz2L1 : ∀ j u, u ∈ N1 j → z2 ≠ u) (hne32 : z3 ≠ z2)
    (hx0 : x0 ∈ N1 i0) (hx2 : x2 ∈ N1 (i0 + 2)) (hx3 : x3 ∈ N1 (i0 + 3)) (hu4 : u4 ∈ N1 (i0 + 4))
    (ex02 : H.Adj x0 x2) (ez3x0 : H.Adj z3 x0) (ez3x3 : H.Adj z3 x3)
    (ez2u4 : H.Adj z2 u4) (ez2x2 : H.Adj z2 x2) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  have h34 : H.Adj (c (i0 + 3)) (c (i0 + 4)) := by
    have e : i0 + 3 + 1 = i0 + 4 := by fin_cases i0 <;> decide
    simpa [e] using hc_adj (i0 + 3)
  refine hno8 (cycle8 (v0 := x0) (v1 := x2) (v2 := z2) (v3 := u4)
    (v4 := c (i0 + 4)) (v5 := c (i0 + 3)) (v6 := x3) (v7 := z3) ?_
    ex02 ez2x2.symm ez2u4 (hN1_adj _ _ hu4).symm h34.symm (hN1_adj _ _ hx3) ez3x3.symm ez3x0)
  refine nodup8
    (hz2L1 _ _ hx2).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx2 _ hu4)
    (hN1_notC _ _ hx2 _) (hN1_notC _ _ hx2 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx2 _ hx3) (hz3L1 _ _ hx2).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx2 _ hx0)
    (hz2L1 _ _ hu4) (hz2C _) (hz2C _) (hz2L1 _ _ hx3) hne32.symm (hz2L1 _ _ hx0)
    (hN1_notC _ _ hu4 _) (hN1_notC _ _ hu4 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hu4 _ hx3) (hz3L1 _ _ hu4).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hu4 _ hx0)
    (hne_c _ _ (by fin_cases i0 <;> decide))
    (hN1_notC _ _ hx3 _).symm (hz3C _).symm (hN1_notC _ _ hx0 _).symm
    (hN1_notC _ _ hx3 _).symm (hz3C _).symm (hN1_notC _ _ hx0 _).symm
    (hz3L1 _ _ hx3).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx3 _ hx0)
    (hz3L1 _ _ hx0)

private lemma c8_V_confB14 {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i0 : Fin 5) {y0 y3 u1 u4 z1 z4 : W}
    (hz1C : ∀ j, z1 ≠ c j) (hz1L1 : ∀ j u, u ∈ N1 j → z1 ≠ u)
    (hz4C : ∀ j, z4 ≠ c j) (hz4L1 : ∀ j u, u ∈ N1 j → z4 ≠ u) (hne14 : z1 ≠ z4)
    (hy0 : y0 ∈ N1 i0) (hy3 : y3 ∈ N1 (i0 + 3)) (hu1 : u1 ∈ N1 (i0 + 1)) (hu4 : u4 ∈ N1 (i0 + 4))
    (ey03 : H.Adj y0 y3) (ez1u1 : H.Adj z1 u1) (ez1y3 : H.Adj z1 y3)
    (ez4u1 : H.Adj z4 u1) (ez4u4 : H.Adj z4 u4) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  have h04 : H.Adj (c i0) (c (i0 + 4)) := by
    have e : i0 + 4 + 1 = i0 := by fin_cases i0 <;> decide
    simpa [e] using (hc_adj (i0 + 4)).symm
  refine hno8 (cycle8 (v0 := u1) (v1 := z1) (v2 := y3) (v3 := y0)
    (v4 := c i0) (v5 := c (i0 + 4)) (v6 := u4) (v7 := z4) ?_
    ez1u1.symm ez1y3 ey03.symm (hN1_adj _ _ hy0).symm h04 (hN1_adj _ _ hu4) ez4u4.symm ez4u1)
  refine nodup8
    (hz1L1 _ _ hy3) (hz1L1 _ _ hy0) (hz1C _) (hz1C _) (hz1L1 _ _ hu4) hne14 (hz1L1 _ _ hu1)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hy0) (hN1_notC _ _ hy3 _) (hN1_notC _ _ hy3 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hu4) (hz4L1 _ _ hy3).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy3 _ hu1)
    (hN1_notC _ _ hy0 _) (hN1_notC _ _ hy0 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hu4) (hz4L1 _ _ hy0).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hy0 _ hu1)
    (hne_c _ _ (by fin_cases i0 <;> decide))
    (hN1_notC _ _ hu4 _).symm (hz4C _).symm (hN1_notC _ _ hu1 _).symm
    (hN1_notC _ _ hu4 _).symm (hz4C _).symm (hN1_notC _ _ hu1 _).symm
    (hz4L1 _ _ hu4).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hu4 _ hu1) (hz4L1 _ _ hu1)

private lemma c8_V_confB24 {W : Type*} {H : SimpleGraph W}
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (i0 : Fin 5) {x0 x2 u1 u4 z2 z4 : W}
    (hz2C : ∀ j, z2 ≠ c j) (hz2L1 : ∀ j u, u ∈ N1 j → z2 ≠ u)
    (hz4C : ∀ j, z4 ≠ c j) (hz4L1 : ∀ j u, u ∈ N1 j → z4 ≠ u) (hne24 : z2 ≠ z4)
    (hx0 : x0 ∈ N1 i0) (hx2 : x2 ∈ N1 (i0 + 2)) (hu1 : u1 ∈ N1 (i0 + 1)) (hu4 : u4 ∈ N1 (i0 + 4))
    (ex02 : H.Adj x0 x2) (ez2u4 : H.Adj z2 u4) (ez2x2 : H.Adj z2 x2)
    (ez4u1 : H.Adj z4 u1) (ez4u4 : H.Adj z4 u4) : False := by
  have hne_c : ∀ r s : Fin 5, r ≠ s → c r ≠ c s := fun r s hrs h => hrs (hc_inj h)
  refine hno8 (cycle8 (v0 := u4) (v1 := z2) (v2 := x2) (v3 := x0)
    (v4 := c i0) (v5 := c (i0 + 1)) (v6 := u1) (v7 := z4) ?_
    ez2u4.symm ez2x2 ex02.symm (hN1_adj _ _ hx0).symm (hc_adj i0) (hN1_adj _ _ hu1) ez4u1.symm ez4u4)
  refine nodup8
    (hz2L1 _ _ hx2) (hz2L1 _ _ hx0) (hz2C _) (hz2C _) (hz2L1 _ _ hu1) hne24 (hz2L1 _ _ hu4)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx2 _ hx0) (hN1_notC _ _ hx2 _) (hN1_notC _ _ hx2 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx2 _ hu1) (hz4L1 _ _ hx2).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx2 _ hu4)
    (hN1_notC _ _ hx0 _) (hN1_notC _ _ hx0 _)
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx0 _ hu1) (hz4L1 _ _ hx0).symm
    (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hx0 _ hu4)
    (hne_c _ _ (by fin_cases i0 <;> decide))
    (hN1_notC _ _ hu1 _).symm (hz4C _).symm (hN1_notC _ _ hu4 _).symm
    (hN1_notC _ _ hu1 _).symm (hz4C _).symm (hN1_notC _ _ hu4 _).symm
    (hz4L1 _ _ hu1).symm (hN1_disj _ _ (by fin_cases i0 <;> decide) _ hu1 _ hu4) (hz4L1 _ _ hu4)

-- =========================================================================
-- Modular structural sub-theorems (each < 150 lines, fast default heartbeats!)
-- =========================================================================

private lemma l1_common_index {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hL1_edge_diag : ∀ i j u v, u ∈ N1 i → v ∈ N1 j → H.Adj u v → j = i + 2 ∨ j = i + 3)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) :
    let L1 := Finset.univ.biUnion N1
    ∃ i0 : Fin 5, ∀ u ∈ L1, ∀ v ∈ L1, H.Adj u v → u ∈ N1 i0 ∨ v ∈ N1 i0 := by
  intro L1
  have hmem : ∀ u ∈ L1, ∃ i : Fin 5, u ∈ N1 i := fun u hu => by
    obtain ⟨i, _, hui⟩ := mem_biUnion.mp hu; exact ⟨i, hui⟩
  have hcross := c8_L1_cross c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8
  by_cases hex : ∃ u ∈ L1, ∃ v ∈ L1, H.Adj u v
  · obtain ⟨u0, hu0L, v0, hv0L, huv0⟩ := hex
    obtain ⟨a, hu0⟩ := hmem u0 hu0L
    obtain ⟨b, hv0⟩ := hmem v0 hv0L
    have hpair : ∃ p x y, x ∈ N1 p ∧ y ∈ N1 (p + 2) ∧ H.Adj x y := by
      rcases hL1_edge_diag a b u0 v0 hu0 hv0 huv0 with rfl | rfl
      · exact ⟨a, u0, v0, hu0, hv0, huv0⟩
      · refine ⟨a + 3, v0, u0, hv0, ?_, huv0.symm⟩
        have e : a + 3 + 2 = a := by fin_cases a <;> decide
        rwa [e]
    obtain ⟨p, x0, y0, hx0, hy0, hxy0⟩ := hpair
    by_cases hother : ∃ u ∈ L1, ∃ v ∈ L1, H.Adj u v ∧ u ∈ N1 (p + 2) ∧ v ∈ N1 (p + 4)
    · obtain ⟨x1, _, y1, _, hxy1, hx1, hy1⟩ := hother
      refine ⟨p + 2, fun u hu v hv huv => ?_⟩
      obtain ⟨i, hui⟩ := hmem u hu
      obtain ⟨j, hvj⟩ := hmem v hv
      have hd := hL1_edge_diag i j u v hui hvj huv
      by_contra hnot; push Not at hnot
      have hi2 : i ≠ p + 2 := fun h => hnot.1 (h ▸ hui)
      have hj2 : j ≠ p + 2 := fun h => hnot.2 (h ▸ hvj)
      rcases fin5_diag_avoid_p2 p i j hd hi2 hj2 with
        ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi] at hui; rw [hj] at hvj; exact hcross p hx0 hy0 hui hvj hxy0 huv
      · rw [hi] at hui; rw [hj] at hvj; exact hcross p hx0 hy0 hvj hui hxy0 huv.symm
      · rw [hi] at hui; rw [hj] at hvj
        refine hcross (p + 4) hui ?_ ?_ ?_ huv hxy0
        · have e : p + 4 + 2 = p + 1 := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 4 + 1 = p := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 4 + 3 = p + 2 := by fin_cases p <;> decide
          rwa [e]
      · rw [hi] at hui; rw [hj] at hvj
        refine hcross (p + 4) hvj ?_ ?_ ?_ huv.symm hxy0
        · have e : p + 4 + 2 = p + 1 := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 4 + 1 = p := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 4 + 3 = p + 2 := by fin_cases p <;> decide
          rwa [e]
      · rw [hi] at hui; rw [hj] at hvj
        have e22 : p + 2 + 2 = p + 4 := by fin_cases p <;> decide
        refine hcross (p + 2) hx1 (e22.symm ▸ hy1) ?_ ?_ hxy1 huv.symm
        · have e : p + 2 + 1 = p + 3 := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 2 + 3 = p := by fin_cases p <;> decide
          rwa [e]
      · rw [hi] at hui; rw [hj] at hvj
        have e22 : p + 2 + 2 = p + 4 := by fin_cases p <;> decide
        refine hcross (p + 2) hx1 (e22.symm ▸ hy1) ?_ ?_ hxy1 huv
        · have e : p + 2 + 1 = p + 3 := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 2 + 3 = p := by fin_cases p <;> decide
          rwa [e]
    · refine ⟨p, fun u hu v hv huv => ?_⟩
      obtain ⟨i, hui⟩ := hmem u hu
      obtain ⟨j, hvj⟩ := hmem v hv
      have hd := hL1_edge_diag i j u v hui hvj huv
      by_contra hnot; push Not at hnot
      have hi0 : i ≠ p := fun h => hnot.1 (h ▸ hui)
      have hj0 : j ≠ p := fun h => hnot.2 (h ▸ hvj)
      rcases fin5_diag_avoid_p p i j hd hi0 hj0 with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcross p hx0 hy0 hui hvj hxy0 huv
      · exact hcross p hx0 hy0 hvj hui hxy0 huv.symm
      · refine hcross (p + 4) hui ?_ ?_ ?_ huv hxy0
        · have e : p + 4 + 2 = p + 1 := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 4 + 1 = p := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 4 + 3 = p + 2 := by fin_cases p <;> decide
          rwa [e]
      · refine hcross (p + 4) hvj ?_ ?_ ?_ huv.symm hxy0
        · have e : p + 4 + 2 = p + 1 := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 4 + 1 = p := by fin_cases p <;> decide
          rwa [e]
        · have e : p + 4 + 3 = p + 2 := by fin_cases p <;> decide
          rwa [e]
      · exact hother ⟨u, hu, v, hv, huv, hui, hvj⟩
      · exact hother ⟨v, hv, u, hu, huv.symm, hvj, hui⟩
  · exact ⟨0, fun u hu v hv huv => absurd ⟨u, hu, v, hv, huv⟩ hex⟩

private lemma p2t_star_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (c : Fin 5 → W) (hc_inj : Function.Injective c)
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hN1_card : ∀ i : Fin 5, (N1 i).card = 2)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (t : Fin 5) (S : Finset W)
    (hSC : ∀ x ∈ S, ∀ j, x ≠ c j) (hSL1 : ∀ x ∈ S, ∀ j a, a ∈ N1 j → x ≠ a)
    (hpair_of : ∀ x ∈ S, ∃ u ∈ N1 t, ∃ v ∈ N1 (t + 2), H.Adj x u ∧ H.Adj x v) :
    S.card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < S.card)
  have hcard1 : 2 ≤ (S.erase x1).card := by rw [card_erase_of_mem hx1]; omega
  obtain ⟨x2, hx2e, x3, hx3e, hne23⟩ := one_lt_card.mp (by omega : 1 < (S.erase x1).card)
  have hx2 := mem_of_mem_erase hx2e; have hne21 := (mem_erase.mp hx2e).1
  have hx3 := mem_of_mem_erase hx3e; have hne31 := (mem_erase.mp hx3e).1
  obtain ⟨u1, hu1, v1, hv1, e1a, e1b⟩ := hpair_of x1 hx1
  obtain ⟨u2, hu2, v2, hv2, e2a, e2b⟩ := hpair_of x2 hx2
  obtain ⟨u3, hu3, v3, hv3, e3a, e3b⟩ := hpair_of x3 hx3
  have hno_match : ∀ xa ∈ S, ∀ xb ∈ S, xa ≠ xb →
      ∀ ua ∈ N1 t, ∀ va ∈ N1 (t + 2), ∀ ub ∈ N1 t, ∀ vb ∈ N1 (t + 2),
      H.Adj xa ua → H.Adj xa va → H.Adj xb ub → H.Adj xb vb → ua = ub ∨ va = vb := by
    intro xa hxa xb hxb hne ua hua va hva ub hub vb hvb ea1 ea2 eb1 eb2
    by_contra hnot; push Not at hnot
    exact c8_P2_match c hc_inj N1 hN1_adj hN1_notC hN1_disj hno8 t
      (hSC xa hxa) (hSL1 xa hxa) (hSC xb hxb) (hSL1 xb hxb) hne hnot.1 hnot.2
      hua hva hub hvb ea1 ea2 eb1 eb2
  have hpair_ne : ∀ xa xb ua va ub vb, xa ≠ xb →
      H.Adj xa ua → H.Adj xa va → H.Adj xb ub → H.Adj xb vb →
      ua ∈ N1 t → va ∈ N1 (t + 2) → ¬ (ua = ub ∧ va = vb) := by
    intro xa xb ua va ub vb hne ea1 ea2 eb1 eb2 hua hva ⟨h1, h2⟩
    subst h1; subst h2
    rcases hc4 xa ua xb va ea1 eb1.symm eb2 ea2.symm with h | h
    · exact hne h
    · exact hN1_disj t (t + 2) (by fin_cases t <;> decide) ua hua va hva h
  obtain ⟨a0, ha0⟩ := card_pos.mp (by rw [hN1_card t]; omega : 0 < (N1 t).card)
  obtain ⟨b0, _, hba0, hNt⟩ := fin5_card_two_other (hN1_card t) ha0
  obtain ⟨a2, ha2⟩ := card_pos.mp (by rw [hN1_card (t + 2)]; omega : 0 < (N1 (t + 2)).card)
  obtain ⟨b2, _, hba2, hNt2⟩ := fin5_card_two_other (hN1_card (t + 2)) ha2
  have h12 := hno_match x1 hx1 x2 hx2 hne21.symm u1 hu1 v1 hv1 u2 hu2 v2 hv2 e1a e1b e2a e2b
  have h13 := hno_match x1 hx1 x3 hx3 hne31.symm u1 hu1 v1 hv1 u3 hu3 v3 hv3 e1a e1b e3a e3b
  have h23 := hno_match x2 hx2 x3 hx3 hne23 u2 hu2 v2 hv2 u3 hu3 v3 hv3 e2a e2b e3a e3b
  have hp12 := hpair_ne x1 x2 u1 v1 u2 v2 hne21.symm e1a e1b e2a e2b hu1 hv1
  have hp13 := hpair_ne x1 x3 u1 v1 u3 v3 hne31.symm e1a e1b e3a e3b hu1 hv1
  have hp23 := hpair_ne x2 x3 u2 v2 u3 v3 hne23 e2a e2b e3a e3b hu2 hv2
  rw [hNt, mem_insert, mem_singleton] at hu1 hu2 hu3
  rw [hNt2, mem_insert, mem_singleton] at hv1 hv2 hv3
  rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl <;>
  rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl <;>
  rcases hu3 with rfl | rfl <;> rcases hv3 with rfl | rfl <;>
  first | exact hp12 ⟨rfl, rfl⟩ | exact hp13 ⟨rfl, rfl⟩ | exact hp23 ⟨rfl, rfl⟩
        | (rcases h12 with h | h; exact hba0.symm h; exact hba2.symm h)
        | (rcases h12 with h | h; exact hba0 h; exact hba2 h)
        | (rcases h12 with h | h; exact hba0.symm h; exact hba2 h)
        | (rcases h12 with h | h; exact hba0 h; exact hba2.symm h)
        | (rcases h13 with h | h; exact hba0.symm h; exact hba2.symm h)
        | (rcases h13 with h | h; exact hba0 h; exact hba2 h)
        | (rcases h13 with h | h; exact hba0.symm h; exact hba2 h)
        | (rcases h13 with h | h; exact hba0 h; exact hba2.symm h)
        | (rcases h23 with h | h; exact hba0.symm h; exact hba2.symm h)
        | (rcases h23 with h | h; exact hba0 h; exact hba2 h)
        | (rcases h23 with h | h; exact hba0.symm h; exact hba2 h)
        | (rcases h23 with h | h; exact hba0 h; exact hba2.symm h)

private lemma subcase_v_edges_bound {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (hN1_card : ∀ i : Fin 5, (N1 i).card = 2)
    (L2 L3 L3_hit L3_free P1 P2 : Finset W)
    (P2t P1i : Fin 5 → Finset W) (T : W → Finset (Fin 5))
    (e21t e23t : Fin 5 → ℕ)
    (hL2C : ∀ x ∈ L2, ∀ j, x ≠ c j) (hL2L1 : ∀ x ∈ L2, ∀ j u, u ∈ N1 j → x ≠ u)
    (hP2t_sub : ∀ t, P2t t ⊆ P2) (hP2_sub : P2 ⊆ L2)
    (hP2t_T : ∀ t x, x ∈ P2t t → T x = {t, t + 2})
    (hT_mem : ∀ x ∈ L2, ∀ i, i ∈ T x → ∃ u ∈ N1 i, H.Adj x u)
    (hcard_total : Fintype.card W = 15 + (P1.card + P2.card) + L3.card)
    (hL3_split : L3.card = L3_hit.card + L3_free.card)
    (hP12_sum : 2 * P2.card + P1.card + 4 = 30)
    (hP2_ge4 : 4 ≤ P2.card)
    (hP2_sum_t : P2.card = ∑ t : Fin 5, (P2t t).card)
    (hP2t_le2 : ∀ t : Fin 5, (P2t t).card ≤ 2)
    (he_t_sum : ∀ t : Fin 5, e21t t + e23t t = 2 * (P2t t).card)
    (he23t_le : ∀ t1 t2 : Fin 5, t1 ≠ t2 → e23t t1 + e23t t2 ≤ L3_hit.card)
    (he23t_le3 : ∀ t1 t2 t3 : Fin 5, t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      e23t t1 + e23t t2 + e23t t3 ≤ L3_hit.card)
    (htype_free_bound : ∀ t : Fin 5,
      e21t t ≤ 2 * e23t t + ∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i (t + 1)).card)
    (hL3free_dist2 : ∀ i : Fin 5,
      (∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i i).card) +
      (∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i (i + 2)).card) ≤ 2 * L3_free.card)
    (he21t_le_P1i : ∀ t : Fin 5, e21t t ≤ (P1i (t + 1)).card)
    (hP1i_eq : ∀ i : Fin 5,
      (P1i i).card + (P2t i).card + (P2t (i + 3)).card +
        ∑ u ∈ N1 i, (H.neighborFinset u ∩ (Finset.univ.biUnion N1)).card = 6)
    (i0 : Fin 5) {x0 y0 x2 y3 : W}
    (hx0 : x0 ∈ N1 i0) (hy0 : y0 ∈ N1 i0) (hyx0 : y0 ≠ x0) (hNi0 : N1 i0 = {x0, y0})
    (hx2 : x2 ∈ N1 (i0 + 2)) (hy3 : y3 ∈ N1 (i0 + 3))
    (ex02 : H.Adj x0 x2) (ey03 : H.Adj y0 y3)
    (hL1_deg_0 : ∑ u ∈ N1 i0, (H.neighborFinset u ∩ (Finset.univ.biUnion N1)).card = 2)
    (hL1_deg_2 : ∑ u ∈ N1 (i0 + 2), (H.neighborFinset u ∩ (Finset.univ.biUnion N1)).card = 1)
    (hL1_deg_3 : ∑ u ∈ N1 (i0 + 3), (H.neighborFinset u ∩ (Finset.univ.biUnion N1)).card = 1) :
    40 ≤ Fintype.card W := by
  classical
  obtain ⟨y2, hy2, hyx2, hN2⟩ := fin5_card_two_other (hN1_card (i0 + 2)) hx2
  obtain ⟨x3, hx3, hxy3, hN3⟩ := fin5_card_two_other (hN1_card (i0 + 3)) hy3
  have hzL2 : ∀ t z, z ∈ P2t t → z ∈ L2 := fun t z hz => hP2_sub (hP2t_sub t hz)
  have hP2t_ne : ∀ t1 t2 z1 z2, t1 ≠ t2 → z1 ∈ P2t t1 → z2 ∈ P2t t2 → z1 ≠ z2 := by
    intro t1 t2 z1 z2 ht hz1 hz2 h
    exact ht (fin5_pair_eq_iff t1 t2 ((hP2t_T t1 z1 hz1).symm.trans (h ▸ hP2t_T t2 z2 hz2)))
  have hP2_0_pin : ∀ z ∈ P2t i0, H.Adj z y0 ∧ H.Adj z y2 := by
    intro z hz
    have hzL := hzL2 i0 z hz
    have hTz := hP2t_T i0 z hz
    obtain ⟨u0, hu0N, hzu0⟩ := hT_mem z hzL i0 (by rw [hTz]; simp)
    obtain ⟨u2, hu2N, hzu2⟩ := hT_mem z hzL (i0 + 2) (by rw [hTz]; simp)
    rw [hNi0, mem_insert, mem_singleton] at hu0N
    rw [hN2, mem_insert, mem_singleton] at hu2N
    rcases hu0N with hu0 | hu0 <;> rcases hu2N with hu2 | hu2
    · rw [hu0] at hzu0; rw [hu2] at hzu2; exfalso; exact htri z x0 x2 hzu0 ex02 hzu2.symm
    · rw [hu0] at hzu0; rw [hu2] at hzu2; exfalso; exact c8_V_pin_0a c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
        (hL2C z hzL) (hL2L1 z hzL) hx0 hy0 hyx0 hy2 hy3 ey03 hzu0 hzu2
    · rw [hu0] at hzu0; rw [hu2] at hzu2; exfalso; exact c8_V_pin_0b c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
        (hL2C z hzL) (hL2L1 z hzL) hx0 hy0 hyx0 hx2 hy3 ex02 ey03 hzu0 hzu2
    · rw [hu0] at hzu0; rw [hu2] at hzu2; exact ⟨hzu0, hzu2⟩
  have hP2_0_le1 : (P2t i0).card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨z1, hz1, z2, hz2, hne⟩ := one_lt_card.mp hgt
    have ⟨a1, b1⟩ := hP2_0_pin z1 hz1; have ⟨a2, b2⟩ := hP2_0_pin z2 hz2
    rcases hc4 z1 y0 z2 y2 a1 a2.symm b2 b1.symm with h | h
    · exact hne h
    · exact hN1_disj i0 (i0 + 2) (by fin_cases i0 <;> decide) y0 hy0 y2 hy2 h
  have hP2_3_pin : ∀ z ∈ P2t (i0 + 3), H.Adj z x0 ∧ H.Adj z x3 := by
    intro z hz
    have hzL := hzL2 (i0 + 3) z hz
    have hTz := hP2t_T (i0 + 3) z hz
    have e32 : i0 + 3 + 2 = i0 := by fin_cases i0 <;> decide
    obtain ⟨u3, hu3N, hzu3⟩ := hT_mem z hzL (i0 + 3) (by rw [hTz]; simp)
    obtain ⟨u0, hu0N, hzu0⟩ := hT_mem z hzL i0 (by rw [hTz, e32]; simp)
    rw [hNi0, mem_insert, mem_singleton] at hu0N
    rw [hN3, mem_insert, mem_singleton] at hu3N
    rcases hu0N with hu0 | hu0 <;> rcases hu3N with hu3 | hu3
    · rw [hu0] at hzu0; rw [hu3] at hzu3; exfalso; exact c8_V_pin_3a c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
        (hL2C z hzL) (hL2L1 z hzL) hx0 hy0 hyx0 hx2 hy3 ex02 ey03 hzu0 hzu3
    · rw [hu0] at hzu0; rw [hu3] at hzu3; exact ⟨hzu0, hzu3⟩
    · rw [hu0] at hzu0; rw [hu3] at hzu3; exfalso; exact htri z y0 y3 hzu0 ey03 hzu3.symm
    · rw [hu0] at hzu0; rw [hu3] at hzu3; exfalso; exact c8_L1_excl_b0 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
        (hL2C z hzL) (hL2L1 z hzL) hx0 hx2 hy0 hyx0 hx3 ex02 hzu0.symm hzu3
  have hP2_3_le1 : (P2t (i0 + 3)).card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨z1, hz1, z2, hz2, hne⟩ := one_lt_card.mp hgt
    have ⟨a1, b1⟩ := hP2_3_pin z1 hz1; have ⟨a2, b2⟩ := hP2_3_pin z2 hz2
    rcases hc4 z1 x0 z2 x3 a1 a2.symm b2 b1.symm with h | h
    · exact hne h
    · exact hN1_disj i0 (i0 + 3) (by fin_cases i0 <;> decide) x0 hx0 x3 hx3 h
  have hP2_1_pin : ∀ z ∈ P2t (i0 + 1), ∃ u1 ∈ N1 (i0 + 1), H.Adj z u1 ∧ H.Adj z y3 := by
    intro z hz
    have hzL := hzL2 (i0 + 1) z hz
    have hTz := hP2t_T (i0 + 1) z hz
    have e12 : i0 + 1 + 2 = i0 + 3 := by fin_cases i0 <;> decide
    obtain ⟨u1, hu1N, hzu1⟩ := hT_mem z hzL (i0 + 1) (by rw [hTz]; simp)
    obtain ⟨u3, hu3N, hzu3⟩ := hT_mem z hzL (i0 + 3) (by rw [hTz, e12]; simp)
    rw [hN3, mem_insert, mem_singleton] at hu3N
    rcases hu3N with rfl | rfl
    · exact ⟨u1, hu1N, hzu1, hzu3⟩
    · exfalso; exact c8_V_pin_1 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
        (hL2C z hzL) (hL2L1 z hzL) hy0 hy3 hx3 hxy3 hu1N ey03 hzu3 hzu1
  have hP2_2_pin : ∀ z ∈ P2t (i0 + 2), ∃ u4 ∈ N1 (i0 + 4), H.Adj z u4 ∧ H.Adj z x2 := by
    intro z hz
    have hzL := hzL2 (i0 + 2) z hz
    have hTz := hP2t_T (i0 + 2) z hz
    have e22 : i0 + 2 + 2 = i0 + 4 := by fin_cases i0 <;> decide
    obtain ⟨u2, hu2N, hzu2⟩ := hT_mem z hzL (i0 + 2) (by rw [hTz]; simp)
    obtain ⟨u4, hu4N, hzu4⟩ := hT_mem z hzL (i0 + 4) (by rw [hTz, e22]; simp)
    rw [hN2, mem_insert, mem_singleton] at hu2N
    rcases hu2N with rfl | rfl
    · exact ⟨u4, hu4N, hzu4, hzu2⟩
    · exfalso; exact c8_L1_excl_b2 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
        (hL2C z hzL) (hL2L1 z hzL) hx0 hx2 hy2 hyx2 hu4N ex02 hzu2.symm hzu4
  have h01_excl : (P2t i0).card = 0 ∨ (P2t (i0 + 1)).card = 0 := by
    by_contra h; push Not at h
    obtain ⟨z0, hz0⟩ := card_pos.mp (by omega : 0 < (P2t i0).card)
    obtain ⟨z1, hz1⟩ := card_pos.mp (by omega : 0 < (P2t (i0 + 1)).card)
    have ⟨ez0y0, ez0y2⟩ := hP2_0_pin z0 hz0
    obtain ⟨u1, hu1N, ez1u1, ez1y3⟩ := hP2_1_pin z1 hz1
    exact c8_V_confA01 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
      (hL2C z0 (hzL2 _ _ hz0)) (hL2L1 z0 (hzL2 _ _ hz0))
      (hL2C z1 (hzL2 _ _ hz1)) (hL2L1 z1 (hzL2 _ _ hz1))
      (hP2t_ne i0 (i0 + 1) z0 z1 (by fin_cases i0 <;> decide) hz0 hz1)
      hy0 hy2 hy3 hu1N ey03 ez0y0 ez0y2 ez1u1 ez1y3
  have h32_excl : (P2t (i0 + 3)).card = 0 ∨ (P2t (i0 + 2)).card = 0 := by
    by_contra h; push Not at h
    obtain ⟨z3, hz3⟩ := card_pos.mp (by omega : 0 < (P2t (i0 + 3)).card)
    obtain ⟨z2, hz2⟩ := card_pos.mp (by omega : 0 < (P2t (i0 + 2)).card)
    have ⟨ez3x0, ez3x3⟩ := hP2_3_pin z3 hz3
    obtain ⟨u4, hu4N, ez2u4, ez2x2⟩ := hP2_2_pin z2 hz2
    exact c8_V_confA32 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
      (hL2C z3 (hzL2 _ _ hz3)) (hL2L1 z3 (hzL2 _ _ hz3))
      (hL2C z2 (hzL2 _ _ hz2)) (hL2L1 z2 (hzL2 _ _ hz2))
      (hP2t_ne (i0 + 3) (i0 + 2) z3 z2 (by fin_cases i0 <;> decide) hz3 hz2)
      hx0 hx2 hx3 hu4N ex02 ez3x0 ez3x3 ez2u4 ez2x2
  have hConfB14 : ∀ z1 ∈ P2t (i0 + 1), ∀ z4 ∈ P2t (i0 + 4),
      ∀ u1 ∈ N1 (i0 + 1), ∀ u4 ∈ N1 (i0 + 4),
      H.Adj z1 u1 → H.Adj z4 u1 → H.Adj z4 u4 → False := by
    intro z1 hz1 z4 hz4 u1 hu1N u4 hu4N ez1u1 ez4u1 ez4u4
    obtain ⟨_, _, _, ez1y3⟩ := hP2_1_pin z1 hz1
    exact c8_V_confB14 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
      (hL2C z1 (hzL2 _ _ hz1)) (hL2L1 z1 (hzL2 _ _ hz1))
      (hL2C z4 (hzL2 _ _ hz4)) (hL2L1 z4 (hzL2 _ _ hz4))
      (hP2t_ne (i0 + 1) (i0 + 4) z1 z4 (by fin_cases i0 <;> decide) hz1 hz4)
      hy0 hy3 hu1N hu4N ey03 ez1u1 ez1y3 ez4u1 ez4u4
  have hConfB24 : ∀ z2 ∈ P2t (i0 + 2), ∀ z4 ∈ P2t (i0 + 4),
      ∀ u1 ∈ N1 (i0 + 1), ∀ u4 ∈ N1 (i0 + 4),
      H.Adj z2 u4 → H.Adj z4 u1 → H.Adj z4 u4 → False := by
    intro z2 hz2 z4 hz4 u1 hu1N u4 hu4N ez2u4 ez4u1 ez4u4
    obtain ⟨_, _, _, ez2x2⟩ := hP2_2_pin z2 hz2
    exact c8_V_confB24 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i0
      (hL2C z2 (hzL2 _ _ hz2)) (hL2L1 z2 (hzL2 _ _ hz2))
      (hL2C z4 (hzL2 _ _ hz4)) (hL2L1 z4 (hzL2 _ _ hz4))
      (hP2t_ne (i0 + 2) (i0 + 4) z2 z4 (by fin_cases i0 <;> decide) hz2 hz4)
      hx0 hx2 hu1N hu4N ex02 ez2u4 ez2x2 ez4u1 ez4u4
  have hP2_1_avoid : ∀ u1 ∈ N1 (i0 + 1),
      (∀ z1 ∈ P2t (i0 + 1), ¬ H.Adj z1 u1) → (P2t (i0 + 1)).card ≤ 1 := by
    intro u1 hu1 hno
    obtain ⟨v1, hv1, _, hN1⟩ := fin5_card_two_other (hN1_card (i0 + 1)) hu1
    by_contra hgt; push Not at hgt
    obtain ⟨z1, hz1, z2, hz2, hne⟩ := one_lt_card.mp hgt
    obtain ⟨a1, ha1N, ez1a1, ez1y3⟩ := hP2_1_pin z1 hz1
    obtain ⟨a2, ha2N, ez2a2, ez2y3⟩ := hP2_1_pin z2 hz2
    rw [hN1, mem_insert, mem_singleton] at ha1N ha2N
    have h1 : a1 = v1 := ha1N.resolve_left (fun h => hno z1 hz1 (h ▸ ez1a1))
    have h2 : a2 = v1 := ha2N.resolve_left (fun h => hno z2 hz2 (h ▸ ez2a2))
    rw [h1] at ez1a1; rw [h2] at ez2a2
    rcases hc4 z1 v1 z2 y3 ez1a1 ez2a2.symm ez2y3 ez1y3.symm with h | h
    · exact hne h
    · exact hN1_disj (i0 + 1) (i0 + 3) (by fin_cases i0 <;> decide) v1 hv1 y3 hy3 h
  have hP2_2_avoid : ∀ u4 ∈ N1 (i0 + 4),
      (∀ z2 ∈ P2t (i0 + 2), ¬ H.Adj z2 u4) → (P2t (i0 + 2)).card ≤ 1 := by
    intro u4 hu4 hno
    obtain ⟨v4, hv4, _, hN4⟩ := fin5_card_two_other (hN1_card (i0 + 4)) hu4
    by_contra hgt; push Not at hgt
    obtain ⟨z1, hz1, z2, hz2, hne⟩ := one_lt_card.mp hgt
    obtain ⟨a1, ha1N, ez1a1, ez1x2⟩ := hP2_2_pin z1 hz1
    obtain ⟨a2, ha2N, ez2a2, ez2x2⟩ := hP2_2_pin z2 hz2
    rw [hN4, mem_insert, mem_singleton] at ha1N ha2N
    have h1 : a1 = v4 := ha1N.resolve_left (fun h => hno z1 hz1 (h ▸ ez1a1))
    have h2 : a2 = v4 := ha2N.resolve_left (fun h => hno z2 hz2 (h ▸ ez2a2))
    rw [h1] at ez1a1; rw [h2] at ez2a2
    rcases hc4 z1 v4 z2 x2 ez1a1 ez2a2.symm ez2x2 ez1x2.symm with h | h
    · exact hne h
    · exact hN1_disj (i0 + 4) (i0 + 2) (by fin_cases i0 <;> decide) v4 hv4 x2 hx2 h
  have hL3f_cap4 : ∀ k : Fin 5,
      (∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i k).card) ≤ 4 * L3_free.card := fun k => by
    calc ∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i k).card
        ≤ ∑ _z ∈ L3_free, 4 := sum_le_sum fun z _ => by
          calc (H.neighborFinset z ∩ P1i k).card ≤ (H.neighborFinset z).card := card_le_card inter_subset_left
            _ = 4 := by rw [card_neighborFinset_eq_degree, h4 z]
      _ = 4 * L3_free.card := by simp [mul_comm]
  have hsum5 : P2.card = (P2t i0).card + (P2t (i0 + 1)).card + (P2t (i0 + 2)).card +
      (P2t (i0 + 3)).card + (P2t (i0 + 4)).card := by
    rw [hP2_sum_t]; exact fin5_sum5 (fun t => (P2t t).card) i0
  have h1_le2 := hP2t_le2 (i0 + 1)
  have h2_le2 := hP2t_le2 (i0 + 2)
  have h4_le2 := hP2t_le2 (i0 + 4)
  have h4_cases : (P2t (i0 + 4)).card = 0 ∨ (P2t (i0 + 4)).card = 1 ∨ (P2t (i0 + 4)).card = 2 := by omega
  rcases h4_cases with h4_0 | h4_1 | h4_2
  · have hP2_eq4 : P2.card = 4 := by omega
    have h0_eq0 : (P2t i0).card = 0 := by omega
    have h3_eq0 : (P2t (i0 + 3)).card = 0 := by omega
    have h1_eq2 : (P2t (i0 + 1)).card = 2 := by omega
    have h2_eq2 : (P2t (i0 + 2)).card = 2 := by omega
    have hp1_2 := hP1i_eq (i0 + 2)
    have hp1_3 := hP1i_eq (i0 + 3)
    have he23_2 : i0 + 2 + 3 = i0 := by fin_cases i0 <;> decide
    have he33 : i0 + 3 + 3 = i0 + 1 := by fin_cases i0 <;> decide
    rw [he23_2, hL1_deg_2] at hp1_2
    rw [he33, hL1_deg_3] at hp1_3
    have he21_1_le := he21t_le_P1i (i0 + 1)
    have he21_2_le := he21t_le_P1i (i0 + 2)
    have e11 : i0 + 1 + 1 = i0 + 2 := by fin_cases i0 <;> decide
    have e21 : i0 + 2 + 1 = i0 + 3 := by fin_cases i0 <;> decide
    rw [e11] at he21_1_le; rw [e21] at he21_2_le
    have hes1 := he_t_sum (i0 + 1)
    have hes2 := he_t_sum (i0 + 2)
    have hhit12 : e23t (i0 + 1) + e23t (i0 + 2) ≤ L3_hit.card :=
      he23t_le (i0 + 1) (i0 + 2) (by fin_cases i0 <;> decide)
    have hfb1 := htype_free_bound (i0 + 1)
    have hL3f1 := hL3f_cap4 (i0 + 1 + 1)
    omega
  · obtain ⟨z4, hz4⟩ := card_pos.mp (by omega : 0 < (P2t (i0 + 4)).card)
    have hz4L := hzL2 (i0 + 4) z4 hz4
    have hTz4 := hP2t_T (i0 + 4) z4 hz4
    have e42 : i0 + 4 + 2 = i0 + 1 := by fin_cases i0 <;> decide
    obtain ⟨u4, hu4, e4⟩ := hT_mem z4 hz4L (i0 + 4) (by rw [hTz4]; simp)
    obtain ⟨u1, hu1, e1⟩ := hT_mem z4 hz4L (i0 + 1) (by rw [hTz4, e42]; simp)
    have h1_le1 : (P2t (i0 + 1)).card ≤ 1 := hP2_1_avoid u1 hu1 fun z1 hz1 ez1 =>
      hConfB14 z1 hz1 z4 hz4 u1 hu1 u4 hu4 ez1 e1 e4
    have h2_le1 : (P2t (i0 + 2)).card ≤ 1 := hP2_2_avoid u4 hu4 fun z2 hz2 ez2 =>
      hConfB24 z2 hz2 z4 hz4 u1 hu1 u4 hu4 ez2 e1 e4
    omega
  · obtain ⟨z4a, hz4a, z4b, hz4b, hne4⟩ := one_lt_card.mp (by omega : 1 < (P2t (i0 + 4)).card)
    have get_pair4 : ∀ z ∈ P2t (i0 + 4), ∃ u4 ∈ N1 (i0 + 4), ∃ u1 ∈ N1 (i0 + 1), H.Adj z u4 ∧ H.Adj z u1 := by
      intro z hz
      have hzL := hzL2 (i0 + 4) z hz
      have hTz := hP2t_T (i0 + 4) z hz
      have e42 : i0 + 4 + 2 = i0 + 1 := by fin_cases i0 <;> decide
      obtain ⟨u4, hu4, e4⟩ := hT_mem z hzL (i0 + 4) (by rw [hTz]; simp)
      obtain ⟨u1, hu1, e1⟩ := hT_mem z hzL (i0 + 1) (by rw [hTz, e42]; simp)
      exact ⟨u4, hu4, u1, hu1, e4, e1⟩
    obtain ⟨u4a, hu4a, u1a, hu1a, ea4, ea1⟩ := get_pair4 z4a hz4a
    obtain ⟨u4b, hu4b, u1b, hu1b, eb4, eb1⟩ := get_pair4 z4b hz4b
    have hne_pair4 : u4a ≠ u4b ∨ u1a ≠ u1b := by
      by_contra h; push Not at h; obtain ⟨h4e, h1e⟩ := h
      subst h4e; subst h1e
      rcases hc4 z4a u4a z4b u1a ea4 eb4.symm eb1 ea1.symm with h | h
      · exact hne4 h
      · exact hN1_disj (i0 + 4) (i0 + 1) (by fin_cases i0 <;> decide) u4a hu4a u1a hu1a h
    have h1_le1 : (P2t (i0 + 1)).card ≤ 1 := hP2_1_avoid u1a hu1a fun z1 hz1 ez1 =>
      hConfB14 z1 hz1 z4a hz4a u1a hu1a u4a hu4a ez1 ea1 ea4
    have h2_le1 : (P2t (i0 + 2)).card ≤ 1 := hP2_2_avoid u4a hu4a fun z2 hz2 ez2 =>
      hConfB24 z2 hz2 z4a hz4a u1a hu1a u4a hu4a ez2 ea1 ea4
    have hcase_034 : P2.card = 4 → (P2t i0).card = 1 → (P2t (i0 + 3)).card = 1 → 40 ≤ Fintype.card W := by
      intro hP2_eq4 h0_eq1 h3_eq1
      have hp1_0 := hP1i_eq i0
      have he21_4_le := he21t_le_P1i (i0 + 4)
      have e41 : i0 + 4 + 1 = i0 := by fin_cases i0 <;> decide
      have e31 : i0 + 3 + 1 = i0 + 4 := by fin_cases i0 <;> decide
      have e42 : i0 + 4 + 2 = i0 + 1 := by fin_cases i0 <;> decide
      rw [e41] at he21_4_le
      have hes4 := he_t_sum (i0 + 4)
      have hes0 := he_t_sum i0
      have hes3 := he_t_sum (i0 + 3)
      have hfb0 := htype_free_bound i0
      have hfb3 := htype_free_bound (i0 + 3); rw [e31] at hfb3
      have hdist := hL3free_dist2 (i0 + 4); rw [e42] at hdist
      have hhit3 := he23t_le3 i0 (i0 + 3) (i0 + 4)
        (by fin_cases i0 <;> decide) (by fin_cases i0 <;> decide) (by fin_cases i0 <;> decide)
      omega
    rcases hne_pair4 with h4ne | h1ne
    · have h2_eq0 : (P2t (i0 + 2)).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro z2 hz2
        obtain ⟨v4, hv4N, ez2v4, _⟩ := hP2_2_pin z2 hz2
        obtain ⟨w', _, _, hN4⟩ := fin5_card_two_other (hN1_card (i0 + 4)) hu4a
        have hb_in : u4b ∈ ({u4a, w'} : Finset W) := hN4 ▸ hu4b
        simp only [mem_insert, mem_singleton] at hb_in
        have hN4' : N1 (i0 + 4) = {u4a, u4b} := by rw [hN4, hb_in.resolve_left h4ne.symm]
        rw [hN4', mem_insert, mem_singleton] at hv4N
        rcases hv4N with hv4 | hv4
        · rw [hv4] at ez2v4; exact hConfB24 z2 hz2 z4a hz4a u1a hu1a u4a hu4a ez2v4 ea1 ea4
        · rw [hv4] at ez2v4; exact hConfB24 z2 hz2 z4b hz4b u1b hu1b u4b hu4b ez2v4 eb1 eb4
      have hP2_eq4 : P2.card = 4 := by omega
      have h3_eq1 : (P2t (i0 + 3)).card = 1 := by omega
      have h0_or_1 : (P2t i0).card = 1 ∨ (P2t (i0 + 1)).card = 1 := by omega
      rcases h0_or_1 with h0_eq1 | h1_eq1
      · exact hcase_034 hP2_eq4 h0_eq1 h3_eq1
      · have hes4 := he_t_sum (i0 + 4)
        have hes1 := he_t_sum (i0 + 1)
        have hes3 := he_t_sum (i0 + 3)
        have hfb4 := htype_free_bound (i0 + 4)
        have hfb1 := htype_free_bound (i0 + 1)
        have hfb3 := htype_free_bound (i0 + 3)
        have e41 : i0 + 4 + 1 = i0 := by fin_cases i0 <;> decide
        have e11 : i0 + 1 + 1 = i0 + 2 := by fin_cases i0 <;> decide
        have e31 : i0 + 3 + 1 = i0 + 4 := by fin_cases i0 <;> decide
        rw [e41] at hfb4; rw [e11] at hfb1; rw [e31] at hfb3
        have hdist := hL3free_dist2 i0
        have hL3f3 := hL3f_cap4 (i0 + 4)
        have hhit3 := he23t_le3 (i0 + 1) (i0 + 3) (i0 + 4)
          (by fin_cases i0 <;> decide) (by fin_cases i0 <;> decide) (by fin_cases i0 <;> decide)
        omega
    · have h1_eq0 : (P2t (i0 + 1)).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro z1 hz1
        obtain ⟨v1, hv1N, ez1v1, _⟩ := hP2_1_pin z1 hz1
        obtain ⟨w', _, _, hN1⟩ := fin5_card_two_other (hN1_card (i0 + 1)) hu1a
        have hb_in : u1b ∈ ({u1a, w'} : Finset W) := hN1 ▸ hu1b
        simp only [mem_insert, mem_singleton] at hb_in
        have hN1' : N1 (i0 + 1) = {u1a, u1b} := by rw [hN1, hb_in.resolve_left h1ne.symm]
        rw [hN1', mem_insert, mem_singleton] at hv1N
        rcases hv1N with hv1 | hv1
        · rw [hv1] at ez1v1; exact hConfB14 z1 hz1 z4a hz4a u1a hu1a u4a hu4a ez1v1 ea1 ea4
        · rw [hv1] at ez1v1; exact hConfB14 z1 hz1 z4b hz4b u1b hu1b u4b hu4b ez1v1 eb1 eb4
      have hP2_eq4 : P2.card = 4 := by omega
      have h0_eq1 : (P2t i0).card = 1 := by omega
      have h3_or_2 : (P2t (i0 + 3)).card = 1 ∨ (P2t (i0 + 2)).card = 1 := by omega
      rcases h3_or_2 with h3_eq1 | h2_eq1
      · exact hcase_034 hP2_eq4 h0_eq1 h3_eq1
      · have hes4 := he_t_sum (i0 + 4)
        have hes2 := he_t_sum (i0 + 2)
        have hes0 := he_t_sum i0
        have hfb4 := htype_free_bound (i0 + 4)
        have hfb2 := htype_free_bound (i0 + 2)
        have hfb0 := htype_free_bound i0
        have e41 : i0 + 4 + 1 = i0 := by fin_cases i0 <;> decide
        have e21 : i0 + 2 + 1 = i0 + 3 := by fin_cases i0 <;> decide
        have e32 : i0 + 3 + 2 = i0 := by fin_cases i0 <;> decide
        rw [e41] at hfb4; rw [e21] at hfb2
        have hdist := hL3free_dist2 (i0 + 3); rw [e32] at hdist
        have hL3f0 := hL3f_cap4 (i0 + 1)
        have hhit3 := he23t_le3 i0 (i0 + 2) (i0 + 4)
          (by fin_cases i0 <;> decide) (by fin_cases i0 <;> decide) (by fin_cases i0 <;> decide)
        omega


private lemma subcase_par_edges_bound
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (c : Fin 5 → W) (hc_inj : Function.Injective c) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (N1 : Fin 5 → Finset W) (hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u)
    (hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (L2 L3 L3_hit L3_free P1 P2 : Finset W)
    (P2t P1i : Fin 5 → Finset W) (T : W → Finset (Fin 5))
    (e21t e23t : Fin 5 → ℕ)
    (hL2C : ∀ x ∈ L2, ∀ j : Fin 5, x ≠ c j)
    (hL2L1 : ∀ x ∈ L2, ∀ j u, u ∈ N1 j → x ≠ u)
    (hP2t_sub : ∀ t, P2t t ⊆ P2) (hP2_sub : P2 ⊆ L2)
    (hP2t_T : ∀ t x, x ∈ P2t t → T x = {t, t + 2})
    (hT_mem : ∀ x ∈ L2, ∀ i ∈ T x, ∃ u ∈ N1 i, H.Adj x u)
    (hcard_total : Fintype.card W = 15 + P1.card + P2.card + L3.card)
    (hL3_split : L3.card = L3_hit.card + L3_free.card)
    (hP12_sum : 2 * P2.card + P1.card = 26)
    (hP2_ge4 : 4 ≤ P2.card)
    (hP2_sum_t : P2.card = ∑ t : Fin 5, (P2t t).card)
    (hP2t_le2 : ∀ t : Fin 5, (P2t t).card ≤ 2)
    (he_t_sum : ∀ t : Fin 5, e21t t + e23t t = 2 * (P2t t).card)
    (he23t_le : ∀ t1 t2 : Fin 5, t1 ≠ t2 → e23t t1 + e23t t2 ≤ L3_hit.card)
    (htype_free_bound : ∀ t : Fin 5,
      e21t t ≤ 2 * e23t t + ∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i (t + 1)).card)
    (hL3free_dist2 : ∀ i : Fin 5,
      (∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i i).card) +
      (∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i (i + 2)).card) ≤ 2 * L3_free.card)
    (p : Fin 5) {x0 y0 x2 y2 : W}
    (hx0 : x0 ∈ N1 p) (hy0 : y0 ∈ N1 p) (hyx0 : y0 ≠ x0)
    (hx2 : x2 ∈ N1 (p + 2)) (hy2 : y2 ∈ N1 (p + 2)) (hyx2 : y2 ≠ x2)
    (hNp : N1 p = {x0, y0}) (hNp2 : N1 (p + 2) = {x2, y2})
    (ex : H.Adj x0 x2) (ey : H.Adj y0 y2) :
    40 ≤ Fintype.card W := by
  have hP2_2 : (P2t (p + 2)).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro z hz
    have hzL := hP2_sub (hP2t_sub (p + 2) hz); have hTz := hP2t_T (p + 2) z hz
    have e22 : p + 2 + 2 = p + 4 := by fin_cases p <;> decide
    obtain ⟨u2, hu2N, hzu2⟩ := hT_mem z hzL (p + 2) (by rw [hTz]; simp)
    obtain ⟨u4, hu4N, hzu4⟩ := hT_mem z hzL (p + 4) (by rw [hTz, e22]; simp)
    rw [hNp2, mem_insert, mem_singleton] at hu2N
    rcases hu2N with hu2 | hu2
    · rw [hu2] at hzu2
      exact c8_L1_excl_b2 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 p
        (hL2C z hzL) (hL2L1 z hzL) hy0 hy2 hx2 hyx2.symm hu4N ey hzu2.symm hzu4
    · rw [hu2] at hzu2
      exact c8_L1_excl_b2 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 p
        (hL2C z hzL) (hL2L1 z hzL) hx0 hx2 hy2 hyx2 hu4N ex hzu2.symm hzu4
  have hP2_3 : (P2t (p + 3)).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro z hz
    have hzL := hP2_sub (hP2t_sub (p + 3) hz); have hTz := hP2t_T (p + 3) z hz
    have e32 : p + 3 + 2 = p := by fin_cases p <;> decide
    obtain ⟨u3, hu3N, hzu3⟩ := hT_mem z hzL (p + 3) (by rw [hTz]; simp)
    obtain ⟨u0, hu0N, hzu0⟩ := hT_mem z hzL p (by rw [hTz, e32]; simp)
    rw [hNp, mem_insert, mem_singleton] at hu0N
    rcases hu0N with hu0 | hu0
    · rw [hu0] at hzu0
      exact c8_L1_excl_b0 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 p
        (hL2C z hzL) (hL2L1 z hzL) hy0 hy2 hx0 hyx0.symm hu3N ey hzu0.symm hzu3
    · rw [hu0] at hzu0
      exact c8_L1_excl_b0 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 p
        (hL2C z hzL) (hL2L1 z hzL) hx0 hx2 hy0 hyx0 hu3N ex hzu0.symm hzu3
  have hP2_0 : (P2t p).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro z hz
    have hzL := hP2_sub (hP2t_sub p hz); have hTz := hP2t_T p z hz
    obtain ⟨u0, hu0N, hzu0⟩ := hT_mem z hzL p (by rw [hTz]; simp)
    obtain ⟨u2, hu2N, hzu2⟩ := hT_mem z hzL (p + 2) (by rw [hTz]; simp)
    rw [hNp, mem_insert, mem_singleton] at hu0N
    rw [hNp2, mem_insert, mem_singleton] at hu2N
    rcases hu0N with hu0 | hu0 <;> rcases hu2N with hu2 | hu2
    · rw [hu0] at hzu0; rw [hu2] at hzu2; exact htri z x0 x2 hzu0 ex hzu2.symm
    · rw [hu0] at hzu0; rw [hu2] at hzu2
      exact c8_par_cross c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 p
        (hL2C z hzL) (hL2L1 z hzL) hx0 hy0 hyx0 hx2 hy2 hyx2 ex ey hzu0 hzu2
    · rw [hu0] at hzu0; rw [hu2] at hzu2
      exact c8_par_cross c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 p
        (hL2C z hzL) (hL2L1 z hzL) hy0 hx0 hyx0.symm hy2 hx2 hyx2.symm ey ex hzu0 hzu2
    · rw [hu0] at hzu0; rw [hu2] at hzu2; exact htri z y0 y2 hzu0 ey hzu2.symm
  have hsum5 : P2.card = (P2t p).card + (P2t (p + 1)).card + (P2t (p + 2)).card +
      (P2t (p + 3)).card + (P2t (p + 4)).card := by
    rw [hP2_sum_t]; exact fin5_sum5 (fun t => (P2t t).card) p
  have h1_le := hP2t_le2 (p + 1); have h4_le := hP2t_le2 (p + 4)
  have hfb1 := htype_free_bound (p + 1); have hfb4 := htype_free_bound (p + 4)
  have he1 := he_t_sum (p + 1); have he4 := he_t_sum (p + 4)
  have hdist := hL3free_dist2 p
  have hp41 : p + 4 + 1 = p := by fin_cases p <;> decide
  have hp11 : p + 1 + 1 = p + 2 := by fin_cases p <;> decide
  rw [hp41] at hfb4; rw [hp11] at hfb1
  have hhit2 := he23t_le (p + 1) (p + 4) (by fin_cases p <;> decide)
  omega


private lemma diam4_of_c5_partition
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (c : Fin 5 → W) (hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)))
    (C : Finset W) (hC_eq : C = Finset.univ.image c) (hc_mem : ∀ i : Fin 5, c i ∈ C)
    (N1 : Fin 5 → Finset W) (hN1_eq : ∀ i, N1 i = H.neighborFinset (c i) \ C)
    (hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v)
    (L1 L2 L3 P1 P2 : Finset W)
    (hL1_mem_N1 : ∀ u ∈ L1, ∃ i, u ∈ N1 i)
    (hN1_sub_L1 : ∀ i : Fin 5, N1 i ⊆ L1)
    (hL2_eq : L2 = (Finset.univ \ (C ∪ L1)).filter (fun x => (H.neighborFinset x ∩ L1).Nonempty))
    (hL3_eq : L3 = Finset.univ \ (C ∪ L1 ∪ L2))
    (hL2_notC : ∀ x ∈ L2, x ∉ C)
    (hL3_notC : ∀ z ∈ L3, z ∉ C) (hL3_notL1 : ∀ z ∈ L3, z ∉ L1)
    (hL2_no_C_adj : ∀ x ∈ L2, ∀ i : Fin 5, ¬ H.Adj x (c i))
    (hL3_no_C_adj : ∀ z ∈ L3, ∀ i : Fin 5, ¬ H.Adj z (c i))
    (hL3_no_L1_adj : ∀ z ∈ L3, ∀ u ∈ L1, ¬ H.Adj z u)
    (hL1_deg_le_one : ∀ u ∈ L1, (H.neighborFinset u ∩ L1).card ≤ 1)
    (T : W → Finset (Fin 5))
    (hT_eq : ∀ x, T x = Finset.univ.filter (fun i => (H.neighborFinset x ∩ N1 i).Nonempty))
    (hP1_eq : P1 = L2.filter (fun x => (H.neighborFinset x ∩ L1).card = 1))
    (hP2_eq : P2 = L2.filter (fun x => (H.neighborFinset x ∩ L1).card = 2))
    (hP2_pos_of_empty : P1 = ∅ → 0 < P2.card)
    (hP1_type : ∀ y ∈ P1, ∃ j : Fin 5, T y = {j})
    (hP2_type : ∀ x ∈ P2, ∃ t : Fin 5, T x = {t, t + 2})
    (hRuleA : ∀ x ∈ L2, ∀ y ∈ L2, H.Adj x y → ∀ i ∈ T x, ∀ j ∈ T y, j ≠ i + 2 ∧ j ≠ i + 3)
    (hRuleC : ∀ z, z ∉ C → z ∉ L1 → ∀ x ∈ L2, ∀ y ∈ L2, x ≠ y → H.Adj z x → H.Adj z y →
      ∀ i ∈ T x, ∀ j ∈ T y, j ≠ i + 2 ∧ j ≠ i + 3)
    (hP2_nbr_L2 : ∀ x ∈ P2, ∀ t : Fin 5, T x = {t, t + 2} → ∀ y ∈ L2, H.Adj x y → y ∈ P1 ∧ T y = {t + 1}) :
    ∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length := by
  subst hC_eq; subst hL2_eq; subst hL3_eq; subst hP1_eq; subst hP2_eq
  have hN1_mem : ∀ i w, H.Adj (c i) w → w ∉ Finset.univ.image c → w ∈ N1 i := fun i w h1 h2 => by
    rw [hN1_eq i]; exact mem_sdiff.mpr ⟨(H.mem_neighborFinset _ _).mpr h1, h2⟩
  have hT_mk : ∀ x i u, H.Adj x u → u ∈ N1 i → i ∈ T x := fun x i u h1 h2 => by
    rw [hT_eq x]; exact mem_filter.mpr ⟨mem_univ i, ⟨u, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr h1, h2⟩⟩⟩
  by_cases hP1ne : (Finset.filter (fun x => (H.neighborFinset x ∩ L1).card = 1)
      (Finset.filter (fun x => (H.neighborFinset x ∩ L1).Nonempty) (Finset.univ \ (Finset.univ.image c ∪ L1)))).Nonempty
  · obtain ⟨y, hy⟩ := hP1ne
    have hyL2 := (mem_filter.mp hy).1
    obtain ⟨v, hv⟩ := card_eq_one.mp (mem_filter.mp hy).2
    have hvmem : v ∈ H.neighborFinset y ∩ L1 := hv ▸ mem_singleton_self v
    obtain ⟨j, hvj⟩ := hL1_mem_N1 v (mem_inter.mp hvmem).2
    have hTy : T y = {j} := by
      obtain ⟨j', hj'⟩ := hP1_type y hy
      have hmem : j ∈ T y := hT_mk y j v ((H.mem_neighborFinset _ _).mp (mem_inter.mp hvmem).1) hvj
      rw [hj', mem_singleton] at hmem; rw [hj', hmem]
    have hi_ex : ∃ i : Fin 5, (i = j + 2 ∨ i = j + 3) ∧ ∀ u ∈ N1 i, ¬ H.Adj u v := by
      by_cases h2 : ∃ u ∈ N1 (j + 2), H.Adj u v
      · obtain ⟨u2, hu2, hu2v⟩ := h2
        refine ⟨j + 3, Or.inr rfl, fun u3 hu3 hu3v => ?_⟩
        have hne := hN1_disj (j + 2) (j + 3) (by fin_cases j <;> decide) u2 hu2 u3 hu3
        have h1 := hL1_deg_le_one v (mem_inter.mp hvmem).2
        have h2card : 2 ≤ (H.neighborFinset v ∩ L1).card := by
          have hsub : ({u2, u3} : Finset W) ⊆ H.neighborFinset v ∩ L1 := by
            intro w hw; rcases mem_insert.mp hw with rfl | hw
            · exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hu2v.symm, hN1_sub_L1 _ hu2⟩
            · rw [mem_singleton.mp hw]; exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hu3v.symm, hN1_sub_L1 _ hu3⟩
          calc 2 = ({u2, u3} : Finset W).card := (card_pair hne).symm
            _ ≤ _ := card_le_card hsub
        omega
      · push Not at h2; exact ⟨j + 2, Or.inl rfl, h2⟩
    obtain ⟨i, hi_dist, hi_nadj⟩ := hi_ex
    refine ⟨c i, y, fun p => ?_⟩
    by_contra hlt; push Not at hlt
    match p with
    | .nil => exact hL2_notC _ hyL2 (hc_mem i)
    | .cons e1 .nil => exact hL2_no_C_adj y hyL2 i e1.symm
    | .cons e1 (.cons e2 .nil) =>
      rename_i p1
      have hp1_notC : p1 ∉ Finset.univ.image c := fun h => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp h; exact hL2_no_C_adj y hyL2 k e2.symm
      have hp1N1 : p1 ∈ N1 i := hN1_mem i p1 e1 hp1_notC
      have hp1_in : p1 ∈ H.neighborFinset y ∩ L1 :=
        mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e2.symm, hN1_sub_L1 i hp1N1⟩
      rw [hv, mem_singleton] at hp1_in; subst hp1_in
      exact hN1_disj i j (by rcases hi_dist with rfl | rfl <;> fin_cases j <;> decide) p1 hp1N1 p1 hvj rfl
    | .cons e1 (.cons e2 (.cons e3 .nil)) =>
      rename_i p1 p2
      by_cases hp1C : p1 ∈ Finset.univ.image c
      · obtain ⟨k, _, rfl⟩ := mem_image.mp hp1C
        have hk : k = i + 1 ∨ k = i + 4 := fin5_no_chord htri hc_adj e1
        have hp2_notC : p2 ∉ Finset.univ.image c := fun h => by
          obtain ⟨m, _, rfl⟩ := mem_image.mp h; exact hL2_no_C_adj y hyL2 m e3.symm
        have hp2N1 : p2 ∈ N1 k := hN1_mem k p2 e2 hp2_notC
        have hp2_in : p2 ∈ H.neighborFinset y ∩ L1 :=
          mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e3.symm, hN1_sub_L1 k hp2N1⟩
        rw [hv, mem_singleton] at hp2_in; subst hp2_in
        exact hN1_disj k j (by rcases hi_dist with rfl | rfl <;> rcases hk with rfl | rfl <;> fin_cases j <;> decide)
          p2 hp2N1 p2 hvj rfl
      · have hp1N1 : p1 ∈ N1 i := hN1_mem i p1 e1 hp1C
        have hp2_notC : p2 ∉ Finset.univ.image c := fun h => by
          obtain ⟨m, _, rfl⟩ := mem_image.mp h; exact hL2_no_C_adj y hyL2 m e3.symm
        by_cases hp2L1 : p2 ∈ L1
        · have hp2_in : p2 ∈ H.neighborFinset y ∩ L1 :=
            mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e3.symm, hp2L1⟩
          rw [hv, mem_singleton] at hp2_in; subst hp2_in; exact hi_nadj p1 hp1N1 e2
        · have hp2L2 : p2 ∈ (Finset.univ \ (Finset.univ.image c ∪ L1)).filter (fun x => (H.neighborFinset x ∩ L1).Nonempty) :=
            mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p2, fun h => by
              rcases mem_union.mp h with h | h <;> contradiction⟩,
              ⟨p1, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e2.symm, hN1_sub_L1 i hp1N1⟩⟩⟩
          have hiT : i ∈ T p2 := hT_mk p2 i p1 e2.symm hp1N1
          have hrc := hRuleA p2 hp2L2 y hyL2 e3 i hiT j (by rw [hTy]; simp)
          rcases hi_dist with rfl | rfl
          · exact hrc.2 (by fin_cases j <;> decide)
          · exact hrc.1 (by fin_cases j <;> decide)
    | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp [Walk.length_cons] at hlt; omega
  · rw [not_nonempty_iff_eq_empty] at hP1ne
    obtain ⟨x, hx⟩ := card_pos.mp (hP2_pos_of_empty hP1ne)
    have hxL2 := (mem_filter.mp hx).1
    obtain ⟨t, hTx⟩ := hP2_type x hx
    let L2' := (Finset.univ \ (Finset.univ.image c ∪ L1)).filter (fun x => (H.neighborFinset x ∩ L1).Nonempty)
    let L3' := Finset.univ \ (Finset.univ.image c ∪ L1 ∪ L2')
    have hxL3_pos : 0 < (H.neighborFinset x ∩ L3').card := by
      have hdisj : Disjoint (H.neighborFinset x ∩ L1) (H.neighborFinset x ∩ L3') := by
        rw [Finset.disjoint_right]; intro z hz h1; exact hL3_notL1 z (mem_inter.mp hz).2 (mem_inter.mp h1).2
      have hun : (H.neighborFinset x ∩ L1) ∪ (H.neighborFinset x ∩ L3') = H.neighborFinset x := by
        ext w
        constructor
        · intro hw; rcases mem_union.mp hw with h | h <;> exact (mem_inter.mp h).1
        · intro hw
          have hxw : H.Adj x w := (H.mem_neighborFinset _ _).mp hw
          by_cases hwL1 : w ∈ L1
          · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwL1⟩)
          · refine mem_union_right _ (mem_inter.mpr ⟨hw, mem_sdiff.mpr ⟨mem_univ w, fun h => ?_⟩⟩)
            rcases mem_union.mp h with hCL1 | hwL2
            · rcases mem_union.mp hCL1 with hwC | hwL1'
              · obtain ⟨k, _, rfl⟩ := mem_image.mp hwC; exact hL2_no_C_adj x hxL2 k hxw
              · exact hwL1 hwL1'
            · have ⟨hwP1, _⟩ := hP2_nbr_L2 x hx t hTx w hwL2 hxw
              rw [hP1ne] at hwP1; exact notMem_empty w hwP1
      have hc := congrArg Finset.card hun
      rw [card_union_of_disjoint hdisj, (mem_filter.mp hx).2, card_neighborFinset_eq_degree, h4 x] at hc
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hxL3_pos
    have hxz : H.Adj x z := (H.mem_neighborFinset _ _).mp (mem_inter.mp hz).1
    have hzL3 : z ∈ L3' := (mem_inter.mp hz).2
    refine ⟨c (t + 3), z, fun p => ?_⟩
    by_contra hlt; push Not at hlt
    match p with
    | .nil => exact hL3_notC _ hzL3 (hc_mem _)
    | .cons e1 .nil => exact hL3_no_C_adj z hzL3 _ e1.symm
    | .cons e1 (.cons e2 .nil) =>
      rename_i p1
      by_cases hp1C : p1 ∈ Finset.univ.image c
      · obtain ⟨k, _, rfl⟩ := mem_image.mp hp1C; exact hL3_no_C_adj z hzL3 k e2.symm
      · exact hL3_no_L1_adj z hzL3 p1 (hN1_sub_L1 _ (hN1_mem _ p1 e1 hp1C)) e2.symm
    | .cons e1 (.cons e2 (.cons e3 .nil)) =>
      rename_i p1 p2
      have hp2_notC : p2 ∉ Finset.univ.image c := fun h => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp h; exact hL3_no_C_adj z hzL3 k e3.symm
      have hp2_notL1 : p2 ∉ L1 := fun h => hL3_no_L1_adj z hzL3 p2 h e3.symm
      have hp1_notC : p1 ∉ Finset.univ.image c := fun h => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp h
        exact hp2_notL1 (hN1_sub_L1 k (hN1_mem k p2 e2 hp2_notC))
      have hp1N1 : p1 ∈ N1 (t + 3) := hN1_mem (t + 3) p1 e1 hp1_notC
      have hp2L2 : p2 ∈ L2' := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p2, fun h => by
        rcases mem_union.mp h with h | h <;> contradiction⟩,
        ⟨p1, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e2.symm, hN1_sub_L1 _ hp1N1⟩⟩⟩
      have hp2_t3 : t + 3 ∈ T p2 := hT_mk p2 (t + 3) p1 e2.symm hp1N1
      have hp2_nex : p2 ≠ x := fun h => by
        rw [h, hTx] at hp2_t3; simp only [mem_insert, mem_singleton] at hp2_t3
        rcases hp2_t3 with h1 | h1 <;> fin_cases t <;> simp at h1
      have hrc := hRuleC z (hL3_notC z hzL3) (hL3_notL1 z hzL3) x hxL2 p2 hp2L2 hp2_nex.symm
        hxz.symm e3.symm t (by rw [hTx]; simp) (t + 3) hp2_t3
      exact hrc.2 rfl
    | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp [Walk.length_cons] at hlt; omega

/-- Core theorem: Every finite 4-regular, triangle-free, `C₄`-free, `C₈`-free graph containing
a `C₅` has at least 40 vertices and diameter at least 4. -/
theorem forty_and_diam4_of_girth5_c5_no_c8
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8)
    (hc5 : cycleGraph 5 ⊑ H) :
    40 ≤ Fintype.card W ∧ (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) := by
  classical
  obtain ⟨c, hc_inj, hc_adj⟩ := fin5_cycle_adj hc5
  have hc_adj' : ∀ i : Fin 5, H.Adj (c i) (c (i + 4)) := fun i => by
    have e : i + 4 + 1 = i := by fin_cases i <;> decide
    simpa [e] using (hc_adj (i + 4)).symm
  let C : Finset W := Finset.univ.image c
  have hC_card : C.card = 5 := by
    rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
  have hc_mem : ∀ i : Fin 5, c i ∈ C := fun i => mem_image_of_mem c (mem_univ i)
  let N1 : Fin 5 → Finset W := fun i => H.neighborFinset (c i) \ C
  have hN1_adj : ∀ i u, u ∈ N1 i → H.Adj (c i) u := fun i u hu =>
    (H.mem_neighborFinset _ _).mp (mem_sdiff.mp hu).1
  have hN1_notC_mem : ∀ i u, u ∈ N1 i → u ∉ C := fun i u hu => (mem_sdiff.mp hu).2
  have hN1_notC : ∀ i u, u ∈ N1 i → ∀ j, u ≠ c j := fun i u hu j h => hN1_notC_mem i u hu (h ▸ hc_mem j)
  have hN1_card : ∀ i : Fin 5, (N1 i).card = 2 := by
    intro i
    have hinter : H.neighborFinset (c i) ∩ C = {c (i + 1), c (i + 4)} := by
      ext w; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hadj, hwC⟩
        obtain ⟨j, _, rfl⟩ := mem_image.mp hwC
        rcases fin5_no_chord htri hc_adj hadj with rfl | rfl
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨hc_adj i, hc_mem _⟩
        · exact ⟨hc_adj' i, hc_mem _⟩
    have hne14 : c (i + 1) ≠ c (i + 4) := fun h => by
      have := hc_inj h; fin_cases i <;> simp at this
    have hsub := card_sdiff_eq_of_inter (H.neighborFinset (c i)) C
    rw [hinter, card_pair hne14, card_neighborFinset_eq_degree, h4 (c i)] at hsub
    dsimp [N1]; omega
  have hN1_disj_set : ∀ i j : Fin 5, i ≠ j → Disjoint (N1 i) (N1 j) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro u hui huj
    have h1 := hN1_adj i u hui; have h2 := hN1_adj j u huj
    rcases fin5_adj_cases i j with rfl | rfl | rfl | rfl | rfl
    · exact hij rfl
    · exact htri (c i) (c (i + 1)) u (hc_adj i) h2 h1.symm
    · have e : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      have h12 : H.Adj (c (i + 1)) (c (i + 2)) := e ▸ hc_adj (i + 1)
      rcases hc4 (c i) (c (i + 1)) (c (i + 2)) u (hc_adj i) h12 h2 h1.symm with h | h
      · have := hc_inj h; fin_cases i <;> simp at this
      · exact hN1_notC_mem i u hui (h ▸ hc_mem (i + 1))
    · have e : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      have h34 : H.Adj (c (i + 3)) (c (i + 4)) := e ▸ hc_adj (i + 3)
      rcases hc4 (c i) (c (i + 4)) (c (i + 3)) u (hc_adj' i) h34.symm h2 h1.symm with h | h
      · have := hc_inj h; fin_cases i <;> simp at this
      · exact hN1_notC_mem i u hui (h ▸ hc_mem (i + 4))
    · exact htri (c i) (c (i + 4)) u (hc_adj' i) h2 h1.symm
  have hN1_disj : ∀ i j : Fin 5, i ≠ j → ∀ u ∈ N1 i, ∀ v ∈ N1 j, u ≠ v :=
    fun i j hij u hu v hv huv => Finset.disjoint_left.mp (hN1_disj_set i j hij) hu (huv ▸ hv)
  let L1 : Finset W := Finset.univ.biUnion N1
  have hL1_card : L1.card = 10 := by
    rw [card_biUnion (fun i _ j _ hij => hN1_disj_set i j hij)]; simp [hN1_card]
  have hCL1_disj : Disjoint C L1 := by
    rw [Finset.disjoint_right]; intro u hu
    obtain ⟨i, _, hui⟩ := mem_biUnion.mp hu; exact hN1_notC_mem i u hui
  have hL1_mem_N1 : ∀ u ∈ L1, ∃ i : Fin 5, u ∈ N1 i := fun u hu => by
    obtain ⟨i, _, hui⟩ := mem_biUnion.mp hu; exact ⟨i, hui⟩
  have hN1_sub_L1 : ∀ i : Fin 5, N1 i ⊆ L1 := fun i u hu => mem_biUnion.mpr ⟨i, mem_univ i, hu⟩
  have hL1_unique_C : ∀ i u, u ∈ N1 i → H.neighborFinset u ∩ C = {c i} := by
    intro i u hu; ext w; simp only [mem_inter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨huw, hwC⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hwC
      by_contra hne
      have huj : u ∈ N1 j := mem_sdiff.mpr ⟨(H.mem_neighborFinset _ _).mpr huw.symm, hN1_notC_mem i u hu⟩
      exact hN1_disj i j (fun h => hne (congrArg c h.symm)) u hu u huj rfl
    · rintro rfl; exact ⟨(hN1_adj i u hu).symm, hc_mem i⟩
  let L2 : Finset W := (Finset.univ \ (C ∪ L1)).filter (fun x => (H.neighborFinset x ∩ L1).Nonempty)
  let L3 : Finset W := Finset.univ \ (C ∪ L1 ∪ L2)
  have hL2_notC : ∀ x ∈ L2, x ∉ C := fun x hx h => (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_union_left _ h)
  have hL2_notL1 : ∀ x ∈ L2, x ∉ L1 := fun x hx h => (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_union_right _ h)
  have hL2C : ∀ x ∈ L2, ∀ j, x ≠ c j := fun x hx j h => hL2_notC x hx (h ▸ hc_mem j)
  have hL2L1 : ∀ x ∈ L2, ∀ j u, u ∈ N1 j → x ≠ u := fun x hx j u hu h => hL2_notL1 x hx (h ▸ hN1_sub_L1 j hu)
  have hL3_notC : ∀ z ∈ L3, z ∉ C := fun z hz h => (mem_sdiff.mp hz).2 (mem_union_left _ (mem_union_left _ h))
  have hL3_notL1 : ∀ z ∈ L3, z ∉ L1 := fun z hz h => (mem_sdiff.mp hz).2 (mem_union_left _ (mem_union_right _ h))
  have hL3_notL2 : ∀ z ∈ L3, z ∉ L2 := fun z hz h => (mem_sdiff.mp hz).2 (mem_union_right _ h)
  have hL2_no_C_adj : ∀ x ∈ L2, ∀ i : Fin 5, ¬ H.Adj x (c i) := fun x hx i hxc =>
    hL2_notL1 x hx (hN1_sub_L1 i (mem_sdiff.mpr ⟨(H.mem_neighborFinset _ _).mpr hxc.symm, hL2_notC x hx⟩))
  have hL3_no_C_adj : ∀ z ∈ L3, ∀ i : Fin 5, ¬ H.Adj z (c i) := fun z hz i hzc =>
    hL3_notL1 z hz (hN1_sub_L1 i (mem_sdiff.mpr ⟨(H.mem_neighborFinset _ _).mpr hzc.symm, hL3_notC z hz⟩))
  have hL3_no_L1_adj : ∀ z ∈ L3, ∀ u ∈ L1, ¬ H.Adj z u := fun z hz u hu hzu =>
    hL3_notL2 z hz (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, fun h => by
      rcases mem_union.mp h with hC | hL1
      · exact hL3_notC z hz hC
      · exact hL3_notL1 z hz hL1⟩, ⟨u, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hzu, hu⟩⟩⟩)
  have hL1_nbr_split : ∀ u ∈ L1,
      (H.neighborFinset u ∩ L1).card + (H.neighborFinset u ∩ L2).card = 3 := by
    intro u hu
    obtain ⟨i, hui⟩ := hL1_mem_N1 u hu
    have hdisj1 : Disjoint (H.neighborFinset u ∩ C) (H.neighborFinset u ∩ L1) :=
      Disjoint.mono inter_subset_right inter_subset_right hCL1_disj
    have hdisj2 : Disjoint ((H.neighborFinset u ∩ C) ∪ (H.neighborFinset u ∩ L1)) (H.neighborFinset u ∩ L2) := by
      rw [Finset.disjoint_right]; intro x hx hCU
      rcases mem_union.mp hCU with hC | hL1
      · exact hL2_notC x (mem_inter.mp hx).2 (mem_inter.mp hC).2
      · exact hL2_notL1 x (mem_inter.mp hx).2 (mem_inter.mp hL1).2
    have hun : (H.neighborFinset u ∩ C) ∪ (H.neighborFinset u ∩ L1) ∪ (H.neighborFinset u ∩ L2) =
        H.neighborFinset u := by
      ext w
      constructor
      · intro hw; rcases mem_union.mp hw with h1 | h2
        · rcases mem_union.mp h1 with hC | hL1 <;> exact (mem_inter.mp (by assumption)).1
        · exact (mem_inter.mp h2).1
      · intro hw
        have huw : H.Adj u w := (H.mem_neighborFinset _ _).mp hw
        by_cases hwC : w ∈ C
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hw, hwC⟩))
        · by_cases hwL1 : w ∈ L1
          · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hw, hwL1⟩))
          · refine mem_union_right _ (mem_inter.mpr ⟨hw, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, ?_⟩, ?_⟩⟩)
            · intro h; rcases mem_union.mp h with h | h <;> contradiction
            · exact ⟨u, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr huw.symm, hu⟩⟩
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
      hL1_unique_C i u hui, card_singleton, card_neighborFinset_eq_degree, h4 u] at hc
    omega
  have hcard_total_L2 : Fintype.card W = 15 + L2.card + L3.card := by
    have hdisj2 : Disjoint (C ∪ L1) L2 := by
      rw [Finset.disjoint_right]; intro x hx h; exact (mem_sdiff.mp (mem_filter.mp hx).1).2 h
    have hdisj3 : Disjoint (C ∪ L1 ∪ L2) L3 := disjoint_sdiff
    have hun : (C ∪ L1 ∪ L2) ∪ L3 = Finset.univ := union_sdiff_of_subset (subset_univ _)
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj3, card_union_of_disjoint hdisj2,
      card_union_of_disjoint hCL1_disj, hC_card, hL1_card, card_univ] at hc
    omega
  -- L1 structure
  have hL1_edge_diag : ∀ i j u v, u ∈ N1 i → v ∈ N1 j → H.Adj u v → j = i + 2 ∨ j = i + 3 := by
    intro i j u v hu hv huv
    rcases fin5_adj_cases i j with h | h | h | h | h
    · rw [h] at hv; exfalso; exact htri (c i) u v (hN1_adj i u hu) huv (hN1_adj i v hv).symm
    · subst h; exfalso
      rcases hc4 (c i) u v (c (i + 1)) (hN1_adj i u hu) huv (hN1_adj _ v hv).symm (hc_adj i).symm with h | h
      · exact hN1_notC_mem (i + 1) v hv (h ▸ hc_mem i)
      · exact hN1_notC_mem i u hu (h ▸ hc_mem (i + 1))
    · left; exact h
    · right; exact h
    · subst h; exfalso
      rcases hc4 (c i) u v (c (i + 4)) (hN1_adj i u hu) huv (hN1_adj _ v hv).symm (hc_adj' i).symm with h | h
      · exact hN1_notC_mem (i + 4) v hv (h ▸ hc_mem i)
      · exact hN1_notC_mem i u hu (h ▸ hc_mem (i + 4))
  have hL1_deg_le_one : ∀ u ∈ L1, (H.neighborFinset u ∩ L1).card ≤ 1 := by
    intro v hvL1
    obtain ⟨i, hvi⟩ := hL1_mem_N1 v hvL1
    by_contra hgt; push Not at hgt
    obtain ⟨u1, hu1, u2, hu2, hne12⟩ := one_lt_card.mp hgt
    have hv1 : H.Adj v u1 := (H.mem_neighborFinset _ _).mp (mem_inter.mp hu1).1
    have hv2 : H.Adj v u2 := (H.mem_neighborFinset _ _).mp (mem_inter.mp hu2).1
    obtain ⟨j1, hj1⟩ := hL1_mem_N1 u1 (mem_inter.mp hu1).2
    obtain ⟨j2, hj2⟩ := hL1_mem_N1 u2 (mem_inter.mp hu2).2
    have hd1 := hL1_edge_diag i j1 v u1 hvi hj1 hv1
    have hd2 := hL1_edge_diag i j2 v u2 hvi hj2 hv2
    by_cases hjeq : j1 = j2
    · subst hjeq
      rcases hc4 v u1 (c j1) u2 hv1 (hN1_adj j1 u1 hj1).symm (hN1_adj j1 u2 hj2) hv2.symm with h | h
      · exact hN1_notC_mem i v hvi (h ▸ hc_mem j1)
      · exact hne12 h
    · rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl
      · exact hjeq rfl
      · exact c8_L1_deg2 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i hvi hj1 hj2 hv1 hv2
      · exact c8_L1_deg2 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i hvi hj2 hj1 hv2 hv1
      · exact hjeq rfl
  obtain ⟨i0, hi0_all⟩ := l1_common_index H c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hL1_edge_diag hno8
  let E1 : ℕ := ∑ u ∈ L1, (H.neighborFinset u ∩ L1).card
  have hE1_eq : E1 = 2 * ∑ u ∈ N1 i0, (H.neighborFinset u ∩ L1).card := by
    let R := L1 \ N1 i0
    have hsplit : E1 = (∑ u ∈ N1 i0, (H.neighborFinset u ∩ L1).card) +
        (∑ u ∈ R, (H.neighborFinset u ∩ L1).card) := by
      dsimp [E1, R]; rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (hN1_sub_L1 i0)]
    have hno_in_i0 : ∀ u ∈ N1 i0, H.neighborFinset u ∩ L1 = H.neighborFinset u ∩ R := by
      intro u hu; ext v; simp only [mem_inter, mem_neighborFinset, R, mem_sdiff]
      constructor
      · rintro ⟨huv, hvL⟩
        refine ⟨huv, hvL, fun hvi0 => ?_⟩
        exact absurd (hL1_edge_diag i0 i0 u v hu hvi0 huv) (by fin_cases i0 <;> decide)
      · rintro ⟨huv, hvL, _⟩; exact ⟨huv, hvL⟩
    have hno_in_R : ∀ v ∈ R, H.neighborFinset v ∩ L1 = H.neighborFinset v ∩ N1 i0 := by
      intro v hv; ext u; simp only [mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hvu, huL⟩
        exact ⟨hvu, (hi0_all v (mem_sdiff.mp hv).1 u huL hvu).resolve_left (mem_sdiff.mp hv).2⟩
      · rintro ⟨hvu, hui0⟩; exact ⟨hvu, hN1_sub_L1 i0 hui0⟩
    have hswap : ∑ v ∈ R, (H.neighborFinset v ∩ L1).card =
        ∑ u ∈ N1 i0, (H.neighborFinset u ∩ L1).card := by
      calc ∑ v ∈ R, (H.neighborFinset v ∩ L1).card
          = ∑ v ∈ R, (H.neighborFinset v ∩ N1 i0).card := sum_congr rfl fun v hv => by rw [hno_in_R v hv]
        _ = ∑ u ∈ N1 i0, (H.neighborFinset u ∩ R).card := double_count_adj H R (N1 i0)
        _ = ∑ u ∈ N1 i0, (H.neighborFinset u ∩ L1).card := sum_congr rfl fun u hu => by rw [hno_in_i0 u hu]
    omega
  have hE1_le4 : E1 ≤ 4 := by
    have hsum : ∑ u ∈ N1 i0, (H.neighborFinset u ∩ L1).card ≤ 2 := by
      calc ∑ u ∈ N1 i0, (H.neighborFinset u ∩ L1).card
          ≤ ∑ _u ∈ N1 i0, 1 := sum_le_sum fun u hu => hL1_deg_le_one u (hN1_sub_L1 i0 hu)
        _ = 2 := by simp [hN1_card i0]
    omega
  have hL1L2_sum : ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card + E1 = 30 := by
    have h := sum_add_distrib (s := L1)
      (f := fun u => (H.neighborFinset u ∩ L1).card) (g := fun u => (H.neighborFinset u ∩ L2).card)
    have h30 : ∑ u ∈ L1, ((H.neighborFinset u ∩ L1).card + (H.neighborFinset u ∩ L2).card) = 30 := by
      rw [sum_congr rfl hL1_nbr_split, sum_const, smul_eq_mul, hL1_card]
    dsimp [E1]; omega
  -- L2 = P1 U P2
  let T : W → Finset (Fin 5) := fun x => Finset.univ.filter (fun i => (H.neighborFinset x ∩ N1 i).Nonempty)
  have hT_mem : ∀ x ∈ L2, ∀ i, i ∈ T x → ∃ u ∈ N1 i, H.Adj x u := fun x _ i hi => by
    obtain ⟨u, hu⟩ := (mem_filter.mp hi).2
    exact ⟨u, (mem_inter.mp hu).2, (H.mem_neighborFinset _ _).mp (mem_inter.mp hu).1⟩
  have hL2_per_N1_le1 : ∀ x ∈ L2, ∀ i : Fin 5, (H.neighborFinset x ∩ N1 i).card ≤ 1 := by
    intro x hx i; by_contra hgt; push Not at hgt
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := one_lt_card.mp hgt
    rcases hc4 (c i) u1 x u2
        (hN1_adj i u1 (mem_inter.mp hu1).2) ((H.mem_neighborFinset _ _).mp (mem_inter.mp hu1).1).symm
        ((H.mem_neighborFinset _ _).mp (mem_inter.mp hu2).1) (hN1_adj i u2 (mem_inter.mp hu2).2).symm with h | h
    · exact hL2_notC x hx (h ▸ hc_mem i)
    · exact hne h
  have hL2_deg_eq_T : ∀ x ∈ L2, (H.neighborFinset x ∩ L1).card = (T x).card := by
    intro x hx
    have hpart : H.neighborFinset x ∩ L1 = Finset.univ.biUnion (fun i : Fin 5 => H.neighborFinset x ∩ N1 i) := by
      ext u; simp [L1, mem_inter, mem_biUnion]
    rw [hpart, card_biUnion (fun i _ j _ hij =>
      Disjoint.mono inter_subset_right inter_subset_right (hN1_disj_set i j hij))]
    have hterm : ∀ i : Fin 5, (H.neighborFinset x ∩ N1 i).card = if i ∈ T x then 1 else 0 := by
      intro i
      by_cases hne : (H.neighborFinset x ∩ N1 i).Nonempty
      · have h1 := hL2_per_N1_le1 x hx i; have hpos := card_pos.mpr hne; simp [T, hne]; omega
      · rw [not_nonempty_iff_eq_empty] at hne; simp [T, hne]
    rw [sum_congr rfl (fun i _ => hterm i), sum_boole, Nat.cast_id]
    congr 1; ext i; simp [T]
  have hL2_T_indep : ∀ x ∈ L2, ∀ i ∈ T x, i + 1 ∉ T x := by
    intro x hx i hi hi1
    obtain ⟨u, hui, hxu⟩ := hT_mem x hx i hi
    obtain ⟨v, hvi1, hxv⟩ := hT_mem x hx (i + 1) hi1
    exact c8_L2_adj_type c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i
      (hL2C x hx) (hL2L1 x hx) hui hvi1 hxu hxv
  have hL2_deg_bounds : ∀ x ∈ L2, (H.neighborFinset x ∩ L1).card = 1 ∨ (H.neighborFinset x ∩ L1).card = 2 := by
    intro x hx
    have hpos : 0 < (H.neighborFinset x ∩ L1).card := card_pos.mpr (mem_filter.mp hx).2
    have hle : (H.neighborFinset x ∩ L1).card ≤ 2 := by
      rw [hL2_deg_eq_T x hx]; exact fin5_indep_card_le_two (T x) (hL2_T_indep x hx)
    omega
  let P1 : Finset W := L2.filter (fun x => (H.neighborFinset x ∩ L1).card = 1)
  let P2 : Finset W := L2.filter (fun x => (H.neighborFinset x ∩ L1).card = 2)
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2; omega
  have hP12_un : P1 ∪ P2 = L2 := by
    ext x; simp only [mem_union, P1, P2, mem_filter]
    exact ⟨fun h => by rcases h with h | h <;> exact h.1,
           fun hx => by rcases hL2_deg_bounds x hx with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩⟩
  have hL2_card_eq : L2.card = P1.card + P2.card := by
    rw [← hP12_un, card_union_of_disjoint hP12_disj]
  have hcard_total : Fintype.card W = 15 + (P1.card + P2.card) + L3.card := by
    rw [← hL2_card_eq]; exact hcard_total_L2
  have hP12_sum : 2 * P2.card + P1.card + E1 = 30 := by
    have h1 : ∑ x ∈ L2, (H.neighborFinset x ∩ L1).card = 2 * P2.card + P1.card := by
      rw [← hP12_un, sum_union hP12_disj]
      have s1 : ∑ x ∈ P1, (H.neighborFinset x ∩ L1).card = P1.card := by
        rw [sum_congr rfl (fun x hx => (mem_filter.mp hx).2), sum_const, smul_eq_mul, mul_one]
      have s2 : ∑ x ∈ P2, (H.neighborFinset x ∩ L1).card = 2 * P2.card := by
        rw [sum_congr rfl (fun x hx => (mem_filter.mp hx).2), sum_const, smul_eq_mul, mul_comm]
      omega
    rw [← h1, double_count_adj H L2 L1]; exact hL1L2_sum
  have hRuleA : ∀ x ∈ L2, ∀ y ∈ L2, H.Adj x y →
      ∀ i ∈ T x, ∀ j ∈ T y, j ≠ i + 2 ∧ j ≠ i + 3 := by
    intro x hx y hy hxy i hi j hj
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · obtain ⟨u, hui, hxu⟩ := hT_mem x hx i hi
      obtain ⟨v, hvj, hyv⟩ := hT_mem y hy (i + 2) (heq ▸ hj)
      exact c8_RuleA c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i
        (hL2C x hx) (hL2L1 x hx) (hL2C y hy) (hL2L1 y hy) hui hvj hxu hxy hyv
    · have e : j + 2 = i := by rw [heq]; fin_cases i <;> decide
      obtain ⟨u, huj, hyu⟩ := hT_mem y hy j hj
      obtain ⟨v, hvi, hxv⟩ := hT_mem x hx (j + 2) (e ▸ hi)
      exact c8_RuleA c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 j
        (hL2C y hy) (hL2L1 y hy) (hL2C x hx) (hL2L1 x hx) huj hvi hyu hxy.symm hxv
  have hRuleC : ∀ z, z ∉ C → z ∉ L1 → ∀ x ∈ L2, ∀ y ∈ L2, x ≠ y →
      H.Adj z x → H.Adj z y → ∀ i ∈ T x, ∀ j ∈ T y, j ≠ i + 2 ∧ j ≠ i + 3 := by
    intro z hzC hzL1 x hx y hy hxy hzx hzy i hi j hj
    have hzC' : ∀ k, z ≠ c k := fun k h => hzC (h ▸ hc_mem k)
    have hzL1' : ∀ k a, a ∈ N1 k → z ≠ a := fun k a ha h => hzL1 (h ▸ hN1_sub_L1 k ha)
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · obtain ⟨u, hui, hxu⟩ := hT_mem x hx i hi
      obtain ⟨v, hvj, hyv⟩ := hT_mem y hy (i + 2) (heq ▸ hj)
      exact c8_RuleC c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 i
        hzC' hzL1' (hL2C x hx) (hL2L1 x hx) (hL2C y hy) (hL2L1 y hy) hxy hui hvj hxu hzx hzy hyv
    · have e : j + 2 = i := by rw [heq]; fin_cases i <;> decide
      obtain ⟨u, huj, hyu⟩ := hT_mem y hy j hj
      obtain ⟨v, hvi, hxv⟩ := hT_mem x hx (j + 2) (e ▸ hi)
      exact c8_RuleC c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hno8 j
        hzC' hzL1' (hL2C y hy) (hL2L1 y hy) (hL2C x hx) (hL2L1 x hx) hxy.symm huj hvi hyu hzy hzx hxv
  have hP2_type : ∀ x ∈ P2, ∃ t : Fin 5, T x = {t, t + 2} := fun x hx => by
    have hxL := (mem_filter.mp hx).1
    have hc2 : (T x).card = 2 := by rw [← hL2_deg_eq_T x hxL]; exact (mem_filter.mp hx).2
    exact fin5_indep_pair (hL2_T_indep x hxL) hc2
  have hP1_type : ∀ y ∈ P1, ∃ i : Fin 5, T y = {i} := fun y hy => by
    have hyL := (mem_filter.mp hy).1
    have hc1 : (T y).card = 1 := by rw [← hL2_deg_eq_T y hyL]; exact (mem_filter.mp hy).2
    exact card_eq_one.mp hc1
  have hP2_nbr_L2 : ∀ x ∈ P2, ∀ t : Fin 5, T x = {t, t + 2} →
      ∀ y ∈ L2, H.Adj x y → y ∈ P1 ∧ T y = {t + 1} := by
    intro x hx t hTx y hy hxy
    have hxL := (mem_filter.mp hx).1
    have hsub : T y ⊆ {t + 1} := fun j hj => mem_singleton.mpr (fin5_not_dist2_pair t j
      (hRuleA x hxL y hy hxy t (by rw [hTx]; simp) j hj)
      (hRuleA x hxL y hy hxy (t + 2) (by rw [hTx]; simp) j hj))
    have hne : (T y).Nonempty := card_pos.mp (by rw [← hL2_deg_eq_T y hy]; exact card_pos.mpr (mem_filter.mp hy).2)
    have hTeq : T y = {t + 1} := Subset.antisymm hsub (singleton_subset_iff.mpr (by
      obtain ⟨j, hj⟩ := hne; rwa [← mem_singleton.mp (hsub hj)]))
    exact ⟨mem_filter.mpr ⟨hy, by rw [hL2_deg_eq_T y hy, hTeq, card_singleton]⟩, hTeq⟩
  have hP2_no_common : ∀ z, z ∉ C → z ∉ L1 → ∀ x ∈ P2, ∀ y ∈ P2, x ≠ y →
      H.Adj z x → H.Adj z y → False := by
    intro z hzC hzL1 x hx y hy hxy hzx hzy
    obtain ⟨t1, hT1⟩ := hP2_type x hx; obtain ⟨t2, hT2⟩ := hP2_type y hy
    obtain ⟨i, hi, j, hj, hdist⟩ := fin5_pair_has_dist2 t1 t2
    have hrc := hRuleC z hzC hzL1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy hzx hzy
      i (hT1 ▸ hi) j (hT2 ▸ hj)
    rcases hdist with h | h; exact hrc.1 h; exact hrc.2 h
  have hP2_common_other_type : ∀ z, z ∉ C → z ∉ L1 → ∀ x ∈ P2, ∀ t : Fin 5, T x = {t, t + 2} →
      H.Adj z x → ∀ w ∈ L2, w ≠ x → H.Adj z w → w ∈ P1 ∧ T w = {t + 1} := by
    intro z hzC hzL1 x hx t hTx hzx w hw hwx hzw
    have hsub : T w ⊆ {t + 1} := fun j hj => mem_singleton.mpr (fin5_not_dist2_pair t j
      (hRuleC z hzC hzL1 x (mem_filter.mp hx).1 w hw hwx.symm hzx hzw t (by rw [hTx]; simp) j hj)
      (hRuleC z hzC hzL1 x (mem_filter.mp hx).1 w hw hwx.symm hzx hzw (t + 2) (by rw [hTx]; simp) j hj))
    have hne : (T w).Nonempty := card_pos.mp (by rw [← hL2_deg_eq_T w hw]; exact card_pos.mpr (mem_filter.mp hw).2)
    have hTeq : T w = {t + 1} := Subset.antisymm hsub (singleton_subset_iff.mpr (by
      obtain ⟨j, hj⟩ := hne; rwa [← mem_singleton.mp (hsub hj)]))
    exact ⟨mem_filter.mpr ⟨hw, by rw [hL2_deg_eq_T w hw, hTeq, card_singleton]⟩, hTeq⟩
  -- Diameter >= 4
  have hdiam4 : ∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length :=
    diam4_of_c5_partition H h4 htri c hc_adj C rfl hc_mem N1 (fun _ => rfl) hN1_disj
      L1 L2 L3 P1 P2 hL1_mem_N1 hN1_sub_L1 rfl rfl hL2_notC hL3_notC hL3_notL1
      hL2_no_C_adj hL3_no_C_adj hL3_no_L1_adj hL1_deg_le_one T (fun _ => rfl) rfl rfl
      (fun hP1e => by rw [hP1e, card_empty] at hP12_sum; omega)
      hP1_type hP2_type hRuleA hRuleC hP2_nbr_L2
  -- Order bound 40 <= Fintype.card W
  let P2t : Fin 5 → Finset W := fun t => P2.filter (fun x => T x = {t, t + 2})
  let P1i : Fin 5 → Finset W := fun i => P1.filter (fun y => T y = {i})
  let P1_hit : Finset W := P1.filter (fun y => (H.neighborFinset y ∩ P2).Nonempty)
  let L3_hit : Finset W := L3.filter (fun z => (H.neighborFinset z ∩ P2).Nonempty)
  let L3_free : Finset W := L3 \ L3_hit
  have hL3_split : L3.card = L3_hit.card + L3_free.card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
  have hP2_ext : ∀ x ∈ P2, (H.neighborFinset x ∩ P1).card + (H.neighborFinset x ∩ L3).card = 2 := by
    intro x hx
    have hxL2 := (mem_filter.mp hx).1; obtain ⟨t, hTx⟩ := hP2_type x hx
    have hdisj1 : Disjoint (H.neighborFinset x ∩ L1) (H.neighborFinset x ∩ P1) := by
      rw [Finset.disjoint_right]; intro y hy h1
      exact hL2_notL1 y (mem_filter.mp (mem_inter.mp hy).2).1 (mem_inter.mp h1).2
    have hdisj2 : Disjoint ((H.neighborFinset x ∩ L1) ∪ (H.neighborFinset x ∩ P1)) (H.neighborFinset x ∩ L3) := by
      rw [Finset.disjoint_right]; intro z hz h12
      rcases mem_union.mp h12 with h1 | h2
      · exact hL3_notL1 z (mem_inter.mp hz).2 (mem_inter.mp h1).2
      · exact hL3_notL2 z (mem_inter.mp hz).2 (mem_filter.mp (mem_inter.mp h2).2).1
    have hun : (H.neighborFinset x ∩ L1) ∪ (H.neighborFinset x ∩ P1) ∪ (H.neighborFinset x ∩ L3) = H.neighborFinset x := by
      ext w
      constructor
      · intro hw; rcases mem_union.mp hw with h | h
        · rcases mem_union.mp h with h | h <;> exact (mem_inter.mp h).1
        · exact (mem_inter.mp h).1
      · intro hw
        have hxw : H.Adj x w := (H.mem_neighborFinset _ _).mp hw
        by_cases hwL1 : w ∈ L1
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hw, hwL1⟩))
        · by_cases hwL2 : w ∈ L2
          · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hw, (hP2_nbr_L2 x hx t hTx w hwL2 hxw).1⟩))
          · refine mem_union_right _ (mem_inter.mpr ⟨hw, mem_sdiff.mpr ⟨mem_univ w, fun h => ?_⟩⟩)
            rcases mem_union.mp h with hCL1 | hwL2'
            · rcases mem_union.mp hCL1 with hwC | hwL1'
              · obtain ⟨k, _, rfl⟩ := mem_image.mp hwC; exact hL2_no_C_adj x hxL2 k hxw
              · exact hwL1 hwL1'
            · exact hwL2 hwL2'
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
      (mem_filter.mp hx).2, card_neighborFinset_eq_degree, h4 x] at hc; omega
  have hP1hit_uniq : ∀ y ∈ P1_hit, (H.neighborFinset y ∩ P2).card = 1 := by
    intro y hy
    have hpos : 0 < (H.neighborFinset y ∩ P2).card := card_pos.mpr (mem_filter.mp hy).2
    have hle : (H.neighborFinset y ∩ P2).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨x1, hx1, x2, hx2, hne⟩ := one_lt_card.mp hgt
      have hyL2 := (mem_filter.mp (mem_filter.mp hy).1).1
      exact hP2_no_common y (hL2_notC y hyL2) (hL2_notL1 y hyL2)
        x1 (mem_inter.mp hx1).2 x2 (mem_inter.mp hx2).2 hne
        ((H.mem_neighborFinset _ _).mp (mem_inter.mp hx1).1) ((H.mem_neighborFinset _ _).mp (mem_inter.mp hx2).1)
    omega
  have hL3hit_uniq : ∀ z ∈ L3_hit, (H.neighborFinset z ∩ P2).card = 1 := by
    intro z hz
    have hpos : 0 < (H.neighborFinset z ∩ P2).card := card_pos.mpr (mem_filter.mp hz).2
    have hle : (H.neighborFinset z ∩ P2).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨x1, hx1, x2, hx2, hne⟩ := one_lt_card.mp hgt
      have hzL3 := (mem_filter.mp hz).1
      exact hP2_no_common z (hL3_notC z hzL3) (hL3_notL1 z hzL3)
        x1 (mem_inter.mp hx1).2 x2 (mem_inter.mp hx2).2 hne
        ((H.mem_neighborFinset _ _).mp (mem_inter.mp hx1).1) ((H.mem_neighborFinset _ _).mp (mem_inter.mp hx2).1)
    omega
  have hL3hit_eq_sum : L3_hit.card = ∑ x ∈ P2, (H.neighborFinset x ∩ L3).card := by
    calc L3_hit.card
        = ∑ z ∈ L3_hit, (H.neighborFinset z ∩ P2).card := by
            rw [sum_congr rfl hL3hit_uniq, sum_const, smul_eq_mul, mul_one]
      _ = ∑ z ∈ L3, (H.neighborFinset z ∩ P2).card := by
            refine sum_subset (filter_subset _ _) fun z hz hnot => ?_
            have hemp : ¬ (H.neighborFinset z ∩ P2).Nonempty := fun h => hnot (mem_filter.mpr ⟨hz, h⟩)
            rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]
      _ = ∑ x ∈ P2, (H.neighborFinset x ∩ L3).card := double_count_adj H L3 P2
  have he21_e23_sum : P1_hit.card + L3_hit.card = 2 * P2.card := by
    have h1 : P1_hit.card = ∑ x ∈ P2, (H.neighborFinset x ∩ P1).card := by
      calc P1_hit.card
          = ∑ y ∈ P1_hit, (H.neighborFinset y ∩ P2).card := by
              rw [sum_congr rfl hP1hit_uniq, sum_const, smul_eq_mul, mul_one]
        _ = ∑ y ∈ P1, (H.neighborFinset y ∩ P2).card := by
              refine sum_subset (filter_subset _ _) fun y hy hnot => ?_
              have hemp : ¬ (H.neighborFinset y ∩ P2).Nonempty := fun h => hnot (mem_filter.mpr ⟨hy, h⟩)
              rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]
        _ = ∑ x ∈ P2, (H.neighborFinset x ∩ P1).card := double_count_adj H P1 P2
    rw [h1, hL3hit_eq_sum, ← sum_add_distrib, sum_congr rfl hP2_ext, sum_const, smul_eq_mul, mul_comm]
  have hP1i_cap2 : ∀ z, z ∉ C → z ∉ L1 → ∀ k : Fin 5, (H.neighborFinset z ∩ P1i k).card ≤ 2 := by
    intro z hzC hzL1 k
    have hmap : ∀ y ∈ H.neighborFinset z ∩ P1i k, ∃ u ∈ N1 k, H.Adj y u := fun y hy => by
      have hyP1i := (mem_inter.mp hy).2
      exact hT_mem y (mem_filter.mp (mem_filter.mp hyP1i).1).1 k (by rw [(mem_filter.mp hyP1i).2]; simp)
    choose f hf using hmap
    have hcard : (H.neighborFinset z ∩ P1i k).card ≤ (N1 k).card := by
      refine Finset.card_le_card_of_injOn (fun y => if hy : y ∈ H.neighborFinset z ∩ P1i k then f y hy else c k) ?_ ?_
      · intro y hy; simp only [mem_coe] at hy ⊢; simp [hy, (hf y hy).1]
      · intro y1 hy1 y2 hy2 heq
        simp only [mem_coe] at hy1 hy2; simp only [dif_pos hy1, dif_pos hy2] at heq
        by_contra hne
        rcases hc4 z y1 (f y1 hy1) y2
            ((H.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1) (hf y1 hy1).2
            (heq ▸ (hf y2 hy2).2).symm ((H.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1).symm with h | h
        · exact hzL1 (h ▸ hN1_sub_L1 k (hf y1 hy1).1)
        · exact hne h
    have := hN1_card k; omega
  have hP1hit_L3_ge1 : ∀ y ∈ P1_hit, 1 ≤ (H.neighborFinset y ∩ L3).card := by
    intro y hy
    have hyP1 := (mem_filter.mp hy).1; have hyL2 := (mem_filter.mp hyP1).1
    obtain ⟨x, hx⟩ := (mem_filter.mp hy).2
    have hxP2 := (mem_inter.mp hx).2; have hyx : H.Adj y x := (H.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
    obtain ⟨t, hTx⟩ := hP2_type x hxP2
    have hTy : T y = {t + 1} := (hP2_nbr_L2 x hxP2 t hTx y hyL2 hyx.symm).2
    obtain ⟨a, haN, hya⟩ := hT_mem y hyL2 (t + 1) (by rw [hTy]; simp)
    obtain ⟨b, hbN, _, hN1eq⟩ := fin5_card_two_other (hN1_card (t + 1)) haN
    have hother_le1 : ((H.neighborFinset y ∩ L2).erase x).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨w1, hw1, w2, hw2, hne12⟩ := one_lt_card.mp hgt
      have get_b : ∀ w ∈ (H.neighborFinset y ∩ L2).erase x, H.Adj w b := by
        intro w hw
        have hwL := (mem_inter.mp (mem_of_mem_erase hw)).2
        have hyw : H.Adj y w := (H.mem_neighborFinset _ _).mp (mem_inter.mp (mem_of_mem_erase hw)).1
        have hTw := (hP2_common_other_type y (hL2_notC y hyL2) (hL2_notL1 y hyL2) x hxP2 t hTx hyx
          w hwL (mem_erase.mp hw).1 hyw).2
        obtain ⟨u, huN, hwu⟩ := hT_mem w hwL (t + 1) (by rw [hTw]; simp)
        rw [hN1eq, mem_insert, mem_singleton] at huN
        rcases huN with hu | hu
        · rw [hu] at hwu; exact absurd hya.symm (htri y w a hyw hwu)
        · rw [hu] at hwu; exact hwu
      rcases hc4 y w1 b w2
          ((H.mem_neighborFinset _ _).mp (mem_inter.mp (mem_of_mem_erase hw1)).1) (get_b w1 hw1)
          (get_b w2 hw2).symm ((H.mem_neighborFinset _ _).mp (mem_inter.mp (mem_of_mem_erase hw2)).1).symm with h | h
      · exact hL2_notL1 y hyL2 (h ▸ hN1_sub_L1 (t + 1) hbN)
      · exact hne12 h
    have hx_in : x ∈ H.neighborFinset y ∩ L2 := mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyx, (mem_filter.mp hxP2).1⟩
    have hL2_le2 : (H.neighborFinset y ∩ L2).card ≤ 2 := by have h := card_erase_of_mem hx_in; omega
    have hdisj1 : Disjoint (H.neighborFinset y ∩ L1) (H.neighborFinset y ∩ L2) := by
      rw [Finset.disjoint_right]; intro w hw h1; exact hL2_notL1 w (mem_inter.mp hw).2 (mem_inter.mp h1).2
    have hdisj2 : Disjoint ((H.neighborFinset y ∩ L1) ∪ (H.neighborFinset y ∩ L2)) (H.neighborFinset y ∩ L3) := by
      rw [Finset.disjoint_right]; intro w hw h12
      rcases mem_union.mp h12 with h1 | h2
      · exact hL3_notL1 w (mem_inter.mp hw).2 (mem_inter.mp h1).2
      · exact hL3_notL2 w (mem_inter.mp hw).2 (mem_inter.mp h2).2
    have hun : (H.neighborFinset y ∩ L1) ∪ (H.neighborFinset y ∩ L2) ∪ (H.neighborFinset y ∩ L3) = H.neighborFinset y := by
      ext w
      constructor
      · intro hw; rcases mem_union.mp hw with h | h
        · rcases mem_union.mp h with h | h <;> exact (mem_inter.mp h).1
        · exact (mem_inter.mp h).1
      · intro hw
        have hyw : H.Adj y w := (H.mem_neighborFinset _ _).mp hw
        by_cases hwL1 : w ∈ L1
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hw, hwL1⟩))
        · by_cases hwL2 : w ∈ L2
          · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hw, hwL2⟩))
          · refine mem_union_right _ (mem_inter.mpr ⟨hw, mem_sdiff.mpr ⟨mem_univ w, fun h => ?_⟩⟩)
            rcases mem_union.mp h with hCL1 | hwL2'
            · rcases mem_union.mp hCL1 with hwC | hwL1'
              · obtain ⟨k, _, rfl⟩ := mem_image.mp hwC; exact hL2_no_C_adj y hyL2 k hyw
              · exact hwL1 hwL1'
            · exact hwL2 hwL2'
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
      (mem_filter.mp hyP1).2, card_neighborFinset_eq_degree, h4 y] at hc; omega
  have hL3hit_P1_le2 : ∀ z ∈ L3_hit, (H.neighborFinset z ∩ P1).card ≤ 2 := by
    intro z hz
    have hzL3 := (mem_filter.mp hz).1
    obtain ⟨x, hx⟩ := (mem_filter.mp hz).2
    have hxP2 := (mem_inter.mp hx).2; have hzx : H.Adj z x := (H.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
    obtain ⟨t, hTx⟩ := hP2_type x hxP2
    have hsub : H.neighborFinset z ∩ P1 ⊆ H.neighborFinset z ∩ P1i (t + 1) := by
      intro w hw
      have hwP1 := (mem_inter.mp hw).2
      have hwx : w ≠ x := fun h => Finset.disjoint_left.mp hP12_disj hwP1 (h ▸ hxP2)
      have ⟨_, hTw⟩ := hP2_common_other_type z (hL3_notC z hzL3) (hL3_notL1 z hzL3) x hxP2 t hTx hzx
        w (mem_filter.mp hwP1).1 hwx ((H.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)
      exact mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_filter.mpr ⟨hwP1, hTw⟩⟩
    exact (card_le_card hsub).trans (hP1i_cap2 z (hL3_notC z hzL3) (hL3_notL1 z hzL3) (t + 1))
  have hglobal_L3 : P1_hit.card ≤ 2 * L3_hit.card + 4 * L3_free.card := by
    calc P1_hit.card = ∑ _y ∈ P1_hit, 1 := by simp
      _ ≤ ∑ y ∈ P1_hit, (H.neighborFinset y ∩ L3).card := sum_le_sum hP1hit_L3_ge1
      _ ≤ ∑ y ∈ P1, (H.neighborFinset y ∩ L3).card := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ z ∈ L3, (H.neighborFinset z ∩ P1).card := double_count_adj H P1 L3
      _ = (∑ z ∈ L3_hit, (H.neighborFinset z ∩ P1).card) + (∑ z ∈ L3_free, (H.neighborFinset z ∩ P1).card) := by
            rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
      _ ≤ (∑ _z ∈ L3_hit, 2) + (∑ _z ∈ L3_free, 4) := by
            refine Nat.add_le_add (sum_le_sum hL3hit_P1_le2) (sum_le_sum fun z _ => ?_)
            calc (H.neighborFinset z ∩ P1).card ≤ (H.neighborFinset z).card := card_le_card inter_subset_left
              _ = 4 := by rw [card_neighborFinset_eq_degree, h4 z]
      _ = 2 * L3_hit.card + 4 * L3_free.card := by simp [mul_comm]
  have hP1hit_le_P1 : P1_hit.card ≤ P1.card := card_le_card (filter_subset _ _)
  have h40 : 40 ≤ Fintype.card W := by
    by_cases hE1_lt4 : E1 ≤ 2
    · omega
    · have hE1_eq4 : E1 = 4 := by omega
      by_cases hP2_le3 : P2.card ≤ 3
      · omega
      · have hP2_ge4 : 4 ≤ P2.card := by omega
        have hP2t_disj : ∀ t1 t2 : Fin 5, t1 ≠ t2 → Disjoint (P2t t1) (P2t t2) := fun t1 t2 ht => by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact ht (fin5_pair_eq_iff t1 t2 ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2))
        have hP2_sum_t : P2.card = ∑ t : Fin 5, (P2t t).card := by
          have hun : P2 = Finset.univ.biUnion P2t := by
            ext x; simp only [mem_biUnion, mem_univ, true_and, P2t, mem_filter]
            exact ⟨fun hx => let ⟨t, hTx⟩ := hP2_type x hx; ⟨t, hx, hTx⟩, fun ⟨_, hx, _⟩ => hx⟩
          conv_lhs => rw [hun]
          exact card_biUnion (fun t1 _ t2 _ ht => hP2t_disj t1 t2 ht)
        have hP2t_le2 : ∀ t : Fin 5, (P2t t).card ≤ 2 := fun t =>
          p2t_star_le_two H c hc_inj N1 hN1_adj hN1_notC hN1_disj hN1_card hc4 hno8 t (P2t t)
            (fun x hx => hL2C x (mem_filter.mp (mem_filter.mp hx).1).1)
            (fun x hx => hL2L1 x (mem_filter.mp (mem_filter.mp hx).1).1)
            (fun x hx => by
              have hxL := (mem_filter.mp (mem_filter.mp hx).1).1
              have hTx := (mem_filter.mp hx).2
              obtain ⟨u, hu, hxu⟩ := hT_mem x hxL t (by rw [hTx]; simp)
              obtain ⟨v, hv, hxv⟩ := hT_mem x hxL (t + 2) (by rw [hTx]; simp)
              exact ⟨u, hu, v, hv, hxu, hxv⟩)
        let e21t : Fin 5 → ℕ := fun t => ∑ x ∈ P2t t, (H.neighborFinset x ∩ P1).card
        let e23t : Fin 5 → ℕ := fun t => ∑ x ∈ P2t t, (H.neighborFinset x ∩ L3).card
        have he_t_sum : ∀ t : Fin 5, e21t t + e23t t = 2 * (P2t t).card := fun t => by
          dsimp [e21t, e23t]
          rw [← sum_add_distrib, sum_congr rfl (fun x hx => hP2_ext x (mem_filter.mp hx).1),
            sum_const, smul_eq_mul, mul_comm]
        have he23t_le : ∀ t1 t2 : Fin 5, t1 ≠ t2 → e23t t1 + e23t t2 ≤ L3_hit.card := fun t1 t2 ht => by
          rw [hL3hit_eq_sum]
          calc e23t t1 + e23t t2 = ∑ x ∈ P2t t1 ∪ P2t t2, (H.neighborFinset x ∩ L3).card :=
                (sum_union (hP2t_disj t1 t2 ht)).symm
            _ ≤ _ := sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
        have he23t_le3 : ∀ t1 t2 t3 : Fin 5, t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
            e23t t1 + e23t t2 + e23t t3 ≤ L3_hit.card := fun t1 t2 t3 h12 h13 h23 => by
          rw [hL3hit_eq_sum]
          calc e23t t1 + e23t t2 + e23t t3
              = ∑ x ∈ P2t t1 ∪ P2t t2 ∪ P2t t3, (H.neighborFinset x ∩ L3).card := by
                  rw [sum_union (Finset.disjoint_union_left.mpr ⟨hP2t_disj t1 t3 h13, hP2t_disj t2 t3 h23⟩),
                    sum_union (hP2t_disj t1 t2 h12)]
            _ ≤ _ := sum_le_sum_of_subset (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
        have hP1ht_eq : ∀ t : Fin 5,
            (P1.filter (fun y => (H.neighborFinset y ∩ P2t t).Nonempty)).card = e21t t := fun t => by
          let S := P1.filter (fun y => (H.neighborFinset y ∩ P2t t).Nonempty)
          have huniq : ∀ y ∈ S, (H.neighborFinset y ∩ P2t t).card = 1 := fun y hy => by
            have hsub : H.neighborFinset y ∩ P2t t ⊆ H.neighborFinset y ∩ P2 :=
              inter_subset_inter subset_rfl (filter_subset (fun x => T x = {t, t + 2}) P2)
            have hpos := card_pos.mpr (mem_filter.mp hy).2
            have hle := card_le_card hsub
            have h1 := hP1hit_uniq y (mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.mono hsub⟩)
            omega
          calc S.card = ∑ y ∈ S, (H.neighborFinset y ∩ P2t t).card := by
                rw [sum_congr rfl huniq, sum_const, smul_eq_mul, mul_one]
            _ = ∑ y ∈ P1, (H.neighborFinset y ∩ P2t t).card := by
                refine sum_subset (filter_subset _ _) fun y hy hnot => ?_
                have hemp : ¬ (H.neighborFinset y ∩ P2t t).Nonempty := fun h => hnot (mem_filter.mpr ⟨hy, h⟩)
                rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]
            _ = e21t t := double_count_adj H P1 (P2t t)
        have hP1ht_sub : ∀ t : Fin 5,
            P1.filter (fun y => (H.neighborFinset y ∩ P2t t).Nonempty) ⊆ P1i (t + 1) := by
          intro t y hy
          obtain ⟨x, hx⟩ := (mem_filter.mp hy).2
          have hyP1 := (mem_filter.mp hy).1; have hxP2t := (mem_inter.mp hx).2
          have ⟨_, hTy⟩ := hP2_nbr_L2 x (mem_filter.mp hxP2t).1 t (mem_filter.mp hxP2t).2
            y (mem_filter.mp hyP1).1 ((H.mem_neighborFinset _ _).mp (mem_inter.mp hx).1).symm
          exact mem_filter.mpr ⟨hyP1, hTy⟩
        have he21t_le_P1i : ∀ t : Fin 5, e21t t ≤ (P1i (t + 1)).card := fun t => by
          rw [← hP1ht_eq t]; exact card_le_card (hP1ht_sub t)
        have htype_free_bound : ∀ t : Fin 5,
            e21t t ≤ 2 * e23t t + ∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i (t + 1)).card := by
          intro t
          let P1h_t := P1.filter (fun y => (H.neighborFinset y ∩ P2t t).Nonempty)
          let L3h_t := L3.filter (fun z => (H.neighborFinset z ∩ P2t t).Nonempty)
          have hL3h_card : L3h_t.card = e23t t := by
            have huniq : ∀ z ∈ L3h_t, (H.neighborFinset z ∩ P2t t).card = 1 := fun z hz => by
              have hsub : H.neighborFinset z ∩ P2t t ⊆ H.neighborFinset z ∩ P2 :=
                inter_subset_inter subset_rfl (filter_subset (fun x => T x = {t, t + 2}) P2)
              have hpos := card_pos.mpr (mem_filter.mp hz).2
              have hle := card_le_card hsub
              have h1 := hL3hit_uniq z (mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.mono hsub⟩)
              omega
            calc L3h_t.card = ∑ z ∈ L3h_t, (H.neighborFinset z ∩ P2t t).card := by
                  rw [sum_congr rfl huniq, sum_const, smul_eq_mul, mul_one]
              _ = ∑ z ∈ L3, (H.neighborFinset z ∩ P2t t).card := by
                  refine sum_subset (filter_subset _ _) fun z hz hnot => ?_
                  have hemp : ¬ (H.neighborFinset z ∩ P2t t).Nonempty := fun h => hnot (mem_filter.mpr ⟨hz, h⟩)
                  rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]
              _ = e23t t := double_count_adj H L3 (P2t t)
          have hL3_nbr_sub : ∀ y ∈ P1h_t, H.neighborFinset y ∩ L3 ⊆ H.neighborFinset y ∩ (L3h_t ∪ L3_free) := by
            intro y hy z hz
            have hzL3 := (mem_inter.mp hz).2; have hyz : H.Adj y z := (H.mem_neighborFinset _ _).mp (mem_inter.mp hz).1
            refine mem_inter.mpr ⟨(mem_inter.mp hz).1, ?_⟩
            by_cases hzhit : z ∈ L3_hit
            · refine mem_union_left _ ?_
              obtain ⟨x, hx⟩ := (mem_filter.mp hzhit).2
              have hxP2 := (mem_inter.mp hx).2; have hzx : H.Adj z x := (H.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
              obtain ⟨t', hTx'⟩ := hP2_type x hxP2
              have hyx : y ≠ x := fun h => Finset.disjoint_left.mp hP12_disj (mem_filter.mp hy).1 (h ▸ hxP2)
              have ⟨_, hTy'⟩ := hP2_common_other_type z (hL3_notC z hzL3) (hL3_notL1 z hzL3)
                x hxP2 t' hTx' hzx y (mem_filter.mp (mem_filter.mp hy).1).1 hyx hyz.symm
              have htt' : t' = t := by
                have hm := singleton_injective (hTy'.symm.trans (mem_filter.mp (hP1ht_sub t hy)).2)
                have hfin : ∀ a b : Fin 5, a + 1 = b + 1 → a = b := by decide
                exact hfin t' t hm
              subst htt'
              exact mem_filter.mpr ⟨hzL3, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_filter.mpr ⟨hxP2, hTx'⟩⟩⟩⟩
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hzL3, hzhit⟩)
          have hdisj_hf : Disjoint L3h_t L3_free := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            exact (mem_sdiff.mp hz2).2 (mem_filter.mpr ⟨(mem_filter.mp hz1).1,
              (mem_filter.mp hz1).2.mono (inter_subset_inter subset_rfl (filter_subset _ _))⟩)
          calc e21t t = P1h_t.card := (hP1ht_eq t).symm
            _ = ∑ _y ∈ P1h_t, 1 := by simp
            _ ≤ ∑ y ∈ P1h_t, (H.neighborFinset y ∩ L3).card := sum_le_sum fun y hy =>
                hP1hit_L3_ge1 y (mem_filter.mpr ⟨(mem_filter.mp hy).1,
                  (mem_filter.mp hy).2.mono (inter_subset_inter subset_rfl (filter_subset _ _))⟩)
            _ ≤ ∑ y ∈ P1h_t, (H.neighborFinset y ∩ (L3h_t ∪ L3_free)).card :=
                sum_le_sum fun y hy => card_le_card (hL3_nbr_sub y hy)
            _ ≤ ∑ y ∈ P1i (t + 1), (H.neighborFinset y ∩ (L3h_t ∪ L3_free)).card :=
                sum_le_sum_of_subset (hP1ht_sub t)
            _ = ∑ z ∈ L3h_t ∪ L3_free, (H.neighborFinset z ∩ P1i (t + 1)).card :=
                double_count_adj H (P1i (t + 1)) (L3h_t ∪ L3_free)
            _ = (∑ z ∈ L3h_t, (H.neighborFinset z ∩ P1i (t + 1)).card) +
                (∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i (t + 1)).card) := sum_union hdisj_hf
            _ ≤ 2 * e23t t + ∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i (t + 1)).card := by
                refine Nat.add_le_add ?_ le_rfl
                calc ∑ z ∈ L3h_t, (H.neighborFinset z ∩ P1i (t + 1)).card
                    ≤ ∑ _z ∈ L3h_t, 2 := sum_le_sum fun z hz =>
                        hP1i_cap2 z (hL3_notC z (mem_filter.mp hz).1) (hL3_notL1 z (mem_filter.mp hz).1) (t + 1)
                  _ = 2 * e23t t := by rw [sum_const, smul_eq_mul, hL3h_card, mul_comm]
        have hL3free_dist2 : ∀ i : Fin 5,
            (∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i i).card) +
            (∑ z ∈ L3_free, (H.neighborFinset z ∩ P1i (i + 2)).card) ≤ 2 * L3_free.card := by
          intro i; rw [← sum_add_distrib]
          calc ∑ z ∈ L3_free, ((H.neighborFinset z ∩ P1i i).card + (H.neighborFinset z ∩ P1i (i + 2)).card)
              ≤ ∑ _z ∈ L3_free, 2 := sum_le_sum fun z hz => by
                have hzL3 := (mem_sdiff.mp hz).1
                by_cases h1 : (H.neighborFinset z ∩ P1i i).Nonempty
                · have h2 : H.neighborFinset z ∩ P1i (i + 2) = ∅ := by
                    rw [eq_empty_iff_forall_notMem]; intro y2 hy2; obtain ⟨y1, hy1⟩ := h1
                    have hy1P := (mem_inter.mp hy1).2; have hy2P := (mem_inter.mp hy2).2
                    have hne : y1 ≠ y2 := fun h => by
                      have := singleton_injective ((mem_filter.mp hy1P).2.symm.trans (h ▸ (mem_filter.mp hy2P).2))
                      exact (by decide : ∀ a : Fin 5, a = a + 2 → False) i this
                    exact (hRuleC z (hL3_notC z hzL3) (hL3_notL1 z hzL3)
                      y1 (mem_filter.mp (mem_filter.mp hy1P).1).1 y2 (mem_filter.mp (mem_filter.mp hy2P).1).1 hne
                      ((H.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1)
                      ((H.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1)
                      i (by rw [(mem_filter.mp hy1P).2]; simp) (i + 2) (by rw [(mem_filter.mp hy2P).2]; simp)).1 rfl
                  rw [h2, card_empty, add_zero]
                  exact hP1i_cap2 z (hL3_notC z hzL3) (hL3_notL1 z hzL3) i
                · rw [not_nonempty_iff_eq_empty.mp h1, card_empty, zero_add]
                  exact hP1i_cap2 z (hL3_notC z hzL3) (hL3_notL1 z hzL3) (i + 2)
            _ = 2 * L3_free.card := by simp [mul_comm]
        have hP1i_eq : ∀ i : Fin 5,
            (P1i i).card + (P2t i).card + (P2t (i + 3)).card +
              ∑ u ∈ N1 i, (H.neighborFinset u ∩ L1).card = 6 := by
          intro i
          have hsum_N1 : (∑ u ∈ N1 i, (H.neighborFinset u ∩ L2).card) +
              (∑ u ∈ N1 i, (H.neighborFinset u ∩ L1).card) = 6 := by
            calc (∑ u ∈ N1 i, (H.neighborFinset u ∩ L2).card) +
                  (∑ u ∈ N1 i, (H.neighborFinset u ∩ L1).card)
                = ∑ u ∈ N1 i, ((H.neighborFinset u ∩ L2).card + (H.neighborFinset u ∩ L1).card) :=
                    sum_add_distrib.symm
              _ = ∑ _u ∈ N1 i, 3 := sum_congr rfl fun u hu => by
                    have := hL1_nbr_split u (hN1_sub_L1 i hu); omega
              _ = 6 := by rw [sum_const, smul_eq_mul, hN1_card i]
          have hL2_i : ∑ u ∈ N1 i, (H.neighborFinset u ∩ L2).card =
              (P1i i).card + (P2t i).card + (P2t (i + 3)).card := by
            rw [double_count_adj H (N1 i) L2]
            let S_i := P1i i ∪ P2t i ∪ P2t (i + 3)
            have hS_sub : S_i ⊆ L2 :=
              union_subset (union_subset ((filter_subset _ _).trans (filter_subset _ _))
                ((filter_subset _ _).trans (filter_subset _ _))) ((filter_subset _ _).trans (filter_subset _ _))
            have h1 : ∀ x ∈ L2, (H.neighborFinset x ∩ N1 i).card = if x ∈ S_i then 1 else 0 := by
              intro x hx
              by_cases hiT : i ∈ T x
              · have hcard1 : (H.neighborFinset x ∩ N1 i).card = 1 := by
                  have := card_pos.mpr (mem_filter.mp hiT).2; have := hL2_per_N1_le1 x hx i; omega
                have hmem : x ∈ S_i := by
                  rcases mem_union.mp (hP12_un ▸ hx) with hxP1 | hxP2
                  · obtain ⟨j, hj⟩ := hP1_type x hxP1
                    have hij : i = j := by rw [hj, mem_singleton] at hiT; exact hiT
                    subst hij; exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hxP1, hj⟩))
                  · obtain ⟨t, ht⟩ := hP2_type x hxP2
                    rw [ht, mem_insert, mem_singleton] at hiT
                    rcases hiT with rfl | h2
                    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxP2, ht⟩))
                    · have ht3 : t = i + 3 := (by decide : ∀ a b : Fin 5, b = a + 2 → a = b + 3) t i h2
                      subst ht3; exact mem_union_right _ (mem_filter.mpr ⟨hxP2, ht⟩)
                rw [if_pos hmem, hcard1]
              · have h0 : (H.neighborFinset x ∩ N1 i).card = 0 := by
                  have hemp : ¬ (H.neighborFinset x ∩ N1 i).Nonempty := fun h => hiT (mem_filter.mpr ⟨mem_univ i, h⟩)
                  rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]
                have hnot : x ∉ S_i := fun hmem => hiT (by
                  rcases mem_union.mp hmem with h12 | h3
                  · rcases mem_union.mp h12 with h1 | h2
                    · rw [(mem_filter.mp h1).2]; simp
                    · rw [(mem_filter.mp h2).2]; simp
                  · rw [(mem_filter.mp h3).2]
                    have e : i + 3 + 2 = i := (by decide : ∀ a : Fin 5, a + 3 + 2 = a) i
                    rw [e]; simp)
                rw [if_neg hnot, h0]
            rw [sum_congr rfl h1, sum_boole, Nat.cast_id]
            have hfilt : L2.filter (fun x => x ∈ S_i) = S_i := by
              ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
            rw [hfilt]
            have hd1 : Disjoint (P1i i) (P2t i) := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hP12_disj
            have hd2 : Disjoint (P1i i ∪ P2t i) (P2t (i + 3)) := Finset.disjoint_union_left.mpr
              ⟨Disjoint.mono (filter_subset _ _) (filter_subset _ _) hP12_disj,
               hP2t_disj i (i + 3) ((by decide : ∀ a : Fin 5, a ≠ a + 3) i)⟩
            rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
          omega
        -- Extract the 2 L1-edges at N1 i0 = {a0, b0}
        obtain ⟨a0, ha0N⟩ := card_pos.mp (by rw [hN1_card i0]; omega : 0 < (N1 i0).card)
        obtain ⟨b0, hb0N, hba0, hNi0⟩ := fin5_card_two_other (hN1_card i0) ha0N
        have hsum_i0 : ∑ u ∈ N1 i0, (H.neighborFinset u ∩ L1).card = 2 := by omega
        have hda0 : (H.neighborFinset a0 ∩ L1).card = 1 := by
          have hs := hsum_i0; rw [hNi0, sum_pair hba0.symm] at hs
          have h1 := hL1_deg_le_one a0 (hN1_sub_L1 i0 ha0N)
          have h2 := hL1_deg_le_one b0 (hN1_sub_L1 i0 hb0N); omega
        have hdb0 : (H.neighborFinset b0 ∩ L1).card = 1 := by
          have hs := hsum_i0; rw [hNi0, sum_pair hba0.symm] at hs; omega
        obtain ⟨w_a, hwa⟩ := card_eq_one.mp hda0
        obtain ⟨w_b, hwb⟩ := card_eq_one.mp hdb0
        have hwa_mem : w_a ∈ H.neighborFinset a0 ∩ L1 := hwa ▸ mem_singleton_self _
        have hwb_mem : w_b ∈ H.neighborFinset b0 ∩ L1 := hwb ▸ mem_singleton_self _
        have ha0wa : H.Adj a0 w_a := (H.mem_neighborFinset _ _).mp (mem_inter.mp hwa_mem).1
        have hb0wb : H.Adj b0 w_b := (H.mem_neighborFinset _ _).mp (mem_inter.mp hwb_mem).1
        obtain ⟨ja, hwaN⟩ := hL1_mem_N1 w_a (mem_inter.mp hwa_mem).2
        obtain ⟨jb, hwbN⟩ := hL1_mem_N1 w_b (mem_inter.mp hwb_mem).2
        have hja := hL1_edge_diag i0 ja a0 w_a ha0N hwaN ha0wa
        have hjb := hL1_edge_diag i0 jb b0 w_b hb0N hwbN hb0wb
        by_cases hjab : ja = jb
        · subst hjab
          have hne_ab : w_a ≠ w_b := fun h => by
            subst h
            rcases hc4 (c i0) a0 w_a b0 (hN1_adj _ _ ha0N) ha0wa hb0wb.symm (hN1_adj _ _ hb0N).symm with h | h
            · exact hN1_notC_mem ja w_a hwaN (h ▸ hc_mem i0)
            · exact hba0.symm h
          have hNja : N1 ja = {w_a, w_b} := by
            obtain ⟨w', _, _, heq⟩ := fin5_card_two_other (hN1_card ja) hwaN
            have hwb_in : w_b ∈ ({w_a, w'} : Finset W) := heq ▸ hwbN
            simp only [mem_insert, mem_singleton] at hwb_in
            rw [heq, hwb_in.resolve_left hne_ab.symm]
          have hpar := subcase_par_edges_bound H htri hno8 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj
            L2 L3 L3_hit L3_free P1 P2 P2t P1i T e21t e23t hL2C hL2L1
            (fun t => filter_subset _ _) (filter_subset _ _)
            (fun t x hx => (mem_filter.mp hx).2) hT_mem
            (by omega : Fintype.card W = 15 + P1.card + P2.card + L3.card) hL3_split
            (by omega : 2 * P2.card + P1.card = 26) hP2_ge4 hP2_sum_t hP2t_le2
            he_t_sum he23t_le htype_free_bound hL3free_dist2
          rcases hja with hja_eq | hja_eq
          · rw [hja_eq] at hwaN hwbN hNja
            exact hpar i0 ha0N hb0N hba0 hwaN hwbN hne_ab.symm hNi0 hNja ha0wa hb0wb
          · rw [hja_eq] at hwaN hwbN hNja
            have e : i0 + 3 + 2 = i0 := by fin_cases i0 <;> decide
            refine hpar (i0 + 3) hwaN hwbN hne_ab.symm ?_ ?_ hba0 hNja ?_ ha0wa.symm hb0wb.symm
            · rwa [e]
            · rwa [e]
            · rwa [e]
        · have hV_ex : ∃ x0 y0 x2 y3,
              x0 ∈ N1 i0 ∧ y0 ∈ N1 i0 ∧ y0 ≠ x0 ∧ N1 i0 = {x0, y0} ∧
              x2 ∈ N1 (i0 + 2) ∧ y3 ∈ N1 (i0 + 3) ∧ H.Adj x0 x2 ∧ H.Adj y0 y3 := by
            rcases hja with rfl | rfl <;> rcases hjb with rfl | rfl
            · exact absurd rfl hjab
            · exact ⟨a0, b0, w_a, w_b, ha0N, hb0N, hba0, hNi0, hwaN, hwbN, ha0wa, hb0wb⟩
            · exact ⟨b0, a0, w_b, w_a, hb0N, ha0N, hba0.symm, by rw [hNi0, pair_comm], hwbN, hwaN, hb0wb, ha0wa⟩
            · exact absurd rfl hjab
          obtain ⟨x0, y0, x2, y3, hx0, hy0, hyx0, hNi0', hx2, hy3, ex02, ey03⟩ := hV_ex
          have hL1_deg_other : ∀ (k : Fin 5) (xk : W), k ≠ i0 → xk ∈ N1 k →
              (H.Adj x0 xk ∨ H.Adj y0 xk) →
              (∀ w ∈ N1 k, w ≠ xk → w ≠ x2 ∧ w ≠ y3) →
              ∑ u ∈ N1 k, (H.neighborFinset u ∩ L1).card = 1 := by
            intro k xk hki hxk hxk_adj havoid
            obtain ⟨yk, hyk, hyxk, hNk⟩ := fin5_card_two_other (hN1_card k) hxk
            have hxk1 : (H.neighborFinset xk ∩ L1).card = 1 := by
              have hle := hL1_deg_le_one xk (hN1_sub_L1 k hxk)
              have hge : 1 ≤ (H.neighborFinset xk ∩ L1).card := by
                rcases hxk_adj with h | h
                · exact card_pos.mpr ⟨x0, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr h.symm, hN1_sub_L1 _ hx0⟩⟩
                · exact card_pos.mpr ⟨y0, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr h.symm, hN1_sub_L1 _ hy0⟩⟩
              omega
            have hyk0 : (H.neighborFinset yk ∩ L1).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
              have hyku : H.Adj yk u := (H.mem_neighborFinset _ _).mp (mem_inter.mp hu).1
              have hui0 : u ∈ N1 i0 := (hi0_all yk (hN1_sub_L1 k hyk) u (mem_inter.mp hu).2 hyku).resolve_left
                (fun h => hN1_disj i0 k hki.symm yk h yk hyk rfl)
              rw [hNi0', mem_insert, mem_singleton] at hui0
              have ⟨hne2, hne3⟩ := havoid yk hyk hyxk
              rcases hui0 with hu_eq | hu_eq
              · rw [hu_eq] at hyku
                have h1 := hL1_deg_le_one x0 (hN1_sub_L1 i0 hx0)
                have h2 : 2 ≤ (H.neighborFinset x0 ∩ L1).card := by
                  calc 2 = ({x2, yk} : Finset W).card := (card_pair hne2.symm).symm
                    _ ≤ _ := card_le_card fun w hw => by
                      rcases mem_insert.mp hw with rfl | hw
                      · exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr ex02, hN1_sub_L1 _ hx2⟩
                      · rw [mem_singleton.mp hw]; exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyku.symm, hN1_sub_L1 k hyk⟩
                omega
              · rw [hu_eq] at hyku
                have h1 := hL1_deg_le_one y0 (hN1_sub_L1 i0 hy0)
                have h2 : 2 ≤ (H.neighborFinset y0 ∩ L1).card := by
                  calc 2 = ({y3, yk} : Finset W).card := (card_pair hne3.symm).symm
                    _ ≤ _ := card_le_card fun w hw => by
                      rcases mem_insert.mp hw with rfl | hw
                      · exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr ey03, hN1_sub_L1 _ hy3⟩
                      · rw [mem_singleton.mp hw]; exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyku.symm, hN1_sub_L1 k hyk⟩
                omega
            rw [hNk, sum_pair hyxk.symm, hxk1, hyk0]
          have hL1_deg_2 : ∑ u ∈ N1 (i0 + 2), (H.neighborFinset u ∩ L1).card = 1 :=
            hL1_deg_other (i0 + 2) x2 ((by decide : ∀ a : Fin 5, a + 2 ≠ a) i0) hx2 (Or.inl ex02)
              (fun w hw hne => ⟨hne, hN1_disj (i0 + 2) (i0 + 3) ((by decide : ∀ a : Fin 5, a + 2 ≠ a + 3) i0) w hw y3 hy3⟩)
          have hL1_deg_3 : ∑ u ∈ N1 (i0 + 3), (H.neighborFinset u ∩ L1).card = 1 :=
            hL1_deg_other (i0 + 3) y3 ((by decide : ∀ a : Fin 5, a + 3 ≠ a) i0) hy3 (Or.inr ey03)
              (fun w hw hne => ⟨hN1_disj (i0 + 3) (i0 + 2) ((by decide : ∀ a : Fin 5, a + 3 ≠ a + 2) i0) w hw x2 hx2, hne⟩)
          exact subcase_v_edges_bound H h4 htri hc4 hno8 c hc_inj hc_adj N1 hN1_adj hN1_notC hN1_disj hN1_card
            L2 L3 L3_hit L3_free P1 P2 P2t P1i T e21t e23t hL2C hL2L1
            (fun t => filter_subset _ _) (filter_subset _ _)
            (fun t x hx => (mem_filter.mp hx).2) hT_mem
            hcard_total hL3_split
            (by omega : 2 * P2.card + P1.card + 4 = 30) hP2_ge4 hP2_sum_t hP2t_le2
            he_t_sum he23t_le he23t_le3 htype_free_bound hL3free_dist2 he21t_le_P1i hP1i_eq
            i0 hx0 hy0 hyx0 hNi0' hx2 hy3 ex02 ey03 hsum_i0 hL1_deg_2 hL1_deg_3
  exact ⟨h40, hdiam4⟩

end W2Girth5C5Bound
-- ===== End Girth5C5Bound.lean =====

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R2

open SimpleGraph Finset

private lemma copy_of_hole {W : Type} {H : SimpleGraph W}
    {m : ℕ} (hm : 3 ≤ m) {f : Fin m → W}
    (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin m, H.Adj (f i) (f j) ↔
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) :
    cycleGraph m ⊑ H := by
  refine OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2.copy_of_periodic H m (by omega)
    (fun n => f ⟨n % m, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
  · intro n; simp only [Nat.add_mod_right]
  · intro n
    rw [hadj]
    left
    change (n % m + 1) % m = (n + 1) % m
    rw [Nat.add_mod n 1 m, Nat.mod_eq_of_lt (by omega : 1 < m)]
  · intro a b ha hb hab
    have h := hinj hab
    rw [Fin.mk.injEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
    exact h

private lemma even_of_bipartite_hole {W : Type} {H : SimpleGraph W}
    {c : W → Fin 2} (hc : ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v)
    {m : ℕ} (hm : 3 ≤ m) {f : Fin m → W}
    (hadj : ∀ i j : Fin m, H.Adj (f i) (f j) ↔
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) :
    Even m := by
  have hstep : ∀ j (hj : j < m), c (f ⟨j, hj⟩) =
      if j % 2 = 0 then c (f ⟨0, by omega⟩) else 1 - c (f ⟨0, by omega⟩) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      have had : H.Adj (f ⟨k, hk'⟩) (f ⟨k + 1, hk⟩) :=
        (hadj ⟨k, hk'⟩ ⟨k + 1, hk⟩).mpr (Or.inl (Nat.mod_eq_of_lt hk))
      have hne := hc had
      have hprev := ih hk'
      have h0 := (c (f ⟨0, by omega⟩)).isLt
      have hcur := (c (f ⟨k + 1, hk⟩)).isLt
      by_cases hpar : k % 2 = 0
      · have hpar1 : (k + 1) % 2 ≠ 0 := by omega
        rw [if_neg hpar1]
        rw [if_pos hpar] at hprev
        rw [hprev] at hne
        exact (by decide : ∀ a b : Fin 2, a ≠ b → b = 1 - a) _ _ hne
      · have hpar1 : (k + 1) % 2 = 0 := by omega
        rw [if_pos hpar1]
        rw [if_neg hpar] at hprev
        rw [hprev] at hne
        exact (by decide : ∀ a b : Fin 2, 1 - a ≠ b → b = a) _ _ hne
  have hclose : H.Adj (f ⟨m - 1, by omega⟩) (f ⟨0, by omega⟩) := by
    rw [hadj]
    left
    have : (m - 1) + 1 = m := by omega
    simp [this]
  have hne := hc hclose
  have hlast := hstep (m - 1) (by omega)
  by_contra hodd
  have hm1_even : (m - 1) % 2 = 0 := by
    rw [Nat.even_iff] at hodd
    omega
  rw [if_pos hm1_even] at hlast
  exact hne hlast

/-- Girth-5 branch (`C₅` present): connected 4-regular `C₃,C₄,C₈,C₁₆`-free graphs on `≥ 40` vertices
with diameter `≥ 4`, an induced hole of length `≥ 5`, and an induced `P₅`, targeting `C_{2^k}` (`k ≥ 5`). -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (¬ cycleGraph 8 ⊑ H) → (¬ cycleGraph 16 ⊑ H) →
    cycleGraph 5 ⊑ H →
    40 ≤ Fintype.card W →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → W), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, H.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Bipartite girth `≥ 6` branch: connected balanced bipartite 4-regular `C₄,C₈,C₁₆`-free graphs
with `|W₀| = |W₁| ≥ 26`, `|W| ≥ 52`, diameter `≥ 4` within each color class from every vertex,
girth-10 Moore bound `|W| ≥ 242` when `C₆`-free, an even hole `≥ 6`, and an induced `P₅`. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (¬ cycleGraph 5 ⊑ H) → (¬ cycleGraph 8 ⊑ H) → (¬ cycleGraph 16 ⊑ H) →
    52 ≤ Fintype.card W →
    (∃ c : W → Fin 2, (∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) ∧
      (Finset.univ.filter fun v => c v = 0).card = (Finset.univ.filter fun v => c v = 1).card ∧
      (∀ i : Fin 2, 26 ≤ (Finset.univ.filter fun v => c v = i).card) ∧
      (∀ u : W, ∃ v : W, c v = c u ∧ ∀ p : H.Walk u v, 4 ≤ p.length) ∧
      ((¬ cycleGraph 6 ⊑ H) →
        (∀ i : Fin 2, 121 ≤ (Finset.univ.filter fun v => c v = i).card) ∧
        242 ≤ Fintype.card W)) →
    (∃ (m : ℕ) (f : Fin m → W), 6 ≤ m ∧ Even m ∧ Function.Injective f ∧
      ∀ i j : Fin m, H.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Non-bipartite girth-6 branch (`C₆` present): connected non-bipartite 4-regular
`C₃,C₄,C₅,C₈,C₁₆`-free graphs on `≥ 51` vertices with diameter `≥ 4` from every vertex,
an induced hole `≥ 6`, and an induced `P₅`. -/
def H3 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (¬ ∃ c : W → Fin 2, ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) →
    (¬ cycleGraph 5 ⊑ H) → cycleGraph 6 ⊑ H →
    (¬ cycleGraph 8 ⊑ H) → (¬ cycleGraph 16 ⊑ H) →
    51 ≤ Fintype.card W →
    (∀ u : W, ∃ v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → W), 6 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, H.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Non-bipartite girth `≥ 7` branch: connected non-bipartite 4-regular `C₃,C₄,C₅,C₆,C₈,C₁₆`-free
graphs on `≥ 125` vertices (`≥ 161` if also `C₇`-free) with diameter `≥ 4` from every vertex,
an induced hole `≥ 7`, and an induced `P₅`. -/
def H4 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (¬ ∃ c : W → Fin 2, ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) →
    (¬ cycleGraph 5 ⊑ H) → (¬ cycleGraph 6 ⊑ H) →
    (¬ cycleGraph 8 ⊑ H) → (¬ cycleGraph 16 ⊑ H) →
    125 ≤ Fintype.card W →
    ((¬ cycleGraph 7 ⊑ H) → 161 ≤ Fintype.card W) →
    (∀ u : W, ∃ v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → W), 7 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, H.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4 W H _ _ hne hdeg hsq htri
  classical
  obtain ⟨v0⟩ := hne
  let S : Set W := {x | H.Reachable v0 x}
  have hcomp := W2QuarticStruct.component_reduction (G := H) v0 hdeg hsq
    (fun a b ha hb hab => htri v0 a b ha hab hb.symm)
  obtain ⟨hconn, hdeg', hsq', _, hlift⟩ := hcomp
  let H' : SimpleGraph S := H.induce S
  have hneS : Nonempty S := ⟨⟨v0, SimpleGraph.Reachable.refl v0⟩⟩
  have htri' : ∀ a b c : S, H'.Adj a b → H'.Adj b c → ¬ H'.Adj c a :=
    fun a b c e1 e2 e3 => htri a.val b.val c.val e1 e2 e3
  by_cases h8 : cycleGraph 8 ⊑ H'
  · exact ⟨3, le_rfl, hlift 8 h8⟩
  by_cases h16 : cycleGraph 16 ⊑ H'
  · exact ⟨4, by norm_num, hlift 16 h16⟩
  have hno4 : ¬ ∃ (v : S) (w : H'.Walk v v), w.IsCycle ∧ w.length = 4 :=
    W2QuarticStruct.no_cycle4_of_quad hsq'
  have hno8 : ¬ ∃ (v : S) (w : H'.Walk v v), w.IsCycle ∧ w.length = 8 := by
    rintro ⟨v, w, hcyc, hlen⟩
    exact h8 (W2QuarticStruct.copy_of_isCycle (by norm_num) w hcyc hlen)
  have hdeg3 : ∀ v : S, 3 ≤ H'.degree v := fun v => by rw [hdeg' v]; decide
  have hhole5 := W2HoleP5.exists_hole_ge_five (G := H') hdeg3 hno4
  have hp5 : ∃ v0 v1 v2 v3 v4 : S, [v0, v1, v2, v3, v4].Nodup ∧
      H'.Adj v0 v1 ∧ H'.Adj v1 v2 ∧ H'.Adj v2 v3 ∧ H'.Adj v3 v4 ∧
      ¬ H'.Adj v0 v2 ∧ ¬ H'.Adj v0 v3 ∧ ¬ H'.Adj v0 v4 ∧
      ¬ H'.Adj v1 v3 ∧ ¬ H'.Adj v1 v4 ∧ ¬ H'.Adj v2 v4 := by
    by_contra hno
    exact hno4 (W2HoleP5.c4_of_p5_free (G := H') hdeg3 hno)
  by_cases hc5 : cycleGraph 5 ⊑ H'
  · have ⟨h40, hdiam⟩ := W2Girth5C5Bound.forty_and_diam4_of_girth5_c5_no_c8 H' hdeg' htri' hsq' hno8 hc5
    obtain ⟨k, hk5, hcyc⟩ := h1 S H' hconn hdeg' hsq' htri' h8 h16 hc5 h40 hdiam hhole5 hp5
    exact ⟨k, by omega, hlift (2 ^ k) hcyc⟩
  have hno5 : ¬ ∃ (v : S) (w : H'.Walk v v), w.IsCycle ∧ w.length = 5 := by
    rintro ⟨v, w, hcyc, hlen⟩
    exact hc5 (W2QuarticStruct.copy_of_isCycle (by norm_num) w hcyc hlen)
  have hhole6 : ∃ (m : ℕ) (f : Fin m → S), 6 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, H'.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
    obtain ⟨m, f, hm5, hinj, hadj⟩ := hhole5
    have hne5 : m ≠ 5 := fun h => hc5 (h ▸ copy_of_hole (by omega) hinj hadj)
    exact ⟨m, f, by omega, hinj, hadj⟩
  by_cases hbip : ∃ c : S → Fin 2, ∀ ⦃u v⦄, H'.Adj u v → c u ≠ c v
  · obtain ⟨c, hc⟩ := hbip
    have ⟨heq, _, _, hdiam_bip, hg10⟩ := W2QuarticStruct.bipartite_quartic_bounds
      (G := H') hdeg' c hc hno4 hno8
    have ⟨h51, _⟩ := W2Girth6Order51.fifty_one_and_diam4_of_girth6_no_c8 H' hdeg' htri' hsq' hno5 hno8
    have hsum_col : (Finset.univ.filter fun v : S => c v = 0).card +
        (Finset.univ.filter fun v : S => c v = 1).card = Fintype.card S := by
      have hdisj : Disjoint (Finset.univ.filter fun v : S => c v = 0)
          (Finset.univ.filter fun v : S => c v = 1) := by
        rw [Finset.disjoint_left]; intro v hv0 hv1
        have h0 := (Finset.mem_filter.mp hv0).2
        have h1 := (Finset.mem_filter.mp hv1).2
        omega
      have hun : (Finset.univ.filter fun v : S => c v = 0) ∪
          (Finset.univ.filter fun v : S => c v = 1) = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (c v)
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
    have h52 : 52 ≤ Fintype.card S := by omega
    have h26 : ∀ i : Fin 2, 26 ≤ (Finset.univ.filter fun v : S => c v = i).card := by
      intro i
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) i with rfl | rfl <;> omega
    have hg10' : (¬ cycleGraph 6 ⊑ H') →
        (∀ i : Fin 2, 121 ≤ (Finset.univ.filter fun v : S => c v = i).card) ∧
        242 ≤ Fintype.card S := fun hno6c => hg10 (by
      rintro ⟨v, w, hcyc, hlen⟩
      exact hno6c (W2QuarticStruct.copy_of_isCycle (by norm_num) w hcyc hlen))
    have hhole_even : ∃ (m : ℕ) (f : Fin m → S), 6 ≤ m ∧ Even m ∧ Function.Injective f ∧
        ∀ i j : Fin m, H'.Adj (f i) (f j) ↔
          (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
      obtain ⟨m, f, hm6, hinj, hadj⟩ := hhole6
      exact ⟨m, f, hm6, even_of_bipartite_hole hc (by omega) hadj, hinj, hadj⟩
    obtain ⟨k, hk5, hcyc⟩ := h2 S H' hconn hdeg' hsq' hc5 h8 h16 h52
      ⟨c, hc, heq, h26, hdiam_bip, hg10'⟩ hhole_even hp5
    exact ⟨k, by omega, hlift (2 ^ k) hcyc⟩
  · by_cases hc6 : cycleGraph 6 ⊑ H'
    · have ⟨h51, hdiam⟩ := W2Girth6Order51.fifty_one_and_diam4_of_girth6_no_c8
        H' hdeg' htri' hsq' hno5 hno8
      obtain ⟨k, hk5, hcyc⟩ := h3 S H' hconn hdeg' hsq' htri' hbip hc5 hc6 h8 h16
        h51 hdiam hhole6 hp5
      exact ⟨k, by omega, hlift (2 ^ k) hcyc⟩
    · have hno6 : ¬ ∃ (v : S) (w : H'.Walk v v), w.IsCycle ∧ w.length = 6 := by
        rintro ⟨v, w, hcyc, hlen⟩
        exact hc6 (W2QuarticStruct.copy_of_isCycle (by norm_num) w hcyc hlen)
      have ⟨h125, hdiam⟩ := W2Girth7Order125.one_twenty_five_and_diam4_of_girth7_no_c8
        H' hdeg' htri' hsq' hno5 hno6 hno8
      have h161 : (¬ cycleGraph 7 ⊑ H') → 161 ≤ Fintype.card S := fun hno7c =>
        W2Girth7Order125.one_sixty_one_of_girth9 H' hdeg' htri' hsq' hno5 hno6 (by
          rintro ⟨v, w, hcyc, hlen⟩
          exact hno7c (W2QuarticStruct.copy_of_isCycle (by norm_num) w hcyc hlen)) hno8
      have hhole7 : ∃ (m : ℕ) (f : Fin m → S), 7 ≤ m ∧ Function.Injective f ∧
          ∀ i j : Fin m, H'.Adj (f i) (f j) ↔
            (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
        obtain ⟨m, f, hm6, hinj, hadj⟩ := hhole6
        have hne6 : m ≠ 6 := fun h => hc6 (h ▸ copy_of_hole (by omega) hinj hadj)
        exact ⟨m, f, by omega, hinj, hadj⟩
      obtain ⟨k, hk5, hcyc⟩ := h4 S H' hconn hdeg' hsq' htri' hbip hc5 hc6 h8 h16
        h125 h161 hdiam hhole7 hp5
      exact ⟨k, by omega, hlift (2 ^ k) hcyc⟩

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R2
