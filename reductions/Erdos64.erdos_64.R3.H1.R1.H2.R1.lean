import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1
import Mathlib

/-!
# Deep 4-way cut-block reduction of 2-connected `δ ≥ 3` heavy-edge Erdős–Gyárfás graphs

Reduction `Erdos64.erdos_64.R3.H1.R1.H2.R1` of step `Erdos64.erdos_64.R3.H1.R1.H2`:
lifts the target exponent to `k ≥ 5` (`¬ C₄, ¬ C₈, ¬ C₁₆`), adds peeling sparsity
(`∑_{x ∈ H} deg_H(x) ≤ 4|H| - 6`, `6 ≤ e(H, L)`, `2 ≤ |L|`), explicit heavy-edge 2-cut
decomposition `V = {z} ⊔ S₁ ⊔ S₂` with degree-3 vertices and `z`-neighbors on both sides,
unconditional cross-cut diameter `diam(G) ≥ 4`, induced hole `≥ 5` (`≥ 6` in girth `≥ 6`
and even `≥ 6` in bipartite), induced `P₅`, and sharp doubled cut-side order bounds:
- `H1` (bipartite): `13 ≤ |S₁|, |S₂|`, `27 ≤ |V|` (`19 ≤ |S₁|, |S₂|`, `39 ≤ |V|` if `¬ C₆`).
- `H2` (non-bipartite, girth `≥ 6`): `13 ≤ |S₁|, |S₂|`, `27 ≤ |V|` (`19`, `39` if `¬ C₆`).
- `H3` (non-bipartite, girth `5` with `C₅`): `10 ≤ |S₁|, |S₂|`, `21 ≤ |V|`.
- `H4` (triangle-containing): `9 ≤ |S₁|, |S₂|`, `19 ≤ |V|`.

Credit: @animeinc
-/

namespace W2HoleP5
open SimpleGraph Finset
universe u
variable {V : Type u} {G : SimpleGraph V}
private def HasHoleGe (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (f : Fin k → V),
    m ≤ k ∧
    Function.Injective f ∧
    ∀ i j : Fin k, G.Adj (f i) (f j) ↔
      (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val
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
private theorem dirac_simplicial [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hchordal : ¬ HasHoleGe G 4) :
    (∀ u v : V, u ≠ v → G.Adj u v) ∨
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      (∀ a b, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b) ∧
      (∀ a b, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) := by
  classical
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
    have hS_clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y := by
      intro x hxS y hyS hxy
      by_contra hnxy
      obtain ⟨⟨ax, ⟨haxR, hrax⟩, hxax⟩, ⟨bx, ⟨hbxR, hrbx⟩, hxbx⟩⟩ := hS_nbrs x hxS
      obtain ⟨⟨ay, ⟨hayR, hray⟩, hyay⟩, ⟨by_, ⟨hbyR, hrby⟩, hyby⟩⟩ := hS_nbrs y hyS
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
      let C : List W := x :: (LA ++ (y :: LB))
      have hLA_pos : 0 < LA.length := List.length_pos_of_ne_nil hLA_ne
      have hLB_pos : 0 < LB.length := List.length_pos_of_ne_nil hLB_ne
      have hClen : C.length = 2 + LA.length + LB.length := by
        simp [C]; omega
      have hCge4 : 4 ≤ C.length := by omega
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
      let f : Fin C.length → W := fun i => C[i.val]
      have hf_inj : Function.Injective f := List.nodup_iff_injective_getElem.mp hC_nd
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
      apply hch
      refine ⟨C.length, f, hCge4, hf_inj, ?_⟩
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
      intro i j
      constructor
      · intro hadj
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
  ·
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
  ·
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

namespace W2CutBlockCore
open SimpleGraph Finset
private lemma sum_filter_adj_comm
    {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ x ∈ A, (B.filter (G.Adj x)).card = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun hyx => h hyx.symm
    simp [h, h']
private lemma cycle4
    {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨Walk.IsPath.mk' ?_, by simp⟩
  change [b, c, d, a].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hbc, hbd, hab.symm⟩, ⟨hcd, hac.symm⟩, had.symm⟩
private lemma no_two_common_of_no4
    {V : Type*} {G : SimpleGraph V}
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {p q u v : V} (hpq : p ≠ q) (huv : u ≠ v)
    (h1 : G.Adj p u) (h2 : G.Adj u q) (h3 : G.Adj q v) (h4 : G.Adj v p) : False :=
  no4 (cycle4 (G.ne_of_adj h1) hpq (G.ne_of_adj h4).symm
    (G.ne_of_adj h2) huv (G.ne_of_adj h3) h1 h2 h3 h4)
private lemma cycle5
    {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hnd : [b, c, d, e, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d)
    (e4 : G.Adj d e) (e5 : G.Adj e a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma cycle6
    {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (hnd : [b, c, d, e, f, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d)
    (e4 : G.Adj d e) (e5 : G.Adj e f) (e6 : G.Adj f a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 .nil))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma cycle8
    {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : [v1, v2, v3, v4, v5, v6, v7, v0].Nodup)
    (e1 : G.Adj v0 v1) (e2 : G.Adj v1 v2) (e3 : G.Adj v2 v3) (e4 : G.Adj v3 v4)
    (e5 : G.Adj v4 v5) (e6 : G.Adj v5 v6) (e7 : G.Adj v6 v7) (e8 : G.Adj v7 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨v0, .cons e1 (.cons e2 (.cons e3 (.cons e4
    (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
theorem peeling_edge_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hpeel : ∀ (T : Finset V) (r : V), (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) →
      ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2)
    (T : Finset V) (hT : ∀ x ∈ T, 3 < G.degree x) (hT2 : 2 ≤ T.card) :
    ∑ x ∈ T, (T.filter (G.Adj x)).card ≤ 4 * T.card - 6 := by
  have _ := hmin
  suffices hmain : ∀ n : ℕ, ∀ T : Finset V, T.card = n →
      (∀ x ∈ T, 3 < G.degree x) → 2 ≤ T.card →
      ∑ x ∈ T, (T.filter (G.Adj x)).card ≤ 4 * T.card - 6 from
    hmain T.card T rfl hT hT2
  intro n
  induction n with
  | zero =>
    intro T hn _ h2
    omega
  | succ k ih =>
    intro T hn hT' h2
    by_cases hk : k = 1
    · have hcard2 : T.card = 2 := by omega
      have hle1 : ∀ x ∈ T, (T.filter (G.Adj x)).card ≤ 1 := by
        intro x hx
        have hsub : T.filter (G.Adj x) ⊆ T.erase x := by
          intro y hy
          rw [mem_filter] at hy
          rw [mem_erase]
          exact ⟨(G.ne_of_adj hy.2).symm, hy.1⟩
        have hce : (T.erase x).card = 1 := by
          rw [card_erase_of_mem hx, hcard2]
        exact (card_le_card hsub).trans hce.le
      calc
        ∑ x ∈ T, (T.filter (G.Adj x)).card ≤ ∑ _x ∈ T, 1 := Finset.sum_le_sum hle1
        _ = T.card := by simp
        _ ≤ 4 * T.card - 6 := by omega
    · have hk2 : 2 ≤ k := by omega
      have hne : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨r, hr⟩ := hne
      have hexr : ∃ x ∈ T, x ≠ r := by
        have hpos : 0 < (T.erase r).card := by
          rw [card_erase_of_mem hr]
          omega
        obtain ⟨x, hx⟩ := card_pos.mp hpos
        exact ⟨x, mem_of_mem_erase hx, ne_of_mem_erase hx⟩
      obtain ⟨x, hxT, _, hxdeg⟩ := hpeel T r hexr hT'
      let T' : Finset V := T.erase x
      have hT'card : T'.card = k := by
        rw [card_erase_of_mem hxT, hn]
        omega
      have hIH : ∑ y ∈ T', (T'.filter (G.Adj y)).card ≤ 4 * T'.card - 6 :=
        ih T' hT'card (fun y hy => hT' y (mem_of_mem_erase hy)) (by omega)
      have hsplit : ∑ y ∈ T, (T.filter (G.Adj y)).card =
          (T.filter (G.Adj x)).card + ∑ y ∈ T', (T.filter (G.Adj y)).card :=
        (Finset.add_sum_erase T (fun y => (T.filter (G.Adj y)).card) hxT).symm
      have hstep : ∀ y ∈ T', (T.filter (G.Adj y)).card =
          (T'.filter (G.Adj y)).card + if G.Adj x y then 1 else 0 := by
        intro y hy
        by_cases hxy : G.Adj x y
        · have heq : T.filter (G.Adj y) = insert x (T'.filter (G.Adj y)) := by
            ext w
            simp only [T', mem_filter, mem_insert, mem_erase]
            constructor
            · rintro ⟨hwT, hyw⟩
              by_cases hwx : w = x
              · exact Or.inl hwx
              · exact Or.inr ⟨⟨hwx, hwT⟩, hyw⟩
            · rintro (rfl | ⟨⟨_, hwT⟩, hyw⟩)
              · exact ⟨hxT, hxy.symm⟩
              · exact ⟨hwT, hyw⟩
          have hxnot : x ∉ T'.filter (G.Adj y) := by
            simp [T']
          rw [heq, card_insert_of_notMem hxnot, if_pos hxy]
        · have heq : T.filter (G.Adj y) = T'.filter (G.Adj y) := by
            ext w
            simp only [T', mem_filter, mem_erase]
            constructor
            · rintro ⟨hwT, hyw⟩
              refine ⟨⟨?_, hwT⟩, hyw⟩
              rintro rfl
              exact hxy hyw.symm
            · rintro ⟨⟨_, hwT⟩, hyw⟩
              exact ⟨hwT, hyw⟩
          rw [heq, if_neg hxy, Nat.add_zero]
      have hsum_step : ∑ y ∈ T', (T.filter (G.Adj y)).card =
          (∑ y ∈ T', (T'.filter (G.Adj y)).card) + ∑ y ∈ T', (if G.Adj x y then 1 else 0) := by
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      have hsum_ind : (∑ y ∈ T', if G.Adj x y then 1 else 0) = (T.filter (G.Adj x)).card := by
        rw [← Finset.card_filter]
        congr 1
        ext y
        simp only [T', mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨_, hyT⟩, hxy⟩
          exact ⟨hyT, hxy⟩
        · rintro ⟨hyT, hxy⟩
          exact ⟨⟨(G.ne_of_adj hxy).symm, hyT⟩, hxy⟩
      omega
theorem deg3_ge_two_of_peeling
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hex : ∃ a b : V, G.Adj a b ∧ 3 < G.degree a ∧ 3 < G.degree b)
    (hpeel : ∀ (T : Finset V) (r : V), (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) →
      ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2) :
    let H := Finset.univ.filter (fun x : V => 4 ≤ G.degree x)
    let L := Finset.univ.filter (fun x : V => G.degree x = 3)
    2 ≤ H.card ∧
    ∑ x ∈ H, (H.filter (G.Adj x)).card ≤ 4 * H.card - 6 ∧
    6 ≤ ∑ x ∈ H, (L.filter (G.Adj x)).card ∧
    2 ≤ L.card := by
  dsimp only
  set H := Finset.univ.filter (fun x : V => 4 ≤ G.degree x)
  set L := Finset.univ.filter (fun x : V => G.degree x = 3)
  obtain ⟨a, b, hab, ha, hb⟩ := hex
  have hH2 : 2 ≤ H.card := by
    have hsub : ({a, b} : Finset V) ⊆ H := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hpair : ({a, b} : Finset V).card = 2 := card_pair (G.ne_of_adj hab)
    exact hpair ▸ card_le_card hsub
  have hHdeg : ∀ x ∈ H, 3 < G.degree x := by
    intro x hx
    have := (mem_filter.mp hx).2
    omega
  have hpeel_H : ∑ x ∈ H, (H.filter (G.Adj x)).card ≤ 4 * H.card - 6 :=
    peeling_edge_bound G hmin hpeel H hHdeg hH2
  have hdeg_split : ∀ x : V,
      G.degree x = (H.filter (G.Adj x)).card + (L.filter (G.Adj x)).card := by
    intro x
    have hdisj : Disjoint (H.filter (G.Adj x)) (L.filter (G.Adj x)) := by
      rw [Finset.disjoint_left]
      intro y hyH hyL
      simp only [H, L, mem_filter, mem_univ, true_and] at hyH hyL
      omega
    have hunion : H.filter (G.Adj x) ∪ L.filter (G.Adj x) = G.neighborFinset x := by
      ext y
      simp only [H, L, mem_union, mem_filter, mem_univ, true_and, mem_neighborFinset]
      have hmy := hmin y
      constructor
      · rintro (⟨_, hxy⟩ | ⟨_, hxy⟩) <;> exact hxy
      · intro hxy
        by_cases h4 : 4 ≤ G.degree y
        · exact Or.inl ⟨h4, hxy⟩
        · exact Or.inr ⟨by omega, hxy⟩
    rw [← card_neighborFinset_eq_degree, ← hunion, card_union_of_disjoint hdisj]
  have hsum_deg : 4 * H.card ≤ ∑ x ∈ H, G.degree x := by
    calc
      4 * H.card = ∑ _x ∈ H, 4 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ H, G.degree x := Finset.sum_le_sum fun x hx => (mem_filter.mp hx).2
  have hsum_eq : ∑ x ∈ H, G.degree x =
      (∑ x ∈ H, (H.filter (G.Adj x)).card) + ∑ x ∈ H, (L.filter (G.Adj x)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hdeg_split x
  have hHL6 : 6 ≤ ∑ x ∈ H, (L.filter (G.Adj x)).card := by
    omega
  have hdc : ∑ x ∈ H, (L.filter (G.Adj x)).card = ∑ y ∈ L, (H.filter (G.Adj y)).card :=
    sum_filter_adj_comm G H L
  have hL_ub : ∑ y ∈ L, (H.filter (G.Adj y)).card ≤ 3 * L.card := by
    calc
      ∑ y ∈ L, (H.filter (G.Adj y)).card ≤ ∑ _y ∈ L, 3 := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hsub : H.filter (G.Adj y) ⊆ G.neighborFinset y := by
          intro x hx
          rw [mem_neighborFinset]
          exact (mem_filter.mp hx).2
        have hy3 : G.degree y = 3 := (mem_filter.mp hy).2
        rw [← hy3, ← card_neighborFinset_eq_degree]
        exact card_le_card hsub
      _ = 3 * L.card := by simp [Nat.mul_comm]
  have hL2 : 2 ≤ L.card := by
    omega
  exact ⟨hH2, hpeel_H, hHL6, hL2⟩
private lemma cut_one_side_props
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hcut : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    (hpeel : ∀ (T : Finset V) (r : V), (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) →
      ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2)
    {a b z : V} {S₁ S₂ : Finset V}
    (ha4 : 4 ≤ G.degree a) (haS : a ∈ S₁) (hz1 : z ∉ S₁)
    (huniv : insert z (S₁ ∪ S₂) = Finset.univ)
    (hcross : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = a ∧ y = b) :
    (∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) ∧
    (∃ u ∈ S₁, u ≠ a ∧ G.Adj z u) ∧
    (∃ l ∈ S₁, G.degree l = 3) := by
  have hmem_all : ∀ v : V, v = z ∨ v ∈ S₁ ∨ v ∈ S₂ := by
    intro v
    have hv : v ∈ insert z (S₁ ∪ S₂) := by rw [huniv]; exact mem_univ v
    simpa [mem_insert, mem_union] using hv
  have hdeg1 : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      have hsub : G.neighborFinset x ⊆ insert b (G.neighborFinset x ∩ insert z S₁) := by
        intro y hy
        have hxy : G.Adj x y := (mem_neighborFinset G x y).mp hy
        rcases hmem_all y with rfl | hy1 | hy2
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, mem_insert_self _ _⟩)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, mem_insert_of_mem hy1⟩)
        · have hxb := hcross x hx y hy2 hxy
          rw [hxb.2]
          exact mem_insert_self _ _
      have hle := card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hle
      have hins := card_insert_le b (G.neighborFinset x ∩ insert z S₁)
      omega
    · have hsub : G.neighborFinset x ⊆ G.neighborFinset x ∩ insert z S₁ := by
        intro y hy
        have hxy : G.Adj x y := (mem_neighborFinset G x y).mp hy
        rcases hmem_all y with rfl | hy1 | hy2
        · exact mem_inter.mpr ⟨hy, mem_insert_self _ _⟩
        · exact mem_inter.mpr ⟨hy, mem_insert_of_mem hy1⟩
        · exact absurd (hcross x hx y hy2 hxy).1 hxa
      have hle := card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hle
      have hx3 := hmin x
      omega
  have hex_other : ∃ x ∈ S₁, x ≠ a := by
    have ha3 := hdeg1 a haS
    have hpos : 0 < ((G.neighborFinset a ∩ insert z S₁).erase z).card := by
      have hle : (G.neighborFinset a ∩ insert z S₁).card - 1 ≤
          ((G.neighborFinset a ∩ insert z S₁).erase z).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    rw [mem_erase, mem_inter, mem_neighborFinset, mem_insert] at hx
    rcases hx.2.2 with rfl | hx1
    · exact absurd rfl hx.1
    · exact ⟨x, hx1, (G.ne_of_adj hx.2.1).symm⟩
  have hzu : ∃ u ∈ S₁, u ≠ a ∧ G.Adj z u := by
    obtain ⟨u, huS, hua, y, hyS, huy⟩ :=
      hcut a (S₁ : Set V) haS (by obtain ⟨x, hx, hxa⟩ := hex_other; exact ⟨x, hx, hxa⟩) ⟨z, hz1⟩
    have huS' : u ∈ S₁ := huS
    have hyS' : y ∉ S₁ := hyS
    rcases hmem_all y with rfl | hy1 | hy2
    · exact ⟨u, huS', hua, huy.symm⟩
    · exact absurd hy1 hyS'
    · exact absurd (hcross u huS' y hy2 huy).1 hua
  have hdeg3 : ∃ l ∈ S₁, G.degree l = 3 := by
    by_contra hno
    push Not at hno
    have hgt3 : ∀ x ∈ S₁, 3 < G.degree x := by
      intro x hx
      have h1 := hmin x
      have h2 := hno x hx
      omega
    obtain ⟨x, hxS, hxa, hx2⟩ := hpeel S₁ a hex_other hgt3
    have hsub : G.neighborFinset x ⊆ insert z (S₁.filter (G.Adj x)) := by
      intro y hy
      have hxy : G.Adj x y := (mem_neighborFinset G x y).mp hy
      rcases hmem_all y with rfl | hy1 | hy2
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hy1, hxy⟩)
      · exact absurd (hcross x hxS y hy2 hxy).1 hxa
    have hle := card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hle
    have hins := card_insert_le z (S₁.filter (G.Adj x))
    have hxgt := hgt3 x hxS
    omega
  exact ⟨hdeg1, hzu, hdeg3⟩
theorem cut_side_partition
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hcut : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    (hpeel : ∀ (T : Finset V) (r : V), (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) →
      ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2)
    {a b : V} (hab : G.Adj a b) (ha : 3 < G.degree a) (hb : 3 < G.degree b)
    (hsep : ∃ z : V, ∃ S : Set V, z ∈ S ∧
      ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
      ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) :
    ∃ (a' b' z : V) (S₁ S₂ : Finset V),
      G.Adj a' b' ∧ 4 ≤ G.degree a' ∧ 4 ≤ G.degree b' ∧
      a' ∈ S₁ ∧ b' ∈ S₂ ∧ z ∉ S₁ ∧ z ∉ S₂ ∧ Disjoint S₁ S₂ ∧
      insert z (S₁ ∪ S₂) = Finset.univ ∧
      (∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = a' ∧ y = b') ∧
      (∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) ∧
      (∀ y ∈ S₂, 3 ≤ (G.neighborFinset y ∩ insert z S₂).card) ∧
      (∃ u₁ ∈ S₁, u₁ ≠ a' ∧ G.Adj z u₁) ∧
      (∃ u₂ ∈ S₂, u₂ ≠ b' ∧ G.Adj z u₂) ∧
      (∃ l₁ ∈ S₁, G.degree l₁ = 3) ∧
      (∃ l₂ ∈ S₂, G.degree l₂ = 3) := by
  classical
  obtain ⟨z, S, hzS, hcases, huniq⟩ := hsep
  have hnorm : ∃ a' b' : V,
      G.Adj a' b' ∧ 4 ≤ G.degree a' ∧ 4 ≤ G.degree b' ∧
      a' ∈ S ∧ a' ≠ z ∧ b' ∉ S ∧
      ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a', b') := by
    rcases hcases with ⟨haS, haz, hbS⟩ | ⟨hbS, hbz, haS⟩
    · exact ⟨a, b, hab, by omega, by omega, haS, haz, hbS, huniq⟩
    · refine ⟨b, a, hab.symm, by omega, by omega, hbS, hbz, haS, ?_⟩
      intro x hxS hxz y hyS hxy
      rw [huniq x hxS hxz y hyS hxy, Sym2.eq_swap]
  obtain ⟨a', b', hab', ha4, hb4, ha'S, ha'z, hb'S, huniq'⟩ := hnorm
  let S₁ : Finset V := Finset.univ.filter (fun x => x ∈ S ∧ x ≠ z)
  let S₂ : Finset V := Finset.univ.filter (fun x => x ∉ S)
  have ha'1 : a' ∈ S₁ := by simp [S₁, ha'S, ha'z]
  have hb'2 : b' ∈ S₂ := by simp [S₂, hb'S]
  have hz1 : z ∉ S₁ := by simp [S₁]
  have hz2 : z ∉ S₂ := by simp [S₂, hzS]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, S₂, mem_filter, mem_univ, true_and] at hx1 hx2
    exact hx2 hx1.1
  have huniv : insert z (S₁ ∪ S₂) = Finset.univ := by
    ext x
    simp only [S₁, S₂, mem_insert, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases hxz : x = z
    · exact Or.inl hxz
    · by_cases hxS : x ∈ S
      · exact Or.inr (Or.inl ⟨hxS, hxz⟩)
      · exact Or.inr (Or.inr hxS)
  have hcross : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = a' ∧ y = b' := by
    intro x hx1 y hy2 hxy
    simp only [S₁, S₂, mem_filter, mem_univ, true_and] at hx1 hy2
    have hsym := huniq' x hx1.1 hx1.2 y hy2 hxy
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hx1.1 hb'S
  have huniv2 : insert z (S₂ ∪ S₁) = Finset.univ := by
    rw [Finset.union_comm]
    exact huniv
  have hcross2 : ∀ y ∈ S₂, ∀ x ∈ S₁, G.Adj y x → y = b' ∧ x = a' := by
    intro y hy2 x hx1 hyx
    have h := hcross x hx1 y hy2 hyx.symm
    exact ⟨h.2, h.1⟩
  obtain ⟨hdeg1, hzu1, hl1⟩ := cut_one_side_props G hmin hcut hpeel ha4 ha'1 hz1 huniv hcross
  obtain ⟨hdeg2, hzu2, hl2⟩ := cut_one_side_props G hmin hcut hpeel hb4 hb'2 hz2 huniv2 hcross2
  exact ⟨a', b', z, S₁, S₂, hab', ha4, hb4, ha'1, hb'2, hz1, hz2, hdisj, huniv,
    hcross, hdeg1, hdeg2, hzu1, hzu2, hl1, hl2⟩
theorem exists_nonadj_to_cut_endpoints
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {a z : V} {S₁ : Finset V} (ha : a ∈ S₁) (hz : z ∉ S₁)
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) :
    ∃ u ∈ S₁, u ≠ a ∧ ¬ G.Adj u a ∧ ¬ G.Adj u z := by
  by_contra hno
  push Not at hno
  have hcover : ∀ u ∈ S₁, u ≠ a → G.Adj u a ∨ G.Adj u z := by
    intro u hu hua
    by_cases h1 : G.Adj u a
    · exact Or.inl h1
    · exact Or.inr (hno u hu hua h1)
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  let A : Finset V := G.neighborFinset a ∩ S₁
  let Z : Finset V := (G.neighborFinset z ∩ S₁).erase a
  have hmemA : ∀ u : V, u ∈ A ↔ u ∈ S₁ ∧ G.Adj a u := by
    intro u
    simp only [A, mem_inter, mem_neighborFinset, and_comm]
  have hmemZ : ∀ u : V, u ∈ Z ↔ u ∈ S₁ ∧ u ≠ a ∧ G.Adj z u := by
    intro u
    simp only [Z, mem_erase, mem_inter, mem_neighborFinset]
    tauto
  have ha_notA : a ∉ A := by
    rw [hmemA]; intro h; exact G.loopless.irrefl a h.2
  have hz_notA : z ∉ A := by
    rw [hmemA]; intro h; exact hz h.1
  have ha_notZ : a ∉ Z := by
    rw [hmemZ]; intro h; exact h.2.1 rfl
  have hz_notZ : z ∉ Z := by
    rw [hmemZ]; intro h; exact hz h.1
  have hAZ_cover : ∀ u ∈ S₁, u ≠ a → u ∈ A ∨ u ∈ Z := by
    intro u hu hua
    rcases hcover u hu hua with h1 | h2
    · exact Or.inl ((hmemA u).mpr ⟨hu, h1.symm⟩)
    · exact Or.inr ((hmemZ u).mpr ⟨hu, hua, h2.symm⟩)
  have hA2 : 2 ≤ A.card := by
    have hsub : G.neighborFinset a ∩ insert z S₁ ⊆ insert z A := by
      intro y hy
      rw [mem_inter, mem_neighborFinset, mem_insert] at hy
      rcases hy.2 with rfl | hy1
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((hmemA y).mpr ⟨hy1, hy.1⟩)
    have h3 := hdeg a ha
    have hle := card_le_card hsub
    have hins := card_insert_le z A
    omega
  have hdisjAZ : Disjoint A Z := by
    rw [Finset.disjoint_left]
    intro c hcA hcZ
    obtain ⟨hcS, hac⟩ := (hmemA c).mp hcA
    obtain ⟨_, hca, hzc⟩ := (hmemZ c).mp hcZ
    have hcz : c ≠ z := fun h => hz (h ▸ hcS)
    have hc3 := hdeg c hcS
    have hex_u : ∃ u ∈ ((G.neighborFinset c ∩ insert z S₁).erase a).erase z, True := by
      have hpos : 0 < (((G.neighborFinset c ∩ insert z S₁).erase a).erase z).card := by
        have h1 : (G.neighborFinset c ∩ insert z S₁).card - 1 ≤
            ((G.neighborFinset c ∩ insert z S₁).erase a).card :=
          Finset.pred_card_le_card_erase
        have h2 : ((G.neighborFinset c ∩ insert z S₁).erase a).card - 1 ≤
            (((G.neighborFinset c ∩ insert z S₁).erase a).erase z).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨u, hu⟩ := card_pos.mp hpos
      exact ⟨u, hu, trivial⟩
    obtain ⟨u, hu, _⟩ := hex_u
    rw [mem_erase, mem_erase, mem_inter, mem_neighborFinset, mem_insert] at hu
    obtain ⟨huz, hua, hcu, hu_ins⟩ := hu
    have huS : u ∈ S₁ := by
      rcases hu_ins with rfl | hu1
      · exact absurd rfl huz
      · exact hu1
    have hcu_ne : c ≠ u := G.ne_of_adj hcu
    have hnot_both : ¬ (u ∈ A ∧ u ∈ Z) := by
      rintro ⟨huA, huZ⟩
      exact no_two_common_of_no4 no4 haz hcu_ne hac hzc.symm ((hmemZ u).mp huZ).2.2
        ((hmemA u).mp huA).2.symm
    rcases hAZ_cover u huS hua with huA | huZ
    · have hu_notZ : u ∉ Z := fun h => hnot_both ⟨huA, h⟩
      have hnu_z : ¬ G.Adj z u := fun hzu => hu_notZ ((hmemZ u).mpr ⟨huS, hua, hzu⟩)
      have hpos_v : 0 < (((G.neighborFinset u ∩ insert z S₁).erase a).erase c).card := by
        have hu3 := hdeg u huS
        have h1 : (G.neighborFinset u ∩ insert z S₁).card - 1 ≤
            ((G.neighborFinset u ∩ insert z S₁).erase a).card :=
          Finset.pred_card_le_card_erase
        have h2 : ((G.neighborFinset u ∩ insert z S₁).erase a).card - 1 ≤
            (((G.neighborFinset u ∩ insert z S₁).erase a).erase c).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨v, hv⟩ := card_pos.mp hpos_v
      rw [mem_erase, mem_erase, mem_inter, mem_neighborFinset, mem_insert] at hv
      obtain ⟨hvc, hva, huv, hv_ins⟩ := hv
      have hvz : v ≠ z := by
        rintro rfl
        exact hnu_z huv.symm
      have hvS : v ∈ S₁ := by
        rcases hv_ins with rfl | hv1
        · exact absurd rfl hvz
        · exact hv1
      rcases hAZ_cover v hvS hva with hvA | hvZ
      · exact no_two_common_of_no4 no4 hua.symm hvc.symm hac hcu huv ((hmemA v).mp hvA).2.symm
      · exact no_two_common_of_no4 no4 huz.symm hvc.symm hzc hcu huv ((hmemZ v).mp hvZ).2.2.symm
    · have hu_notA : u ∉ A := fun h => hnot_both ⟨h, huZ⟩
      have hnu_a : ¬ G.Adj a u := fun hau => hu_notA ((hmemA u).mpr ⟨huS, hau⟩)
      have hpos_v : 0 < (((G.neighborFinset u ∩ insert z S₁).erase z).erase c).card := by
        have hu3 := hdeg u huS
        have h1 : (G.neighborFinset u ∩ insert z S₁).card - 1 ≤
            ((G.neighborFinset u ∩ insert z S₁).erase z).card :=
          Finset.pred_card_le_card_erase
        have h2 : ((G.neighborFinset u ∩ insert z S₁).erase z).card - 1 ≤
            (((G.neighborFinset u ∩ insert z S₁).erase z).erase c).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨v, hv⟩ := card_pos.mp hpos_v
      rw [mem_erase, mem_erase, mem_inter, mem_neighborFinset, mem_insert] at hv
      obtain ⟨hvc, hvz, huv, hv_ins⟩ := hv
      have hva : v ≠ a := by
        rintro rfl
        exact hnu_a huv.symm
      have hvS : v ∈ S₁ := by
        rcases hv_ins with rfl | hv1
        · exact absurd rfl hvz
        · exact hv1
      rcases hAZ_cover v hvS hva with hvA | hvZ
      · exact no_two_common_of_no4 no4 hua.symm hvc.symm hac hcu huv ((hmemA v).mp hvA).2.symm
      · exact no_two_common_of_no4 no4 huz.symm hvc.symm hzc hcu huv ((hmemZ v).mp hvZ).2.2.symm
  have hA_nbrs : ∀ x ∈ A, (∃ x' ∈ A, G.Adj x x') ∧ (∃ w ∈ Z, G.Adj x w) := by
    intro x hxA
    obtain ⟨hxS, hax⟩ := (hmemA x).mp hxA
    have hxa : x ≠ a := (G.ne_of_adj hax).symm
    have hxz : x ≠ z := fun h => hz (h ▸ hxS)
    have hx_notZ : x ∉ Z := Finset.disjoint_left.mp hdisjAZ hxA
    have hnzx : ¬ G.Adj z x := fun hzx => hx_notZ ((hmemZ x).mpr ⟨hxS, hxa, hzx⟩)
    have hA1 : (A.filter (G.Adj x)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      by_contra hne
      rw [mem_filter] at hy₁ hy₂
      exact no_two_common_of_no4 no4 hxa.symm hne ((hmemA y₁).mp hy₁.1).2 hy₁.2.symm
        hy₂.2 ((hmemA y₂).mp hy₂.1).2.symm
    have hZ1 : (Z.filter (G.Adj x)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      by_contra hne
      rw [mem_filter] at hw₁ hw₂
      exact no_two_common_of_no4 no4 hxz.symm hne ((hmemZ w₁).mp hw₁.1).2.2 hw₁.2.symm
        hw₂.2 ((hmemZ w₂).mp hw₂.1).2.2.symm
    have hsub : G.neighborFinset x ∩ insert z S₁ ⊆
        insert a (A.filter (G.Adj x) ∪ Z.filter (G.Adj x)) := by
      intro y hy
      rw [mem_inter, mem_neighborFinset, mem_insert] at hy
      rcases hy.2 with rfl | hy1
      · exact absurd hy.1.symm hnzx
      · by_cases hya : y = a
        · rw [hya]; exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          rcases hAZ_cover y hy1 hya with hyA | hyZ
          · exact mem_union_left _ (mem_filter.mpr ⟨hyA, hy.1⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hyZ, hy.1⟩)
    have h3 := hdeg x hxS
    have hle1 := card_le_card hsub
    have hle2 := card_insert_le a (A.filter (G.Adj x) ∪ Z.filter (G.Adj x))
    have hle3 := card_union_le (A.filter (G.Adj x)) (Z.filter (G.Adj x))
    have hApos : 0 < (A.filter (G.Adj x)).card := by omega
    have hZpos : 0 < (Z.filter (G.Adj x)).card := by omega
    obtain ⟨x', hx'⟩ := card_pos.mp hApos
    obtain ⟨w, hw⟩ := card_pos.mp hZpos
    rw [mem_filter] at hx' hw
    exact ⟨⟨x', hx'.1, hx'.2⟩, ⟨w, hw.1, hw.2⟩⟩
  have hZ_nbrs : ∀ w ∈ Z, (∃ w' ∈ Z, G.Adj w w') ∧ (∃ x ∈ A, G.Adj w x) := by
    intro w hwZ
    obtain ⟨hwS, hwa, hzw⟩ := (hmemZ w).mp hwZ
    have hwz : w ≠ z := (G.ne_of_adj hzw).symm
    have hw_notA : w ∉ A := Finset.disjoint_right.mp hdisjAZ hwZ
    have hnaw : ¬ G.Adj a w := fun haw => hw_notA ((hmemA w).mpr ⟨hwS, haw⟩)
    have hZ1 : (Z.filter (G.Adj w)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      by_contra hne
      rw [mem_filter] at hw₁ hw₂
      exact no_two_common_of_no4 no4 hwz.symm hne ((hmemZ w₁).mp hw₁.1).2.2 hw₁.2.symm
        hw₂.2 ((hmemZ w₂).mp hw₂.1).2.2.symm
    have hA1 : (A.filter (G.Adj w)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      by_contra hne
      rw [mem_filter] at hx₁ hx₂
      exact no_two_common_of_no4 no4 hwa.symm hne ((hmemA x₁).mp hx₁.1).2 hx₁.2.symm
        hx₂.2 ((hmemA x₂).mp hx₂.1).2.symm
    have hsub : G.neighborFinset w ∩ insert z S₁ ⊆
        insert z (Z.filter (G.Adj w) ∪ A.filter (G.Adj w)) := by
      intro y hy
      rw [mem_inter, mem_neighborFinset, mem_insert] at hy
      rcases hy.2 with rfl | hy1
      · exact mem_insert_self _ _
      · have hya : y ≠ a := by
          rintro rfl
          exact hnaw hy.1.symm
        refine mem_insert_of_mem ?_
        rcases hAZ_cover y hy1 hya with hyA | hyZ
        · exact mem_union_right _ (mem_filter.mpr ⟨hyA, hy.1⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hyZ, hy.1⟩)
    have h3 := hdeg w hwS
    have hle1 := card_le_card hsub
    have hle2 := card_insert_le z (Z.filter (G.Adj w) ∪ A.filter (G.Adj w))
    have hle3 := card_union_le (Z.filter (G.Adj w)) (A.filter (G.Adj w))
    have hZpos : 0 < (Z.filter (G.Adj w)).card := by omega
    have hApos : 0 < (A.filter (G.Adj w)).card := by omega
    obtain ⟨w', hw'⟩ := card_pos.mp hZpos
    obtain ⟨x, hx⟩ := card_pos.mp hApos
    rw [mem_filter] at hw' hx
    exact ⟨⟨w', hw'.1, hw'.2⟩, ⟨x, hx.1, hx.2⟩⟩
  obtain ⟨x₁, hx₁A⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨⟨x₁', hx₁'A, hx₁x₁'⟩, ⟨w₁, hw₁Z, hx₁w₁⟩⟩ := hA_nbrs x₁ hx₁A
  obtain ⟨_, ⟨w₁', hw₁'Z, hx₁'w₁'⟩⟩ := hA_nbrs x₁' hx₁'A
  obtain ⟨⟨w₂, hw₂Z, hw₁w₂⟩, _⟩ := hZ_nbrs w₁ hw₁Z
  obtain ⟨_, ⟨x₂, hx₂A, hw₂x₂⟩⟩ := hZ_nbrs w₂ hw₂Z
  obtain ⟨⟨x₂', hx₂'A, hx₂x₂'⟩, _⟩ := hA_nbrs x₂ hx₂A
  have hAZ_ne : ∀ x ∈ A, ∀ w ∈ Z, x ≠ w := by
    intro x hx w hw h
    subst h
    exact Finset.disjoint_left.mp hdisjAZ hx hw
  have hx₁_ne_x₁' : x₁ ≠ x₁' := G.ne_of_adj hx₁x₁'
  have hw₁_ne_w₂ : w₁ ≠ w₂ := G.ne_of_adj hw₁w₂
  have hx₂_ne_x₂' : x₂ ≠ x₂' := G.ne_of_adj hx₂x₂'
  have hw₂_ne_w₁' : w₂ ≠ w₁' := by
    intro h
    subst h
    exact no_two_common_of_no4 no4 (hAZ_ne x₁ hx₁A w₂ hw₂Z) (hAZ_ne x₁' hx₁'A w₁ hw₁Z)
      hx₁x₁' hx₁'w₁' hw₁w₂.symm hx₁w₁.symm
  have hz_ne_A : ∀ x ∈ A, z ≠ x := fun _ hx h => hz_notA (h ▸ hx)
  have ha_ne_A : ∀ x ∈ A, a ≠ x := fun _ hx h => ha_notA (h ▸ hx)
  have hx₂_ne_x₁ : x₂ ≠ x₁ := by
    intro h
    rw [h] at hw₂x₂
    exact no_two_common_of_no4 no4 (hz_ne_A x₁ hx₁A) hw₁_ne_w₂
      ((hmemZ w₁).mp hw₁Z).2.2 hx₁w₁.symm hw₂x₂.symm ((hmemZ w₂).mp hw₂Z).2.2.symm
  have hx₂_ne_x₁' : x₂ ≠ x₁' := by
    intro h
    rw [h] at hw₂x₂
    exact no_two_common_of_no4 no4 (hz_ne_A x₁' hx₁'A) hw₂_ne_w₁'.symm
      ((hmemZ w₁').mp hw₁'Z).2.2 hx₁'w₁'.symm hw₂x₂.symm ((hmemZ w₂).mp hw₂Z).2.2.symm
  have hx₂'_ne_x₁ : x₂' ≠ x₁ := by
    intro h
    rw [h] at hx₂x₂'
    exact no_two_common_of_no4 no4 (ha_ne_A x₁ hx₁A) hx₂_ne_x₁'.symm
      ((hmemA x₁').mp hx₁'A).2 hx₁x₁'.symm hx₂x₂'.symm ((hmemA x₂).mp hx₂A).2.symm
  have hx₂'_ne_x₁' : x₂' ≠ x₁' := by
    intro h
    rw [h] at hx₂x₂'
    exact no_two_common_of_no4 no4 (ha_ne_A x₁' hx₁'A) hx₂_ne_x₁.symm
      ((hmemA x₁).mp hx₁A).2 hx₁x₁' hx₂x₂'.symm ((hmemA x₂).mp hx₂A).2.symm
  have hnd8 : [a, x₂', x₂, w₂, z, w₁', x₁', x₁].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩,
      ⟨?_, ?_⟩,
      ?_⟩
    · exact fun h => ha_notA (h ▸ hx₂'A)
    · exact fun h => ha_notA (h ▸ hx₂A)
    · exact fun h => ha_notZ (h ▸ hw₂Z)
    · exact haz
    · exact fun h => ha_notZ (h ▸ hw₁'Z)
    · exact fun h => ha_notA (h ▸ hx₁'A)
    · exact fun h => ha_notA (h ▸ hx₁A)
    · exact hx₂_ne_x₂'.symm
    · exact hAZ_ne x₂' hx₂'A w₂ hw₂Z
    · exact fun h => hz_notA (h ▸ hx₂'A)
    · exact hAZ_ne x₂' hx₂'A w₁' hw₁'Z
    · exact hx₂'_ne_x₁'
    · exact hx₂'_ne_x₁
    · exact hAZ_ne x₂ hx₂A w₂ hw₂Z
    · exact fun h => hz_notA (h ▸ hx₂A)
    · exact hAZ_ne x₂ hx₂A w₁' hw₁'Z
    · exact hx₂_ne_x₁'
    · exact hx₂_ne_x₁
    · exact fun h => hz_notZ (h ▸ hw₂Z)
    · exact hw₂_ne_w₁'
    · exact (hAZ_ne x₁' hx₁'A w₂ hw₂Z).symm
    · exact (hAZ_ne x₁ hx₁A w₂ hw₂Z).symm
    · exact fun h => hz_notZ (h ▸ hw₁'Z)
    · exact fun h => hz_notA (h ▸ hx₁'A)
    · exact fun h => hz_notA (h ▸ hx₁A)
    · exact (hAZ_ne x₁' hx₁'A w₁' hw₁'Z).symm
    · exact (hAZ_ne x₁ hx₁A w₁' hw₁'Z).symm
    · exact hx₁_ne_x₁'.symm
  exact no8 (cycle8 hnd8
    ((hmemA x₁).mp hx₁A).2.symm
    ((hmemA x₂').mp hx₂'A).2
    hx₂x₂'.symm
    hw₂x₂.symm
    ((hmemZ w₂).mp hw₂Z).2.2.symm
    ((hmemZ w₁').mp hw₁'Z).2.2
    hx₁'w₁'.symm
    hx₁x₁'.symm)
theorem diam_ge_four_of_cut_sides
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {a b z : V} {S₁ S₂ : Finset V}
    (ha : a ∈ S₁) (hb : b ∈ S₂) (hz1 : z ∉ S₁) (hz2 : z ∉ S₂)
    (hdisj : Disjoint S₁ S₂) (huniv : insert z (S₁ ∪ S₂) = Finset.univ)
    (hcross : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = a ∧ y = b)
    (hdeg1 : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card)
    (hdeg2 : ∀ y ∈ S₂, 3 ≤ (G.neighborFinset y ∩ insert z S₂).card) :
    ∃ u₁ ∈ S₁, ∃ u₂ ∈ S₂, ∀ p : G.Walk u₁ u₂, 4 ≤ p.length := by
  obtain ⟨u₁, hu₁S, hu₁a, hu₁na, hu₁nz⟩ :=
    exists_nonadj_to_cut_endpoints G no4 no8 ha hz1 hdeg1
  obtain ⟨u₂, hu₂S, hu₂b, hu₂nb, hu₂nz⟩ :=
    exists_nonadj_to_cut_endpoints G no4 no8 hb hz2 hdeg2
  have hmem_all : ∀ v : V, v = z ∨ v ∈ S₁ ∨ v ∈ S₂ := by
    intro v
    have hv : v ∈ insert z (S₁ ∪ S₂) := by rw [huniv]; exact mem_univ v
    simpa [mem_insert, mem_union] using hv
  refine ⟨u₁, hu₁S, u₂, hu₂S, ?_⟩
  intro p
  match p with
  | .nil =>
    exact absurd hu₂S (Finset.disjoint_left.mp hdisj hu₁S)
  | .cons e1 .nil =>
    exact absurd (hcross u₁ hu₁S u₂ hu₂S e1).1 hu₁a
  | .cons e1 (.cons e2 .nil) =>
    rename_i v
    rcases hmem_all v with rfl | hv1 | hv2
    · exact absurd e1 hu₁nz
    · exact absurd (hcross v hv1 u₂ hu₂S e2).2 hu₂b
    · exact absurd (hcross u₁ hu₁S v hv2 e1).1 hu₁a
  | .cons e1 (.cons e2 (.cons e3 .nil)) =>
    rename_i v w
    have hv1 : v ∈ S₁ := by
      rcases hmem_all v with rfl | hv1 | hv2
      · exact absurd e1 hu₁nz
      · exact hv1
      · exact absurd (hcross u₁ hu₁S v hv2 e1).1 hu₁a
    have hw2 : w ∈ S₂ := by
      rcases hmem_all w with rfl | hw1 | hw2
      · exact absurd e3.symm hu₂nz
      · exact absurd (hcross w hw1 u₂ hu₂S e3).2 hu₂b
      · exact hw2
    have hvw := hcross v hv1 w hw2 e2
    rw [hvw.1] at e1
    exact absurd e1 hu₁na
  | .cons _ (.cons _ (.cons _ (.cons _ q))) =>
    simp only [Walk.length_cons]
    omega
private lemma side_layers_core
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    {z : V} {S₁ : Finset V} (hne : S₁.Nonempty) (hz : z ∉ S₁)
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) :
    ∃ (r : V) (L1 L2 L3 : Finset V),
      r ∈ S₁ ∧
      L1 = G.neighborFinset r ∩ insert z S₁ ∧
      L2 = L1.biUnion (fun b => (G.neighborFinset b ∩ insert z S₁).erase r) ∧
      L3 = insert z S₁ \ (insert r L1 ∪ L2) ∧
      r ∉ L1 ∧ r ∉ L2 ∧ r ∉ L3 ∧
      Disjoint L1 L2 ∧ Disjoint L1 L3 ∧ Disjoint L2 L3 ∧
      S₁.card + 1 = 1 + L1.card + L2.card + L3.card ∧
      3 ≤ L1.card ∧
      2 * L1.card ≤ L2.card ∧
      4 * L1.card - 2 ≤ ∑ q ∈ L3, ((L2.erase z).filter (G.Adj q)).card := by
  have hex_r : ∃ r ∈ S₁, ¬ G.Adj r z := by
    by_contra hall
    push Not at hall
    obtain ⟨v₁, hv₁⟩ := hne
    have hpos : 0 < ((G.neighborFinset v₁ ∩ insert z S₁).erase z).card := by
      have hv3 := hdeg v₁ hv₁
      have hle : (G.neighborFinset v₁ ∩ insert z S₁).card - 1 ≤
          ((G.neighborFinset v₁ ∩ insert z S₁).erase z).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨v₀, hv₀⟩ := card_pos.mp hpos
    rw [mem_erase, mem_inter, mem_neighborFinset, mem_insert] at hv₀
    have hv₀S : v₀ ∈ S₁ := by
      rcases hv₀.2.2 with rfl | h
      · exact absurd rfl hv₀.1
      · exact h
    exact htri z v₁ v₀ (hall v₁ hv₁).symm hv₀.2.1 (hall v₀ hv₀S)
  obtain ⟨r, hrS₁, hrz⟩ := hex_r
  let S : Finset V := insert z S₁
  let L1 : Finset V := G.neighborFinset r ∩ S
  let ch : V → Finset V := fun b => (G.neighborFinset b ∩ S).erase r
  let L2 : Finset V := L1.biUnion ch
  let L3 : Finset V := S \ (insert r L1 ∪ L2)
  have hrS : r ∈ S := mem_insert_of_mem hrS₁
  have hL1_S₁ : L1 ⊆ S₁ := by
    intro b hb
    rw [mem_inter, mem_neighborFinset, mem_insert] at hb
    rcases hb.2 with rfl | hb1
    · exact absurd hb.1 hrz
    · exact hb1
  have hr_notL1 : r ∉ L1 := by
    intro h
    exact G.loopless.irrefl r ((mem_neighborFinset G r r).mp (mem_inter.mp h).1)
  have hr_notL2 : r ∉ L2 := by
    intro h
    obtain ⟨b, _, hrb⟩ := mem_biUnion.mp h
    exact (mem_erase.mp hrb).1 rfl
  have h12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨b, hb1, hyb⟩ := mem_biUnion.mp hy2
    have hrb : G.Adj r b := (mem_neighborFinset G r b).mp (mem_inter.mp hb1).1
    have hry : G.Adj r y := (mem_neighborFinset G r y).mp (mem_inter.mp hy1).1
    have hby : G.Adj b y := (mem_neighborFinset G b y).mp (mem_inter.mp (mem_erase.mp hyb).2).1
    exact htri r b y hrb hby hry.symm
  have hsubS : insert r L1 ∪ L2 ⊆ S := by
    intro x hx
    rw [mem_union, mem_insert] at hx
    rcases hx with (rfl | hx1) | hx2
    · exact hrS
    · exact (mem_inter.mp hx1).2
    · obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx2
      exact (mem_inter.mp (mem_erase.mp hxb).2).2
  have hdisj_3 : Disjoint (insert r L1 ∪ L2) L3 := Finset.disjoint_sdiff
  have hr_notL3 : r ∉ L3 := fun h =>
    Finset.disjoint_left.mp hdisj_3 (mem_union_left _ (mem_insert_self _ _)) h
  have h13 : Disjoint L1 L3 :=
    Finset.disjoint_of_subset_left
      (Finset.subset_union_left.trans' (Finset.subset_insert r L1)) hdisj_3
  have h23 : Disjoint L2 L3 :=
    Finset.disjoint_of_subset_left Finset.subset_union_right hdisj_3
  have hScard : S₁.card + 1 = 1 + L1.card + L2.card + L3.card := by
    have h1 : S.card = S₁.card + 1 := card_insert_of_notMem hz
    have h2 : (insert r L1 ∪ L2 ∪ L3).card = S.card := by
      rw [Finset.union_sdiff_of_subset hsubS]
    have hdisj_rL1_L2 : Disjoint (insert r L1) L2 := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hr_notL2, h12⟩
    rw [card_union_of_disjoint hdisj_3, card_union_of_disjoint hdisj_rL1_L2,
      card_insert_of_notMem hr_notL1] at h2
    omega
  have hL1_ge3 : 3 ≤ L1.card := hdeg r hrS₁
  have hch_disj : (L1 : Set V).PairwiseDisjoint ch := by
    intro b₁ hb₁ b₂ hb₂ hne12
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have hrb1 : G.Adj r b₁ := (mem_neighborFinset G r b₁).mp (mem_inter.mp hb₁).1
    have hrb2 : G.Adj r b₂ := (mem_neighborFinset G r b₂).mp (mem_inter.mp hb₂).1
    have hp1' := mem_erase.mp hp1
    have hp2' := mem_erase.mp hp2
    have hb1p : G.Adj b₁ p := (mem_neighborFinset G b₁ p).mp (mem_inter.mp hp1'.2).1
    have hb2p : G.Adj b₂ p := (mem_neighborFinset G b₂ p).mp (mem_inter.mp hp2'.2).1
    exact no_two_common_of_no4 no4 hp1'.1.symm hne12 hrb1 hb1p hb2p.symm hrb2.symm
  have hL2_ge : 2 * L1.card ≤ L2.card := by
    rw [show L2.card = ∑ b ∈ L1, (ch b).card from Finset.card_biUnion hch_disj]
    calc
      2 * L1.card = ∑ _b ∈ L1, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ b ∈ L1, (ch b).card := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hbS₁ : b ∈ S₁ := hL1_S₁ hb
        have hb3 : 3 ≤ (G.neighborFinset b ∩ S).card := hdeg b hbS₁
        have hrb : G.Adj r b := (mem_neighborFinset G r b).mp (mem_inter.mp hb).1
        have hrmem : r ∈ G.neighborFinset b ∩ S :=
          mem_inter.mpr ⟨(mem_neighborFinset G b r).mpr hrb.symm, hrS⟩
        have hce : (ch b).card = (G.neighborFinset b ∩ S).card - 1 :=
          card_erase_of_mem hrmem
        omega
  have hL2'_to_L3 : ∀ p ∈ L2.erase z, 2 ≤ (L3.filter (G.Adj p)).card := by
    intro p hp
    obtain ⟨hpz, hpL2⟩ := mem_erase.mp hp
    obtain ⟨b, hb1, hpb⟩ := mem_biUnion.mp hpL2
    have hrb : G.Adj r b := (mem_neighborFinset G r b).mp (mem_inter.mp hb1).1
    obtain ⟨hpr, hpb_mem⟩ := mem_erase.mp hpb
    have hbp : G.Adj b p := (mem_neighborFinset G b p).mp (mem_inter.mp hpb_mem).1
    have hpS : p ∈ S := (mem_inter.mp hpb_mem).2
    have hpS₁ : p ∈ S₁ := by
      rcases mem_insert.mp hpS with rfl | h
      · exact absurd rfl hpz
      · exact h
    have hsub : (G.neighborFinset p ∩ S).erase b ⊆ L3.filter (G.Adj p) := by
      intro q hq
      obtain ⟨hqb, hq_mem⟩ := mem_erase.mp hq
      have hpq : G.Adj p q := (mem_neighborFinset G p q).mp (mem_inter.mp hq_mem).1
      have hqS : q ∈ S := (mem_inter.mp hq_mem).2
      rw [mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨hqS, ?_⟩, hpq⟩
      rw [mem_union, mem_insert]
      rintro ((hqr | hq1) | hq2)
      · rw [hqr] at hpq
        exact htri r b p hrb hbp hpq
      · have hrq : G.Adj r q := (mem_neighborFinset G r q).mp (mem_inter.mp hq1).1
        exact no_two_common_of_no4 no4 hpr.symm hqb.symm hrb hbp hpq hrq.symm
      · obtain ⟨b', hb'1, hqb'⟩ := mem_biUnion.mp hq2
        have hrb' : G.Adj r b' := (mem_neighborFinset G r b').mp (mem_inter.mp hb'1).1
        obtain ⟨hqr, hqb'_mem⟩ := mem_erase.mp hqb'
        have hb'q : G.Adj b' q := (mem_neighborFinset G b' q).mp (mem_inter.mp hqb'_mem).1
        by_cases hbb' : b = b'
        · subst hbb'
          exact htri b p q hbp hpq hb'q.symm
        · have hnd5 : [b, p, q, b', r].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
              not_or, not_false_eq_true, and_true, or_false]
            refine ⟨⟨?_, ?_, hbb', ?_⟩, ⟨G.ne_of_adj hpq, ?_, hpr⟩, ⟨?_, hqr⟩, ?_⟩
            · exact fun h => Finset.disjoint_left.mp h12 hb1 (h ▸ hpL2)
            · exact fun h => Finset.disjoint_left.mp h12 hb1 (h ▸ hq2)
            · exact fun h => hr_notL1 (h ▸ hb1)
            · exact fun h => Finset.disjoint_left.mp h12 hb'1 (h ▸ hpL2)
            · exact fun h => Finset.disjoint_left.mp h12 hb'1 (h ▸ hq2)
            · exact fun h => hr_notL1 (h ▸ hb'1)
          exact no5 (cycle5 hnd5 hrb hbp hpq hb'q.symm hrb'.symm)
    have hb_in : b ∈ G.neighborFinset p ∩ S :=
      mem_inter.mpr ⟨(mem_neighborFinset G p b).mpr hbp.symm, mem_insert_of_mem (hL1_S₁ hb1)⟩
    have hp3 : 3 ≤ (G.neighborFinset p ∩ S).card := hdeg p hpS₁
    have hce : ((G.neighborFinset p ∩ S).erase b).card = (G.neighborFinset p ∩ S).card - 1 :=
      card_erase_of_mem hb_in
    have hle := card_le_card hsub
    omega
  have hsum_lb : 2 * (L2.erase z).card ≤ ∑ q ∈ L3, ((L2.erase z).filter (G.Adj q)).card := by
    rw [← sum_filter_adj_comm G (L2.erase z) L3]
    calc
      2 * (L2.erase z).card = ∑ _p ∈ L2.erase z, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ L2.erase z, (L3.filter (G.Adj p)).card := Finset.sum_le_sum hL2'_to_L3
  have hL2'_card : L2.card - 1 ≤ (L2.erase z).card := Finset.pred_card_le_card_erase
  have hedge_lb : 4 * L1.card - 2 ≤ ∑ q ∈ L3, ((L2.erase z).filter (G.Adj q)).card := by
    omega
  exact ⟨r, L1, L2, L3, hrS₁, rfl, rfl, rfl, hr_notL1, hr_notL2, hr_notL3,
    h12, h13, h23, hScard, hL1_ge3, hL2_ge, hedge_lb⟩
theorem side_card_girth6_ge_thirteen
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    {z : V} {S₁ : Finset V} (hne : S₁.Nonempty) (hz : z ∉ S₁)
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) :
    13 ≤ S₁.card := by
  obtain ⟨r, L1, L2, L3, _, _, hL2_eq, _, _, _, _, _, h13, _, hScard, hL1_ge3, hL2_ge, hedge_lb⟩ :=
    side_layers_core G htri no4 no5 hne hz hdeg
  have hq_ub : ∀ q ∈ L3, ((L2.erase z).filter (G.Adj q)).card ≤ L1.card := by
    intro q hq
    let ch : V → Finset V := fun b => (G.neighborFinset b ∩ insert z S₁).erase r
    have hsub : (L2.erase z).filter (G.Adj q) ⊆ L1.biUnion (fun b => (ch b).filter (G.Adj q)) := by
      intro p hp
      rw [mem_filter] at hp
      have hpL2 : p ∈ L2 := mem_of_mem_erase hp.1
      rw [hL2_eq] at hpL2
      obtain ⟨b, hb1, hpb⟩ := mem_biUnion.mp hpL2
      exact mem_biUnion.mpr ⟨b, hb1, mem_filter.mpr ⟨hpb, hp.2⟩⟩
    have hle1 : ((L2.erase z).filter (G.Adj q)).card ≤
        ∑ b ∈ L1, ((ch b).filter (G.Adj q)).card :=
      (card_le_card hsub).trans Finset.card_biUnion_le
    have hle2 : ∑ b ∈ L1, ((ch b).filter (G.Adj q)).card ≤ ∑ _b ∈ L1, 1 := by
      refine Finset.sum_le_sum fun b hb => ?_
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      by_contra hne12
      rw [mem_filter] at hp₁ hp₂
      have hb1p : G.Adj b p₁ := (mem_neighborFinset G b p₁).mp (mem_inter.mp (mem_erase.mp hp₁.1).2).1
      have hb2p : G.Adj b p₂ := (mem_neighborFinset G b p₂).mp (mem_inter.mp (mem_erase.mp hp₂.1).2).1
      have hbq : b ≠ q := fun h => Finset.disjoint_left.mp h13 hb (h ▸ hq)
      exact no_two_common_of_no4 no4 hbq hne12 hb1p hp₁.2.symm hp₂.2 hb2p.symm
    have hsum1 : (∑ _b ∈ L1, 1) = L1.card := by simp
    omega
  have hsum_ub : ∑ q ∈ L3, ((L2.erase z).filter (G.Adj q)).card ≤ L3.card * L1.card := by
    calc
      ∑ q ∈ L3, ((L2.erase z).filter (G.Adj q)).card ≤ ∑ _q ∈ L3, L1.card :=
        Finset.sum_le_sum hq_ub
      _ = L3.card * L1.card := by simp
  have hL3_ge4 : 4 ≤ L3.card := by
    by_contra hlt
    have hle3 : L3.card ≤ 3 := by omega
    have hmul : L3.card * L1.card ≤ 3 * L1.card := Nat.mul_le_mul_right L1.card hle3
    omega
  omega
theorem side_card_girth7_ge_nineteen
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    {z : V} {S₁ : Finset V} (hne : S₁.Nonempty) (hz : z ∉ S₁)
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) :
    19 ≤ S₁.card := by
  obtain ⟨r, L1, L2, L3, _, hL1_eq, hL2_eq, _, hr1, hr2, hr3, h12, h13, h23,
    hScard, hL1_ge3, hL2_ge, hedge_lb⟩ :=
    side_layers_core G htri no4 no5 hne hz hdeg
  have hq_ub : ∀ q ∈ L3, ((L2.erase z).filter (G.Adj q)).card ≤ 1 := by
    intro q hq
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    by_contra hne12
    rw [mem_filter] at hp₁ hp₂
    have hp₁L2 : p₁ ∈ L2 := mem_of_mem_erase hp₁.1
    have hp₂L2 : p₂ ∈ L2 := mem_of_mem_erase hp₂.1
    have hp₁L2' : p₁ ∈ L1.biUnion (fun b => (G.neighborFinset b ∩ insert z S₁).erase r) :=
      hL2_eq ▸ hp₁L2
    have hp₂L2' : p₂ ∈ L1.biUnion (fun b => (G.neighborFinset b ∩ insert z S₁).erase r) :=
      hL2_eq ▸ hp₂L2
    obtain ⟨b₁, hb₁, hpb₁⟩ := mem_biUnion.mp hp₁L2'
    obtain ⟨b₂, hb₂, hpb₂⟩ := mem_biUnion.mp hp₂L2'
    have hrb₁ : G.Adj r b₁ := by
      have hb₁' : b₁ ∈ G.neighborFinset r ∩ insert z S₁ := hL1_eq ▸ hb₁
      exact (mem_neighborFinset G r b₁).mp (mem_inter.mp hb₁').1
    have hrb₂ : G.Adj r b₂ := by
      have hb₂' : b₂ ∈ G.neighborFinset r ∩ insert z S₁ := hL1_eq ▸ hb₂
      exact (mem_neighborFinset G r b₂).mp (mem_inter.mp hb₂').1
    have hb₁p₁ : G.Adj b₁ p₁ :=
      (mem_neighborFinset G b₁ p₁).mp (mem_inter.mp (mem_erase.mp hpb₁).2).1
    have hb₂p₂ : G.Adj b₂ p₂ :=
      (mem_neighborFinset G b₂ p₂).mp (mem_inter.mp (mem_erase.mp hpb₂).2).1
    by_cases hbb : b₁ = b₂
    · subst hbb
      have hbq : b₁ ≠ q := fun h => Finset.disjoint_left.mp h13 hb₁ (h ▸ hq)
      exact no_two_common_of_no4 no4 hbq hne12 hb₁p₁ hp₁.2.symm hp₂.2 hb₂p₂.symm
    · have hnd6 : [b₁, p₁, q, p₂, b₂, r].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        refine ⟨⟨?_, ?_, ?_, hbb, ?_⟩, ⟨?_, hne12, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · exact fun h => Finset.disjoint_left.mp h12 hb₁ (h ▸ hp₁L2)
        · exact fun h => Finset.disjoint_left.mp h13 hb₁ (h ▸ hq)
        · exact fun h => Finset.disjoint_left.mp h12 hb₁ (h ▸ hp₂L2)
        · exact fun h => hr1 (h ▸ hb₁)
        · exact fun h => Finset.disjoint_left.mp h23 hp₁L2 (h ▸ hq)
        · exact fun h => Finset.disjoint_left.mp h12 hb₂ (h ▸ hp₁L2)
        · exact fun h => hr2 (h ▸ hp₁L2)
        · exact fun h => Finset.disjoint_left.mp h23 hp₂L2 (h ▸ hq)
        · exact fun h => Finset.disjoint_left.mp h13 hb₂ (h ▸ hq)
        · exact fun h => hr3 (h ▸ hq)
        · exact fun h => Finset.disjoint_left.mp h12 hb₂ (h ▸ hp₂L2)
        · exact fun h => hr2 (h ▸ hp₂L2)
        · exact fun h => hr1 (h ▸ hb₂)
      exact no6 (cycle6 hnd6 hrb₁ hb₁p₁ hp₁.2.symm hp₂.2 hb₂p₂.symm hrb₂.symm)
  have hsum_ub : ∑ q ∈ L3, ((L2.erase z).filter (G.Adj q)).card ≤ L3.card := by
    calc
      ∑ q ∈ L3, ((L2.erase z).filter (G.Adj q)).card ≤ ∑ _q ∈ L3, 1 :=
        Finset.sum_le_sum hq_ub
      _ = L3.card := by simp
  omega
end W2CutBlockCore

namespace W2CutBlockOrder
open SimpleGraph Finset
private lemma nodup4 {V : Type*} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    [a, b, c, d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
private lemma nodup8 {V : Type*} {a b c d e f g h : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (haf : a ≠ f) (hag : a ≠ g) (hah : a ≠ h)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hbf : b ≠ f) (hbg : b ≠ g) (hbh : b ≠ h)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hde : d ≠ e) (hdf : d ≠ f) (hdg : d ≠ g) (hdh : d ≠ h)
    (hef : e ≠ f) (heg : e ≠ g) (heh : e ≠ h)
    (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    [a, b, c, d, e, f, g, h].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hab, hac, had, hae, haf, hag, hah⟩,
    ⟨hbc, hbd, hbe, hbf, hbg, hbh⟩,
    ⟨hcd, hce, hcf, hcg, hch⟩,
    ⟨hde, hdf, hdg, hdh⟩,
    ⟨hef, heg, heh⟩,
    ⟨hfg, hfh⟩, hgh⟩
private lemma cycle4 {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 : V}
    (hnd : [v1, v2, v3, v0].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3 .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma cycle8 {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : [v1, v2, v3, v4, v5, v6, v7, v0].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3
    (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma c4_free_of_no_c4 {V : Type*} {G : SimpleGraph V}
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {a b c d : V}
    (e0 : G.Adj a b) (e1 : G.Adj b c) (e2 : G.Adj c d) (e3 : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra h
  have hac : a ≠ c := fun eq => h (Or.inl eq)
  have hbd : b ≠ d := fun eq => h (Or.inr eq)
  have hnd : [b, c, d, a].Nodup :=
    nodup4 e1.ne hbd e0.ne.symm e2.ne hac.symm e3.ne
  exact no4 (cycle4 hnd e0 e1 e2 e3)
private lemma common_nb_eq {V : Type*} {G : SimpleGraph V}
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {a b x y : V} (hab : a ≠ b)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) :
    x = y := by
  rcases c4_free_of_no_c4 no4 hax hbx.symm hby hay.symm with h | h
  · exact (hab h).elim
  · exact h
private lemma exists_nonadj_z
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {z : V} {S₁ : Finset V} (hne : S₁.Nonempty) (hz : z ∉ S₁)
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) :
    ∃ r ∈ S₁, ¬ G.Adj r z := by
  by_contra hall
  push Not at hall
  obtain ⟨v₁, hv₁⟩ := hne
  have hv₁z : v₁ ≠ z := fun eq => hz (eq ▸ hv₁)
  have hAcard : 2 ≤ ((G.neighborFinset v₁ ∩ insert z S₁).erase z).card := by
    have hd := hdeg v₁ hv₁
    by_cases hzA : z ∈ G.neighborFinset v₁ ∩ insert z S₁
    · have := Finset.card_erase_add_one hzA
      omega
    · rw [Finset.erase_eq_of_notMem hzA]
      omega
  obtain ⟨v₀, hv₀, v₂, hv₂, hne02⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset v₁ ∩ insert z S₁).erase z).card)
  have hv₀_mem := Finset.mem_erase.mp hv₀
  have hv₂_mem := Finset.mem_erase.mp hv₂
  have hv₀S : v₀ ∈ S₁ := by
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hv₀_mem.2).2 with rfl | h
    · exact (hv₀_mem.1 rfl).elim
    · exact h
  have hv₂S : v₂ ∈ S₁ := by
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hv₂_mem.2).2 with rfl | h
    · exact (hv₂_mem.1 rfl).elim
    · exact h
  have h10 : G.Adj v₁ v₀ := (G.mem_neighborFinset v₁ v₀).mp (Finset.mem_inter.mp hv₀_mem.2).1
  have h12 : G.Adj v₁ v₂ := (G.mem_neighborFinset v₁ v₂).mp (Finset.mem_inter.mp hv₂_mem.2).1
  have hz0 : G.Adj z v₀ := (hall v₀ hv₀S).symm
  have hz2 : G.Adj z v₂ := (hall v₂ hv₂S).symm
  exact hne02 (common_nb_eq no4 hv₁z h10 hz0 h12 hz2)
private lemma bfs_L1_sub_S1
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {r z : V} {S₁ L1 : Finset V}
    (hrz : ¬ G.Adj r z) (hL1 : L1 = G.neighborFinset r ∩ insert z S₁) :
    L1 ⊆ S₁ := by
  intro b hb
  rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hb
  rcases Finset.mem_insert.mp hb.2 with rfl | h
  · exact (hrz hb.1).elim
  · exact h
private lemma bfs_card_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {r z : V} {S₁ L1 L2 L3 : Finset V} {ch : V → Finset V}
    (hr : r ∈ S₁) (hz : z ∉ S₁)
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    (hL2 : L2 = L1.biUnion ch)
    (hL3 : L3 = insert z S₁ \ (insert r L1 ∪ L2)) :
    S₁.card = L1.card + L2.card + L3.card := by
  have hr_not_L1 : r ∉ L1 := by
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset]
    exact fun h => G.loopless.irrefl r h.1
  have hsub : insert r L1 ∪ L2 ⊆ insert z S₁ := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_insert.mp hx1 with rfl | hxL1
      · exact Finset.mem_insert_of_mem hr
      · rw [hL1, Finset.mem_inter] at hxL1
        exact hxL1.2
    · rw [hL2, Finset.mem_biUnion] at hx2
      obtain ⟨b, _, hxb⟩ := hx2
      rw [hch, Finset.mem_sdiff, Finset.mem_inter] at hxb
      exact hxb.1.2
  have hdisj : Disjoint (insert r L1) L2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [hL2, Finset.mem_biUnion] at hx2
    obtain ⟨b, _, hxb⟩ := hx2
    rw [hch, Finset.mem_sdiff] at hxb
    exact hxb.2 hx1
  have hcard1 : L3.card + (insert r L1 ∪ L2).card = (insert z S₁).card := by
    rw [hL3]
    exact Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hr_not_L1,
    Finset.card_insert_of_notMem hz] at hcard1
  omega
private lemma bfs_ch_disj
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {r z : V} {S₁ L1 : Finset V} {ch : V → Finset V}
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ L1) (hb₂ : b₂ ∈ L1) (hne : b₁ ≠ b₂) :
    Disjoint (ch b₁) (ch b₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hb₁ hb₂
  rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at hw₁ hw₂
  have hwr : r ≠ w := fun eq => hw₁.2 (Finset.mem_insert.mpr (Or.inl eq.symm))
  exact hwr (common_nb_eq no4 hne hb₁.1.symm hb₂.1.symm hw₁.1.1 hw₂.1.1)
private lemma bfs_L1_adj_le_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {r z : V} {S₁ L1 : Finset V}
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    {b : V} (hb : b ∈ L1) :
    (L1.filter (G.Adj b)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hb
  have hxr : G.Adj r x := by
    have := hx.1
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1
  have hyr : G.Adj r y := by
    have := hy.1
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1
  exact common_nb_eq no4 hb.1.ne hxr hx.2 hyr hy.2
private lemma bfs_ch_card_add
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {r z : V} {S₁ L1 : Finset V} {ch : V → Finset V}
    (hrz : ¬ G.Adj r z)
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card)
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    {b : V} (hb : b ∈ L1) :
    3 ≤ (ch b).card + (L1.filter (G.Adj b)).card + 1 := by
  have hbS : b ∈ S₁ := bfs_L1_sub_S1 G hrz hL1 hb
  have hd := hdeg b hbS
  have hsub : G.neighborFinset b ∩ insert z S₁ ⊆ insert r (ch b ∪ L1.filter (G.Adj b)) := by
    intro x hx
    rw [Finset.mem_inter, G.mem_neighborFinset] at hx
    by_cases hxr : x = r
    · exact Finset.mem_insert.mpr (Or.inl hxr)
    · refine Finset.mem_insert_of_mem ?_
      by_cases hxL1 : x ∈ L1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxL1, hx.1⟩)
      · refine Finset.mem_union_left _ ?_
        rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset]
        exact ⟨hx, fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hxr h1
          · exact hxL1 h2⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 := Finset.card_insert_le r (ch b ∪ L1.filter (G.Adj b))
  have hle3 := Finset.card_union_le (ch b) (L1.filter (G.Adj b))
  omega
private lemma bfs_L2_deg
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {r z : V} {S₁ L1 L2 L3 : Finset V} {ch : V → Finset V}
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card)
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    (hL3 : L3 = insert z S₁ \ (insert r L1 ∪ L2))
    {b w : V} (hb : b ∈ L1) (hw : w ∈ ch b) (hwz : w ≠ z) :
    2 ≤ (L2.filter (G.Adj w)).card + (L3.filter (G.Adj w)).card := by
  have hw_raw := hw
  rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at hw_raw
  have hwS1 : w ∈ S₁ := by
    rcases Finset.mem_insert.mp hw_raw.1.2 with rfl | h
    · exact (hwz rfl).elim
    · exact h
  have hd := hdeg w hwS1
  have hwr : r ≠ w := fun eq => hw_raw.2 (Finset.mem_insert.mpr (Or.inl eq.symm))
  have hrb : G.Adj r b := by
    have := hb
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1
  have hsub : G.neighborFinset w ∩ insert z S₁ ⊆
      insert b (L2.filter (G.Adj w) ∪ L3.filter (G.Adj w)) := by
    intro x hx
    rw [Finset.mem_inter, G.mem_neighborFinset] at hx
    by_cases hxr : x = r
    · exfalso
      subst hxr
      apply hw_raw.2
      refine Finset.mem_insert_of_mem ?_
      rw [hL1, Finset.mem_inter, G.mem_neighborFinset]
      exact ⟨hx.1.symm, hw_raw.1.2⟩
    · by_cases hxL1 : x ∈ L1
      · have hrx : G.Adj r x := by
          rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hxL1
          exact hxL1.1
        have hxb : x = b := common_nb_eq no4 hwr hrx hx.1 hrb hw_raw.1.1.symm
        exact Finset.mem_insert.mpr (Or.inl hxb)
      · refine Finset.mem_insert_of_mem ?_
        by_cases hxL2 : x ∈ L2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxL2, hx.1⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hx.1⟩)
          rw [hL3, Finset.mem_sdiff, Finset.mem_union]
          refine ⟨hx.2, ?_⟩
          rintro (h1 | h2)
          · rcases Finset.mem_insert.mp h1 with h1r | h1L
            · exact hxr h1r
            · exact hxL1 h1L
          · exact hxL2 h2
  have hle1 := Finset.card_le_card hsub
  have hle2 := Finset.card_insert_le b (L2.filter (G.Adj w) ∪ L3.filter (G.Adj w))
  have hle3 := Finset.card_union_le (L2.filter (G.Adj w)) (L3.filter (G.Adj w))
  omega
private lemma bfs_no_edge_ch_adj
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {r z : V} {S₁ L1 : Finset V} {ch : V → Finset V}
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    {b₁ b₂ w₁ w₂ : V} (hb₁ : b₁ ∈ L1) (hb₂ : b₂ ∈ L1) (hadj : G.Adj b₁ b₂)
    (hw₁ : w₁ ∈ ch b₁) (hw₂ : w₂ ∈ ch b₂) :
    ¬ G.Adj w₁ w₂ := by
  intro hw
  rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at hw₁ hw₂
  rcases c4_free_of_no_c4 no4 hadj hw₂.1.1 hw.symm hw₁.1.1.symm with h | h
  · exact hw₂.2 (Finset.mem_insert_of_mem (h ▸ hb₁))
  · exact hw₁.2 (Finset.mem_insert_of_mem (h ▸ hb₂))
private lemma bfs_adj_ch_le_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {r z : V} {S₁ L1 : Finset V} {ch : V → Finset V}
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    {b w : V} (hwb : w ≠ b) :
    ((ch b).filter (G.Adj w)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u₁ hu₁ u₂ hu₂
  rw [Finset.mem_filter] at hu₁ hu₂
  have hbu₁ : G.Adj b u₁ := by
    have := hu₁.1
    rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  have hbu₂ : G.Adj b u₂ := by
    have := hu₂.1
    rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  exact common_nb_eq no4 hwb.symm hbu₁ hu₁.2 hbu₂ hu₂.2
private lemma bfs_L3_singleton_deg
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {r z : V} {S₁ L1 L2 L3 : Finset V} {ch : V → Finset V}
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card)
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    (hL2 : L2 = L1.biUnion ch)
    (hL3 : L3 = insert z S₁ \ (insert r L1 ∪ L2))
    {q : V} (hqL3 : L3 = {q}) (hqz : q ≠ z) :
    3 ≤ (L2.filter (G.Adj q)).card := by
  have hq_mem : q ∈ L3 := by rw [hqL3]; exact Finset.mem_singleton_self q
  rw [hL3, Finset.mem_sdiff, Finset.mem_union] at hq_mem
  have hqS1 : q ∈ S₁ := by
    rcases Finset.mem_insert.mp hq_mem.1 with rfl | h
    · exact (hqz rfl).elim
    · exact h
  have hd := hdeg q hqS1
  have hsub : G.neighborFinset q ∩ insert z S₁ ⊆ L2.filter (G.Adj q) := by
    intro x hx
    rw [Finset.mem_inter, G.mem_neighborFinset] at hx
    refine Finset.mem_filter.mpr ⟨?_, hx.1⟩
    by_contra hxL2
    have hxr : x ≠ r := by
      rintro rfl
      apply hq_mem.2
      left
      refine Finset.mem_insert_of_mem ?_
      rw [hL1, Finset.mem_inter, G.mem_neighborFinset]
      exact ⟨hx.1.symm, hq_mem.1⟩
    have hxL1 : x ∉ L1 := by
      intro hx1
      apply hq_mem.2
      right
      rw [hL2, Finset.mem_biUnion]
      refine ⟨x, hx1, ?_⟩
      rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset]
      exact ⟨⟨hx.1.symm, hq_mem.1⟩, fun h => hq_mem.2 (Or.inl h)⟩
    have hxL3 : x ∈ L3 := by
      rw [hL3, Finset.mem_sdiff, Finset.mem_union]
      refine ⟨hx.2, ?_⟩
      rintro (h1 | h2)
      · rcases Finset.mem_insert.mp h1 with h1r | h1L
        · exact hxr h1r
        · exact hxL1 h1L
      · exact hxL2 h2
    rw [hqL3, Finset.mem_singleton] at hxL3
    exact G.loopless.irrefl q (hxL3 ▸ hx.1)
  exact le_trans hd (Finset.card_le_card hsub)
private lemma case_L1_three_adj_212
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {r z : V} {S₁ L1 L2 L3 : Finset V} {ch : V → Finset V}
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card)
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    (hL2 : L2 = L1.biUnion ch)
    (hL3 : L3 = insert z S₁ \ (insert r L1 ∪ L2))
    {v₁ v₂ v₃ : V} (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hL1eq : L1 = {v₁, v₂, v₃}) (hadj12 : G.Adj v₁ v₂)
    (hc1 : (ch v₁).card = 2) (hc2 : (ch v₂).card = 1) (hc3 : (ch v₃).card = 2) :
    1 ≤ L3.card := by
  by_contra hL3_0
  have hL3empty : L3 = ∅ := Finset.card_eq_zero.mp (by omega)
  have hv₁ : v₁ ∈ L1 := by rw [hL1eq]; simp
  have hv₂ : v₂ ∈ L1 := by rw [hL1eq]; simp
  have hv₃ : v₃ ∈ L1 := by rw [hL1eq]; simp
  obtain ⟨w₁, w₁', hww1, hch1⟩ := Finset.card_eq_two.mp hc1
  obtain ⟨w₂, hch2⟩ := Finset.card_eq_one.mp hc2
  obtain ⟨u₁, u₂, huu, hch3⟩ := Finset.card_eq_two.mp hc3
  have hw₁_ch : w₁ ∈ ch v₁ := by rw [hch1]; simp
  have hw₁'_ch : w₁' ∈ ch v₁ := by rw [hch1]; simp
  have hw₂_ch : w₂ ∈ ch v₂ := by rw [hch2]; simp
  have hu₁_ch : u₁ ∈ ch v₃ := by rw [hch3]; simp
  have hu₂_ch : u₂ ∈ ch v₃ := by rw [hch3]; simp
  have hL2eq : L2 = {w₁, w₁', w₂, u₁, u₂} := by
    rw [hL2, hL1eq]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, hch1, hch2, hch3]
    tauto
  have hdisj12 := bfs_ch_disj G no4 hL1 hch hv₁ hv₂ hv₁₂
  have hdisj13 := bfs_ch_disj G no4 hL1 hch hv₁ hv₃ hv₁₃
  have hdisj23 := bfs_ch_disj G no4 hL1 hch hv₂ hv₃ hv₂₃
  have hw₁_ne_w₂ : w₁ ≠ w₂ := fun eq =>
    Finset.disjoint_left.mp hdisj12 hw₁_ch (eq ▸ hw₂_ch)
  have hw₁'_ne_w₂ : w₁' ≠ w₂ := fun eq =>
    Finset.disjoint_left.mp hdisj12 hw₁'_ch (eq ▸ hw₂_ch)
  have hu₁_ne_w₂ : u₁ ≠ w₂ := fun eq =>
    Finset.disjoint_left.mp hdisj23 hw₂_ch (eq ▸ hu₁_ch)
  have hu₂_ne_w₂ : u₂ ≠ w₂ := fun eq =>
    Finset.disjoint_left.mp hdisj23 hw₂_ch (eq ▸ hu₂_ch)
  have hw₁_ne_u₁ : w₁ ≠ u₁ := fun eq =>
    Finset.disjoint_left.mp hdisj13 hw₁_ch (eq ▸ hu₁_ch)
  have hw₁_ne_u₂ : w₁ ≠ u₂ := fun eq =>
    Finset.disjoint_left.mp hdisj13 hw₁_ch (eq ▸ hu₂_ch)
  have hw₁'_ne_u₁ : w₁' ≠ u₁ := fun eq =>
    Finset.disjoint_left.mp hdisj13 hw₁'_ch (eq ▸ hu₁_ch)
  have hw₁'_ne_u₂ : w₁' ≠ u₂ := fun eq =>
    Finset.disjoint_left.mp hdisj13 hw₁'_ch (eq ▸ hu₂_ch)
  have hnot_w₂_w₁ : ¬ G.Adj w₂ w₁ :=
    bfs_no_edge_ch_adj G no4 hch hv₂ hv₁ hadj12.symm hw₂_ch hw₁_ch
  have hnot_w₂_w₁' : ¬ G.Adj w₂ w₁' :=
    bfs_no_edge_ch_adj G no4 hch hv₂ hv₁ hadj12.symm hw₂_ch hw₁'_ch
  have hw₂_ne_v₃ : w₂ ≠ v₃ := by
    have := hw₂_ch
    rw [hch, Finset.mem_sdiff] at this
    exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₃))
  have hw₁_ne_v₃ : w₁ ≠ v₃ := by
    have := hw₁_ch
    rw [hch, Finset.mem_sdiff] at this
    exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₃))
  have hu₁_ne_v₁ : u₁ ≠ v₁ := by
    have := hu₁_ch
    rw [hch, Finset.mem_sdiff] at this
    exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₁))
  have hu₂_ne_v₁ : u₂ ≠ v₁ := by
    have := hu₂_ch
    rw [hch, Finset.mem_sdiff] at this
    exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₁))
  have hw₂_eq_z : w₂ = z := by
    by_contra hw₂z
    have hd := bfs_L2_deg G no4 hdeg hL1 hch hL3 hv₂ hw₂_ch hw₂z
    rw [hL3empty, Finset.filter_empty, Finset.card_empty, add_zero] at hd
    have hsub : L2.filter (G.Adj w₂) ⊆ (ch v₃).filter (G.Adj w₂) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      refine Finset.mem_filter.mpr ⟨?_, hx.2⟩
      rw [hL2eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.1 with rfl | rfl | rfl | rfl | rfl
      · exact (hnot_w₂_w₁ hx.2).elim
      · exact (hnot_w₂_w₁' hx.2).elim
      · exact (G.loopless.irrefl _ hx.2).elim
      · exact hu₁_ch
      · exact hu₂_ch
    have hle := le_trans (Finset.card_le_card hsub) (bfs_adj_ch_le_one G no4 hch hw₂_ne_v₃)
    omega
  have hdeg_L2 : ∀ {b w : V}, b ∈ L1 → w ∈ ch b → w ≠ w₂ → 2 ≤ (L2.filter (G.Adj w)).card := by
    intro b w hb hw hne
    have hd := bfs_L2_deg G no4 hdeg hL1 hch hL3 hb hw (hw₂_eq_z ▸ hne)
    rw [hL3empty, Finset.filter_empty, Finset.card_empty, add_zero] at hd
    exact hd
  have hw₁_deg := hdeg_L2 hv₁ hw₁_ch hw₁_ne_w₂
  have hw₁_sub : L2.filter (G.Adj w₁) ⊆
      ({w₁'} : Finset V).filter (G.Adj w₁) ∪ (ch v₃).filter (G.Adj w₁) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [hL2eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx.1 with rfl | rfl | rfl | rfl | rfl
    · exact (G.loopless.irrefl _ hx.2).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hx.2⟩)
    · exact (hnot_w₂_w₁ hx.2.symm).elim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu₁_ch, hx.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu₂_ch, hx.2⟩)
  have hw₁_card_le := le_trans (Finset.card_le_card hw₁_sub) (Finset.card_union_le _ _)
  have hw₁_ch3_le := bfs_adj_ch_le_one G no4 hch hw₁_ne_v₃
  have hw₁_sing_le : (({w₁'} : Finset V).filter (G.Adj w₁)).card ≤ 1 :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have hadj_w₁_w₁' : G.Adj w₁ w₁' := by
    have hpos : 0 < (({w₁'} : Finset V).filter (G.Adj w₁)).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_singleton] at hx
    exact hx.1 ▸ hx.2
  have hw₁_has_u : G.Adj w₁ u₁ ∨ G.Adj w₁ u₂ := by
    have hpos : 0 < ((ch v₃).filter (G.Adj w₁)).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, hch3, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu.1 with rfl | rfl
    · exact Or.inl hu.2
    · exact Or.inr hu.2
  have hw₁'_deg := hdeg_L2 hv₁ hw₁'_ch hw₁'_ne_w₂
  have hw₁'_sub : L2.filter (G.Adj w₁') ⊆
      ({w₁} : Finset V).filter (G.Adj w₁') ∪ (ch v₃).filter (G.Adj w₁') := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [hL2eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx.1 with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hx.2⟩)
    · exact (G.loopless.irrefl _ hx.2).elim
    · exact (hnot_w₂_w₁' hx.2.symm).elim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu₁_ch, hx.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu₂_ch, hx.2⟩)
  have hw₁'_card_le := le_trans (Finset.card_le_card hw₁'_sub) (Finset.card_union_le _ _)
  have hw₁'_sing_le : (({w₁} : Finset V).filter (G.Adj w₁')).card ≤ 1 :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have hw₁'_has_u : G.Adj w₁' u₁ ∨ G.Adj w₁' u₂ := by
    have hpos : 0 < ((ch v₃).filter (G.Adj w₁')).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, hch3, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu.1 with rfl | rfl
    · exact Or.inl hu.2
    · exact Or.inr hu.2
  have hv₁w₁ : G.Adj v₁ w₁ := by
    have := hw₁_ch
    rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  have hv₁w₁' : G.Adj v₁ w₁' := by
    have := hw₁'_ch
    rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  have hno_u₁ : ¬ (G.Adj w₁ u₁ ∧ G.Adj w₁' u₁) := fun ⟨h1, h2⟩ =>
    hww1 (common_nb_eq no4 hu₁_ne_v₁.symm hv₁w₁ h1.symm hv₁w₁' h2.symm)
  have hno_u₂ : ¬ (G.Adj w₁ u₂ ∧ G.Adj w₁' u₂) := fun ⟨h1, h2⟩ =>
    hww1 (common_nb_eq no4 hu₂_ne_v₁.symm hv₁w₁ h1.symm hv₁w₁' h2.symm)
  have hnot_u₁_u₂ : ¬ G.Adj u₁ u₂ := by
    intro hu12
    rcases hw₁_has_u with h1 | h1 <;> rcases hw₁'_has_u with h2 | h2
    · exact hno_u₁ ⟨h1, h2⟩
    · rcases c4_free_of_no_c4 no4 hadj_w₁_w₁' h2 hu12.symm h1.symm with eq | eq
      · exact hw₁_ne_u₂ eq
      · exact hw₁'_ne_u₁ eq
    · rcases c4_free_of_no_c4 no4 hadj_w₁_w₁' h2 hu12 h1.symm with eq | eq
      · exact hw₁_ne_u₁ eq
      · exact hw₁'_ne_u₂ eq
    · exact hno_u₂ ⟨h1, h2⟩
  have hu₁_w₂ : G.Adj u₁ w₂ := by
    have hd := hdeg_L2 hv₃ hu₁_ch hu₁_ne_w₂
    have hsub : L2.filter (G.Adj u₁) ⊆
        (ch v₁).filter (G.Adj u₁) ∪ ({w₂} : Finset V).filter (G.Adj u₁) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hL2eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.1 with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw₁_ch, hx.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw₁'_ch, hx.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hx.2⟩)
      · exact (G.loopless.irrefl _ hx.2).elim
      · exact (hnot_u₁_u₂ hx.2).elim
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hch1_le := bfs_adj_ch_le_one G no4 hch hu₁_ne_v₁
    have hpos : 0 < (({w₂} : Finset V).filter (G.Adj u₁)).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_singleton] at hx
    exact hx.1 ▸ hx.2
  have hu₂_w₂ : G.Adj u₂ w₂ := by
    have hd := hdeg_L2 hv₃ hu₂_ch hu₂_ne_w₂
    have hsub : L2.filter (G.Adj u₂) ⊆
        (ch v₁).filter (G.Adj u₂) ∪ ({w₂} : Finset V).filter (G.Adj u₂) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hL2eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.1 with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw₁_ch, hx.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw₁'_ch, hx.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hx.2⟩)
      · exact (hnot_u₁_u₂ hx.2.symm).elim
      · exact (G.loopless.irrefl _ hx.2).elim
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hch1_le := bfs_adj_ch_le_one G no4 hch hu₂_ne_v₁
    have hpos : 0 < (({w₂} : Finset V).filter (G.Adj u₂)).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_singleton] at hx
    exact hx.1 ▸ hx.2
  have hv₃u₁ : G.Adj v₃ u₁ := by
    have := hu₁_ch
    rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  have hv₃u₂ : G.Adj v₃ u₂ := by
    have := hu₂_ch
    rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  exact huu (common_nb_eq no4 hw₂_ne_v₃.symm hv₃u₁ hu₁_w₂.symm hv₃u₂ hu₂_w₂.symm)
private lemma case_L1_three_adj_c8
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {r z : V} {S₁ L1 L2 L3 : Finset V} {ch : V → Finset V}
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    (hL2 : L2 = L1.biUnion ch)
    (hL3 : L3 = insert z S₁ \ (insert r L1 ∪ L2))
    {v₁ v₂ v₃ w₁ w₂ u q : V}
    (hv₁ : v₁ ∈ L1) (hv₂ : v₂ ∈ L1) (hv₃ : v₃ ∈ L1)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hadj12 : G.Adj v₁ v₂)
    (hw₁ : w₁ ∈ ch v₁) (hw₂ : w₂ ∈ ch v₂) (hu : u ∈ ch v₃) (hq : q ∈ L3)
    (hq1 : G.Adj w₁ q) (hq2 : G.Adj w₂ q) (hu1 : G.Adj w₁ u) :
    False := by
  have hrv₁ : G.Adj r v₁ := by
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hv₁; exact hv₁.1
  have hrv₃ : G.Adj r v₃ := by
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hv₃; exact hv₃.1
  have hv₃u : G.Adj v₃ u := by
    have := hu; rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  have hv₂w₂ : G.Adj v₂ w₂ := by
    have := hw₂; rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  have hL1_not_r : ∀ x ∈ L1, r ≠ x := fun x hx eq => by
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hx
    exact G.loopless.irrefl r (eq ▸ hx.1)
  have hch_not_r : ∀ b w, w ∈ ch b → r ≠ w := fun b w hw eq => by
    rw [hch, Finset.mem_sdiff] at hw
    exact hw.2 (Finset.mem_insert.mpr (Or.inl eq.symm))
  have hch_not_L1 : ∀ b w x, w ∈ ch b → x ∈ L1 → w ≠ x := fun b w x hw hx eq => by
    rw [hch, Finset.mem_sdiff] at hw
    exact hw.2 (Finset.mem_insert_of_mem (eq ▸ hx))
  have hq_not_r : r ≠ q := fun eq => by
    rw [hL3, Finset.mem_sdiff, Finset.mem_union] at hq
    exact hq.2 (Or.inl (Finset.mem_insert.mpr (Or.inl eq.symm)))
  have hq_not_L1 : ∀ x ∈ L1, q ≠ x := fun x hx eq => by
    rw [hL3, Finset.mem_sdiff, Finset.mem_union] at hq
    exact hq.2 (Or.inl (Finset.mem_insert_of_mem (eq ▸ hx)))
  have hq_not_ch : ∀ b w, b ∈ L1 → w ∈ ch b → q ≠ w := fun b w hb hw eq => by
    rw [hL3, Finset.mem_sdiff, Finset.mem_union] at hq
    apply hq.2
    right
    rw [hL2, Finset.mem_biUnion]
    exact ⟨b, hb, eq ▸ hw⟩
  have hdisj12 := bfs_ch_disj G no4 hL1 hch hv₁ hv₂ hv₁₂
  have hdisj13 := bfs_ch_disj G no4 hL1 hch hv₁ hv₃ hv₁₃
  have hdisj23 := bfs_ch_disj G no4 hL1 hch hv₂ hv₃ hv₂₃
  have hw₁_ne_w₂ : w₁ ≠ w₂ := fun eq => Finset.disjoint_left.mp hdisj12 hw₁ (eq ▸ hw₂)
  have hu_ne_w₁ : u ≠ w₁ := fun eq => Finset.disjoint_left.mp hdisj13 hw₁ (eq ▸ hu)
  have hu_ne_w₂ : u ≠ w₂ := fun eq => Finset.disjoint_left.mp hdisj23 hw₂ (eq ▸ hu)
  have hnd : [r, v₃, u, w₁, q, w₂, v₂, v₁].Nodup :=
    nodup8
      (hL1_not_r v₃ hv₃) (hch_not_r v₃ u hu) (hch_not_r v₁ w₁ hw₁) hq_not_r
      (hch_not_r v₂ w₂ hw₂) (hL1_not_r v₂ hv₂) (hL1_not_r v₁ hv₁)
      (hch_not_L1 v₃ u v₃ hu hv₃).symm (hch_not_L1 v₁ w₁ v₃ hw₁ hv₃).symm
      (hq_not_L1 v₃ hv₃).symm (hch_not_L1 v₂ w₂ v₃ hw₂ hv₃).symm hv₂₃.symm hv₁₃.symm
      hu_ne_w₁ (hq_not_ch v₃ u hv₃ hu).symm hu_ne_w₂
      (hch_not_L1 v₃ u v₂ hu hv₂) (hch_not_L1 v₃ u v₁ hu hv₁)
      (hq_not_ch v₁ w₁ hv₁ hw₁).symm hw₁_ne_w₂
      (hch_not_L1 v₁ w₁ v₂ hw₁ hv₂) (hch_not_L1 v₁ w₁ v₁ hw₁ hv₁)
      (hq_not_ch v₂ w₂ hv₂ hw₂) (hq_not_L1 v₂ hv₂) (hq_not_L1 v₁ hv₁)
      (hch_not_L1 v₂ w₂ v₂ hw₂ hv₂) (hch_not_L1 v₂ w₂ v₁ hw₂ hv₁)
      hv₁₂.symm
  exact no8 (cycle8 hnd hrv₁.symm hrv₃ hv₃u hu1.symm hq1 hq2.symm hv₂w₂.symm hadj12.symm)
private lemma case_L1_three_adj
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {r z : V} {S₁ L1 L2 L3 : Finset V} {ch : V → Finset V}
    (hrz : ¬ G.Adj r z)
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card)
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    (hL2 : L2 = L1.biUnion ch)
    (hL3 : L3 = insert z S₁ \ (insert r L1 ∪ L2))
    {v₁ v₂ v₃ : V} (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hL1eq : L1 = {v₁, v₂, v₃}) (hadj12 : G.Adj v₁ v₂) :
    6 ≤ L2.card + L3.card := by
  have hv₁ : v₁ ∈ L1 := by rw [hL1eq]; simp
  have hv₂ : v₂ ∈ L1 := by rw [hL1eq]; simp
  have hv₃ : v₃ ∈ L1 := by rw [hL1eq]; simp
  have hL2card : L2.card = (ch v₁).card + (ch v₂).card + (ch v₃).card := by
    rw [hL2, Finset.card_biUnion (fun a ha b hb hne => bfs_ch_disj G no4 hL1 hch ha hb hne)]
    rw [hL1eq]
    have hv₁_not : v₁ ∉ ({v₂, v₃} : Finset V) := by simp [hv₁₂, hv₁₃]
    have hv₂_not : v₂ ∉ ({v₃} : Finset V) := by simp [hv₂₃]
    rw [Finset.sum_insert hv₁_not, Finset.sum_insert hv₂_not, Finset.sum_singleton]
    omega
  have hc1_ge : 1 ≤ (ch v₁).card := by
    have h1 := bfs_ch_card_add G hrz hdeg hL1 hch hv₁
    have h2 := bfs_L1_adj_le_one G no4 hL1 hv₁
    omega
  have hc2_ge : 1 ≤ (ch v₂).card := by
    have h1 := bfs_ch_card_add G hrz hdeg hL1 hch hv₂
    have h2 := bfs_L1_adj_le_one G no4 hL1 hv₂
    omega
  have hnot13 : ¬ G.Adj v₁ v₃ := by
    intro h13
    have hle := bfs_L1_adj_le_one G no4 hL1 hv₁
    have h2in : v₂ ∈ L1.filter (G.Adj v₁) := Finset.mem_filter.mpr ⟨hv₂, hadj12⟩
    have h3in : v₃ ∈ L1.filter (G.Adj v₁) := Finset.mem_filter.mpr ⟨hv₃, h13⟩
    exact hv₂₃ (Finset.card_le_one.mp hle v₂ h2in v₃ h3in)
  have hnot23 : ¬ G.Adj v₂ v₃ := by
    intro h23
    have hle := bfs_L1_adj_le_one G no4 hL1 hv₂
    have h1in : v₁ ∈ L1.filter (G.Adj v₂) := Finset.mem_filter.mpr ⟨hv₁, hadj12.symm⟩
    have h3in : v₃ ∈ L1.filter (G.Adj v₂) := Finset.mem_filter.mpr ⟨hv₃, h23⟩
    exact hv₁₃ (Finset.card_le_one.mp hle v₁ h1in v₃ h3in)
  have hfilt3 : L1.filter (G.Adj v₃) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    rw [hL1eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact fun h => hnot13 h.symm
    · exact fun h => hnot23 h.symm
    · exact G.loopless.irrefl _
  have hc3_ge : 2 ≤ (ch v₃).card := by
    have h1 := bfs_ch_card_add G hrz hdeg hL1 hch hv₃
    rw [hfilt3, Finset.card_empty] at h1
    omega
  by_cases hL2_ge6 : 6 ≤ L2.card
  · omega
  have h11_L3_ge1 : (ch v₁).card = 1 → (ch v₂).card = 1 → 1 ≤ L3.card := by
    intro hc1 hc2
    obtain ⟨w₁, hch1⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨w₂, hch2⟩ := Finset.card_eq_one.mp hc2
    have hw₁_ch : w₁ ∈ ch v₁ := by rw [hch1]; simp
    have hw₂_ch : w₂ ∈ ch v₂ := by rw [hch2]; simp
    have hdisj12 := bfs_ch_disj G no4 hL1 hch hv₁ hv₂ hv₁₂
    have hw₁_ne_w₂ : w₁ ≠ w₂ := fun eq => Finset.disjoint_left.mp hdisj12 hw₁_ch (eq ▸ hw₂_ch)
    have hnot12 : ¬ G.Adj w₁ w₂ :=
      bfs_no_edge_ch_adj G no4 hch hv₁ hv₂ hadj12 hw₁_ch hw₂_ch
    have hL2_union : L2 = ch v₁ ∪ ch v₂ ∪ ch v₃ := by
      rw [hL2, hL1eq]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, exists_eq_or_imp, exists_eq_left]
      tauto
    have hle_L2 : ∀ {b w : V}, b ∈ L1 → w ∈ ch b → (w = w₁ ∨ w = w₂) →
        (L2.filter (G.Adj w)).card ≤ 1 := by
      intro b w _ hw hcase
      have hne_v₃ : w ≠ v₃ := by
        have := hw; rw [hch, Finset.mem_sdiff] at this
        exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₃))
      have hsub : L2.filter (G.Adj w) ⊆ (ch v₃).filter (G.Adj w) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        refine Finset.mem_filter.mpr ⟨?_, hx.2⟩
        rw [hL2_union, hch1, hch2] at hx
        simp only [Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx.1 with (rfl | rfl) | hx3
        · rcases hcase with rfl | rfl
          · exact (G.loopless.irrefl _ hx.2).elim
          · exact (hnot12 hx.2.symm).elim
        · rcases hcase with rfl | rfl
          · exact (hnot12 hx.2).elim
          · exact (G.loopless.irrefl _ hx.2).elim
        · exact hx3
      exact le_trans (Finset.card_le_card hsub) (bfs_adj_ch_le_one G no4 hch hne_v₃)
    by_cases hw₁z : w₁ = z
    · have hw₂z : w₂ ≠ z := fun eq => hw₁_ne_w₂ (hw₁z.trans eq.symm)
      have hd := bfs_L2_deg G no4 hdeg hL1 hch hL3 hv₂ hw₂_ch hw₂z
      have h1 := hle_L2 hv₂ hw₂_ch (Or.inr rfl)
      have h2 := Finset.card_filter_le L3 (G.Adj w₂)
      omega
    · have hd := bfs_L2_deg G no4 hdeg hL1 hch hL3 hv₁ hw₁_ch hw₁z
      have h1 := hle_L2 hv₁ hw₁_ch (Or.inl rfl)
      have h2 := Finset.card_filter_le L3 (G.Adj w₁)
      omega
  have hcases :
      ((ch v₁).card = 1 ∧ (ch v₂).card = 1 ∧ (ch v₃).card = 3) ∨
      ((ch v₁).card = 2 ∧ (ch v₂).card = 1 ∧ (ch v₃).card = 2) ∨
      ((ch v₁).card = 1 ∧ (ch v₂).card = 2 ∧ (ch v₃).card = 2) ∨
      ((ch v₁).card = 1 ∧ (ch v₂).card = 1 ∧ (ch v₃).card = 2) := by omega
  rcases hcases with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
  · have hL3ge := h11_L3_ge1 hc1 hc2
    omega
  · have hL3ge := case_L1_three_adj_212 G no4 hdeg hL1 hch hL2 hL3
      hv₁₂ hv₁₃ hv₂₃ hL1eq hadj12 hc1 hc2 hc3
    omega
  · have hL1eq' : L1 = {v₂, v₁, v₃} := by
      rw [hL1eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hL3ge := case_L1_three_adj_212 G no4 hdeg hL1 hch hL2 hL3
      hv₁₂.symm hv₂₃ hv₁₃ hL1eq' hadj12.symm hc2 hc1 hc3
    omega
  ·
    have hL3ge1 := h11_L3_ge1 hc1 hc2
    by_contra hlt
    have hL3eq1 : L3.card = 1 := by omega
    obtain ⟨q, hqL3⟩ := Finset.card_eq_one.mp hL3eq1
    have hq_mem : q ∈ L3 := by rw [hqL3]; exact Finset.mem_singleton_self q
    obtain ⟨w₁, hch1⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨w₂, hch2⟩ := Finset.card_eq_one.mp hc2
    have hw₁_ch : w₁ ∈ ch v₁ := by rw [hch1]; simp
    have hw₂_ch : w₂ ∈ ch v₂ := by rw [hch2]; simp
    have hdisj12 := bfs_ch_disj G no4 hL1 hch hv₁ hv₂ hv₁₂
    have hw₁_ne_w₂ : w₁ ≠ w₂ := fun eq => Finset.disjoint_left.mp hdisj12 hw₁_ch (eq ▸ hw₂_ch)
    have hnot12 : ¬ G.Adj w₁ w₂ :=
      bfs_no_edge_ch_adj G no4 hch hv₁ hv₂ hadj12 hw₁_ch hw₂_ch
    have hL2_union : L2 = ch v₁ ∪ ch v₂ ∪ ch v₃ := by
      rw [hL2, hL1eq]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, exists_eq_or_imp, exists_eq_left]
      tauto
    have hnb_of_nez : ∀ {b w : V}, b ∈ L1 → w ∈ ch b → (w = w₁ ∨ w = w₂) → w ≠ z →
        G.Adj w q ∧ ∃ u ∈ ch v₃, G.Adj w u := by
      intro b w hb hw hcase hwz
      have hd := bfs_L2_deg G no4 hdeg hL1 hch hL3 hb hw hwz
      have hne_v₃ : w ≠ v₃ := by
        have := hw; rw [hch, Finset.mem_sdiff] at this
        exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₃))
      have hsub : L2.filter (G.Adj w) ⊆ (ch v₃).filter (G.Adj w) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        refine Finset.mem_filter.mpr ⟨?_, hx.2⟩
        rw [hL2_union, hch1, hch2] at hx
        simp only [Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx.1 with (rfl | rfl) | hx3
        · rcases hcase with rfl | rfl
          · exact (G.loopless.irrefl _ hx.2).elim
          · exact (hnot12 hx.2.symm).elim
        · rcases hcase with rfl | rfl
          · exact (hnot12 hx.2).elim
          · exact (G.loopless.irrefl _ hx.2).elim
        · exact hx3
      have hle_L2 := le_trans (Finset.card_le_card hsub) (bfs_adj_ch_le_one G no4 hch hne_v₃)
      have hle_L3 : (L3.filter (G.Adj w)).card ≤ 1 := by
        rw [hqL3]; exact le_trans (Finset.card_filter_le _ _) (by simp)
      have hq_adj : G.Adj w q := by
        have hpos : 0 < (L3.filter (G.Adj w)).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter, hqL3, Finset.mem_singleton] at hx
        exact hx.1 ▸ hx.2
      have hu_ex : ∃ u ∈ ch v₃, G.Adj w u := by
        have hpos : 0 < ((ch v₃).filter (G.Adj w)).card := by
          have := Finset.card_le_card hsub
          omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hu
        exact ⟨u, hu.1, hu.2⟩
      exact ⟨hq_adj, hu_ex⟩
    by_cases hqz : q = z
    · have hw₁z : w₁ ≠ z := by
        intro eq
        have := hq_mem
        rw [hL3, Finset.mem_sdiff, Finset.mem_union] at this
        apply this.2
        right
        rw [hL2, Finset.mem_biUnion]
        exact ⟨v₁, hv₁, hqz.symm ▸ eq.symm ▸ hw₁_ch⟩
      have hw₂z : w₂ ≠ z := by
        intro eq
        have := hq_mem
        rw [hL3, Finset.mem_sdiff, Finset.mem_union] at this
        apply this.2
        right
        rw [hL2, Finset.mem_biUnion]
        exact ⟨v₂, hv₂, hqz.symm ▸ eq.symm ▸ hw₂_ch⟩
      obtain ⟨hq1, u, hu, hu1⟩ := hnb_of_nez hv₁ hw₁_ch (Or.inl rfl) hw₁z
      obtain ⟨hq2, _⟩ := hnb_of_nez hv₂ hw₂_ch (Or.inr rfl) hw₂z
      exact case_L1_three_adj_c8 G no4 no8 hL1 hch hL2 hL3
        hv₁ hv₂ hv₃ hv₁₂ hv₁₃ hv₂₃ hadj12 hw₁_ch hw₂_ch hu hq_mem hq1 hq2 hu1
    · have hqdeg := bfs_L3_singleton_deg G hdeg hL1 hch hL2 hL3 hqL3 hqz
      have hq_ne_v₃ : q ≠ v₃ := fun eq => by
        have := hq_mem
        rw [hL3, Finset.mem_sdiff, Finset.mem_union] at this
        exact this.2 (Or.inl (Finset.mem_insert_of_mem (eq ▸ hv₃)))
      have hq_sub : L2.filter (G.Adj q) ⊆
          ({w₁} : Finset V).filter (G.Adj q) ∪
          (({w₂} : Finset V).filter (G.Adj q) ∪ (ch v₃).filter (G.Adj q)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [hL2_union, hch1, hch2] at hx
        simp only [Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx.1 with (rfl | rfl) | hx3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hx.2⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hx.2⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx3, hx.2⟩))
      have hq_le1 := le_trans (Finset.card_le_card hq_sub) (Finset.card_union_le _ _)
      have hq_le2 := Finset.card_union_le (({w₂} : Finset V).filter (G.Adj q))
        ((ch v₃).filter (G.Adj q))
      have hq_ch3 := bfs_adj_ch_le_one G no4 hch hq_ne_v₃
      have hq_s1 : (({w₁} : Finset V).filter (G.Adj q)).card ≤ 1 :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have hq_s2 : (({w₂} : Finset V).filter (G.Adj q)).card ≤ 1 :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have hq1 : G.Adj w₁ q := by
        have hpos : 0 < (({w₁} : Finset V).filter (G.Adj q)).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter, Finset.mem_singleton] at hx
        exact (hx.1 ▸ hx.2).symm
      have hq2 : G.Adj w₂ q := by
        have hpos : 0 < (({w₂} : Finset V).filter (G.Adj q)).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter, Finset.mem_singleton] at hx
        exact (hx.1 ▸ hx.2).symm
      by_cases hw₁z : w₁ = z
      · have hw₂z : w₂ ≠ z := fun eq => hw₁_ne_w₂ (hw₁z.trans eq.symm)
        obtain ⟨_, u, hu, hu2⟩ := hnb_of_nez hv₂ hw₂_ch (Or.inr rfl) hw₂z
        exact case_L1_three_adj_c8 G no4 no8 hL1 hch hL2 hL3
          hv₂ hv₁ hv₃ hv₁₂.symm hv₂₃ hv₁₃ hadj12.symm hw₂_ch hw₁_ch hu hq_mem hq2 hq1 hu2
      · obtain ⟨_, u, hu, hu1⟩ := hnb_of_nez hv₁ hw₁_ch (Or.inl rfl) hw₁z
        exact case_L1_three_adj_c8 G no4 no8 hL1 hch hL2 hL3
          hv₁ hv₂ hv₃ hv₁₂ hv₁₃ hv₂₃ hadj12 hw₁_ch hw₂_ch hu hq_mem hq1 hq2 hu1
theorem side_card_ge_nine
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {z : V} {S₁ : Finset V} (hne : S₁.Nonempty) (hz : z ∉ S₁)
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) :
    9 ≤ S₁.card := by
  obtain ⟨r, hr, hrz⟩ := exists_nonadj_z G no4 hne hz hdeg
  obtain ⟨L1, hL1⟩ : ∃ L1 : Finset V, L1 = G.neighborFinset r ∩ insert z S₁ := ⟨_, rfl⟩
  obtain ⟨ch, hch⟩ : ∃ ch : V → Finset V,
      ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1 := ⟨_, fun _ => rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : Finset V, L2 = L1.biUnion ch := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L3 : Finset V, L3 = insert z S₁ \ (insert r L1 ∪ L2) := ⟨_, rfl⟩
  have hS1_eq : S₁.card = L1.card + L2.card + L3.card :=
    bfs_card_eq G hr hz hL1 hch hL2 hL3
  have hL1_ge3 : 3 ≤ L1.card := by rw [hL1]; exact hdeg r hr
  have hch_ge1 : ∀ b ∈ L1, 1 ≤ (ch b).card := by
    intro b hb
    have h1 := bfs_ch_card_add G hrz hdeg hL1 hch hb
    have h2 := bfs_L1_adj_le_one G no4 hL1 hb
    omega
  have hL2_sum : L2.card = ∑ b ∈ L1, (ch b).card := by
    rw [hL2]
    exact Finset.card_biUnion (fun a ha b hb hne => bfs_ch_disj G no4 hL1 hch ha hb hne)
  have hL1_le_L2 : L1.card ≤ L2.card := by
    rw [hL2_sum]
    calc L1.card = ∑ _b ∈ L1, 1 := by simp
      _ ≤ ∑ b ∈ L1, (ch b).card := Finset.sum_le_sum hch_ge1
  by_cases h5 : 5 ≤ L1.card
  · omega
  by_cases h4 : L1.card = 4
  · by_cases hL2_5 : 5 ≤ L2.card
    · omega
    have hch_eq1 : ∀ b ∈ L1, (ch b).card = 1 := by
      intro b hb
      by_contra hne1
      have hge2 : 2 ≤ (ch b).card := by have := hch_ge1 b hb; omega
      have hsum : L2.card = (ch b).card + ∑ x ∈ L1.erase b, (ch x).card := by
        rw [hL2_sum, ← Finset.add_sum_erase _ _ hb]
      have herase : (L1.erase b).card ≤ ∑ x ∈ L1.erase b, (ch x).card := by
        calc (L1.erase b).card = ∑ _x ∈ L1.erase b, 1 := by simp
          _ ≤ ∑ x ∈ L1.erase b, (ch x).card :=
              Finset.sum_le_sum (fun x hx => hch_ge1 x (Finset.mem_of_mem_erase hx))
      have hce := Finset.card_erase_add_one hb
      omega
    have hadj_eq1 : ∀ b ∈ L1, (L1.filter (G.Adj b)).card = 1 := by
      intro b hb
      have h1 := bfs_ch_card_add G hrz hdeg hL1 hch hb
      have h2 := bfs_L1_adj_le_one G no4 hL1 hb
      have h3 := hch_eq1 b hb
      omega
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < L1.card)
    obtain ⟨v₂, hv₂f⟩ := Finset.card_pos.mp (by rw [hadj_eq1 v₁ hv₁]; omega)
    rw [Finset.mem_filter] at hv₂f
    obtain ⟨hv₂, h12⟩ := hv₂f
    have hv₁₂ : v₁ ≠ v₂ := h12.ne
    have hrem : 0 < (L1 \ {v₁, v₂}).card := by
      have hsub : ({v₁, v₂} : Finset V) ⊆ L1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_sdiff_add_card_eq_card hsub
      have hpair : ({v₁, v₂} : Finset V).card = 2 := Finset.card_pair hv₁₂
      omega
    obtain ⟨v₃, hv₃s⟩ := Finset.card_pos.mp hrem
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv₃s
    obtain ⟨hv₃, hv₃_not⟩ := hv₃s
    have hv₃₁ : v₃ ≠ v₁ := fun eq => hv₃_not (Or.inl eq)
    have hv₃₂ : v₃ ≠ v₂ := fun eq => hv₃_not (Or.inr eq)
    obtain ⟨v₄, hv₄f⟩ := Finset.card_pos.mp (by rw [hadj_eq1 v₃ hv₃]; omega)
    rw [Finset.mem_filter] at hv₄f
    obtain ⟨hv₄, h34⟩ := hv₄f
    have hv₃₄ : v₃ ≠ v₄ := h34.ne
    have hv₄₁ : v₄ ≠ v₁ := by
      intro eq
      have h3in : v₃ ∈ L1.filter (G.Adj v₁) := Finset.mem_filter.mpr ⟨hv₃, (eq ▸ h34).symm⟩
      have h2in : v₂ ∈ L1.filter (G.Adj v₁) := Finset.mem_filter.mpr ⟨hv₂, h12⟩
      exact hv₃₂ (Finset.card_le_one.mp (by rw [hadj_eq1 v₁ hv₁]) v₃ h3in v₂ h2in)
    have hv₄₂ : v₄ ≠ v₂ := by
      intro eq
      have h3in : v₃ ∈ L1.filter (G.Adj v₂) := Finset.mem_filter.mpr ⟨hv₃, (eq ▸ h34).symm⟩
      have h1in : v₁ ∈ L1.filter (G.Adj v₂) := Finset.mem_filter.mpr ⟨hv₁, h12.symm⟩
      exact hv₃₁ (Finset.card_le_one.mp (by rw [hadj_eq1 v₂ hv₂]) v₃ h3in v₁ h1in)
    have hL1eq : L1 = {v₁, v₂, v₃, v₄} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · have h1 : v₁ ∉ ({v₂, v₃, v₄} : Finset V) := by
          simp [hv₁₂, hv₃₁.symm, hv₄₁.symm]
        have h2 : v₂ ∉ ({v₃, v₄} : Finset V) := by simp [hv₃₂.symm, hv₄₂.symm]
        have h3 : v₃ ∉ ({v₄} : Finset V) := by simp [hv₃₄]
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_insert_of_notMem h3, Finset.card_singleton, h4]
    obtain ⟨w₁, hch1⟩ := Finset.card_eq_one.mp (hch_eq1 v₁ hv₁)
    obtain ⟨w₂, hch2⟩ := Finset.card_eq_one.mp (hch_eq1 v₂ hv₂)
    obtain ⟨w₃, hch3⟩ := Finset.card_eq_one.mp (hch_eq1 v₃ hv₃)
    obtain ⟨w₄, hch4⟩ := Finset.card_eq_one.mp (hch_eq1 v₄ hv₄)
    have hw₁_ch : w₁ ∈ ch v₁ := by rw [hch1]; simp
    have hw₂_ch : w₂ ∈ ch v₂ := by rw [hch2]; simp
    have hw₃_ch : w₃ ∈ ch v₃ := by rw [hch3]; simp
    have hw₄_ch : w₄ ∈ ch v₄ := by rw [hch4]; simp
    have hL2eq : L2 = {w₁, w₂, w₃, w₄} := by
      rw [hL2, hL1eq]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, hch1, hch2, hch3, hch4]
    have hne_w : ∀ {i j a b : V}, i ∈ L1 → j ∈ L1 → i ≠ j → a ∈ ch i → b ∈ ch j → a ≠ b :=
      fun hi hj hij ha hb eq =>
        Finset.disjoint_left.mp (bfs_ch_disj G no4 hL1 hch hi hj hij) ha (eq ▸ hb)
    have hw₁₂ : w₁ ≠ w₂ := hne_w hv₁ hv₂ hv₁₂ hw₁_ch hw₂_ch
    have hw₃₄ : w₃ ≠ w₄ := hne_w hv₃ hv₄ hv₃₄ hw₃_ch hw₄_ch
    have hnot12 : ¬ G.Adj w₁ w₂ :=
      bfs_no_edge_ch_adj G no4 hch hv₁ hv₂ h12 hw₁_ch hw₂_ch
    have hnot34 : ¬ G.Adj w₃ w₄ :=
      bfs_no_edge_ch_adj G no4 hch hv₃ hv₄ h34 hw₃_ch hw₄_ch
    have hmiss : ∀ {ba bb wa wa' wb wb' : V},
        ba ∈ L1 → bb ∈ L1 → wa ∈ ch ba → wb ∈ ch bb → wa ≠ wb →
        L2 ⊆ {wa, wa', wb, wb'} → ¬ G.Adj wa wa' → ¬ G.Adj wb wb' → ¬ G.Adj wa wb →
        1 ≤ L3.card := by
      intro ba bb wa wa' wb wb' hba hbb hwa hwb hne hsub hna hnb hnab
      have hle_a : (L2.filter (G.Adj wa)).card ≤ 1 := by
        have hs : L2.filter (G.Adj wa) ⊆ {wb'} := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hx' := hsub hx.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl | rfl | rfl
          · exact (G.loopless.irrefl _ hx.2).elim
          · exact (hna hx.2).elim
          · exact (hnab hx.2).elim
          · exact Finset.mem_singleton_self _
        exact le_trans (Finset.card_le_card hs) (by simp)
      have hle_b : (L2.filter (G.Adj wb)).card ≤ 1 := by
        have hs : L2.filter (G.Adj wb) ⊆ {wa'} := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hx' := hsub hx.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl | rfl | rfl
          · exact (hnab hx.2.symm).elim
          · exact Finset.mem_singleton_self _
          · exact (G.loopless.irrefl _ hx.2).elim
          · exact (hnb hx.2).elim
        exact le_trans (Finset.card_le_card hs) (by simp)
      by_cases hwaz : wa = z
      · have hwbz : wb ≠ z := fun eq => hne (hwaz.trans eq.symm)
        have hd := bfs_L2_deg G no4 hdeg hL1 hch hL3 hbb hwb hwbz
        have hf := Finset.card_filter_le L3 (G.Adj wb)
        omega
      · have hd := bfs_L2_deg G no4 hdeg hL1 hch hL3 hba hwa hwaz
        have hf := Finset.card_filter_le L3 (G.Adj wa)
        omega
    have hL3_ge1 : 1 ≤ L3.card := by
      by_cases e13 : G.Adj w₁ w₃
      · by_cases e14 : G.Adj w₁ w₄
        · by_cases e23 : G.Adj w₂ w₃
          · by_cases e24 : G.Adj w₂ w₄
            · exfalso
              rcases c4_free_of_no_c4 no4 e13 e23.symm e24 e14.symm with eq | eq
              · exact hw₁₂ eq
              · exact hw₃₄ eq
            · exact hmiss hv₂ hv₄ hw₂_ch hw₄_ch (hne_w hv₂ hv₄ hv₄₂.symm hw₂_ch hw₄_ch)
                (by rw [hL2eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
                (fun h => hnot12 h.symm) (fun h => hnot34 h.symm) e24
          · exact hmiss hv₂ hv₃ hw₂_ch hw₃_ch (hne_w hv₂ hv₃ hv₃₂.symm hw₂_ch hw₃_ch)
              (by rw [hL2eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
              (fun h => hnot12 h.symm) hnot34 e23
        · exact hmiss hv₁ hv₄ hw₁_ch hw₄_ch (hne_w hv₁ hv₄ hv₄₁.symm hw₁_ch hw₄_ch)
            (by rw [hL2eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
            hnot12 (fun h => hnot34 h.symm) e14
      · exact hmiss hv₁ hv₃ hw₁_ch hw₃_ch (hne_w hv₁ hv₃ hv₃₁.symm hw₁_ch hw₃_ch)
          (by rw [hL2eq])
          hnot12 hnot34 e13
    omega
  have h3 : L1.card = 3 := by omega
  obtain ⟨v₁, v₂, v₃, hv₁₂, hv₁₃, hv₂₃, hL1eq⟩ := Finset.card_eq_three.mp h3
  by_cases h12 : G.Adj v₁ v₂
  · have := case_L1_three_adj G no4 no8 hrz hdeg hL1 hch hL2 hL3
      hv₁₂ hv₁₃ hv₂₃ hL1eq h12
    omega
  by_cases h13 : G.Adj v₁ v₃
  · have hL1eq' : L1 = {v₁, v₃, v₂} := by
      rw [hL1eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := case_L1_three_adj G no4 no8 hrz hdeg hL1 hch hL2 hL3
      hv₁₃ hv₁₂ hv₂₃.symm hL1eq' h13
    omega
  by_cases h23 : G.Adj v₂ v₃
  · have hL1eq' : L1 = {v₂, v₃, v₁} := by
      rw [hL1eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := case_L1_three_adj G no4 no8 hrz hdeg hL1 hch hL2 hL3
      hv₂₃ hv₁₂.symm hv₁₃.symm hL1eq' h23
    omega
  have hch_ge2 : ∀ b ∈ L1, 2 ≤ (ch b).card := by
    intro b hb
    have h1 := bfs_ch_card_add G hrz hdeg hL1 hch hb
    have hfilt : L1.filter (G.Adj b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      rw [hL1eq] at hb hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb hx
      rcases hb with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl
      · exact G.loopless.irrefl _
      · exact h12
      · exact h13
      · exact fun h => h12 h.symm
      · exact G.loopless.irrefl _
      · exact h23
      · exact fun h => h13 h.symm
      · exact fun h => h23 h.symm
      · exact G.loopless.irrefl _
    rw [hfilt, Finset.card_empty] at h1
    omega
  have hL2_ge6 : 6 ≤ L2.card := by
    rw [hL2_sum]
    calc 6 = 2 * L1.card := by omega
      _ = ∑ _b ∈ L1, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ L1, (ch b).card := Finset.sum_le_sum hch_ge2
  omega
private lemma case_trifree_3_6
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {r z : V} {S₁ L1 L2 L3 : Finset V} {ch : V → Finset V}
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card)
    (hL1 : L1 = G.neighborFinset r ∩ insert z S₁)
    (hch : ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1)
    (hL2 : L2 = L1.biUnion ch)
    (hL3 : L3 = insert z S₁ \ (insert r L1 ∪ L2))
    {v₁ v₂ v₃ : V} (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hL1eq : L1 = {v₁, v₂, v₃})
    (hc1 : (ch v₁).card = 2) (hc3 : (ch v₃).card = 2)
    (hL3empty : L3 = ∅) (hz1 : z ∉ ch v₁) (hz2 : z ∉ ch v₂) :
    False := by
  have hv₁ : v₁ ∈ L1 := by rw [hL1eq]; simp
  have hv₂ : v₂ ∈ L1 := by rw [hL1eq]; simp
  have hv₃ : v₃ ∈ L1 := by rw [hL1eq]; simp
  have hL2_union : L2 = ch v₁ ∪ ch v₂ ∪ ch v₃ := by
    rw [hL2, hL1eq]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, exists_eq_or_imp, exists_eq_left]
    tauto
  have hno_in_ch : ∀ b u w, u ∈ ch b → w ∈ ch b → ¬ G.Adj u w := by
    intro b u w hu hw hadj
    rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at hu hw
    exact htri b u w hu.1.1 hadj hw.1.1.symm
  have hnb1 : ∀ a ∈ ch v₁, (∃ b ∈ ch v₂, G.Adj a b) ∧ (∃ c ∈ ch v₃, G.Adj a c) := by
    intro a ha
    have haz : a ≠ z := fun eq => hz1 (eq ▸ ha)
    have hd := bfs_L2_deg G no4 hdeg hL1 hch hL3 hv₁ ha haz
    rw [hL3empty, Finset.filter_empty, Finset.card_empty, add_zero] at hd
    have hsub : L2.filter (G.Adj a) ⊆ (ch v₂).filter (G.Adj a) ∪ (ch v₃).filter (G.Adj a) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hL2_union] at hx
      rcases Finset.mem_union.mp hx.1 with hx12 | hx3
      · rcases Finset.mem_union.mp hx12 with hx1 | hx2
        · exact (hno_in_ch v₁ a x ha hx1 hx.2).elim
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx2, hx.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx3, hx.2⟩)
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have ha_ne_v₂ : a ≠ v₂ := by
      have := ha; rw [hch, Finset.mem_sdiff] at this
      exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₂))
    have ha_ne_v₃ : a ≠ v₃ := by
      have := ha; rw [hch, Finset.mem_sdiff] at this
      exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₃))
    have hle2 := bfs_adj_ch_le_one G no4 hch ha_ne_v₂
    have hle3 := bfs_adj_ch_le_one G no4 hch ha_ne_v₃
    constructor
    · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((ch v₂).filter (G.Adj a)).card)
      rw [Finset.mem_filter] at hb
      exact ⟨b, hb.1, hb.2⟩
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((ch v₃).filter (G.Adj a)).card)
      rw [Finset.mem_filter] at hc
      exact ⟨c, hc.1, hc.2⟩
  have hnb2 : ∀ b ∈ ch v₂, ∃ c ∈ ch v₃, G.Adj b c := by
    intro b hb
    have hbz : b ≠ z := fun eq => hz2 (eq ▸ hb)
    have hd := bfs_L2_deg G no4 hdeg hL1 hch hL3 hv₂ hb hbz
    rw [hL3empty, Finset.filter_empty, Finset.card_empty, add_zero] at hd
    have hsub : L2.filter (G.Adj b) ⊆ (ch v₁).filter (G.Adj b) ∪ (ch v₃).filter (G.Adj b) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hL2_union] at hx
      rcases Finset.mem_union.mp hx.1 with hx12 | hx3
      · rcases Finset.mem_union.mp hx12 with hx1 | hx2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx1, hx.2⟩)
        · exact (hno_in_ch v₂ b x hb hx2 hx.2).elim
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx3, hx.2⟩)
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hb_ne_v₁ : b ≠ v₁ := by
      have := hb; rw [hch, Finset.mem_sdiff] at this
      exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₁))
    have hle1 := bfs_adj_ch_le_one G no4 hch hb_ne_v₁
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((ch v₃).filter (G.Adj b)).card)
    rw [Finset.mem_filter] at hc
    exact ⟨c, hc.1, hc.2⟩
  obtain ⟨a₁, a₂, ha12, hch1⟩ := Finset.card_eq_two.mp hc1
  have ha₁ : a₁ ∈ ch v₁ := by rw [hch1]; simp
  have ha₂ : a₂ ∈ ch v₁ := by rw [hch1]; simp
  obtain ⟨⟨b₁, hb₁, ha1b1⟩, ⟨c₂, hc₂, ha1c2⟩⟩ := hnb1 a₁ ha₁
  obtain ⟨c₁, hc₁, hb1c1⟩ := hnb2 b₁ hb₁
  have hc12 : c₁ ≠ c₂ := fun eq => htri a₁ b₁ c₁ ha1b1 hb1c1 (eq ▸ ha1c2).symm
  have hch3eq : ch v₃ = {c₁, c₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hc12, hc3]
  obtain ⟨⟨b₂, hb₂, ha2b2⟩, ⟨c', hc', ha2c'⟩⟩ := hnb1 a₂ ha₂
  have hv₁a₁ : G.Adj v₁ a₁ := by
    have := ha₁; rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  have hv₁a₂ : G.Adj v₁ a₂ := by
    have := ha₂; rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  have hb₁_ne_v₁ : b₁ ≠ v₁ := by
    have := hb₁; rw [hch, Finset.mem_sdiff] at this
    exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₁))
  have hc₂_ne_v₁ : c₂ ≠ v₁ := by
    have := hc₂; rw [hch, Finset.mem_sdiff] at this
    exact fun eq => this.2 (Finset.mem_insert_of_mem (eq ▸ hv₁))
  have hb12 : b₁ ≠ b₂ := fun eq =>
    ha12 (common_nb_eq no4 hb₁_ne_v₁.symm hv₁a₁ ha1b1.symm hv₁a₂ (eq ▸ ha2b2).symm)
  have hc'_eq : c' = c₁ := by
    rw [hch3eq, Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl
    · rfl
    · exact (ha12 (common_nb_eq no4 hc₂_ne_v₁.symm hv₁a₁ ha1c2.symm hv₁a₂ ha2c'.symm)).elim
  have ha2c1 : G.Adj a₂ c₁ := hc'_eq ▸ ha2c'
  have hrv₁ : G.Adj r v₁ := by
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hv₁; exact hv₁.1
  have hrv₂ : G.Adj r v₂ := by
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hv₂; exact hv₂.1
  have hv₂b₂ : G.Adj v₂ b₂ := by
    have := hb₂; rw [hch, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset] at this
    exact this.1.1
  have hL1_not_r : ∀ x ∈ L1, x ≠ r := fun x hx eq => by
    rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at hx
    exact G.loopless.irrefl r (eq ▸ hx.1)
  have hch_not_r : ∀ b w, w ∈ ch b → w ≠ r := fun b w hw eq => by
    rw [hch, Finset.mem_sdiff] at hw
    exact hw.2 (Finset.mem_insert.mpr (Or.inl eq))
  have hch_not_L1 : ∀ b w x, w ∈ ch b → x ∈ L1 → w ≠ x := fun b w x hw hx eq => by
    rw [hch, Finset.mem_sdiff] at hw
    exact hw.2 (Finset.mem_insert_of_mem (eq ▸ hx))
  have hdisj : ∀ {i j x y : V}, i ∈ L1 → j ∈ L1 → i ≠ j → x ∈ ch i → y ∈ ch j → x ≠ y :=
    fun hi hj hij hx hy eq =>
      Finset.disjoint_left.mp (bfs_ch_disj G no4 hL1 hch hi hj hij) hx (eq ▸ hy)
  have hnd : [v₁, a₁, b₁, c₁, a₂, b₂, v₂, r].Nodup :=
    nodup8
      (hch_not_L1 v₁ a₁ v₁ ha₁ hv₁).symm (hch_not_L1 v₂ b₁ v₁ hb₁ hv₁).symm
      (hch_not_L1 v₃ c₁ v₁ hc₁ hv₁).symm (hch_not_L1 v₁ a₂ v₁ ha₂ hv₁).symm
      (hch_not_L1 v₂ b₂ v₁ hb₂ hv₁).symm hv₁₂ (hL1_not_r v₁ hv₁)
      (hdisj hv₁ hv₂ hv₁₂ ha₁ hb₁) (hdisj hv₁ hv₃ hv₁₃ ha₁ hc₁) ha12
      (hdisj hv₁ hv₂ hv₁₂ ha₁ hb₂) (hch_not_L1 v₁ a₁ v₂ ha₁ hv₂) (hch_not_r v₁ a₁ ha₁)
      (hdisj hv₂ hv₃ hv₂₃ hb₁ hc₁) (hdisj hv₂ hv₁ hv₁₂.symm hb₁ ha₂) hb12
      (hch_not_L1 v₂ b₁ v₂ hb₁ hv₂) (hch_not_r v₂ b₁ hb₁)
      (hdisj hv₃ hv₁ hv₁₃.symm hc₁ ha₂) (hdisj hv₃ hv₂ hv₂₃.symm hc₁ hb₂)
      (hch_not_L1 v₃ c₁ v₂ hc₁ hv₂) (hch_not_r v₃ c₁ hc₁)
      (hdisj hv₁ hv₂ hv₁₂ ha₂ hb₂) (hch_not_L1 v₁ a₂ v₂ ha₂ hv₂) (hch_not_r v₁ a₂ ha₂)
      (hch_not_L1 v₂ b₂ v₂ hb₂ hv₂) (hch_not_r v₂ b₂ hb₂)
      (hL1_not_r v₂ hv₂)
  exact no8 (cycle8 hnd hrv₁ hv₁a₁ ha1b1 hb1c1 ha2c1.symm ha2b2 hv₂b₂.symm hrv₂.symm)
theorem side_card_trifree_ge_ten
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {z : V} {S₁ : Finset V} (hne : S₁.Nonempty) (hz : z ∉ S₁)
    (hdeg : ∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) :
    10 ≤ S₁.card := by
  obtain ⟨r, hr, hrz⟩ := exists_nonadj_z G no4 hne hz hdeg
  obtain ⟨L1, hL1⟩ : ∃ L1 : Finset V, L1 = G.neighborFinset r ∩ insert z S₁ := ⟨_, rfl⟩
  obtain ⟨ch, hch⟩ : ∃ ch : V → Finset V,
      ∀ b, ch b = (G.neighborFinset b ∩ insert z S₁) \ insert r L1 := ⟨_, fun _ => rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : Finset V, L2 = L1.biUnion ch := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L3 : Finset V, L3 = insert z S₁ \ (insert r L1 ∪ L2) := ⟨_, rfl⟩
  have hS1_eq : S₁.card = L1.card + L2.card + L3.card :=
    bfs_card_eq G hr hz hL1 hch hL2 hL3
  have hL1_ge3 : 3 ≤ L1.card := by rw [hL1]; exact hdeg r hr
  have hch_ge2 : ∀ b ∈ L1, 2 ≤ (ch b).card := by
    intro b hb
    have h1 := bfs_ch_card_add G hrz hdeg hL1 hch hb
    have hfilt : L1.filter (G.Adj b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hadj
      have hrb : G.Adj r b := by
        have := hb; rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at this; exact this.1
      have hrx : G.Adj r x := by
        have := hx; rw [hL1, Finset.mem_inter, G.mem_neighborFinset] at this; exact this.1
      exact htri r b x hrb hadj hrx.symm
    rw [hfilt, Finset.card_empty] at h1
    omega
  have hL2_sum : L2.card = ∑ b ∈ L1, (ch b).card := by
    rw [hL2]
    exact Finset.card_biUnion (fun a ha b hb hne => bfs_ch_disj G no4 hL1 hch ha hb hne)
  have hL2_ge : 2 * L1.card ≤ L2.card := by
    rw [hL2_sum]
    calc 2 * L1.card = ∑ _b ∈ L1, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ L1, (ch b).card := Finset.sum_le_sum hch_ge2
  by_cases h4 : 4 ≤ L1.card
  · omega
  have h3 : L1.card = 3 := by omega
  by_cases h7 : 7 ≤ L2.card
  · omega
  obtain ⟨v₁, v₂, v₃, hv₁₂, hv₁₃, hv₂₃, hL1eq⟩ := Finset.card_eq_three.mp h3
  have hv₁ : v₁ ∈ L1 := by rw [hL1eq]; simp
  have hv₂ : v₂ ∈ L1 := by rw [hL1eq]; simp
  have hv₃ : v₃ ∈ L1 := by rw [hL1eq]; simp
  have hL2card : L2.card = (ch v₁).card + (ch v₂).card + (ch v₃).card := by
    rw [hL2_sum, hL1eq]
    have hv₁_not : v₁ ∉ ({v₂, v₃} : Finset V) := by simp [hv₁₂, hv₁₃]
    have hv₂_not : v₂ ∉ ({v₃} : Finset V) := by simp [hv₂₃]
    rw [Finset.sum_insert hv₁_not, Finset.sum_insert hv₂_not, Finset.sum_singleton]
    omega
  have hc1_ge := hch_ge2 v₁ hv₁
  have hc2_ge := hch_ge2 v₂ hv₂
  have hc3_ge := hch_ge2 v₃ hv₃
  have hc1 : (ch v₁).card = 2 := by omega
  have hc2 : (ch v₂).card = 2 := by omega
  have hc3 : (ch v₃).card = 2 := by omega
  by_cases hL3pos : 1 ≤ L3.card
  · omega
  exfalso
  have hL3empty : L3 = ∅ := Finset.card_eq_zero.mp (by omega)
  have hdisj12 := bfs_ch_disj G no4 hL1 hch hv₁ hv₂ hv₁₂
  have hdisj13 := bfs_ch_disj G no4 hL1 hch hv₁ hv₃ hv₁₃
  have hdisj23 := bfs_ch_disj G no4 hL1 hch hv₂ hv₃ hv₂₃
  by_cases hz1 : z ∈ ch v₁
  · have hz2 : z ∉ ch v₂ := fun h => Finset.disjoint_left.mp hdisj12 hz1 h
    have hz3 : z ∉ ch v₃ := fun h => Finset.disjoint_left.mp hdisj13 hz1 h
    have hL1eq' : L1 = {v₂, v₃, v₁} := by
      rw [hL1eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact case_trifree_3_6 G htri no4 no8 hdeg hL1 hch hL2 hL3
      hv₂₃ hv₁₂.symm hv₁₃.symm hL1eq' hc2 hc1 hL3empty hz2 hz3
  · by_cases hz2 : z ∈ ch v₂
    · have hz3 : z ∉ ch v₃ := fun h => Finset.disjoint_left.mp hdisj23 hz2 h
      have hL1eq' : L1 = {v₁, v₃, v₂} := by
        rw [hL1eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact case_trifree_3_6 G htri no4 no8 hdeg hL1 hch hL2 hL3
        hv₁₃ hv₁₂ hv₂₃.symm hL1eq' hc1 hc2 hL3empty hz1 hz3
    · exact case_trifree_3_6 G htri no4 no8 hdeg hL1 hch hL2 hL3
        hv₁₂ hv₁₃ hv₂₃ hL1eq hc1 hc3 hL3empty hz1 hz2
end W2CutBlockOrder

namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H2_R1

open SimpleGraph Finset

private lemma nonempty_of_minDegree_ge3 {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree) : Nonempty V := by
  by_contra h
  have : IsEmpty V := not_nonempty_iff.mp h
  have : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
  omega

private lemma connected_of_two_conn_min3 {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hcut : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) : G.Connected := by
  classical
  refine SimpleGraph.Connected.mk ?_
  intro u v
  by_contra hnr
  let S : Set V := {w | G.Reachable u w}
  have huS : u ∈ S := Reachable.refl u
  have hvS : v ∉ S := hnr
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree]; have := hmin u; omega : 0 < (G.neighborFinset u).card)
  have hux : G.Adj u x := (G.mem_neighborFinset _ _).1 hx
  obtain ⟨z, hzS, _, y, hyS, hzy⟩ := hcut u S huS ⟨x, hux.reachable, hux.ne.symm⟩ ⟨v, hvS⟩
  exact hyS (hzS.trans hzy.reachable)

private lemma bridgeless_of_two_conn_min3 {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hcut : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    {a b : V} (hab : G.Adj a b) : ¬ G.IsBridge s(a, b) := by
  classical
  intro hbr
  let Q := G.deleteEdges {s(a, b)}
  let S : Set V := {w | Q.Reachable a w}
  have haS : a ∈ S := Reachable.refl a
  have hbS : b ∉ S := isBridge_iff.mp hbr
  have hbNa : b ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).2 hab
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by rw [card_erase_of_mem hbNa, card_neighborFinset_eq_degree]; have := hmin a; omega :
      0 < ((G.neighborFinset a).erase b).card)
  have hxb : x ≠ b := (mem_erase.mp hx).1
  have hax : G.Adj a x := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hx)
  have hQax : Q.Adj a x := deleteEdges_adj.mpr ⟨hax, by
    intro hmem
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hxb h2
    · exact hab.ne h1⟩
  obtain ⟨z, hzS, hza, y, hyS, hzy⟩ := hcut a S haS ⟨x, hQax.reachable, hax.ne.symm⟩ ⟨b, hbS⟩
  have hQzy : Q.Adj z y := deleteEdges_adj.mpr ⟨hzy, by
    intro hmem
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hza h1
    · exact hbS (h1 ▸ hzS)⟩
  exact hyS (hzS.trans hQzy.reachable)

private lemma walk_color_parity {V : Type} {G : SimpleGraph V}
    {c : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    {u v : V} (w : G.Walk u v) :
    c v = if w.length % 2 = 0 then c u else 1 - c u := by
  induction w with
  | nil => simp
  | @cons a b d hab p ih =>
    have hne := hc hab
    rw [Walk.length_cons]
    by_cases hpar : p.length % 2 = 0
    · rw [if_pos hpar] at ih
      rw [if_neg (by omega : (p.length + 1) % 2 ≠ 0), ih]
      exact (by decide : ∀ x y : Fin 2, x ≠ y → y = 1 - x) _ _ hne
    · rw [if_neg hpar] at ih
      rw [if_pos (by omega : (p.length + 1) % 2 = 0), ih]
      exact (by decide : ∀ x y : Fin 2, x ≠ y → 1 - y = x) _ _ hne

private lemma even_length_of_bip_closed {V : Type} {G : SimpleGraph V}
    {c : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    {v : V} (w : G.Walk v v) : Even w.length := by
  have h := walk_color_parity hc w
  by_contra hodd
  rw [Nat.even_iff] at hodd
  rw [if_neg hodd] at h
  exact (by decide : ∀ x : Fin 2, x ≠ 1 - x) (c v) h

private lemma trifree_of_bip {V : Type} {G : SimpleGraph V}
    {c : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) :
    ∀ a b d : V, G.Adj a b → G.Adj b d → ¬ G.Adj d a := by
  intro a b d hab hbd hda
  have h1 := hc hab
  have h2 := hc hbd
  have h3 := hc hda
  exact (by decide : ∀ x y z : Fin 2, x ≠ y → y ≠ z → z ≠ x → False) (c a) (c b) (c d) h1 h2 h3

private lemma no_c5_of_bip {V : Type} {G : SimpleGraph V}
    {c : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) :
    ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5 := by
  rintro ⟨v, w, _, hlen⟩
  have hev := even_length_of_bip_closed hc w
  rw [hlen] at hev
  exact absurd hev (by decide)

private lemma even_of_bipartite_hole {V : Type} {G : SimpleGraph V}
    {c : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    {m : ℕ} (hm : 3 ≤ m) {f : Fin m → V}
    (hadj : ∀ i j : Fin m, G.Adj (f i) (f j) ↔
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) : Even m := by
  have hstep : ∀ j (hj : j < m), c (f ⟨j, hj⟩) =
      if j % 2 = 0 then c (f ⟨0, by omega⟩) else 1 - c (f ⟨0, by omega⟩) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      have had : G.Adj (f ⟨k, hk'⟩) (f ⟨k + 1, hk⟩) :=
        (hadj ⟨k, hk'⟩ ⟨k + 1, hk⟩).mpr (Or.inl (Nat.mod_eq_of_lt hk))
      have hne := hc had
      have hprev := ih hk'
      by_cases hpar : k % 2 = 0
      · rw [if_neg (by omega : (k + 1) % 2 ≠ 0)]; rw [if_pos hpar] at hprev; rw [hprev] at hne
        exact (by decide : ∀ a b : Fin 2, a ≠ b → b = 1 - a) _ _ hne
      · rw [if_pos (by omega : (k + 1) % 2 = 0)]; rw [if_neg hpar] at hprev; rw [hprev] at hne
        exact (by decide : ∀ a b : Fin 2, 1 - a ≠ b → b = a) _ _ hne
  have hclose : G.Adj (f ⟨m - 1, by omega⟩) (f ⟨0, by omega⟩) := by
    rw [hadj]; left
    change (m - 1 + 1) % m = 0
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  have hne := hc hclose
  have hlast := hstep (m - 1) (by omega)
  by_contra hodd
  rw [Nat.even_iff] at hodd
  rw [if_pos (by omega : (m - 1) % 2 = 0)] at hlast
  exact hne hlast

private lemma c5_of_hole_five {V : Type} {G : SimpleGraph V}
    {f : Fin 5 → V} (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔
      (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5 := by
  have e01 : G.Adj (f 0) (f 1) := (hadj 0 1).mpr (Or.inl rfl)
  have e12 : G.Adj (f 1) (f 2) := (hadj 1 2).mpr (Or.inl rfl)
  have e23 : G.Adj (f 2) (f 3) := (hadj 2 3).mpr (Or.inl rfl)
  have e34 : G.Adj (f 3) (f 4) := (hadj 3 4).mpr (Or.inl rfl)
  have e40 : G.Adj (f 4) (f 0) := (hadj 4 0).mpr (Or.inl rfl)
  refine ⟨f 0, .cons e01 (.cons e12 (.cons e23 (.cons e34 (.cons e40 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨Walk.IsPath.mk' ?_, by show 3 ≤ 5; omega⟩
  show [f 1, f 2, f 3, f 4, f 0].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  refine ⟨⟨fun h => absurd (hinj h) (by decide), fun h => absurd (hinj h) (by decide),
      fun h => absurd (hinj h) (by decide), fun h => absurd (hinj h) (by decide)⟩,
    ⟨fun h => absurd (hinj h) (by decide), fun h => absurd (hinj h) (by decide),
      fun h => absurd (hinj h) (by decide)⟩,
    ⟨fun h => absurd (hinj h) (by decide), fun h => absurd (hinj h) (by decide)⟩,
    fun h => absurd (hinj h) (by decide)⟩

private lemma card_univ_of_cut_partition {V : Type} [Fintype V] [DecidableEq V]
    {z : V} {S₁ S₂ : Finset V} (hz1 : z ∉ S₁) (hz2 : z ∉ S₂)
    (hdisj : Disjoint S₁ S₂) (huniv : insert z (S₁ ∪ S₂) = Finset.univ) :
    Fintype.card V = 1 + S₁.card + S₂.card := by
  have hz12 : z ∉ S₁ ∪ S₂ := fun h => by
    rcases mem_union.mp h with h1 | h2
    · exact hz1 h1
    · exact hz2 h2
  have h := congrArg Finset.card huniv
  rw [card_insert_of_notMem hz12, card_union_of_disjoint hdisj, card_univ] at h
  omega

private lemma induced_p5_fin {V : Type} {G : SimpleGraph V}
    (hp5 : ∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) :
    ∃ p : Fin 5 → V, Function.Injective p ∧
      ∀ i j, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  obtain ⟨v0, v1, v2, v3, v4, hnd, e01, e12, e23, e34, n02, n03, n04, n13, n14, n24⟩ := hp5
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false] at hnd
  rcases hnd with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  let p : Fin 5 → V := fun i => match i.val with
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | _ => v4
  refine ⟨p, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp [p] <;>
      first
      | exact ⟨fun h => absurd h (G.loopless.irrefl _), fun h => by omega⟩
      | exact ⟨fun _ => by omega, fun _ => e01⟩
      | exact ⟨fun _ => by omega, fun _ => e01.symm⟩
      | exact ⟨fun _ => by omega, fun _ => e12⟩
      | exact ⟨fun _ => by omega, fun _ => e12.symm⟩
      | exact ⟨fun _ => by omega, fun _ => e23⟩
      | exact ⟨fun _ => by omega, fun _ => e23.symm⟩
      | exact ⟨fun _ => by omega, fun _ => e34⟩
      | exact ⟨fun _ => by omega, fun _ => e34.symm⟩
      | exact ⟨fun h => absurd h n02, fun h => by omega⟩
      | exact ⟨fun h => absurd h.symm n02, fun h => by omega⟩
      | exact ⟨fun h => absurd h n03, fun h => by omega⟩
      | exact ⟨fun h => absurd h.symm n03, fun h => by omega⟩
      | exact ⟨fun h => absurd h n04, fun h => by omega⟩
      | exact ⟨fun h => absurd h.symm n04, fun h => by omega⟩
      | exact ⟨fun h => absurd h n13, fun h => by omega⟩
      | exact ⟨fun h => absurd h.symm n13, fun h => by omega⟩
      | exact ⟨fun h => absurd h n14, fun h => by omega⟩
      | exact ⟨fun h => absurd h.symm n14, fun h => by omega⟩
      | exact ⟨fun h => absurd h n24, fun h => by omega⟩
      | exact ⟨fun h => absurd h.symm n24, fun h => by omega⟩

/-- Branch 1: Bipartite 2-connected `δ ≥ 3` heavy-edge `C₄, C₈, C₁₆`-free graphs. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
  G.Connected → 3 ≤ G.minDegree →
  (∀ z (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) → ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
  (∀ (T : Finset V) r, (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) → ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2) →
  (∀ a b, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
    ∃ z, ∃ S : Set V, z ∈ S ∧ ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
      ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) →
  (∃ c : V → Fin 2, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) →
  (∀ l ∈ ({4, 8, 16} : Finset ℕ), ¬ ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = l) →
  (let H := univ.filter fun x => 4 ≤ G.degree x; let L := univ.filter fun x => G.degree x = 3
    2 ≤ H.card ∧ ∑ x ∈ H, (H.filter (G.Adj x)).card ≤ 4 * H.card - 6 ∧
    6 ≤ ∑ x ∈ H, (L.filter (G.Adj x)).card ∧ 2 ≤ L.card) →
  (∃ (a b z : V) (S₁ S₂ : Finset V),
    G.Adj a b ∧ 4 ≤ G.degree a ∧ 4 ≤ G.degree b ∧ a ∈ S₁ ∧ b ∈ S₂ ∧ z ∉ S₁ ∧ z ∉ S₂ ∧
    Disjoint S₁ S₂ ∧ insert z (S₁ ∪ S₂) = univ ∧
    (∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = a ∧ y = b) ∧
    (∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) ∧
    (∀ y ∈ S₂, 3 ≤ (G.neighborFinset y ∩ insert z S₂).card) ∧
    (∃ u₁ ∈ S₁, u₁ ≠ a ∧ G.Adj z u₁) ∧ (∃ u₂ ∈ S₂, u₂ ≠ b ∧ G.Adj z u₂) ∧
    (∃ l₁ ∈ S₁, G.degree l₁ = 3) ∧ (∃ l₂ ∈ S₂, G.degree l₂ = 3) ∧
    (∃ u₁ ∈ S₁, ∃ u₂ ∈ S₂, ∀ p : G.Walk u₁ u₂, 4 ≤ p.length) ∧
    13 ≤ S₁.card ∧ 13 ≤ S₂.card ∧ 27 ≤ Fintype.card V ∧
    ((¬ ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 6) → 19 ≤ S₁.card ∧ 19 ≤ S₂.card ∧ 39 ≤ Fintype.card V)) →
  (∃ m, ∃ f : Fin m → V, 6 ≤ m ∧ Even m ∧ Function.Injective f ∧
    ∀ i j, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
  (∃ p : Fin 5 → V, Function.Injective p ∧ ∀ i j, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
  ∃ k v, ∃ c : G.Walk v v, 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Branch 2: Non-bipartite girth `≥ 6` 2-connected `δ ≥ 3` heavy-edge `C₄, C₈, C₁₆`-free graphs. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
  G.Connected → 3 ≤ G.minDegree →
  (∀ z (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) → ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
  (∀ (T : Finset V) r, (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) → ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2) →
  (∀ a b, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
    ∃ z, ∃ S : Set V, z ∈ S ∧ ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
      ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) →
  (¬ ∃ c : V → Fin 2, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) →
  (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
  (∀ l ∈ ({4, 5, 8, 16} : Finset ℕ), ¬ ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = l) →
  (let H := univ.filter fun x => 4 ≤ G.degree x; let L := univ.filter fun x => G.degree x = 3
    2 ≤ H.card ∧ ∑ x ∈ H, (H.filter (G.Adj x)).card ≤ 4 * H.card - 6 ∧
    6 ≤ ∑ x ∈ H, (L.filter (G.Adj x)).card ∧ 2 ≤ L.card) →
  (∃ (a b z : V) (S₁ S₂ : Finset V),
    G.Adj a b ∧ 4 ≤ G.degree a ∧ 4 ≤ G.degree b ∧ a ∈ S₁ ∧ b ∈ S₂ ∧ z ∉ S₁ ∧ z ∉ S₂ ∧
    Disjoint S₁ S₂ ∧ insert z (S₁ ∪ S₂) = univ ∧
    (∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = a ∧ y = b) ∧
    (∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) ∧
    (∀ y ∈ S₂, 3 ≤ (G.neighborFinset y ∩ insert z S₂).card) ∧
    (∃ u₁ ∈ S₁, u₁ ≠ a ∧ G.Adj z u₁) ∧ (∃ u₂ ∈ S₂, u₂ ≠ b ∧ G.Adj z u₂) ∧
    (∃ l₁ ∈ S₁, G.degree l₁ = 3) ∧ (∃ l₂ ∈ S₂, G.degree l₂ = 3) ∧
    (∃ u₁ ∈ S₁, ∃ u₂ ∈ S₂, ∀ p : G.Walk u₁ u₂, 4 ≤ p.length) ∧
    13 ≤ S₁.card ∧ 13 ≤ S₂.card ∧ 27 ≤ Fintype.card V ∧
    ((¬ ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 6) → 19 ≤ S₁.card ∧ 19 ≤ S₂.card ∧ 39 ≤ Fintype.card V)) →
  (∃ m, ∃ f : Fin m → V, 6 ≤ m ∧ Function.Injective f ∧
    ∀ i j, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
  (∃ p : Fin 5 → V, Function.Injective p ∧ ∀ i j, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
  ∃ k v, ∃ c : G.Walk v v, 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Branch 3: Non-bipartite girth `5` (`C₅`-containing) 2-connected `δ ≥ 3` heavy-edge `C₄, C₈, C₁₆`-free graphs. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
  G.Connected → 3 ≤ G.minDegree →
  (∀ z (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) → ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
  (∀ (T : Finset V) r, (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) → ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2) →
  (∀ a b, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
    ∃ z, ∃ S : Set V, z ∈ S ∧ ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
      ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) →
  (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
  (∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 5) →
  (∀ l ∈ ({4, 8, 16} : Finset ℕ), ¬ ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = l) →
  (let H := univ.filter fun x => 4 ≤ G.degree x; let L := univ.filter fun x => G.degree x = 3
    2 ≤ H.card ∧ ∑ x ∈ H, (H.filter (G.Adj x)).card ≤ 4 * H.card - 6 ∧
    6 ≤ ∑ x ∈ H, (L.filter (G.Adj x)).card ∧ 2 ≤ L.card) →
  (∃ (a b z : V) (S₁ S₂ : Finset V),
    G.Adj a b ∧ 4 ≤ G.degree a ∧ 4 ≤ G.degree b ∧ a ∈ S₁ ∧ b ∈ S₂ ∧ z ∉ S₁ ∧ z ∉ S₂ ∧
    Disjoint S₁ S₂ ∧ insert z (S₁ ∪ S₂) = univ ∧
    (∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = a ∧ y = b) ∧
    (∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) ∧
    (∀ y ∈ S₂, 3 ≤ (G.neighborFinset y ∩ insert z S₂).card) ∧
    (∃ u₁ ∈ S₁, u₁ ≠ a ∧ G.Adj z u₁) ∧ (∃ u₂ ∈ S₂, u₂ ≠ b ∧ G.Adj z u₂) ∧
    (∃ l₁ ∈ S₁, G.degree l₁ = 3) ∧ (∃ l₂ ∈ S₂, G.degree l₂ = 3) ∧
    (∃ u₁ ∈ S₁, ∃ u₂ ∈ S₂, ∀ p : G.Walk u₁ u₂, 4 ≤ p.length) ∧
    10 ≤ S₁.card ∧ 10 ≤ S₂.card ∧ 21 ≤ Fintype.card V) →
  (∃ m, ∃ f : Fin m → V, 5 ≤ m ∧ Function.Injective f ∧
    ∀ i j, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
  (∃ p : Fin 5 → V, Function.Injective p ∧ ∀ i j, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
  ∃ k v, ∃ c : G.Walk v v, 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Branch 4: Triangle-containing 2-connected `δ ≥ 3` heavy-edge `C₄, C₈, C₁₆`-free graphs. -/
def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
  G.Connected → 3 ≤ G.minDegree →
  (∀ z (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) → ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
  (∀ (T : Finset V) r, (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) → ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2) →
  (∀ a b, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
    ∃ z, ∃ S : Set V, z ∈ S ∧ ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
      ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) →
  (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
  (∀ l ∈ ({4, 8, 16} : Finset ℕ), ¬ ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = l) →
  (let H := univ.filter fun x => 4 ≤ G.degree x; let L := univ.filter fun x => G.degree x = 3
    2 ≤ H.card ∧ ∑ x ∈ H, (H.filter (G.Adj x)).card ≤ 4 * H.card - 6 ∧
    6 ≤ ∑ x ∈ H, (L.filter (G.Adj x)).card ∧ 2 ≤ L.card) →
  (∃ (a b z : V) (S₁ S₂ : Finset V),
    G.Adj a b ∧ 4 ≤ G.degree a ∧ 4 ≤ G.degree b ∧ a ∈ S₁ ∧ b ∈ S₂ ∧ z ∉ S₁ ∧ z ∉ S₂ ∧
    Disjoint S₁ S₂ ∧ insert z (S₁ ∪ S₂) = univ ∧
    (∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = a ∧ y = b) ∧
    (∀ x ∈ S₁, 3 ≤ (G.neighborFinset x ∩ insert z S₁).card) ∧
    (∀ y ∈ S₂, 3 ≤ (G.neighborFinset y ∩ insert z S₂).card) ∧
    (∃ u₁ ∈ S₁, u₁ ≠ a ∧ G.Adj z u₁) ∧ (∃ u₂ ∈ S₂, u₂ ≠ b ∧ G.Adj z u₂) ∧
    (∃ l₁ ∈ S₁, G.degree l₁ = 3) ∧ (∃ l₂ ∈ S₂, G.degree l₂ = 3) ∧
    (∃ u₁ ∈ S₁, ∃ u₂ ∈ S₂, ∀ p : G.Walk u₁ u₂, 4 ≤ p.length) ∧
    9 ≤ S₁.card ∧ 9 ≤ S₂.card ∧ 19 ≤ Fintype.card V) →
  (∃ m, ∃ f : Fin m → V, 5 ≤ m ∧ Function.Injective f ∧
    ∀ i j, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
  (∃ p : Fin 5 → V, Function.Injective p ∧ ∀ i j, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
  ∃ k v, ∃ c : G.Walk v v, 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R1.H2 := by
  intro h1 h2 h3 h4 V G _ _ hmin hcut hex hpeel hsep
  classical
  have : Nonempty V := nonempty_of_minDegree_ge3 hmin
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
  have hconn : G.Connected := connected_of_two_conn_min3 hdeg3 hcut
  by_cases hc4 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4
  · obtain ⟨v, w, hcyc, hlen⟩ := hc4; exact ⟨2, v, w, le_rfl, hcyc, by simpa using hlen⟩
  by_cases hc8 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8
  · obtain ⟨v, w, hcyc, hlen⟩ := hc8; exact ⟨3, v, w, by decide, hcyc, by simpa using hlen⟩
  by_cases hc16 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 16
  · obtain ⟨v, w, hcyc, hlen⟩ := hc16; exact ⟨4, v, w, by decide, hcyc, by simpa using hlen⟩
  have hno4816 : ∀ l ∈ ({4, 8, 16} : Finset ℕ),
      ¬ ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = l := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact hc4
    · exact hc8
    · exact hc16
  have hhole5 := W2HoleP5.exists_hole_ge_five (G := G) hdeg3 hc4
  have hp5 : ∃ p : Fin 5 → V, Function.Injective p ∧
      ∀ i j, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    apply induced_p5_fin
    by_contra hno
    exact hc4 (W2HoleP5.c4_of_p5_free (G := G) hdeg3 hno)
  have hpeel_bnd := W2CutBlockCore.deg3_ge_two_of_peeling G hdeg3 hex hpeel
  obtain ⟨a0, b0, hab0, ha0, hb0⟩ := hex
  obtain ⟨a, b, z, S₁, S₂, hab, ha4, hb4, haS1, hbS2, hz1, hz2, hdisj, huniv, hcross,
      hdeg1, hdeg2, hu1z, hu2z, hl1, hl2⟩ :=
    W2CutBlockCore.cut_side_partition G hdeg3 hcut hpeel hab0 ha0 hb0 (hsep a0 b0 hab0 ha0 hb0)
  have hdiam4 := W2CutBlockCore.diam_ge_four_of_cut_sides G hc4 hc8 haS1 hbS2 hz1 hz2
    hdisj huniv hcross hdeg1 hdeg2
  have hcardV := card_univ_of_cut_partition hz1 hz2 hdisj huniv
  have hne1 : S₁.Nonempty := ⟨a, haS1⟩
  have hne2 : S₂.Nonempty := ⟨b, hbS2⟩
  by_cases hbip : ∃ c : V → Fin 2, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v
  · obtain ⟨c, hc⟩ := hbip
    have htri := trifree_of_bip hc
    have no5 := no_c5_of_bip hc
    have hS1_13 := W2CutBlockCore.side_card_girth6_ge_thirteen G htri hc4 no5 hne1 hz1 hdeg1
    have hS2_13 := W2CutBlockCore.side_card_girth6_ge_thirteen G htri hc4 no5 hne2 hz2 hdeg2
    have hg7 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
        19 ≤ S₁.card ∧ 19 ≤ S₂.card ∧ 39 ≤ Fintype.card V := fun no6 => by
      have s1 := W2CutBlockCore.side_card_girth7_ge_nineteen G htri hc4 no5 no6 hne1 hz1 hdeg1
      have s2 := W2CutBlockCore.side_card_girth7_ge_nineteen G htri hc4 no5 no6 hne2 hz2 hdeg2
      exact ⟨s1, s2, by omega⟩
    have hhole_even : ∃ (m : ℕ) (f : Fin m → V), 6 ≤ m ∧ Even m ∧ Function.Injective f ∧
        ∀ i j : Fin m, G.Adj (f i) (f j) ↔
          (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
      obtain ⟨m, f, hm5, hinj, hadj⟩ := hhole5
      have hev := even_of_bipartite_hole hc (by omega) hadj
      have hne5 : m ≠ 5 := by rintro rfl; exact absurd hev (by decide)
      exact ⟨m, f, by omega, hev, hinj, hadj⟩
    obtain ⟨k, v, w, hk5, hcyc, hlen⟩ :=
      h1 V G hconn hmin hcut hpeel hsep ⟨c, hc⟩ hno4816 hpeel_bnd
        ⟨a, b, z, S₁, S₂, hab, ha4, hb4, haS1, hbS2, hz1, hz2, hdisj, huniv, hcross,
          hdeg1, hdeg2, hu1z, hu2z, hl1, hl2, hdiam4, hS1_13, hS2_13, by omega, hg7⟩
        hhole_even hp5
    exact ⟨k, v, w, by omega, hcyc, hlen⟩
  · by_cases htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a
    · by_cases hc5 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5
      · have hS1_10 := W2CutBlockOrder.side_card_trifree_ge_ten G htri hc4 hc8 hne1 hz1 hdeg1
        have hS2_10 := W2CutBlockOrder.side_card_trifree_ge_ten G htri hc4 hc8 hne2 hz2 hdeg2
        obtain ⟨k, v, w, hk5, hcyc, hlen⟩ :=
          h3 V G hconn hmin hcut hpeel hsep htri hc5 hno4816 hpeel_bnd
            ⟨a, b, z, S₁, S₂, hab, ha4, hb4, haS1, hbS2, hz1, hz2, hdisj, huniv, hcross,
              hdeg1, hdeg2, hu1z, hu2z, hl1, hl2, hdiam4, hS1_10, hS2_10, by omega⟩
            hhole5 hp5
        exact ⟨k, v, w, by omega, hcyc, hlen⟩
      · have hno45816 : ∀ l ∈ ({4, 5, 8, 16} : Finset ℕ),
            ¬ ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = l := by
          intro l hl
          simp only [mem_insert, mem_singleton] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact hc4
          · exact hc5
          · exact hc8
          · exact hc16
        have hS1_13 := W2CutBlockCore.side_card_girth6_ge_thirteen G htri hc4 hc5 hne1 hz1 hdeg1
        have hS2_13 := W2CutBlockCore.side_card_girth6_ge_thirteen G htri hc4 hc5 hne2 hz2 hdeg2
        have hg7 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
            19 ≤ S₁.card ∧ 19 ≤ S₂.card ∧ 39 ≤ Fintype.card V := fun no6 => by
          have s1 := W2CutBlockCore.side_card_girth7_ge_nineteen G htri hc4 hc5 no6 hne1 hz1 hdeg1
          have s2 := W2CutBlockCore.side_card_girth7_ge_nineteen G htri hc4 hc5 no6 hne2 hz2 hdeg2
          exact ⟨s1, s2, by omega⟩
        have hhole6 : ∃ (m : ℕ) (f : Fin m → V), 6 ≤ m ∧ Function.Injective f ∧
            ∀ i j : Fin m, G.Adj (f i) (f j) ↔
              (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
          obtain ⟨m, f, hm5, hinj, hadj⟩ := hhole5
          have hne5 : m ≠ 5 := by
            rintro rfl
            exact hc5 (c5_of_hole_five hinj hadj)
          exact ⟨m, f, by omega, hinj, hadj⟩
        obtain ⟨k, v, w, hk5, hcyc, hlen⟩ :=
          h2 V G hconn hmin hcut hpeel hsep hbip htri hno45816 hpeel_bnd
            ⟨a, b, z, S₁, S₂, hab, ha4, hb4, haS1, hbS2, hz1, hz2, hdisj, huniv, hcross,
              hdeg1, hdeg2, hu1z, hu2z, hl1, hl2, hdiam4, hS1_13, hS2_13, by omega, hg7⟩
            hhole6 hp5
        exact ⟨k, v, w, by omega, hcyc, hlen⟩
    · have htri_ex : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
        push Not at htri
        exact htri
      have hS1_9 := W2CutBlockOrder.side_card_ge_nine G hc4 hc8 hne1 hz1 hdeg1
      have hS2_9 := W2CutBlockOrder.side_card_ge_nine G hc4 hc8 hne2 hz2 hdeg2
      obtain ⟨k, v, w, hk5, hcyc, hlen⟩ :=
        h4 V G hconn hmin hcut hpeel hsep htri_ex hno4816 hpeel_bnd
          ⟨a, b, z, S₁, S₂, hab, ha4, hb4, haS1, hbS2, hz1, hz2, hdisj, huniv, hcross,
            hdeg1, hdeg2, hu1z, hu2z, hl1, hl2, hdiam4, hS1_9, hS2_9, by omega⟩
          hhole5 hp5
      exact ⟨k, v, w, by omega, hcyc, hlen⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H2_R1
