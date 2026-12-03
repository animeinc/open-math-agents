import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1
import Mathlib

/-!
# 4-way reduction of 2-connected `δ ≥ 3`, independent `V_{≥ 4}` Erdős–Gyárfás graphs

Reduction `Erdos64.erdos_64.R3.H1.R1.H1.R2`: lifts target to `k ≥ 5` (`¬ C₄, C₈, C₁₆`),
adds induced hole `≥ 5` (`≥ 6` even in bipartite) and induced `P₅`, and establishes sharp
order/diameter bounds across cubic (`H1`), bipartite non-cubic (`H2`), non-bipartite
triangle-free non-cubic (`H3`), and triangle-containing non-cubic (`H4`).
Credit: @animeinc
-/

namespace W2HoleP5
open SimpleGraph Finset
open List (nodup_cons not_mem_nil nodup_nil)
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
    simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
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
        refine nodup_cons.mpr ⟨?_, ?_⟩
        · simp only [List.mem_append, List.mem_cons, not_or]
          exact ⟨hx_LA, hxy, hx_LB⟩
        · rw [List.nodup_append]
          refine ⟨hLA_nd, nodup_cons.mpr ⟨hy_LB, hLB_nd⟩, ?_⟩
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
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
    obtain ⟨b, hb⟩ := card_pos.mp
      (by rw [card_erase_of_mem ha]; omega : 0 < ((G.neighborFinset u).erase a).card)
    obtain ⟨c, hc⟩ := card_pos.mp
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
    simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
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
      apply card_pos.mp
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
      simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨hw_ne1, hw_ne2, hw_ne3, hw_ne4⟩,
        ⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩,
        ⟨hinj.ne (by decide), hinj.ne (by decide)⟩, hinj.ne (by decide)⟩
    · by_cases ew4 : G.Adj w (f 4)
      · refine ⟨w, f 4, f 3, f 2, f 1, ?_, ew4, e34.symm, e23.symm, e12.symm,
          nw3, nw2, ew1, fun e => n24 e.symm, fun e => n14 e.symm, fun e => n13 e.symm⟩
        simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨hw_ne4, hw_ne3, hw_ne2, hw_ne1⟩,
          ⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩,
          ⟨hinj.ne (by decide), hinj.ne (by decide)⟩, hinj.ne (by decide)⟩
      · refine ⟨w, f 0, f 1, f 2, f 3, ?_, ef0w.symm, e01, e12, e23,
          ew1, nw2, nw3, n02, n03, n13⟩
        simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨hw_ne0, hw_ne1, hw_ne2, hw_ne3⟩,
          ⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩,
          ⟨hinj.ne (by decide), hinj.ne (by decide)⟩, hinj.ne (by decide)⟩
end W2HoleP5

namespace W2BipIndepC8
open SimpleGraph Finset
open List (nodup_cons not_mem_nil nodup_nil)
section Helpers
variable {V : Type*} {G : SimpleGraph V}
private lemma cycle4 {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · apply Walk.IsPath.mk'
    change [b, c, d, a].Nodup
    simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
      not_or, and_true, or_false]
    repeat' apply And.intro
    all_goals grind
  · simp
private lemma cycle8 {a b c d e f g h : V}
    (hnd : [b, c, d, e, f, g, h, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e)
    (e5 : G.Adj e f) (e6 : G.Adj f g) (e7 : G.Adj g h) (e8 : G.Adj h a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4
    (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma nodup_bipart8 {s : V → Fin 2} {x1 x2 x3 x4 y1 y2 y3 y4 : V}
    (hx2 : s x2 = s x1) (hx3 : s x3 = s x1) (hx4 : s x4 = s x1)
    (hy1 : s y1 ≠ s x1) (hy2 : s y2 ≠ s x1) (hy3 : s y3 ≠ s x1) (hy4 : s y4 ≠ s x1)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k14 : y1 ≠ y4)
    (k23 : y2 ≠ y3) (k24 : y2 ≠ y4) (k34 : y3 ≠ y4) :
    [y1, x2, y2, x3, y3, x4, y4, x1].Nodup := by
  simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
    not_or, and_true, or_false]
  repeat' apply And.intro
  all_goals grind
private lemma no_c4_bipart {s : V → Fin 2} (hc : ∀ ⦃u v : V⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x1 x2 y1 y2 : V} (hx : x1 ≠ x2) (hy : y1 ≠ y2)
    (e1 : G.Adj x1 y1) (e2 : G.Adj y1 x2) (e3 : G.Adj x2 y2) (e4 : G.Adj y2 x1) : False := by
  have c1 := hc e1
  have c2 := hc e2
  have c3 := hc e3
  have c4 := hc e4
  have hxy1 : x1 ≠ y1 := e1.ne
  have hxy2 : x1 ≠ y2 := e4.ne.symm
  have hx2y1 : y1 ≠ x2 := e2.ne
  have hx2y2 : x2 ≠ y2 := e3.ne
  exact no4 (cycle4 hxy1 hx hxy2 hx2y1 hy hx2y2 e1 e2 e3 e4)
private lemma same_of_adj2 {s : V → Fin 2} (hc : ∀ ⦃u v : V⦄, G.Adj u v → s u ≠ s v)
    {x u y : V} (h1 : G.Adj x u) (h2 : G.Adj u y) : s y = s x := by
  have c1 := hc h1
  have c2 := hc h2
  omega
private lemma double_count_adj [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hL : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    intro a _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext b
    simp [mem_inter, mem_filter, mem_neighborFinset, and_comm]
  have hR : ∀ b ∈ B, (G.neighborFinset b ∩ A).card = ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    intro b _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext a
    simp [mem_inter, mem_filter, mem_neighborFinset, G.adj_comm, and_comm]
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_comm]
private lemma card_le_of_rel_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R]
    (htot : ∀ a ∈ A, ∃ b ∈ B, R a b)
    (hinj : ∀ b ∈ B, ∀ a1 ∈ A, ∀ a2 ∈ A, R a1 b → R a2 b → a1 = a2) :
    A.card ≤ B.card := by
  have h1 : A.card ≤ ∑ a ∈ A, (B.filter (fun b => R a b)).card := by
    calc A.card = ∑ _a ∈ A, 1 := by simp
      _ ≤ ∑ a ∈ A, (B.filter (fun b => R a b)).card := by
        apply sum_le_sum
        intro a ha
        obtain ⟨b, hb, hr⟩ := htot a ha
        exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hr⟩⟩
  have h2 : ∑ a ∈ A, (B.filter (fun b => R a b)).card =
      ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
    have hL : ∀ a ∈ A, (B.filter (fun b => R a b)).card = ∑ b ∈ B, if R a b then 1 else 0 := by
      intro a _
      rw [card_filter]
    have hR : ∀ b ∈ B, (A.filter (fun a => R a b)).card = ∑ a ∈ A, if R a b then 1 else 0 := by
      intro b _
      rw [card_filter]
    rw [sum_congr rfl hL, sum_congr rfl hR, sum_comm]
  have h3 : ∑ b ∈ B, (A.filter (fun a => R a b)).card ≤ B.card := by
    calc ∑ b ∈ B, (A.filter (fun a => R a b)).card ≤ ∑ _b ∈ B, 1 := by
          apply sum_le_sum
          intro b hb
          apply card_le_one.mpr
          intro a1 ha1 a2 ha2
          rw [mem_filter] at ha1 ha2
          exact hinj b hb a1 ha1.1 a2 ha2.1 ha1.2 ha2.2
      _ = B.card := by simp
  omega
private lemma offDiag_packing_sum {α : Type*} [DecidableEq α]
    (S U : Finset α) (f : α → Finset α)
    (hsub : ∀ v ∈ S, f v ⊆ U)
    (hdisj : ∀ v1 ∈ S, ∀ v2 ∈ S, v1 ≠ v2 → Disjoint (f v1).offDiag (f v2).offDiag) :
    ∑ v ∈ S, (f v).card * ((f v).card - 1) ≤ U.card * (U.card - 1) := by
  have hcard : ∀ v ∈ S, (f v).card * ((f v).card - 1) = (f v).offDiag.card := by
    intro v _
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [sum_congr rfl hcard]
  have hpw : (S : Set α).PairwiseDisjoint (fun v => (f v).offDiag) := by
    intro v1 hv1 v2 hv2 hne
    exact hdisj v1 hv1 v2 hv2 hne
  rw [← card_biUnion hpw]
  have hbi : S.biUnion (fun v => (f v).offDiag) ⊆ U.offDiag := by
    intro p hp
    rw [mem_biUnion] at hp
    obtain ⟨v, hv, hpv⟩ := hp
    rw [Finset.mem_offDiag] at hpv ⊢
    exact ⟨hsub v hv hpv.1, hsub v hv hpv.2.1, hpv.2.2⟩
  calc (S.biUnion (fun v => (f v).offDiag)).card ≤ U.offDiag.card := card_le_card hbi
    _ = U.card * (U.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
private lemma nat_ineq_1 (k : ℕ) (hk : 1 ≤ k) :
    2 * k ≤ 2 * (if k ≤ 2 then 1 else 0) + k * (k - 1) := by
  by_cases h : k ≤ 2
  · rw [if_pos h]
    interval_cases k <;> omega
  · rw [if_neg h]
    have h3 : 3 ≤ k := by omega
    have : 2 * k ≤ k * (k - 1) := by
      calc 2 * k = k * 2 := mul_comm 2 k
        _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    omega
private lemma nat_ineq_2 (k : ℕ) (hk : 1 ≤ k) :
    2 * k ≤ (1 + if k ≤ 2 then 1 else 0) + k * (k - 1) := by
  by_cases h : k ≤ 2
  · rw [if_pos h]
    interval_cases k <;> omega
  · rw [if_neg h]
    have h3 : 3 ≤ k := by omega
    have : 2 * k ≤ k * (k - 1) := by
      calc 2 * k = k * 2 := mul_comm 2 k
        _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    omega
private lemma nat_sub_mul_le (d k : ℕ) (hk : k ≤ d) :
    (d - k) * (d - k - 1) ≤ d * (d - 1) := by
  apply Nat.mul_le_mul <;> omega
private lemma nat_sub_mul_add_le (d k : ℕ) (hd : 3 ≤ d) (hk : k ≤ d) :
    (d - k) * (d - k - 1) + 2 * k ≤ d * (d - 1) := by
  by_cases hkd : k = d
  · subst hkd
    simp only [Nat.sub_self, zero_mul, zero_add]
    calc 2 * k = k * 2 := mul_comm 2 k
      _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
  · have hlt : k + 1 ≤ d := by omega
    zify [hk, hlt, (show 1 ≤ d by omega), (show 1 ≤ d - k by omega)]
    nlinarith
private lemma walk_ge4_of_layers [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : V) (L0 L1 L2 L3 : Finset V)
    (hL0 : ∀ x, x ∈ L0 ↔ x = r)
    (hL1 : ∀ x, x ∈ L1 ↔ G.Adj r x)
    (hL2 : ∀ b p, b ∈ L1 → G.Adj b p → p ≠ r → p ∈ L2)
    (hL3 : ∀ q z, q ∈ L2 → G.Adj q z → z ∉ L0 → z ∉ L1 → z ∉ L2 → z ∈ L3)
    {z : V} (hz0 : z ∉ L0) (hz1 : z ∉ L1) (hz2 : z ∉ L2) (hz3 : z ∉ L3) :
    ∀ p : G.Walk r z, 4 ≤ p.length := by
  intro p
  match p with
  | .nil => exact (hz0 ((hL0 r).mpr rfl)).elim
  | .cons e1 .nil => exact (hz1 ((hL1 z).mpr e1)).elim
  | .cons e1 (.cons e2 .nil) =>
    have hb : _ ∈ L1 := (hL1 _).mpr e1
    have hzr : z ≠ r := fun he => hz0 ((hL0 z).mpr he)
    exact (hz2 (hL2 _ z hb e2 hzr)).elim
  | .cons e1 (.cons e2 (.cons e3 .nil)) =>
    rename_i b q
    have hb : b ∈ L1 := (hL1 b).mpr e1
    by_cases hqr : q = r
    · subst hqr
      exact (hz1 ((hL1 z).mpr e3)).elim
    · have hq : q ∈ L2 := hL2 b q hb e2 hqr
      exact (hz3 (hL3 q z hq e3 hz0 hz1 hz2)).elim
  | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    simp only [Walk.length_cons]
    omega
private lemma bipartite_cubic_balanced [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ v : V, G.degree v = 3)
    (c : V → Fin 2) (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) :
    (Finset.univ.filter fun v => c v = 0).card =
      (Finset.univ.filter fun v => c v = 1).card := by
  let A0 := Finset.univ.filter fun v => c v = 0
  let A1 := Finset.univ.filter fun v => c v = 1
  have hcnt := double_count_adj (G := G) A0 A1
  have hL : ∀ a ∈ A0, (G.neighborFinset a ∩ A1).card = 3 := by
    intro a ha
    have hca : c a = 0 := (mem_filter.mp ha).2
    have hsub : G.neighborFinset a ⊆ A1 := by
      intro b hb
      have hab : G.Adj a b := (mem_neighborFinset G a b).mp hb
      have hcb := hc hab
      exact mem_filter.mpr ⟨mem_univ b, by omega⟩
    rw [inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, h3 a]
  have hR : ∀ b ∈ A1, (G.neighborFinset b ∩ A0).card = 3 := by
    intro b hb
    have hcb : c b = 1 := (mem_filter.mp hb).2
    have hsub : G.neighborFinset b ⊆ A0 := by
      intro a ha
      have hba : G.Adj b a := (mem_neighborFinset G b a).mp ha
      have hca := hc hba
      exact mem_filter.mpr ⟨mem_univ a, by omega⟩
    rw [inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, h3 b]
  rw [sum_congr rfl hL, sum_congr rfl hR,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hcnt
  change A0.card = A1.card
  omega
end Helpers
section CoreBFS
private lemma killed_and_l4_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (c : V → Fin 2) (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (r : V) (hr1 : ∀ b : V, G.Adj r b → G.degree b = 3)
    (L1 L2 L3 L4 : Finset V)
    (hL1 : L1 = G.neighborFinset r)
    (hL2 : L2 = L1.biUnion (fun b => (G.neighborFinset b).erase r))
    (hL2_card : L2.card = 2 * G.degree r)
    (hL1_col : ∀ b ∈ L1, c b ≠ c r)
    (hL2_col : ∀ p ∈ L2, c p = c r)
    (hL3_col : ∀ v ∈ L3, c v ≠ c r)
    (hL4_col : ∀ z ∈ L4, c z = c r)
    (h13 : Disjoint L1 L3)
    (h24 : Disjoint L2 L4)
    (h02 : r ∉ L2)
    (h04 : r ∉ L4)
    (hpar_uniq : ∀ b1 ∈ L1, ∀ b2 ∈ L1, ∀ p ∈ L2, G.Adj b1 p → G.Adj b2 p → b1 = b2)
    (hL2_par : ∀ p ∈ L2, ∃ b ∈ L1, G.Adj b p ∧ p ∈ (G.neighborFinset b).erase r)
    (hL2_deg3 : ∀ p ∈ L2, 2 ≤ (G.neighborFinset p ∩ L3).card)
    (hL3_ne2 : ∀ v ∈ L3, (G.neighborFinset v ∩ L2).Nonempty)
    (hL3_deg : ∀ v ∈ L3, (G.neighborFinset v ∩ L2).card + (G.neighborFinset v ∩ L4).card = G.degree v) :
    ∃ k : ℕ, k ≤ G.degree r ∧
      ∑ v ∈ L3, (G.neighborFinset v ∩ L2).card * ((G.neighborFinset v ∩ L2).card - 1) ≤
        (G.degree r - k) * (G.degree r - k - 1) + 4 * k ∧
      2 * G.degree r + k ≤
        (L3.filter fun v => (G.neighborFinset v ∩ L2).card = 1).card +
        (L3.filter fun v => (G.neighborFinset v ∩ L2).card = 2).card ∧
      (L3.filter fun v => (G.neighborFinset v ∩ L2).card = 1).card +
        (L3.filter fun v => (G.neighborFinset v ∩ L2).card = 2).card + 2 * k ≤ L4.card := by
  classical
  let d := G.degree r
  let d2 : V → ℕ := fun v => (G.neighborFinset v ∩ L2).card
  let ch : V → Finset V := fun b => (G.neighborFinset b).erase r
  let B : V → Finset V := fun v => L1.filter fun b => (G.neighborFinset v ∩ ch b).Nonempty
  have hL1_card : L1.card = d := by rw [hL1, card_neighborFinset_eq_degree]
  have hch_sub : ∀ b ∈ L1, ch b ⊆ L2 := by
    intro b hb p hp
    rw [hL2]
    exact mem_biUnion.mpr ⟨b, hb, hp⟩
  have hch_card : ∀ b ∈ L1, (ch b).card = 2 := by
    intro b hb
    have hrb : G.Adj r b := by rwa [hL1, mem_neighborFinset] at hb
    rw [card_erase_of_mem ((mem_neighborFinset G b r).mpr hrb.symm),
      card_neighborFinset_eq_degree, hr1 b hrb]
  have hch_disj : ∀ b1 ∈ L1, ∀ b2 ∈ L1, b1 ≠ b2 → Disjoint (ch b1) (ch b2) := by
    intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpL2 : p ∈ L2 := hch_sub b1 hb1 hp1
    have ha1 : G.Adj b1 p := (mem_neighborFinset G b1 p).mp (mem_of_mem_erase hp1)
    have ha2 : G.Adj b2 p := (mem_neighborFinset G b2 p).mp (mem_of_mem_erase hp2)
    exact hne (hpar_uniq b1 hb1 b2 hb2 p hpL2 ha1 ha2)
  have hne_13 : ∀ {b v}, b ∈ L1 → v ∈ L3 → b ≠ v :=
    fun hb hv he => Finset.disjoint_left.mp h13 hb (he ▸ hv)
  have hne_24 : ∀ {p z}, p ∈ L2 → z ∈ L4 → p ≠ z :=
    fun hp hz he => Finset.disjoint_left.mp h24 hp (he ▸ hz)
  have hB_mem : ∀ {v b}, b ∈ B v ↔ b ∈ L1 ∧ ∃ p ∈ ch b, G.Adj v p := by
    intro v b
    simp only [B, mem_filter, Finset.Nonempty, mem_inter, mem_neighborFinset]
    constructor <;> rintro ⟨h1, p, h2, h3⟩ <;> exact ⟨h1, p, h3, h2⟩
  have hch_v_le1 : ∀ v ∈ L3, ∀ b ∈ L1, (G.neighborFinset v ∩ ch b).card ≤ 1 := by
    intro v hv b hb
    apply card_le_one.mpr
    intro p1 hp1 p2 hp2
    by_contra hne
    rw [mem_inter, mem_neighborFinset] at hp1 hp2
    have h1 : G.Adj b p1 := (mem_neighborFinset G b p1).mp (mem_of_mem_erase hp1.2)
    have h2 : G.Adj b p2 := (mem_neighborFinset G b p2).mp (mem_of_mem_erase hp2.2)
    exact no_c4_bipart hc no4 (hne_13 hb hv) hne h1 hp1.1.symm hp2.1 h2.symm
  have hB_card : ∀ v ∈ L3, (B v).card = d2 v := by
    intro v hv
    have hunion : G.neighborFinset v ∩ L2 = (B v).biUnion (fun b => G.neighborFinset v ∩ ch b) := by
      ext p
      simp only [mem_inter, mem_neighborFinset, mem_biUnion, B, mem_filter]
      constructor
      · rintro ⟨hvp, hpL2⟩
        obtain ⟨b, hb1, _, hpch⟩ := hL2_par p hpL2
        exact ⟨b, ⟨hb1, ⟨p, mem_inter.mpr ⟨(mem_neighborFinset G v p).mpr hvp, hpch⟩⟩⟩,
          hvp, hpch⟩
      · rintro ⟨b, ⟨hb1, _⟩, hvp, hpch⟩
        exact ⟨hvp, hch_sub b hb1 hpch⟩
    have hpw : ((B v) : Set V).PairwiseDisjoint (fun b => G.neighborFinset v ∩ ch b) := by
      intro b1 hb1 b2 hb2 hne
      have h1 : b1 ∈ L1 := (mem_filter.mp hb1).1
      have h2 : b2 ∈ L1 := (mem_filter.mp hb2).1
      exact (hch_disj b1 h1 b2 h2 hne).mono inter_subset_right inter_subset_right
    have heq1 : ∀ b ∈ B v, (G.neighborFinset v ∩ ch b).card = 1 := by
      intro b hb
      have hb1 : b ∈ L1 := (mem_filter.mp hb).1
      have hpos : 1 ≤ (G.neighborFinset v ∩ ch b).card :=
        card_pos.mpr (mem_filter.mp hb).2
      have hle : (G.neighborFinset v ∩ ch b).card ≤ 1 := hch_v_le1 v hv b hb1
      omega
    change (B v).card = (G.neighborFinset v ∩ L2).card
    rw [hunion, card_biUnion hpw, sum_congr rfl heq1, sum_const,
      smul_eq_mul, mul_one]
  have hshared_L2 : ∀ {v1 v2 b0 p b1 b2 : V},
      v1 ∈ L3 → v2 ∈ L3 → v1 ≠ v2 →
      b0 ∈ L1 → p ∈ ch b0 → G.Adj v1 p → G.Adj v2 p →
      b1 ∈ B v1 → b1 ≠ b0 → b2 ∈ B v2 → b2 ≠ b0 → b1 = b2 := by
    intro v1 v2 b0 p b1 b2 hv1 hv2 hv12 hb0 hp hvp1 hvp2 hb1 h10 hb2 h20
    by_contra h12
    obtain ⟨hb1L, q1, hq1ch, hvq1⟩ := hB_mem.mp hb1
    obtain ⟨hb2L, q2, hq2ch, hvq2⟩ := hB_mem.mp hb2
    have hpL : p ∈ L2 := hch_sub b0 hb0 hp
    have hq1L : q1 ∈ L2 := hch_sub b1 hb1L hq1ch
    have hq2L : q2 ∈ L2 := hch_sub b2 hb2L hq2ch
    have hrb1 : G.Adj r b1 := by rwa [hL1, mem_neighborFinset] at hb1L
    have hrb2 : G.Adj r b2 := by rwa [hL1, mem_neighborFinset] at hb2L
    have hb1q1 : G.Adj b1 q1 := (mem_neighborFinset G b1 q1).mp (mem_of_mem_erase hq1ch)
    have hb2q2 : G.Adj b2 q2 := (mem_neighborFinset G b2 q2).mp (mem_of_mem_erase hq2ch)
    have hq1p : q1 ≠ p := fun he => h10 (hpar_uniq b1 hb1L b0 hb0 p hpL (he ▸ hb1q1)
      ((mem_neighborFinset G b0 p).mp (mem_of_mem_erase hp)))
    have hq1q2 : q1 ≠ q2 := fun he => h12 (hpar_uniq b1 hb1L b2 hb2L q2 hq2L (he ▸ hb1q1) hb2q2)
    have hpq2 : p ≠ q2 := fun he => h20.symm (hpar_uniq b0 hb0 b2 hb2L q2 hq2L
      (he ▸ (mem_neighborFinset G b0 p).mp (mem_of_mem_erase hp)) hb2q2)
    have hnd : [b1, q1, v1, p, v2, q2, b2, r].Nodup :=
      nodup_bipart8 (s := c)
        (hL2_col q1 hq1L) (hL2_col p hpL) (hL2_col q2 hq2L)
        (hL1_col b1 hb1L) (hL3_col v1 hv1) (hL3_col v2 hv2) (hL1_col b2 hb2L)
        (fun he => h02 (he ▸ hq1L)) (fun he => h02 (he ▸ hpL)) (fun he => h02 (he ▸ hq2L))
        hq1p hq1q2 hpq2
        (hne_13 hb1L hv1) (hne_13 hb1L hv2) h12 hv12 (hne_13 hb2L hv1).symm (hne_13 hb2L hv2).symm
    exact no8 (cycle8 hnd hrb1 hb1q1 hvq1.symm hvp1 hvp2.symm hvq2 hb2q2.symm hrb2.symm)
  have hdisj_ch_c8 : ∀ {v1 v2 b1 b2 p1 p2 q1 q2 : V},
      v1 ∈ L3 → v2 ∈ L3 → v1 ≠ v2 →
      b1 ∈ L1 → b2 ∈ L1 → b1 ≠ b2 →
      p1 ∈ ch b1 → p2 ∈ ch b1 → p1 ≠ p2 → G.Adj v1 p1 → G.Adj v2 p2 →
      q1 ∈ ch b2 → q2 ∈ ch b2 → q1 ≠ q2 → G.Adj v1 q1 → G.Adj v2 q2 → False := by
    intro v1 v2 b1 b2 p1 p2 q1 q2 hv1 hv2 hv12 hb1 hb2 hb12 hp1 hp2 hp12 hvp1 hvp2
      hq1 hq2 hq12 hvq1 hvq2
    have hb1p1 : G.Adj b1 p1 := (mem_neighborFinset G b1 p1).mp (mem_of_mem_erase hp1)
    have hb1p2 : G.Adj b1 p2 := (mem_neighborFinset G b1 p2).mp (mem_of_mem_erase hp2)
    have hb2q1 : G.Adj b2 q1 := (mem_neighborFinset G b2 q1).mp (mem_of_mem_erase hq1)
    have hb2q2 : G.Adj b2 q2 := (mem_neighborFinset G b2 q2).mp (mem_of_mem_erase hq2)
    have hp1q1 : p1 ≠ q1 := fun he => hb12 (hpar_uniq b1 hb1 b2 hb2 q1 (hch_sub b2 hb2 hq1) (he ▸ hb1p1) hb2q1)
    have hp1q2 : p1 ≠ q2 := fun he => hb12 (hpar_uniq b1 hb1 b2 hb2 q2 (hch_sub b2 hb2 hq2) (he ▸ hb1p1) hb2q2)
    have hq1p2 : q1 ≠ p2 := fun he => hb12.symm (hpar_uniq b2 hb2 b1 hb1 p2 (hch_sub b1 hb1 hp2) (he ▸ hb2q1) hb1p2)
    have hq2p2 : q2 ≠ p2 := fun he => hb12.symm (hpar_uniq b2 hb2 b1 hb1 p2 (hch_sub b1 hb1 hp2) (he ▸ hb2q2) hb1p2)
    have hc_eq : ∀ {x y : V}, c x ≠ c r → c y ≠ c r → c x = c y := by
      intro x y hx hy; omega
    have hnd : [p1, v1, q1, b2, q2, v2, p2, b1].Nodup :=
      nodup_bipart8 (s := c)
        (hc_eq (hL3_col v1 hv1) (hL1_col b1 hb1))
        (hc_eq (hL1_col b2 hb2) (hL1_col b1 hb1))
        (hc_eq (hL3_col v2 hv2) (hL1_col b1 hb1))
        (by have := hL2_col p1 (hch_sub b1 hb1 hp1); have := hL1_col b1 hb1; omega)
        (by have := hL2_col q1 (hch_sub b2 hb2 hq1); have := hL1_col b1 hb1; omega)
        (by have := hL2_col q2 (hch_sub b2 hb2 hq2); have := hL1_col b1 hb1; omega)
        (by have := hL2_col p2 (hch_sub b1 hb1 hp2); have := hL1_col b1 hb1; omega)
        (hne_13 hb1 hv1) hb12 (hne_13 hb1 hv2)
        (hne_13 hb2 hv1).symm hv12 (hne_13 hb2 hv2)
        hp1q1 hp1q2 hp12 hq12 hq1p2 hq2p2
    exact no8 (cycle8 hnd hb1p1 hvp1.symm hvq1 hb2q1.symm hb2q2 hvq2.symm hvp2 hb1p2.symm)
  have hL4_branch : ∀ {z u w b1 b2 : V},
      z ∈ L4 → u ∈ L3 → w ∈ L3 → u ≠ w → G.Adj z u → G.Adj z w →
      b1 ∈ B u → b2 ∈ B w → b1 = b2 := by
    intro z u w b1 b2 hz hu hw huw hzu hzw hb1 hb2
    by_contra h12
    obtain ⟨hb1L, p, hpch, hup⟩ := hB_mem.mp hb1
    obtain ⟨hb2L, q, hqch, hwq⟩ := hB_mem.mp hb2
    have hpL : p ∈ L2 := hch_sub b1 hb1L hpch
    have hqL : q ∈ L2 := hch_sub b2 hb2L hqch
    have hrb1 : G.Adj r b1 := by rwa [hL1, mem_neighborFinset] at hb1L
    have hrb2 : G.Adj r b2 := by rwa [hL1, mem_neighborFinset] at hb2L
    have hb1p : G.Adj b1 p := (mem_neighborFinset G b1 p).mp (mem_of_mem_erase hpch)
    have hb2q : G.Adj b2 q := (mem_neighborFinset G b2 q).mp (mem_of_mem_erase hqch)
    have hpq : p ≠ q := fun he => h12 (hpar_uniq b1 hb1L b2 hb2L q hqL (he ▸ hb1p) hb2q)
    have hnd : [b1, p, u, z, w, q, b2, r].Nodup :=
      nodup_bipart8 (s := c)
        (hL2_col p hpL) (hL4_col z hz) (hL2_col q hqL)
        (hL1_col b1 hb1L) (hL3_col u hu) (hL3_col w hw) (hL1_col b2 hb2L)
        (fun he => h02 (he ▸ hpL)) (fun he => h04 (he ▸ hz)) (fun he => h02 (he ▸ hqL))
        (hne_24 hpL hz) hpq (hne_24 hqL hz).symm
        (hne_13 hb1L hu) (hne_13 hb1L hw) h12 huw (hne_13 hb2L hu).symm (hne_13 hb2L hw).symm
    exact no8 (cycle8 hnd hrb1 hb1p hup.symm hzu.symm hzw hwq hb2q.symm hrb2.symm)
  let L3_1 := L3.filter fun v => d2 v = 1
  let L3_2 := L3.filter fun v => d2 v = 2
  let L3_ge2 := L3.filter fun v => 2 ≤ d2 v
  let K := L1.filter fun b =>
    ∃ v1 ∈ L3, ∃ v2 ∈ L3, v1 ≠ v2 ∧ ∃ p ∈ L2,
      G.Adj v1 p ∧ G.Adj v2 p ∧ ¬ G.Adj b p ∧ b ∈ B v1 ∧ b ∈ B v2
  have hK_sub : K ⊆ L1 := filter_subset _ _
  have hK_le_d : K.card ≤ d := by
    rw [← hL1_card]
    exact card_le_card hK_sub
  have hK_struct : ∀ b ∈ K, ∃ v1 v2 b0 p q1 q2,
      v1 ∈ L3 ∧ v2 ∈ L3 ∧ v1 ≠ v2 ∧
      b0 ∈ L1 ∧ b0 ≠ b ∧ p ∈ ch b0 ∧
      q1 ∈ ch b ∧ q2 ∈ ch b ∧ q1 ≠ q2 ∧ ch b = {q1, q2} ∧
      G.Adj v1 p ∧ G.Adj v2 p ∧ G.Adj v1 q1 ∧ G.Adj v2 q2 ∧
      B v1 = {b0, b} ∧ B v2 = {b0, b} ∧ d2 v1 = 2 ∧ d2 v2 = 2 ∧
      (∀ w ∈ L3_ge2, b ∈ B w → w = v1 ∨ w = v2) := by
    intro b hbK
    have hbL : b ∈ L1 := hK_sub hbK
    obtain ⟨v1, hv1, v2, hv2, hv12, p, hpL, hvp1, hvp2, hnbp, hbv1, hbv2⟩ :=
      (mem_filter.mp hbK).2
    obtain ⟨b0, hb0, hb0p, hpch⟩ := hL2_par p hpL
    have hb0b : b0 ≠ b := fun he => hnbp (he ▸ hb0p)
    obtain ⟨_, q1, hq1ch, hv1q1⟩ := hB_mem.mp hbv1
    obtain ⟨_, q2, hq2ch, hv2q2⟩ := hB_mem.mp hbv2
    have hq12 : q1 ≠ q2 := by
      intro he
      subst he
      have hpq1 : p ≠ q1 := fun h => hb0b (hpar_uniq b0 hb0 b hbL q1 (hch_sub b hbL hq1ch)
        (h ▸ hb0p) ((mem_neighborFinset G b q1).mp (mem_of_mem_erase hq1ch)))
      exact no_c4_bipart hc no4 hpq1 hv12 hvp1.symm hv1q1 hv2q2.symm hvp2
    have hch_eq : ch b = {q1, q2} := by
      apply eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hsub3 : ({q1, q2, x} : Finset V) ⊆ ch b := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        have h3 : ({q1, q2, x} : Finset V).card = 3 := by
          simp only [mem_insert, mem_singleton, not_or] at hnot
          have h1x : q1 ≠ x := fun h => hnot.1 h.symm
          have h2x : q2 ≠ x := fun h => hnot.2 h.symm
          rw [card_insert_of_notMem (by simp [hq12, h1x]),
            card_insert_of_notMem (by simp [h2x]), card_singleton]
        have := card_le_card hsub3
        rw [h3, hch_card b hbL] at this
        omega
      · rw [hch_card b hbL, card_pair hq12]
    have hb0v1 : b0 ∈ B v1 := hB_mem.mpr ⟨hb0, p, hpch, hvp1⟩
    have hb0v2 : b0 ∈ B v2 := hB_mem.mpr ⟨hb0, p, hpch, hvp2⟩
    have hBv1 : B v1 = {b0, b} := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        by_cases hx0 : x = b0
        · exact Or.inl hx0
        · exact Or.inr (hshared_L2 hv1 hv2 hv12 hb0 hpch hvp1 hvp2 hx hx0 hbv2 hb0b.symm)
      · rintro (rfl | rfl) <;> assumption
    have hBv2 : B v2 = {b0, b} := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        by_cases hx0 : x = b0
        · exact Or.inl hx0
        · exact Or.inr (hshared_L2 hv2 hv1 hv12.symm hb0 hpch hvp2 hvp1 hx hx0 hbv1 hb0b.symm)
      · rintro (rfl | rfl) <;> assumption
    have hd2v1 : d2 v1 = 2 := by rw [← hB_card v1 hv1, hBv1, card_pair hb0b]
    have hd2v2 : d2 v2 = 2 := by rw [← hB_card v2 hv2, hBv2, card_pair hb0b]
    have huniq : ∀ w ∈ L3_ge2, b ∈ B w → w = v1 ∨ w = v2 := by
      intro w hw hbw
      have hw3 : w ∈ L3 := (mem_filter.mp hw).1
      have hwd2 : 2 ≤ (B w).card := by rw [hB_card w hw3]; exact (mem_filter.mp hw).2
      obtain ⟨_, q, hqch, hwq⟩ := hB_mem.mp hbw
      have hqq : q = q1 ∨ q = q2 := by
        have : q ∈ ({q1, q2} : Finset V) := hch_eq ▸ hqch
        simpa only [mem_insert, mem_singleton] using this
      have hcase : ∀ {vi vj qi qj : V}, vi ∈ L3 → vj ∈ L3 → vi ≠ vj →
          qi ∈ ch b → qj ∈ ch b → qi ≠ qj →
          G.Adj vi p → G.Adj vj p → G.Adj vi qi → G.Adj vj qj →
          b0 ∈ B vi → G.Adj w qi → w = vi := by
        intro vi vj qi qj hvi hvj hvij hqi hqj hqij hvip hvjp hviqi hvjqj hb0vi hwqi
        by_contra hwvi
        have hBex : ∃ b' ∈ B w, b' ≠ b := by
          by_contra hno
          push Not at hno
          have hsub : B w ⊆ {b} := fun x hx => mem_singleton.mpr (hno x hx)
          have := card_le_card hsub
          rw [card_singleton] at this
          omega
        obtain ⟨b', hb'w, hb'b⟩ := hBex
        have hb'eq : b' = b0 :=
          hshared_L2 hw3 hvi hwvi hbL hqi hwqi hviqi hb'w hb'b hb0vi hb0b
        subst b'
        obtain ⟨_, p', hp'ch, hwp'⟩ := hB_mem.mp hb'w
        have hp'p : p' ≠ p := by
          intro he
          subst p'
          have hpqi : p ≠ qi := fun h => hb0b (hpar_uniq b0 hb0 b hbL qi (hch_sub b hbL hqi)
            (h ▸ hb0p) ((mem_neighborFinset G b qi).mp (mem_of_mem_erase hqi)))
          exact no_c4_bipart hc no4 hpqi hwvi hwp'.symm hwqi hviqi.symm hvip
        have hwvj : w ≠ vj := by
          intro he
          subst w
          have hle := hch_v_le1 vj hw3 b hbL
          have hmem1 : qi ∈ G.neighborFinset vj ∩ ch b :=
            mem_inter.mpr ⟨(mem_neighborFinset G vj qi).mpr hwqi, hqi⟩
          have hmem2 : qj ∈ G.neighborFinset vj ∩ ch b :=
            mem_inter.mpr ⟨(mem_neighborFinset G vj qj).mpr hvjqj, hqj⟩
          exact hqij (card_le_one.mp hle qi hmem1 qj hmem2)
        exact hdisj_ch_c8 hw3 hvj hwvj hb0 hbL hb0b hp'ch hpch hp'p hwp' hvjp hqi hqj hqij hwqi hvjqj
      rcases hqq with rfl | rfl
      · exact Or.inl (hcase hv1 hv2 hv12 hq1ch hq2ch hq12 hvp1 hvp2 hv1q1 hv2q2 hb0v1 hwq)
      · exact Or.inr (hcase hv2 hv1 hv12.symm hq2ch hq1ch hq12.symm hvp2 hvp1 hv2q2 hv1q1 hb0v2 hwq)
    exact ⟨v1, v2, b0, p, q1, q2, hv1, hv2, hv12, hb0, hb0b, hpch, hq1ch, hq2ch, hq12,
      hch_eq, hvp1, hvp2, hv1q1, hv2q2, hBv1, hBv2, hd2v1, hd2v2, huniq⟩
  have hK_ch_le1 : ∀ b ∈ K, ∀ q ∈ ch b, (G.neighborFinset q ∩ L3_ge2).card ≤ 1 := by
    intro b hbK q hq
    obtain ⟨v1, v2, _, _, q1, q2, hv1, hv2, _, _, _, _, hq1ch, hq2ch, hq12, hch_eq,
      _, _, hv1q1, hv2q2, _, _, _, _, huniq⟩ := hK_struct b hbK
    have hbL : b ∈ L1 := hK_sub hbK
    apply card_le_one.mpr
    intro w1 hw1 w2 hw2
    rw [mem_inter, mem_neighborFinset] at hw1 hw2
    have hb1 : b ∈ B w1 := hB_mem.mpr ⟨hbL, q, hq, hw1.1.symm⟩
    have hb2 : b ∈ B w2 := hB_mem.mpr ⟨hbL, q, hq, hw2.1.symm⟩
    have hq_eq : q = q1 ∨ q = q2 := by
      have : q ∈ ({q1, q2} : Finset V) := hch_eq ▸ hq
      simpa only [mem_insert, mem_singleton] using this
    have hv_uniq : ∀ w ∈ L3_ge2, G.Adj q w → (q = q1 → w = v1) ∧ (q = q2 → w = v2) := by
      intro w hw hqw
      have hbw : b ∈ B w := hB_mem.mpr ⟨hbL, q, hq, hqw.symm⟩
      rcases huniq w hw hbw with hw1 | hw2
      · subst w
        refine ⟨fun _ => rfl, fun hq2 => ?_⟩
        rw [hq2] at hqw
        have hle := hch_v_le1 v1 hv1 b hbL
        have hm1 : q1 ∈ G.neighborFinset v1 ∩ ch b :=
          mem_inter.mpr ⟨(mem_neighborFinset G v1 q1).mpr hv1q1, hq1ch⟩
        have hm2 : q2 ∈ G.neighborFinset v1 ∩ ch b :=
          mem_inter.mpr ⟨(mem_neighborFinset G v1 q2).mpr hqw.symm, hq2ch⟩
        exact (hq12 (card_le_one.mp hle q1 hm1 q2 hm2)).elim
      · subst w
        refine ⟨fun hq1 => ?_, fun _ => rfl⟩
        rw [hq1] at hqw
        have hle := hch_v_le1 v2 hv2 b hbL
        have hm1 : q1 ∈ G.neighborFinset v2 ∩ ch b :=
          mem_inter.mpr ⟨(mem_neighborFinset G v2 q1).mpr hqw.symm, hq1ch⟩
        have hm2 : q2 ∈ G.neighborFinset v2 ∩ ch b :=
          mem_inter.mpr ⟨(mem_neighborFinset G v2 q2).mpr hv2q2, hq2ch⟩
        exact (hq12 (card_le_one.mp hle q1 hm1 q2 hm2)).elim
    rcases hq_eq with h1 | h2
    · rw [(hv_uniq w1 hw1.2 hw1.1).1 h1, (hv_uniq w2 hw2.2 hw2.1).1 h1]
    · rw [(hv_uniq w1 hw1.2 hw1.1).2 h2, (hv_uniq w2 hw2.2 hw2.1).2 h2]
  have hK_b0_notK : ∀ b ∈ K, ∀ {v1 v2 b0 p : V},
      v1 ∈ L3_ge2 → v2 ∈ L3_ge2 → v1 ≠ v2 →
      b0 ∈ L1 → p ∈ ch b0 → G.Adj v1 p → G.Adj v2 p → b0 ∉ K := by
    intro _ _ v1 v2 b0 p hv1 hv2 hv12 _ hp hvp1 hvp2 hb0K
    have hle := hK_ch_le1 b0 hb0K p hp
    have hm1 : v1 ∈ G.neighborFinset p ∩ L3_ge2 :=
      mem_inter.mpr ⟨(mem_neighborFinset G p v1).mpr hvp1.symm, hv1⟩
    have hm2 : v2 ∈ G.neighborFinset p ∩ L3_ge2 :=
      mem_inter.mpr ⟨(mem_neighborFinset G p v2).mpr hvp2.symm, hv2⟩
    exact hv12 (card_le_one.mp hle v1 hm1 v2 hm2)
  let L3_dbl := L3_ge2.filter fun v => (B v ∩ K).Nonempty
  have hL3_dbl_sub : L3_dbl ⊆ L3_2 := by
    intro v hv
    rw [mem_filter] at hv
    obtain ⟨b, hb⟩ := hv.2
    rw [mem_inter] at hb
    obtain ⟨v1, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd1, hd2, huniq⟩ :=
      hK_struct b hb.2
    have hveq := huniq v hv.1 hb.1
    rw [mem_filter]
    refine ⟨(mem_filter.mp hv.1).1, ?_⟩
    rcases hveq with rfl | rfl <;> assumption
  have hL3_dbl_card : L3_dbl.card = 2 * K.card := by
    have hunion : L3_dbl = K.biUnion (fun b => L3_ge2.filter fun v => b ∈ B v) := by
      ext v
      simp only [L3_dbl, mem_filter, Finset.Nonempty, mem_inter, mem_biUnion]
      constructor
      · rintro ⟨hv, b, hbv, hbK⟩
        exact ⟨b, hbK, hv, hbv⟩
      · rintro ⟨b, hbK, hv, hbv⟩
        exact ⟨hv, b, hbv, hbK⟩
    have hpw : (K : Set V).PairwiseDisjoint (fun b => L3_ge2.filter fun v => b ∈ B v) := by
      intro b1 hb1 b2 hb2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [mem_filter] at hv1 hv2
      obtain ⟨v1, v2, b0, p, _, _, hv1L, hv2L, hv12, hb0, _, hpch, _, _, _, _,
        hvp1, hvp2, _, _, hBv1, hBv2, hd1, hd2, huniq⟩ := hK_struct b1 hb1
      have hv1g : v1 ∈ L3_ge2 := mem_filter.mpr ⟨hv1L, by omega⟩
      have hv2g : v2 ∈ L3_ge2 := mem_filter.mpr ⟨hv2L, by omega⟩
      have hb0nK : b0 ∉ K := hK_b0_notK b1 hb1 hv1g hv2g hv12 hb0 hpch hvp1 hvp2
      have hBv : B v = {b0, b1} := by
        rcases huniq v hv1.1 hv1.2 with rfl | rfl <;> assumption
      have hb2_in : b2 ∈ ({b0, b1} : Finset V) := hBv ▸ hv2.2
      simp only [mem_insert, mem_singleton] at hb2_in
      rcases hb2_in with rfl | h21
      · exact hb0nK hb2
      · exact hne h21.symm
    have hcard2 : ∀ b ∈ K, (L3_ge2.filter fun v => b ∈ B v).card = 2 := by
      intro b hbK
      obtain ⟨v1, v2, _, _, _, _, hv1L, hv2L, hv12, _, _, _, _, _, _, _,
        _, _, _, _, hBv1, hBv2, hd1, hd2, huniq⟩ := hK_struct b hbK
      have heq : (L3_ge2.filter fun v => b ∈ B v) = {v1, v2} := by
        ext v
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hv, hbv⟩
          exact huniq v hv hbv
        · rintro (rfl | rfl)
          · exact ⟨mem_filter.mpr ⟨hv1L, by omega⟩, by rw [hBv1]; simp⟩
          · exact ⟨mem_filter.mpr ⟨hv2L, by omega⟩, by rw [hBv2]; simp⟩
      rw [heq, card_pair hv12]
    rw [hunion, card_biUnion hpw, sum_congr rfl hcard2, sum_const,
      smul_eq_mul, mul_comm]
  let L3_other := L3_ge2 \ L3_dbl
  have hpack : ∑ v ∈ L3, d2 v * (d2 v - 1) ≤ (d - K.card) * (d - K.card - 1) + 4 * K.card := by
    have hother_sub : ∀ v ∈ L3_other, B v ⊆ L1 \ K := by
      intro v hv b hb
      rw [mem_sdiff] at hv ⊢
      have hbL : b ∈ L1 := (mem_filter.mp hb).1
      refine ⟨hbL, fun hbK => hv.2 ?_⟩
      exact mem_filter.mpr ⟨hv.1, ⟨b, mem_inter.mpr ⟨hb, hbK⟩⟩⟩
    have hother_disj : ∀ v1 ∈ L3_other, ∀ v2 ∈ L3_other, v1 ≠ v2 →
        Disjoint (B v1).offDiag (B v2).offDiag := by
      intro v1 hv1 v2 hv2 hv12
      rw [Finset.disjoint_left]
      rintro ⟨b1, b2⟩ hp1 hp2
      rw [Finset.mem_offDiag] at hp1 hp2
      obtain ⟨hb1v1, hb2v1, hb12⟩ := hp1
      obtain ⟨hb1v2, hb2v2, _⟩ := hp2
      have hv1L : v1 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hv1).1).1
      have hv2L : v2 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hv2).1).1
      obtain ⟨hb1L, p1, hp1ch, hv1p1⟩ := hB_mem.mp hb1v1
      obtain ⟨_, p2, hp2ch, hv2p2⟩ := hB_mem.mp hb1v2
      obtain ⟨hb2L, q1, hq1ch, hv1q1⟩ := hB_mem.mp hb2v1
      obtain ⟨_, q2, hq2ch, hv2q2⟩ := hB_mem.mp hb2v2
      have hb1_notK : b1 ∉ K := (mem_sdiff.mp (hother_sub v1 hv1 hb1v1)).2
      have hb2_notK : b2 ∉ K := (mem_sdiff.mp (hother_sub v1 hv1 hb2v1)).2
      by_cases hp : p1 = p2
      · subst hp
        by_cases hq : q1 = q2
        · subst hq
          have hpq : p1 ≠ q1 := fun he => hb12 (hpar_uniq b1 hb1L b2 hb2L q1
            (hch_sub b2 hb2L hq1ch) (he ▸ (mem_neighborFinset G b1 p1).mp (mem_of_mem_erase hp1ch))
            ((mem_neighborFinset G b2 q1).mp (mem_of_mem_erase hq1ch)))
          exact no_c4_bipart hc no4 hpq hv12 hv1p1.symm hv1q1 hv2q2.symm hv2p2
        · apply hb2_notK
          have hnb2p1 : ¬ G.Adj b2 p1 := fun hadj => hb12.symm
            (hpar_uniq b2 hb2L b1 hb1L p1 (hch_sub b1 hb1L hp1ch) hadj
              ((mem_neighborFinset G b1 p1).mp (mem_of_mem_erase hp1ch)))
          exact mem_filter.mpr ⟨hb2L, v1, hv1L, v2, hv2L, hv12, p1, hch_sub b1 hb1L hp1ch,
            hv1p1, hv2p2, hnb2p1, hb2v1, hb2v2⟩
      · by_cases hq : q1 = q2
        · subst hq
          apply hb1_notK
          have hnb1q1 : ¬ G.Adj b1 q1 := fun hadj => hb12
            (hpar_uniq b1 hb1L b2 hb2L q1 (hch_sub b2 hb2L hq1ch) hadj
              ((mem_neighborFinset G b2 q1).mp (mem_of_mem_erase hq1ch)))
          exact mem_filter.mpr ⟨hb1L, v1, hv1L, v2, hv2L, hv12, q1, hch_sub b2 hb2L hq1ch,
            hv1q1, hv2q2, hnb1q1, hb1v1, hb1v2⟩
        · exact hdisj_ch_c8 hv1L hv2L hv12 hb1L hb2L hb12 hp1ch hp2ch hp hv1p1 hv2p2
            hq1ch hq2ch hq hv1q1 hv2q2
    have hother_sum : ∑ v ∈ L3_other, d2 v * (d2 v - 1) ≤ (d - K.card) * (d - K.card - 1) := by
      have heq : ∀ v ∈ L3_other, d2 v * (d2 v - 1) = (B v).card * ((B v).card - 1) := by
        intro v hv
        rw [hB_card v (mem_filter.mp (mem_sdiff.mp hv).1).1]
      rw [sum_congr rfl heq]
      have hle := offDiag_packing_sum L3_other (L1 \ K) B hother_sub hother_disj
      rwa [Finset.card_sdiff, inter_eq_left.mpr hK_sub, hL1_card] at hle
    have hdbl_sum : ∑ v ∈ L3_dbl, d2 v * (d2 v - 1) = 4 * K.card := by
      have hterm : ∀ v ∈ L3_dbl, d2 v * (d2 v - 1) = 2 := by
        intro v hv
        have hv2 : d2 v = 2 := (mem_filter.mp (hL3_dbl_sub hv)).2
        rw [hv2]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hL3_dbl_card]
      omega
    have hsplit1 : L3 = L3_1 ∪ L3_ge2 := by
      ext v
      simp only [L3_1, L3_ge2, mem_union, mem_filter]
      constructor
      · intro hv
        have hpos : 1 ≤ d2 v := card_pos.mpr (hL3_ne2 v hv)
        by_cases h1 : d2 v = 1
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, by omega⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hd1g : Disjoint L3_1 L3_ge2 := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rw [mem_filter] at h1 h2
      omega
    have h1zero : ∑ v ∈ L3_1, d2 v * (d2 v - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [(mem_filter.mp hv).2]
      rfl
    have hsplit2 : L3_ge2 = L3_other ∪ L3_dbl := by
      rw [Finset.sdiff_union_of_subset (filter_subset _ _)]
    have hdod : Disjoint L3_other L3_dbl := Finset.sdiff_disjoint
    calc ∑ v ∈ L3, d2 v * (d2 v - 1)
        = ∑ v ∈ L3_1, d2 v * (d2 v - 1) + ∑ v ∈ L3_ge2, d2 v * (d2 v - 1) := by
            conv_lhs => rw [hsplit1]
            exact sum_union hd1g
      _ = ∑ v ∈ L3_other, d2 v * (d2 v - 1) + ∑ v ∈ L3_dbl, d2 v * (d2 v - 1) := by
            rw [h1zero, zero_add]
            conv_lhs => rw [hsplit2]
            exact sum_union hdod
      _ ≤ (d - K.card) * (d - K.card - 1) + 4 * K.card := by omega
  let P_dbl := L2.filter fun p => 2 ≤ (G.neighborFinset p ∩ L3_ge2).card
  have hPdbl_le_K : P_dbl.card ≤ K.card := by
    let R : V → V → Prop := fun p b =>
      ¬ G.Adj b p ∧ ∃ v1 ∈ L3_ge2, ∃ v2 ∈ L3_ge2, v1 ≠ v2 ∧
        G.Adj v1 p ∧ G.Adj v2 p ∧ b ∈ B v1 ∧ b ∈ B v2
    apply card_le_of_rel_inj P_dbl K R
    · intro p hp
      rw [mem_filter] at hp
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset p ∩ L3_ge2).card)
      rw [mem_inter, mem_neighborFinset] at hv1 hv2
      obtain ⟨b0, hb0, hb0p, hpch⟩ := hL2_par p hp.1
      have hv1L : v1 ∈ L3 := (mem_filter.mp hv1.2).1
      have hv2L : v2 ∈ L3 := (mem_filter.mp hv2.2).1
      have hB1 : 2 ≤ (B v1).card := by rw [hB_card v1 hv1L]; exact (mem_filter.mp hv1.2).2
      have hB2 : 2 ≤ (B v2).card := by rw [hB_card v2 hv2L]; exact (mem_filter.mp hv2.2).2
      have hex1 : ∃ b1 ∈ B v1, b1 ≠ b0 := by
        by_contra hno; push Not at hno
        have := card_le_card (show B v1 ⊆ {b0} from fun x hx => mem_singleton.mpr (hno x hx))
        rw [card_singleton] at this; omega
      have hex2 : ∃ b2 ∈ B v2, b2 ≠ b0 := by
        by_contra hno; push Not at hno
        have := card_le_card (show B v2 ⊆ {b0} from fun x hx => mem_singleton.mpr (hno x hx))
        rw [card_singleton] at this; omega
      obtain ⟨b1, hb1, hb10⟩ := hex1
      obtain ⟨b2, hb2, hb20⟩ := hex2
      have hb12 : b1 = b2 :=
        hshared_L2 hv1L hv2L hv12 hb0 hpch hv1.1.symm hv2.1.symm hb1 hb10 hb2 hb20
      subst hb12
      have hb1L : b1 ∈ L1 := (mem_filter.mp hb1).1
      have hnb1p : ¬ G.Adj b1 p := fun hadj => hb10 (hpar_uniq b1 hb1L b0 hb0 p hp.1 hadj hb0p)
      have hb1K : b1 ∈ K := mem_filter.mpr
        ⟨hb1L, v1, hv1L, v2, hv2L, hv12, p, hp.1, hv1.1.symm, hv2.1.symm, hnb1p, hb1, hb2⟩
      exact ⟨b1, hb1K, hnb1p, v1, hv1.2, v2, hv2.2, hv12, hv1.1.symm, hv2.1.symm, hb1, hb2⟩
    · intro b hbK p1 hp1 p2 hp2 hR1 hR2
      by_contra hp12
      obtain ⟨u1, u2, _, _, _, _, _, _, hu12, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, huniq⟩ :=
        hK_struct b hbK
      obtain ⟨_, v1, hv1, v2, hv2, hv12, hv1p1, hv2p1, hbv1, hbv2⟩ := hR1
      obtain ⟨_, w1, hw1, w2, hw2, hw12, hw1p2, hw2p2, hbw1, hbw2⟩ := hR2
      have hset : ∀ {x y : V}, x ∈ L3_ge2 → y ∈ L3_ge2 → x ≠ y → b ∈ B x → b ∈ B y →
          (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u1) := by
        intro x y hx hy hxy hbx hby
        rcases huniq x hx hbx with rfl | rfl <;> rcases huniq y hy hby with rfl | rfl
        · exact (hxy rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hxy rfl).elim
      have hu_p1 : G.Adj u1 p1 ∧ G.Adj u2 p1 := by
        rcases hset hv1 hv2 hv12 hbv1 hbv2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hv1p1, hv2p1⟩
        · exact ⟨hv2p1, hv1p1⟩
      have hu_p2 : G.Adj u1 p2 ∧ G.Adj u2 p2 := by
        rcases hset hw1 hw2 hw12 hbw1 hbw2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hw1p2, hw2p2⟩
        · exact ⟨hw2p2, hw1p2⟩
      exact no_c4_bipart hc no4 hp12 hu12 hu_p1.1.symm hu_p2.1 hu_p2.2.symm hu_p1.2
  have hL3_12_ge : 2 * d + K.card ≤ L3_1.card + L3_2.card := by
    have hL3_1_dc : L3_1.card = ∑ p ∈ L2, (G.neighborFinset p ∩ L3_1).card := by
      have hcnt := double_count_adj (G := G) L3_1 L2
      have hL : ∀ w ∈ L3_1, (G.neighborFinset w ∩ L2).card = 1 :=
        fun w hw => (mem_filter.mp hw).2
      rw [sum_congr rfl hL, sum_const, smul_eq_mul, mul_one] at hcnt
      exact hcnt
    have hge1 : ∀ p ∈ L2 \ P_dbl, 1 ≤ (G.neighborFinset p ∩ L3_1).card := by
      intro p hp
      rw [mem_sdiff] at hp
      have hnot : ¬ 2 ≤ (G.neighborFinset p ∩ L3_ge2).card := fun h =>
        hp.2 (mem_filter.mpr ⟨hp.1, h⟩)
      have hsplit : G.neighborFinset p ∩ L3 =
          (G.neighborFinset p ∩ L3_1) ∪ (G.neighborFinset p ∩ L3_ge2) := by
        ext v
        simp only [mem_union, mem_inter, L3_1, L3_ge2, mem_filter]
        constructor
        · rintro ⟨hvp, hv3⟩
          have hpos : 1 ≤ d2 v := card_pos.mpr (hL3_ne2 v hv3)
          by_cases h1 : d2 v = 1
          · exact Or.inl ⟨hvp, hv3, h1⟩
          · exact Or.inr ⟨hvp, hv3, by omega⟩
        · rintro (⟨hvp, hv3, _⟩ | ⟨hvp, hv3, _⟩) <;> exact ⟨hvp, hv3⟩
      have hdj : Disjoint (G.neighborFinset p ∩ L3_1) (G.neighborFinset p ∩ L3_ge2) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        have a1 := (mem_filter.mp (mem_inter.mp h1).2).2
        have a2 := (mem_filter.mp (mem_inter.mp h2).2).2
        omega
      have htot := hL2_deg3 p hp.1
      rw [hsplit, card_union_of_disjoint hdj] at htot
      omega
    have hL3_1_ge : (L2 \ P_dbl).card ≤ L3_1.card := by
      rw [hL3_1_dc]
      calc (L2 \ P_dbl).card = ∑ _p ∈ L2 \ P_dbl, 1 := by simp
        _ ≤ ∑ p ∈ L2 \ P_dbl, (G.neighborFinset p ∩ L3_1).card := sum_le_sum hge1
        _ ≤ ∑ p ∈ L2, (G.neighborFinset p ∩ L3_1).card :=
          sum_le_sum_of_subset (Finset.sdiff_subset)
    have hPdbl_sub : P_dbl ⊆ L2 := filter_subset _ _
    have hdiff_card : (L2 \ P_dbl).card + P_dbl.card = 2 * d := by
      rw [card_sdiff_add_card_eq_card hPdbl_sub, hL2_card]
    have hL3_2_ge : 2 * K.card ≤ L3_2.card := by
      rw [← hL3_dbl_card]
      exact card_le_card hL3_dbl_sub
    omega
  let L3_1_kil := L3_1.filter fun w => (B w ∩ K).Nonempty
  let L3_1_unk := L3_1 \ L3_1_kil
  have h2K_le_kil : 2 * K.card ≤ L3_1_kil.card := by
    let L2_kil := K.biUnion ch
    have hpw : (K : Set V).PairwiseDisjoint ch := by
      intro b1 hb1 b2 hb2 hne
      exact hch_disj b1 (hK_sub hb1) b2 (hK_sub hb2) hne
    have hL2_kil_card : L2_kil.card = 2 * K.card := by
      rw [card_biUnion hpw]
      have hterm : ∀ b ∈ K, (ch b).card = 2 := fun b hb => hch_card b (hK_sub hb)
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    have hcnt := double_count_adj (G := G) L2_kil L3_1_kil
    have hL : ∀ q ∈ L2_kil, 1 ≤ (G.neighborFinset q ∩ L3_1_kil).card := by
      intro q hq
      obtain ⟨b, hbK, hqch⟩ := mem_biUnion.mp hq
      have hqL : q ∈ L2 := hch_sub b (hK_sub hbK) hqch
      have htot := hL2_deg3 q hqL
      have hge2 := hK_ch_le1 b hbK q hqch
      have hsplit : G.neighborFinset q ∩ L3 =
          (G.neighborFinset q ∩ L3_1) ∪ (G.neighborFinset q ∩ L3_ge2) := by
        ext v
        simp only [mem_union, mem_inter, L3_1, L3_ge2, mem_filter]
        constructor
        · rintro ⟨hqv, hv3⟩
          have hpos : 1 ≤ d2 v := card_pos.mpr (hL3_ne2 v hv3)
          by_cases h1 : d2 v = 1
          · exact Or.inl ⟨hqv, hv3, h1⟩
          · exact Or.inr ⟨hqv, hv3, by omega⟩
        · rintro (⟨hqv, hv3, _⟩ | ⟨hqv, hv3, _⟩) <;> exact ⟨hqv, hv3⟩
      have hdj : Disjoint (G.neighborFinset q ∩ L3_1) (G.neighborFinset q ∩ L3_ge2) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        have a1 := (mem_filter.mp (mem_inter.mp h1).2).2
        have a2 := (mem_filter.mp (mem_inter.mp h2).2).2
        omega
      rw [hsplit, card_union_of_disjoint hdj] at htot
      have hsub : G.neighborFinset q ∩ L3_1 ⊆ G.neighborFinset q ∩ L3_1_kil := by
        intro w hw
        rw [mem_inter, mem_neighborFinset] at hw ⊢
        refine ⟨hw.1, mem_filter.mpr ⟨hw.2, b, mem_inter.mpr ⟨?_, hbK⟩⟩⟩
        exact hB_mem.mpr ⟨hK_sub hbK, q, hqch, hw.1.symm⟩
      have := card_le_card hsub
      omega
    have hR : ∀ w ∈ L3_1_kil, (G.neighborFinset w ∩ L2_kil).card ≤ 1 := by
      intro w hw
      have hw1 : w ∈ L3_1 := (mem_filter.mp hw).1
      have hsub : L2_kil ⊆ L2 := by
        intro q hq
        obtain ⟨b, hbK, hqch⟩ := mem_biUnion.mp hq
        exact hch_sub b (hK_sub hbK) hqch
      calc (G.neighborFinset w ∩ L2_kil).card ≤ (G.neighborFinset w ∩ L2).card :=
            card_le_card (Finset.inter_subset_inter_left hsub)
        _ = 1 := (mem_filter.mp hw1).2
    have hlo : L2_kil.card ≤ ∑ q ∈ L2_kil, (G.neighborFinset q ∩ L3_1_kil).card := by
      calc L2_kil.card = ∑ _q ∈ L2_kil, 1 := by simp
        _ ≤ ∑ q ∈ L2_kil, (G.neighborFinset q ∩ L3_1_kil).card := sum_le_sum hL
    have hhi : ∑ w ∈ L3_1_kil, (G.neighborFinset w ∩ L2_kil).card ≤ L3_1_kil.card := by
      calc ∑ w ∈ L3_1_kil, (G.neighborFinset w ∩ L2_kil).card ≤ ∑ _w ∈ L3_1_kil, 1 :=
            sum_le_sum hR
        _ = L3_1_kil.card := by simp
    omega
  have hL4_hi_uniq : ∀ {z u w : V}, z ∈ L4 → u ∈ L3_ge2 → w ∈ L3 → G.Adj z u → G.Adj z w → w = u := by
    intro z u w hz hu hw hzu hzw
    by_contra hne
    have huL : u ∈ L3 := (mem_filter.mp hu).1
    have hBu : 2 ≤ (B u).card := by rw [hB_card u huL]; exact (mem_filter.mp hu).2
    have hBw_ne : (B w).Nonempty := by
      rw [← card_pos, hB_card w hw]
      exact card_pos.mpr (hL3_ne2 w hw)
    obtain ⟨b2, hb2⟩ := hBw_ne
    have hex1 : ∃ b1 ∈ B u, b1 ≠ b2 := by
      by_contra hno; push Not at hno
      have := card_le_card (show B u ⊆ {b2} from fun x hx => mem_singleton.mpr (hno x hx))
      rw [card_singleton] at this; omega
    obtain ⟨b1, hb1, hb12⟩ := hex1
    exact hb12 (hL4_branch hz huL hw (Ne.symm hne) hzu hzw hb1 hb2)
  have hL4_kil_uniq : ∀ {z w u : V}, z ∈ L4 → w ∈ L3_1_kil → u ∈ L3 → G.Adj z w → G.Adj z u → u = w := by
    intro z w u hz hw hu hzw hzu
    by_contra hne
    have hw1 : w ∈ L3_1 := (mem_filter.mp hw).1
    have hwL : w ∈ L3 := (mem_filter.mp hw1).1
    have hdw1 : d2 w = 1 := (mem_filter.mp hw1).2
    obtain ⟨b, hbwK⟩ := (mem_filter.mp hw).2
    rw [mem_inter] at hbwK
    obtain ⟨hbw, hbK⟩ := hbwK
    have hbL : b ∈ L1 := hK_sub hbK
    obtain ⟨_, q, hqch, hwq⟩ := hB_mem.mp hbw
    have hBu_sub : B u ⊆ {b} := by
      intro b' hb'
      exact mem_singleton.mpr (hL4_branch hz hu hwL hne hzu hzw hb' hbw)
    have hBu_pos : 1 ≤ (B u).card := by
      rw [hB_card u hu]
      exact card_pos.mpr (hL3_ne2 u hu)
    have hdu1 : d2 u = 1 := by
      have hle := card_le_card hBu_sub
      rw [card_singleton, hB_card u hu] at hle
      rw [hB_card u hu] at hBu_pos
      omega
    have hbu : b ∈ B u := by
      obtain ⟨b', hb'⟩ := card_pos.mp (by omega : 0 < (B u).card)
      have := mem_singleton.mp (hBu_sub hb')
      rwa [← this]
    obtain ⟨_, q', hq'ch, huq'⟩ := hB_mem.mp hbu
    have hqq' : q ≠ q' := by
      intro he
      subst he
      exact no_c4_bipart hc no4 (hne_24 (hch_sub b hbL hqch) hz) (Ne.symm hne)
        hwq.symm hzw.symm hzu huq'
    obtain ⟨v1, v2, b0, p, q1, q2, hv1L, hv2L, hv12, hb0, hb0b, hpch, _, _, _, hch_eq,
      hvp1, hvp2, hv1q1, hv2q2, _, _, hd1, hd2, _⟩ := hK_struct b hbK
    have hmk8 : ∀ {vi vj : V}, vi ∈ L3 → vj ∈ L3 → vi ≠ vj → d2 vi = 2 → d2 vj = 2 →
        G.Adj vi p → G.Adj vj p → G.Adj vi q → G.Adj vj q' → False := by
      intro vi vj hvi hvj hvij hdi hdj hvip hvjp hviq hvjq'
      have hpL : p ∈ L2 := hch_sub b0 hb0 hpch
      have hqL : q ∈ L2 := hch_sub b hbL hqch
      have hq'L : q' ∈ L2 := hch_sub b hbL hq'ch
      have hb0p : G.Adj b0 p := (mem_neighborFinset G b0 p).mp (mem_of_mem_erase hpch)
      have hbq : G.Adj b q := (mem_neighborFinset G b q).mp (mem_of_mem_erase hqch)
      have hbq' : G.Adj b q' := (mem_neighborFinset G b q').mp (mem_of_mem_erase hq'ch)
      have hpq : p ≠ q := fun he => hb0b (hpar_uniq b0 hb0 b hbL q hqL (he ▸ hb0p) hbq)
      have hpq' : p ≠ q' := fun he => hb0b (hpar_uniq b0 hb0 b hbL q' hq'L (he ▸ hb0p) hbq')
      have hviw : vi ≠ w := fun he => by rw [he, hdw1] at hdi; omega
      have hviu : vi ≠ u := fun he => by rw [he, hdu1] at hdi; omega
      have hvjw : vj ≠ w := fun he => by rw [he, hdw1] at hdj; omega
      have hvju : vj ≠ u := fun he => by rw [he, hdu1] at hdj; omega
      have hnd : [vi, q, w, z, u, q', vj, p].Nodup :=
        nodup_bipart8 (s := c)
          (by rw [hL2_col q hqL, hL2_col p hpL])
          (by rw [hL4_col z hz, hL2_col p hpL])
          (by rw [hL2_col q' hq'L, hL2_col p hpL])
          (by rw [hL2_col p hpL]; exact hL3_col vi hvi)
          (by rw [hL2_col p hpL]; exact hL3_col w hwL)
          (by rw [hL2_col p hpL]; exact hL3_col u hu)
          (by rw [hL2_col p hpL]; exact hL3_col vj hvj)
          hpq (hne_24 hpL hz) hpq' (hne_24 hqL hz) hqq' (hne_24 hq'L hz).symm
          hviw hviu hvij (Ne.symm hne) hvjw.symm hvju.symm
      exact no8 (cycle8 hnd hvip.symm hviq hwq.symm hzw.symm hzu huq' hvjq'.symm hvjp)
    have hq_mem : q ∈ ({q1, q2} : Finset V) := hch_eq ▸ hqch
    have hq'_mem : q' ∈ ({q1, q2} : Finset V) := hch_eq ▸ hq'ch
    simp only [mem_insert, mem_singleton] at hq_mem hq'_mem
    rcases hq_mem with rfl | rfl <;> rcases hq'_mem with hqeq | hqeq
    · exact hqq' hqeq.symm
    · subst hqeq; exact hmk8 hv1L hv2L hv12 hd1 hd2 hvp1 hvp2 hv1q1 hv2q2
    · subst hqeq; exact hmk8 hv2L hv1L hv12.symm hd2 hd1 hvp2 hvp1 hv2q2 hv1q1
    · exact hqq' hqeq.symm
  let L4_hi := L4.filter fun z => (G.neighborFinset z ∩ L3_ge2).Nonempty
  let L4_kil := L4.filter fun z => (G.neighborFinset z ∩ L3_1_kil).Nonempty
  let L4_rem := L4 \ (L4_hi ∪ L4_kil)
  have hd_hi_kil : Disjoint L4_hi L4_kil := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨u, hu⟩ := (mem_filter.mp h1).2
    obtain ⟨w, hw⟩ := (mem_filter.mp h2).2
    rw [mem_inter, mem_neighborFinset] at hu hw
    have hw1 : w ∈ L3_1 := (mem_filter.mp hw.2).1
    have hwu : w = u := hL4_hi_uniq (mem_filter.mp h1).1 hu.2
      (mem_filter.mp hw1).1 hu.1 hw.1
    have hdu := (mem_filter.mp hu.2).2
    have hdw := (mem_filter.mp hw1).2
    rw [hwu] at hdw
    omega
  have hL4_part : L4_hi.card + L4_kil.card + L4_rem.card = L4.card := by
    have hsub : L4_hi ∪ L4_kil ⊆ L4 :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have h1 : L4_rem.card + (L4_hi ∪ L4_kil).card = L4.card :=
      card_sdiff_add_card_eq_card hsub
    rw [card_union_of_disjoint hd_hi_kil] at h1
    omega
  have hP1 : L3_2.card ≤ L4_hi.card := by
    have hcnt := double_count_adj (G := G) L3_2 L4_hi
    have hL : ∀ v ∈ L3_2, 1 ≤ (G.neighborFinset v ∩ L4_hi).card := by
      intro v hv
      have hvL : v ∈ L3 := (mem_filter.mp hv).1
      have hdv : d2 v = 2 := (mem_filter.mp hv).2
      have hvg : v ∈ L3_ge2 := mem_filter.mpr ⟨hvL, by omega⟩
      have heq : G.neighborFinset v ∩ L4_hi = G.neighborFinset v ∩ L4 := by
        ext z
        simp only [mem_inter, mem_neighborFinset, L4_hi, mem_filter]
        constructor
        · rintro ⟨hvz, hz, _⟩; exact ⟨hvz, hz⟩
        · rintro ⟨hvz, hz⟩
          exact ⟨hvz, hz, v, mem_inter.mpr ⟨(mem_neighborFinset G z v).mpr hvz.symm, hvg⟩⟩
      rw [heq]
      have hdeg := hL3_deg v hvL
      have hm := hmin v
      change d2 v + (G.neighborFinset v ∩ L4).card = G.degree v at hdeg
      omega
    have hR : ∀ z ∈ L4_hi, (G.neighborFinset z ∩ L3_2).card ≤ 1 := by
      intro z hz
      obtain ⟨u, hu⟩ := (mem_filter.mp hz).2
      rw [mem_inter, mem_neighborFinset] at hu
      apply card_le_one.mpr
      intro w1 hw1 w2 hw2
      rw [mem_inter, mem_neighborFinset] at hw1 hw2
      have e1 := hL4_hi_uniq (mem_filter.mp hz).1 hu.2 (mem_filter.mp hw1.2).1 hu.1 hw1.1
      have e2 := hL4_hi_uniq (mem_filter.mp hz).1 hu.2 (mem_filter.mp hw2.2).1 hu.1 hw2.1
      rw [e1, e2]
    have hlo : L3_2.card ≤ ∑ v ∈ L3_2, (G.neighborFinset v ∩ L4_hi).card := by
      calc L3_2.card = ∑ _v ∈ L3_2, 1 := by simp
        _ ≤ ∑ v ∈ L3_2, (G.neighborFinset v ∩ L4_hi).card := sum_le_sum hL
    have hhi : ∑ z ∈ L4_hi, (G.neighborFinset z ∩ L3_2).card ≤ L4_hi.card := by
      calc ∑ z ∈ L4_hi, (G.neighborFinset z ∩ L3_2).card ≤ ∑ _z ∈ L4_hi, 1 := sum_le_sum hR
        _ = L4_hi.card := by simp
    omega
  have hP2 : 2 * L3_1_kil.card ≤ L4_kil.card := by
    have hcnt := double_count_adj (G := G) L3_1_kil L4_kil
    have hL : ∀ w ∈ L3_1_kil, 2 ≤ (G.neighborFinset w ∩ L4_kil).card := by
      intro w hw
      have hw1 : w ∈ L3_1 := (mem_filter.mp hw).1
      have hwL : w ∈ L3 := (mem_filter.mp hw1).1
      have hdw : d2 w = 1 := (mem_filter.mp hw1).2
      have heq : G.neighborFinset w ∩ L4_kil = G.neighborFinset w ∩ L4 := by
        ext z
        simp only [mem_inter, mem_neighborFinset, L4_kil, mem_filter]
        constructor
        · rintro ⟨hwz, hz, _⟩; exact ⟨hwz, hz⟩
        · rintro ⟨hwz, hz⟩
          exact ⟨hwz, hz, w, mem_inter.mpr ⟨(mem_neighborFinset G z w).mpr hwz.symm, hw⟩⟩
      rw [heq]
      have hdeg := hL3_deg w hwL
      have hm := hmin w
      change d2 w + (G.neighborFinset w ∩ L4).card = G.degree w at hdeg
      omega
    have hR : ∀ z ∈ L4_kil, (G.neighborFinset z ∩ L3_1_kil).card ≤ 1 := by
      intro z hz
      obtain ⟨w0, hw0⟩ := (mem_filter.mp hz).2
      rw [mem_inter, mem_neighborFinset] at hw0
      apply card_le_one.mpr
      intro w1 hw1 w2 hw2
      rw [mem_inter, mem_neighborFinset] at hw1 hw2
      have e1 := hL4_kil_uniq (mem_filter.mp hz).1 hw0.2
        (mem_filter.mp (mem_filter.mp hw1.2).1).1 hw0.1 hw1.1
      have e2 := hL4_kil_uniq (mem_filter.mp hz).1 hw0.2
        (mem_filter.mp (mem_filter.mp hw2.2).1).1 hw0.1 hw2.1
      rw [e1, e2]
    have hlo : 2 * L3_1_kil.card ≤ ∑ w ∈ L3_1_kil, (G.neighborFinset w ∩ L4_kil).card := by
      calc 2 * L3_1_kil.card = ∑ _w ∈ L3_1_kil, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ L3_1_kil, (G.neighborFinset w ∩ L4_kil).card := sum_le_sum hL
    have hhi : ∑ z ∈ L4_kil, (G.neighborFinset z ∩ L3_1_kil).card ≤ L4_kil.card := by
      calc ∑ z ∈ L4_kil, (G.neighborFinset z ∩ L3_1_kil).card ≤ ∑ _z ∈ L4_kil, 1 := sum_le_sum hR
        _ = L4_kil.card := by simp
    omega
  have hP3 : L3_1_unk.card ≤ L4_rem.card := by
    have hcnt := double_count_adj (G := G) L3_1_unk L4_rem
    have hL : ∀ w ∈ L3_1_unk, 2 ≤ (G.neighborFinset w ∩ L4_rem).card := by
      intro w hw
      rw [mem_sdiff] at hw
      have hwL : w ∈ L3 := (mem_filter.mp hw.1).1
      have hdw : d2 w = 1 := (mem_filter.mp hw.1).2
      have heq : G.neighborFinset w ∩ L4_rem = G.neighborFinset w ∩ L4 := by
        ext z
        simp only [mem_inter, mem_neighborFinset, L4_rem, mem_sdiff, mem_union]
        constructor
        · rintro ⟨hwz, hz, _⟩; exact ⟨hwz, hz⟩
        · rintro ⟨hwz, hz⟩
          refine ⟨hwz, hz, ?_⟩
          rintro (hzhi | hzkil)
          · obtain ⟨u, hu⟩ := (mem_filter.mp hzhi).2
            rw [mem_inter, mem_neighborFinset] at hu
            have hwu := hL4_hi_uniq hz hu.2 hwL hu.1 hwz.symm
            have hdu := (mem_filter.mp hu.2).2
            rw [hwu] at hdw; omega
          · obtain ⟨u, hu⟩ := (mem_filter.mp hzkil).2
            rw [mem_inter, mem_neighborFinset] at hu
            have hwu := hL4_kil_uniq hz hu.2 hwL hu.1 hwz.symm
            exact hw.2 (hwu ▸ hu.2)
      rw [heq]
      have hdeg := hL3_deg w hwL
      have hm := hmin w
      change d2 w + (G.neighborFinset w ∩ L4).card = G.degree w at hdeg
      omega
    have hR : ∀ z ∈ L4_rem, (G.neighborFinset z ∩ L3_1_unk).card ≤ 2 := by
      intro z hz
      have hz4 : z ∈ L4 := (mem_sdiff.mp hz).1
      by_cases hemp : (G.neighborFinset z ∩ L3_1_unk).Nonempty
      · obtain ⟨w0, hw0⟩ := hemp
        rw [mem_inter, mem_neighborFinset] at hw0
        have hw0L : w0 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hw0.2).1).1
        have hBw0 : (B w0).Nonempty := by
          rw [← card_pos, hB_card w0 hw0L]
          exact card_pos.mpr (hL3_ne2 w0 hw0L)
        obtain ⟨b0, hb0⟩ := hBw0
        have hb0L : b0 ∈ L1 := (mem_filter.mp hb0).1
        calc (G.neighborFinset z ∩ L3_1_unk).card ≤ (ch b0).card := by
              apply card_le_of_rel_inj (G.neighborFinset z ∩ L3_1_unk) (ch b0) (fun w q => G.Adj w q)
              · intro w hw
                rw [mem_inter, mem_neighborFinset] at hw
                have hwL : w ∈ L3 := (mem_filter.mp (mem_sdiff.mp hw.2).1).1
                have hBw : (B w).Nonempty := by
                  rw [← card_pos, hB_card w hwL]
                  exact card_pos.mpr (hL3_ne2 w hwL)
                obtain ⟨b, hb⟩ := hBw
                have hbb0 : b = b0 := by
                  by_cases hww0 : w = w0
                  · subst hww0
                    have hdw0 : (B w).card = 1 := by
                      rw [hB_card w hwL]
                      exact (mem_filter.mp (mem_sdiff.mp hw.2).1).2
                    exact card_le_one.mp (show (B w).card ≤ 1 by omega) b hb b0 hb0
                  · exact hL4_branch hz4 hwL hw0L hww0 hw.1 hw0.1 hb hb0
                subst hbb0
                obtain ⟨_, q, hqch, hwq⟩ := hB_mem.mp hb
                exact ⟨q, hqch, hwq⟩
              · intro q hq w1 hw1 w2 hw2 h1 h2
                by_contra h12
                rw [mem_inter, mem_neighborFinset] at hw1 hw2
                exact no_c4_bipart hc no4 (hne_24 (hch_sub b0 hb0L hq) hz4) h12
                  h1.symm hw1.1.symm hw2.1 h2
          _ = 2 := hch_card b0 hb0L
      · rw [not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
        omega
    have hlo : 2 * L3_1_unk.card ≤ ∑ w ∈ L3_1_unk, (G.neighborFinset w ∩ L4_rem).card := by
      calc 2 * L3_1_unk.card = ∑ _w ∈ L3_1_unk, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ L3_1_unk, (G.neighborFinset w ∩ L4_rem).card := sum_le_sum hL
    have hhi : ∑ z ∈ L4_rem, (G.neighborFinset z ∩ L3_1_unk).card ≤ 2 * L4_rem.card := by
      calc ∑ z ∈ L4_rem, (G.neighborFinset z ∩ L3_1_unk).card ≤ ∑ _z ∈ L4_rem, 2 := sum_le_sum hR
        _ = 2 * L4_rem.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hL3_1_part : L3_1_unk.card + L3_1_kil.card = L3_1.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hL4_final : L3_1.card + L3_2.card + 2 * K.card ≤ L4.card := by omega
  exact ⟨K.card, hK_le_d, hpack, hL3_12_ge, hL4_final⟩
private theorem core_bfs_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (c : V → Fin 2) (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (r : V) (hr1 : ∀ b : V, G.Adj r b → G.degree b = 3) :
    ∃ (l3 l4 : ℕ),
      1 + 2 * G.degree r + l4 ≤ (Finset.univ.filter fun v => c v = c r).card ∧
      1 + 3 * G.degree r + l3 + l4 ≤ Fintype.card V ∧
      2 * G.degree r ≤ l3 ∧
      2 * G.degree r ≤ l4 ∧
      9 * G.degree r ≤ 2 * l4 + G.degree r * G.degree r ∧
      9 * G.degree r ≤ l3 + l4 + G.degree r * G.degree r ∧
      (∃ z : V, c z = c r ∧ ∀ p : G.Walk r z, 4 ≤ p.length) := by
  classical
  let d := G.degree r
  have hd3 : 3 ≤ d := hmin r
  let L0 : Finset V := {r}
  let L1 : Finset V := G.neighborFinset r
  let L2 : Finset V := L1.biUnion (fun b => (G.neighborFinset b).erase r)
  let L3 : Finset V :=
    (Finset.univ \ (L0 ∪ L1 ∪ L2)).filter fun v => (G.neighborFinset v ∩ L2).Nonempty
  let L4 : Finset V :=
    (Finset.univ \ (L0 ∪ L1 ∪ L2 ∪ L3)).filter fun z => (G.neighborFinset z ∩ L3).Nonempty
  have hL1_col : ∀ b ∈ L1, c b ≠ c r := by
    intro b hb
    exact (hc ((mem_neighborFinset G r b).mp hb)).symm
  have hL2_par : ∀ p ∈ L2, ∃ b ∈ L1, G.Adj b p ∧ p ∈ (G.neighborFinset b).erase r := by
    intro p hp
    obtain ⟨b, hb, hpch⟩ := mem_biUnion.mp hp
    exact ⟨b, hb, (mem_neighborFinset G b p).mp (mem_of_mem_erase hpch), hpch⟩
  have hL2_col : ∀ p ∈ L2, c p = c r := by
    intro p hp
    obtain ⟨b, hb, hbp, _⟩ := hL2_par p hp
    exact same_of_adj2 hc ((mem_neighborFinset G r b).mp hb) hbp
  have hL3_ne2 : ∀ v ∈ L3, (G.neighborFinset v ∩ L2).Nonempty :=
    fun v hv => (mem_filter.mp hv).2
  have hL3_col : ∀ v ∈ L3, c v ≠ c r := by
    intro v hv
    obtain ⟨p, hp⟩ := hL3_ne2 v hv
    rw [mem_inter, mem_neighborFinset] at hp
    rw [← hL2_col p hp.2]
    exact hc hp.1
  have hL4_col : ∀ z ∈ L4, c z = c r := by
    intro z hz
    obtain ⟨v, hv⟩ := (mem_filter.mp hz).2
    rw [mem_inter, mem_neighborFinset] at hv
    have hcv := hL3_col v hv.2
    have hczv := hc hv.1
    omega
  have h02 : r ∉ L2 := by
    intro h
    obtain ⟨_, _, _, hpch⟩ := hL2_par r h
    exact (mem_erase.mp hpch).1 rfl
  have hpar_uniq : ∀ b1 ∈ L1, ∀ b2 ∈ L1, ∀ p ∈ L2, G.Adj b1 p → G.Adj b2 p → b1 = b2 := by
    intro b1 hb1 b2 hb2 p hp h1 h2
    by_contra hne
    have hrp : r ≠ p := fun he => h02 (he ▸ hp)
    exact no_c4_bipart hc no4 hrp hne
      ((mem_neighborFinset G r b1).mp hb1) h1 h2.symm ((mem_neighborFinset G r b2).mp hb2).symm
  have hL1_card : L1.card = d := card_neighborFinset_eq_degree G r
  have hL2_card : L2.card = 2 * d := by
    have hpw : (L1 : Set V).PairwiseDisjoint (fun b => (G.neighborFinset b).erase r) := by
      intro b1 hb1 b2 hb2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hpL2 : p ∈ L2 := mem_biUnion.mpr ⟨b1, hb1, hp1⟩
      exact hne (hpar_uniq b1 hb1 b2 hb2 p hpL2
        ((mem_neighborFinset G b1 p).mp (mem_of_mem_erase hp1))
        ((mem_neighborFinset G b2 p).mp (mem_of_mem_erase hp2)))
    have hterm : ∀ b ∈ L1, ((G.neighborFinset b).erase r).card = 2 := by
      intro b hb
      have hrb : G.Adj r b := (mem_neighborFinset G r b).mp hb
      rw [card_erase_of_mem ((mem_neighborFinset G b r).mpr hrb.symm),
        card_neighborFinset_eq_degree, hr1 b hrb]
    rw [card_biUnion hpw, sum_congr rfl hterm, sum_const, smul_eq_mul,
      hL1_card, mul_comm]
  have h01 : Disjoint L0 L1 := by
    rw [disjoint_singleton_left]
    intro h
    exact G.loopless.irrefl r ((mem_neighborFinset G r r).mp h)
  have h02d : Disjoint L0 L2 := disjoint_singleton_left.mpr h02
  have h12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hL1_col x h1 (hL2_col x h2)
  have h03 : Disjoint L0 L3 := by
    rw [Finset.disjoint_left]
    intro x h0 h3
    have := (mem_sdiff.mp (mem_filter.mp h3).1).2
    exact this (mem_union_left _ (mem_union_left _ h0))
  have h13 : Disjoint L1 L3 := by
    rw [Finset.disjoint_left]
    intro x h1 h3
    have := (mem_sdiff.mp (mem_filter.mp h3).1).2
    exact this (mem_union_left _ (mem_union_right _ h1))
  have h23 : Disjoint L2 L3 := by
    rw [Finset.disjoint_left]
    intro x h2 h3
    have := (mem_sdiff.mp (mem_filter.mp h3).1).2
    exact this (mem_union_right _ h2)
  have h04 : r ∉ L4 := by
    intro h4
    have := (mem_sdiff.mp (mem_filter.mp h4).1).2
    exact this (mem_union_left _ (mem_union_left _ (mem_union_left _
      (Finset.mem_singleton_self r))))
  have h04d : Disjoint L0 L4 := disjoint_singleton_left.mpr h04
  have h24 : Disjoint L2 L4 := by
    rw [Finset.disjoint_left]
    intro x h2 h4
    have := (mem_sdiff.mp (mem_filter.mp h4).1).2
    exact this (mem_union_left _ (mem_union_right _ h2))
  have hL2_deg3 : ∀ p ∈ L2, 2 ≤ (G.neighborFinset p ∩ L3).card := by
    intro p hp
    obtain ⟨b, hb, hbp, _⟩ := hL2_par p hp
    have heq : G.neighborFinset p ∩ L3 = (G.neighborFinset p).erase b := by
      ext v
      simp only [mem_inter, mem_neighborFinset, mem_erase, L3,
        mem_filter, mem_sdiff, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨hpv, hnot, _⟩
        refine ⟨fun he => hnot (Or.inl (Or.inr (he ▸ hb))), hpv⟩
      · rintro ⟨hvb, hpv⟩
        have hcv : c v ≠ c r := by
          rw [← hL2_col p hp]
          exact (hc hpv).symm
        refine ⟨hpv, ?_, ⟨p, mem_inter.mpr ⟨(mem_neighborFinset G v p).mpr hpv.symm, hp⟩⟩⟩
        rintro ((hv0 | hv1) | hv2)
        · exact hcv (by rw [mem_singleton.mp hv0])
        · exact hvb (hpar_uniq v hv1 b hb p hp hpv.symm hbp)
        · exact hcv (hL2_col v hv2)
    rw [heq, card_erase_of_mem ((mem_neighborFinset G p b).mpr hbp.symm),
      card_neighborFinset_eq_degree]
    have := hmin p
    omega
  have hL3_deg : ∀ v ∈ L3, (G.neighborFinset v ∩ L2).card + (G.neighborFinset v ∩ L4).card = G.degree v := by
    intro v hv
    have hunion : (G.neighborFinset v ∩ L2) ∪ (G.neighborFinset v ∩ L4) = G.neighborFinset v := by
      ext w
      simp only [mem_union, mem_inter, mem_neighborFinset]
      constructor
      · rintro (⟨hvw, _⟩ | ⟨hvw, _⟩) <;> exact hvw
      · intro hvw
        by_cases hw2 : w ∈ L2
        · exact Or.inl ⟨hvw, hw2⟩
        · refine Or.inr ⟨hvw, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, ?_⟩,
            ⟨v, mem_inter.mpr ⟨(mem_neighborFinset G w v).mpr hvw.symm, hv⟩⟩⟩⟩
          have hcw : c w = c r := by
            have := hL3_col v hv
            have := hc hvw
            omega
          simp only [mem_union]
          rintro (((hw0 | hw1) | hw2') | hw3)
          · have hwr : w = r := mem_singleton.mp hw0
            rw [hwr] at hvw
            exact Finset.disjoint_left.mp h13 ((mem_neighborFinset G r v).mpr hvw.symm) hv
          · exact hL1_col w hw1 hcw
          · exact hw2 hw2'
          · exact hL3_col w hw3 hcw
    rw [← card_union_of_disjoint (h24.mono inter_subset_right inter_subset_right),
      hunion, card_neighborFinset_eq_degree]
  have h4d_le : 4 * d ≤ ∑ v ∈ L3, (G.neighborFinset v ∩ L2).card := by
    have hcnt := double_count_adj (G := G) L2 L3
    rw [← hcnt]
    calc 4 * d = ∑ _p ∈ L2, 2 := by rw [sum_const, smul_eq_mul, hL2_card]; omega
      _ ≤ ∑ p ∈ L2, (G.neighborFinset p ∩ L3).card := sum_le_sum hL2_deg3
  obtain ⟨k, hk_le, hpack, h12_ge, hL4_ge⟩ := killed_and_l4_bounds G hmin c hc no4 no8 r hr1
    L1 L2 L3 L4 rfl rfl hL2_card hL1_col hL2_col hL3_col hL4_col h13 h24 h02 h04
    hpar_uniq hL2_par hL2_deg3 hL3_ne2 hL3_deg
  let d2 : V → ℕ := fun v => (G.neighborFinset v ∩ L2).card
  let L3_1 := L3.filter fun v => d2 v = 1
  let L3_2 := L3.filter fun v => d2 v = 2
  change 2 * d + k ≤ L3_1.card + L3_2.card at h12_ge
  change L3_1.card + L3_2.card + 2 * k ≤ L4.card at hL4_ge
  change ∑ v ∈ L3, d2 v * (d2 v - 1) ≤ (d - k) * (d - k - 1) + 4 * k at hpack
  change 4 * d ≤ ∑ v ∈ L3, d2 v at h4d_le
  have hd12 : Disjoint L3_1 L3_2 := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [mem_filter] at h1 h2
    omega
  have hsum_ind : ∑ v ∈ L3, (if d2 v ≤ 2 then 1 else 0) = L3_1.card + L3_2.card := by
    rw [← card_filter]
    have heq : (L3.filter fun v => d2 v ≤ 2) = L3_1 ∪ L3_2 := by
      ext v
      simp only [L3_1, L3_2, mem_union, mem_filter]
      constructor
      · rintro ⟨hv, hle⟩
        have hpos : 1 ≤ d2 v := card_pos.mpr (hL3_ne2 v hv)
        by_cases h1 : d2 v = 1
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, by omega⟩
      · rintro (⟨hv, h1⟩ | ⟨hv, h2⟩)
        · exact ⟨hv, by omega⟩
        · exact ⟨hv, by omega⟩
    rw [heq, card_union_of_disjoint hd12]
  have hboundA : 9 * d ≤ 2 * L4.card + d * d := by
    have hsum1 : 2 * ∑ v ∈ L3, d2 v ≤
        2 * (L3_1.card + L3_2.card) + ∑ v ∈ L3, d2 v * (d2 v - 1) := by
      calc 2 * ∑ v ∈ L3, d2 v = ∑ v ∈ L3, 2 * d2 v := mul_sum _ _ _
        _ ≤ ∑ v ∈ L3, (2 * (if d2 v ≤ 2 then 1 else 0) + d2 v * (d2 v - 1)) := by
            apply sum_le_sum
            intro v hv
            exact nat_ineq_1 (d2 v) (card_pos.mpr (hL3_ne2 v hv))
        _ = ∑ v ∈ L3, 2 * (if d2 v ≤ 2 then 1 else 0) + ∑ v ∈ L3, d2 v * (d2 v - 1) :=
            sum_add_distrib
        _ = 2 * (L3_1.card + L3_2.card) + ∑ v ∈ L3, d2 v * (d2 v - 1) := by
            rw [← mul_sum, hsum_ind]
    have hquad := nat_sub_mul_le d k hk_le
    have hdd : d * (d - 1) + d = d * d := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : d ≤ d * d := by nlinarith
      omega
    have h8 : 8 * d ≤ 2 * L4.card + d * (d - 1) := by
      change 4 * d ≤ ∑ v ∈ L3, d2 v at h4d_le
      change ∑ v ∈ L3, d2 v * (d2 v - 1) ≤ (d - k) * (d - k - 1) + 4 * k at hpack
      omega
    omega
  have hboundB : 9 * d ≤ L3.card + L4.card + d * d := by
    have hsum2 : 2 * ∑ v ∈ L3, d2 v ≤
        (L3.card + (L3_1.card + L3_2.card)) + ∑ v ∈ L3, d2 v * (d2 v - 1) := by
      calc 2 * ∑ v ∈ L3, d2 v = ∑ v ∈ L3, 2 * d2 v := mul_sum _ _ _
        _ ≤ ∑ v ∈ L3, ((1 + if d2 v ≤ 2 then 1 else 0) + d2 v * (d2 v - 1)) := by
            apply sum_le_sum
            intro v hv
            exact nat_ineq_2 (d2 v) (card_pos.mpr (hL3_ne2 v hv))
        _ = ∑ v ∈ L3, (1 + if d2 v ≤ 2 then 1 else 0) + ∑ v ∈ L3, d2 v * (d2 v - 1) :=
            sum_add_distrib
        _ = (L3.card + (L3_1.card + L3_2.card)) + ∑ v ∈ L3, d2 v * (d2 v - 1) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hsum_ind]
    have hquad := nat_sub_mul_add_le d k hd3 hk_le
    have hdd : d * (d - 1) + d = d * d := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : d ≤ d * d := by nlinarith
      omega
    have h8 : 8 * d ≤ L3.card + L4.card + d * (d - 1) := by
      change 4 * d ≤ ∑ v ∈ L3, d2 v at h4d_le
      change ∑ v ∈ L3, d2 v * (d2 v - 1) ≤ (d - k) * (d - k - 1) + 4 * k at hpack
      omega
    omega
  have h2d_L3 : 2 * d ≤ L3.card := by
    have hsub : L3_1 ∪ L3_2 ⊆ L3 :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hd12] at hle
    omega
  have h2d_L4 : 2 * d ≤ L4.card := by omega
  let W0 := Finset.univ.filter fun v => c v = c r
  let W1 := Finset.univ.filter fun v => c v ≠ c r
  have hW0_bound : 1 + 2 * d + L4.card ≤ W0.card := by
    have hsub : L0 ∪ L2 ∪ L4 ⊆ W0 := by
      intro x hx
      simp only [W0, mem_filter, mem_univ, true_and, mem_union] at hx ⊢
      rcases hx with (hx0 | hx2) | hx4
      · rw [mem_singleton.mp hx0]
      · exact hL2_col x hx2
      · exact hL4_col x hx4
    have hle := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h04d, h24⟩),
      card_union_of_disjoint h02d, card_singleton, hL2_card] at hle
    exact hle
  have hW1_bound : d + L3.card ≤ W1.card := by
    have hsub : L1 ∪ L3 ⊆ W1 := by
      intro x hx
      simp only [W1, mem_filter, mem_univ, true_and, mem_union] at hx ⊢
      rcases hx with hx1 | hx3
      · exact hL1_col x hx1
      · exact hL3_col x hx3
    have hle := card_le_card hsub
    rw [card_union_of_disjoint h13, hL1_card] at hle
    exact hle
  have hV_bound : 1 + 3 * d + L3.card + L4.card ≤ Fintype.card V := by
    have hpart : W0.card + W1.card = Fintype.card V := by
      have hu : W0 ∪ W1 = Finset.univ := by
        ext x
        simp only [W0, W1, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact em (c x = c r)
      have hdj : Disjoint W0 W1 := by
        rw [Finset.disjoint_left]
        intro x h0 h1
        exact (mem_filter.mp h1).2 (mem_filter.mp h0).2
      rw [← card_union_of_disjoint hdj, hu, card_univ]
    omega
  have hdist4 : ∃ z : V, c z = c r ∧ ∀ p : G.Walk r z, 4 ≤ p.length := by
    obtain ⟨z, hz4⟩ := card_pos.mp (by omega : 0 < L4.card)
    have hnot := (mem_sdiff.mp (mem_filter.mp hz4).1).2
    simp only [mem_union, not_or] at hnot
    refine ⟨z, hL4_col z hz4, walk_ge4_of_layers r L0 L1 L2 L3 ?_ ?_ ?_ ?_
      hnot.1.1.1 hnot.1.1.2 hnot.1.2 hnot.2⟩
    · intro x; exact mem_singleton
    · intro x; exact mem_neighborFinset G r x
    · intro b p hb hbp hpr
      exact mem_biUnion.mpr ⟨b, hb, mem_erase.mpr ⟨hpr, (mem_neighborFinset G b p).mpr hbp⟩⟩
    · intro q w hq hqw hw0 hw1 hw2
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, ?_⟩,
        ⟨q, mem_inter.mpr ⟨(mem_neighborFinset G w q).mpr hqw.symm, hq⟩⟩⟩
      simp only [mem_union, not_or]
      exact ⟨⟨hw0, hw1⟩, hw2⟩
  exact ⟨L3.card, L4.card, hW0_bound, hV_bound, h2d_L3, h2d_L4, hboundA, hboundB, hdist4⟩
end CoreBFS
theorem bipartite_cubic_thirty_two
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ v : V, G.degree v = 3)
    (c : V → Fin 2) (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    (Finset.univ.filter fun v => c v = 0).card = (Finset.univ.filter fun v => c v = 1).card ∧
    (∀ i : Fin 2, 16 ≤ (Finset.univ.filter fun v => c v = i).card) ∧
    32 ≤ Fintype.card V ∧
    (∀ r : V, ∃ z : V, c z = c r ∧ ∀ p : G.Walk r z, 4 ≤ p.length) := by
  have hbal := bipartite_cubic_balanced G h3 c hc
  have hmin : ∀ v : V, 3 ≤ G.degree v := fun v => by rw [h3 v]
  have h16_r : ∀ r : V, 16 ≤ (Finset.univ.filter fun v => c v = c r).card ∧
      ∃ z : V, c z = c r ∧ ∀ p : G.Walk r z, 4 ≤ p.length := by
    intro r
    obtain ⟨_, l4, hW0, _, _, _, hA, _, hdist⟩ :=
      core_bfs_bounds G hmin c hc no4 no8 r (fun b _ => h3 b)
    rw [h3 r] at hW0 hA
    exact ⟨by omega, hdist⟩
  let r0 : V := Classical.arbitrary V
  have hr0 := (h16_r r0).1
  have hge16 : ∀ i : Fin 2, 16 ≤ (Finset.univ.filter fun v => c v = i).card := by
    intro i
    fin_cases i
    · change 16 ≤ (Finset.univ.filter fun v => c v = 0).card
      have hcr : c r0 = 0 ∨ c r0 = 1 := by omega
      rcases hcr with h0 | h1
      · rwa [h0] at hr0
      · rw [h1] at hr0; omega
    · change 16 ≤ (Finset.univ.filter fun v => c v = 1).card
      have hcr : c r0 = 0 ∨ c r0 = 1 := by omega
      rcases hcr with h0 | h1
      · rw [h0] at hr0; omega
      · rwa [h1] at hr0
  have h32 : 32 ≤ Fintype.card V := by
    have hpart : (Finset.univ.filter fun v => c v = 0).card +
        (Finset.univ.filter fun v => c v = 1).card = Fintype.card V := by
      have hu : (Finset.univ.filter fun v => c v = 0) ∪
          (Finset.univ.filter fun v => c v = 1) = Finset.univ := by
        ext v
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        omega
      have hdj : Disjoint (Finset.univ.filter fun v => c v = 0)
          (Finset.univ.filter fun v => c v = 1) := by
        rw [Finset.disjoint_left]
        intro v h0 h1
        have a0 := (mem_filter.mp h0).2
        have a1 := (mem_filter.mp h1).2
        omega
      rw [← card_union_of_disjoint hdj, hu, card_univ]
    have h0 := hge16 0
    have h1 := hge16 1
    omega
  exact ⟨hbal, hge16, h32, fun r => (h16_r r).2⟩
theorem bipartite_noncubic_indep_thirty_three
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hind : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (c : V → Fin 2) (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (r : V) (hr : 4 ≤ G.degree r) :
    19 ≤ (Finset.univ.filter fun v => c v = c r).card ∧
    33 ≤ Fintype.card V ∧
    (5 ≤ G.degree r → 36 ≤ Fintype.card V) ∧
    3 * G.degree r + 6 ≤ Fintype.card V ∧
    (∃ z : V, c z = c r ∧ ∀ p : G.Walk r z, 4 ≤ p.length) := by
  have hr1 : ∀ b : V, G.Adj r b → G.degree b = 3 := by
    intro b hrb
    rcases hind hrb with h | h
    · omega
    · exact h
  obtain ⟨l3, l4, hW0, hV, h2d3, h2d4, hA, hB, hdist⟩ :=
    core_bfs_bounds G hmin c hc no4 no8 r hr1
  refine ⟨?_, ?_, ?_, ?_, hdist⟩
  · by_cases hd4 : G.degree r = 4
    · rw [hd4] at hW0 hA; omega
    · omega
  · by_cases hd4 : G.degree r = 4
    · rw [hd4] at hV hB; omega
    · omega
  · intro h5; omega
  · by_cases hd4 : G.degree r = 4
    · rw [hd4] at hV hB ⊢; omega
    · omega
end W2BipIndepC8

namespace W2CubicC8Bounds
open SimpleGraph Finset
open List (nodup_cons not_mem_nil nodup_nil)
section Helpers
variable {V : Type*} {G : SimpleGraph V}
private lemma nodup4 {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    [a, b, c, d].Nodup := by
  simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
private lemma nodup5 {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩
private lemma nodup6 {a b c d e f : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    [a, b, c, d, e, f].Nodup := by
  simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩
private lemma nodup7 {a b c d e f g : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g)
    (hde : d ≠ e) (hdf : d ≠ f) (hdg : d ≠ g)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    [a, b, c, d, e, f, g].Nodup := by
  simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hab, hac, had, hae, haf, hag⟩, ⟨hbc, hbd, hbe, hbf, hbg⟩,
    ⟨hcd, hce, hcf, hcg⟩, ⟨hde, hdf, hdg⟩, ⟨hef, heg⟩, hfg⟩
private lemma nodup8 {a b c d e f g h : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g) (hah : a ≠ h)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g) (hbh : b ≠ h)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hde : d ≠ e) (hdf : d ≠ f) (hdg : d ≠ g) (hdh : d ≠ h)
    (hef : e ≠ f) (heg : e ≠ g) (heh : e ≠ h)
    (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    [a, b, c, d, e, f, g, h].Nodup := by
  simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hab, hac, had, hae, haf, hag, hah⟩,
    ⟨hbc, hbd, hbe, hbf, hbg, hbh⟩,
    ⟨hcd, hce, hcf, hcg, hch⟩,
    ⟨hde, hdf, hdg, hdh⟩,
    ⟨hef, heg, heh⟩,
    ⟨hfg, hfh⟩, hgh⟩
private lemma cycle4 {v0 v1 v2 v3 : V}
    (hnd : [v1, v2, v3, v0].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3 .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma cycle5 {v0 v1 v2 v3 v4 : V}
    (hnd : [v1, v2, v3, v4, v0].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3)
    (e3 : G.Adj v3 v4) (e4 : G.Adj v4 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma cycle6 {v0 v1 v2 v3 v4 v5 : V}
    (hnd : [v1, v2, v3, v4, v5, v0].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3)
    (e3 : G.Adj v3 v4) (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 .nil))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma cycle7 {v0 v1 v2 v3 v4 v5 v6 : V}
    (hnd : [v1, v2, v3, v4, v5, v6, v0].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 7 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3
    (.cons e4 (.cons e5 (.cons e6 .nil)))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma cycle8 {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : [v1, v2, v3, v4, v5, v6, v7, v0].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3
    (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma c4_free_of_no_c4
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {a b c d : V}
    (e0 : G.Adj a b) (e1 : G.Adj b c) (e2 : G.Adj c d) (e3 : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra h
  have hac : a ≠ c := fun eq => h (Or.inl eq)
  have hbd : b ≠ d := fun eq => h (Or.inr eq)
  exact no4 (cycle4
    (nodup4 (G.ne_of_adj e1) hbd (G.ne_of_adj e0).symm
      (G.ne_of_adj e2) hac.symm (G.ne_of_adj e3))
    e0 e1 e2 e3)
private lemma cubic_even_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h3 : ∀ v : V, G.degree v = 3) :
    2 ∣ Fintype.card V := by
  have hhs := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [h3, mul_comm]
  rw [hsum] at hhs
  omega
private lemma double_count_adj [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hL : ∑ a ∈ A, (G.neighborFinset a ∩ B).card =
      ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter]
    congr 1
    ext b
    simp [mem_neighborFinset, and_comm]
  have hR : ∑ b ∈ B, (G.neighborFinset b ∩ A).card =
      ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    refine sum_congr rfl fun b _ => ?_
    rw [← card_filter]
    congr 1
    ext a
    simp [mem_neighborFinset, adj_comm, and_comm]
  rw [hL, hR, sum_comm]
private lemma even_sum_deg_induced [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) :
    Even (∑ u ∈ S, (G.neighborFinset u ∩ S).card) := by
  classical
  let H : SimpleGraph S := G.induce (S : Set V)
  have hhs := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : S, H.degree u = (G.neighborFinset u.1 ∩ S).card := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (w : S) _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      exact mem_inter.mpr ⟨(mem_neighborFinset G u.1 w.1).2 hw, w.2⟩
    · intro w1 _ w2 _ heq
      exact Subtype.ext heq
    · intro w hw
      obtain ⟨hwN, hwS⟩ := mem_inter.mp hw
      exact ⟨⟨w, hwS⟩, (mem_neighborFinset H u ⟨w, hwS⟩).2 ((mem_neighborFinset G u.1 w).1 hwN), rfl⟩
  have hsum : ∑ u ∈ S, (G.neighborFinset u ∩ S).card = ∑ u : S, H.degree u := by
    rw [← Finset.sum_attach S]
    refine sum_congr rfl fun u _ => (hdeg u).symm
  rw [hsum, hhs]
  exact even_two_mul _
private lemma walk_ge_four {u v : V}
    (huv : u ≠ v) (h1 : ¬ G.Adj u v)
    (h2 : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v))
    (h3 : ∀ w1 w2 : V, ¬ (G.Adj u w1 ∧ G.Adj w1 w2 ∧ G.Adj w2 v)) :
    ∀ p : G.Walk u v, 4 ≤ p.length := by
  intro p
  match p with
  | .nil => exact False.elim (huv rfl)
  | .cons e0 .nil => exact False.elim (h1 e0)
  | .cons e0 (.cons e1 .nil) => exact False.elim (h2 _ ⟨e0, e1⟩)
  | .cons e0 (.cons e1 (.cons e2 .nil)) => exact False.elim (h3 _ _ ⟨e0, e1, e2⟩)
  | .cons _ (.cons _ (.cons _ (.cons _ q))) =>
    simp only [Walk.length_cons]
    omega
private lemma extract_c5
    (hc5 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) :
    ∃ c : Fin 5 → V, Function.Injective c ∧ ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) := by
  obtain ⟨v0, w, hcyc, hlen⟩ := hc5
  match w with
  | .cons (v := v1) e0 (.cons (v := v2) e1 (.cons (v := v3) e2
      (.cons (v := v4) e3 (.cons e4 .nil)))) =>
    have hnd : [v1, v2, v3, v4, v0].Nodup := hcyc.support_nodup
    let c : Fin 5 → V := ![v0, v1, v2, v3, v4]
    have hperm : [v1, v2, v3, v4, v0].Perm [v0, v1, v2, v3, v4] :=
      List.perm_append_singleton v0 [v1, v2, v3, v4]
    have hnd_full : [v0, v1, v2, v3, v4].Nodup := hperm.nodup_iff.mp hnd
    simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
      not_or, not_false_eq_true, and_true, or_false] at hnd_full
    obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd_full
    refine ⟨c, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢ <;>
        first | exact False.elim (h01 hij) | exact False.elim (h01 hij.symm)
              | exact False.elim (h02 hij) | exact False.elim (h02 hij.symm)
              | exact False.elim (h03 hij) | exact False.elim (h03 hij.symm)
              | exact False.elim (h04 hij) | exact False.elim (h04 hij.symm)
              | exact False.elim (h12 hij) | exact False.elim (h12 hij.symm)
              | exact False.elim (h13 hij) | exact False.elim (h13 hij.symm)
              | exact False.elim (h14 hij) | exact False.elim (h14 hij.symm)
              | exact False.elim (h23 hij) | exact False.elim (h23 hij.symm)
              | exact False.elim (h24 hij) | exact False.elim (h24 hij.symm)
              | exact False.elim (h34 hij) | exact False.elim (h34 hij.symm)
    · intro i
      fin_cases i <;> simpa [c]
  | .nil => simp at hlen
  | .cons _ .nil => simp at hlen
  | .cons _ (.cons _ .nil) => simp at hlen
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hlen
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))) => simp at hlen
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => simp at hlen
private lemma fin5_adj_cases (i j : Fin 5) :
    j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
  fin_cases i <;> fin_cases j <;> decide
private lemma fin5_not_dist2_pair (t j : Fin 5)
    (h1 : j ≠ t + 2 ∧ j ≠ t + 3)
    (h2 : j ≠ t + 2 + 2 ∧ j ≠ t + 2 + 3) : j = t + 1 := by
  revert h1 h2; fin_cases t <;> fin_cases j <;> decide
private lemma fin5_pair_has_dist2 (t1 t2 : Fin 5) :
    ∃ i ∈ ({t1, t1 + 2} : Finset (Fin 5)), ∃ j ∈ ({t2, t2 + 2} : Finset (Fin 5)),
      j = i + 2 ∨ j = i + 3 := by
  fin_cases t1 <;> fin_cases t2 <;> decide
private lemma fin5_no_adj_card_le_two (S : Finset (Fin 5))
    (h : ∀ i ∈ S, i + 1 ∉ S) : S.card ≤ 2 := by
  revert S h; decide
private lemma fin5_no_adj_eq_pair (S : Finset (Fin 5))
    (h : ∀ i ∈ S, i + 1 ∉ S) (hc : S.card = 2) :
    ∃ t : Fin 5, S = {t, t + 2} := by
  revert S h hc; decide
private lemma fin5_no_dist2_card_le_two (S : Finset (Fin 5))
    (h : ∀ i ∈ S, ∀ j ∈ S, j ≠ i + 2 ∧ j ≠ i + 3) : S.card ≤ 2 := by
  revert S h; decide
end Helpers
section TriangleBound
theorem cubic_tri_sixteen_of_no_c4_c8
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ v : V, G.degree v = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) :
    16 ≤ Fintype.card V := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  have h_ab : a ≠ b := G.ne_of_adj hab
  have h_bc : b ≠ c := G.ne_of_adj hbc
  have h_ca : c ≠ a := G.ne_of_adj hca
  let T : Finset V := {a, b, c}
  have hT_card : T.card = 3 := by
    simp [T, h_ab, h_bc, h_ca.symm]
  have hex_a : ∃ a1 : V, G.Adj a a1 ∧ a1 ∉ T := by
    have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (mem_neighborFinset G a b).2 hab
      · rw [hx]; exact (mem_neighborFinset G a c).2 hca.symm
    have hcard : (G.neighborFinset a \ {b, c}).card = 1 := by
      rw [card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, h3 a, card_pair h_bc]
    obtain ⟨a1, ha1⟩ := card_eq_one.mp hcard
    have hm : a1 ∈ G.neighborFinset a \ {b, c} := ha1 ▸ mem_singleton_self a1
    obtain ⟨hN, hnot⟩ := mem_sdiff.mp hm
    have hadj : G.Adj a a1 := (mem_neighborFinset G a a1).1 hN
    refine ⟨a1, hadj, ?_⟩
    simp only [T, mem_insert, mem_singleton, not_or]
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨(G.ne_of_adj hadj).symm, hnot.1, hnot.2⟩
  have hex_b : ∃ b1 : V, G.Adj b b1 ∧ b1 ∉ T := by
    have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset b := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (mem_neighborFinset G b a).2 hab.symm
      · rw [hx]; exact (mem_neighborFinset G b c).2 hbc
    have hcard : (G.neighborFinset b \ {a, c}).card = 1 := by
      rw [card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, h3 b, card_pair h_ca.symm]
    obtain ⟨b1, hb1⟩ := card_eq_one.mp hcard
    have hm : b1 ∈ G.neighborFinset b \ {a, c} := hb1 ▸ mem_singleton_self b1
    obtain ⟨hN, hnot⟩ := mem_sdiff.mp hm
    have hadj : G.Adj b b1 := (mem_neighborFinset G b b1).1 hN
    refine ⟨b1, hadj, ?_⟩
    simp only [T, mem_insert, mem_singleton, not_or]
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨hnot.1, (G.ne_of_adj hadj).symm, hnot.2⟩
  have hex_c : ∃ c1 : V, G.Adj c c1 ∧ c1 ∉ T := by
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset c := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (mem_neighborFinset G c a).2 hca
      · rw [hx]; exact (mem_neighborFinset G c b).2 hbc.symm
    have hcard : (G.neighborFinset c \ {a, b}).card = 1 := by
      rw [card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, h3 c, card_pair h_ab]
    obtain ⟨c1, hc1⟩ := card_eq_one.mp hcard
    have hm : c1 ∈ G.neighborFinset c \ {a, b} := hc1 ▸ mem_singleton_self c1
    obtain ⟨hN, hnot⟩ := mem_sdiff.mp hm
    have hadj : G.Adj c c1 := (mem_neighborFinset G c c1).1 hN
    refine ⟨c1, hadj, ?_⟩
    simp only [T, mem_insert, mem_singleton, not_or]
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨hnot.1, hnot.2, (G.ne_of_adj hadj).symm⟩
  obtain ⟨a1, haa1, ha1T⟩ := hex_a
  obtain ⟨b1, hbb1, hb1T⟩ := hex_b
  obtain ⟨c1, hcc1, hc1T⟩ := hex_c
  have hNa : G.neighborFinset a = {b, c, a1} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact (mem_neighborFinset G a b).2 hab
      · rw [hx]; exact (mem_neighborFinset G a c).2 hca.symm
      · rw [hx]; exact (mem_neighborFinset G a a1).2 haa1
    · rw [card_neighborFinset_eq_degree, h3 a]
      have ha1b : b ≠ a1 := fun eq => ha1T (by simp [T, ← eq])
      have ha1c : c ≠ a1 := fun eq => ha1T (by simp [T, ← eq])
      have hcard3 : ({b, c, a1} : Finset V).card = 3 := by simp [h_bc, ha1b, ha1c]
      omega
  have hNb : G.neighborFinset b = {a, c, b1} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact (mem_neighborFinset G b a).2 hab.symm
      · rw [hx]; exact (mem_neighborFinset G b c).2 hbc
      · rw [hx]; exact (mem_neighborFinset G b b1).2 hbb1
    · rw [card_neighborFinset_eq_degree, h3 b]
      have hb1a : a ≠ b1 := fun eq => hb1T (by simp [T, ← eq])
      have hb1c : c ≠ b1 := fun eq => hb1T (by simp [T, ← eq])
      have hcard3 : ({a, c, b1} : Finset V).card = 3 := by simp [h_ca.symm, hb1a, hb1c]
      omega
  have hNc : G.neighborFinset c = {a, b, c1} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact (mem_neighborFinset G c a).2 hca
      · rw [hx]; exact (mem_neighborFinset G c b).2 hbc.symm
      · rw [hx]; exact (mem_neighborFinset G c c1).2 hcc1
    · rw [card_neighborFinset_eq_degree, h3 c]
      have hc1a : a ≠ c1 := fun eq => hc1T (by simp [T, ← eq])
      have hc1b : b ≠ c1 := fun eq => hc1T (by simp [T, ← eq])
      have hcard3 : ({a, b, c1} : Finset V).card = 3 := by simp [h_ab, hc1a, hc1b]
      omega
  have ha1b1 : a1 ≠ b1 := by
    intro eq; subst eq
    rcases c4_free_of_no_c4 no4 haa1 hbb1.symm hbc hca with h | h
    · exact h_ab h
    · exact ha1T (by simp [T, h])
  have hb1c1 : b1 ≠ c1 := by
    intro eq; subst eq
    rcases c4_free_of_no_c4 no4 hbb1 hcc1.symm hca hab with h | h
    · exact h_bc h
    · exact hb1T (by simp [T, h])
  have hc1a1 : c1 ≠ a1 := by
    intro eq; subst eq
    rcases c4_free_of_no_c4 no4 hcc1 haa1.symm hab hbc with h | h
    · exact h_ca h
    · exact hc1T (by simp [T, h])
  have hna1b1 : ¬ G.Adj a1 b1 := by
    intro hadj
    rcases c4_free_of_no_c4 no4 haa1 hadj hbb1.symm hab.symm with h | h
    · exact hb1T (by simp [T, ← h])
    · exact ha1T (by simp [T, h])
  have hnb1c1 : ¬ G.Adj b1 c1 := by
    intro hadj
    rcases c4_free_of_no_c4 no4 hbb1 hadj hcc1.symm hbc.symm with h | h
    · exact hc1T (by simp [T, ← h])
    · exact hb1T (by simp [T, h])
  have hnc1a1 : ¬ G.Adj c1 a1 := by
    intro hadj
    rcases c4_free_of_no_c4 no4 hcc1 hadj haa1.symm hca.symm with h | h
    · exact ha1T (by simp [T, ← h])
    · exact hc1T (by simp [T, h])
  let L1 : Finset V := {a1, b1, c1}
  have hL1_card : L1.card = 3 := by
    simp [L1, ha1b1, hb1c1, hc1a1.symm]
  have hT_L1_disj : Disjoint T L1 := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [L1, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTL1_card : (T ∪ L1).card = 6 := by
    rw [card_union_of_disjoint hT_L1_disj, hT_card, hL1_card]
  let L2 : Finset V := (univ \ (T ∪ L1)).filter fun x => (G.neighborFinset x ∩ L1).Nonempty
  let L3 : Finset V := univ \ (T ∪ L1 ∪ L2)
  have hTL1_L2_disj : Disjoint (T ∪ L1) L2 := by
    rw [Finset.disjoint_right]
    intro x hx
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hTL12_L3_disj : Disjoint (T ∪ L1 ∪ L2) L3 := disjoint_sdiff
  have huniv : T ∪ L1 ∪ L2 ∪ L3 = univ := by
    ext x; simp [L3]
  have hcardV : Fintype.card V = 6 + L2.card + L3.card := by
    have h1 : (T ∪ L1 ∪ L2 ∪ L3).card = Fintype.card V := by rw [huniv, card_univ]
    rw [card_union_of_disjoint hTL12_L3_disj, card_union_of_disjoint hTL1_L2_disj, hTL1_card] at h1
    omega
  have hno_adj_T : ∀ w : V, w ∉ T ∪ L1 → ∀ t ∈ T, ¬ G.Adj w t := by
    intro w hw t ht hadj
    have htw : w ∈ G.neighborFinset t := (mem_neighborFinset G t w).2 hadj.symm
    simp only [T, mem_insert, mem_singleton] at ht
    rcases ht with ht | ht | ht
    · rw [ht, hNa] at htw
      apply hw; simp only [T, L1, mem_union, mem_insert, mem_singleton] at htw ⊢; tauto
    · rw [ht, hNb] at htw
      apply hw; simp only [T, L1, mem_union, mem_insert, mem_singleton] at htw ⊢; tauto
    · rw [ht, hNc] at htw
      apply hw; simp only [T, L1, mem_union, mem_insert, mem_singleton] at htw ⊢; tauto
  have hL1_deg_L2 : ∀ x1 ∈ L1, (G.neighborFinset x1 ∩ L2).card = 2 := by
    intro x1 hx1
    have hsub_eq : ∀ t ∈ T, (∀ y ∈ T ∪ L1, G.Adj x1 y → y = t) →
        G.neighborFinset x1 ∩ L2 = (G.neighborFinset x1).erase t := by
      intro t htT huniq
      ext w
      simp only [mem_inter, mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨hw, hw2⟩
        refine ⟨?_, hw⟩
        intro hwt
        exact (mem_sdiff.mp (mem_filter.mp hw2).1).2 (hwt ▸ mem_union_left L1 htT)
      · rintro ⟨hwt, hw⟩
        refine ⟨hw, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, ?_⟩,
          ⟨x1, mem_inter.mpr ⟨(mem_neighborFinset G w x1).2 hw.symm, hx1⟩⟩⟩⟩
        intro hwTL1
        exact hwt (huniq w hwTL1 hw)
    simp only [L1, mem_insert, mem_singleton] at hx1
    rcases hx1 with hx1 | hx1 | hx1
    · rw [hsub_eq a (by simp [T]), hx1]
      · rw [card_erase_of_mem ((mem_neighborFinset G a1 a).2 haa1.symm), card_neighborFinset_eq_degree, h3 a1]
      · intro y hy hadj
        rw [hx1] at hadj
        simp only [T, L1, mem_union, mem_insert, mem_singleton] at hy
        rcases hy with (hy | hy | hy) | (hy | hy | hy)
        · exact hy
        · rw [hy] at hadj
          have : a1 ∈ G.neighborFinset b := (mem_neighborFinset G b a1).2 hadj.symm
          rw [hNb] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · exact False.elim (ha1T (by simp [T, h]))
          · exact False.elim (ha1T (by simp [T, h]))
          · exact False.elim (ha1b1 h)
        · rw [hy] at hadj
          have : a1 ∈ G.neighborFinset c := (mem_neighborFinset G c a1).2 hadj.symm
          rw [hNc] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · exact False.elim (ha1T (by simp [T, h]))
          · exact False.elim (ha1T (by simp [T, h]))
          · exact False.elim (hc1a1 h.symm)
        · rw [hy] at hadj; exact False.elim (G.loopless.irrefl a1 hadj)
        · rw [hy] at hadj; exact False.elim (hna1b1 hadj)
        · rw [hy] at hadj; exact False.elim (hnc1a1 hadj.symm)
    · rw [hsub_eq b (by simp [T]), hx1]
      · rw [card_erase_of_mem ((mem_neighborFinset G b1 b).2 hbb1.symm), card_neighborFinset_eq_degree, h3 b1]
      · intro y hy hadj
        rw [hx1] at hadj
        simp only [T, L1, mem_union, mem_insert, mem_singleton] at hy
        rcases hy with (hy | hy | hy) | (hy | hy | hy)
        · rw [hy] at hadj
          have : b1 ∈ G.neighborFinset a := (mem_neighborFinset G a b1).2 hadj.symm
          rw [hNa] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · exact False.elim (hb1T (by simp [T, h]))
          · exact False.elim (hb1T (by simp [T, h]))
          · exact False.elim (ha1b1 h.symm)
        · exact hy
        · rw [hy] at hadj
          have : b1 ∈ G.neighborFinset c := (mem_neighborFinset G c b1).2 hadj.symm
          rw [hNc] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · exact False.elim (hb1T (by simp [T, h]))
          · exact False.elim (hb1T (by simp [T, h]))
          · exact False.elim (hb1c1 h)
        · rw [hy] at hadj; exact False.elim (hna1b1 hadj.symm)
        · rw [hy] at hadj; exact False.elim (G.loopless.irrefl b1 hadj)
        · rw [hy] at hadj; exact False.elim (hnb1c1 hadj)
    · rw [hsub_eq c (by simp [T]), hx1]
      · rw [card_erase_of_mem ((mem_neighborFinset G c1 c).2 hcc1.symm), card_neighborFinset_eq_degree, h3 c1]
      · intro y hy hadj
        rw [hx1] at hadj
        simp only [T, L1, mem_union, mem_insert, mem_singleton] at hy
        rcases hy with (hy | hy | hy) | (hy | hy | hy)
        · rw [hy] at hadj
          have : c1 ∈ G.neighborFinset a := (mem_neighborFinset G a c1).2 hadj.symm
          rw [hNa] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · exact False.elim (hc1T (by simp [T, h]))
          · exact False.elim (hc1T (by simp [T, h]))
          · exact False.elim (hc1a1 h)
        · rw [hy] at hadj
          have : c1 ∈ G.neighborFinset b := (mem_neighborFinset G b c1).2 hadj.symm
          rw [hNb] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · exact False.elim (hc1T (by simp [T, h]))
          · exact False.elim (hc1T (by simp [T, h]))
          · exact False.elim (hb1c1 h.symm)
        · exact hy
        · rw [hy] at hadj; exact False.elim (hnc1a1 hadj)
        · rw [hy] at hadj; exact False.elim (hnb1c1 hadj.symm)
        · rw [hy] at hadj; exact False.elim (G.loopless.irrefl c1 hadj)
  have hsum_L2_L1 : ∑ u ∈ L2, (G.neighborFinset u ∩ L1).card = 6 := by
    rw [double_count_adj L2 L1, sum_congr rfl hL1_deg_L2, sum_const, smul_eq_mul, hL1_card]
  have hL1_tri : ∀ x1 ∈ L1, ∀ y1 ∈ L1, x1 ≠ y1 →
      ∃ (tx ty tz z1 : V), tx ∈ T ∧ ty ∈ T ∧ tz ∈ T ∧ z1 ∈ L1 ∧
        tx ≠ ty ∧ tx ≠ tz ∧ ty ≠ tz ∧ z1 ≠ x1 ∧ z1 ≠ y1 ∧
        G.Adj tx x1 ∧ G.Adj ty y1 ∧ G.Adj tz z1 ∧
        G.Adj tx ty ∧ G.Adj ty tz ∧ G.Adj tz tx := by
    intro x1 hx1 y1 hy1 hxy
    simp only [L1, mem_insert, mem_singleton] at hx1 hy1
    rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact ⟨a, b, c, c1, by simp [T], by simp [T], by simp [T], by simp [L1],
        h_ab, h_ca.symm, h_bc, hc1a1, hb1c1.symm, haa1, hbb1, hcc1, hab, hbc, hca⟩
    · exact ⟨a, c, b, b1, by simp [T], by simp [T], by simp [T], by simp [L1],
        h_ca.symm, h_ab, h_bc.symm, ha1b1.symm, hb1c1, haa1, hcc1, hbb1, hca.symm, hbc.symm, hab.symm⟩
    · exact ⟨b, a, c, c1, by simp [T], by simp [T], by simp [T], by simp [L1],
        h_ab.symm, h_bc, h_ca.symm, hb1c1.symm, hc1a1, hbb1, haa1, hcc1, hab.symm, hca.symm, hbc.symm⟩
    · exact False.elim (hxy rfl)
    · exact ⟨b, c, a, a1, by simp [T], by simp [T], by simp [T], by simp [L1],
        h_bc, h_ab.symm, h_ca, ha1b1, hc1a1.symm, hbb1, hcc1, haa1, hbc, hca, hab⟩
    · exact ⟨c, a, b, b1, by simp [T], by simp [T], by simp [T], by simp [L1],
        h_ca, h_bc.symm, h_ab, hb1c1, ha1b1.symm, hcc1, haa1, hbb1, hca, hab, hbc⟩
    · exact ⟨c, b, a, a1, by simp [T], by simp [T], by simp [T], by simp [L1],
        h_bc.symm, h_ca, h_ab.symm, hc1a1.symm, ha1b1, hcc1, hbb1, haa1, hbc.symm, hab.symm, hca.symm⟩
    · exact False.elim (hxy rfl)
  let S : Finset V := L2.filter fun u => 2 ≤ (G.neighborFinset u ∩ L1).card
  have hS_card : S.card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    by_contra hxy
    obtain ⟨hx2, hxd⟩ := mem_filter.mp hx
    obtain ⟨hy2, hyd⟩ := mem_filter.mp hy
    have hxnot : x ∉ T ∪ L1 := (mem_sdiff.mp (mem_filter.mp hx2).1).2
    have hynot : y ∉ T ∪ L1 := (mem_sdiff.mp (mem_filter.mp hy2).1).2
    have hinter_ne : ((G.neighborFinset x ∩ L1) ∩ (G.neighborFinset y ∩ L1)).Nonempty := by
      rw [← card_pos]
      have hu : ((G.neighborFinset x ∩ L1) ∪ (G.neighborFinset y ∩ L1)).card ≤ 3 := by
        calc ((G.neighborFinset x ∩ L1) ∪ (G.neighborFinset y ∩ L1)).card
            ≤ L1.card := card_le_card (union_subset inter_subset_right inter_subset_right)
          _ = 3 := hL1_card
      have := card_union_add_card_inter (G.neighborFinset x ∩ L1) (G.neighborFinset y ∩ L1)
      omega
    obtain ⟨p, hp⟩ := hinter_ne
    have hpx : G.Adj x p := (mem_neighborFinset G x p).1 (mem_inter.mp (mem_inter.mp hp).1).1
    have hpy : G.Adj y p := (mem_neighborFinset G y p).1 (mem_inter.mp (mem_inter.mp hp).2).1
    have hpL1 : p ∈ L1 := (mem_inter.mp (mem_inter.mp hp).1).2
    have hxq_ne : ((G.neighborFinset x ∩ L1).erase p).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_inter.mp hp).1]; omega
    have hyr_ne : ((G.neighborFinset y ∩ L1).erase p).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_inter.mp hp).2]; omega
    obtain ⟨q, hq⟩ := hxq_ne
    obtain ⟨r, hr⟩ := hyr_ne
    have hqp : q ≠ p := (mem_erase.mp hq).1
    have hrp : r ≠ p := (mem_erase.mp hr).1
    have hxq : G.Adj x q := (mem_neighborFinset G x q).1 (mem_inter.mp (mem_erase.mp hq).2).1
    have hqL1 : q ∈ L1 := (mem_inter.mp (mem_erase.mp hq).2).2
    have hyr : G.Adj y r := (mem_neighborFinset G y r).1 (mem_inter.mp (mem_erase.mp hr).2).1
    have hrL1 : r ∈ L1 := (mem_inter.mp (mem_erase.mp hr).2).2
    by_cases hqr : q = r
    · subst hqr
      rcases c4_free_of_no_c4 no4 hpx.symm hxq hyr.symm hpy with h | h
      · exact hqp h.symm
      · exact hxy h
    · obtain ⟨tp, tq, tr, z1, htpT, htqT, htrT, hz1L1, htpq, htpr, htqr, hz1p, hz1q,
        htpp, htqq, htrz, he_pq, he_qr, he_rp⟩ := hL1_tri p hpL1 q hqL1 hqp.symm
      have hrz1 : r = z1 := by
        simp only [L1, mem_insert, mem_singleton] at hpL1 hqL1 hrL1 hz1L1
        rcases hpL1 with rfl | rfl | rfl <;> rcases hqL1 with rfl | rfl | rfl <;>
          rcases hrL1 with rfl | rfl | rfl <;> rcases hz1L1 with rfl | rfl | rfl <;>
          first | rfl | exact False.elim (hqp rfl) | exact False.elim (hrp rfl)
                | exact False.elim (hqr rfl) | exact False.elim (hz1p rfl)
                | exact False.elim (hz1q rfl)
      subst hrz1
      have hdisj : ∀ t ∈ T, ∀ l ∈ L1, t ≠ l := fun t ht l hl eq =>
        Finset.disjoint_left.mp hT_L1_disj ht (eq ▸ hl)
      have hx_ne : ∀ z ∈ T ∪ L1, x ≠ z := fun z hz eq => hxnot (eq ▸ hz)
      have hy_ne : ∀ z ∈ T ∪ L1, y ≠ z := fun z hz eq => hynot (eq ▸ hz)
      exact no8 (cycle8
        (nodup8
          (hdisj tq htqT q hqL1) (hx_ne tq (mem_union_left L1 htqT)).symm
          (hdisj tq htqT p hpL1) (hy_ne tq (mem_union_left L1 htqT)).symm
          (hdisj tq htqT r hrL1) htqr htpq.symm
          (hx_ne q (mem_union_right T hqL1)).symm hqp (hy_ne q (mem_union_right T hqL1)).symm
          hqr (hdisj tr htrT q hqL1).symm (hdisj tp htpT q hqL1).symm
          (hx_ne p (mem_union_right T hpL1)) hxy (hx_ne r (mem_union_right T hrL1))
          (hx_ne tr (mem_union_left L1 htrT)) (hx_ne tp (mem_union_left L1 htpT))
          (hy_ne p (mem_union_right T hpL1)).symm hrp.symm
          (hdisj tr htrT p hpL1).symm (hdisj tp htpT p hpL1).symm
          (hy_ne r (mem_union_right T hrL1)) (hy_ne tr (mem_union_left L1 htrT))
          (hy_ne tp (mem_union_left L1 htpT))
          (hdisj tr htrT r hrL1).symm (hdisj tp htpT r hrL1).symm
          htpr.symm)
        he_pq htqq hxq.symm hpx hpy.symm hyr htrz.symm he_rp)
  have hdeg_L2_le_one : ∀ w : V, w ∉ T ∪ L1 → (G.neighborFinset w ∩ L2).card ≤ 1 := by
    intro w hw
    rw [card_le_one]
    intro v1 hv1 v2 hv2
    by_contra hv12
    have hwv1 : G.Adj w v1 := (mem_neighborFinset G w v1).1 (mem_inter.mp hv1).1
    have hwv2 : G.Adj w v2 := (mem_neighborFinset G w v2).1 (mem_inter.mp hv2).1
    have hv1L2 : v1 ∈ L2 := (mem_inter.mp hv1).2
    have hv2L2 : v2 ∈ L2 := (mem_inter.mp hv2).2
    have hv1not : v1 ∉ T ∪ L1 := (mem_sdiff.mp (mem_filter.mp hv1L2).1).2
    have hv2not : v2 ∉ T ∪ L1 := (mem_sdiff.mp (mem_filter.mp hv2L2).1).2
    obtain ⟨x1, hx1⟩ := (mem_filter.mp hv1L2).2
    obtain ⟨y1, hy1⟩ := (mem_filter.mp hv2L2).2
    have hv1x1 : G.Adj v1 x1 := (mem_neighborFinset G v1 x1).1 (mem_inter.mp hx1).1
    have hx1L1 : x1 ∈ L1 := (mem_inter.mp hx1).2
    have hv2y1 : G.Adj v2 y1 := (mem_neighborFinset G v2 y1).1 (mem_inter.mp hy1).1
    have hy1L1 : y1 ∈ L1 := (mem_inter.mp hy1).2
    by_cases hxy1 : x1 = y1
    · subst hxy1
      rcases c4_free_of_no_c4 no4 hwv1 hv1x1 hv2y1.symm hwv2.symm with h | h
      · exact hw (mem_union_right T (h ▸ hx1L1))
      · exact hv12 h
    · obtain ⟨tx, ty, tz, _, htxT, htyT, htzT, _, htxy, htxz, htyz, _, _,
        htxx, htyy, _, _, he_yz, he_zx⟩ := hL1_tri x1 hx1L1 y1 hy1L1 hxy1
      have hdisj : ∀ t ∈ T, ∀ l ∈ L1, t ≠ l := fun t ht l hl eq =>
        Finset.disjoint_left.mp hT_L1_disj ht (eq ▸ hl)
      have hw_ne : ∀ z ∈ T ∪ L1, w ≠ z := fun z hz eq => hw (eq ▸ hz)
      have hv1_ne : ∀ z ∈ T ∪ L1, v1 ≠ z := fun z hz eq => hv1not (eq ▸ hz)
      have hv2_ne : ∀ z ∈ T ∪ L1, v2 ≠ z := fun z hz eq => hv2not (eq ▸ hz)
      exact no8 (cycle8
        (nodup8
          (hv1_ne x1 (mem_union_right T hx1L1)).symm (hw_ne x1 (mem_union_right T hx1L1)).symm
          (hv2_ne x1 (mem_union_right T hx1L1)).symm hxy1
          (hdisj ty htyT x1 hx1L1).symm (hdisj tz htzT x1 hx1L1).symm (hdisj tx htxT x1 hx1L1).symm
          (G.ne_of_adj hwv1).symm hv12 (hv1_ne y1 (mem_union_right T hy1L1))
          (hv1_ne ty (mem_union_left L1 htyT)) (hv1_ne tz (mem_union_left L1 htzT))
          (hv1_ne tx (mem_union_left L1 htxT))
          (G.ne_of_adj hwv2) (hw_ne y1 (mem_union_right T hy1L1))
          (hw_ne ty (mem_union_left L1 htyT)) (hw_ne tz (mem_union_left L1 htzT))
          (hw_ne tx (mem_union_left L1 htxT))
          (hv2_ne y1 (mem_union_right T hy1L1)) (hv2_ne ty (mem_union_left L1 htyT))
          (hv2_ne tz (mem_union_left L1 htzT)) (hv2_ne tx (mem_union_left L1 htxT))
          (hdisj ty htyT y1 hy1L1).symm (hdisj tz htzT y1 hy1L1).symm (hdisj tx htxT y1 hy1L1).symm
          htyz htxy.symm htxz.symm)
        htxx hv1x1.symm hwv1.symm hwv2 hv2y1 htyy.symm he_yz he_zx)
  have hL2_deg_split : ∀ u ∈ L2,
      (G.neighborFinset u ∩ L1).card + (G.neighborFinset u ∩ L2).card +
      (G.neighborFinset u ∩ L3).card = 3 := by
    intro u hu
    have hunot : u ∉ T ∪ L1 := (mem_sdiff.mp (mem_filter.mp hu).1).2
    have hdisjT : G.neighborFinset u ∩ T = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro t ht
      exact hno_adj_T u hunot t (mem_inter.mp ht).2 ((mem_neighborFinset G u t).1 (mem_inter.mp ht).1)
    have hsub : G.neighborFinset u ⊆ L1 ∪ L2 ∪ L3 := by
      intro w hw
      have hwU : w ∈ T ∪ L1 ∪ L2 ∪ L3 := huniv.symm ▸ mem_univ w
      simp only [mem_union] at hwU ⊢
      rcases hwU with ((hwT | hw1) | hw2) | hw3
      · exfalso
        exact hno_adj_T u hunot w hwT ((mem_neighborFinset G u w).1 hw)
      · exact Or.inl (Or.inl hw1)
      · exact Or.inl (Or.inr hw2)
      · exact Or.inr hw3
    have hd12 : Disjoint L1 L2 := Disjoint.mono_left subset_union_right hTL1_L2_disj
    have hd13 : Disjoint L1 L3 :=
      Disjoint.mono_left (Subset.trans subset_union_right subset_union_left) hTL12_L3_disj
    have hd23 : Disjoint L2 L3 := Disjoint.mono_left subset_union_right hTL12_L3_disj
    have h1 : G.neighborFinset u =
        (G.neighborFinset u ∩ L1) ∪ (G.neighborFinset u ∩ L2) ∪ (G.neighborFinset u ∩ L3) := by
      ext w
      simp only [mem_union, mem_inter]
      constructor
      · intro hw; have := hsub hw; simp only [mem_union] at this; tauto
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    have hcard := congrArg Finset.card h1
    have hd_12 : Disjoint (G.neighborFinset u ∩ L1) (G.neighborFinset u ∩ L2) :=
      Disjoint.mono inter_subset_right inter_subset_right hd12
    have hd_12_3 : Disjoint (G.neighborFinset u ∩ L1 ∪ G.neighborFinset u ∩ L2)
        (G.neighborFinset u ∩ L3) :=
      disjoint_union_left.mpr
        ⟨Disjoint.mono inter_subset_right inter_subset_right hd13,
         Disjoint.mono inter_subset_right inter_subset_right hd23⟩
    rw [card_neighborFinset_eq_degree, h3 u,
      card_union_of_disjoint hd_12_3, card_union_of_disjoint hd_12] at hcard
    omega
  have hsum_L2_L3_le : ∑ u ∈ L2, (G.neighborFinset u ∩ L3).card ≤ L3.card := by
    rw [double_count_adj L2 L3]
    calc ∑ z ∈ L3, (G.neighborFinset z ∩ L2).card
        ≤ ∑ _z ∈ L3, 1 := sum_le_sum fun z hz => hdeg_L2_le_one z (by
          intro hzTL1
          exact (mem_sdiff.mp hz).2 (mem_union_left L2 hzTL1))
      _ = L3.card := by simp
  have hsum_deg_L2_all :
      6 + ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card + ∑ u ∈ L2, (G.neighborFinset u ∩ L3).card =
      3 * L2.card := by
    have h := sum_congr rfl hL2_deg_split
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at h
    rw [hsum_L2_L1] at h
    omega
  have hSc : S.card = 0 ∨ S.card = 1 := by omega
  rcases hSc with hS0 | hS1
  ·
    have hdeg1 : ∀ u ∈ L2, (G.neighborFinset u ∩ L1).card = 1 := by
      intro u hu
      have hge1 : 1 ≤ (G.neighborFinset u ∩ L1).card := card_pos.mpr (mem_filter.mp hu).2
      have hnotS : u ∉ S := by rw [card_eq_zero.mp hS0]; simp
      have hlt2 : ¬ 2 ≤ (G.neighborFinset u ∩ L1).card := fun h => hnotS (mem_filter.mpr ⟨hu, h⟩)
      omega
    have hL2_card : L2.card = 6 := by
      have := sum_congr rfl hdeg1
      rw [hsum_L2_L1, sum_const, smul_eq_mul, mul_one] at this
      omega
    have hsum_L2_le : ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card ≤ 6 := by
      calc ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card
          ≤ ∑ _u ∈ L2, 1 := sum_le_sum fun u hu =>
            hdeg_L2_le_one u (mem_sdiff.mp (mem_filter.mp hu).1).2
        _ = L2.card := by simp
        _ = 6 := hL2_card
    omega
  ·
    obtain ⟨x, hxS⟩ := card_eq_one.mp hS1
    have hx_mem : x ∈ S := hxS ▸ mem_singleton_self x
    have hxL2 : x ∈ L2 := (mem_filter.mp hx_mem).1
    have hxd_ge : 2 ≤ (G.neighborFinset x ∩ L1).card := (mem_filter.mp hx_mem).2
    have hxd_le : (G.neighborFinset x ∩ L1).card ≤ 3 :=
      (card_le_card inter_subset_right).trans hL1_card.le
    have hother1 : ∀ u ∈ L2.erase x, (G.neighborFinset u ∩ L1).card = 1 := by
      intro u hu
      obtain ⟨hux, huL2⟩ := mem_erase.mp hu
      have hge1 : 1 ≤ (G.neighborFinset u ∩ L1).card := card_pos.mpr (mem_filter.mp huL2).2
      have hnotS : u ∉ S := by rw [hxS]; simp [hux]
      have hlt2 : ¬ 2 ≤ (G.neighborFinset u ∩ L1).card := fun h => hnotS (mem_filter.mpr ⟨huL2, h⟩)
      omega
    have hL2_rel : (G.neighborFinset x ∩ L1).card + (L2.card - 1) = 6 := by
      have hsp := add_sum_erase L2 (fun u => (G.neighborFinset u ∩ L1).card) hxL2
      rw [hsum_L2_L1, sum_congr rfl hother1, sum_const, smul_eq_mul, mul_one,
        card_erase_of_mem hxL2] at hsp
      omega
    have hxd_cases : (G.neighborFinset x ∩ L1).card = 2 ∨ (G.neighborFinset x ∩ L1).card = 3 := by
      omega
    rcases hxd_cases with hxd2 | hxd3
    ·
      have hL2_card : L2.card = 5 := by
        have hpos : 1 ≤ L2.card := card_pos.mpr ⟨x, hxL2⟩
        omega
      have hsum_L2_le5 : ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card ≤ 5 := by
        calc ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card
            ≤ ∑ _u ∈ L2, 1 := sum_le_sum fun u hu =>
              hdeg_L2_le_one u (mem_sdiff.mp (mem_filter.mp hu).1).2
          _ = L2.card := by simp
          _ = 5 := hL2_card
      obtain ⟨k, hk⟩ := even_sum_deg_induced (G := G) L2
      omega
    ·
      have hL2_card : L2.card = 4 := by
        have hpos : 1 ≤ L2.card := card_pos.mpr ⟨x, hxL2⟩
        omega
      have hx_all_L1 : G.neighborFinset x ∩ L1 = L1 :=
        eq_of_subset_of_card_le inter_subset_right (by rw [hxd3, hL1_card])
      have hx_adj_L1 : ∀ l ∈ L1, G.Adj x l := fun l hl =>
        (mem_neighborFinset G x l).1 (mem_inter.mp (hx_all_L1.symm ▸ hl)).1
      have hL2_indep : ∀ u ∈ L2, (G.neighborFinset u ∩ L2).card = 0 := by
        intro u hu
        by_cases hux : u = x
        · rw [hux]
          have := hL2_deg_split x hxL2
          omega
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv
          have huv : G.Adj u v := (mem_neighborFinset G u v).1 (mem_inter.mp hv).1
          have hvL2 : v ∈ L2 := (mem_inter.mp hv).2
          have hvx : v ≠ x := by
            intro eq
            have h1 := hL2_deg_split x hxL2
            have h2 : 1 ≤ (G.neighborFinset x ∩ L2).card :=
              card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset G x u).2 (eq ▸ huv).symm, hu⟩⟩
            omega
          obtain ⟨x1, hx1⟩ := (mem_filter.mp hu).2
          obtain ⟨y1, hy1⟩ := (mem_filter.mp hvL2).2
          have hux1 : G.Adj u x1 := (mem_neighborFinset G u x1).1 (mem_inter.mp hx1).1
          have hx1L1 : x1 ∈ L1 := (mem_inter.mp hx1).2
          have hvy1 : G.Adj v y1 := (mem_neighborFinset G v y1).1 (mem_inter.mp hy1).1
          have hy1L1 : y1 ∈ L1 := (mem_inter.mp hy1).2
          have hxy1 : x1 ≠ y1 := by
            intro eq; subst eq
            have hsub : ({x, u, v} : Finset V) ⊆ G.neighborFinset x1 ∩ L2 := by
              intro w hw
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with hw | hw | hw
              · rw [hw]; exact mem_inter.mpr ⟨(mem_neighborFinset G x1 x).2 (hx_adj_L1 x1 hx1L1).symm, hxL2⟩
              · rw [hw]; exact mem_inter.mpr ⟨(mem_neighborFinset G x1 u).2 hux1.symm, hu⟩
              · rw [hw]; exact mem_inter.mpr ⟨(mem_neighborFinset G x1 v).2 hvy1.symm, hvL2⟩
            have h3c : ({x, u, v} : Finset V).card = 3 := by
              simp [Ne.symm hux, Ne.symm hvx, G.ne_of_adj huv]
            have := card_le_card hsub
            rw [h3c, hL1_deg_L2 x1 hx1L1] at this
            omega
          obtain ⟨tx, _, tz, z1, htxT, _, htzT, hz1L1, _, htxz, _, hz1x, hz1y,
            htxx, htyy, htzz, _, _, he_zx⟩ := hL1_tri x1 hx1L1 y1 hy1L1 hxy1
          have hdisj : ∀ t ∈ T, ∀ l ∈ L1, t ≠ l := fun t ht l hl eq =>
            Finset.disjoint_left.mp hT_L1_disj ht (eq ▸ hl)
          have hu_ne : ∀ z ∈ T ∪ L1, u ≠ z := fun z hz eq =>
            (mem_sdiff.mp (mem_filter.mp hu).1).2 (eq ▸ hz)
          have hv_ne : ∀ z ∈ T ∪ L1, v ≠ z := fun z hz eq =>
            (mem_sdiff.mp (mem_filter.mp hvL2).1).2 (eq ▸ hz)
          have hx_ne : ∀ z ∈ T ∪ L1, x ≠ z := fun z hz eq =>
            (mem_sdiff.mp (mem_filter.mp hxL2).1).2 (eq ▸ hz)
          exact no8 (cycle8
            (nodup8
              (hu_ne x1 (mem_union_right T hx1L1)).symm (hv_ne x1 (mem_union_right T hx1L1)).symm
              hxy1 (hx_ne x1 (mem_union_right T hx1L1)).symm
              hz1x.symm (hdisj tz htzT x1 hx1L1).symm (hdisj tx htxT x1 hx1L1).symm
              (G.ne_of_adj huv) (hu_ne y1 (mem_union_right T hy1L1)) hux
              (hu_ne z1 (mem_union_right T hz1L1)) (hu_ne tz (mem_union_left L1 htzT))
              (hu_ne tx (mem_union_left L1 htxT))
              (hv_ne y1 (mem_union_right T hy1L1)) hvx
              (hv_ne z1 (mem_union_right T hz1L1)) (hv_ne tz (mem_union_left L1 htzT))
              (hv_ne tx (mem_union_left L1 htxT))
              (hx_ne y1 (mem_union_right T hy1L1)).symm hz1y.symm
              (hdisj tz htzT y1 hy1L1).symm (hdisj tx htxT y1 hy1L1).symm
              (hx_ne z1 (mem_union_right T hz1L1)) (hx_ne tz (mem_union_left L1 htzT))
              (hx_ne tx (mem_union_left L1 htxT))
              (hdisj tz htzT z1 hz1L1).symm (hdisj tx htxT z1 hz1L1).symm
              htxz.symm)
            htxx hux1.symm huv hvy1 (hx_adj_L1 y1 hy1L1).symm (hx_adj_L1 z1 hz1L1) htzz.symm he_zx)
      have hsum_L2_zero : ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card = 0 :=
        sum_eq_zero hL2_indep
      omega
end TriangleBound
section Girth5Bound
theorem cubic_girth5_eighteen_and_diam4
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ v : V, G.degree v = 3)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (hc5 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) :
    18 ≤ Fintype.card V ∧ ∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length := by
  classical
  obtain ⟨c, hc_inj, hc_adj⟩ := extract_c5 hc5
  have hc_adj_prev : ∀ i : Fin 5, G.Adj (c i) (c (i + 4)) := by
    intro i
    have h := hc_adj (i + 4)
    have heq : i + 4 + 1 = i := by fin_cases i <;> decide
    rw [heq] at h
    exact h.symm
  let C : Finset V := univ.image c
  have hC_card : C.card = 5 := by
    rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
  have hc_no_chord2 : ∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)) := by
    intro i hadj
    have heq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    exact htri (c i) (c (i + 1)) (c (i + 2)) (hc_adj i) (heq ▸ hc_adj (i + 1)) hadj.symm
  have hc_no_chord3 : ∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 3)) := by
    intro i hadj
    have heq : i + 3 + 2 = i := by fin_cases i <;> decide
    exact hc_no_chord2 (i + 3) (heq.symm ▸ hadj.symm)
  have hex_u : ∀ i : Fin 5, ∃ ui : V, G.Adj (c i) ui ∧ ui ∉ C := by
    intro i
    have h14 : c (i + 1) ≠ c (i + 4) := fun h => by
      have := hc_inj h; revert this; fin_cases i <;> decide
    have hsub : ({c (i + 1), c (i + 4)} : Finset V) ⊆ G.neighborFinset (c i) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (mem_neighborFinset G _ _).2 (hc_adj i)
      · rw [hx]; exact (mem_neighborFinset G _ _).2 (hc_adj_prev i)
    have hcard : (G.neighborFinset (c i) \ {c (i + 1), c (i + 4)}).card = 1 := by
      rw [card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, h3 (c i), card_pair h14]
    obtain ⟨ui, hui⟩ := card_eq_one.mp hcard
    have hm : ui ∈ G.neighborFinset (c i) \ {c (i + 1), c (i + 4)} := hui ▸ mem_singleton_self ui
    obtain ⟨hN, hnot⟩ := mem_sdiff.mp hm
    have hadj : G.Adj (c i) ui := (mem_neighborFinset G _ _).1 hN
    refine ⟨ui, hadj, ?_⟩
    intro hmem
    obtain ⟨j, _, rfl⟩ := mem_image.mp hmem
    simp only [mem_insert, mem_singleton, not_or] at hnot
    rcases fin5_adj_cases i j with rfl | rfl | rfl | rfl | rfl
    · exact G.loopless.irrefl _ hadj
    · exact hnot.1 rfl
    · exact hc_no_chord2 i hadj
    · exact hc_no_chord3 i hadj
    · exact hnot.2 rfl
  let u : Fin 5 → V := fun i => Classical.choose (hex_u i)
  have hu_adj : ∀ i : Fin 5, G.Adj (c i) (u i) := fun i => (Classical.choose_spec (hex_u i)).1
  have hu_not_C : ∀ i : Fin 5, u i ∉ C := fun i => (Classical.choose_spec (hex_u i)).2
  have hNc : ∀ i : Fin 5, G.neighborFinset (c i) = {c (i + 1), c (i + 4), u i} := by
    intro i
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact (mem_neighborFinset G _ _).2 (hc_adj i)
      · rw [hx]; exact (mem_neighborFinset G _ _).2 (hc_adj_prev i)
      · rw [hx]; exact (mem_neighborFinset G _ _).2 (hu_adj i)
    · rw [card_neighborFinset_eq_degree, h3 (c i)]
      have h14 : c (i + 1) ≠ c (i + 4) := fun h => by
        have := hc_inj h; revert this; fin_cases i <;> decide
      have h1u : c (i + 1) ≠ u i := fun h => hu_not_C i (h ▸ mem_image_of_mem c (mem_univ _))
      have h4u : c (i + 4) ≠ u i := fun h => hu_not_C i (h ▸ mem_image_of_mem c (mem_univ _))
      have hc3 : ({c (i + 1), c (i + 4), u i} : Finset V).card = 3 := by
        simp [h14, h1u, h4u]
      omega
  have hu_inj : Function.Injective u := by
    intro i j hij
    rcases fin5_adj_cases i j with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso
      exact htri (c i) (c (i + 1)) (u i) (hc_adj i) (hij ▸ hu_adj (i + 1)) (hu_adj i).symm
    · exfalso
      have heq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      rcases c4_free_of_no_c4 no4 (hc_adj i) (heq ▸ hc_adj (i + 1))
        (hij ▸ hu_adj (i + 2)) (hu_adj i).symm with h | h
      · have := hc_inj h; revert this; fin_cases i <;> decide
      · exact hu_not_C i (h ▸ mem_image_of_mem c (mem_univ _))
    · exfalso
      have heq : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      rcases c4_free_of_no_c4 no4 (hc_adj_prev i) (heq ▸ (hc_adj (i + 3)).symm)
        (hij ▸ hu_adj (i + 3)) (hu_adj i).symm with h | h
      · have := hc_inj h; revert this; fin_cases i <;> decide
      · exact hu_not_C i (h ▸ mem_image_of_mem c (mem_univ _))
    · exfalso
      exact htri (c i) (c (i + 4)) (u i) (hc_adj_prev i) (hij ▸ hu_adj (i + 4)) (hu_adj i).symm
  let L1 : Finset V := univ.image u
  have hL1_card : L1.card = 5 := by
    rw [card_image_of_injective _ hu_inj, card_univ, Fintype.card_fin]
  have hC_L1_disj : Disjoint C L1 := by
    rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hu_not_C i
  have hCL1_card : (C ∪ L1).card = 10 := by
    rw [card_union_of_disjoint hC_L1_disj, hC_card, hL1_card]
  have hdisj_cu : ∀ i j : Fin 5, c i ≠ u j := fun i j h =>
    hu_not_C j (h ▸ mem_image_of_mem c (mem_univ i))
  have hu_no_adj1 : ∀ i : Fin 5, ¬ G.Adj (u i) (u (i + 1)) := by
    intro i hadj
    rcases c4_free_of_no_c4 no4 (hc_adj i) (hu_adj (i + 1)) hadj.symm (hu_adj i).symm with h | h
    · exact hdisj_cu i (i + 1) h
    · exact hdisj_cu (i + 1) i h
  have hu_no_adj4 : ∀ i : Fin 5, ¬ G.Adj (u i) (u (i + 4)) := by
    intro i hadj
    have heq : i + 4 + 1 = i := by fin_cases i <;> decide
    exact hu_no_adj1 (i + 4) (heq.symm ▸ hadj.symm)
  have hu_no_both : ∀ i : Fin 5, ¬ (G.Adj (u i) (u (i + 2)) ∧ G.Adj (u i) (u (i + 3))) := by
    intro i ⟨h2, h3a⟩
    have hci : ∀ a b : Fin 5, a ≠ b → c a ≠ c b := fun a b h eq => h (hc_inj eq)
    have hui : ∀ a b : Fin 5, a ≠ b → u a ≠ u b := fun a b h eq => h (hu_inj eq)
    have h12 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    have h34 : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
    exact no8 (cycle8
      (nodup8
        (hdisj_cu (i + 2) (i + 2)).symm (hdisj_cu (i + 1) (i + 2)).symm
        (hdisj_cu i (i + 2)).symm (hdisj_cu (i + 4) (i + 2)).symm
        (hdisj_cu (i + 3) (i + 2)).symm (hui (i + 2) (i + 3) (by fin_cases i <;> decide))
        (hui (i + 2) i (by fin_cases i <;> decide))
        (hci (i + 2) (i + 1) (by fin_cases i <;> decide))
        (hci (i + 2) i (by fin_cases i <;> decide))
        (hci (i + 2) (i + 4) (by fin_cases i <;> decide))
        (hci (i + 2) (i + 3) (by fin_cases i <;> decide))
        (hdisj_cu (i + 2) (i + 3)) (hdisj_cu (i + 2) i)
        (hci (i + 1) i (by fin_cases i <;> decide))
        (hci (i + 1) (i + 4) (by fin_cases i <;> decide))
        (hci (i + 1) (i + 3) (by fin_cases i <;> decide))
        (hdisj_cu (i + 1) (i + 3)) (hdisj_cu (i + 1) i)
        (hci i (i + 4) (by fin_cases i <;> decide))
        (hci i (i + 3) (by fin_cases i <;> decide))
        (hdisj_cu i (i + 3)) (hdisj_cu i i)
        (hci (i + 4) (i + 3) (by fin_cases i <;> decide))
        (hdisj_cu (i + 4) (i + 3)) (hdisj_cu (i + 4) i)
        (hdisj_cu (i + 3) (i + 3)) (hdisj_cu (i + 3) i)
        (hui (i + 3) i (by fin_cases i <;> decide)))
      h2 (hu_adj (i + 2)).symm (h12 ▸ hc_adj (i + 1)).symm (hc_adj i).symm
      (hc_adj_prev i) (h34 ▸ hc_adj (i + 3)).symm (hu_adj (i + 3)) h3a.symm)
  have hu_no_cross : ∀ i : Fin 5, ¬ (G.Adj (u i) (u (i + 2)) ∧ G.Adj (u (i + 1)) (u (i + 3))) := by
    intro i ⟨h02, h13⟩
    have hci : ∀ a b : Fin 5, a ≠ b → c a ≠ c b := fun a b h eq => h (hc_inj eq)
    have hui : ∀ a b : Fin 5, a ≠ b → u a ≠ u b := fun a b h eq => h (hu_inj eq)
    have h23 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
    exact no8 (cycle8
      (nodup8
        (hdisj_cu (i + 2) (i + 2)).symm (hdisj_cu (i + 3) (i + 2)).symm
        (hui (i + 2) (i + 3) (by fin_cases i <;> decide))
        (hui (i + 2) (i + 1) (by fin_cases i <;> decide))
        (hdisj_cu (i + 1) (i + 2)).symm (hdisj_cu i (i + 2)).symm
        (hui (i + 2) i (by fin_cases i <;> decide))
        (hci (i + 2) (i + 3) (by fin_cases i <;> decide))
        (hdisj_cu (i + 2) (i + 3)) (hdisj_cu (i + 2) (i + 1))
        (hci (i + 2) (i + 1) (by fin_cases i <;> decide))
        (hci (i + 2) i (by fin_cases i <;> decide)) (hdisj_cu (i + 2) i)
        (hdisj_cu (i + 3) (i + 3)) (hdisj_cu (i + 3) (i + 1))
        (hci (i + 3) (i + 1) (by fin_cases i <;> decide))
        (hci (i + 3) i (by fin_cases i <;> decide)) (hdisj_cu (i + 3) i)
        (hui (i + 3) (i + 1) (by fin_cases i <;> decide))
        (hdisj_cu (i + 1) (i + 3)).symm (hdisj_cu i (i + 3)).symm
        (hui (i + 3) i (by fin_cases i <;> decide))
        (hdisj_cu (i + 1) (i + 1)).symm (hdisj_cu i (i + 1)).symm
        (hui (i + 1) i (by fin_cases i <;> decide))
        (hci (i + 1) i (by fin_cases i <;> decide)) (hdisj_cu (i + 1) i)
        (hdisj_cu i i))
      h02 (hu_adj (i + 2)).symm (h23 ▸ hc_adj (i + 2)) (hu_adj (i + 3))
      h13.symm (hu_adj (i + 1)).symm (hc_adj i).symm (hu_adj i))
  have hu_deg_L1_le1 : ∀ i : Fin 5, (G.neighborFinset (u i) ∩ L1).card ≤ 1 := by
    intro i
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨hxN, hx1⟩ := mem_inter.mp hx
    obtain ⟨hyN, hy1⟩ := mem_inter.mp hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx1
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy1
    have hia : G.Adj (u i) (u a) := (mem_neighborFinset G _ _).1 hxN
    have hib : G.Adj (u i) (u b) := (mem_neighborFinset G _ _).1 hyN
    have ha : a = i + 2 ∨ a = i + 3 := by
      rcases fin5_adj_cases i a with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (G.loopless.irrefl _ hia)
      · exact False.elim (hu_no_adj1 i hia)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hu_no_adj4 i hia)
    have hb : b = i + 2 ∨ b = i + 3 := by
      rcases fin5_adj_cases i b with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (G.loopless.irrefl _ hib)
      · exact False.elim (hu_no_adj1 i hib)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hu_no_adj4 i hib)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact False.elim (hu_no_both i ⟨hia, hib⟩)
    · exact False.elim (hu_no_both i ⟨hib, hia⟩)
    · rfl
  let E1 : ℕ := ∑ v ∈ L1, (G.neighborFinset v ∩ L1).card
  have hE1_cases : E1 = 0 ∨ E1 = 2 := by
    have hE1_eq : E1 = ∑ i : Fin 5, (G.neighborFinset (u i) ∩ L1).card :=
      sum_image fun a _ b _ h => hu_inj h
    by_cases hex : ∃ i : Fin 5, G.Adj (u i) (u (i + 2))
    · right
      obtain ⟨i0, hi0⟩ := hex
      have hd_i0 : (G.neighborFinset (u i0) ∩ L1).card = 1 := by
        have h1 : 1 ≤ (G.neighborFinset (u i0) ∩ L1).card :=
          card_pos.mpr ⟨u (i0 + 2), mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 hi0,
            mem_image_of_mem u (mem_univ _)⟩⟩
        have h2 := hu_deg_L1_le1 i0
        omega
      have hd_i2 : (G.neighborFinset (u (i0 + 2)) ∩ L1).card = 1 := by
        have h1 : 1 ≤ (G.neighborFinset (u (i0 + 2)) ∩ L1).card :=
          card_pos.mpr ⟨u i0, mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 hi0.symm,
            mem_image_of_mem u (mem_univ _)⟩⟩
        have h2 := hu_deg_L1_le1 (i0 + 2)
        omega
      have hd_other : ∀ j : Fin 5, j ≠ i0 → j ≠ i0 + 2 →
          (G.neighborFinset (u j) ∩ L1).card = 0 := by
        intro j hj0 hj2
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hwN, hw1⟩ := mem_inter.mp hw
        obtain ⟨k, _, rfl⟩ := mem_image.mp hw1
        have hjk : G.Adj (u j) (u k) := (mem_neighborFinset G _ _).1 hwN
        have hne_i0 : ∀ m : Fin 5, G.Adj (u i0) (u m) → m = i0 + 2 := by
          intro m hm
          have hsub : ({u (i0 + 2), u m} : Finset V) ⊆ G.neighborFinset (u i0) ∩ L1 := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with hx | hx
            · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 hi0, mem_image_of_mem u (mem_univ _)⟩
            · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 hm, mem_image_of_mem u (mem_univ _)⟩
          by_contra hne
          have h2c : ({u (i0 + 2), u m} : Finset V).card = 2 := card_pair (fun h => hne (hu_inj h).symm)
          have := card_le_card hsub
          omega
        have hne_i2 : ∀ m : Fin 5, G.Adj (u (i0 + 2)) (u m) → m = i0 := by
          intro m hm
          have hsub : ({u i0, u m} : Finset V) ⊆ G.neighborFinset (u (i0 + 2)) ∩ L1 := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with hx | hx
            · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 hi0.symm, mem_image_of_mem u (mem_univ _)⟩
            · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 hm, mem_image_of_mem u (mem_univ _)⟩
          by_contra hne
          have h2c : ({u i0, u m} : Finset V).card = 2 := card_pair (fun h => hne (hu_inj h).symm)
          have := card_le_card hsub
          omega
        have hk0 : k ≠ i0 := fun eq => hj2 (hne_i0 j (eq ▸ hjk).symm)
        have hk2 : k ≠ i0 + 2 := fun eq => hj0 (hne_i2 j (eq ▸ hjk).symm)
        have hj_cases : j = i0 + 1 ∨ j = i0 + 3 ∨ j = i0 + 4 := by
          rcases fin5_adj_cases i0 j with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hj0 rfl)
          · exact Or.inl rfl
          · exact False.elim (hj2 rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hk_cases : k = i0 + 1 ∨ k = i0 + 3 ∨ k = i0 + 4 := by
          rcases fin5_adj_cases i0 k with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hk0 rfl)
          · exact Or.inl rfl
          · exact False.elim (hk2 rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hj_cases with rfl | rfl | rfl <;> rcases hk_cases with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hjk
        · exact hu_no_cross i0 ⟨hi0, hjk⟩
        · have heq1 : i0 + 4 + 2 = i0 + 1 := by fin_cases i0 <;> decide
          have heq2 : i0 + 4 + 1 = i0 := by fin_cases i0 <;> decide
          have heq3 : i0 + 4 + 3 = i0 + 2 := by fin_cases i0 <;> decide
          exact hu_no_cross (i0 + 4) ⟨heq1.symm ▸ hjk.symm, heq2.symm ▸ heq3.symm ▸ hi0⟩
        · exact hu_no_cross i0 ⟨hi0, hjk.symm⟩
        · exact G.loopless.irrefl _ hjk
        · have heq : i0 + 3 + 1 = i0 + 4 := by fin_cases i0 <;> decide
          exact hu_no_adj1 (i0 + 3) (heq.symm ▸ hjk)
        · have heq1 : i0 + 4 + 2 = i0 + 1 := by fin_cases i0 <;> decide
          have heq2 : i0 + 4 + 1 = i0 := by fin_cases i0 <;> decide
          have heq3 : i0 + 4 + 3 = i0 + 2 := by fin_cases i0 <;> decide
          exact hu_no_cross (i0 + 4) ⟨heq1.symm ▸ hjk, heq2.symm ▸ heq3.symm ▸ hi0⟩
        · have heq : i0 + 3 + 1 = i0 + 4 := by fin_cases i0 <;> decide
          exact hu_no_adj1 (i0 + 3) (heq.symm ▸ hjk.symm)
        · exact G.loopless.irrefl _ hjk
      have hsum5 : ∀ f : Fin 5 → ℕ,
          ∑ t : Fin 5, f t = f i0 + f (i0 + 1) + f (i0 + 2) + f (i0 + 3) + f (i0 + 4) := by
        intro f; fin_cases i0 <;> simp [Fin.sum_univ_five] <;> omega
      rw [hE1_eq, hsum5, hd_i0, hd_i2,
        hd_other (i0 + 1) (by fin_cases i0 <;> decide) (by fin_cases i0 <;> decide),
        hd_other (i0 + 3) (by fin_cases i0 <;> decide) (by fin_cases i0 <;> decide),
        hd_other (i0 + 4) (by fin_cases i0 <;> decide) (by fin_cases i0 <;> decide)]
    · left
      rw [hE1_eq]
      refine sum_eq_zero fun i _ => ?_
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hwN, hw1⟩ := mem_inter.mp hw
      obtain ⟨j, _, rfl⟩ := mem_image.mp hw1
      have hij : G.Adj (u i) (u j) := (mem_neighborFinset G _ _).1 hwN
      rcases fin5_adj_cases i j with rfl | rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl _ hij
      · exact hu_no_adj1 i hij
      · exact hex ⟨i, hij⟩
      · have heq : i + 3 + 2 = i := by fin_cases i <;> decide
        exact hex ⟨i + 3, heq.symm ▸ hij.symm⟩
      · exact hu_no_adj4 i hij
  let L2 : Finset V := (univ \ (C ∪ L1)).filter fun x => (G.neighborFinset x ∩ L1).Nonempty
  let L3 : Finset V := univ \ (C ∪ L1 ∪ L2)
  have hCL1_L2_disj : Disjoint (C ∪ L1) L2 := by
    rw [Finset.disjoint_right]; intro x hx; exact (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hCL12_L3_disj : Disjoint (C ∪ L1 ∪ L2) L3 := disjoint_sdiff
  have huniv : C ∪ L1 ∪ L2 ∪ L3 = univ := by ext x; simp [L3]
  have hcardV : Fintype.card V = 10 + L2.card + L3.card := by
    have h1 : (C ∪ L1 ∪ L2 ∪ L3).card = Fintype.card V := by rw [huniv, card_univ]
    rw [card_union_of_disjoint hCL12_L3_disj, card_union_of_disjoint hCL1_L2_disj, hCL1_card] at h1
    omega
  have hno_adj_C : ∀ w : V, w ∉ C ∪ L1 → ∀ i : Fin 5, ¬ G.Adj w (c i) := by
    intro w hw i hadj
    have hcw : w ∈ G.neighborFinset (c i) := (mem_neighborFinset G _ _).2 hadj.symm
    rw [hNc i] at hcw
    apply hw
    simp only [mem_insert, mem_singleton] at hcw
    rcases hcw with rfl | rfl | rfl
    · exact mem_union_left L1 (mem_image_of_mem c (mem_univ _))
    · exact mem_union_left L1 (mem_image_of_mem c (mem_univ _))
    · exact mem_union_right C (mem_image_of_mem u (mem_univ _))
  have hno_adj_L1_L3 : ∀ z ∈ L3, ∀ i : Fin 5, ¬ G.Adj z (u i) := by
    intro z hz i hadj
    have hznot : z ∉ C ∪ L1 ∪ L2 := (mem_sdiff.mp hz).2
    have hzCL1 : z ∉ C ∪ L1 := fun h => hznot (mem_union_left L2 h)
    have hzL2 : z ∈ L2 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, hzCL1⟩,
      ⟨u i, mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 hadj, mem_image_of_mem u (mem_univ i)⟩⟩⟩
    exact hznot (mem_union_right (C ∪ L1) hzL2)
  have hu_deg_split : ∀ i : Fin 5,
      (G.neighborFinset (u i) ∩ L1).card + (G.neighborFinset (u i) ∩ L2).card = 2 := by
    intro i
    have hC_int : G.neighborFinset (u i) ∩ C = {c i} := by
      ext w
      simp only [mem_inter, mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hadj, hwC⟩
        obtain ⟨j, _, rfl⟩ := mem_image.mp hwC
        have : u i ∈ G.neighborFinset (c j) := (mem_neighborFinset G _ _).2 hadj.symm
        rw [hNc j] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h
        · exact False.elim (hdisj_cu (j + 1) i h.symm)
        · exact False.elim (hdisj_cu (j + 4) i h.symm)
        · rw [hu_inj h]
      · rintro rfl
        exact ⟨(hu_adj i).symm, mem_image_of_mem c (mem_univ i)⟩
    have hsub : G.neighborFinset (u i) =
        (G.neighborFinset (u i) ∩ C) ∪ (G.neighborFinset (u i) ∩ L1) ∪
        (G.neighborFinset (u i) ∩ L2) := by
      ext w
      simp only [mem_union, mem_inter]
      constructor
      · intro hw
        have hwU : w ∈ C ∪ L1 ∪ L2 ∪ L3 := huniv.symm ▸ mem_univ w
        simp only [mem_union] at hwU
        rcases hwU with ((hwC | hw1) | hw2) | hw3
        · exact Or.inl (Or.inl ⟨hw, hwC⟩)
        · exact Or.inl (Or.inr ⟨hw, hw1⟩)
        · exact Or.inr ⟨hw, hw2⟩
        · exact False.elim (hno_adj_L1_L3 w hw3 i ((mem_neighborFinset G _ _).1 hw).symm)
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    have hd_C1 : Disjoint (G.neighborFinset (u i) ∩ C) (G.neighborFinset (u i) ∩ L1) :=
      Disjoint.mono inter_subset_right inter_subset_right hC_L1_disj
    have hd_C1_2 : Disjoint (G.neighborFinset (u i) ∩ C ∪ G.neighborFinset (u i) ∩ L1)
        (G.neighborFinset (u i) ∩ L2) :=
      disjoint_union_left.mpr
        ⟨Disjoint.mono inter_subset_right inter_subset_right
          (Disjoint.mono_left subset_union_left hCL1_L2_disj),
         Disjoint.mono inter_subset_right inter_subset_right
          (Disjoint.mono_left subset_union_right hCL1_L2_disj)⟩
    have hcard := congrArg Finset.card hsub
    rw [card_neighborFinset_eq_degree, h3 (u i), card_union_of_disjoint hd_C1_2,
      card_union_of_disjoint hd_C1, hC_int, card_singleton] at hcard
    omega
  let T : V → Finset (Fin 5) := fun x => univ.filter fun i => G.Adj x (u i)
  have hT_card_eq : ∀ x : V, (T x).card = (G.neighborFinset x ∩ L1).card := by
    intro x
    refine Finset.card_bij (fun i _ => u i) ?_ ?_ ?_
    · intro i hi
      exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 (mem_filter.mp hi).2,
        mem_image_of_mem u (mem_univ i)⟩
    · intro a _ b _ h; exact hu_inj h
    · intro w hw
      obtain ⟨hwN, hw1⟩ := mem_inter.mp hw
      obtain ⟨i, _, rfl⟩ := mem_image.mp hw1
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, (mem_neighborFinset G _ _).1 hwN⟩, rfl⟩
  have hT_no_adj : ∀ x ∈ L2, ∀ i ∈ T x, i + 1 ∉ T x := by
    intro x hx i hi hi1
    have hxi : G.Adj x (u i) := (mem_filter.mp hi).2
    have hxi1 : G.Adj x (u (i + 1)) := (mem_filter.mp hi1).2
    have hxnot : x ∉ C ∪ L1 := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hx_c : ∀ k : Fin 5, x ≠ c k := fun k eq =>
      hxnot (mem_union_left L1 (eq ▸ mem_image_of_mem c (mem_univ k)))
    have hx_u : ∀ k : Fin 5, x ≠ u k := fun k eq =>
      hxnot (mem_union_right C (eq ▸ mem_image_of_mem u (mem_univ k)))
    have hci : ∀ a b : Fin 5, a ≠ b → c a ≠ c b := fun a b h eq => h (hc_inj eq)
    have hui : ∀ a b : Fin 5, a ≠ b → u a ≠ u b := fun a b h eq => h (hu_inj eq)
    have h34 : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
    have h23 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
    have h12 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    exact no8 (cycle8
      (nodup8
        (hdisj_cu i i).symm (hdisj_cu (i + 4) i).symm (hdisj_cu (i + 3) i).symm
        (hdisj_cu (i + 2) i).symm (hdisj_cu (i + 1) i).symm
        (hui i (i + 1) (by fin_cases i <;> decide)) (hx_u i).symm
        (hci i (i + 4) (by fin_cases i <;> decide))
        (hci i (i + 3) (by fin_cases i <;> decide))
        (hci i (i + 2) (by fin_cases i <;> decide))
        (hci i (i + 1) (by fin_cases i <;> decide))
        (hdisj_cu i (i + 1)) (hx_c i).symm
        (hci (i + 4) (i + 3) (by fin_cases i <;> decide))
        (hci (i + 4) (i + 2) (by fin_cases i <;> decide))
        (hci (i + 4) (i + 1) (by fin_cases i <;> decide))
        (hdisj_cu (i + 4) (i + 1)) (hx_c (i + 4)).symm
        (hci (i + 3) (i + 2) (by fin_cases i <;> decide))
        (hci (i + 3) (i + 1) (by fin_cases i <;> decide))
        (hdisj_cu (i + 3) (i + 1)) (hx_c (i + 3)).symm
        (hci (i + 2) (i + 1) (by fin_cases i <;> decide))
        (hdisj_cu (i + 2) (i + 1)) (hx_c (i + 2)).symm
        (hdisj_cu (i + 1) (i + 1)) (hx_c (i + 1)).symm
        (hx_u (i + 1)).symm)
      hxi (hu_adj i).symm (hc_adj_prev i) (h34 ▸ hc_adj (i + 3)).symm
      (h23 ▸ hc_adj (i + 2)).symm (h12 ▸ hc_adj (i + 1)).symm (hu_adj (i + 1)) hxi1.symm)
  have hT_card_12 : ∀ x ∈ L2, (T x).card = 1 ∨ (T x).card = 2 := by
    intro x hx
    have hge1 : 1 ≤ (T x).card := by rw [hT_card_eq x]; exact card_pos.mpr (mem_filter.mp hx).2
    have hle2 : (T x).card ≤ 2 := fin5_no_adj_card_le_two (T x) (hT_no_adj x hx)
    omega
  let P1 : Finset V := L2.filter fun x => (T x).card = 1
  let P2 : Finset V := L2.filter fun x => (T x).card = 2
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2; omega
  have hP12_union : P1 ∪ P2 = L2 := by
    ext x; simp only [P1, P2, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; rcases hT_card_12 x hx with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]
  have hL2_card_split : L2.card = P1.card + P2.card := by
    rw [← hP12_union, card_union_of_disjoint hP12_disj]
  have hdeg_L1_L2_eq : 2 * P2.card + P1.card + E1 = 10 := by
    have h1 : ∑ x ∈ L2, (G.neighborFinset x ∩ L1).card =
        ∑ v ∈ L1, (G.neighborFinset v ∩ L2).card := double_count_adj L2 L1
    have h2 : ∑ x ∈ L2, (G.neighborFinset x ∩ L1).card = P1.card + 2 * P2.card := by
      rw [← hP12_union, sum_union hP12_disj]
      have hs1 : ∑ x ∈ P1, (G.neighborFinset x ∩ L1).card = P1.card := by
        calc ∑ x ∈ P1, (G.neighborFinset x ∩ L1).card
            = ∑ x ∈ P1, 1 := sum_congr rfl fun x hx => by rw [← hT_card_eq x, (mem_filter.mp hx).2]
          _ = P1.card := by simp
      have hs2 : ∑ x ∈ P2, (G.neighborFinset x ∩ L1).card = 2 * P2.card := by
        calc ∑ x ∈ P2, (G.neighborFinset x ∩ L1).card
            = ∑ x ∈ P2, 2 := sum_congr rfl fun x hx => by rw [← hT_card_eq x, (mem_filter.mp hx).2]
          _ = 2 * P2.card := by simp [mul_comm]
      rw [hs1, hs2]
    have h3s : E1 + ∑ v ∈ L1, (G.neighborFinset v ∩ L2).card = 10 := by
      have hs : ∑ v ∈ L1, ((G.neighborFinset v ∩ L1).card + (G.neighborFinset v ∩ L2).card) = 10 := by
        rw [sum_image fun a _ b _ h => hu_inj h]
        calc ∑ i : Fin 5, ((G.neighborFinset (u i) ∩ L1).card + (G.neighborFinset (u i) ∩ L2).card)
            = ∑ _i : Fin 5, 2 := sum_congr rfl fun i _ => hu_deg_split i
          _ = 10 := by simp
      rw [sum_add_distrib] at hs
      exact hs
    omega
  have hRuleA : ∀ x ∈ L2, ∀ y ∈ L2, G.Adj x y →
      ∀ i ∈ T x, ∀ j ∈ T y, j ≠ i + 2 ∧ j ≠ i + 3 := by
    have hRuleA_aux : ∀ x ∈ L2, ∀ y ∈ L2, G.Adj x y →
        ∀ i ∈ T x, i + 2 ∉ T y := by
      intro x hx y hy hxy i hi hj
      have hxi : G.Adj x (u i) := (mem_filter.mp hi).2
      have hyj : G.Adj y (u (i + 2)) := (mem_filter.mp hj).2
      have hxnot : x ∉ C ∪ L1 := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hynot : y ∉ C ∪ L1 := (mem_sdiff.mp (mem_filter.mp hy).1).2
      have hx_c : ∀ k : Fin 5, x ≠ c k := fun k eq =>
        hxnot (mem_union_left L1 (eq ▸ mem_image_of_mem c (mem_univ k)))
      have hx_u : ∀ k : Fin 5, x ≠ u k := fun k eq =>
        hxnot (mem_union_right C (eq ▸ mem_image_of_mem u (mem_univ k)))
      have hy_c : ∀ k : Fin 5, y ≠ c k := fun k eq =>
        hynot (mem_union_left L1 (eq ▸ mem_image_of_mem c (mem_univ k)))
      have hy_u : ∀ k : Fin 5, y ≠ u k := fun k eq =>
        hynot (mem_union_right C (eq ▸ mem_image_of_mem u (mem_univ k)))
      have hci : ∀ a b : Fin 5, a ≠ b → c a ≠ c b := fun a b h eq => h (hc_inj eq)
      have hui : ∀ a b : Fin 5, a ≠ b → u a ≠ u b := fun a b h eq => h (hu_inj eq)
      have h23 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
      have h34 : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      exact no8 (cycle8
        (nodup8
          (hy_u (i + 2)) (hy_c (i + 2)) (hy_c (i + 3)) (hy_c (i + 4)) (hy_c i) (hy_u i)
          (G.ne_of_adj hxy).symm
          (hdisj_cu (i + 2) (i + 2)).symm (hdisj_cu (i + 3) (i + 2)).symm
          (hdisj_cu (i + 4) (i + 2)).symm (hdisj_cu i (i + 2)).symm
          (hui (i + 2) i (by fin_cases i <;> decide)) (hx_u (i + 2)).symm
          (hci (i + 2) (i + 3) (by fin_cases i <;> decide))
          (hci (i + 2) (i + 4) (by fin_cases i <;> decide))
          (hci (i + 2) i (by fin_cases i <;> decide))
          (hdisj_cu (i + 2) i) (hx_c (i + 2)).symm
          (hci (i + 3) (i + 4) (by fin_cases i <;> decide))
          (hci (i + 3) i (by fin_cases i <;> decide))
          (hdisj_cu (i + 3) i) (hx_c (i + 3)).symm
          (hci (i + 4) i (by fin_cases i <;> decide))
          (hdisj_cu (i + 4) i) (hx_c (i + 4)).symm
          (hdisj_cu i i) (hx_c i).symm
          (hx_u i).symm)
        hxy hyj (hu_adj (i + 2)).symm (h23 ▸ hc_adj (i + 2))
        (h34 ▸ hc_adj (i + 3)) (hc_adj_prev i).symm (hu_adj i) hxi.symm)
    intro x hx y hy hxy i hi j hj
    refine ⟨fun eq => hRuleA_aux x hx y hy hxy i hi (eq ▸ hj), fun eq => ?_⟩
    have heq : j + 2 = i := by rw [eq]; fin_cases i <;> decide
    exact hRuleA_aux y hy x hx hxy.symm j hj (heq.symm ▸ hi)
  have hRuleC : ∀ z : V, z ∉ C ∪ L1 → ∀ x ∈ L2, ∀ y ∈ L2, x ≠ y →
      G.Adj z x → G.Adj z y → ∀ i ∈ T x, ∀ j ∈ T y, j ≠ i + 2 ∧ j ≠ i + 3 := by
    have hRuleC_aux : ∀ z : V, z ∉ C ∪ L1 → ∀ x ∈ L2, ∀ y ∈ L2, x ≠ y →
        G.Adj z x → G.Adj z y → ∀ i ∈ T x, i + 2 ∉ T y := by
      intro z hz x hx y hy hxy hzx hzy i hi hj
      have hxi : G.Adj x (u i) := (mem_filter.mp hi).2
      have hyj : G.Adj y (u (i + 2)) := (mem_filter.mp hj).2
      have hxnot : x ∉ C ∪ L1 := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hynot : y ∉ C ∪ L1 := (mem_sdiff.mp (mem_filter.mp hy).1).2
      have hz_c : ∀ k : Fin 5, z ≠ c k := fun k eq =>
        hz (mem_union_left L1 (eq ▸ mem_image_of_mem c (mem_univ k)))
      have hz_u : ∀ k : Fin 5, z ≠ u k := fun k eq =>
        hz (mem_union_right C (eq ▸ mem_image_of_mem u (mem_univ k)))
      have hx_c : ∀ k : Fin 5, x ≠ c k := fun k eq =>
        hxnot (mem_union_left L1 (eq ▸ mem_image_of_mem c (mem_univ k)))
      have hx_u : ∀ k : Fin 5, x ≠ u k := fun k eq =>
        hxnot (mem_union_right C (eq ▸ mem_image_of_mem u (mem_univ k)))
      have hy_c : ∀ k : Fin 5, y ≠ c k := fun k eq =>
        hynot (mem_union_left L1 (eq ▸ mem_image_of_mem c (mem_univ k)))
      have hy_u : ∀ k : Fin 5, y ≠ u k := fun k eq =>
        hynot (mem_union_right C (eq ▸ mem_image_of_mem u (mem_univ k)))
      have hci : ∀ a b : Fin 5, a ≠ b → c a ≠ c b := fun a b h eq => h (hc_inj eq)
      have hui : ∀ a b : Fin 5, a ≠ b → u a ≠ u b := fun a b h eq => h (hu_inj eq)
      have h12 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      exact no8 (cycle8
        (nodup8
          (hx_u i) (hx_c i) (hx_c (i + 1)) (hx_c (i + 2)) (hx_u (i + 2)) hxy (G.ne_of_adj hzx).symm
          (hdisj_cu i i).symm (hdisj_cu (i + 1) i).symm (hdisj_cu (i + 2) i).symm
          (hui i (i + 2) (by fin_cases i <;> decide)) (hy_u i).symm (hz_u i).symm
          (hci i (i + 1) (by fin_cases i <;> decide))
          (hci i (i + 2) (by fin_cases i <;> decide))
          (hdisj_cu i (i + 2)) (hy_c i).symm (hz_c i).symm
          (hci (i + 1) (i + 2) (by fin_cases i <;> decide))
          (hdisj_cu (i + 1) (i + 2)) (hy_c (i + 1)).symm (hz_c (i + 1)).symm
          (hdisj_cu (i + 2) (i + 2)) (hy_c (i + 2)).symm (hz_c (i + 2)).symm
          (hy_u (i + 2)).symm (hz_u (i + 2)).symm
          (G.ne_of_adj hzy).symm)
        hzx hxi (hu_adj i).symm (hc_adj i) (h12 ▸ hc_adj (i + 1)) (hu_adj (i + 2)) hyj.symm hzy.symm)
    intro z hz x hx y hy hxy hzx hzy i hi j hj
    refine ⟨fun eq => hRuleC_aux z hz x hx y hy hxy hzx hzy i hi (eq ▸ hj), fun eq => ?_⟩
    have heq : j + 2 = i := by rw [eq]; fin_cases i <;> decide
    exact hRuleC_aux z hz y hy x hx hxy.symm hzy hzx j hj (heq.symm ▸ hi)
  have hP2_pair : ∀ x ∈ P2, ∃ t : Fin 5, T x = {t, t + 2} := fun x hx =>
    fin5_no_adj_eq_pair (T x) (hT_no_adj x (mem_filter.mp hx).1) (mem_filter.mp hx).2
  have hP2_indep : ∀ x ∈ P2, ∀ y ∈ P2, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨t1, ht1⟩ := hP2_pair x hx
    obtain ⟨t2, ht2⟩ := hP2_pair y hy
    obtain ⟨i, hi, j, hj, hdist⟩ := fin5_pair_has_dist2 t1 t2
    have hrule := hRuleA x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
      i (ht1.symm ▸ hi) j (ht2.symm ▸ hj)
    rcases hdist with h | h
    · exact hrule.1 h
    · exact hrule.2 h
  have hdeg_P2_le1 : ∀ z : V, z ∉ C ∪ L1 → (G.neighborFinset z ∩ P2).card ≤ 1 := by
    intro z hz
    rw [card_le_one]
    intro x hx y hy
    by_contra hxy
    have hzx : G.Adj z x := (mem_neighborFinset G _ _).1 (mem_inter.mp hx).1
    have hzy : G.Adj z y := (mem_neighborFinset G _ _).1 (mem_inter.mp hy).1
    have hxP2 : x ∈ P2 := (mem_inter.mp hx).2
    have hyP2 : y ∈ P2 := (mem_inter.mp hy).2
    obtain ⟨t1, ht1⟩ := hP2_pair x hxP2
    obtain ⟨t2, ht2⟩ := hP2_pair y hyP2
    obtain ⟨i, hi, j, hj, hdist⟩ := fin5_pair_has_dist2 t1 t2
    have hrule := hRuleC z hz x (mem_filter.mp hxP2).1 y (mem_filter.mp hyP2).1 hxy hzx hzy
      i (ht1.symm ▸ hi) j (ht2.symm ▸ hj)
    rcases hdist with h | h
    · exact hrule.1 h
    · exact hrule.2 h
  have hL2_deg_split : ∀ x ∈ L2,
      (G.neighborFinset x ∩ L1).card + (G.neighborFinset x ∩ P1).card +
      (G.neighborFinset x ∩ P2).card + (G.neighborFinset x ∩ L3).card = 3 := by
    intro x hx
    have hxnot : x ∉ C ∪ L1 := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have h1 : G.neighborFinset x =
        ((G.neighborFinset x ∩ L1) ∪ (G.neighborFinset x ∩ P1)) ∪
        ((G.neighborFinset x ∩ P2) ∪ (G.neighborFinset x ∩ L3)) := by
      ext w
      simp only [mem_union, mem_inter]
      constructor
      · intro hw
        have hwU : w ∈ C ∪ L1 ∪ L2 ∪ L3 := huniv.symm ▸ mem_univ w
        simp only [mem_union] at hwU
        rcases hwU with ((hwC | hw1) | hw2) | hw3
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hwC
          exact False.elim (hno_adj_C x hxnot i ((mem_neighborFinset G _ _).1 hw))
        · exact Or.inl (Or.inl ⟨hw, hw1⟩)
        · rw [← hP12_union, mem_union] at hw2
          rcases hw2 with hwp1 | hwp2
          · exact Or.inl (Or.inr ⟨hw, hwp1⟩)
          · exact Or.inr (Or.inl ⟨hw, hwp2⟩)
        · exact Or.inr (Or.inr ⟨hw, hw3⟩)
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | (⟨hw, _⟩ | ⟨hw, _⟩)) <;> exact hw
    have hd1_L2 : Disjoint L1 L2 := Disjoint.mono_left subset_union_right hCL1_L2_disj
    have hd1_P1 : Disjoint L1 P1 := Disjoint.mono_right (filter_subset _ L2) hd1_L2
    have hd1_P2 : Disjoint L1 P2 := Disjoint.mono_right (filter_subset _ L2) hd1_L2
    have hd1_L3 : Disjoint L1 L3 :=
      Disjoint.mono_left (Subset.trans subset_union_right subset_union_left) hCL12_L3_disj
    have hdP1_L3 : Disjoint P1 L3 :=
      Disjoint.mono_left (Subset.trans (filter_subset _ L2) subset_union_right) hCL12_L3_disj
    have hdP2_L3 : Disjoint P2 L3 :=
      Disjoint.mono_left (Subset.trans (filter_subset _ L2) subset_union_right) hCL12_L3_disj
    have hcard := congrArg Finset.card h1
    rw [card_neighborFinset_eq_degree, h3 x,
      card_union_of_disjoint (disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨Disjoint.mono inter_subset_right inter_subset_right hd1_P2,
           Disjoint.mono inter_subset_right inter_subset_right hd1_L3⟩,
         Finset.disjoint_union_right.mpr
          ⟨Disjoint.mono inter_subset_right inter_subset_right hP12_disj,
           Disjoint.mono inter_subset_right inter_subset_right hdP1_L3⟩⟩),
      card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hd1_P1),
      card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hdP2_L3)] at hcard
    omega
  let P1_hit : Finset V := P1.filter fun y => (G.neighborFinset y ∩ P2).Nonempty
  let L3_hit : Finset V := L3.filter fun z => (G.neighborFinset z ∩ P2).Nonempty
  let L3_free : Finset V := L3 \ L3_hit
  have hL3_split : L3.card = L3_hit.card + L3_free.card := by
    have hsub : L3_hit ⊆ L3 := filter_subset _ L3
    have := card_sdiff_of_subset hsub
    have hle : L3_hit.card ≤ L3.card := card_le_card hsub
    change L3.card = L3_hit.card + (L3 \ L3_hit).card
    omega
  have hP1_hit_le : P1_hit.card ≤ P1.card := card_le_card (filter_subset _ P1)
  have hP2_edges_count : P1_hit.card + L3_hit.card = P2.card := by
    have h1 : ∑ x ∈ P2, ((G.neighborFinset x ∩ P1).card + (G.neighborFinset x ∩ L3).card) =
        P2.card := by
      calc ∑ x ∈ P2, ((G.neighborFinset x ∩ P1).card + (G.neighborFinset x ∩ L3).card)
          = ∑ _x ∈ P2, 1 := sum_congr rfl fun x hx => by
            have hxL2 : x ∈ L2 := (mem_filter.mp hx).1
            have hdeg := hL2_deg_split x hxL2
            have hL1d : (G.neighborFinset x ∩ L1).card = 2 := by
              rw [← hT_card_eq x, (mem_filter.mp hx).2]
            have hP2d : (G.neighborFinset x ∩ P2).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro w hw
              exact hP2_indep x hx w (mem_inter.mp hw).2 ((mem_neighborFinset G _ _).1 (mem_inter.mp hw).1)
            omega
        _ = P2.card := by simp
    have hP1_eq : ∑ x ∈ P2, (G.neighborFinset x ∩ P1).card = P1_hit.card := by
      rw [double_count_adj P2 P1]
      have hsp : ∑ y ∈ P1, (G.neighborFinset y ∩ P2).card =
          ∑ y ∈ P1_hit, (G.neighborFinset y ∩ P2).card := by
        symm
        refine sum_subset (filter_subset _ P1) fun y hy hnot => ?_
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        exact hnot (mem_filter.mpr ⟨hy, ⟨w, hw⟩⟩)
      rw [hsp]
      calc ∑ y ∈ P1_hit, (G.neighborFinset y ∩ P2).card
          = ∑ _y ∈ P1_hit, 1 := sum_congr rfl fun y hy => by
            have hge1 : 1 ≤ (G.neighborFinset y ∩ P2).card := card_pos.mpr (mem_filter.mp hy).2
            have hle1 : (G.neighborFinset y ∩ P2).card ≤ 1 :=
              hdeg_P2_le1 y (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).1).2
            omega
        _ = P1_hit.card := by simp
    have hL3_eq : ∑ x ∈ P2, (G.neighborFinset x ∩ L3).card = L3_hit.card := by
      rw [double_count_adj P2 L3]
      have hsp : ∑ z ∈ L3, (G.neighborFinset z ∩ P2).card =
          ∑ z ∈ L3_hit, (G.neighborFinset z ∩ P2).card := by
        symm
        refine sum_subset (filter_subset _ L3) fun z hz hnot => ?_
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        exact hnot (mem_filter.mpr ⟨hz, ⟨w, hw⟩⟩)
      rw [hsp]
      calc ∑ z ∈ L3_hit, (G.neighborFinset z ∩ P2).card
          = ∑ _z ∈ L3_hit, 1 := sum_congr rfl fun z hz => by
            have hge1 : 1 ≤ (G.neighborFinset z ∩ P2).card := card_pos.mpr (mem_filter.mp hz).2
            have hzL3 : z ∈ L3 := (mem_filter.mp hz).1
            have hle1 : (G.neighborFinset z ∩ P2).card ≤ 1 :=
              hdeg_P2_le1 z (fun h => (mem_sdiff.mp hzL3).2 (mem_union_left L2 h))
            omega
        _ = L3_hit.card := by simp
    rw [sum_add_distrib, hP1_eq, hL3_eq] at h1
    exact h1
  have hP1_hit_to_L3 : ∀ y ∈ P1_hit, (G.neighborFinset y ∩ L3).card = 1 := by
    intro y hy
    obtain ⟨hyP1, ⟨x, hx⟩⟩ := mem_filter.mp hy
    have hyL2 : y ∈ L2 := (mem_filter.mp hyP1).1
    have hynot : y ∉ C ∪ L1 := (mem_sdiff.mp (mem_filter.mp hyL2).1).2
    have hyx : G.Adj y x := (mem_neighborFinset G _ _).1 (mem_inter.mp hx).1
    have hxP2 : x ∈ P2 := (mem_inter.mp hx).2
    have hxL2 : x ∈ L2 := (mem_filter.mp hxP2).1
    obtain ⟨t, ht⟩ := hP2_pair x hxP2
    have hy_t1 : t + 1 ∈ T y := by
      obtain ⟨j, hj⟩ := card_pos.mp (by rw [(mem_filter.mp hyP1).2]; omega : 0 < (T y).card)
      have h1 := hRuleA x hxL2 y hyL2 hyx.symm t (ht.symm ▸ by simp) j hj
      have h2 := hRuleA x hxL2 y hyL2 hyx.symm (t + 2) (ht.symm ▸ by simp) j hj
      have hjt := fin5_not_dist2_pair t j h1 h2
      exact hjt ▸ hj
    have hyu : G.Adj y (u (t + 1)) := (mem_filter.mp hy_t1).2
    have hP1d : (G.neighborFinset y ∩ P1).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      have hyw : G.Adj y w := (mem_neighborFinset G _ _).1 (mem_inter.mp hw).1
      have hwP1 : w ∈ P1 := (mem_inter.mp hw).2
      have hwL2 : w ∈ L2 := (mem_filter.mp hwP1).1
      have hxw : x ≠ w := fun eq => Finset.disjoint_left.mp hP12_disj hwP1 (eq ▸ hxP2)
      obtain ⟨j, hj⟩ := card_pos.mp (by rw [(mem_filter.mp hwP1).2]; omega : 0 < (T w).card)
      have h1 := hRuleC y hynot x hxL2 w hwL2 hxw hyx hyw t (ht.symm ▸ by simp) j hj
      have h2 := hRuleC y hynot x hxL2 w hwL2 hxw hyx hyw (t + 2) (ht.symm ▸ by simp) j hj
      have hjt := fin5_not_dist2_pair t j h1 h2
      have hwu : G.Adj w (u (t + 1)) := hjt ▸ (mem_filter.mp hj).2
      exact htri y w (u (t + 1)) hyw hwu hyu.symm
    have hP2d : (G.neighborFinset y ∩ P2).card = 1 := by
      have hge1 : 1 ≤ (G.neighborFinset y ∩ P2).card := card_pos.mpr ⟨x, hx⟩
      have hle1 : (G.neighborFinset y ∩ P2).card ≤ 1 := hdeg_P2_le1 y hynot
      omega
    have hL1d : (G.neighborFinset y ∩ L1).card = 1 := by
      rw [← hT_card_eq y, (mem_filter.mp hyP1).2]
    have hdeg := hL2_deg_split y hyL2
    omega
  have hL3_hit_deg_P1 : ∀ z ∈ L3_hit, (G.neighborFinset z ∩ P1).card ≤ 1 := by
    intro z hz
    obtain ⟨hzL3, ⟨x, hx⟩⟩ := mem_filter.mp hz
    have hznot : z ∉ C ∪ L1 := fun h => (mem_sdiff.mp hzL3).2 (mem_union_left L2 h)
    have hzx : G.Adj z x := (mem_neighborFinset G _ _).1 (mem_inter.mp hx).1
    have hxP2 : x ∈ P2 := (mem_inter.mp hx).2
    have hxL2 : x ∈ L2 := (mem_filter.mp hxP2).1
    obtain ⟨t, ht⟩ := hP2_pair x hxP2
    rw [card_le_one]
    intro y1 hy1 y2 hy2
    have hzy1 : G.Adj z y1 := (mem_neighborFinset G _ _).1 (mem_inter.mp hy1).1
    have hzy2 : G.Adj z y2 := (mem_neighborFinset G _ _).1 (mem_inter.mp hy2).1
    have hy1P1 : y1 ∈ P1 := (mem_inter.mp hy1).2
    have hy2P1 : y2 ∈ P1 := (mem_inter.mp hy2).2
    have hy1L2 : y1 ∈ L2 := (mem_filter.mp hy1P1).1
    have hy2L2 : y2 ∈ L2 := (mem_filter.mp hy2P1).1
    have hxy1 : x ≠ y1 := fun eq => Finset.disjoint_left.mp hP12_disj hy1P1 (eq ▸ hxP2)
    have hxy2 : x ≠ y2 := fun eq => Finset.disjoint_left.mp hP12_disj hy2P1 (eq ▸ hxP2)
    obtain ⟨j1, hj1⟩ := card_pos.mp (by rw [(mem_filter.mp hy1P1).2]; omega : 0 < (T y1).card)
    obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [(mem_filter.mp hy2P1).2]; omega : 0 < (T y2).card)
    have hj1_eq : j1 = t + 1 := fin5_not_dist2_pair t j1
      (hRuleC z hznot x hxL2 y1 hy1L2 hxy1 hzx hzy1 t (ht.symm ▸ by simp) j1 hj1)
      (hRuleC z hznot x hxL2 y1 hy1L2 hxy1 hzx hzy1 (t + 2) (ht.symm ▸ by simp) j1 hj1)
    have hj2_eq : j2 = t + 1 := fin5_not_dist2_pair t j2
      (hRuleC z hznot x hxL2 y2 hy2L2 hxy2 hzx hzy2 t (ht.symm ▸ by simp) j2 hj2)
      (hRuleC z hznot x hxL2 y2 hy2L2 hxy2 hzx hzy2 (t + 2) (ht.symm ▸ by simp) j2 hj2)
    have hy1u : G.Adj y1 (u (t + 1)) := hj1_eq ▸ (mem_filter.mp hj1).2
    have hy2u : G.Adj y2 (u (t + 1)) := hj2_eq ▸ (mem_filter.mp hj2).2
    rcases c4_free_of_no_c4 no4 hzy1 hy1u hy2u.symm hzy2.symm with h | h
    · exact False.elim (hznot (mem_union_right C (h ▸ mem_image_of_mem u (mem_univ _))))
    · exact h
  have hL3_free_deg_P1 : ∀ z ∈ L3_free, (G.neighborFinset z ∩ P1).card ≤ 2 := by
    intro z hz
    have hzL3 : z ∈ L3 := (mem_sdiff.mp hz).1
    have hznot : z ∉ C ∪ L1 := fun h => (mem_sdiff.mp hzL3).2 (mem_union_left L2 h)
    let Nz : Finset V := G.neighborFinset z ∩ P1
    let Iz : Finset (Fin 5) := Nz.biUnion T
    have hcard_le : Nz.card ≤ Iz.card := by
      have hex_idx : ∀ y ∈ Nz, ∃ i : Fin 5, i ∈ T y := fun y hy =>
        card_pos.mp (by rw [(mem_filter.mp (mem_inter.mp hy).2).2]; omega : 0 < (T y).card)
      let f : V → Fin 5 := fun y => if h : y ∈ Nz then Classical.choose (hex_idx y h) else 0
      have hf_mem : ∀ y ∈ Nz, f y ∈ Iz := by
        intro y hy
        have hfy : f y ∈ T y := by simp only [f, dif_pos hy]; exact Classical.choose_spec (hex_idx y hy)
        exact mem_biUnion.mpr ⟨y, hy, hfy⟩
      have hf_inj : Set.InjOn f (Nz : Set V) := by
        intro y1 hy1 y2 hy2 hfeq
        have hy1' : y1 ∈ Nz := mem_coe.mp hy1
        have hy2' : y2 ∈ Nz := mem_coe.mp hy2
        have h1 : f y1 ∈ T y1 := by simp only [f, dif_pos hy1']; exact Classical.choose_spec (hex_idx y1 hy1')
        have h2 : f y2 ∈ T y2 := by simp only [f, dif_pos hy2']; exact Classical.choose_spec (hex_idx y2 hy2')
        have hzy1 : G.Adj z y1 := (mem_neighborFinset G _ _).1 (mem_inter.mp hy1').1
        have hzy2 : G.Adj z y2 := (mem_neighborFinset G _ _).1 (mem_inter.mp hy2').1
        have hy1u : G.Adj y1 (u (f y1)) := (mem_filter.mp h1).2
        have hy2u : G.Adj y2 (u (f y1)) := hfeq ▸ (mem_filter.mp h2).2
        rcases c4_free_of_no_c4 no4 hzy1 hy1u hy2u.symm hzy2.symm with h | h
        · exact False.elim (hznot (mem_union_right C (h ▸ mem_image_of_mem u (mem_univ _))))
        · exact h
      exact card_le_card_of_injOn f (fun y hy => hf_mem y hy) hf_inj
    have hIz_le2 : Iz.card ≤ 2 := by
      refine fin5_no_dist2_card_le_two Iz fun i hi j hj => ?_
      obtain ⟨y1, hy1, hi1⟩ := mem_biUnion.mp hi
      obtain ⟨y2, hy2, hj2⟩ := mem_biUnion.mp hj
      by_cases hy12 : y1 = y2
      · subst hy12
        have hc1 : (T y1).card = 1 := (mem_filter.mp (mem_inter.mp hy1).2).2
        obtain ⟨k, hk⟩ := card_eq_one.mp hc1
        have hik : i = k := mem_singleton.mp (hk ▸ hi1)
        have hjk : j = k := mem_singleton.mp (hk ▸ hj2)
        rw [hik, hjk]
        fin_cases k <;> decide
      · exact hRuleC z hznot y1 (mem_filter.mp (mem_inter.mp hy1).2).1
          y2 (mem_filter.mp (mem_inter.mp hy2).2).1 hy12
          ((mem_neighborFinset G _ _).1 (mem_inter.mp hy1).1)
          ((mem_neighborFinset G _ _).1 (mem_inter.mp hy2).1) i hi1 j hj2
    exact hcard_le.trans hIz_le2
  have hP1_hit_bound : P1_hit.card ≤ L3_hit.card + 2 * L3_free.card := by
    have h1 : P1_hit.card = ∑ y ∈ P1_hit, (G.neighborFinset y ∩ L3).card := by
      calc P1_hit.card = ∑ _y ∈ P1_hit, 1 := by simp
        _ = ∑ y ∈ P1_hit, (G.neighborFinset y ∩ L3).card :=
          sum_congr rfl fun y hy => (hP1_hit_to_L3 y hy).symm
    have h2 : ∑ y ∈ P1_hit, (G.neighborFinset y ∩ L3).card ≤
        ∑ y ∈ P1, (G.neighborFinset y ∩ L3).card :=
      sum_le_sum_of_subset (filter_subset _ P1)
    have h3s : ∑ y ∈ P1, (G.neighborFinset y ∩ L3).card =
        ∑ z ∈ L3_hit, (G.neighborFinset z ∩ P1).card +
        ∑ z ∈ L3_free, (G.neighborFinset z ∩ P1).card := by
      rw [double_count_adj P1 L3]
      have hun : L3_hit ∪ L3_free = L3 := union_sdiff_of_subset (filter_subset _ L3)
      rw [← hun, sum_union disjoint_sdiff]
    have h4 : ∑ z ∈ L3_hit, (G.neighborFinset z ∩ P1).card ≤ L3_hit.card :=
      (sum_le_sum hL3_hit_deg_P1).trans (by simp)
    have h5 : ∑ z ∈ L3_free, (G.neighborFinset z ∩ P1).card ≤ 2 * L3_free.card :=
      (sum_le_sum hL3_free_deg_P1).trans (by simp [mul_comm])
    omega
  have heven : 2 ∣ Fintype.card V := cubic_even_card h3
  have hcard18 : 18 ≤ Fintype.card V := by omega
  refine ⟨hcard18, ?_⟩
  by_cases hP1_ne : P1.Nonempty
  · obtain ⟨y, hyP1⟩ := hP1_ne
    have hyL2 : y ∈ L2 := (mem_filter.mp hyP1).1
    have hynot : y ∉ C ∪ L1 := (mem_sdiff.mp (mem_filter.mp hyL2).1).2
    obtain ⟨j, hj_eq⟩ := card_eq_one.mp (mem_filter.mp hyP1).2
    have hTj : ∀ k : Fin 5, G.Adj y (u k) ↔ k = j := fun k => by
      have : k ∈ T y ↔ k = j := by rw [hj_eq, mem_singleton]
      simpa [T] using this
    have hex_i : ∃ i : Fin 5, (i = j + 2 ∨ i = j + 3) ∧ ¬ G.Adj (u i) (u j) := by
      by_cases h2 : G.Adj (u (j + 2)) (u j)
      · refine ⟨j + 3, Or.inr rfl, fun h3a => hu_no_both j ⟨h2.symm, h3a.symm⟩⟩
      · exact ⟨j + 2, Or.inl rfl, h2⟩
    obtain ⟨i, hi_dist, hnu_ij⟩ := hex_i
    refine ⟨c i, y, walk_ge_four ?_ ?_ ?_ ?_⟩
    · intro eq; exact hynot (mem_union_left L1 (eq ▸ mem_image_of_mem c (mem_univ i)))
    · intro hadj; exact hno_adj_C y hynot i hadj.symm
    · rintro w ⟨hciw, hwy⟩
      have hwN : w ∈ G.neighborFinset (c i) := (mem_neighborFinset G _ _).2 hciw
      rw [hNc i] at hwN
      simp only [mem_insert, mem_singleton] at hwN
      rcases hwN with rfl | rfl | rfl
      · exact hno_adj_C y hynot (i + 1) hwy.symm
      · exact hno_adj_C y hynot (i + 4) hwy.symm
      · have hij : i = j := (hTj i).1 hwy.symm
        rcases hi_dist with h | h <;> rw [h] at hij <;> revert hij <;> fin_cases j <;> decide
    · rintro w1 w2 ⟨hciw1, hw12, hw2y⟩
      have hw1N : w1 ∈ G.neighborFinset (c i) := (mem_neighborFinset G _ _).2 hciw1
      rw [hNc i] at hw1N
      simp only [mem_insert, mem_singleton] at hw1N
      rcases hw1N with rfl | rfl | rfl
      · have hw2N : w2 ∈ G.neighborFinset (c (i + 1)) := (mem_neighborFinset G _ _).2 hw12
        rw [hNc (i + 1)] at hw2N
        simp only [mem_insert, mem_singleton] at hw2N
        rcases hw2N with rfl | rfl | rfl
        · exact hno_adj_C y hynot (i + 1 + 1) hw2y.symm
        · exact hno_adj_C y hynot (i + 1 + 4) hw2y.symm
        · have hij : i + 1 = j := (hTj (i + 1)).1 hw2y.symm
          rcases hi_dist with h | h <;> rw [h] at hij <;> revert hij <;> fin_cases j <;> decide
      · have hw2N : w2 ∈ G.neighborFinset (c (i + 4)) := (mem_neighborFinset G _ _).2 hw12
        rw [hNc (i + 4)] at hw2N
        simp only [mem_insert, mem_singleton] at hw2N
        rcases hw2N with rfl | rfl | rfl
        · exact hno_adj_C y hynot (i + 4 + 1) hw2y.symm
        · exact hno_adj_C y hynot (i + 4 + 4) hw2y.symm
        · have hij : i + 4 = j := (hTj (i + 4)).1 hw2y.symm
          rcases hi_dist with h | h <;> rw [h] at hij <;> revert hij <;> fin_cases j <;> decide
      · have hw2U : w2 ∈ C ∪ L1 ∪ L2 ∪ L3 := huniv.symm ▸ mem_univ w2
        simp only [mem_union] at hw2U
        rcases hw2U with ((hw2C | hw21) | hw22) | hw23
        · obtain ⟨k, _, rfl⟩ := mem_image.mp hw2C
          exact hno_adj_C y hynot k hw2y.symm
        · obtain ⟨k, _, rfl⟩ := mem_image.mp hw21
          have hkj : k = j := (hTj k).1 hw2y.symm
          exact hnu_ij (hkj ▸ hw12)
        · have hrule := hRuleA w2 hw22 y hyL2 hw2y
            i (mem_filter.mpr ⟨mem_univ i, hw12.symm⟩) j ((hTj j).2 rfl |> fun h => mem_filter.mpr ⟨mem_univ j, h⟩)
          rcases hi_dist with rfl | rfl
          · exact hrule.2 (by fin_cases j <;> decide)
          · exact hrule.1 (by fin_cases j <;> decide)
        · exact hno_adj_L1_L3 w2 hw23 i hw12.symm
  ·
    have hP1_empty : P1 = ∅ := not_nonempty_iff_eq_empty.mp hP1_ne
    have hP1_zero : P1.card = 0 := card_eq_zero.mpr hP1_empty
    have hP2_ne : P2.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hxP2⟩ := hP2_ne
    have hxL2 : x ∈ L2 := (mem_filter.mp hxP2).1
    obtain ⟨t, ht⟩ := hP2_pair x hxP2
    have hdeg_L3_x : (G.neighborFinset x ∩ L3).card = 1 := by
      have hdeg := hL2_deg_split x hxL2
      have hL1d : (G.neighborFinset x ∩ L1).card = 2 := by
        rw [← hT_card_eq x, (mem_filter.mp hxP2).2]
      have hP1d : (G.neighborFinset x ∩ P1).card = 0 := by rw [hP1_empty, inter_empty, card_empty]
      have hP2d : (G.neighborFinset x ∩ P2).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        exact hP2_indep x hxP2 w (mem_inter.mp hw).2 ((mem_neighborFinset G _ _).1 (mem_inter.mp hw).1)
      omega
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ L3).card)
    have hxz : G.Adj x z := (mem_neighborFinset G _ _).1 (mem_inter.mp hz).1
    have hzL3 : z ∈ L3 := (mem_inter.mp hz).2
    have hznot : z ∉ C ∪ L1 := fun h => (mem_sdiff.mp hzL3).2 (mem_union_left L2 h)
    refine ⟨c (t + 3), z, walk_ge_four ?_ ?_ ?_ ?_⟩
    · intro eq; exact hznot (mem_union_left L1 (eq ▸ mem_image_of_mem c (mem_univ _)))
    · intro hadj; exact hno_adj_C z hznot (t + 3) hadj.symm
    · rintro w ⟨hcw, hwz⟩
      have hwN : w ∈ G.neighborFinset (c (t + 3)) := (mem_neighborFinset G _ _).2 hcw
      rw [hNc (t + 3)] at hwN
      simp only [mem_insert, mem_singleton] at hwN
      rcases hwN with rfl | rfl | rfl
      · exact hno_adj_C z hznot (t + 3 + 1) hwz.symm
      · exact hno_adj_C z hznot (t + 3 + 4) hwz.symm
      · exact hno_adj_L1_L3 z hzL3 (t + 3) hwz.symm
    · rintro w1 w2 ⟨hcw1, hw12, hw2z⟩
      have hw1N : w1 ∈ G.neighborFinset (c (t + 3)) := (mem_neighborFinset G _ _).2 hcw1
      rw [hNc (t + 3)] at hw1N
      simp only [mem_insert, mem_singleton] at hw1N
      rcases hw1N with rfl | rfl | rfl
      · have hw2N : w2 ∈ G.neighborFinset (c (t + 3 + 1)) := (mem_neighborFinset G _ _).2 hw12
        rw [hNc (t + 3 + 1)] at hw2N
        simp only [mem_insert, mem_singleton] at hw2N
        rcases hw2N with rfl | rfl | rfl
        · exact hno_adj_C z hznot _ hw2z.symm
        · exact hno_adj_C z hznot _ hw2z.symm
        · exact hno_adj_L1_L3 z hzL3 _ hw2z.symm
      · have hw2N : w2 ∈ G.neighborFinset (c (t + 3 + 4)) := (mem_neighborFinset G _ _).2 hw12
        rw [hNc (t + 3 + 4)] at hw2N
        simp only [mem_insert, mem_singleton] at hw2N
        rcases hw2N with rfl | rfl | rfl
        · exact hno_adj_C z hznot _ hw2z.symm
        · exact hno_adj_C z hznot _ hw2z.symm
        · exact hno_adj_L1_L3 z hzL3 _ hw2z.symm
      · have hw2U : w2 ∈ C ∪ L1 ∪ L2 ∪ L3 := huniv.symm ▸ mem_univ w2
        simp only [mem_union] at hw2U
        rcases hw2U with ((hw2C | hw21) | hw22) | hw23
        · obtain ⟨k, _, rfl⟩ := mem_image.mp hw2C
          exact hno_adj_C z hznot k hw2z.symm
        · obtain ⟨k, _, rfl⟩ := mem_image.mp hw21
          exact hno_adj_L1_L3 z hzL3 k hw2z.symm
        · have hw2P2 : w2 ∈ P2 := by
            rw [← hP12_union, hP1_empty, empty_union] at hw22
            exact hw22
          have hwx : w2 ≠ x := by
            intro eq; subst eq
            have hmem : t + 3 ∈ T w2 := mem_filter.mpr ⟨mem_univ _, hw12.symm⟩
            rw [ht] at hmem
            revert hmem; fin_cases t <;> decide
          have hsub : ({x, w2} : Finset V) ⊆ G.neighborFinset z ∩ P2 := by
            intro q hq
            simp only [mem_insert, mem_singleton] at hq
            rcases hq with hq | hq
            · rw [hq]; exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 hxz.symm, hxP2⟩
            · rw [hq]; exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).2 hw2z.symm, hw2P2⟩
          have h2c : ({x, w2} : Finset V).card = 2 := card_pair hwx.symm
          have hle1 := hdeg_P2_le1 z hznot
          have := card_le_card hsub
          omega
        · exact hno_adj_L1_L3 w2 hw23 (t + 3) hw12.symm
end Girth5Bound
section Girth6Bound
private lemma cubic_girth6_rooted_analysis
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V)
    (h3 : ∀ v : V, G.degree v = 3)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    22 ≤ Fintype.card V ∧ ∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length := by
  classical
  let L0 : Finset V := {r}
  let L1 : Finset V := G.neighborFinset r
  have hL0_card : L0.card = 1 := card_singleton r
  have hL1_card : L1.card = 3 := by rw [card_neighborFinset_eq_degree, h3 r]
  have h01 : Disjoint L0 L1 := by
    rw [disjoint_singleton_left, mem_neighborFinset]; exact G.loopless.irrefl r
  have hL1_indep : ∀ b1 ∈ L1, ∀ b2 ∈ L1, ¬ G.Adj b1 b2 := fun b1 hb1 b2 hb2 hadj =>
    htri r b1 b2 ((mem_neighborFinset G r b1).1 hb1) hadj ((mem_neighborFinset G r b2).1 hb2).symm
  let C : V → Finset V := fun b => (G.neighborFinset b).erase r
  have hC_card : ∀ b ∈ L1, (C b).card = 2 := by
    intro b hb
    have hrb : G.Adj r b := (mem_neighborFinset G r b).1 hb
    rw [card_erase_of_mem ((mem_neighborFinset G b r).2 hrb.symm), card_neighborFinset_eq_degree, h3 b]
  let L2 : Finset V := L1.biUnion C
  have hC_disj : ∀ b1 ∈ L1, ∀ b2 ∈ L1, b1 ≠ b2 → Disjoint (C b1) (C b2) := by
    intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hrb1 : G.Adj r b1 := (mem_neighborFinset G r b1).1 hb1
    have hrb2 : G.Adj r b2 := (mem_neighborFinset G r b2).1 hb2
    have hpr : p ≠ r := (mem_erase.mp hp1).1
    have hb1p : G.Adj b1 p := (mem_neighborFinset G b1 p).1 (mem_erase.mp hp1).2
    have hb2p : G.Adj b2 p := (mem_neighborFinset G b2 p).1 (mem_erase.mp hp2).2
    rcases c4_free_of_no_c4 no4 hrb1 hb1p hb2p.symm hrb2.symm with h | h
    · exact hpr h.symm
    · exact hne h
  have hL2_card : L2.card = 6 := by
    rw [card_biUnion (fun b1 hb1 b2 hb2 hne => hC_disj b1 hb1 b2 hb2 hne),
      sum_congr rfl hC_card, sum_const, smul_eq_mul, hL1_card]
  have h02 : Disjoint L0 L2 := by
    rw [disjoint_singleton_left]
    intro hr2
    obtain ⟨b, _, hrb⟩ := mem_biUnion.mp hr2
    exact (mem_erase.mp hrb).1 rfl
  have h12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro b1 hb1 hb2
    obtain ⟨b2, hb2L1, hmem⟩ := mem_biUnion.mp hb2
    exact hL1_indep b2 hb2L1 b1 hb1 ((mem_neighborFinset G b2 b1).1 (mem_erase.mp hmem).2)
  have hL012_card : (L0 ∪ L1 ∪ L2).card = 10 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h02, h12⟩),
      card_union_of_disjoint h01, hL0_card, hL1_card, hL2_card]
  have hex_br : ∀ p : V, p ∈ L2 → ∃ b ∈ L1, G.Adj b p := by
    intro p hp
    obtain ⟨b, hbL1, hmem⟩ := mem_biUnion.mp hp
    exact ⟨b, hbL1, (mem_neighborFinset G b p).1 (mem_erase.mp hmem).2⟩
  let br : V → V := fun p => if h : p ∈ L2 then Classical.choose (hex_br p h) else r
  have hbr_mem : ∀ p ∈ L2, br p ∈ L1 := by
    intro p hp; simp only [br, dif_pos hp]; exact (Classical.choose_spec (hex_br p hp)).1
  have hbr_adj : ∀ p ∈ L2, G.Adj (br p) p := by
    intro p hp; simp only [br, dif_pos hp]; exact (Classical.choose_spec (hex_br p hp)).2
  have hbr_uniq : ∀ p ∈ L2, ∀ b ∈ L1, G.Adj b p → b = br p := by
    intro p hp b hb hbp
    have hpr : p ≠ r := fun eq => Finset.disjoint_left.mp h02 (mem_singleton.mpr eq) hp
    by_contra hne
    exact Finset.disjoint_left.mp (hC_disj b hb (br p) (hbr_mem p hp) hne)
      (mem_erase.mpr ⟨hpr, (mem_neighborFinset G b p).2 hbp⟩)
      (mem_erase.mpr ⟨hpr, (mem_neighborFinset G (br p) p).2 (hbr_adj p hp)⟩)
  have hmem_C_iff : ∀ b ∈ L1, ∀ p : V, p ∈ C b ↔ p ∈ L2 ∧ br p = b := by
    intro b hb p
    constructor
    · intro hpC
      have hp2 : p ∈ L2 := mem_biUnion.mpr ⟨b, hb, hpC⟩
      exact ⟨hp2, (hbr_uniq p hp2 b hb ((mem_neighborFinset G b p).1 (mem_erase.mp hpC).2)).symm⟩
    · rintro ⟨hp2, hbr⟩
      have hpr : p ≠ r := fun eq => Finset.disjoint_left.mp h02 (mem_singleton.mpr eq) hp2
      exact mem_erase.mpr ⟨hpr, (mem_neighborFinset G b p).2 (hbr ▸ hbr_adj p hp2)⟩
  have hL2_indep : ∀ p1 ∈ L2, ∀ p2 ∈ L2, ¬ G.Adj p1 p2 := by
    intro p1 hp1 p2 hp2 h12a
    by_cases hbr : br p1 = br p2
    · exact htri (br p1) p1 p2 (hbr_adj p1 hp1) h12a (hbr ▸ hbr_adj p2 hp2).symm
    · have hb1 : br p1 ∈ L1 := hbr_mem p1 hp1
      have hb2 : br p2 ∈ L1 := hbr_mem p2 hp2
      have hrb1 : G.Adj r (br p1) := (mem_neighborFinset G r _).1 hb1
      have hrb2 : G.Adj r (br p2) := (mem_neighborFinset G r _).1 hb2
      have h0_1 : ∀ x ∈ L1, r ≠ x := fun x hx eq =>
        Finset.disjoint_left.mp h01 (mem_singleton_self r) (eq ▸ hx)
      have h0_2 : ∀ x ∈ L2, r ≠ x := fun x hx eq =>
        Finset.disjoint_left.mp h02 (mem_singleton_self r) (eq ▸ hx)
      have h1_2 : ∀ x ∈ L1, ∀ y ∈ L2, x ≠ y := fun x hx y hy eq =>
        Finset.disjoint_left.mp h12 hx (eq ▸ hy)
      exact no5 (cycle5
        (nodup5 (h1_2 _ hb1 _ hp1) (h1_2 _ hb1 _ hp2) hbr (h0_1 _ hb1).symm
          (G.ne_of_adj h12a) (h1_2 _ hb2 _ hp1).symm (h0_2 _ hp1).symm
          (h1_2 _ hb2 _ hp2).symm (h0_2 _ hp2).symm (h0_1 _ hb2).symm)
        hrb1 (hbr_adj p1 hp1) h12a (hbr_adj p2 hp2).symm hrb2.symm)
  let L3 : Finset V := (univ \ (L0 ∪ L1 ∪ L2)).filter fun v => (G.neighborFinset v ∩ L2).Nonempty
  let L4 : Finset V := univ \ (L0 ∪ L1 ∪ L2 ∪ L3)
  have h012_3_disj : Disjoint (L0 ∪ L1 ∪ L2) L3 := by
    rw [Finset.disjoint_right]; intro x hx; exact (mem_sdiff.mp (mem_filter.mp hx).1).2
  have h0123_4_disj : Disjoint (L0 ∪ L1 ∪ L2 ∪ L3) L4 := disjoint_sdiff
  have huniv : L0 ∪ L1 ∪ L2 ∪ L3 ∪ L4 = univ := by ext x; simp [L4]
  have hcardV : Fintype.card V = 10 + L3.card + L4.card := by
    have h1 : (L0 ∪ L1 ∪ L2 ∪ L3 ∪ L4).card = Fintype.card V := by rw [huniv, card_univ]
    rw [card_union_of_disjoint h0123_4_disj, card_union_of_disjoint h012_3_disj, hL012_card] at h1
    omega
  have hno_adj_r : ∀ w : V, w ∉ L0 ∪ L1 ∪ L2 → ¬ G.Adj w r := fun w hw hadj =>
    hw (mem_union_left L2 (mem_union_right L0 ((mem_neighborFinset G r w).2 hadj.symm)))
  have hno_adj_L1 : ∀ w : V, w ∉ L0 ∪ L1 ∪ L2 → ∀ b ∈ L1, ¬ G.Adj w b := by
    intro w hw b hb hadj
    have hwr : w ≠ r := fun eq => hw (mem_union_left L2 (mem_union_left L1 (mem_singleton.mpr eq)))
    have hw2 : w ∈ L2 := mem_biUnion.mpr ⟨b, hb, mem_erase.mpr ⟨hwr, (mem_neighborFinset G b w).2 hadj.symm⟩⟩
    exact hw (mem_union_right (L0 ∪ L1) hw2)
  have hno_adj_L2_L4 : ∀ z ∈ L4, ∀ p ∈ L2, ¬ G.Adj z p := by
    intro z hz p hp hadj
    have hznot : z ∉ L0 ∪ L1 ∪ L2 ∪ L3 := (mem_sdiff.mp hz).2
    have hz012 : z ∉ L0 ∪ L1 ∪ L2 := fun h => hznot (mem_union_left L3 h)
    have hz3 : z ∈ L3 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, hz012⟩,
      ⟨p, mem_inter.mpr ⟨(mem_neighborFinset G z p).2 hadj, hp⟩⟩⟩
    exact hznot (mem_union_right (L0 ∪ L1 ∪ L2) hz3)
  have hL2_deg_L3 : ∀ p ∈ L2, (G.neighborFinset p ∩ L3).card = 2 := by
    intro p hp
    have heq : G.neighborFinset p ∩ L3 = (G.neighborFinset p).erase (br p) := by
      ext w
      simp only [mem_inter, mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨hpw, hw3⟩
        refine ⟨?_, hpw⟩
        intro eq
        exact (mem_sdiff.mp (mem_filter.mp hw3).1).2
          (mem_union_left L2 (mem_union_right L0 (eq ▸ hbr_mem p hp)))
      · rintro ⟨hwbr, hpw⟩
        have hw012 : w ∉ L0 ∪ L1 ∪ L2 := by
          intro hmem
          simp only [mem_union] at hmem
          rcases hmem with (hw0 | hw1) | hw2
          · rw [mem_singleton.mp hw0] at hpw
            exact htri r (br p) p ((mem_neighborFinset G r _).1 (hbr_mem p hp)) (hbr_adj p hp) hpw
          · exact hwbr (hbr_uniq p hp w hw1 hpw.symm)
          · exact hL2_indep p hp w hw2 hpw
        exact ⟨hpw, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hw012⟩,
          ⟨p, mem_inter.mpr ⟨(mem_neighborFinset G w p).2 hpw.symm, hp⟩⟩⟩⟩
    rw [heq, card_erase_of_mem ((mem_neighborFinset G p (br p)).2 (hbr_adj p hp).symm),
      card_neighborFinset_eq_degree, h3 p]
  have hsum_L3_L2 : ∑ v ∈ L3, (G.neighborFinset v ∩ L2).card = 12 := by
    rw [double_count_adj L3 L2, sum_congr rfl hL2_deg_L3, sum_const, smul_eq_mul, hL2_card]
  have hbr_inj_on_N2 : ∀ v ∈ L3, Set.InjOn br ((G.neighborFinset v ∩ L2 : Finset V) : Set V) := by
    intro v hv p1 hp1 p2 hp2 hbreq
    have hp1' := mem_coe.mp hp1
    have hp2' := mem_coe.mp hp2
    have hvp1 : G.Adj v p1 := (mem_neighborFinset G v p1).1 (mem_inter.mp hp1').1
    have hvp2 : G.Adj v p2 := (mem_neighborFinset G v p2).1 (mem_inter.mp hp2').1
    have hp1L2 : p1 ∈ L2 := (mem_inter.mp hp1').2
    have hp2L2 : p2 ∈ L2 := (mem_inter.mp hp2').2
    rcases c4_free_of_no_c4 no4 hvp1 (hbr_adj p1 hp1L2).symm (hbreq ▸ hbr_adj p2 hp2L2) hvp2.symm with h | h
    · exact False.elim ((mem_sdiff.mp (mem_filter.mp hv).1).2
        (mem_union_left L2 (mem_union_right L0 (h ▸ hbr_mem p1 hp1L2))))
    · exact h
  have hN2_bounds : ∀ v ∈ L3, 1 ≤ (G.neighborFinset v ∩ L2).card ∧ (G.neighborFinset v ∩ L2).card ≤ 3 := by
    intro v hv
    refine ⟨card_pos.mpr (mem_filter.mp hv).2, ?_⟩
    calc (G.neighborFinset v ∩ L2).card
        ≤ L1.card := card_le_card_of_injOn br
          (fun p hp => hbr_mem p (mem_inter.mp hp).2) (hbr_inj_on_N2 v hv)
      _ = 3 := hL1_card
  let A1 : Finset V := L3.filter fun v => (G.neighborFinset v ∩ L2).card = 1
  let A2 : Finset V := L3.filter fun v => (G.neighborFinset v ∩ L2).card = 2
  let A3 : Finset V := L3.filter fun v => (G.neighborFinset v ∩ L2).card = 3
  have hA12_disj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hA13_disj : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hA23_disj : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hA_union : A1 ∪ A2 ∪ A3 = L3 := by
    ext v; simp only [A1, A2, A3, mem_union, mem_filter]
    constructor
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    · intro hv
      obtain ⟨h1, h3'⟩ := hN2_bounds v hv
      have hc : (G.neighborFinset v ∩ L2).card = 1 ∨ (G.neighborFinset v ∩ L2).card = 2 ∨
          (G.neighborFinset v ∩ L2).card = 3 := by omega
      rcases hc with h | h | h
      · exact Or.inl (Or.inl ⟨hv, h⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
      · exact Or.inr ⟨hv, h⟩
  have hL3_card_split : A1.card + A2.card + A3.card = L3.card := by
    rw [← hA_union, card_union_of_disjoint (disjoint_union_left.mpr ⟨hA13_disj, hA23_disj⟩),
      card_union_of_disjoint hA12_disj]
  have hL3_L2_eq : A1.card + 2 * A2.card + 3 * A3.card = 12 := by
    have h := hsum_L3_L2
    rw [← hA_union, sum_union (disjoint_union_left.mpr ⟨hA13_disj, hA23_disj⟩),
      sum_union hA12_disj] at h
    have hs1 : ∑ v ∈ A1, (G.neighborFinset v ∩ L2).card = A1.card := by
      calc ∑ v ∈ A1, (G.neighborFinset v ∩ L2).card = ∑ _v ∈ A1, 1 :=
            sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = A1.card := by simp
    have hs2 : ∑ v ∈ A2, (G.neighborFinset v ∩ L2).card = 2 * A2.card := by
      calc ∑ v ∈ A2, (G.neighborFinset v ∩ L2).card = ∑ _v ∈ A2, 2 :=
            sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 2 * A2.card := by simp [mul_comm]
    have hs3 : ∑ v ∈ A3, (G.neighborFinset v ∩ L2).card = 3 * A3.card := by
      calc ∑ v ∈ A3, (G.neighborFinset v ∩ L2).card = ∑ _v ∈ A3, 3 :=
            sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 3 * A3.card := by simp [mul_comm]
    rw [hs1, hs2, hs3] at h
    exact h
  have hne_01 : ∀ x ∈ L1, r ≠ x := fun x hx eq =>
    Finset.disjoint_left.mp h01 (mem_singleton_self r) (eq ▸ hx)
  have hne_02 : ∀ x ∈ L2, r ≠ x := fun x hx eq =>
    Finset.disjoint_left.mp h02 (mem_singleton_self r) (eq ▸ hx)
  have hne_12 : ∀ x ∈ L1, ∀ y ∈ L2, x ≠ y := fun x hx y hy eq =>
    Finset.disjoint_left.mp h12 hx (eq ▸ hy)
  have hne_out : ∀ w : V, w ∉ L0 ∪ L1 ∪ L2 →
      (w ≠ r ∧ (∀ x ∈ L1, w ≠ x) ∧ (∀ y ∈ L2, w ≠ y)) := fun w hw =>
    ⟨fun eq => hw (mem_union_left L2 (mem_union_left L1 (mem_singleton.mpr eq))),
     fun x hx eq => hw (mem_union_left L2 (mem_union_right L0 (eq ▸ hx))),
     fun y hy eq => hw (mem_union_right (L0 ∪ L1) (eq ▸ hy))⟩
  have hMaster1 : ∀ u ∈ L3, ∀ w ∈ L3, u ≠ w →
      ∀ p ∈ L2, G.Adj u p → G.Adj w p →
      ∀ q1 ∈ L2, G.Adj u q1 → ∀ q2 ∈ L2, G.Adj w q2 →
      br q1 ≠ br p → br q2 ≠ br p → br q1 ≠ br q2 → False := by
    intro u hu w hw huw p hp hup hwp q1 hq1 huq1 q2 hq2 hwq2 h1p h2p h12b
    have hu_out := hne_out u (mem_sdiff.mp (mem_filter.mp hu).1).2
    have hw_out := hne_out w (mem_sdiff.mp (mem_filter.mp hw).1).2
    have hb1 : br q1 ∈ L1 := hbr_mem q1 hq1
    have hb2 : br q2 ∈ L1 := hbr_mem q2 hq2
    have hpq1 : p ≠ q1 := fun eq => h1p (eq ▸ rfl)
    have hpq2 : p ≠ q2 := fun eq => h2p (eq ▸ rfl)
    have hq12 : q1 ≠ q2 := fun eq => h12b (eq ▸ rfl)
    exact no8 (cycle8
      (nodup8
        (hu_out.2.2 q1 hq1) (hu_out.2.1 _ hb1) hu_out.1 (hu_out.2.1 _ hb2)
        (hu_out.2.2 q2 hq2) huw (hu_out.2.2 p hp)
        (hne_12 _ hb1 _ hq1).symm (hne_02 _ hq1).symm (hne_12 _ hb2 _ hq1).symm
        hq12 (hw_out.2.2 q1 hq1).symm hpq1.symm
        (hne_01 _ hb1).symm h12b (hne_12 _ hb1 _ hq2) (hw_out.2.1 _ hb1).symm (hne_12 _ hb1 _ hp)
        (hne_01 _ hb2) (hne_02 _ hq2) hw_out.1.symm (hne_02 _ hp)
        (hne_12 _ hb2 _ hq2) (hw_out.2.1 _ hb2).symm (hne_12 _ hb2 _ hp)
        (hw_out.2.2 q2 hq2).symm hpq2.symm
        (hw_out.2.2 p hp))
      hup.symm huq1 (hbr_adj q1 hq1).symm ((mem_neighborFinset G r _).1 hb1).symm
      ((mem_neighborFinset G r _).1 hb2) (hbr_adj q2 hq2) hwq2.symm hwp)
  have hMaster2 : ∀ u ∈ L3, ∀ w ∈ L3, u ≠ w →
      ∀ p1 ∈ L2, G.Adj u p1 → ∀ p2 ∈ L2, G.Adj u p2 →
      ∀ q1 ∈ L2, G.Adj w q1 → ∀ q2 ∈ L2, G.Adj w q2 →
      br p1 = br q1 → br p2 = br q2 → br p1 ≠ br p2 → p1 ≠ q1 → p2 ≠ q2 → False := by
    intro u hu w hw huw p1 hp1 hup1 p2 hp2 hup2 q1 hq1 hwq1 q2 hq2 hwq2 hb1eq hb2eq hb12 hpq1 hpq2
    have hu_out := hne_out u (mem_sdiff.mp (mem_filter.mp hu).1).2
    have hw_out := hne_out w (mem_sdiff.mp (mem_filter.mp hw).1).2
    have hb1 : br p1 ∈ L1 := hbr_mem p1 hp1
    have hb2 : br p2 ∈ L1 := hbr_mem p2 hp2
    have hp12 : p1 ≠ p2 := fun eq => hb12 (eq ▸ rfl)
    have hp1q2 : p1 ≠ q2 := fun eq => hb12 (by rw [eq, ← hb2eq])
    have hp2q1 : p2 ≠ q1 := fun eq => hb12 (by rw [hb1eq, ← eq])
    have hq12 : q1 ≠ q2 := fun eq => hb12 (by rw [hb1eq, eq, ← hb2eq])
    exact no8 (cycle8
      (nodup8
        (hu_out.2.2 p1 hp1).symm hp12 (hne_12 _ hb2 _ hp1).symm hp1q2
        (hw_out.2.2 p1 hp1).symm hpq1 (hne_12 _ hb1 _ hp1).symm
        (hu_out.2.2 p2 hp2) (hu_out.2.1 _ hb2) (hu_out.2.2 q2 hq2) huw
        (hu_out.2.2 q1 hq1) (hu_out.2.1 _ hb1)
        (hne_12 _ hb2 _ hp2).symm hpq2 (hw_out.2.2 p2 hp2).symm hp2q1 (hne_12 _ hb1 _ hp2).symm
        (hne_12 _ hb2 _ hq2) (hw_out.2.1 _ hb2).symm (hne_12 _ hb2 _ hq1) hb12.symm
        (hw_out.2.2 q2 hq2).symm hq12.symm (hne_12 _ hb1 _ hq2).symm
        (hw_out.2.2 q1 hq1) (hw_out.2.1 _ hb1)
        (hne_12 _ hb1 _ hq1).symm)
      (hbr_adj p1 hp1) hup1.symm hup2 (hbr_adj p2 hp2).symm
      (hb2eq ▸ hbr_adj q2 hq2) hwq2.symm hwq1 (hb1eq ▸ hbr_adj q1 hq1).symm)
  have hMaster3 : ∀ w : V, w ∉ L0 ∪ L1 ∪ L2 →
      ∀ v1 ∈ L3, ∀ v2 ∈ L3, v1 ≠ v2 → G.Adj w v1 → G.Adj w v2 →
      ∀ p1 ∈ L2, G.Adj v1 p1 → ∀ p2 ∈ L2, G.Adj v2 p2 → br p1 = br p2 := by
    intro w hw v1 hv1 v2 hv2 hv12 hwv1 hwv2 p1 hp1 hv1p1 p2 hp2 hv2p2
    by_contra hbr
    have hw_out := hne_out w hw
    have hv1_out := hne_out v1 (mem_sdiff.mp (mem_filter.mp hv1).1).2
    have hv2_out := hne_out v2 (mem_sdiff.mp (mem_filter.mp hv2).1).2
    have hb1 : br p1 ∈ L1 := hbr_mem p1 hp1
    have hb2 : br p2 ∈ L1 := hbr_mem p2 hp2
    have hp12 : p1 ≠ p2 := fun eq => hbr (eq ▸ rfl)
    exact no8 (cycle8
      (nodup8
        (hv1_out.2.2 p1 hp1) (hv1_out.2.1 _ hb1) hv1_out.1 (hv1_out.2.1 _ hb2)
        (hv1_out.2.2 p2 hp2) hv12 (G.ne_of_adj hwv1).symm
        (hne_12 _ hb1 _ hp1).symm (hne_02 _ hp1).symm (hne_12 _ hb2 _ hp1).symm
        hp12 (hv2_out.2.2 p1 hp1).symm (hw_out.2.2 p1 hp1).symm
        (hne_01 _ hb1).symm hbr (hne_12 _ hb1 _ hp2) (hv2_out.2.1 _ hb1).symm (hw_out.2.1 _ hb1).symm
        (hne_01 _ hb2) (hne_02 _ hp2) hv2_out.1.symm hw_out.1.symm
        (hne_12 _ hb2 _ hp2) (hv2_out.2.1 _ hb2).symm (hw_out.2.1 _ hb2).symm
        (hv2_out.2.2 p2 hp2).symm (hw_out.2.2 p2 hp2).symm
        (G.ne_of_adj hwv2).symm)
      hwv1 hv1p1 (hbr_adj p1 hp1).symm ((mem_neighborFinset G r _).1 hb1).symm
      ((mem_neighborFinset G r _).1 hb2) (hbr_adj p2 hp2) hv2p2.symm hwv2.symm)
  have hL3_adj_diff_br : ∀ u ∈ L3, ∀ v ∈ L3, G.Adj u v →
      ∀ p ∈ L2, G.Adj u p → ∀ q ∈ L2, G.Adj v q → br p ≠ br q := by
    intro u hu v hv huv p hp hup q hq hvq hbreq
    by_cases hpq : p = q
    · subst hpq; exact htri u v p huv hvq hup.symm
    · have hb : br p ∈ L1 := hbr_mem p hp
      have hu_out := hne_out u (mem_sdiff.mp (mem_filter.mp hu).1).2
      have hv_out := hne_out v (mem_sdiff.mp (mem_filter.mp hv).1).2
      exact no5 (cycle5
        (nodup5
          (hv_out.2.2 q hq) (hv_out.2.1 _ hb) (hv_out.2.2 p hp) (G.ne_of_adj huv).symm
          (hne_12 _ hb _ hq).symm (Ne.symm hpq) (hu_out.2.2 q hq).symm
          (hne_12 _ hb _ hp) (hu_out.2.1 _ hb).symm
          (hu_out.2.2 p hp).symm)
        huv hvq (hbreq ▸ hbr_adj q hq).symm (hbr_adj p hp) hup.symm)
  have hA3_kills_A23 : ∀ u ∈ A3, ∀ w ∈ A2 ∪ A3, w = u := by
    intro u hu w hw
    by_contra hwu
    have huL3 : u ∈ L3 := (mem_filter.mp hu).1
    have hu3 : (G.neighborFinset u ∩ L2).card = 3 := (mem_filter.mp hu).2
    have hwL3 : w ∈ L3 := by
      rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
    have hw2 : 2 ≤ (G.neighborFinset w ∩ L2).card := by
      rcases mem_union.mp hw with h | h <;> have := (mem_filter.mp h).2 <;> omega
    have hbr_surj : (G.neighborFinset u ∩ L2).image br = L1 := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro b hb
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
        exact hbr_mem p (mem_inter.mp hp).2
      · rw [card_image_of_injOn (hbr_inj_on_N2 u huL3), hu3, hL1_card]
    obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset w ∩ L2).card)
    have hq1L2 : q1 ∈ L2 := (mem_inter.mp hq1).2
    have hq2L2 : q2 ∈ L2 := (mem_inter.mp hq2).2
    have hwq1 : G.Adj w q1 := (mem_neighborFinset G w q1).1 (mem_inter.mp hq1).1
    have hwq2 : G.Adj w q2 := (mem_neighborFinset G w q2).1 (mem_inter.mp hq2).1
    have hbrq12 : br q1 ≠ br q2 := fun eq => hq12 (hbr_inj_on_N2 w hwL3 hq1 hq2 eq)
    have hex_p : ∀ b ∈ L1, ∃ p ∈ G.neighborFinset u ∩ L2, br p = b := fun b hb =>
      mem_image.mp (hbr_surj.symm ▸ hb)
    obtain ⟨p1, hp1, hbp1⟩ := hex_p (br q1) (hbr_mem q1 hq1L2)
    obtain ⟨p2, hp2, hbp2⟩ := hex_p (br q2) (hbr_mem q2 hq2L2)
    have hb3_ne : (L1 \ {br q1, br q2}).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with hb | hb
        · rw [hb]; exact hbr_mem q1 hq1L2
        · rw [hb]; exact hbr_mem q2 hq2L2), hL1_card, card_pair hbrq12]
      omega
    obtain ⟨b3, hb3⟩ := hb3_ne
    have hb3L1 : b3 ∈ L1 := (mem_sdiff.mp hb3).1
    have hb3_ne1 : b3 ≠ br q1 := fun eq => (mem_sdiff.mp hb3).2 (by simp [eq])
    have hb3_ne2 : b3 ≠ br q2 := fun eq => (mem_sdiff.mp hb3).2 (by simp [eq])
    obtain ⟨p3, hp3, hbp3⟩ := hex_p b3 hb3L1
    have hp1L2 : p1 ∈ L2 := (mem_inter.mp hp1).2
    have hp2L2 : p2 ∈ L2 := (mem_inter.mp hp2).2
    have hp3L2 : p3 ∈ L2 := (mem_inter.mp hp3).2
    have hup1 : G.Adj u p1 := (mem_neighborFinset G u p1).1 (mem_inter.mp hp1).1
    have hup2 : G.Adj u p2 := (mem_neighborFinset G u p2).1 (mem_inter.mp hp2).1
    have hup3 : G.Adj u p3 := (mem_neighborFinset G u p3).1 (mem_inter.mp hp3).1
    by_cases h1 : p1 = q1
    · by_cases h2 : p2 = q2
      · rcases c4_free_of_no_c4 no4 hup1 (h1 ▸ hwq1.symm) hwq2 (h2 ▸ hup2.symm) with h | h
        · exact hwu h.symm
        · exact hq12 (h1 ▸ h2 ▸ h)
      · exact hMaster1 u huL3 w hwL3 (Ne.symm hwu) p1 hp1L2 hup1 (h1 ▸ hwq1)
          p3 hp3L2 hup3 q2 hq2L2 hwq2 (by rw [hbp3, hbp1]; exact hb3_ne1)
          (by rw [hbp1]; exact hbrq12.symm) (by rw [hbp3]; exact hb3_ne2)
    · by_cases h2 : p2 = q2
      · exact hMaster1 u huL3 w hwL3 (Ne.symm hwu) p2 hp2L2 hup2 (h2 ▸ hwq2)
          p3 hp3L2 hup3 q1 hq1L2 hwq1 (by rw [hbp3, hbp2]; exact hb3_ne2)
          (by rw [hbp2]; exact hbrq12) (by rw [hbp3]; exact hb3_ne1)
      · exact hMaster2 u huL3 w hwL3 (Ne.symm hwu) p1 hp1L2 hup1 p2 hp2L2 hup2
          q1 hq1L2 hwq1 q2 hq2L2 hwq2 hbp1 hbp2 (by rw [hbp1, hbp2]; exact hbrq12) h1 h2
  have hA3_le1 : A3.card ≤ 1 := by
    rw [card_le_one]
    intro u hu w hw
    exact (hA3_kills_A23 w hw u (mem_union_right A2 hu))
  have hA3_kills_A2 : A3.card = 1 → A2.card = 0 := by
    intro h1
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have huA3 : u ∈ A3 := hu ▸ mem_singleton_self u
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    have hwu := hA3_kills_A23 u huA3 w (mem_union_left A3 hw)
    exact Finset.disjoint_left.mp hA23_disj hw (hwu ▸ huA3)
  have hMiracle : ∀ w : V, w ∉ L0 ∪ L1 ∪ L2 → ∀ u ∈ A2, G.Adj w u →
      ∀ v ∈ L3, G.Adj w v → v = u := by
    intro w hw u hu hwu v hv hwv
    by_contra hvu
    have huL3 : u ∈ L3 := (mem_filter.mp hu).1
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (by rw [(mem_filter.mp hu).2]; omega : 1 < (G.neighborFinset u ∩ L2).card)
    obtain ⟨q, hq⟩ := (mem_filter.mp hv).2
    have hbrp12 : br p1 ≠ br p2 := fun eq => hp12 (hbr_inj_on_N2 u huL3 hp1 hp2 eq)
    have h1 := hMaster3 w hw u huL3 v hv (Ne.symm hvu) hwu hwv
      p1 (mem_inter.mp hp1).2 ((mem_neighborFinset G u p1).1 (mem_inter.mp hp1).1)
      q (mem_inter.mp hq).2 ((mem_neighborFinset G v q).1 (mem_inter.mp hq).1)
    have h2 := hMaster3 w hw u huL3 v hv (Ne.symm hvu) hwu hwv
      p2 (mem_inter.mp hp2).2 ((mem_neighborFinset G u p2).1 (mem_inter.mp hp2).1)
      q (mem_inter.mp hq).2 ((mem_neighborFinset G v q).1 (mem_inter.mp hq).1)
    exact hbrp12 (h1.trans h2.symm)
  have hL4_deg_L3_le2 : ∀ z ∈ L4, (G.neighborFinset z ∩ L3).card ≤ 2 := by
    intro z hz
    have hznot : z ∉ L0 ∪ L1 ∪ L2 := fun h => (mem_sdiff.mp hz).2 (mem_union_left L3 h)
    let Nz : Finset V := G.neighborFinset z ∩ L3
    by_cases hle1 : Nz.card ≤ 1
    · exact le_trans hle1 (by omega)
    · obtain ⟨v0, hv0, v1, hv1, hv01⟩ := one_lt_card.mp (by omega : 1 < Nz.card)
      have hv0L3 : v0 ∈ L3 := (mem_inter.mp hv0).2
      have hv1L3 : v1 ∈ L3 := (mem_inter.mp hv1).2
      have hzv0 : G.Adj z v0 := (mem_neighborFinset G z v0).1 (mem_inter.mp hv0).1
      have hzv1 : G.Adj z v1 := (mem_neighborFinset G z v1).1 (mem_inter.mp hv1).1
      obtain ⟨p0, hp0⟩ := (mem_filter.mp hv0L3).2
      obtain ⟨p1, hp1⟩ := (mem_filter.mp hv1L3).2
      have hp0L2 : p0 ∈ L2 := (mem_inter.mp hp0).2
      have hp1L2 : p1 ∈ L2 := (mem_inter.mp hp1).2
      have hv0p0 : G.Adj v0 p0 := (mem_neighborFinset G v0 p0).1 (mem_inter.mp hp0).1
      have hv1p1 : G.Adj v1 p1 := (mem_neighborFinset G v1 p1).1 (mem_inter.mp hp1).1
      have hbr01 : br p0 = br p1 := hMaster3 z hznot v0 hv0L3 v1 hv1L3 hv01 hzv0 hzv1 p0 hp0L2 hv0p0 p1 hp1L2 hv1p1
      let b0 : V := br p0
      have hb0L1 : b0 ∈ L1 := hbr_mem p0 hp0L2
      have hex_p : ∀ v ∈ Nz, ∃ p ∈ L2, G.Adj v p := fun v hv => by
        obtain ⟨p, hp⟩ := (mem_filter.mp (mem_inter.mp hv).2).2
        exact ⟨p, (mem_inter.mp hp).2, (mem_neighborFinset G v p).1 (mem_inter.mp hp).1⟩
      let f : V → V := fun v => if h : v ∈ Nz then Classical.choose (hex_p v h) else p0
      have hf_mem : ∀ v ∈ Nz, f v ∈ C b0 := by
        intro v hv
        have hfvL2 : f v ∈ L2 := by simp only [f, dif_pos hv]; exact (Classical.choose_spec (hex_p v hv)).1
        have hvfv : G.Adj v (f v) := by simp only [f, dif_pos hv]; exact (Classical.choose_spec (hex_p v hv)).2
        have hzv : G.Adj z v := (mem_neighborFinset G z v).1 (mem_inter.mp hv).1
        have hbr_eq : br (f v) = b0 := by
          by_cases hvv0 : v = v0
          · have hvv1 : v ≠ v1 := hvv0 ▸ hv01
            exact (hMaster3 z hznot v (mem_inter.mp hv).2 v1 hv1L3 hvv1 hzv hzv1
              (f v) hfvL2 hvfv p1 hp1L2 hv1p1).trans hbr01.symm
          · exact hMaster3 z hznot v (mem_inter.mp hv).2 v0 hv0L3 hvv0 hzv hzv0
              (f v) hfvL2 hvfv p0 hp0L2 hv0p0
        exact (hmem_C_iff b0 hb0L1 (f v)).2 ⟨hfvL2, hbr_eq⟩
      have hf_inj : Set.InjOn f (Nz : Set V) := by
        intro u1 hu1 u2 hu2 hfeq
        have hu1' := mem_coe.mp hu1
        have hu2' := mem_coe.mp hu2
        have hfu1L2 : f u1 ∈ L2 := by simp only [f, dif_pos hu1']; exact (Classical.choose_spec (hex_p u1 hu1')).1
        have hu1f : G.Adj u1 (f u1) := by simp only [f, dif_pos hu1']; exact (Classical.choose_spec (hex_p u1 hu1')).2
        have hu2f : G.Adj u2 (f u1) := hfeq ▸ (by simp only [f, dif_pos hu2']; exact (Classical.choose_spec (hex_p u2 hu2')).2)
        have hzu1 : G.Adj z u1 := (mem_neighborFinset G z u1).1 (mem_inter.mp hu1').1
        have hzu2 : G.Adj z u2 := (mem_neighborFinset G z u2).1 (mem_inter.mp hu2').1
        rcases c4_free_of_no_c4 no4 hzu1 hu1f hu2f.symm hzu2.symm with h | h
        · exact False.elim ((hne_out z hznot).2.2 (f u1) hfu1L2 h)
        · exact h
      calc Nz.card ≤ (C b0).card := card_le_card_of_injOn f hf_mem hf_inj
        _ = 2 := hC_card b0 hb0L1
  have hL3_deg_split : ∀ v ∈ L3,
      (G.neighborFinset v ∩ L2).card + (G.neighborFinset v ∩ L3).card +
      (G.neighborFinset v ∩ L4).card = 3 := by
    intro v hv
    have hvnot : v ∉ L0 ∪ L1 ∪ L2 := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have h1 : G.neighborFinset v =
        (G.neighborFinset v ∩ L2) ∪ (G.neighborFinset v ∩ L3) ∪ (G.neighborFinset v ∩ L4) := by
      ext w
      simp only [mem_union, mem_inter]
      constructor
      · intro hw
        have hwU : w ∈ L0 ∪ L1 ∪ L2 ∪ L3 ∪ L4 := huniv.symm ▸ mem_univ w
        simp only [mem_union] at hwU
        rcases hwU with (((hw0 | hw1) | hw2) | hw3) | hw4
        · exact False.elim (hno_adj_r v hvnot (mem_singleton.mp hw0 ▸ (mem_neighborFinset G v w).1 hw))
        · exact False.elim (hno_adj_L1 v hvnot w hw1 ((mem_neighborFinset G v w).1 hw))
        · exact Or.inl (Or.inl ⟨hw, hw2⟩)
        · exact Or.inl (Or.inr ⟨hw, hw3⟩)
        · exact Or.inr ⟨hw, hw4⟩
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    have hd23 : Disjoint L2 L3 := Disjoint.mono_left subset_union_right h012_3_disj
    have hd24 : Disjoint L2 L4 :=
      Disjoint.mono_left (Subset.trans subset_union_right subset_union_left) h0123_4_disj
    have hd34 : Disjoint L3 L4 := Disjoint.mono_left subset_union_right h0123_4_disj
    have hcard := congrArg Finset.card h1
    rw [card_neighborFinset_eq_degree, h3 v,
      card_union_of_disjoint (disjoint_union_left.mpr
        ⟨Disjoint.mono inter_subset_right inter_subset_right hd24,
         Disjoint.mono inter_subset_right inter_subset_right hd34⟩),
      card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hd23)] at hcard
    omega
  have hA3_no_L3 : ∀ u ∈ A3, ∀ v ∈ L3, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hdeg := hL3_deg_split u (mem_filter.mp hu).1
    have hu3 : (G.neighborFinset u ∩ L2).card = 3 := (mem_filter.mp hu).2
    have hpos : 1 ≤ (G.neighborFinset u ∩ L3).card :=
      card_pos.mpr ⟨v, mem_inter.mpr ⟨(mem_neighborFinset G u v).2 huv, hv⟩⟩
    omega
  have hA2_indep : ∀ u ∈ A2, ∀ v ∈ A2, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huL3 : u ∈ L3 := (mem_filter.mp hu).1
    have hvL3 : v ∈ L3 := (mem_filter.mp hv).1
    let Bu : Finset V := (G.neighborFinset u ∩ L2).image br
    let Bv : Finset V := (G.neighborFinset v ∩ L2).image br
    have hBu2 : Bu.card = 2 := by rw [card_image_of_injOn (hbr_inj_on_N2 u huL3), (mem_filter.mp hu).2]
    have hBv2 : Bv.card = 2 := by rw [card_image_of_injOn (hbr_inj_on_N2 v hvL3), (mem_filter.mp hv).2]
    have hsub : Bu ∪ Bv ⊆ L1 := by
      intro b hb
      rcases mem_union.mp hb with hb | hb
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hb; exact hbr_mem p (mem_inter.mp hp).2
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp hb; exact hbr_mem q (mem_inter.mp hq).2
    have hle3 : (Bu ∪ Bv).card ≤ 3 := (card_le_card hsub).trans hL1_card.le
    have hinter : (Bu ∩ Bv).Nonempty := by
      rw [← card_pos]; have := card_union_add_card_inter Bu Bv; omega
    obtain ⟨b, hb⟩ := hinter
    obtain ⟨p, hp, hbp⟩ := mem_image.mp (mem_inter.mp hb).1
    obtain ⟨q, hq, hbq⟩ := mem_image.mp (mem_inter.mp hb).2
    exact hL3_adj_diff_br u huL3 v hvL3 huv
      p (mem_inter.mp hp).2 ((mem_neighborFinset G u p).1 (mem_inter.mp hp).1)
      q (mem_inter.mp hq).2 ((mem_neighborFinset G v q).1 (mem_inter.mp hq).1)
      (hbp.trans hbq.symm)
  let A1_hit : Finset V := A1.filter fun v => (G.neighborFinset v ∩ A2).Nonempty
  let A1_free : Finset V := A1 \ A1_hit
  let L4_hit : Finset V := L4.filter fun z => (G.neighborFinset z ∩ A2).Nonempty
  let L4_free : Finset V := L4 \ L4_hit
  have hA1_split : A1.card = A1_hit.card + A1_free.card := by
    have hsub : A1_hit ⊆ A1 := filter_subset _ A1
    have := card_sdiff_of_subset hsub
    have hle : A1_hit.card ≤ A1.card := card_le_card hsub
    change A1.card = A1_hit.card + (A1 \ A1_hit).card
    omega
  have hL4_split : L4.card = L4_hit.card + L4_free.card := by
    have hsub : L4_hit ⊆ L4 := filter_subset _ L4
    have := card_sdiff_of_subset hsub
    have hle : L4_hit.card ≤ L4.card := card_le_card hsub
    change L4.card = L4_hit.card + (L4 \ L4_hit).card
    omega
  have hA2_match : A1_hit.card + L4_hit.card = A2.card := by
    have h1 : ∑ u ∈ A2, ((G.neighborFinset u ∩ A1).card + (G.neighborFinset u ∩ L4).card) =
        A2.card := by
      calc ∑ u ∈ A2, ((G.neighborFinset u ∩ A1).card + (G.neighborFinset u ∩ L4).card)
          = ∑ _u ∈ A2, 1 := sum_congr rfl fun u hu => by
            have huL3 : u ∈ L3 := (mem_filter.mp hu).1
            have hdeg := hL3_deg_split u huL3
            have hL2d : (G.neighborFinset u ∩ L2).card = 2 := (mem_filter.mp hu).2
            have hL3_eq_A1 : G.neighborFinset u ∩ L3 = G.neighborFinset u ∩ A1 := by
              ext w
              simp only [mem_inter, mem_neighborFinset]
              constructor
              · rintro ⟨huw, hwL3⟩
                rw [← hA_union, mem_union, mem_union] at hwL3
                rcases hwL3 with (hw1 | hw2) | hw3
                · exact ⟨huw, hw1⟩
                · exact False.elim (hA2_indep u hu w hw2 huw)
                · exact False.elim (hA3_no_L3 w hw3 u huL3 huw.symm)
              · rintro ⟨huw, hw1⟩
                exact ⟨huw, (mem_filter.mp hw1).1⟩
            rw [← hL3_eq_A1]
            omega
        _ = A2.card := by simp
    have hA1_eq : ∑ u ∈ A2, (G.neighborFinset u ∩ A1).card = A1_hit.card := by
      rw [double_count_adj A2 A1]
      have hsp : ∑ v ∈ A1, (G.neighborFinset v ∩ A2).card =
          ∑ v ∈ A1_hit, (G.neighborFinset v ∩ A2).card := by
        symm
        refine sum_subset (filter_subset _ A1) fun v hv hnot => ?_
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        exact hnot (mem_filter.mpr ⟨hv, ⟨w, hw⟩⟩)
      rw [hsp]
      calc ∑ v ∈ A1_hit, (G.neighborFinset v ∩ A2).card
          = ∑ _v ∈ A1_hit, 1 := sum_congr rfl fun v hv => by
            obtain ⟨hvA1, ⟨u, hu⟩⟩ := mem_filter.mp hv
            have hvnot : v ∉ L0 ∪ L1 ∪ L2 := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hvA1).1).1).2
            have heq : G.neighborFinset v ∩ A2 = {u} := by
              ext w
              simp only [mem_inter, mem_neighborFinset, mem_singleton]
              constructor
              · rintro ⟨hvw, hwA2⟩
                exact hMiracle v hvnot u (mem_inter.mp hu).2
                  ((mem_neighborFinset G v u).1 (mem_inter.mp hu).1) w (mem_filter.mp hwA2).1 hvw
              · intro hwu; rw [hwu]
                exact ⟨(mem_neighborFinset G v u).1 (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
            rw [heq, card_singleton]
        _ = A1_hit.card := by simp
    have hL4_eq : ∑ u ∈ A2, (G.neighborFinset u ∩ L4).card = L4_hit.card := by
      rw [double_count_adj A2 L4]
      have hsp : ∑ z ∈ L4, (G.neighborFinset z ∩ A2).card =
          ∑ z ∈ L4_hit, (G.neighborFinset z ∩ A2).card := by
        symm
        refine sum_subset (filter_subset _ L4) fun z hz hnot => ?_
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        exact hnot (mem_filter.mpr ⟨hz, ⟨w, hw⟩⟩)
      rw [hsp]
      calc ∑ z ∈ L4_hit, (G.neighborFinset z ∩ A2).card
          = ∑ _z ∈ L4_hit, 1 := sum_congr rfl fun z hz => by
            obtain ⟨hzL4, ⟨u, hu⟩⟩ := mem_filter.mp hz
            have hznot : z ∉ L0 ∪ L1 ∪ L2 := fun h => (mem_sdiff.mp hzL4).2 (mem_union_left L3 h)
            have heq : G.neighborFinset z ∩ A2 = {u} := by
              ext w
              simp only [mem_inter, mem_neighborFinset, mem_singleton]
              constructor
              · rintro ⟨hzw, hwA2⟩
                exact hMiracle z hznot u (mem_inter.mp hu).2
                  ((mem_neighborFinset G z u).1 (mem_inter.mp hu).1) w (mem_filter.mp hwA2).1 hzw
              · intro hwu; rw [hwu]
                exact ⟨(mem_neighborFinset G z u).1 (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
            rw [heq, card_singleton]
        _ = L4_hit.card := by simp
    rw [sum_add_distrib, hA1_eq, hL4_eq] at h1
    exact h1
  let D2_L2 : Finset V := L2.filter fun p => (G.neighborFinset p ∩ A2).card = 2
  have hL2_deg_A2_le2 : ∀ p ∈ L2, (G.neighborFinset p ∩ A2).card ≤ 2 := fun p hp =>
    (card_le_card (inter_subset_inter_left (filter_subset _ L3))).trans (hL2_deg_L3 p hp).le
  have hD2_L2_target : ∀ p ∈ D2_L2,
      ∃ b ∈ L1, b ≠ br p ∧
      (∀ u ∈ G.neighborFinset p ∩ A2, ∃ q ∈ C b, G.Adj u q) ∧
      (∀ q ∈ C b, (G.neighborFinset q ∩ A2).card = 1 ∧ ∃ u ∈ G.neighborFinset p ∩ A2, G.Adj u q) := by
    intro p hp
    have hpL2 : p ∈ L2 := (mem_filter.mp hp).1
    have hp2 : (G.neighborFinset p ∩ A2).card = 2 := (mem_filter.mp hp).2
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset p ∩ A2).card)
    have hpu_set : G.neighborFinset p ∩ A2 = {u1, u2} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx <;> [rw [hx]; rw [hx]] <;> assumption
      · rw [hp2, card_pair hu12]
    have hu1A2 : u1 ∈ A2 := (mem_inter.mp hu1).2
    have hu2A2 : u2 ∈ A2 := (mem_inter.mp hu2).2
    have hu1L3 : u1 ∈ L3 := (mem_filter.mp hu1A2).1
    have hu2L3 : u2 ∈ L3 := (mem_filter.mp hu2A2).1
    have hu1p : G.Adj u1 p := ((mem_neighborFinset G p u1).1 (mem_inter.mp hu1).1).symm
    have hu2p : G.Adj u2 p := ((mem_neighborFinset G p u2).1 (mem_inter.mp hu2).1).symm
    have hq1_ne : ((G.neighborFinset u1 ∩ L2).erase p).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G u1 p).2 hu1p, hpL2⟩),
        (mem_filter.mp hu1A2).2]; omega
    have hq2_ne : ((G.neighborFinset u2 ∩ L2).erase p).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G u2 p).2 hu2p, hpL2⟩),
        (mem_filter.mp hu2A2).2]; omega
    obtain ⟨q1, hq1⟩ := hq1_ne
    obtain ⟨q2, hq2⟩ := hq2_ne
    have hq1p : q1 ≠ p := (mem_erase.mp hq1).1
    have hq2p : q2 ≠ p := (mem_erase.mp hq2).1
    have hq1L2 : q1 ∈ L2 := (mem_inter.mp (mem_erase.mp hq1).2).2
    have hq2L2 : q2 ∈ L2 := (mem_inter.mp (mem_erase.mp hq2).2).2
    have hu1q1 : G.Adj u1 q1 := (mem_neighborFinset G u1 q1).1 (mem_inter.mp (mem_erase.mp hq1).2).1
    have hu2q2 : G.Adj u2 q2 := (mem_neighborFinset G u2 q2).1 (mem_inter.mp (mem_erase.mp hq2).2).1
    have hbrq1_ne : br q1 ≠ br p := fun eq =>
      hq1p (hbr_inj_on_N2 u1 hu1L3 (mem_erase.mp hq1).2
        (mem_inter.mpr ⟨(mem_neighborFinset G u1 p).2 hu1p, hpL2⟩) eq)
    have hbrq2_ne : br q2 ≠ br p := fun eq =>
      hq2p (hbr_inj_on_N2 u2 hu2L3 (mem_erase.mp hq2).2
        (mem_inter.mpr ⟨(mem_neighborFinset G u2 p).2 hu2p, hpL2⟩) eq)
    have hq12 : q1 ≠ q2 := by
      intro eq; subst eq
      rcases c4_free_of_no_c4 no4 hu1p.symm hu1q1 hu2q2.symm hu2p with h | h
      · exact hq1p h.symm
      · exact hu12 h
    have hbrq_eq : br q1 = br q2 := by
      by_contra hne
      exact hMaster1 u1 hu1L3 u2 hu2L3 hu12 p hpL2 hu1p hu2p q1 hq1L2 hu1q1 q2 hq2L2 hu2q2
        hbrq1_ne hbrq2_ne hne
    let b : V := br q1
    have hbL1 : b ∈ L1 := hbr_mem q1 hq1L2
    have hCb_eq : C b = {q1, q2} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (hmem_C_iff b hbL1 q1).2 ⟨hq1L2, rfl⟩
        · rw [hx]; exact (hmem_C_iff b hbL1 q2).2 ⟨hq2L2, hbrq_eq.symm⟩
      · rw [hC_card b hbL1, card_pair hq12]
    have hN2_u1 : G.neighborFinset u1 ∩ L2 = {p, q1} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G u1 p).2 hu1p, hpL2⟩
        · rw [hx]; exact (mem_erase.mp hq1).2
      · rw [(mem_filter.mp hu1A2).2, card_pair hq1p.symm]
    have hN2_u2 : G.neighborFinset u2 ∩ L2 = {p, q2} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G u2 p).2 hu2p, hpL2⟩
        · rw [hx]; exact (mem_erase.mp hq2).2
      · rw [(mem_filter.mp hu2A2).2, card_pair hq2p.symm]
    have hq_deg1 : ∀ (q_this q_oth u_this u_oth : V),
        u_this ∈ A2 → u_oth ∈ A2 → u_this ≠ u_oth →
        G.Adj u_this p → G.Adj u_oth p →
        q_this ∈ L2 → q_oth ∈ L2 → q_this ≠ q_oth →
        br q_this = b → br q_oth = b →
        G.Adj u_this q_this → G.Adj u_oth q_oth →
        G.neighborFinset u_oth ∩ L2 = {p, q_oth} →
        (G.neighborFinset q_this ∩ A2).card = 1 := by
      intro qt qo ut uo hut huo huto hutp huop hqtL2 hqoL2 hqto hbrqt hbrqo hutqt huoqo hN2uo
      have heq : G.neighborFinset qt ∩ A2 = {ut} := by
        ext w
        simp only [mem_inter, mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨hqtw, hwA2⟩
          by_contra hwut
          have hwL3 : w ∈ L3 := (mem_filter.mp hwA2).1
          have hwu_oth : w ≠ uo := by
            intro eq; subst eq
            have : qt ∈ G.neighborFinset w ∩ L2 := mem_inter.mpr ⟨(mem_neighborFinset G w qt).2 hqtw.symm, hqtL2⟩
            rw [hN2uo] at this
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h
            · exact hbrq1_ne (hbrqt.symm.trans (h ▸ rfl))
            · exact hqto h
          have hs_ne : ((G.neighborFinset w ∩ L2).erase qt).Nonempty := by
            rw [← card_pos, card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G w qt).2 hqtw.symm, hqtL2⟩),
              (mem_filter.mp hwA2).2]; omega
          obtain ⟨s, hs⟩ := hs_ne
          have hsqt : s ≠ qt := (mem_erase.mp hs).1
          have hsL2 : s ∈ L2 := (mem_inter.mp (mem_erase.mp hs).2).2
          have hws : G.Adj w s := (mem_neighborFinset G w s).1 (mem_inter.mp (mem_erase.mp hs).2).1
          have hbrs_ne : br s ≠ br qt := fun eq =>
            hsqt (hbr_inj_on_N2 w hwL3 (mem_erase.mp hs).2
              (mem_inter.mpr ⟨(mem_neighborFinset G w qt).2 hqtw.symm, hqtL2⟩) eq)
          have hbrs_eq : br s = br p := by
            by_contra hne
            exact hMaster1 ut (mem_filter.mp hut).1 w hwL3 (Ne.symm hwut) qt hqtL2 hutqt hqtw.symm
              p hpL2 hutp s hsL2 hws (by rw [hbrqt]; exact hbrq1_ne.symm) hbrs_ne (Ne.symm hne)
          have hsp : s ≠ p := by
            intro eq
            have hw_in : w ∈ G.neighborFinset p ∩ A2 :=
              mem_inter.mpr ⟨(mem_neighborFinset G p w).2 (eq ▸ hws).symm, hwA2⟩
            have hsub3 : ({ut, uo, w} : Finset V) ⊆ G.neighborFinset p ∩ A2 := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with hx | hx | hx
              · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G p ut).2 hutp.symm, hut⟩
              · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G p uo).2 huop.symm, huo⟩
              · rw [hx]; exact hw_in
            have h3c : ({ut, uo, w} : Finset V).card = 3 := by simp [huto, Ne.symm hwut, Ne.symm hwu_oth]
            have := card_le_card hsub3
            rw [h3c, hp2] at this
            omega
          exact hMaster2 w hwL3 uo (mem_filter.mp huo).1 hwu_oth
            qt hqtL2 hqtw.symm s hsL2 hws qo hqoL2 huoqo p hpL2 huop
            (hbrqt.trans hbrqo.symm) hbrs_eq (by rw [hbrqt, hbrs_eq]; exact hbrq1_ne) hqto hsp
        · intro hwut; rw [hwut]
          exact ⟨hutqt.symm, hut⟩
      rw [heq, card_singleton]
    refine ⟨b, hbL1, hbrq1_ne, ?_, ?_⟩
    · intro u hu
      rw [hpu_set] at hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with hu | hu
      · rw [hu]; exact ⟨q1, hCb_eq.symm ▸ by simp, hu1q1⟩
      · rw [hu]; exact ⟨q2, hCb_eq.symm ▸ by simp, hu2q2⟩
    · intro q hq
      rw [hCb_eq] at hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with hq | hq
      · rw [hq]
        exact ⟨hq_deg1 q1 q2 u1 u2 hu1A2 hu2A2 hu12 hu1p hu2p hq1L2 hq2L2 hq12 rfl hbrq_eq.symm hu1q1 hu2q2 hN2_u2,
          ⟨u1, hu1, hu1q1⟩⟩
      · rw [hq]
        exact ⟨hq_deg1 q2 q1 u2 u1 hu2A2 hu1A2 hu12.symm hu2p hu1p hq2L2 hq1L2 hq12.symm hbrq_eq.symm rfl hu2q2 hu1q1 hN2_u1,
          ⟨u2, hu2, hu2q2⟩⟩
  let tgt : V → V := fun p => if h : p ∈ D2_L2 then Classical.choose (hD2_L2_target p h) else r
  have htgt_mem : ∀ p ∈ D2_L2, tgt p ∈ L1 := by
    intro p hp; simp only [tgt, dif_pos hp]; exact (Classical.choose_spec (hD2_L2_target p hp)).1
  have htgt_ne : ∀ p ∈ D2_L2, tgt p ≠ br p := by
    intro p hp; simp only [tgt, dif_pos hp]; exact (Classical.choose_spec (hD2_L2_target p hp)).2.1
  have htgt_deg1 : ∀ p ∈ D2_L2, ∀ q ∈ C (tgt p),
      (G.neighborFinset q ∩ A2).card = 1 ∧ ∃ u ∈ G.neighborFinset p ∩ A2, G.Adj u q := by
    intro p hp q hq
    have hspec := (Classical.choose_spec (hD2_L2_target p hp)).2.2.2
    have htgt_eq : tgt p = Classical.choose (hD2_L2_target p hp) := dif_pos hp
    exact hspec q (htgt_eq ▸ hq)
  have htgt_inj : Set.InjOn tgt (D2_L2 : Set V) := by
    intro p1 hp1 p2 hp2 hteq
    have hp1' := mem_coe.mp hp1
    have hp2' := mem_coe.mp hp2
    by_contra hp12
    have hCne : (C (tgt p1)).Nonempty := card_pos.mp (by rw [hC_card _ (htgt_mem p1 hp1')]; omega)
    obtain ⟨q, hq⟩ := hCne
    obtain ⟨hdeg1, ⟨u1, hu1p1, hu1q⟩⟩ := htgt_deg1 p1 hp1' q hq
    obtain ⟨_, ⟨u2, hu2p2, hu2q⟩⟩ := htgt_deg1 p2 hp2' q (hteq ▸ hq)
    have hu12 : u1 = u2 := by
      have h1 : u1 ∈ G.neighborFinset q ∩ A2 := mem_inter.mpr ⟨(mem_neighborFinset G q u1).2 hu1q.symm, (mem_inter.mp hu1p1).2⟩
      have h2 : u2 ∈ G.neighborFinset q ∩ A2 := mem_inter.mpr ⟨(mem_neighborFinset G q u2).2 hu2q.symm, (mem_inter.mp hu2p2).2⟩
      exact card_le_one.mp hdeg1.le u1 h1 u2 h2
    subst hu12
    have hqL2 : q ∈ L2 := ((hmem_C_iff _ (htgt_mem p1 hp1') q).1 hq).1
    have hbrq : br q = tgt p1 := ((hmem_C_iff _ (htgt_mem p1 hp1') q).1 hq).2
    have hqp1 : q ≠ p1 := fun eq => htgt_ne p1 hp1' (hbrq.symm.trans (eq ▸ rfl))
    have hqp2 : q ≠ p2 := fun eq => htgt_ne p2 hp2' (hteq.symm.trans (hbrq.symm.trans (eq ▸ rfl)))
    have hsub3 : ({p1, p2, q} : Finset V) ⊆ G.neighborFinset u1 ∩ L2 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G u1 p1).2 ((mem_neighborFinset G p1 u1).1 (mem_inter.mp hu1p1).1).symm, (mem_filter.mp hp1').1⟩
      · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G u1 p2).2 ((mem_neighborFinset G p2 u1).1 (mem_inter.mp hu2p2).1).symm, (mem_filter.mp hp2').1⟩
      · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G u1 q).2 hu1q, hqL2⟩
    have h3c : ({p1, p2, q} : Finset V).card = 3 := by simp [hp12, hqp1.symm, hqp2.symm]
    have := card_le_card hsub3
    rw [h3c, (mem_filter.mp (mem_inter.mp hu1p1).2).2] at this
    omega
  have hD2_L2_le2 : D2_L2.card ≤ 2 := by
    let Claimed : Finset V := D2_L2.biUnion fun p => C (tgt p)
    have hClaimed_sub : Claimed ⊆ L2 \ D2_L2 := by
      intro q hq
      obtain ⟨p, hp, hqC⟩ := mem_biUnion.mp hq
      have hqL2 : q ∈ L2 := ((hmem_C_iff _ (htgt_mem p hp) q).1 hqC).1
      refine mem_sdiff.mpr ⟨hqL2, fun hqD2 => ?_⟩
      have h1 := (htgt_deg1 p hp q hqC).1
      have h2 := (mem_filter.mp hqD2).2
      omega
    have hClaimed_card : Claimed.card = 2 * D2_L2.card := by
      rw [card_biUnion (fun p1 hp1 p2 hp2 hp12 =>
        hC_disj (tgt p1) (htgt_mem p1 hp1) (tgt p2) (htgt_mem p2 hp2)
          (fun h => hp12 (htgt_inj hp1 hp2 h)))]
      calc ∑ p ∈ D2_L2, (C (tgt p)).card = ∑ p ∈ D2_L2, 2 :=
            sum_congr rfl fun p hp => hC_card (tgt p) (htgt_mem p hp)
        _ = 2 * D2_L2.card := by simp [mul_comm]
    have hle := card_le_card hClaimed_sub
    have hD2_sub : D2_L2 ⊆ L2 := filter_subset _ L2
    rw [hClaimed_card, card_sdiff_of_subset hD2_sub, hL2_card] at hle
    have hD2_le6 : D2_L2.card ≤ 6 := (card_le_card hD2_sub).trans hL2_card.le
    omega
  have hA2_deg_sum : 2 * A2.card ≤ 6 + D2_L2.card := by
    have h1 : 2 * A2.card = ∑ p ∈ L2, (G.neighborFinset p ∩ A2).card := by
      rw [← double_count_adj A2 L2]
      calc 2 * A2.card = ∑ _u ∈ A2, 2 := by simp [mul_comm]
        _ = ∑ u ∈ A2, (G.neighborFinset u ∩ L2).card :=
          sum_congr rfl fun u hu => ((mem_filter.mp hu).2).symm
    have hD2_sub : D2_L2 ⊆ L2 := filter_subset _ L2
    have hun : D2_L2 ∪ (L2 \ D2_L2) = L2 := union_sdiff_of_subset hD2_sub
    rw [← hun, sum_union disjoint_sdiff] at h1
    have hs1 : ∑ p ∈ D2_L2, (G.neighborFinset p ∩ A2).card = 2 * D2_L2.card := by
      calc ∑ p ∈ D2_L2, (G.neighborFinset p ∩ A2).card = ∑ _p ∈ D2_L2, 2 :=
            sum_congr rfl fun p hp => (mem_filter.mp hp).2
        _ = 2 * D2_L2.card := by simp [mul_comm]
    have hs2 : ∑ p ∈ L2 \ D2_L2, (G.neighborFinset p ∩ A2).card ≤ (L2 \ D2_L2).card := by
      calc ∑ p ∈ L2 \ D2_L2, (G.neighborFinset p ∩ A2).card
          ≤ ∑ _p ∈ L2 \ D2_L2, 1 := sum_le_sum fun p hp => by
            obtain ⟨hpL2, hpnot⟩ := mem_sdiff.mp hp
            have hle2 := hL2_deg_A2_le2 p hpL2
            have hne2 : (G.neighborFinset p ∩ A2).card ≠ 2 := fun eq => hpnot (mem_filter.mpr ⟨hpL2, eq⟩)
            omega
        _ = (L2 \ D2_L2).card := by simp
    rw [card_sdiff_of_subset hD2_sub, hL2_card] at hs2
    have hD2_le6 : D2_L2.card ≤ 6 := (card_le_card hD2_sub).trans hL2_card.le
    omega
  have hA2_le4 : A2.card ≤ 4 := by omega
  have hA2_eq4_L4_hit : A2.card = 4 → 1 ≤ L4_hit.card := by
    intro hA2_4
    by_contra hL4h0
    have hL4h_zero : L4_hit.card = 0 := by omega
    have hD2_eq2 : D2_L2.card = 2 := by omega
    obtain ⟨p0, hp0, p0', hp0', hp0_ne⟩ := one_lt_card.mp (by omega : 1 < D2_L2.card)
    have hp0L2 : p0 ∈ L2 := (mem_filter.mp hp0).1
    let b0 : V := br p0
    let b1 : V := tgt p0
    let b2 : V := tgt p0'
    have hb0L1 : b0 ∈ L1 := hbr_mem p0 hp0L2
    have hb1L1 : b1 ∈ L1 := htgt_mem p0 hp0
    have hb2L1 : b2 ∈ L1 := htgt_mem p0' hp0'
    have hb01 : b0 ≠ b1 := (htgt_ne p0 hp0).symm
    have hb12 : b1 ≠ b2 := fun h => hp0_ne (htgt_inj hp0 hp0' h)
    have hb02 : b0 ≠ b2 := by
      intro eq
      have hp0_in_Cb2 : p0 ∈ C b2 := (hmem_C_iff b2 hb2L1 p0).2 ⟨hp0L2, eq⟩
      have h1 := (htgt_deg1 p0' hp0' p0 hp0_in_Cb2).1
      have h2 := (mem_filter.mp hp0).2
      omega
    have hL1_eq3 : L1 = {b0, b1, b2} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx | hx <;> [rw [hx]; rw [hx]; rw [hx]] <;> assumption
      · rw [hL1_card]; have hc3 : ({b0, b1, b2} : Finset V).card = 3 := by simp [hb01, hb02, hb12]
        omega
    have hCb2_degA1_le1 : ∀ s ∈ C b2, (G.neighborFinset s ∩ A1).card ≤ 1 := by
      intro s hs
      have hsL2 : s ∈ L2 := ((hmem_C_iff b2 hb2L1 s).1 hs).1
      have hdegA2 : (G.neighborFinset s ∩ A2).card = 1 := (htgt_deg1 p0' hp0' s hs).1
      have hdisj : Disjoint (G.neighborFinset s ∩ A1) (G.neighborFinset s ∩ A2) :=
        Disjoint.mono inter_subset_right inter_subset_right hA12_disj
      have hsub : (G.neighborFinset s ∩ A1) ∪ (G.neighborFinset s ∩ A2) ⊆ G.neighborFinset s ∩ L3 :=
        union_subset (inter_subset_inter_left (filter_subset _ L3))
          (inter_subset_inter_left (filter_subset _ L3))
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hdegA2, hL2_deg_L3 s hsL2] at hle
      omega
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by rw [(mem_filter.mp hp0).2]; omega : 1 < (G.neighborFinset p0 ∩ A2).card)
    have hu1A2 : u1 ∈ A2 := (mem_inter.mp hu1).2
    have hu2A2 : u2 ∈ A2 := (mem_inter.mp hu2).2
    have hu1L3 : u1 ∈ L3 := (mem_filter.mp hu1A2).1
    have hu2L3 : u2 ∈ L3 := (mem_filter.mp hu2A2).1
    have hp0u1 : G.Adj p0 u1 := (mem_neighborFinset G p0 u1).1 (mem_inter.mp hu1).1
    have hp0u2 : G.Adj p0 u2 := (mem_neighborFinset G p0 u2).1 (mem_inter.mp hu2).1
    have hex_A1_nbr : ∀ u ∈ A2, ∃ v ∈ A1, G.Adj u v := by
      intro u hu
      have huL3 : u ∈ L3 := (mem_filter.mp hu).1
      have hdeg := hL3_deg_split u huL3
      have hL2d : (G.neighborFinset u ∩ L2).card = 2 := (mem_filter.mp hu).2
      have hL4d : (G.neighborFinset u ∩ L4).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro z hz
        have hzL4h : z ∈ L4_hit := mem_filter.mpr ⟨(mem_inter.mp hz).2,
          ⟨u, mem_inter.mpr ⟨(mem_neighborFinset G z u).2 ((mem_neighborFinset G u z).1 (mem_inter.mp hz).1).symm, hu⟩⟩⟩
        have : 1 ≤ L4_hit.card := card_pos.mpr ⟨z, hzL4h⟩
        omega
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ L3).card)
      have huv : G.Adj u v := (mem_neighborFinset G u v).1 (mem_inter.mp hv).1
      have hvL3 : v ∈ L3 := (mem_inter.mp hv).2
      rw [← hA_union, mem_union, mem_union] at hvL3
      rcases hvL3 with (hv1 | hv2) | hv3
      · exact ⟨v, hv1, huv⟩
      · exact False.elim (hA2_indep u hu v hv2 huv)
      · exact False.elim (hA3_no_L3 v hv3 u huL3 huv.symm)
    obtain ⟨v1, hv1A1, hu1v1⟩ := hex_A1_nbr u1 hu1A2
    obtain ⟨v2, hv2A1, hu2v2⟩ := hex_A1_nbr u2 hu2A2
    have hv1L3 : v1 ∈ L3 := (mem_filter.mp hv1A1).1
    have hv2L3 : v2 ∈ L3 := (mem_filter.mp hv2A1).1
    have hv12 : v1 ≠ v2 := by
      intro eq; subst eq
      have hvnot : v1 ∉ L0 ∪ L1 ∪ L2 := (mem_sdiff.mp (mem_filter.mp hv1L3).1).2
      exact hu12 (hMiracle v1 hvnot u1 hu1A2 hu1v1.symm u2 hu2L3 hu2v2.symm).symm
    obtain ⟨s1, hs1⟩ := (mem_filter.mp hv1L3).2
    obtain ⟨s2, hs2⟩ := (mem_filter.mp hv2L3).2
    have hs1L2 : s1 ∈ L2 := (mem_inter.mp hs1).2
    have hs2L2 : s2 ∈ L2 := (mem_inter.mp hs2).2
    have hv1s1 : G.Adj v1 s1 := (mem_neighborFinset G v1 s1).1 (mem_inter.mp hs1).1
    have hv2s2 : G.Adj v2 s2 := (mem_neighborFinset G v2 s2).1 (mem_inter.mp hs2).1
    have htarget_u := (Classical.choose_spec (hD2_L2_target p0 hp0)).2.2.1
    have htgt_eq : b1 = Classical.choose (hD2_L2_target p0 hp0) := dif_pos hp0
    obtain ⟨q1, hq1C, hu1q1⟩ := htarget_u u1 hu1
    obtain ⟨q2, hq2C, hu2q2⟩ := htarget_u u2 hu2
    have hq1C' : q1 ∈ C b1 := htgt_eq.symm ▸ hq1C
    have hq2C' : q2 ∈ C b1 := htgt_eq.symm ▸ hq2C
    have hq1L2 : q1 ∈ L2 := ((hmem_C_iff b1 hb1L1 q1).1 hq1C').1
    have hq2L2 : q2 ∈ L2 := ((hmem_C_iff b1 hb1L1 q2).1 hq2C').1
    have hbrq1 : br q1 = b1 := ((hmem_C_iff b1 hb1L1 q1).1 hq1C').2
    have hbrq2 : br q2 = b1 := ((hmem_C_iff b1 hb1L1 q2).1 hq2C').2
    have hbrs1 : br s1 = b2 := by
      have hm : br s1 ∈ L1 := hbr_mem s1 hs1L2
      rw [hL1_eq3] at hm; simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact False.elim (hL3_adj_diff_br u1 hu1L3 v1 hv1L3 hu1v1 p0 hp0L2 hp0u1.symm s1 hs1L2 hv1s1 h.symm)
      · exact False.elim (hL3_adj_diff_br u1 hu1L3 v1 hv1L3 hu1v1 q1 hq1L2 hu1q1 s1 hs1L2 hv1s1 (hbrq1.trans h.symm))
      · exact h
    have hbrs2 : br s2 = b2 := by
      have hm : br s2 ∈ L1 := hbr_mem s2 hs2L2
      rw [hL1_eq3] at hm; simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact False.elim (hL3_adj_diff_br u2 hu2L3 v2 hv2L3 hu2v2 p0 hp0L2 hp0u2.symm s2 hs2L2 hv2s2 h.symm)
      · exact False.elim (hL3_adj_diff_br u2 hu2L3 v2 hv2L3 hu2v2 q2 hq2L2 hu2q2 s2 hs2L2 hv2s2 (hbrq2.trans h.symm))
      · exact h
    have hs12 : s1 ≠ s2 := by
      intro eq; subst eq
      have hs1C : s1 ∈ C b2 := (hmem_C_iff b2 hb2L1 s1).2 ⟨hs1L2, hbrs1⟩
      have hsub2 : ({v1, v2} : Finset V) ⊆ G.neighborFinset s1 ∩ A1 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G s1 v1).2 hv1s1.symm, hv1A1⟩
        · rw [hx]; exact mem_inter.mpr ⟨(mem_neighborFinset G s1 v2).2 hv2s2.symm, hv2A1⟩
      have h2c : ({v1, v2} : Finset V).card = 2 := card_pair hv12
      have hle1 := hCb2_degA1_le1 s1 hs1C
      have := card_le_card hsub2
      omega
    have hu1_out := hne_out u1 (mem_sdiff.mp (mem_filter.mp hu1L3).1).2
    have hu2_out := hne_out u2 (mem_sdiff.mp (mem_filter.mp hu2L3).1).2
    have hv1_out := hne_out v1 (mem_sdiff.mp (mem_filter.mp hv1L3).1).2
    have hv2_out := hne_out v2 (mem_sdiff.mp (mem_filter.mp hv2L3).1).2
    have hp0s1 : p0 ≠ s1 := fun eq => hb02 (by dsimp only [b0]; rw [eq, hbrs1])
    have hp0s2 : p0 ≠ s2 := fun eq => hb02 (by dsimp only [b0]; rw [eq, hbrs2])
    have hu1v2 : u1 ≠ v2 := fun eq => Finset.disjoint_left.mp hA12_disj hv2A1 (eq ▸ hu1A2)
    have hu2v1 : u2 ≠ v1 := fun eq => Finset.disjoint_left.mp hA12_disj hv1A1 (eq ▸ hu2A2)
    exact no8 (cycle8
      (nodup8
        (G.ne_of_adj hu1v1) (hu1_out.2.2 s1 hs1L2) (hu1_out.2.1 b2 hb2L1)
        (hu1_out.2.2 s2 hs2L2) hu1v2 hu12 (hu1_out.2.2 p0 hp0L2)
        (hv1_out.2.2 s1 hs1L2) (hv1_out.2.1 b2 hb2L1) (hv1_out.2.2 s2 hs2L2)
        hv12 hu2v1.symm (hv1_out.2.2 p0 hp0L2)
        (hne_12 b2 hb2L1 s1 hs1L2).symm hs12 (hv2_out.2.2 s1 hs1L2).symm
        (hu2_out.2.2 s1 hs1L2).symm hp0s1.symm
        (hne_12 b2 hb2L1 s2 hs2L2) (hv2_out.2.1 b2 hb2L1).symm
        (hu2_out.2.1 b2 hb2L1).symm (hne_12 b2 hb2L1 p0 hp0L2)
        (hv2_out.2.2 s2 hs2L2).symm (hu2_out.2.2 s2 hs2L2).symm hp0s2.symm
        (G.ne_of_adj hu2v2).symm (hv2_out.2.2 p0 hp0L2)
        (hu2_out.2.2 p0 hp0L2))
      hp0u1 hu1v1 hv1s1 (hbrs1 ▸ hbr_adj s1 hs1L2).symm
      (hbrs2 ▸ hbr_adj s2 hs2L2) hv2s2.symm hu2v2.symm hp0u2.symm)
  let D2 : Finset V := A1_free.filter fun v => (G.neighborFinset v ∩ A1_free).card = 2
  let D01 : Finset V := A1_free \ D2
  have hA1_free_split : A1_free.card = D2.card + D01.card := by
    have hsub : D2 ⊆ A1_free := filter_subset _ A1_free
    have := card_sdiff_of_subset hsub
    have hle : D2.card ≤ A1_free.card := card_le_card hsub
    change A1_free.card = D2.card + (A1_free \ D2).card
    omega
  have hA1_free_L3_eq : ∀ v ∈ A1_free, G.neighborFinset v ∩ L3 = G.neighborFinset v ∩ A1_free := by
    intro v hv
    obtain ⟨hvA1, hv_not_hit⟩ := mem_sdiff.mp hv
    have hvL3 : v ∈ L3 := (mem_filter.mp hvA1).1
    ext w
    simp only [mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨hvw, hwL3⟩
      refine ⟨hvw, ?_⟩
      rw [← hA_union, mem_union, mem_union] at hwL3
      rcases hwL3 with (hw1 | hw2) | hw3
      · refine mem_sdiff.mpr ⟨hw1, fun hwh => ?_⟩
        obtain ⟨_, ⟨u, hu⟩⟩ := mem_filter.mp hwh
        have hwnot : w ∉ L0 ∪ L1 ∪ L2 := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hw1).1).1).2
        have hvu := hMiracle w hwnot u (mem_inter.mp hu).2
          ((mem_neighborFinset G w u).1 (mem_inter.mp hu).1) v hvL3 hvw.symm
        exact Finset.disjoint_left.mp hA12_disj hvA1 (hvu ▸ (mem_inter.mp hu).2)
      · exact False.elim (hv_not_hit (mem_filter.mpr ⟨hvA1, ⟨w, mem_inter.mpr ⟨(mem_neighborFinset G v w).2 hvw, hw2⟩⟩⟩))
      · exact False.elim (hA3_no_L3 w hw3 v hvL3 hvw.symm)
    · rintro ⟨hvw, hwF⟩
      exact ⟨hvw, (mem_filter.mp (mem_sdiff.mp hwF).1).1⟩
  have hA1_free_deg_le2 : ∀ v ∈ A1_free, (G.neighborFinset v ∩ A1_free).card ≤ 2 := by
    intro v hv
    have hvA1 : v ∈ A1 := (mem_sdiff.mp hv).1
    have hdeg := hL3_deg_split v (mem_filter.mp hvA1).1
    have hL2d : (G.neighborFinset v ∩ L2).card = 1 := (mem_filter.mp hvA1).2
    rw [hA1_free_L3_eq v hv] at hdeg
    omega
  have hno_P5 : ∀ w0 w1 w2 w3 w4 : V,
      w0 ∈ A1_free → w1 ∈ A1_free → w2 ∈ A1_free → w3 ∈ A1_free → w4 ∈ A1_free →
      w0 ≠ w1 → w0 ≠ w2 → w0 ≠ w3 → w0 ≠ w4 →
      w1 ≠ w2 → w1 ≠ w3 → w1 ≠ w4 →
      w2 ≠ w3 → w2 ≠ w4 → w3 ≠ w4 →
      G.Adj w0 w1 → G.Adj w1 w2 → G.Adj w2 w3 → G.Adj w3 w4 → False := by
    intro w0 w1 w2 w3 w4 hw0 hw1 hw2 hw3 hw4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e01 e12 e23 e34
    have hw0L3 : w0 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hw0).1).1
    have hw1L3 : w1 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hw1).1).1
    have hw2L3 : w2 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hw2).1).1
    have hw3L3 : w3 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hw3).1).1
    have hw4L3 : w4 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hw4).1).1
    obtain ⟨p0, hp0⟩ := (mem_filter.mp hw0L3).2
    obtain ⟨p1, hp1⟩ := (mem_filter.mp hw1L3).2
    obtain ⟨p2, hp2⟩ := (mem_filter.mp hw2L3).2
    obtain ⟨p3, hp3⟩ := (mem_filter.mp hw3L3).2
    obtain ⟨p4, hp4⟩ := (mem_filter.mp hw4L3).2
    have hp0L2 : p0 ∈ L2 := (mem_inter.mp hp0).2
    have hp1L2 : p1 ∈ L2 := (mem_inter.mp hp1).2
    have hp2L2 : p2 ∈ L2 := (mem_inter.mp hp2).2
    have hp3L2 : p3 ∈ L2 := (mem_inter.mp hp3).2
    have hp4L2 : p4 ∈ L2 := (mem_inter.mp hp4).2
    have hw0p0 : G.Adj w0 p0 := (mem_neighborFinset G w0 p0).1 (mem_inter.mp hp0).1
    have hw1p1 : G.Adj w1 p1 := (mem_neighborFinset G w1 p1).1 (mem_inter.mp hp1).1
    have hw2p2 : G.Adj w2 p2 := (mem_neighborFinset G w2 p2).1 (mem_inter.mp hp2).1
    have hw3p3 : G.Adj w3 p3 := (mem_neighborFinset G w3 p3).1 (mem_inter.mp hp3).1
    have hw4p4 : G.Adj w4 p4 := (mem_neighborFinset G w4 p4).1 (mem_inter.mp hp4).1
    have hw1not := (mem_sdiff.mp (mem_filter.mp hw1L3).1).2
    have hw2not := (mem_sdiff.mp (mem_filter.mp hw2L3).1).2
    have hw3not := (mem_sdiff.mp (mem_filter.mp hw3L3).1).2
    have hbr02 : br p0 = br p2 := hMaster3 w1 hw1not w0 hw0L3 w2 hw2L3 h02 e01.symm e12 p0 hp0L2 hw0p0 p2 hp2L2 hw2p2
    have hbr13 : br p1 = br p3 := hMaster3 w2 hw2not w1 hw1L3 w3 hw3L3 h13 e12.symm e23 p1 hp1L2 hw1p1 p3 hp3L2 hw3p3
    have hbr24 : br p2 = br p4 := hMaster3 w3 hw3not w2 hw2L3 w4 hw4L3 h24 e23.symm e34 p2 hp2L2 hw2p2 p4 hp4L2 hw4p4
    have hp02 : p0 ≠ p2 := by
      intro eq; subst eq
      rcases c4_free_of_no_c4 no4 e01.symm hw0p0 hw2p2.symm e12.symm with h | h
      · exact (hne_out w1 hw1not).2.2 p0 hp0L2 h
      · exact h02 h
    have hp13 : p1 ≠ p3 := by
      intro eq; subst eq
      rcases c4_free_of_no_c4 no4 e12.symm hw1p1 hw3p3.symm e23.symm with h | h
      · exact (hne_out w2 hw2not).2.2 p1 hp1L2 h
      · exact h13 h
    have hp24 : p2 ≠ p4 := by
      intro eq; subst eq
      rcases c4_free_of_no_c4 no4 e23.symm hw2p2 hw4p4.symm e34.symm with h | h
      · exact (hne_out w3 hw3not).2.2 p2 hp2L2 h
      · exact h24 h
    have hp40 : p4 = p0 := by
      have hC_eq : C (br p0) = {p0, p2} := by
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact (hmem_C_iff _ (hbr_mem p0 hp0L2) p0).2 ⟨hp0L2, rfl⟩
          · rw [hx]; exact (hmem_C_iff _ (hbr_mem p0 hp0L2) p2).2 ⟨hp2L2, hbr02.symm⟩
        · rw [hC_card _ (hbr_mem p0 hp0L2), card_pair hp02]
      have hp4_in : p4 ∈ C (br p0) := (hmem_C_iff _ (hbr_mem p0 hp0L2) p4).2 ⟨hp4L2, (hbr02.trans hbr24).symm⟩
      rw [hC_eq] at hp4_in; simp only [mem_insert, mem_singleton] at hp4_in
      rcases hp4_in with h | h
      · exact h
      · exact False.elim (hp24 h.symm)
    have hbr01 : br p0 ≠ br p1 := hL3_adj_diff_br w0 hw0L3 w1 hw1L3 e01 p0 hp0L2 hw0p0 p1 hp1L2 hw1p1
    have hb1 : br p1 ∈ L1 := hbr_mem p1 hp1L2
    have hp0p1 : p0 ≠ p1 := fun eq => hbr01 (eq ▸ rfl)
    have hp0p3 : p0 ≠ p3 := fun eq => hbr01 (by rw [eq, hbr13])
    have hw0_out := hne_out w0 (mem_sdiff.mp (mem_filter.mp hw0L3).1).2
    have hw1_out := hne_out w1 hw1not
    have hw3_out := hne_out w3 hw3not
    have hw4_out := hne_out w4 (mem_sdiff.mp (mem_filter.mp hw4L3).1).2
    exact no8 (cycle8
      (nodup8
        h34.symm (hw4_out.2.2 p3 hp3L2) (hw4_out.2.1 _ hb1) (hw4_out.2.2 p1 hp1L2)
        h14.symm h04.symm (hw4_out.2.2 p0 hp0L2)
        (hw3_out.2.2 p3 hp3L2) (hw3_out.2.1 _ hb1) (hw3_out.2.2 p1 hp1L2)
        h13.symm h03.symm (hw3_out.2.2 p0 hp0L2)
        (hne_12 _ hb1 p3 hp3L2).symm hp13.symm (hw1_out.2.2 p3 hp3L2).symm
        (hw0_out.2.2 p3 hp3L2).symm hp0p3.symm
        (hne_12 _ hb1 p1 hp1L2) (hw1_out.2.1 _ hb1).symm (hw0_out.2.1 _ hb1).symm
        (hne_12 _ hb1 p0 hp0L2)
        (hw1_out.2.2 p1 hp1L2).symm (hw0_out.2.2 p1 hp1L2).symm hp0p1.symm
        h01.symm (hw1_out.2.2 p0 hp0L2)
        (hw0_out.2.2 p0 hp0L2))
      (hp40 ▸ hw4p4).symm e34.symm hw3p3 (hbr13 ▸ hbr_adj p3 hp3L2).symm
      (hbr_adj p1 hp1L2) hw1p1.symm e01.symm hw0p0)
  have hD2_deg_D2_le1 : ∀ y ∈ D2, (G.neighborFinset y ∩ D2).card ≤ 1 := by
    intro y hy
    rw [card_le_one]
    intro x hx z hz
    by_contra hxz
    have hyF : y ∈ A1_free := (mem_filter.mp hy).1
    have hxD2 : x ∈ D2 := (mem_inter.mp hx).2
    have hzD2 : z ∈ D2 := (mem_inter.mp hz).2
    have hxF : x ∈ A1_free := (mem_filter.mp hxD2).1
    have hzF : z ∈ A1_free := (mem_filter.mp hzD2).1
    have hyx : G.Adj y x := (mem_neighborFinset G y x).1 (mem_inter.mp hx).1
    have hyz : G.Adj y z := (mem_neighborFinset G y z).1 (mem_inter.mp hz).1
    have hw0_ne : ((G.neighborFinset x ∩ A1_free).erase y).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G x y).2 hyx.symm, hyF⟩),
        (mem_filter.mp hxD2).2]; omega
    have hw4_ne : ((G.neighborFinset z ∩ A1_free).erase y).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G z y).2 hyz.symm, hyF⟩),
        (mem_filter.mp hzD2).2]; omega
    obtain ⟨w0, hw0⟩ := hw0_ne
    obtain ⟨w4, hw4⟩ := hw4_ne
    have hw0y : w0 ≠ y := (mem_erase.mp hw0).1
    have hw4y : w4 ≠ y := (mem_erase.mp hw4).1
    have hw0F : w0 ∈ A1_free := (mem_inter.mp (mem_erase.mp hw0).2).2
    have hw4F : w4 ∈ A1_free := (mem_inter.mp (mem_erase.mp hw4).2).2
    have hxw0 : G.Adj x w0 := (mem_neighborFinset G x w0).1 (mem_inter.mp (mem_erase.mp hw0).2).1
    have hzw4 : G.Adj z w4 := (mem_neighborFinset G z w4).1 (mem_inter.mp (mem_erase.mp hw4).2).1
    have hw0z : w0 ≠ z := fun eq => htri x y z hyx.symm hyz (eq ▸ hxw0).symm
    have hw4x : w4 ≠ x := fun eq => htri z y x hyz.symm hyx (eq ▸ hzw4).symm
    have hw04 : w0 ≠ w4 := by
      intro eq; subst eq
      rcases c4_free_of_no_c4 no4 hyx hxw0 hzw4.symm hyz.symm with h | h
      · exact hw0y.symm h
      · exact hxz h
    exact hno_P5 w0 x y z w4 hw0F hxF hyF hzF hw4F
      (G.ne_of_adj hxw0).symm hw0y hw0z hw04
      (G.ne_of_adj hyx).symm hxz hw4x.symm
      (G.ne_of_adj hyz) hw4y.symm (G.ne_of_adj hzw4)
      hxw0.symm hyx.symm hyz hzw4
  have hD2_le_D01 : D2.card ≤ D01.card := by
    have h1 : D2.card ≤ ∑ y ∈ D2, (G.neighborFinset y ∩ D01).card := by
      calc D2.card = ∑ _y ∈ D2, 1 := by simp
        _ ≤ ∑ y ∈ D2, (G.neighborFinset y ∩ D01).card := sum_le_sum fun y hy => by
          have hun : D2 ∪ D01 = A1_free := union_sdiff_of_subset (filter_subset _ A1_free)
          have hsp : (G.neighborFinset y ∩ D2).card + (G.neighborFinset y ∩ D01).card =
              (G.neighborFinset y ∩ A1_free).card := by
            rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff),
              ← inter_union_distrib_left, hun]
          have h2 : (G.neighborFinset y ∩ A1_free).card = 2 := (mem_filter.mp hy).2
          have hle1 := hD2_deg_D2_le1 y hy
          omega
    have h2 : ∑ x ∈ D01, (G.neighborFinset x ∩ D2).card ≤ D01.card := by
      calc ∑ x ∈ D01, (G.neighborFinset x ∩ D2).card
          ≤ ∑ _x ∈ D01, 1 := sum_le_sum fun x hx => by
            obtain ⟨hxF, hxnot⟩ := mem_sdiff.mp hx
            have hle2 := hA1_free_deg_le2 x hxF
            have hne2 : (G.neighborFinset x ∩ A1_free).card ≠ 2 := fun eq => hxnot (mem_filter.mpr ⟨hxF, eq⟩)
            have hsub := card_le_card (inter_subset_inter_left (filter_subset _ A1_free) :
              G.neighborFinset x ∩ D2 ⊆ G.neighborFinset x ∩ A1_free)
            omega
        _ = D01.card := by simp
    rw [double_count_adj D2 D01] at h1
    omega
  have hA1_no_L4_hit : ∀ v ∈ A1, ∀ z ∈ L4_hit, ¬ G.Adj v z := by
    intro v hv z hz hvz
    obtain ⟨hzL4, ⟨u, hu⟩⟩ := mem_filter.mp hz
    have hznot : z ∉ L0 ∪ L1 ∪ L2 := fun h => (mem_sdiff.mp hzL4).2 (mem_union_left L3 h)
    have hvu := hMiracle z hznot u (mem_inter.mp hu).2
      ((mem_neighborFinset G z u).1 (mem_inter.mp hu).1) v (mem_filter.mp hv).1 hvz.symm
    exact Finset.disjoint_left.mp hA12_disj hv (hvu ▸ (mem_inter.mp hu).2)
  have hA1_hit_to_L4_free : ∀ v ∈ A1_hit, 1 ≤ (G.neighborFinset v ∩ L4_free).card := by
    intro v hv
    obtain ⟨hvA1, ⟨u, hu⟩⟩ := mem_filter.mp hv
    have hvL3 : v ∈ L3 := (mem_filter.mp hvA1).1
    have hvnot : v ∉ L0 ∪ L1 ∪ L2 := (mem_sdiff.mp (mem_filter.mp hvL3).1).2
    have hdeg := hL3_deg_split v hvL3
    have hL2d : (G.neighborFinset v ∩ L2).card = 1 := (mem_filter.mp hvA1).2
    have hL3d : (G.neighborFinset v ∩ L3).card = 1 := by
      have heq : G.neighborFinset v ∩ L3 = {u} := by
        ext w; simp only [mem_inter, mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨hvw, hwL3⟩
          exact hMiracle v hvnot u (mem_inter.mp hu).2
            ((mem_neighborFinset G v u).1 (mem_inter.mp hu).1) w hwL3 hvw
        · intro hwu; rw [hwu]
          exact ⟨(mem_neighborFinset G v u).1 (mem_inter.mp hu).1, (mem_filter.mp (mem_inter.mp hu).2).1⟩
      rw [heq, card_singleton]
    have hL4_eq : G.neighborFinset v ∩ L4 = G.neighborFinset v ∩ L4_free := by
      ext z; simp only [mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hvz, hzL4⟩
        exact ⟨hvz, mem_sdiff.mpr ⟨hzL4, fun hzh => hA1_no_L4_hit v hvA1 z hzh hvz⟩⟩
      · rintro ⟨hvz, hzF⟩
        exact ⟨hvz, (mem_sdiff.mp hzF).1⟩
    rw [hL4_eq] at hdeg
    omega
  have hD01_to_L4_free : ∀ v ∈ D01, 1 ≤ (G.neighborFinset v ∩ L4_free).card := by
    intro v hv
    obtain ⟨hvF, hvnotD2⟩ := mem_sdiff.mp hv
    have hvA1 : v ∈ A1 := (mem_sdiff.mp hvF).1
    have hvL3 : v ∈ L3 := (mem_filter.mp hvA1).1
    have hdeg := hL3_deg_split v hvL3
    have hL2d : (G.neighborFinset v ∩ L2).card = 1 := (mem_filter.mp hvA1).2
    have hL3d : (G.neighborFinset v ∩ L3).card ≤ 1 := by
      rw [hA1_free_L3_eq v hvF]
      have hle2 := hA1_free_deg_le2 v hvF
      have hne2 : (G.neighborFinset v ∩ A1_free).card ≠ 2 := fun eq => hvnotD2 (mem_filter.mpr ⟨hvF, eq⟩)
      omega
    have hL4_eq : G.neighborFinset v ∩ L4 = G.neighborFinset v ∩ L4_free := by
      ext z; simp only [mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hvz, hzL4⟩
        exact ⟨hvz, mem_sdiff.mpr ⟨hzL4, fun hzh => hA1_no_L4_hit v hvA1 z hzh hvz⟩⟩
      · rintro ⟨hvz, hzF⟩
        exact ⟨hvz, (mem_sdiff.mp hzF).1⟩
    rw [hL4_eq] at hdeg
    omega
  have hL4_free_bound : A1_hit.card + D01.card ≤ 2 * L4_free.card := by
    have hdisj : Disjoint A1_hit D01 :=
      Disjoint.mono_right sdiff_subset disjoint_sdiff
    have hsubL3 : A1_hit ∪ D01 ⊆ L3 :=
      union_subset (Subset.trans (filter_subset _ A1) (filter_subset _ L3))
        (Subset.trans sdiff_subset (Subset.trans sdiff_subset (filter_subset _ L3)))
    have h1 : A1_hit.card + D01.card ≤ ∑ v ∈ A1_hit ∪ D01, (G.neighborFinset v ∩ L4_free).card := by
      rw [sum_union hdisj]
      have ha : A1_hit.card ≤ ∑ v ∈ A1_hit, (G.neighborFinset v ∩ L4_free).card :=
        (by simp : A1_hit.card = ∑ _v ∈ A1_hit, 1).trans_le (sum_le_sum hA1_hit_to_L4_free)
      have hb : D01.card ≤ ∑ v ∈ D01, (G.neighborFinset v ∩ L4_free).card :=
        (by simp : D01.card = ∑ _v ∈ D01, 1).trans_le (sum_le_sum hD01_to_L4_free)
      omega
    have h2 : ∑ v ∈ A1_hit ∪ D01, (G.neighborFinset v ∩ L4_free).card ≤
        ∑ v ∈ L3, (G.neighborFinset v ∩ L4_free).card :=
      sum_le_sum_of_subset hsubL3
    have h3s : ∑ v ∈ L3, (G.neighborFinset v ∩ L4_free).card ≤ 2 * L4_free.card := by
      rw [double_count_adj L3 L4_free]
      calc ∑ z ∈ L4_free, (G.neighborFinset z ∩ L3).card
          ≤ ∑ _z ∈ L4_free, 2 := sum_le_sum fun z hz => hL4_deg_L3_le2 z (mem_sdiff.mp hz).1
        _ = 2 * L4_free.card := by simp [mul_comm]
    omega
  have heven : 2 ∣ Fintype.card V := cubic_even_card h3
  have hcard22_and_L4 : 22 ≤ Fintype.card V ∧ 1 ≤ L4.card := by
    by_cases hA3_eq1 : A3.card = 1
    · have hA2_0 := hA3_kills_A2 hA3_eq1
      omega
    · by_cases hA2_eq4 : A2.card = 4
      · have hL4h_ge1 := hA2_eq4_L4_hit hA2_eq4
        omega
      · omega
  refine ⟨hcard22_and_L4.1, ?_⟩
  obtain ⟨z, hzL4⟩ := card_pos.mp (by omega : 0 < L4.card)
  have hznot : z ∉ L0 ∪ L1 ∪ L2 ∪ L3 := (mem_sdiff.mp hzL4).2
  have hz012 : z ∉ L0 ∪ L1 ∪ L2 := fun h => hznot (mem_union_left L3 h)
  refine ⟨z, walk_ge_four ?_ ?_ ?_ ?_⟩
  · exact (hne_out z hz012).1.symm
  · intro hadj; exact hno_adj_r z hz012 hadj.symm
  · rintro w ⟨hrw, hwz⟩
    exact hno_adj_L1 z hz012 w ((mem_neighborFinset G r w).2 hrw) hwz.symm
  · rintro w1 w2 ⟨hrw1, hw12, hw2z⟩
    have hw1L1 : w1 ∈ L1 := (mem_neighborFinset G r w1).2 hrw1
    by_cases hw2r : w2 = r
    · exact hno_adj_r z hz012 (hw2r ▸ hw2z).symm
    · have hw2L2 : w2 ∈ L2 := mem_biUnion.mpr ⟨w1, hw1L1, mem_erase.mpr ⟨hw2r, (mem_neighborFinset G w1 w2).2 hw12⟩⟩
      exact hno_adj_L2_L4 z hzL4 w2 hw2L2 hw2z.symm
theorem cubic_girth6_twentytwo_and_diam4
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V]
    (h3 : ∀ v : V, G.degree v = 3)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    22 ≤ Fintype.card V ∧ (∀ r : V, ∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length) := by
  obtain ⟨r0⟩ := ‹Nonempty V›
  exact ⟨(cubic_girth6_rooted_analysis G r0 h3 htri no4 no5 no8).1,
    fun r => (cubic_girth6_rooted_analysis G r h3 htri no4 no5 no8).2⟩
end Girth6Bound
section Girth7Bound
private lemma cubic_girth7_rooted_analysis
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V)
    (h3 : ∀ v : V, G.degree v = 3)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    34 ≤ Fintype.card V ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 7) → 46 ≤ Fintype.card V) ∧
    (∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length) := by
  classical
  let L0 : Finset V := {r}
  let L1 : Finset V := G.neighborFinset r
  have hL0_card : L0.card = 1 := card_singleton r
  have hL1_card : L1.card = 3 := by rw [card_neighborFinset_eq_degree, h3 r]
  have h01 : Disjoint L0 L1 := by
    rw [disjoint_singleton_left, mem_neighborFinset]; exact G.loopless.irrefl r
  have hL1_indep : ∀ b1 ∈ L1, ∀ b2 ∈ L1, ¬ G.Adj b1 b2 := fun b1 hb1 b2 hb2 hadj =>
    htri r b1 b2 ((mem_neighborFinset G r b1).1 hb1) hadj ((mem_neighborFinset G r b2).1 hb2).symm
  let C : V → Finset V := fun b => (G.neighborFinset b).erase r
  have hC_card : ∀ b ∈ L1, (C b).card = 2 := by
    intro b hb
    have hrb : G.Adj r b := (mem_neighborFinset G r b).1 hb
    rw [card_erase_of_mem ((mem_neighborFinset G b r).2 hrb.symm), card_neighborFinset_eq_degree, h3 b]
  let L2 : Finset V := L1.biUnion C
  have hC_disj : ∀ b1 ∈ L1, ∀ b2 ∈ L1, b1 ≠ b2 → Disjoint (C b1) (C b2) := by
    intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hrb1 : G.Adj r b1 := (mem_neighborFinset G r b1).1 hb1
    have hrb2 : G.Adj r b2 := (mem_neighborFinset G r b2).1 hb2
    have hpr : p ≠ r := (mem_erase.mp hp1).1
    have hb1p : G.Adj b1 p := (mem_neighborFinset G b1 p).1 (mem_erase.mp hp1).2
    have hb2p : G.Adj b2 p := (mem_neighborFinset G b2 p).1 (mem_erase.mp hp2).2
    rcases c4_free_of_no_c4 no4 hrb1 hb1p hb2p.symm hrb2.symm with h | h
    · exact hpr h.symm
    · exact hne h
  have hL2_card : L2.card = 6 := by
    rw [card_biUnion (fun b1 hb1 b2 hb2 hne => hC_disj b1 hb1 b2 hb2 hne),
      sum_congr rfl hC_card, sum_const, smul_eq_mul, hL1_card]
  have h02 : Disjoint L0 L2 := by
    rw [disjoint_singleton_left]
    intro hr2
    obtain ⟨b, _, hrb⟩ := mem_biUnion.mp hr2
    exact (mem_erase.mp hrb).1 rfl
  have h12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro b1 hb1 hb2
    obtain ⟨b2, hb2L1, hmem⟩ := mem_biUnion.mp hb2
    exact hL1_indep b2 hb2L1 b1 hb1 ((mem_neighborFinset G b2 b1).1 (mem_erase.mp hmem).2)
  have hL012_card : (L0 ∪ L1 ∪ L2).card = 10 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h02, h12⟩),
      card_union_of_disjoint h01, hL0_card, hL1_card, hL2_card]
  have hex_br : ∀ p : V, p ∈ L2 → ∃ b ∈ L1, G.Adj b p := by
    intro p hp
    obtain ⟨b, hbL1, hmem⟩ := mem_biUnion.mp hp
    exact ⟨b, hbL1, (mem_neighborFinset G b p).1 (mem_erase.mp hmem).2⟩
  let br : V → V := fun p => if h : p ∈ L2 then Classical.choose (hex_br p h) else r
  have hbr_mem : ∀ p ∈ L2, br p ∈ L1 := by
    intro p hp; simp only [br, dif_pos hp]; exact (Classical.choose_spec (hex_br p hp)).1
  have hbr_adj : ∀ p ∈ L2, G.Adj (br p) p := by
    intro p hp; simp only [br, dif_pos hp]; exact (Classical.choose_spec (hex_br p hp)).2
  have hbr_uniq : ∀ p ∈ L2, ∀ b ∈ L1, G.Adj b p → b = br p := by
    intro p hp b hb hbp
    have hpr : p ≠ r := fun eq => Finset.disjoint_left.mp h02 (mem_singleton.mpr eq) hp
    by_contra hne
    exact Finset.disjoint_left.mp (hC_disj b hb (br p) (hbr_mem p hp) hne)
      (mem_erase.mpr ⟨hpr, (mem_neighborFinset G b p).2 hbp⟩)
      (mem_erase.mpr ⟨hpr, (mem_neighborFinset G (br p) p).2 (hbr_adj p hp)⟩)
  have hne_01 : ∀ x ∈ L1, r ≠ x := fun x hx eq =>
    Finset.disjoint_left.mp h01 (mem_singleton_self r) (eq ▸ hx)
  have hne_02 : ∀ x ∈ L2, r ≠ x := fun x hx eq =>
    Finset.disjoint_left.mp h02 (mem_singleton_self r) (eq ▸ hx)
  have hne_12 : ∀ x ∈ L1, ∀ y ∈ L2, x ≠ y := fun x hx y hy eq =>
    Finset.disjoint_left.mp h12 hx (eq ▸ hy)
  have hne_out : ∀ w : V, w ∉ L0 ∪ L1 ∪ L2 →
      (w ≠ r ∧ (∀ x ∈ L1, w ≠ x) ∧ (∀ y ∈ L2, w ≠ y)) := fun w hw =>
    ⟨fun eq => hw (mem_union_left L2 (mem_union_left L1 (mem_singleton.mpr eq))),
     fun x hx eq => hw (mem_union_left L2 (mem_union_right L0 (eq ▸ hx))),
     fun y hy eq => hw (mem_union_right (L0 ∪ L1) (eq ▸ hy))⟩
  have hL2_indep : ∀ p1 ∈ L2, ∀ p2 ∈ L2, ¬ G.Adj p1 p2 := by
    intro p1 hp1 p2 hp2 h12a
    by_cases hbr : br p1 = br p2
    · exact htri (br p1) p1 p2 (hbr_adj p1 hp1) h12a (hbr ▸ hbr_adj p2 hp2).symm
    · have hb1 : br p1 ∈ L1 := hbr_mem p1 hp1
      have hb2 : br p2 ∈ L1 := hbr_mem p2 hp2
      exact no5 (cycle5
        (nodup5 (hne_12 _ hb1 _ hp1) (hne_12 _ hb1 _ hp2) hbr (hne_01 _ hb1).symm
          (G.ne_of_adj h12a) (hne_12 _ hb2 _ hp1).symm (hne_02 _ hp1).symm
          (hne_12 _ hb2 _ hp2).symm (hne_02 _ hp2).symm (hne_01 _ hb2).symm)
        ((mem_neighborFinset G r _).1 hb1) (hbr_adj p1 hp1) h12a
        (hbr_adj p2 hp2).symm ((mem_neighborFinset G r _).1 hb2).symm)
  let L3 : Finset V := (univ \ (L0 ∪ L1 ∪ L2)).filter fun v => (G.neighborFinset v ∩ L2).Nonempty
  let L4 : Finset V := univ \ (L0 ∪ L1 ∪ L2 ∪ L3)
  have h012_3_disj : Disjoint (L0 ∪ L1 ∪ L2) L3 := by
    rw [Finset.disjoint_right]; intro x hx; exact (mem_sdiff.mp (mem_filter.mp hx).1).2
  have h0123_4_disj : Disjoint (L0 ∪ L1 ∪ L2 ∪ L3) L4 := disjoint_sdiff
  have huniv : L0 ∪ L1 ∪ L2 ∪ L3 ∪ L4 = univ := by ext x; simp [L4]
  have hno_adj_r : ∀ w : V, w ∉ L0 ∪ L1 ∪ L2 → ¬ G.Adj w r := fun w hw hadj =>
    hw (mem_union_left L2 (mem_union_right L0 ((mem_neighborFinset G r w).2 hadj.symm)))
  have hno_adj_L1 : ∀ w : V, w ∉ L0 ∪ L1 ∪ L2 → ∀ b ∈ L1, ¬ G.Adj w b := by
    intro w hw b hb hadj
    have hwr : w ≠ r := (hne_out w hw).1
    have hw2 : w ∈ L2 := mem_biUnion.mpr ⟨b, hb, mem_erase.mpr ⟨hwr, (mem_neighborFinset G b w).2 hadj.symm⟩⟩
    exact hw (mem_union_right (L0 ∪ L1) hw2)
  have hno_adj_L2_L4 : ∀ z ∈ L4, ∀ p ∈ L2, ¬ G.Adj z p := by
    intro z hz p hp hadj
    have hznot : z ∉ L0 ∪ L1 ∪ L2 ∪ L3 := (mem_sdiff.mp hz).2
    have hz012 : z ∉ L0 ∪ L1 ∪ L2 := fun h => hznot (mem_union_left L3 h)
    have hz3 : z ∈ L3 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, hz012⟩,
      ⟨p, mem_inter.mpr ⟨(mem_neighborFinset G z p).2 hadj, hp⟩⟩⟩
    exact hznot (mem_union_right (L0 ∪ L1 ∪ L2) hz3)
  have hL2_deg_L3 : ∀ p ∈ L2, (G.neighborFinset p ∩ L3).card = 2 := by
    intro p hp
    have heq : G.neighborFinset p ∩ L3 = (G.neighborFinset p).erase (br p) := by
      ext w; simp only [mem_inter, mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨hpw, hw3⟩
        refine ⟨fun eq => (mem_sdiff.mp (mem_filter.mp hw3).1).2
          (mem_union_left L2 (mem_union_right L0 (eq ▸ hbr_mem p hp))), hpw⟩
      · rintro ⟨hwbr, hpw⟩
        have hw012 : w ∉ L0 ∪ L1 ∪ L2 := by
          intro hmem; simp only [mem_union] at hmem
          rcases hmem with (hw0 | hw1) | hw2
          · rw [mem_singleton.mp hw0] at hpw
            exact htri r (br p) p ((mem_neighborFinset G r _).1 (hbr_mem p hp)) (hbr_adj p hp) hpw
          · exact hwbr (hbr_uniq p hp w hw1 hpw.symm)
          · exact hL2_indep p hp w hw2 hpw
        exact ⟨hpw, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hw012⟩,
          ⟨p, mem_inter.mpr ⟨(mem_neighborFinset G w p).2 hpw.symm, hp⟩⟩⟩⟩
    rw [heq, card_erase_of_mem ((mem_neighborFinset G p (br p)).2 (hbr_adj p hp).symm),
      card_neighborFinset_eq_degree, h3 p]
  have hL3_deg_L2_eq1 : ∀ v ∈ L3, (G.neighborFinset v ∩ L2).card = 1 := by
    intro v hv
    have hvnot : v ∉ L0 ∪ L1 ∪ L2 := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hge1 : 1 ≤ (G.neighborFinset v ∩ L2).card := card_pos.mpr (mem_filter.mp hv).2
    have hle1 : (G.neighborFinset v ∩ L2).card ≤ 1 := by
      rw [card_le_one]
      intro p1 hp1 p2 hp2
      by_contra hp12
      have hp1L2 : p1 ∈ L2 := (mem_inter.mp hp1).2
      have hp2L2 : p2 ∈ L2 := (mem_inter.mp hp2).2
      have hvp1 : G.Adj v p1 := (mem_neighborFinset G v p1).1 (mem_inter.mp hp1).1
      have hvp2 : G.Adj v p2 := (mem_neighborFinset G v p2).1 (mem_inter.mp hp2).1
      by_cases hbr : br p1 = br p2
      · rcases c4_free_of_no_c4 no4 hvp1 (hbr_adj p1 hp1L2).symm
          (hbr ▸ hbr_adj p2 hp2L2) hvp2.symm with h | h
        · exact (hne_out v hvnot).2.1 _ (hbr_mem p1 hp1L2) h
        · exact hp12 h
      · have hb1 : br p1 ∈ L1 := hbr_mem p1 hp1L2
        have hb2 : br p2 ∈ L1 := hbr_mem p2 hp2L2
        have hv_out := hne_out v hvnot
        exact no6 (cycle6
          (nodup6
            (hne_12 _ hb1 _ hp1L2).symm (hne_02 _ hp1L2).symm (hne_12 _ hb2 _ hp1L2).symm
            hp12 (hv_out.2.2 p1 hp1L2).symm
            (hne_01 _ hb1).symm hbr (hne_12 _ hb1 _ hp2L2) (hv_out.2.1 _ hb1).symm
            (hne_01 _ hb2) (hne_02 _ hp2L2) hv_out.1.symm
            (hne_12 _ hb2 _ hp2L2) (hv_out.2.1 _ hb2).symm
            (hv_out.2.2 p2 hp2L2).symm)
          hvp1 (hbr_adj p1 hp1L2).symm ((mem_neighborFinset G r _).1 hb1).symm
          ((mem_neighborFinset G r _).1 hb2) (hbr_adj p2 hp2L2) hvp2.symm)
    omega
  have hL3_card : L3.card = 12 := by
    have h1 : ∑ v ∈ L3, (G.neighborFinset v ∩ L2).card = 12 := by
      rw [double_count_adj L3 L2, sum_congr rfl hL2_deg_L3, sum_const, smul_eq_mul, hL2_card]
    have h2 : ∑ v ∈ L3, (G.neighborFinset v ∩ L2).card = L3.card := by
      calc ∑ v ∈ L3, (G.neighborFinset v ∩ L2).card = ∑ _v ∈ L3, 1 := sum_congr rfl hL3_deg_L2_eq1
        _ = L3.card := by simp
    omega
  have hcardV : Fintype.card V = 22 + L4.card := by
    have h1 : (L0 ∪ L1 ∪ L2 ∪ L3 ∪ L4).card = Fintype.card V := by rw [huniv, card_univ]
    rw [card_union_of_disjoint h0123_4_disj, card_union_of_disjoint h012_3_disj,
      hL012_card, hL3_card] at h1
    omega
  have hdeg_L3_le1 : ∀ w : V, w ∉ L0 ∪ L1 ∪ L2 → (G.neighborFinset w ∩ L3).card ≤ 1 := by
    intro w hw
    rw [card_le_one]
    intro v1 hv1 v2 hv2
    by_contra hv12
    have hwv1 : G.Adj w v1 := (mem_neighborFinset G w v1).1 (mem_inter.mp hv1).1
    have hwv2 : G.Adj w v2 := (mem_neighborFinset G w v2).1 (mem_inter.mp hv2).1
    have hv1L3 : v1 ∈ L3 := (mem_inter.mp hv1).2
    have hv2L3 : v2 ∈ L3 := (mem_inter.mp hv2).2
    obtain ⟨q1, hq1⟩ := (mem_filter.mp hv1L3).2
    obtain ⟨q2, hq2⟩ := (mem_filter.mp hv2L3).2
    have hq1L2 : q1 ∈ L2 := (mem_inter.mp hq1).2
    have hq2L2 : q2 ∈ L2 := (mem_inter.mp hq2).2
    have hv1q1 : G.Adj v1 q1 := (mem_neighborFinset G v1 q1).1 (mem_inter.mp hq1).1
    have hv2q2 : G.Adj v2 q2 := (mem_neighborFinset G v2 q2).1 (mem_inter.mp hq2).1
    have hw_out := hne_out w hw
    have hv1_out := hne_out v1 (mem_sdiff.mp (mem_filter.mp hv1L3).1).2
    have hv2_out := hne_out v2 (mem_sdiff.mp (mem_filter.mp hv2L3).1).2
    by_cases hq12 : q1 = q2
    · subst hq12
      rcases c4_free_of_no_c4 no4 hwv1 hv1q1 hv2q2.symm hwv2.symm with h | h
      · exact hw_out.2.2 q1 hq1L2 h
      · exact hv12 h
    · by_cases hbr : br q1 = br q2
      · have hb : br q1 ∈ L1 := hbr_mem q1 hq1L2
        exact no6 (cycle6
          (nodup6
            (hv1_out.2.2 q1 hq1L2) (hv1_out.2.1 _ hb) (hv1_out.2.2 q2 hq2L2)
            hv12 (G.ne_of_adj hwv1).symm
            (hne_12 _ hb _ hq1L2).symm hq12 (hv2_out.2.2 q1 hq1L2).symm (hw_out.2.2 q1 hq1L2).symm
            (hne_12 _ hb _ hq2L2) (hv2_out.2.1 _ hb).symm (hw_out.2.1 _ hb).symm
            (hv2_out.2.2 q2 hq2L2).symm (hw_out.2.2 q2 hq2L2).symm
            (G.ne_of_adj hwv2).symm)
          hwv1 hv1q1 (hbr_adj q1 hq1L2).symm (hbr ▸ hbr_adj q2 hq2L2) hv2q2.symm hwv2.symm)
      · have hb1 : br q1 ∈ L1 := hbr_mem q1 hq1L2
        have hb2 : br q2 ∈ L1 := hbr_mem q2 hq2L2
        exact no8 (cycle8
          (nodup8
            (hv1_out.2.2 q1 hq1L2) (hv1_out.2.1 _ hb1) hv1_out.1 (hv1_out.2.1 _ hb2)
            (hv1_out.2.2 q2 hq2L2) hv12 (G.ne_of_adj hwv1).symm
            (hne_12 _ hb1 _ hq1L2).symm (hne_02 _ hq1L2).symm (hne_12 _ hb2 _ hq1L2).symm
            hq12 (hv2_out.2.2 q1 hq1L2).symm (hw_out.2.2 q1 hq1L2).symm
            (hne_01 _ hb1).symm hbr (hne_12 _ hb1 _ hq2L2) (hv2_out.2.1 _ hb1).symm (hw_out.2.1 _ hb1).symm
            (hne_01 _ hb2) (hne_02 _ hq2L2) hv2_out.1.symm hw_out.1.symm
            (hne_12 _ hb2 _ hq2L2) (hv2_out.2.1 _ hb2).symm (hw_out.2.1 _ hb2).symm
            (hv2_out.2.2 q2 hq2L2).symm (hw_out.2.2 q2 hq2L2).symm
            (G.ne_of_adj hwv2).symm)
          hwv1 hv1q1 (hbr_adj q1 hq1L2).symm ((mem_neighborFinset G r _).1 hb1).symm
          ((mem_neighborFinset G r _).1 hb2) (hbr_adj q2 hq2L2) hv2q2.symm hwv2.symm)
  have hL3_deg_split : ∀ u ∈ L3,
      (G.neighborFinset u ∩ L3).card + (G.neighborFinset u ∩ L4).card = 2 := by
    intro u hu
    have hunot : u ∉ L0 ∪ L1 ∪ L2 := (mem_sdiff.mp (mem_filter.mp hu).1).2
    have h1 : G.neighborFinset u =
        (G.neighborFinset u ∩ L2) ∪ (G.neighborFinset u ∩ L3) ∪ (G.neighborFinset u ∩ L4) := by
      ext w; simp only [mem_union, mem_inter]
      constructor
      · intro hw
        have hwU : w ∈ L0 ∪ L1 ∪ L2 ∪ L3 ∪ L4 := huniv.symm ▸ mem_univ w
        simp only [mem_union] at hwU
        rcases hwU with (((hw0 | hw1) | hw2) | hw3) | hw4
        · exact False.elim (hno_adj_r u hunot (mem_singleton.mp hw0 ▸ (mem_neighborFinset G u w).1 hw))
        · exact False.elim (hno_adj_L1 u hunot w hw1 ((mem_neighborFinset G u w).1 hw))
        · exact Or.inl (Or.inl ⟨hw, hw2⟩)
        · exact Or.inl (Or.inr ⟨hw, hw3⟩)
        · exact Or.inr ⟨hw, hw4⟩
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    have hd23 : Disjoint L2 L3 := Disjoint.mono_left subset_union_right h012_3_disj
    have hd24 : Disjoint L2 L4 :=
      Disjoint.mono_left (Subset.trans subset_union_right subset_union_left) h0123_4_disj
    have hd34 : Disjoint L3 L4 := Disjoint.mono_left subset_union_right h0123_4_disj
    have hcard := congrArg Finset.card h1
    rw [card_neighborFinset_eq_degree, h3 u,
      card_union_of_disjoint (disjoint_union_left.mpr
        ⟨Disjoint.mono inter_subset_right inter_subset_right hd24,
         Disjoint.mono inter_subset_right inter_subset_right hd34⟩),
      card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hd23),
      hL3_deg_L2_eq1 u hu] at hcard
    omega
  have hsum_L3_L4_le : ∑ u ∈ L3, (G.neighborFinset u ∩ L4).card ≤ L4.card := by
    rw [double_count_adj L3 L4]
    calc ∑ z ∈ L4, (G.neighborFinset z ∩ L3).card
        ≤ ∑ _z ∈ L4, 1 := sum_le_sum fun z hz =>
          hdeg_L3_le1 z (fun h => (mem_sdiff.mp hz).2 (mem_union_left L3 h))
      _ = L4.card := by simp
  have hL4_ge12 : 12 ≤ L4.card := by
    have hge : 12 ≤ ∑ u ∈ L3, (G.neighborFinset u ∩ L4).card := by
      calc 12 = L3.card := hL3_card.symm
        _ = ∑ _u ∈ L3, 1 := by simp
        _ ≤ ∑ u ∈ L3, (G.neighborFinset u ∩ L4).card := sum_le_sum fun u hu => by
          have hsp := hL3_deg_split u hu
          have hle := hdeg_L3_le1 u (mem_sdiff.mp (mem_filter.mp hu).1).2
          omega
    omega
  refine ⟨by omega, ?_, ?_⟩
  ·
    intro no7
    have hL3_indep : ∀ u ∈ L3, (G.neighborFinset u ∩ L3).card = 0 := by
      intro u hu
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv
      have huv : G.Adj u v := (mem_neighborFinset G u v).1 (mem_inter.mp hv).1
      have hvL3 : v ∈ L3 := (mem_inter.mp hv).2
      obtain ⟨q1, hq1⟩ := (mem_filter.mp hu).2
      obtain ⟨q2, hq2⟩ := (mem_filter.mp hvL3).2
      have hq1L2 : q1 ∈ L2 := (mem_inter.mp hq1).2
      have hq2L2 : q2 ∈ L2 := (mem_inter.mp hq2).2
      have huq1 : G.Adj u q1 := (mem_neighborFinset G u q1).1 (mem_inter.mp hq1).1
      have hvq2 : G.Adj v q2 := (mem_neighborFinset G v q2).1 (mem_inter.mp hq2).1
      have hu_out := hne_out u (mem_sdiff.mp (mem_filter.mp hu).1).2
      have hv_out := hne_out v (mem_sdiff.mp (mem_filter.mp hvL3).1).2
      by_cases hq12 : q1 = q2
      · subst hq12; exact htri u v q1 huv hvq2 huq1.symm
      · by_cases hbr : br q1 = br q2
        · have hb : br q1 ∈ L1 := hbr_mem q1 hq1L2
          exact no5 (cycle5
            (nodup5
              (hv_out.2.2 q2 hq2L2) (hv_out.2.1 _ hb) (hv_out.2.2 q1 hq1L2) (G.ne_of_adj huv).symm
              (hne_12 _ hb _ hq2L2).symm (Ne.symm hq12) (hu_out.2.2 q2 hq2L2).symm
              (hne_12 _ hb _ hq1L2) (hu_out.2.1 _ hb).symm
              (hu_out.2.2 q1 hq1L2).symm)
            huv hvq2 (hbr ▸ hbr_adj q2 hq2L2).symm (hbr_adj q1 hq1L2) huq1.symm)
        · have hb1 : br q1 ∈ L1 := hbr_mem q1 hq1L2
          have hb2 : br q2 ∈ L1 := hbr_mem q2 hq2L2
          exact no7 (cycle7
            (nodup7
              (hv_out.2.2 q2 hq2L2) (hv_out.2.1 _ hb2) hv_out.1 (hv_out.2.1 _ hb1)
              (hv_out.2.2 q1 hq1L2) (G.ne_of_adj huv).symm
              (hne_12 _ hb2 _ hq2L2).symm (hne_02 _ hq2L2).symm (hne_12 _ hb1 _ hq2L2).symm
              (Ne.symm hq12) (hu_out.2.2 q2 hq2L2).symm
              (hne_01 _ hb2).symm (Ne.symm hbr) (hne_12 _ hb2 _ hq1L2) (hu_out.2.1 _ hb2).symm
              (hne_01 _ hb1) (hne_02 _ hq1L2) hu_out.1.symm
              (hne_12 _ hb1 _ hq1L2) (hu_out.2.1 _ hb1).symm
              (hu_out.2.2 q1 hq1L2).symm)
            huv hvq2 (hbr_adj q2 hq2L2).symm ((mem_neighborFinset G r _).1 hb2).symm
            ((mem_neighborFinset G r _).1 hb1) (hbr_adj q1 hq1L2) huq1.symm)
    have hge24 : 24 = ∑ u ∈ L3, (G.neighborFinset u ∩ L4).card := by
      calc 24 = 2 * L3.card := by omega
        _ = ∑ _u ∈ L3, 2 := by simp [mul_comm]
        _ = ∑ u ∈ L3, (G.neighborFinset u ∩ L4).card := sum_congr rfl fun u hu => by
          have hsp := hL3_deg_split u hu
          have h0 := hL3_indep u hu
          omega
    omega
  ·
    obtain ⟨z, hzL4⟩ := card_pos.mp (by omega : 0 < L4.card)
    have hznot : z ∉ L0 ∪ L1 ∪ L2 ∪ L3 := (mem_sdiff.mp hzL4).2
    have hz012 : z ∉ L0 ∪ L1 ∪ L2 := fun h => hznot (mem_union_left L3 h)
    refine ⟨z, walk_ge_four ?_ ?_ ?_ ?_⟩
    · exact (hne_out z hz012).1.symm
    · intro hadj; exact hno_adj_r z hz012 hadj.symm
    · rintro w ⟨hrw, hwz⟩
      exact hno_adj_L1 z hz012 w ((mem_neighborFinset G r w).2 hrw) hwz.symm
    · rintro w1 w2 ⟨hrw1, hw12, hw2z⟩
      have hw1L1 : w1 ∈ L1 := (mem_neighborFinset G r w1).2 hrw1
      by_cases hw2r : w2 = r
      · exact hno_adj_r z hz012 (hw2r ▸ hw2z).symm
      · have hw2L2 : w2 ∈ L2 := mem_biUnion.mpr ⟨w1, hw1L1, mem_erase.mpr ⟨hw2r, (mem_neighborFinset G w1 w2).2 hw12⟩⟩
        exact hno_adj_L2_L4 z hzL4 w2 hw2L2 hw2z.symm
theorem cubic_girth7_thirtyfour
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V]
    (h3 : ∀ v : V, G.degree v = 3)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    34 ≤ Fintype.card V ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 7) → 46 ≤ Fintype.card V) ∧
    (∀ r : V, ∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length) := by
  obtain ⟨r0⟩ := ‹Nonempty V›
  have h0 := cubic_girth7_rooted_analysis G r0 h3 htri no4 no5 no6 no8
  exact ⟨h0.1, h0.2.1, fun r => (cubic_girth7_rooted_analysis G r h3 htri no4 no5 no6 no8).2.2⟩
end Girth7Bound
section CombinedWrappers
theorem cubic_trifree_eighteen_and_diam4_of_no_c4_c8
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V]
    (h3 : ∀ v : V, G.degree v = 3)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    18 ≤ Fintype.card V ∧ ∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length := by
  by_cases hc5 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5
  · exact cubic_girth5_eighteen_and_diam4 G h3 htri no4 no8 hc5
  · obtain ⟨h22, hdiam⟩ := cubic_girth6_twentytwo_and_diam4 G h3 htri no4 hc5 no8
    obtain ⟨r0⟩ := ‹Nonempty V›
    obtain ⟨z, hz⟩ := hdiam r0
    exact ⟨by omega, r0, z, hz⟩
theorem cubic_sixteen_of_no_c4_c8
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V]
    (h3 : ∀ v : V, G.degree v = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    16 ≤ Fintype.card V := by
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · exact cubic_tri_sixteen_of_no_c4_c8 G h3 no4 no8 htri
  · have htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a :=
      fun a b c hab hbc hca => htri ⟨a, b, c, hab, hbc, hca⟩
    have h18 := (cubic_trifree_eighteen_and_diam4_of_no_c4_c8 G h3 htf no4 no8).1
    omega
end CombinedWrappers
end W2CubicC8Bounds

namespace W2NonCubicC8Bounds
open SimpleGraph Finset
open List (nodup_cons not_mem_nil nodup_nil)
private lemma cycle4 {W : Type*} {H : SimpleGraph W} {a b c d : W}
    (hnd : [b, c, d, a].Nodup)
    (e1 : H.Adj a b) (e2 : H.Adj b c) (e3 : H.Adj c d) (e4 : H.Adj d a) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩
private lemma no4_quad {W : Type*} {H : SimpleGraph W}
    (no4 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4)
    {a x b y : W}
    (e1 : H.Adj a x) (e2 : H.Adj x b) (e3 : H.Adj b y) (e4 : H.Adj y a) :
    a = b ∨ x = y := by
  by_contra h
  have hab : a ≠ b := fun he => h (Or.inl he)
  have hxy : x ≠ y := fun he => h (Or.inr he)
  have hnd : [x, b, y, a].Nodup := by
    simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨e2.ne, hxy, e1.ne.symm⟩, ⟨e3.ne, hab.symm⟩, e4.ne⟩
  exact no4 (cycle4 hnd e1 e2 e3 e4)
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
private lemma double_count_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (A B : Finset W) :
    ∑ a ∈ A, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, (H.neighborFinset b ∩ A).card := by
  have hL : ∀ a ∈ A, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, if H.Adj a b then 1 else 0 := by
    intro a _
    rw [← card_filter]
    congr 1
    ext b
    simp [mem_neighborFinset, and_comm]
  have hR : ∀ b ∈ B, (H.neighborFinset b ∩ A).card = ∑ a ∈ A, if H.Adj b a then 1 else 0 := by
    intro b _
    rw [← card_filter]
    congr 1
    ext a
    simp [mem_neighborFinset, and_comm]
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  by_cases h : H.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ H.Adj b a := fun hba => h hba.symm
    simp [h, h']
private lemma even_sum_inter_card {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    Even (∑ u ∈ S, (H.neighborFinset u ∩ S).card) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_self : H.neighborFinset a ∩ insert a s = H.neighborFinset a ∩ s := by
      ext x
      simp only [mem_inter, mem_neighborFinset, mem_insert]
      constructor
      · rintro ⟨hax, rfl | hxs⟩
        · exact absurd hax (H.loopless.irrefl x)
        · exact ⟨hax, hxs⟩
      · rintro ⟨hax, hxs⟩
        exact ⟨hax, Or.inr hxs⟩
    have hsplit : ∀ u ∈ s, (H.neighborFinset u ∩ insert a s).card =
        (H.neighborFinset u ∩ s).card + (if H.Adj a u then 1 else 0) := by
      intro u _
      by_cases hau : H.Adj a u
      · have hmem : a ∈ H.neighborFinset u := (mem_neighborFinset H u a).2 hau.symm
        have hnot : a ∉ H.neighborFinset u ∩ s := fun h => ha (mem_inter.mp h).2
        have heq : H.neighborFinset u ∩ insert a s = insert a (H.neighborFinset u ∩ s) := by
          ext x
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hux, rfl | hxs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hux, hxs⟩
          · rintro (rfl | ⟨hux, hxs⟩)
            · exact ⟨hmem, Or.inl rfl⟩
            · exact ⟨hux, Or.inr hxs⟩
        rw [heq, card_insert_of_notMem hnot, if_pos hau]
      · have heq : H.neighborFinset u ∩ insert a s = H.neighborFinset u ∩ s := by
          ext x
          simp only [mem_inter, mem_neighborFinset, mem_insert]
          constructor
          · rintro ⟨hux, rfl | hxs⟩
            · exact absurd hux.symm hau
            · exact ⟨hux, hxs⟩
          · rintro ⟨hux, hxs⟩
            exact ⟨hux, Or.inr hxs⟩
        rw [heq, if_neg hau, add_zero]
    have hsum_ind : ∑ u ∈ s, (if H.Adj a u then 1 else 0) = (H.neighborFinset a ∩ s).card := by
      rw [← card_filter]
      congr 1
      ext u
      simp [mem_neighborFinset, and_comm]
    rw [ha_self, sum_congr rfl hsplit, sum_add_distrib, hsum_ind]
    rcases ih with ⟨k, hk⟩
    refine ⟨k + (H.neighborFinset a ∩ s).card, ?_⟩
    omega
theorem noncubic_girth7_fortyfive
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hind : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (r : V) (hr : 4 ≤ G.degree r) :
    11 * G.degree r + 1 ≤ Fintype.card V ∧
    45 ≤ Fintype.card V ∧
    (∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length) ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 7) →
      15 * G.degree r + 1 ≤ Fintype.card V ∧ 61 ≤ Fintype.card V) := by
  have ne_of_disj : ∀ {A B : Finset V} {x y : V}, Disjoint A B → x ∈ A → y ∈ B → x ≠ y :=
    fun h hx hy he => Finset.disjoint_left.mp h hx (he ▸ hy)
  let d : ℕ := G.degree r
  let L0 : Finset V := {r}
  let L1 : Finset V := G.neighborFinset r
  have hr0 : r ∈ L0 := mem_singleton_self r
  have hL1_card : L1.card = d := G.card_neighborFinset_eq_degree r
  have hL1_deg : ∀ b ∈ L1, G.degree b = 3 := by
    intro b hb
    rcases hind ((mem_neighborFinset G r b).1 hb) with h3 | h3
    · omega
    · exact h3
  have h01 : Disjoint L0 L1 := by
    rw [disjoint_singleton_left, mem_neighborFinset]
    exact G.loopless.irrefl r
  let P2 : Finset (Σ _a : V, V) := L1.sigma fun a => (G.neighborFinset a).erase r
  let f2 : (Σ _a : V, V) → V := fun p => p.2
  have hinj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨a1, u1⟩ h1 ⟨a2, u2⟩ h2 heq
    change u1 = u2 at heq
    subst heq
    simp only [P2, L1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    rcases no4_quad no4 h1.1 h1.2.2 h2.2.2.symm h2.1.symm with hru | ha
    · exact absurd hru.symm h1.2.1
    · subst ha; rfl
  let L2 : Finset V := P2.image f2
  have hP2_card : P2.card = 2 * d := by
    rw [card_sigma]
    have hterm : ∀ a ∈ L1, ((G.neighborFinset a).erase r).card = 2 := by
      intro a ha
      have hra : G.Adj r a := (mem_neighborFinset G r a).1 ha
      rw [card_erase_of_mem ((mem_neighborFinset G a r).2 hra.symm),
        card_neighborFinset_eq_degree, hL1_deg a ha]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hL1_card, mul_comm]
  have hL2_card : L2.card = 2 * d := by rw [card_image_of_injOn hinj2, hP2_card]
  have h02 : Disjoint L0 L2 := by
    rw [disjoint_singleton_left]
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
    exact htri r a u hm.1 hm.2.2 ((mem_neighborFinset G r u).1 hy1).symm
  have hL2_indep : ∀ u1 ∈ L2, ∀ u2 ∈ L2, ¬ G.Adj u1 u2 := by
    intro u1 hu1 u2 hu2 hadj
    obtain ⟨⟨b1, u1'⟩, hm1, rfl⟩ := mem_image.mp hu1
    obtain ⟨⟨b2, u2'⟩, hm2, rfl⟩ := mem_image.mp hu2
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm1 hm2
    have hb1 : b1 ∈ L1 := (mem_neighborFinset G r b1).2 hm1.1
    have hb2 : b2 ∈ L1 := (mem_neighborFinset G r b2).2 hm2.1
    by_cases hb : b1 = b2
    · subst hb
      exact htri b1 u1' u2' hm1.2.2 hadj hm2.2.2.symm
    · have hnd : [b1, u1', u2', b2, r].Nodup := by
        simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨ne_of_disj h12 hb1 hu1, ne_of_disj h12 hb1 hu2, hb, (ne_of_disj h01 hr0 hb1).symm⟩,
          ⟨G.ne_of_adj hadj, (ne_of_disj h12 hb2 hu1).symm, (ne_of_disj h02 hr0 hu1).symm⟩,
          ⟨(ne_of_disj h12 hb2 hu2).symm, (ne_of_disj h02 hr0 hu2).symm⟩,
          (ne_of_disj h01 hr0 hb2).symm⟩
      exact no5 (cycle5 hnd hm1.1 hm1.2.2 hadj hm2.2.2.symm hm2.1.symm)
  let P3 : Finset (Σ _bu : (Σ _a : V, V), V) :=
    P2.sigma fun bu => (G.neighborFinset bu.2).erase bu.1
  let f3 : (Σ _bu : (Σ _a : V, V), V) → V := fun t => t.2
  let L3 : Finset V := P3.image f3
  have h03 : Disjoint L0 L3 := by
    rw [disjoint_singleton_left]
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
    have hry : G.Adj r y' := (mem_neighborFinset G r y').1 hy1
    rcases no4_quad no4 hm.1.1 hm.1.2.2 hm.2.2 hry.symm with hru | hby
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
    have hp1 : (⟨b1, u1⟩ : Σ _a : V, V) ∈ P2 := (mem_sigma.mp (mem_coe.mp h1)).1
    have hp2 : (⟨b2, u2⟩ : Σ _a : V, V) ∈ P2 := (mem_sigma.mp (mem_coe.mp h2)).1
    simp only [P3, P2, L1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    have hb1 : b1 ∈ L1 := (mem_neighborFinset G r b1).2 h1.1.1
    have hb2 : b2 ∈ L1 := (mem_neighborFinset G r b2).2 h2.1.1
    have hu_eq : u1 = u2 := by
      by_contra hu_ne
      by_cases hb : b1 = b2
      · subst hb
        rcases no4_quad no4 h1.1.2.2 h1.2.2 h2.2.2.symm h2.1.2.2.symm with hby | huu
        · exact h1.2.1 hby.symm
        · exact hu_ne huu
      · have hnd : [b1, u1, y1, u2, b2, r].Nodup := by
          simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h12 hb1 hu1_L2, ne_of_disj h13 hb1 hy3,
              ne_of_disj h12 hb1 hu2_L2, hb, (ne_of_disj h01 hr0 hb1).symm⟩,
            ⟨ne_of_disj h23 hu1_L2 hy3, hu_ne, (ne_of_disj h12 hb2 hu1_L2).symm,
              (ne_of_disj h02 hr0 hu1_L2).symm⟩,
            ⟨(ne_of_disj h23 hu2_L2 hy3).symm, (ne_of_disj h13 hb2 hy3).symm,
              (ne_of_disj h03 hr0 hy3).symm⟩,
            ⟨(ne_of_disj h12 hb2 hu2_L2).symm, (ne_of_disj h02 hr0 hu2_L2).symm⟩,
            (ne_of_disj h01 hr0 hb2).symm⟩
        exact no6 (cycle6 hnd h1.1.1 h1.1.2.2 h1.2.2 h2.2.2.symm h2.1.2.2.symm h2.1.1.symm)
    have hbu_eq : (⟨b1, u1⟩ : Σ _a : V, V) = ⟨b2, u2⟩ := hinj2 hp1 hp2 hu_eq
    cases hbu_eq
    rfl
  have hL3_ge : 4 * d ≤ L3.card := by
    rw [card_image_of_injOn hinj3, card_sigma]
    calc 4 * d = P2.card * 2 := by rw [hP2_card]; omega
      _ = ∑ _bu ∈ P2, 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ bu ∈ P2, ((G.neighborFinset bu.2).erase bu.1).card := by
          refine sum_le_sum fun bu hbu => ?_
          simp only [P2, mem_sigma, mem_erase, mem_neighborFinset] at hbu
          rw [card_erase_of_mem ((mem_neighborFinset G bu.2 bu.1).2 hbu.2.2.symm),
            card_neighborFinset_eq_degree]
          have := hmin bu.2
          omega
  let B3 : Finset V := L0 ∪ L1 ∪ L2 ∪ L3
  let L4 : Finset V := Finset.univ \ B3
  have hB3_card : B3.card = 1 + 3 * d + L3.card := by
    have c01 : (L0 ∪ L1).card = 1 + d := by
      rw [card_union_of_disjoint h01, card_singleton, hL1_card]
    have c012 : (L0 ∪ L1 ∪ L2).card = 1 + 3 * d := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h02, h12⟩), c01, hL2_card]
      omega
    rw [show B3 = L0 ∪ L1 ∪ L2 ∪ L3 from rfl,
      card_union_of_disjoint (disjoint_union_left.mpr
        ⟨disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩), c012]
  have hcard_total : Fintype.card V = 1 + 3 * d + L3.card + L4.card := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ B3)
    rw [hB3_card, card_univ] at h1
    change L4.card + (1 + 3 * d + L3.card) = Fintype.card V at h1
    omega
  have hL34_disj : Disjoint L3 L4 := by
    rw [Finset.disjoint_left]
    intro x hx3 hx4
    exact (mem_sdiff.mp hx4).2 (mem_union_right _ hx3)
  have hL3_deg_le1 : ∀ v ∈ L3 ∪ L4, (G.neighborFinset v ∩ L3).card ≤ 1 := by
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
    rw [card_le_one]
    intro y1 hy1 y2 hy2
    by_contra hy_ne
    obtain ⟨hvy1, hy1_L3⟩ := mem_inter.mp hy1
    obtain ⟨hvy2, hy2_L3⟩ := mem_inter.mp hy2
    have e_vy1 : G.Adj v y1 := (mem_neighborFinset G v y1).1 hvy1
    have e_vy2 : G.Adj v y2 := (mem_neighborFinset G v y2).1 hvy2
    obtain ⟨⟨⟨b1, u1⟩, y1'⟩, hm1, rfl⟩ := mem_image.mp hy1_L3
    obtain ⟨⟨⟨b2, u2⟩, y2'⟩, hm2, rfl⟩ := mem_image.mp hy2_L3
    have hu1_L2 : u1 ∈ L2 := mem_image.mpr ⟨⟨b1, u1⟩, (mem_sigma.mp hm1).1, rfl⟩
    have hu2_L2 : u2 ∈ L2 := mem_image.mpr ⟨⟨b2, u2⟩, (mem_sigma.mp hm2).1, rfl⟩
    simp only [P3, P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm1 hm2
    have hb1 : b1 ∈ L1 := (mem_neighborFinset G r b1).2 hm1.1.1
    have hb2 : b2 ∈ L1 := (mem_neighborFinset G r b2).2 hm2.1.1
    by_cases hu : u1 = u2
    · subst hu
      rcases no4_quad no4 hm1.2.2 e_vy1.symm e_vy2 hm2.2.2.symm with huv | hyy
      · exact hv2 (huv ▸ hu1_L2)
      · exact hy_ne hyy
    · by_cases hb : b1 = b2
      · subst hb
        have hnd : [u1, y1', v, y2', u2, b1].Nodup := by
          simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h23 hu1_L2 hy1_L3, fun h => hv2 (h ▸ hu1_L2),
              ne_of_disj h23 hu1_L2 hy2_L3, hu, (ne_of_disj h12 hb1 hu1_L2).symm⟩,
            ⟨(G.ne_of_adj e_vy1).symm, hy_ne, (ne_of_disj h23 hu2_L2 hy1_L3).symm,
              (ne_of_disj h13 hb1 hy1_L3).symm⟩,
            ⟨G.ne_of_adj e_vy2, fun h => hv2 (h.symm ▸ hu2_L2), fun h => hv1 (h.symm ▸ hb1)⟩,
            ⟨(ne_of_disj h23 hu2_L2 hy2_L3).symm, (ne_of_disj h13 hb1 hy2_L3).symm⟩,
            (ne_of_disj h12 hb1 hu2_L2).symm⟩
        exact no6 (cycle6 hnd hm1.1.2.2 hm1.2.2 e_vy1.symm e_vy2 hm2.2.2.symm hm2.1.2.2.symm)
      · have hnd : [b1, u1, y1', v, y2', u2, b2, r].Nodup := by
          simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h12 hb1 hu1_L2, ne_of_disj h13 hb1 hy1_L3,
              fun h => hv1 (h ▸ hb1), ne_of_disj h13 hb1 hy2_L3,
              ne_of_disj h12 hb1 hu2_L2, hb, (ne_of_disj h01 hr0 hb1).symm⟩,
            ⟨ne_of_disj h23 hu1_L2 hy1_L3, fun h => hv2 (h ▸ hu1_L2),
              ne_of_disj h23 hu1_L2 hy2_L3, hu, (ne_of_disj h12 hb2 hu1_L2).symm,
              (ne_of_disj h02 hr0 hu1_L2).symm⟩,
            ⟨(G.ne_of_adj e_vy1).symm, hy_ne, (ne_of_disj h23 hu2_L2 hy1_L3).symm,
              (ne_of_disj h13 hb2 hy1_L3).symm, (ne_of_disj h03 hr0 hy1_L3).symm⟩,
            ⟨G.ne_of_adj e_vy2, fun h => hv2 (h.symm ▸ hu2_L2),
              fun h => hv1 (h.symm ▸ hb2), fun h => hv0 (h.symm ▸ hr0)⟩,
            ⟨(ne_of_disj h23 hu2_L2 hy2_L3).symm, (ne_of_disj h13 hb2 hy2_L3).symm,
              (ne_of_disj h03 hr0 hy2_L3).symm⟩,
            ⟨(ne_of_disj h12 hb2 hu2_L2).symm, (ne_of_disj h02 hr0 hu2_L2).symm⟩,
            (ne_of_disj h01 hr0 hb2).symm⟩
        exact no8 (cycle8 hnd hm1.1.1 hm1.1.2.2 hm1.2.2 e_vy1.symm e_vy2
          hm2.2.2.symm hm2.1.2.2.symm hm2.1.1.symm)
  have hL3_split : ∀ y ∈ L3,
      2 ≤ (G.neighborFinset y ∩ L3).card + (G.neighborFinset y ∩ L4).card := by
    intro y hy
    obtain ⟨⟨⟨b, u⟩, y'⟩, hm, rfl⟩ := mem_image.mp hy
    have hu_L2 : u ∈ L2 := mem_image.mpr ⟨⟨b, u⟩, (mem_sigma.mp hm).1, rfl⟩
    have hm_coe : (⟨⟨b, u⟩, y'⟩ : Σ _bu : (Σ _a : V, V), V) ∈ P3 := hm
    simp only [P3, P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    have heq_set : (G.neighborFinset y').erase u =
        (G.neighborFinset y' ∩ L3) ∪ (G.neighborFinset y' ∩ L4) := by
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
            exact Finset.disjoint_left.mp h13 ((mem_neighborFinset G r y').2 hyx.symm) hy
          · have hyr : y' ≠ r := (ne_of_disj h03 hr0 hy).symm
            have hy2 : y' ∈ L2 := mem_image.mpr ⟨⟨x, y'⟩,
              mem_sigma.mpr ⟨hx1, mem_erase.mpr ⟨hyr, (mem_neighborFinset G x y').2 hyx.symm⟩⟩,
              rfl⟩
            exact Finset.disjoint_left.mp h23 hy2 hy
          · obtain ⟨⟨b', x'⟩, hmx, rfl⟩ := mem_image.mp hx2
            have hb' : b' ∈ L1 := (mem_sigma.mp hmx).1
            have hyb' : y' ≠ b' := (ne_of_disj h13 hb' hy).symm
            have hm' : (⟨⟨b', x'⟩, y'⟩ : Σ _bu : (Σ _a : V, V), V) ∈ P3 :=
              mem_sigma.mpr ⟨hmx, mem_erase.mpr ⟨hyb', (mem_neighborFinset G x' y').2 hyx.symm⟩⟩
            have heq_t : (⟨⟨b', x'⟩, y'⟩ : Σ _bu : (Σ _a : V, V), V) = ⟨⟨b, u⟩, y'⟩ :=
              hinj3 hm' hm_coe rfl
            have hxu_eq : x' = u := congrArg Sigma.snd (congrArg Sigma.fst heq_t)
            exact hxu hxu_eq
      · rintro (⟨hyx, hx3⟩ | ⟨hyx, hx4⟩)
        · exact ⟨(ne_of_disj h23 hu_L2 hx3).symm, hyx⟩
        · refine ⟨fun h => (mem_sdiff.mp hx4).2 ?_, hyx⟩
          subst h
          exact mem_union_left _ (mem_union_right _ hu_L2)
    have hdisj : Disjoint (G.neighborFinset y' ∩ L3) (G.neighborFinset y' ∩ L4) :=
      Disjoint.mono inter_subset_right inter_subset_right hL34_disj
    rw [← card_union_of_disjoint hdisj, ← heq_set,
      card_erase_of_mem ((mem_neighborFinset G y' u).2 hm.2.2.symm),
      card_neighborFinset_eq_degree]
    have := hmin y'
    omega
  have hdouble : ∑ y ∈ L3, (G.neighborFinset y ∩ L4).card ≤ L4.card := by
    rw [double_count_adj G L3 L4]
    calc ∑ z ∈ L4, (G.neighborFinset z ∩ L3).card
        ≤ ∑ _z ∈ L4, 1 := sum_le_sum fun z hz => hL3_deg_le1 z (mem_union_right _ hz)
      _ = L4.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hL4_ge : L3.card ≤ L4.card := by
    have hsum : L3.card ≤ ∑ y ∈ L3, (G.neighborFinset y ∩ L4).card := by
      calc L3.card = ∑ _y ∈ L3, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ y ∈ L3, (G.neighborFinset y ∩ L4).card := by
            refine sum_le_sum fun y hy => ?_
            have hle1 := hL3_deg_le1 y (mem_union_left _ hy)
            have hsp := hL3_split y hy
            omega
    omega
  have hdiam4 : ∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length := by
    have hL4_ne : L4.Nonempty := card_pos.mp (by omega)
    obtain ⟨z, hz4⟩ := hL4_ne
    have hzB : z ∉ B3 := (mem_sdiff.mp hz4).2
    have hz0 : z ∉ L0 := fun h => hzB (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have hz1 : z ∉ L1 := fun h => hzB (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    have hz2 : z ∉ L2 := fun h => hzB (mem_union_left _ (mem_union_right _ h))
    have hz3 : z ∉ L3 := fun h => hzB (mem_union_right _ h)
    refine ⟨z, fun p => ?_⟩
    match p with
    | .nil => exact absurd hr0 hz0
    | .cons h1 .nil => exact absurd ((mem_neighborFinset G r z).2 h1) hz1
    | .cons h1 (.cons h2 .nil) =>
      rename_i a
      by_cases hzr : z = r
      · exact absurd (mem_singleton.2 hzr) hz0
      · have hmem : z ∈ L2 := mem_image.2 ⟨⟨a, z⟩,
          mem_sigma.2 ⟨(mem_neighborFinset G r a).2 h1,
            mem_erase.2 ⟨hzr, (mem_neighborFinset G a z).2 h2⟩⟩, rfl⟩
        exact absurd hmem hz2
    | .cons h1 (.cons h2 (.cons h3 .nil)) =>
      rename_i a u
      by_cases hur : u = r
      · rw [hur] at h3
        exact absurd ((mem_neighborFinset G r z).2 h3) hz1
      · by_cases hza : z = a
        · rw [← hza] at h1
          exact absurd ((mem_neighborFinset G r z).2 h1) hz1
        · have hmem : z ∈ L3 := mem_image.2 ⟨⟨⟨a, u⟩, z⟩,
            mem_sigma.2 ⟨mem_sigma.2 ⟨(mem_neighborFinset G r a).2 h1,
                mem_erase.2 ⟨hur, (mem_neighborFinset G a u).2 h2⟩⟩,
              mem_erase.2 ⟨hza, (mem_neighborFinset G u z).2 h3⟩⟩, rfl⟩
          exact absurd hmem hz3
    | .cons _ (.cons _ (.cons _ (.cons _ q))) =>
      simp only [Walk.length_cons]
      omega
  refine ⟨by omega, by omega, hdiam4, ?_⟩
  intro no7
  have hL3_indep : ∀ y ∈ L3, (G.neighborFinset y ∩ L3).card = 0 := by
    intro y1 hy1
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y2 hy2
    obtain ⟨h12_adj, hy2_L3⟩ := mem_inter.mp hy2
    have e12 : G.Adj y1 y2 := (mem_neighborFinset G y1 y2).1 h12_adj
    obtain ⟨⟨⟨b1, u1⟩, y1'⟩, hm1, rfl⟩ := mem_image.mp hy1
    obtain ⟨⟨⟨b2, u2⟩, y2'⟩, hm2, rfl⟩ := mem_image.mp hy2_L3
    have hu1_L2 : u1 ∈ L2 := mem_image.mpr ⟨⟨b1, u1⟩, (mem_sigma.mp hm1).1, rfl⟩
    have hu2_L2 : u2 ∈ L2 := mem_image.mpr ⟨⟨b2, u2⟩, (mem_sigma.mp hm2).1, rfl⟩
    simp only [P3, P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm1 hm2
    have hb1 : b1 ∈ L1 := (mem_neighborFinset G r b1).2 hm1.1.1
    have hb2 : b2 ∈ L1 := (mem_neighborFinset G r b2).2 hm2.1.1
    by_cases hu : u1 = u2
    · subst hu
      exact htri u1 y1' y2' hm1.2.2 e12 hm2.2.2.symm
    · by_cases hb : b1 = b2
      · subst hb
        have hnd : [u1, y1', y2', u2, b1].Nodup := by
          simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h23 hu1_L2 hy1, ne_of_disj h23 hu1_L2 hy2_L3,
              hu, (ne_of_disj h12 hb1 hu1_L2).symm⟩,
            ⟨G.ne_of_adj e12, (ne_of_disj h23 hu2_L2 hy1).symm,
              (ne_of_disj h13 hb1 hy1).symm⟩,
            ⟨(ne_of_disj h23 hu2_L2 hy2_L3).symm, (ne_of_disj h13 hb1 hy2_L3).symm⟩,
            (ne_of_disj h12 hb1 hu2_L2).symm⟩
        exact no5 (cycle5 hnd hm1.1.2.2 hm1.2.2 e12 hm2.2.2.symm hm2.1.2.2.symm)
      · have hnd : [b1, u1, y1', y2', u2, b2, r].Nodup := by
          simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h12 hb1 hu1_L2, ne_of_disj h13 hb1 hy1,
              ne_of_disj h13 hb1 hy2_L3, ne_of_disj h12 hb1 hu2_L2,
              hb, (ne_of_disj h01 hr0 hb1).symm⟩,
            ⟨ne_of_disj h23 hu1_L2 hy1, ne_of_disj h23 hu1_L2 hy2_L3,
              hu, (ne_of_disj h12 hb2 hu1_L2).symm, (ne_of_disj h02 hr0 hu1_L2).symm⟩,
            ⟨G.ne_of_adj e12, (ne_of_disj h23 hu2_L2 hy1).symm,
              (ne_of_disj h13 hb2 hy1).symm, (ne_of_disj h03 hr0 hy1).symm⟩,
            ⟨(ne_of_disj h23 hu2_L2 hy2_L3).symm, (ne_of_disj h13 hb2 hy2_L3).symm,
              (ne_of_disj h03 hr0 hy2_L3).symm⟩,
            ⟨(ne_of_disj h12 hb2 hu2_L2).symm, (ne_of_disj h02 hr0 hu2_L2).symm⟩,
            (ne_of_disj h01 hr0 hb2).symm⟩
        exact no7 (cycle7 hnd hm1.1.1 hm1.1.2.2 hm1.2.2 e12
          hm2.2.2.symm hm2.1.2.2.symm hm2.1.1.symm)
  have hL4_ge2 : 2 * L3.card ≤ L4.card := by
    have hsum : 2 * L3.card ≤ ∑ y ∈ L3, (G.neighborFinset y ∩ L4).card := by
      calc 2 * L3.card = L3.card * 2 := by omega
        _ = ∑ _y ∈ L3, 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ L3, (G.neighborFinset y ∩ L4).card := by
            refine sum_le_sum fun y hy => ?_
            have hz0 := hL3_indep y hy
            have hsp := hL3_split y hy
            omega
    omega
  exact ⟨by omega, by omega⟩
theorem noncubic_girth6_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hind : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (r : V) (hr : 4 ≤ G.degree r) :
    5 * G.degree r + 6 ≤ Fintype.card V ∧
    16 * G.degree r + 12 ≤ 3 * Fintype.card V ∧
    26 ≤ Fintype.card V ∧
    (∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length) := by
  have ne_of_disj : ∀ {A B : Finset V} {x y : V}, Disjoint A B → x ∈ A → y ∈ B → x ≠ y :=
    fun h hx hy he => Finset.disjoint_left.mp h hx (he ▸ hy)
  let d : ℕ := G.degree r
  let L0 : Finset V := {r}
  let L1 : Finset V := G.neighborFinset r
  have hr0 : r ∈ L0 := mem_singleton_self r
  have hL1_card : L1.card = d := G.card_neighborFinset_eq_degree r
  have hL1_deg : ∀ b ∈ L1, G.degree b = 3 := by
    intro b hb
    rcases hind ((mem_neighborFinset G r b).1 hb) with h3 | h3
    · omega
    · exact h3
  have h01 : Disjoint L0 L1 := by
    rw [disjoint_singleton_left, mem_neighborFinset]
    exact G.loopless.irrefl r
  let P2 : Finset (Σ _a : V, V) := L1.sigma fun a => (G.neighborFinset a).erase r
  let f2 : (Σ _a : V, V) → V := fun p => p.2
  have hinj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨a1, u1⟩ h1 ⟨a2, u2⟩ h2 heq
    change u1 = u2 at heq
    subst heq
    simp only [P2, L1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    rcases no4_quad no4 h1.1 h1.2.2 h2.2.2.symm h2.1.symm with hru | ha
    · exact absurd hru.symm h1.2.1
    · subst ha; rfl
  let L2 : Finset V := P2.image f2
  have hL1_ch_card : ∀ b ∈ L1, ((G.neighborFinset b).erase r).card = 2 := by
    intro b hb
    have hrb : G.Adj r b := (mem_neighborFinset G r b).1 hb
    rw [card_erase_of_mem ((mem_neighborFinset G b r).2 hrb.symm),
      card_neighborFinset_eq_degree, hL1_deg b hb]
  have hP2_card : P2.card = 2 * d := by
    rw [card_sigma, sum_congr rfl hL1_ch_card, sum_const, smul_eq_mul, hL1_card, mul_comm]
  have hL2_card : L2.card = 2 * d := by rw [card_image_of_injOn hinj2, hP2_card]
  have h02 : Disjoint L0 L2 := by
    rw [disjoint_singleton_left]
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
    exact htri r a u hm.1 hm.2.2 ((mem_neighborFinset G r u).1 hy1).symm
  have hL2_indep : ∀ u1 ∈ L2, ∀ u2 ∈ L2, ¬ G.Adj u1 u2 := by
    intro u1 hu1 u2 hu2 hadj
    obtain ⟨⟨b1, u1'⟩, hm1, rfl⟩ := mem_image.mp hu1
    obtain ⟨⟨b2, u2'⟩, hm2, rfl⟩ := mem_image.mp hu2
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm1 hm2
    have hb1 : b1 ∈ L1 := (mem_neighborFinset G r b1).2 hm1.1
    have hb2 : b2 ∈ L1 := (mem_neighborFinset G r b2).2 hm2.1
    by_cases hb : b1 = b2
    · subst hb
      exact htri b1 u1' u2' hm1.2.2 hadj hm2.2.2.symm
    · have hnd : [b1, u1', u2', b2, r].Nodup := by
        simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨ne_of_disj h12 hb1 hu1, ne_of_disj h12 hb1 hu2, hb, (ne_of_disj h01 hr0 hb1).symm⟩,
          ⟨G.ne_of_adj hadj, (ne_of_disj h12 hb2 hu1).symm, (ne_of_disj h02 hr0 hu1).symm⟩,
          ⟨(ne_of_disj h12 hb2 hu2).symm, (ne_of_disj h02 hr0 hu2).symm⟩,
          (ne_of_disj h01 hr0 hb2).symm⟩
      exact no5 (cycle5 hnd hm1.1 hm1.2.2 hadj hm2.2.2.symm hm2.1.symm)
  have hL2_parent : ∀ u ∈ L2, ∃ b ∈ L1, G.Adj b u ∧ ∀ b' ∈ L1, G.Adj b' u → b' = b := by
    intro u hu
    obtain ⟨⟨b, u'⟩, hm, rfl⟩ := mem_image.mp hu
    have hmem : (⟨b, u'⟩ : Σ _a : V, V) ∈ P2 := hm
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    refine ⟨b, (mem_neighborFinset G r b).2 hm.1, hm.2.2, ?_⟩
    intro b' hb' hbu'
    have hmem' : (⟨b', u'⟩ : Σ _a : V, V) ∈ P2 :=
      mem_sigma.mpr ⟨hb', mem_erase.mpr ⟨hm.2.1, (mem_neighborFinset G b' u').2 hbu'⟩⟩
    exact congrArg Sigma.fst (hinj2 hmem' hmem rfl)
  let B2 : Finset V := L0 ∪ L1 ∪ L2
  let L3 : Finset V := (Finset.univ \ B2).filter fun v => (G.neighborFinset v ∩ L2).Nonempty
  let B3 : Finset V := B2 ∪ L3
  let L4 : Finset V := Finset.univ \ B3
  have h03 : Disjoint L0 L3 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx3
    exact (mem_sdiff.mp (mem_filter.mp hx3).1).2 (mem_union_left _ (mem_union_left _ hx0))
  have h13 : Disjoint L1 L3 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    exact (mem_sdiff.mp (mem_filter.mp hx3).1).2 (mem_union_left _ (mem_union_right _ hx1))
  have h23 : Disjoint L2 L3 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    exact (mem_sdiff.mp (mem_filter.mp hx3).1).2 (mem_union_right _ hx2)
  have h34 : Disjoint L3 L4 := by
    rw [Finset.disjoint_left]
    intro x hx3 hx4
    exact (mem_sdiff.mp hx4).2 (mem_union_right _ hx3)
  have hB2_card : B2.card = 1 + 3 * d := by
    have c01 : (L0 ∪ L1).card = 1 + d := by
      rw [card_union_of_disjoint h01, card_singleton, hL1_card]
    rw [show B2 = L0 ∪ L1 ∪ L2 from rfl,
      card_union_of_disjoint (disjoint_union_left.mpr ⟨h02, h12⟩), c01, hL2_card]
    omega
  have hB3_card : B3.card = 1 + 3 * d + L3.card := by
    have hB23 : Disjoint B2 L3 :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩
    rw [show B3 = B2 ∪ L3 from rfl, card_union_of_disjoint hB23, hB2_card]
  have hcard_total : Fintype.card V = 1 + 3 * d + L3.card + L4.card := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ B3)
    rw [hB3_card, card_univ] at h1
    change L4.card + (1 + 3 * d + L3.card) = Fintype.card V at h1
    omega
  have hL2_deg_L3 : ∀ u ∈ L2, 2 ≤ (G.neighborFinset u ∩ L3).card := by
    intro u hu
    obtain ⟨b, hb1, hbu, huniq⟩ := hL2_parent u hu
    have heq : G.neighborFinset u ∩ L3 = (G.neighborFinset u).erase b := by
      ext v
      simp only [mem_inter, mem_neighborFinset, mem_erase, L3, mem_filter, mem_sdiff, mem_univ,
        true_and]
      constructor
      · rintro ⟨huv, ⟨hvB, _⟩⟩
        exact ⟨fun h => hvB (h ▸ mem_union_left _ (mem_union_right _ hb1)), huv⟩
      · rintro ⟨hvb, huv⟩
        refine ⟨huv, ?_, ⟨u, mem_inter.mpr ⟨(mem_neighborFinset G v u).2 huv.symm, hu⟩⟩⟩
        intro hvB
        simp only [B2, mem_union] at hvB
        rcases hvB with (hv0 | hv1) | hv2
        · have hvr : v = r := mem_singleton.mp hv0
          rw [hvr] at huv
          exact htri r b u ((mem_neighborFinset G r b).1 hb1) hbu huv
        · exact hvb (huniq v hv1 huv.symm)
        · exact hL2_indep u hu v hv2 huv
    rw [heq, card_erase_of_mem ((mem_neighborFinset G u b).2 hbu.symm), card_neighborFinset_eq_degree]
    have := hmin u
    omega
  have he23 : 4 * d ≤ ∑ v ∈ L3, (G.neighborFinset v ∩ L2).card := by
    rw [double_count_adj G L3 L2]
    calc 4 * d = L2.card * 2 := by rw [hL2_card]; omega
      _ = ∑ _u ∈ L2, 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ L2, (G.neighborFinset u ∩ L3).card := sum_le_sum hL2_deg_L3
  have hL3_diff_branch : ∀ v ∈ L3, ∀ u1 ∈ G.neighborFinset v ∩ L2, ∀ u2 ∈ G.neighborFinset v ∩ L2,
      u1 ≠ u2 → ∀ b1 ∈ L1, G.Adj b1 u1 → ∀ b2 ∈ L1, G.Adj b2 u2 → b1 ≠ b2 := by
    intro v hv u1 hu1 u2 hu2 hu12 b1 hb1 e1 b2 hb2 e2 hb_eq
    subst hb_eq
    have ev1 : G.Adj v u1 := (mem_neighborFinset G v u1).1 (mem_inter.mp hu1).1
    have ev2 : G.Adj v u2 := (mem_neighborFinset G v u2).1 (mem_inter.mp hu2).1
    rcases no4_quad no4 e1 ev1.symm ev2 e2.symm with hbv | huu
    · exact ne_of_disj h13 hb1 hv hbv
    · exact hu12 huu
  have hshared_L2_branch : ∀ {u b0 v1 v2 q1 q2 b1 b2 : V},
      u ∈ L2 → b0 ∈ L1 → G.Adj b0 u →
      v1 ∈ L3 → v2 ∈ L3 → v1 ≠ v2 →
      G.Adj u v1 → G.Adj u v2 →
      q1 ∈ L2 → q1 ≠ u → G.Adj v1 q1 → b1 ∈ L1 → G.Adj b1 q1 →
      q2 ∈ L2 → q2 ≠ u → G.Adj v2 q2 → b2 ∈ L1 → G.Adj b2 q2 →
      b1 = b2 := by
    intro u b0 v1 v2 q1 q2 b1 b2 hu hb0 eb0 hv1 hv2 hv12 euv1 euv2
      hq1 hq1u ev1q1 hb1 eb1 hq2 hq2u ev2q2 hb2 eb2
    by_contra hb12
    have hb10 : b1 ≠ b0 := hL3_diff_branch v1 hv1 q1
      (mem_inter.mpr ⟨(mem_neighborFinset G v1 q1).2 ev1q1, hq1⟩)
      u (mem_inter.mpr ⟨(mem_neighborFinset G v1 u).2 euv1.symm, hu⟩)
      hq1u b1 hb1 eb1 b0 hb0 eb0
    have hb20 : b2 ≠ b0 := hL3_diff_branch v2 hv2 q2
      (mem_inter.mpr ⟨(mem_neighborFinset G v2 q2).2 ev2q2, hq2⟩)
      u (mem_inter.mpr ⟨(mem_neighborFinset G v2 u).2 euv2.symm, hu⟩)
      hq2u b2 hb2 eb2 b0 hb0 eb0
    have hq12 : q1 ≠ q2 := by
      intro he
      subst he
      obtain ⟨b', _, _, huniq⟩ := hL2_parent q1 hq1
      exact hb12 ((huniq b1 hb1 eb1).trans (huniq b2 hb2 eb2).symm)
    have hnd : [b1, q1, v1, u, v2, q2, b2, r].Nodup := by
      simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨ne_of_disj h12 hb1 hq1, ne_of_disj h13 hb1 hv1, ne_of_disj h12 hb1 hu,
          ne_of_disj h13 hb1 hv2, ne_of_disj h12 hb1 hq2, hb12, (ne_of_disj h01 hr0 hb1).symm⟩,
        ⟨ne_of_disj h23 hq1 hv1, hq1u, ne_of_disj h23 hq1 hv2, hq12,
          (ne_of_disj h12 hb2 hq1).symm, (ne_of_disj h02 hr0 hq1).symm⟩,
        ⟨(ne_of_disj h23 hu hv1).symm, hv12, (ne_of_disj h23 hq2 hv1).symm,
          (ne_of_disj h13 hb2 hv1).symm, (ne_of_disj h03 hr0 hv1).symm⟩,
        ⟨ne_of_disj h23 hu hv2, hq2u.symm, (ne_of_disj h12 hb2 hu).symm,
          (ne_of_disj h02 hr0 hu).symm⟩,
        ⟨(ne_of_disj h23 hq2 hv2).symm, (ne_of_disj h13 hb2 hv2).symm,
          (ne_of_disj h03 hr0 hv2).symm⟩,
        ⟨(ne_of_disj h12 hb2 hq2).symm, (ne_of_disj h02 hr0 hq2).symm⟩,
        (ne_of_disj h01 hr0 hb2).symm⟩
    exact no8 (cycle8 hnd ((mem_neighborFinset G r b1).1 hb1) eb1 ev1q1.symm euv1.symm
      euv2 ev2q2 eb2.symm ((mem_neighborFinset G r b2).1 hb2).symm)
  let H : Finset V := L3.filter fun v => 2 ≤ (G.neighborFinset v ∩ L2).card
  let L_leaf : Finset V := L3.filter fun v => (G.neighborFinset v ∩ L2).card = 1
  have hHL_disj : Disjoint H L_leaf := by
    rw [Finset.disjoint_left]
    intro v hvH hvL
    have h1 := (mem_filter.mp hvH).2
    have h2 := (mem_filter.mp hvL).2
    omega
  have hHL_union : H ∪ L_leaf = L3 := by
    ext v
    simp only [H, L_leaf, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hpos : 0 < (G.neighborFinset v ∩ L2).card :=
        card_pos.mpr (mem_filter.mp hv).2
      by_cases h2 : 2 ≤ (G.neighborFinset v ∩ L2).card
      · exact Or.inl ⟨hv, h2⟩
      · exact Or.inr ⟨hv, by omega⟩
  have hL3_card_split : L3.card = H.card + L_leaf.card := by
    rw [← hHL_union, card_union_of_disjoint hHL_disj]
  have hsum_d2_split : ∑ v ∈ L3, (G.neighborFinset v ∩ L2).card =
      (∑ v ∈ H, (G.neighborFinset v ∩ L2).card) + L_leaf.card := by
    rw [← hHL_union, sum_union hHL_disj]
    have hleaf_sum : ∑ v ∈ L_leaf, (G.neighborFinset v ∩ L2).card = L_leaf.card := by
      have h1 : ∀ v ∈ L_leaf, (G.neighborFinset v ∩ L2).card = 1 :=
        fun v hv => (mem_filter.mp hv).2
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
    rw [hleaf_sum]
  let T : Finset V := L2.filter fun u => 2 ≤ (G.neighborFinset u ∩ H).card
  have hT_struct : ∀ u ∈ T, ∃ v1 v2 q1 q2 b1 : V,
      v1 ≠ v2 ∧ q1 ≠ q2 ∧ b1 ∈ L1 ∧
      G.neighborFinset u ∩ H = {v1, v2} ∧
      G.neighborFinset v1 ∩ L2 = {u, q1} ∧
      G.neighborFinset v2 ∩ L2 = {u, q2} ∧
      (G.neighborFinset b1).erase r = {q1, q2} ∧
      G.neighborFinset q1 ∩ H = {v1} ∧
      G.neighborFinset q2 ∩ H = {v2} ∧
      q1 ∈ L2 ∧ q2 ∈ L2 ∧ q1 ≠ u ∧ q2 ≠ u := by
    intro u huT
    have hu2 : u ∈ L2 := (mem_filter.mp huT).1
    have hge2 : 2 ≤ (G.neighborFinset u ∩ H).card := (mem_filter.mp huT).2
    obtain ⟨b0, hb0, eb0, huniq_u⟩ := hL2_parent u hu2
    obtain ⟨v1, hv1_m, v2, hv2_m, hv12⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ H).card)
    have ev1u : G.Adj u v1 := (mem_neighborFinset G u v1).1 (mem_inter.mp hv1_m).1
    have ev2u : G.Adj u v2 := (mem_neighborFinset G u v2).1 (mem_inter.mp hv2_m).1
    have hv1H : v1 ∈ H := (mem_inter.mp hv1_m).2
    have hv2H : v2 ∈ H := (mem_inter.mp hv2_m).2
    have hv1_3 : v1 ∈ L3 := (mem_filter.mp hv1H).1
    have hv2_3 : v2 ∈ L3 := (mem_filter.mp hv2H).1
    have hq1_ex : ((G.neighborFinset v1 ∩ L2).erase u).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G v1 u).2 ev1u.symm, hu2⟩)]
      have := (mem_filter.mp hv1H).2
      omega
    obtain ⟨q1, hq1_e⟩ := hq1_ex
    have hq1u : q1 ≠ u := (mem_erase.mp hq1_e).1
    have ev1q1 : G.Adj v1 q1 := (mem_neighborFinset G v1 q1).1 (mem_inter.mp (mem_erase.mp hq1_e).2).1
    have hq1_L2 : q1 ∈ L2 := (mem_inter.mp (mem_erase.mp hq1_e).2).2
    obtain ⟨b1, hb1, eb1, huniq_q1⟩ := hL2_parent q1 hq1_L2
    have hb10 : b1 ≠ b0 := hL3_diff_branch v1 hv1_3 q1 (mem_erase.mp hq1_e).2 u
      (mem_inter.mpr ⟨(mem_neighborFinset G v1 u).2 ev1u.symm, hu2⟩) hq1u b1 hb1 eb1 b0 hb0 eb0
    have hall_in_b1 : ∀ v ∈ G.neighborFinset u ∩ H, ∀ q ∈ (G.neighborFinset v ∩ L2).erase u,
        q ∈ (G.neighborFinset b1).erase r := by
      intro v hv q hq
      have hvu : G.Adj u v := (mem_neighborFinset G u v).1 (mem_inter.mp hv).1
      have hvH : v ∈ H := (mem_inter.mp hv).2
      have hv3 : v ∈ L3 := (mem_filter.mp hvH).1
      have hqu : q ≠ u := (mem_erase.mp hq).1
      have evq : G.Adj v q := (mem_neighborFinset G v q).1 (mem_inter.mp (mem_erase.mp hq).2).1
      have hq2 : q ∈ L2 := (mem_inter.mp (mem_erase.mp hq).2).2
      obtain ⟨b, hb, eb, _⟩ := hL2_parent q hq2
      have hb_eq : b = b1 := by
        by_cases hvv1 : v = v1
        · subst hvv1
          have hq2_ex : ((G.neighborFinset v2 ∩ L2).erase u).Nonempty := by
            rw [← card_pos, card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G v2 u).2 ev2u.symm, hu2⟩)]
            have := (mem_filter.mp hv2H).2
            omega
          obtain ⟨q2', hq2'_e⟩ := hq2_ex
          have hq2'u : q2' ≠ u := (mem_erase.mp hq2'_e).1
          have ev2q2' : G.Adj v2 q2' := (mem_neighborFinset G v2 q2').1 (mem_inter.mp (mem_erase.mp hq2'_e).2).1
          have hq2'_L2 : q2' ∈ L2 := (mem_inter.mp (mem_erase.mp hq2'_e).2).2
          obtain ⟨b2', hb2', eb2', _⟩ := hL2_parent q2' hq2'_L2
          have hbb2 := hshared_L2_branch hu2 hb0 eb0 hv1_3 hv2_3 hv12 ev1u ev2u
            hq2 hqu evq hb eb hq2'_L2 hq2'u ev2q2' hb2' eb2'
          have hb1b2 := hshared_L2_branch hu2 hb0 eb0 hv1_3 hv2_3 hv12 ev1u ev2u
            hq1_L2 hq1u ev1q1 hb1 eb1 hq2'_L2 hq2'u ev2q2' hb2' eb2'
          exact hbb2.trans hb1b2.symm
        · exact hshared_L2_branch hu2 hb0 eb0 hv3 hv1_3 hvv1 hvu ev1u
            hq2 hqu evq hb eb hq1_L2 hq1u ev1q1 hb1 eb1
      subst hb_eq
      exact mem_erase.mpr ⟨(ne_of_disj h02 hr0 hq2).symm, (mem_neighborFinset G b q).2 eb⟩
    have hcard_other : ∀ v ∈ G.neighborFinset u ∩ H,
        ((G.neighborFinset v ∩ L2).erase u).card = 1 := by
      intro v hv
      have hvu : G.Adj u v := (mem_neighborFinset G u v).1 (mem_inter.mp hv).1
      have hvH : v ∈ H := (mem_inter.mp hv).2
      have hv3 : v ∈ L3 := (mem_filter.mp hvH).1
      have hge1 : 1 ≤ ((G.neighborFinset v ∩ L2).erase u).card := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G v u).2 hvu.symm, hu2⟩)]
        have := (mem_filter.mp hvH).2
        omega
      have hle1 : ((G.neighborFinset v ∩ L2).erase u).card ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        by_contra hab
        have ea : G.Adj b1 a := (mem_neighborFinset G b1 a).1 (mem_erase.mp (hall_in_b1 v hv a ha)).2
        have eb : G.Adj b1 b := (mem_neighborFinset G b1 b).1 (mem_erase.mp (hall_in_b1 v hv b hb)).2
        exact hL3_diff_branch v hv3 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab b1 hb1 ea b1 hb1 eb rfl
      omega
    obtain ⟨q2, hq2_eq⟩ := card_eq_one.mp (hcard_other v2 hv2_m)
    have hq2_e : q2 ∈ (G.neighborFinset v2 ∩ L2).erase u := by rw [hq2_eq]; exact mem_singleton_self q2
    have hq2u : q2 ≠ u := (mem_erase.mp hq2_e).1
    have ev2q2 : G.Adj v2 q2 := (mem_neighborFinset G v2 q2).1 (mem_inter.mp (mem_erase.mp hq2_e).2).1
    have hq2_L2 : q2 ∈ L2 := (mem_inter.mp (mem_erase.mp hq2_e).2).2
    have hq2_b1 : q2 ∈ (G.neighborFinset b1).erase r := hall_in_b1 v2 hv2_m q2 hq2_e
    have eb1q2 : G.Adj b1 q2 := (mem_neighborFinset G b1 q2).1 (mem_erase.mp hq2_b1).2
    have hq1_b1 : q1 ∈ (G.neighborFinset b1).erase r := hall_in_b1 v1 hv1_m q1 hq1_e
    have hq12 : q1 ≠ q2 := by
      intro he
      subst he
      rcases no4_quad no4 ev1u ev1q1 ev2q2.symm ev2u.symm with huq | hvv
      · exact hq1u huq.symm
      · exact hv12 hvv
    have hb1_set : (G.neighborFinset b1).erase r = {q1, q2} := by
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hq1_b1
        · exact hq2_b1
      · rw [hL1_ch_card b1 hb1, card_insert_of_notMem (by simp [hq12]), card_singleton]
    have hv1_L2 : G.neighborFinset v1 ∩ L2 = {u, q1} := by
      have he1 : (G.neighborFinset v1 ∩ L2).erase u = {q1} := by
        obtain ⟨x, hx⟩ := card_eq_one.mp (hcard_other v1 hv1_m)
        have hxq : q1 = x := mem_singleton.mp (hx ▸ hq1_e)
        rw [hx, hxq]
      have hu_in : u ∈ G.neighborFinset v1 ∩ L2 :=
        mem_inter.mpr ⟨(mem_neighborFinset G v1 u).2 ev1u.symm, hu2⟩
      rw [← insert_erase hu_in, he1]
    have hv2_L2 : G.neighborFinset v2 ∩ L2 = {u, q2} := by
      have hu_in : u ∈ G.neighborFinset v2 ∩ L2 :=
        mem_inter.mpr ⟨(mem_neighborFinset G v2 u).2 ev2u.symm, hu2⟩
      rw [← insert_erase hu_in, hq2_eq]
    have huH_eq : G.neighborFinset u ∩ H = {v1, v2} := by
      ext v
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hv
        obtain ⟨q, hq_eq⟩ := card_eq_one.mp (hcard_other v hv)
        have hq_e : q ∈ (G.neighborFinset v ∩ L2).erase u := by rw [hq_eq]; exact mem_singleton_self q
        have hq_in : q ∈ ({q1, q2} : Finset V) := by rw [← hb1_set]; exact hall_in_b1 v hv q hq_e
        have evu : G.Adj u v := (mem_neighborFinset G u v).1 (mem_inter.mp hv).1
        have evq : G.Adj v q := (mem_neighborFinset G v q).1 (mem_inter.mp (mem_erase.mp hq_e).2).1
        simp only [mem_insert, mem_singleton] at hq_in
        rcases hq_in with rfl | rfl
        · left
          rcases no4_quad no4 evu evq ev1q1.symm ev1u.symm with huq | hvv
          · exact absurd huq.symm hq1u
          · exact hvv
        · right
          rcases no4_quad no4 evu evq ev2q2.symm ev2u.symm with huq | hvv
          · exact absurd huq.symm hq2u
          · exact hvv
      · rintro (rfl | rfl)
        · exact hv1_m
        · exact hv2_m
    have hq_uniq : ∀ {qa qb va vb : V},
        qa ∈ L2 → qb ∈ L2 → qa ≠ qb → qa ≠ u → qb ≠ u →
        G.Adj b1 qa → G.Adj b1 qb →
        va ∈ H → vb ∈ H → va ≠ vb →
        G.Adj u va → G.Adj u vb → G.Adj va qa → G.Adj vb qb →
        G.neighborFinset qa ∩ H = {va} := by
      intro qa qb va vb hqa2 hqb2 hqab hqau hqbu eb1a eb1b hvaH hvbH hvab euva euvb evaq evbq
      have hva3 : va ∈ L3 := (mem_filter.mp hvaH).1
      have hvb3 : vb ∈ L3 := (mem_filter.mp hvbH).1
      ext w
      simp only [mem_singleton]
      constructor
      · intro hw
        by_contra hwv
        have eqa_w : G.Adj qa w := (mem_neighborFinset G qa w).1 (mem_inter.mp hw).1
        have hwH : w ∈ H := (mem_inter.mp hw).2
        have hw3 : w ∈ L3 := (mem_filter.mp hwH).1
        have hw_ex : ((G.neighborFinset w ∩ L2).erase qa).Nonempty := by
          rw [← card_pos, card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G w qa).2 eqa_w.symm, hqa2⟩)]
          have := (mem_filter.mp hwH).2
          omega
        obtain ⟨w2, hw2_e⟩ := hw_ex
        have hw2qa : w2 ≠ qa := (mem_erase.mp hw2_e).1
        have eww2 : G.Adj w w2 := (mem_neighborFinset G w w2).1 (mem_inter.mp (mem_erase.mp hw2_e).2).1
        have hw2_L2 : w2 ∈ L2 := (mem_inter.mp (mem_erase.mp hw2_e).2).2
        obtain ⟨bw, hbw, ebw, _⟩ := hL2_parent w2 hw2_L2
        have hbw_eq : bw = b0 := hshared_L2_branch hqa2 hb1 eb1a hw3 hva3 hwv eqa_w evaq.symm
          hw2_L2 hw2qa eww2 hbw ebw hu2 hqau.symm euva.symm hb0 eb0
        subst hbw_eq
        have hw2u : w2 ≠ u := by
          intro he
          subst he
          rcases no4_quad no4 eww2.symm eqa_w.symm evaq.symm euva.symm with huq | hww
          · exact hqau huq.symm
          · exact hwv hww
        have hwb : w ≠ vb := by
          intro he
          rw [he] at eqa_w
          exact hL3_diff_branch vb hvb3 qa
            (mem_inter.mpr ⟨(mem_neighborFinset G vb qa).2 eqa_w.symm, hqa2⟩)
            qb (mem_inter.mpr ⟨(mem_neighborFinset G vb qb).2 evbq, hqb2⟩)
            hqab b1 hb1 eb1a b1 hb1 eb1b rfl
        have hw2qb : w2 ≠ qb := by
          intro he
          rw [he] at ebw
          obtain ⟨b', _, _, huniq⟩ := hL2_parent qb hqb2
          exact hb10 ((huniq b1 hb1 eb1b).trans (huniq bw hbw ebw).symm)
        have hnd : [w2, w, qa, b1, qb, vb, u, bw].Nodup := by
          simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h23 hw2_L2 hw3, hw2qa, (ne_of_disj h12 hb1 hw2_L2).symm,
              hw2qb, ne_of_disj h23 hw2_L2 hvb3, hw2u, (ne_of_disj h12 hbw hw2_L2).symm⟩,
            ⟨(ne_of_disj h23 hqa2 hw3).symm, (ne_of_disj h13 hb1 hw3).symm,
              (ne_of_disj h23 hqb2 hw3).symm, hwb, (ne_of_disj h23 hu2 hw3).symm,
              (ne_of_disj h13 hbw hw3).symm⟩,
            ⟨(ne_of_disj h12 hb1 hqa2).symm, hqab, ne_of_disj h23 hqa2 hvb3, hqau,
              (ne_of_disj h12 hbw hqa2).symm⟩,
            ⟨ne_of_disj h12 hb1 hqb2, ne_of_disj h13 hb1 hvb3, ne_of_disj h12 hb1 hu2, hb10⟩,
            ⟨ne_of_disj h23 hqb2 hvb3, hqbu, (ne_of_disj h12 hbw hqb2).symm⟩,
            ⟨(ne_of_disj h23 hu2 hvb3).symm, (ne_of_disj h13 hbw hvb3).symm⟩,
            (ne_of_disj h12 hbw hu2).symm⟩
        exact no8 (cycle8 hnd ebw eww2.symm eqa_w.symm eb1a.symm eb1b evbq.symm euvb.symm eb0.symm)
      · intro h
        rw [h]
        exact mem_inter.mpr ⟨(mem_neighborFinset G qa va).2 evaq.symm, hvaH⟩
    have hq1_H := hq_uniq hq1_L2 hq2_L2 hq12 hq1u hq2u eb1 eb1q2 hv1H hv2H hv12 ev1u ev2u ev1q1 ev2q2
    have hq2_H := hq_uniq hq2_L2 hq1_L2 hq12.symm hq2u hq1u eb1q2 eb1 hv2H hv1H hv12.symm ev2u ev1u ev2q2 ev1q1
    exact ⟨v1, v2, q1, q2, b1, hv12, hq12, hb1, huH_eq, hv1_L2, hv2_L2, hb1_set, hq1_H, hq2_H,
      hq1_L2, hq2_L2, hq1u, hq2u⟩
  let H_twin : Finset V := H.filter fun v => (G.neighborFinset v ∩ T).Nonempty
  let H_rest : Finset V := H \ H_twin
  have hHtwin_sub : H_twin ⊆ H := filter_subset _ _
  have hT_deg_Htwin : ∀ u ∈ T, (G.neighborFinset u ∩ H_twin).card = 2 := by
    intro u hu
    obtain ⟨v1, v2, _, _, _, hv12, _, _, huH, _, _, _, _, _, _, _, _, _⟩ := hT_struct u hu
    have heq : G.neighborFinset u ∩ H_twin = {v1, v2} := by
      ext v
      simp only [H_twin, mem_inter, mem_filter]
      constructor
      · rintro ⟨huv, hvH, _⟩
        rw [← huH]
        exact mem_inter.mpr ⟨huv, hvH⟩
      · intro hv
        have hv' : v ∈ G.neighborFinset u ∩ H := by rw [huH]; exact hv
        obtain ⟨huv, hvH⟩ := mem_inter.mp hv'
        have euv : G.Adj u v := (mem_neighborFinset G u v).1 huv
        exact ⟨huv, hvH, ⟨u, mem_inter.mpr ⟨(mem_neighborFinset G v u).2 euv.symm, hu⟩⟩⟩
    rw [heq, card_insert_of_notMem (by simp [hv12]), card_singleton]
  have hHtwin_deg_T_and_d2 : ∀ v ∈ H_twin,
      (G.neighborFinset v ∩ T).card = 1 ∧ (G.neighborFinset v ∩ L2).card = 2 := by
    intro v hv
    have hvH : v ∈ H := (mem_filter.mp hv).1
    obtain ⟨u, hu⟩ := (mem_filter.mp hv).2
    have evu : G.Adj v u := (mem_neighborFinset G v u).1 (mem_inter.mp hu).1
    have huT : u ∈ T := (mem_inter.mp hu).2
    obtain ⟨v1, v2, q1, q2, _, _, _, _, huH, hv1_L2, hv2_L2, _, hq1H, hq2H, _, _, hq1u, hq2u⟩ :=
      hT_struct u huT
    have hv_in : v ∈ ({v1, v2} : Finset V) := by
      rw [← huH]
      exact mem_inter.mpr ⟨(mem_neighborFinset G u v).2 evu.symm, hvH⟩
    simp only [mem_insert, mem_singleton] at hv_in
    rcases hv_in with hv_eq | hv_eq
    · rw [hv_eq] at evu ⊢
      have hq1_notT : q1 ∉ T := by
        intro hqT
        have h2 := (mem_filter.mp hqT).2
        rw [hq1H, card_singleton] at h2
        omega
      have hT_eq : G.neighborFinset v1 ∩ T = {u} := by
        ext w
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hvw, hwT⟩
          have hwL2 : w ∈ G.neighborFinset v1 ∩ L2 := mem_inter.mpr ⟨hvw, (mem_filter.mp hwT).1⟩
          rw [hv1_L2] at hwL2
          simp only [mem_insert, mem_singleton] at hwL2
          rcases hwL2 with hw | hw
          · exact hw
          · exact absurd (hw ▸ hwT) hq1_notT
        · intro hw
          rw [hw]
          exact ⟨(mem_neighborFinset G v1 u).2 evu, huT⟩
      rw [hT_eq, card_singleton, hv1_L2, card_insert_of_notMem (by simp [hq1u.symm]), card_singleton]
      exact ⟨rfl, rfl⟩
    · rw [hv_eq] at evu ⊢
      have hq2_notT : q2 ∉ T := by
        intro hqT
        have h2 := (mem_filter.mp hqT).2
        rw [hq2H, card_singleton] at h2
        omega
      have hT_eq : G.neighborFinset v2 ∩ T = {u} := by
        ext w
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hvw, hwT⟩
          have hwL2 : w ∈ G.neighborFinset v2 ∩ L2 := mem_inter.mpr ⟨hvw, (mem_filter.mp hwT).1⟩
          rw [hv2_L2] at hwL2
          simp only [mem_insert, mem_singleton] at hwL2
          rcases hwL2 with hw | hw
          · exact hw
          · exact absurd (hw ▸ hwT) hq2_notT
        · intro hw
          rw [hw]
          exact ⟨(mem_neighborFinset G v2 u).2 evu, huT⟩
      rw [hT_eq, card_singleton, hv2_L2, card_insert_of_notMem (by simp [hq2u.symm]), card_singleton]
      exact ⟨rfl, rfl⟩
  have hHtwin_card : H_twin.card = 2 * T.card := by
    have h1 : H_twin.card = ∑ v ∈ H_twin, (G.neighborFinset v ∩ T).card := by
      rw [sum_congr rfl (fun v hv => (hHtwin_deg_T_and_d2 v hv).1),
        sum_const, smul_eq_mul, mul_one]
    rw [h1, double_count_adj G H_twin T, sum_congr rfl hT_deg_Htwin,
      sum_const, smul_eq_mul, mul_comm]
  let Q_other : Finset V := (L2 \ T).filter fun q => (G.neighborFinset q ∩ H_twin).Nonempty
  have hQ_disj_T : Disjoint Q_other T := by
    rw [Finset.disjoint_left]
    intro x hxQ hxT
    exact (mem_sdiff.mp (mem_filter.mp hxQ).1).2 hxT
  have hQ_deg : ∀ q ∈ Q_other,
      (G.neighborFinset q ∩ H).card = 1 ∧ (G.neighborFinset q ∩ H_twin).card = 1 := by
    intro q hq
    have hqL2 : q ∈ L2 := (mem_sdiff.mp (mem_filter.mp hq).1).1
    have hq_notT : q ∉ T := (mem_sdiff.mp (mem_filter.mp hq).1).2
    have hle1 : (G.neighborFinset q ∩ H).card ≤ 1 := by
      by_contra h
      exact hq_notT (mem_filter.mpr ⟨hqL2, by omega⟩)
    have hge1 : 1 ≤ (G.neighborFinset q ∩ H_twin).card :=
      card_pos.mpr (mem_filter.mp hq).2
    have hsub : (G.neighborFinset q ∩ H_twin).card ≤ (G.neighborFinset q ∩ H).card :=
      card_le_card (inter_subset_inter_left hHtwin_sub)
    omega
  have hQ_card : Q_other.card = 2 * T.card := by
    have hL : Q_other.card = ∑ q ∈ Q_other, (G.neighborFinset q ∩ H_twin).card := by
      rw [sum_congr rfl (fun q hq => (hQ_deg q hq).2),
        sum_const, smul_eq_mul, mul_one]
    have hR : ∑ v ∈ H_twin, (G.neighborFinset v ∩ Q_other).card = H_twin.card := by
      have hterm : ∀ v ∈ H_twin, (G.neighborFinset v ∩ Q_other).card = 1 := by
        intro v hv
        have heq : G.neighborFinset v ∩ Q_other = (G.neighborFinset v ∩ L2) \ (G.neighborFinset v ∩ T) := by
          ext q
          simp only [Q_other, mem_inter, mem_filter, mem_sdiff, mem_neighborFinset]
          constructor
          · rintro ⟨hvq, ⟨hqL2, hqT⟩, _⟩
            exact ⟨⟨hvq, hqL2⟩, fun h => hqT h.2⟩
          · rintro ⟨⟨hvq, hqL2⟩, hnot⟩
            have hqT : q ∉ T := fun h => hnot ⟨hvq, h⟩
            exact ⟨hvq, ⟨hqL2, hqT⟩, ⟨v, mem_inter.mpr ⟨(mem_neighborFinset G q v).2 hvq.symm, hv⟩⟩⟩
        rw [heq, card_sdiff_of_subset (inter_subset_inter_left (filter_subset _ _)),
          (hHtwin_deg_T_and_d2 v hv).2, (hHtwin_deg_T_and_d2 v hv).1]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_one]
    rw [hL, double_count_adj G Q_other H_twin, hR, hHtwin_card]
  let TQ : Finset V := T ∪ Q_other
  have hTQ_sub : TQ ⊆ L2 :=
    union_subset (filter_subset _ _) (Subset.trans (filter_subset _ _) sdiff_subset)
  have hTQ_card : TQ.card = 3 * T.card := by
    rw [card_union_of_disjoint hQ_disj_T.symm, hQ_card]
    omega
  have h3T_le : 3 * T.card ≤ 2 * d := by
    rw [← hTQ_card, ← hL2_card]
    exact card_le_card hTQ_sub
  let R : Finset V := L2 \ TQ
  have hR_card : R.card = 2 * d - 3 * T.card := by
    rw [card_sdiff_of_subset hTQ_sub, hL2_card, hTQ_card]
  have hHrest_in_R : ∀ v ∈ H_rest, G.neighborFinset v ∩ L2 ⊆ R := by
    intro v hv w hw
    have hvH : v ∈ H := (mem_sdiff.mp hv).1
    have hv_not_tw : v ∉ H_twin := (mem_sdiff.mp hv).2
    have hvw : G.Adj v w := (mem_neighborFinset G v w).1 (mem_inter.mp hw).1
    have hwL2 : w ∈ L2 := (mem_inter.mp hw).2
    refine mem_sdiff.mpr ⟨hwL2, ?_⟩
    intro hwTQ
    rcases mem_union.mp hwTQ with hwT | hwQ
    · exact hv_not_tw (mem_filter.mpr ⟨hvH, ⟨w, mem_inter.mpr ⟨(mem_neighborFinset G v w).2 hvw, hwT⟩⟩⟩)
    · obtain ⟨v', hv'⟩ := (mem_filter.mp hwQ).2
      have hv'H : v' ∈ H := hHtwin_sub (mem_inter.mp hv').2
      have hvw_in : v ∈ G.neighborFinset w ∩ H := mem_inter.mpr ⟨(mem_neighborFinset G w v).2 hvw.symm, hvH⟩
      have hv'w_in : v' ∈ G.neighborFinset w ∩ H := mem_inter.mpr ⟨(mem_inter.mp hv').1, hv'H⟩
      have hvv' : v = v' := card_le_one.mp (by rw [(hQ_deg w hwQ).1]) v hvw_in v' hv'w_in
      exact hv_not_tw (hvv' ▸ (mem_inter.mp hv').2)
  have hR_deg_Hrest : ∀ w ∈ R, (G.neighborFinset w ∩ H_rest).card ≤ 1 := by
    intro w hw
    have hwL2 : w ∈ L2 := (mem_sdiff.mp hw).1
    have hw_notT : w ∉ T := fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
    have hle1 : (G.neighborFinset w ∩ H).card ≤ 1 := by
      by_contra h
      exact hw_notT (mem_filter.mpr ⟨hwL2, by omega⟩)
    exact (card_le_card (inter_subset_inter_left sdiff_subset)).trans hle1
  have hsum_Hrest : ∑ v ∈ H_rest, (G.neighborFinset v ∩ L2).card ≤ 2 * d - 3 * T.card := by
    have heq : ∀ v ∈ H_rest, (G.neighborFinset v ∩ L2).card = (G.neighborFinset v ∩ R).card := by
      intro v hv
      congr 1
      ext w
      simp only [mem_inter]
      constructor
      · intro h
        exact ⟨h.1, hHrest_in_R v hv (mem_inter.mpr h)⟩
      · intro h
        exact ⟨h.1, (mem_sdiff.mp h.2).1⟩
    rw [sum_congr rfl heq, double_count_adj G H_rest R]
    calc ∑ w ∈ R, (G.neighborFinset w ∩ H_rest).card
        ≤ ∑ _w ∈ R, 1 := sum_le_sum hR_deg_Hrest
      _ = R.card := by rw [sum_const, smul_eq_mul, mul_one]
      _ = 2 * d - 3 * T.card := hR_card
  have hH_disj : Disjoint H_twin H_rest := disjoint_sdiff_self_right
  have hH_union : H_twin ∪ H_rest = H := union_sdiff_of_subset hHtwin_sub
  have hsum_Htwin : ∑ v ∈ H_twin, (G.neighborFinset v ∩ L2).card = 4 * T.card := by
    rw [sum_congr rfl (fun v hv => (hHtwin_deg_T_and_d2 v hv).2),
      sum_const, smul_eq_mul, hHtwin_card]
    omega
  have hsum_H : ∑ v ∈ H, (G.neighborFinset v ∩ L2).card =
      4 * T.card + ∑ v ∈ H_rest, (G.neighborFinset v ∩ L2).card := by
    rw [← hH_union, sum_union hH_disj, hsum_Htwin]
  have hleaf_ge : 4 * d ≤ 3 * L_leaf.card := by
    omega
  have hH_card_split : H.card = 2 * T.card + H_rest.card := by
    rw [← hH_union, card_union_of_disjoint hH_disj, hHtwin_card]
  have hL3_ge : 2 * d + 3 ≤ L3.card := by
    have hbound : 2 * T.card + (∑ v ∈ H_rest, (G.neighborFinset v ∩ L2).card) ≤
        H_rest.card + (2 * d - 3) := by
      by_cases h3 : 3 ≤ T.card + H_rest.card
      · omega
      ·
        have hHrest_le2 : H_rest.card ≤ 2 := by omega
        by_cases h0 : H_rest.card = 0
        · rw [card_eq_zero.mp h0, Finset.sum_empty, card_empty]
          omega
        · by_cases h1 : H_rest.card = 1
          · obtain ⟨v, hv_eq⟩ := card_eq_one.mp h1
            have hv3 : v ∈ L3 := (mem_filter.mp (mem_sdiff.mp (hv_eq ▸ mem_singleton_self v)).1).1
            have hd2_le_d : (G.neighborFinset v ∩ L2).card ≤ d := by
              rw [← hL1_card]
              have hL : (G.neighborFinset v ∩ L2).card =
                  ∑ u ∈ G.neighborFinset v ∩ L2, (G.neighborFinset u ∩ L1).card := by
                have h1' : ∀ u ∈ G.neighborFinset v ∩ L2, (G.neighborFinset u ∩ L1).card = 1 := by
                  intro u hu
                  obtain ⟨b, hb, eb, huniq⟩ := hL2_parent u (mem_inter.mp hu).2
                  have heq : G.neighborFinset u ∩ L1 = {b} := by
                    ext b'
                    simp only [mem_inter, mem_neighborFinset, mem_singleton]
                    constructor
                    · rintro ⟨e, hb'⟩; exact huniq b' hb' e.symm
                    · rintro rfl; exact ⟨eb.symm, hb⟩
                  rw [heq, card_singleton]
                rw [sum_congr rfl h1', sum_const, smul_eq_mul, mul_one]
              rw [hL, double_count_adj G (G.neighborFinset v ∩ L2) L1]
              calc ∑ b ∈ L1, (G.neighborFinset b ∩ (G.neighborFinset v ∩ L2)).card
                  ≤ ∑ _b ∈ L1, 1 := by
                      refine sum_le_sum fun b hb => ?_
                      rw [card_le_one]
                      intro u1 hu1 u2 hu2
                      by_contra hu12
                      exact hL3_diff_branch v hv3 u1 (mem_inter.mp hu1).2 u2 (mem_inter.mp hu2).2
                        hu12 b hb ((mem_neighborFinset G b u1).1 (mem_inter.mp hu1).1)
                        b hb ((mem_neighborFinset G b u2).1 (mem_inter.mp hu2).1) rfl
                _ = L1.card := by rw [sum_const, smul_eq_mul, mul_one]
            rw [hv_eq, Finset.sum_singleton, card_singleton]
            omega
          ·
            have h2 : H_rest.card = 2 := by omega
            have hT0 : T.card = 0 := by omega
            obtain ⟨v1, v2, hv12, hHr_eq⟩ := card_eq_two.mp h2
            have hv1_Hr : v1 ∈ H_rest := by rw [hHr_eq]; simp
            have hv2_Hr : v2 ∈ H_rest := by rw [hHr_eq]; simp
            have hv1_3 : v1 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hv1_Hr).1).1
            have hv2_3 : v2 ∈ L3 := (mem_filter.mp (mem_sdiff.mp hv2_Hr).1).1
            have hdisj_N2 : Disjoint (G.neighborFinset v1 ∩ L2) (G.neighborFinset v2 ∩ L2) := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              have hwR : w ∈ R := hHrest_in_R v1 hv1_Hr hw1
              have hv1w : v1 ∈ G.neighborFinset w ∩ H_rest :=
                mem_inter.mpr ⟨(mem_neighborFinset G w v1).2 ((mem_neighborFinset G v1 w).1 (mem_inter.mp hw1).1).symm, hv1_Hr⟩
              have hv2w : v2 ∈ G.neighborFinset w ∩ H_rest :=
                mem_inter.mpr ⟨(mem_neighborFinset G w v2).2 ((mem_neighborFinset G v2 w).1 (mem_inter.mp hw2).1).symm, hv2_Hr⟩
              exact hv12 (card_le_one.mp (hR_deg_Hrest w hwR) v1 hv1w v2 hv2w)
            let B1 : Finset V := L1.filter fun b => (G.neighborFinset b ∩ (G.neighborFinset v1 ∩ L2)).Nonempty
            let B2' : Finset V := L1.filter fun b => (G.neighborFinset b ∩ (G.neighborFinset v2 ∩ L2)).Nonempty
            have hB_card : ∀ (v : V), v ∈ L3 →
                (L1.filter fun b => (G.neighborFinset b ∩ (G.neighborFinset v ∩ L2)).Nonempty).card =
                  (G.neighborFinset v ∩ L2).card := by
              intro v hv3
              have hL : (G.neighborFinset v ∩ L2).card =
                  ∑ u ∈ G.neighborFinset v ∩ L2, (G.neighborFinset u ∩ L1).card := by
                have h1' : ∀ u ∈ G.neighborFinset v ∩ L2, (G.neighborFinset u ∩ L1).card = 1 := by
                  intro u hu
                  obtain ⟨b, hb, eb, huniq⟩ := hL2_parent u (mem_inter.mp hu).2
                  have heq : G.neighborFinset u ∩ L1 = {b} := by
                    ext b'
                    simp only [mem_inter, mem_neighborFinset, mem_singleton]
                    constructor
                    · rintro ⟨e, hb'⟩; exact huniq b' hb' e.symm
                    · rintro rfl; exact ⟨eb.symm, hb⟩
                  rw [heq, card_singleton]
                rw [sum_congr rfl h1', sum_const, smul_eq_mul, mul_one]
              rw [hL, double_count_adj G (G.neighborFinset v ∩ L2) L1, card_filter]
              refine sum_congr rfl fun b hb => ?_
              have hle1 : (G.neighborFinset b ∩ (G.neighborFinset v ∩ L2)).card ≤ 1 := by
                rw [card_le_one]
                intro u1 hu1 u2 hu2
                by_contra hu12
                exact hL3_diff_branch v hv3 u1 (mem_inter.mp hu1).2 u2 (mem_inter.mp hu2).2
                  hu12 b hb ((mem_neighborFinset G b u1).1 (mem_inter.mp hu1).1)
                  b hb ((mem_neighborFinset G b u2).1 (mem_inter.mp hu2).1) rfl
              by_cases hne : (G.neighborFinset b ∩ (G.neighborFinset v ∩ L2)).Nonempty
              · have hpos := card_pos.mpr hne
                rw [if_pos hne]
                omega
              · rw [if_neg hne, not_nonempty_iff_eq_empty.mp hne, card_empty]
            have hB_inter : (B1 ∩ B2').card ≤ 1 := by
              rw [card_le_one]
              intro b1 hb1_m b2 hb2_m
              by_contra hb12
              have hb1_L1 : b1 ∈ L1 := (mem_filter.mp (mem_inter.mp hb1_m).1).1
              have hb2_L1 : b2 ∈ L1 := (mem_filter.mp (mem_inter.mp hb2_m).1).1
              obtain ⟨p1, hp1⟩ := (mem_filter.mp (mem_inter.mp hb1_m).1).2
              obtain ⟨q1, hq1⟩ := (mem_filter.mp (mem_inter.mp hb1_m).2).2
              obtain ⟨p2, hp2⟩ := (mem_filter.mp (mem_inter.mp hb2_m).1).2
              obtain ⟨q2, hq2⟩ := (mem_filter.mp (mem_inter.mp hb2_m).2).2
              have hp1_v1 : p1 ∈ G.neighborFinset v1 ∩ L2 := (mem_inter.mp hp1).2
              have hp2_v1 : p2 ∈ G.neighborFinset v1 ∩ L2 := (mem_inter.mp hp2).2
              have hq1_v2 : q1 ∈ G.neighborFinset v2 ∩ L2 := (mem_inter.mp hq1).2
              have hq2_v2 : q2 ∈ G.neighborFinset v2 ∩ L2 := (mem_inter.mp hq2).2
              have hp1_L2 : p1 ∈ L2 := (mem_inter.mp hp1_v1).2
              have hp2_L2 : p2 ∈ L2 := (mem_inter.mp hp2_v1).2
              have hq1_L2 : q1 ∈ L2 := (mem_inter.mp hq1_v2).2
              have hq2_L2 : q2 ∈ L2 := (mem_inter.mp hq2_v2).2
              have eb1p1 : G.Adj b1 p1 := (mem_neighborFinset G b1 p1).1 (mem_inter.mp hp1).1
              have eb1q1 : G.Adj b1 q1 := (mem_neighborFinset G b1 q1).1 (mem_inter.mp hq1).1
              have eb2p2 : G.Adj b2 p2 := (mem_neighborFinset G b2 p2).1 (mem_inter.mp hp2).1
              have eb2q2 : G.Adj b2 q2 := (mem_neighborFinset G b2 q2).1 (mem_inter.mp hq2).1
              have ev1p1 : G.Adj v1 p1 := (mem_neighborFinset G v1 p1).1 (mem_inter.mp hp1_v1).1
              have ev1p2 : G.Adj v1 p2 := (mem_neighborFinset G v1 p2).1 (mem_inter.mp hp2_v1).1
              have ev2q1 : G.Adj v2 q1 := (mem_neighborFinset G v2 q1).1 (mem_inter.mp hq1_v2).1
              have ev2q2 : G.Adj v2 q2 := (mem_neighborFinset G v2 q2).1 (mem_inter.mp hq2_v2).1
              have hp1q1 : p1 ≠ q1 := ne_of_disj hdisj_N2 hp1_v1 hq1_v2
              have hp1q2 : p1 ≠ q2 := ne_of_disj hdisj_N2 hp1_v1 hq2_v2
              have hp2q1 : p2 ≠ q1 := ne_of_disj hdisj_N2 hp2_v1 hq1_v2
              have hp2q2 : p2 ≠ q2 := ne_of_disj hdisj_N2 hp2_v1 hq2_v2
              have hp1p2 : p1 ≠ p2 := by
                intro he; subst he
                obtain ⟨b', _, _, huniq⟩ := hL2_parent p1 hp1_L2
                exact hb12 ((huniq b1 hb1_L1 eb1p1).trans (huniq b2 hb2_L1 eb2p2).symm)
              have hq1q2 : q1 ≠ q2 := by
                intro he; subst he
                obtain ⟨b', _, _, huniq⟩ := hL2_parent q1 hq1_L2
                exact hb12 ((huniq b1 hb1_L1 eb1q1).trans (huniq b2 hb2_L1 eb2q2).symm)
              have hnd : [p1, v1, p2, b2, q2, v2, q1, b1].Nodup := by
                simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
                  not_or, not_false_eq_true, and_true, or_false]
                exact ⟨⟨ne_of_disj h23 hp1_L2 hv1_3, hp1p2, (ne_of_disj h12 hb2_L1 hp1_L2).symm,
                    hp1q2, ne_of_disj h23 hp1_L2 hv2_3, hp1q1, (ne_of_disj h12 hb1_L1 hp1_L2).symm⟩,
                  ⟨(ne_of_disj h23 hp2_L2 hv1_3).symm, (ne_of_disj h13 hb2_L1 hv1_3).symm,
                    (ne_of_disj h23 hq2_L2 hv1_3).symm, hv12, (ne_of_disj h23 hq1_L2 hv1_3).symm,
                    (ne_of_disj h13 hb1_L1 hv1_3).symm⟩,
                  ⟨(ne_of_disj h12 hb2_L1 hp2_L2).symm, hp2q2, ne_of_disj h23 hp2_L2 hv2_3,
                    hp2q1, (ne_of_disj h12 hb1_L1 hp2_L2).symm⟩,
                  ⟨ne_of_disj h12 hb2_L1 hq2_L2, ne_of_disj h13 hb2_L1 hv2_3,
                    ne_of_disj h12 hb2_L1 hq1_L2, Ne.symm hb12⟩,
                  ⟨ne_of_disj h23 hq2_L2 hv2_3, hq1q2.symm, (ne_of_disj h12 hb1_L1 hq2_L2).symm⟩,
                  ⟨(ne_of_disj h23 hq1_L2 hv2_3).symm, (ne_of_disj h13 hb1_L1 hv2_3).symm⟩,
                  (ne_of_disj h12 hb1_L1 hq1_L2).symm⟩
              exact no8 (cycle8 hnd eb1p1 ev1p1.symm ev1p2 eb2p2.symm eb2q2 ev2q2.symm ev2q1 eb1q1.symm)
            have hunion_le : (B1 ∪ B2').card ≤ d := by
              rw [← hL1_card]
              exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
            have hadd := card_union_add_card_inter B1 B2'
            have hc1 : B1.card = (G.neighborFinset v1 ∩ L2).card := hB_card v1 hv1_3
            have hc2 : B2'.card = (G.neighborFinset v2 ∩ L2).card := hB_card v2 hv2_3
            rw [hHr_eq, Finset.sum_pair hv12, card_pair hv12, hT0]
            change 2 * 0 + ((G.neighborFinset v1 ∩ L2).card + (G.neighborFinset v2 ∩ L2).card) ≤
              2 + (2 * d - 3)
            omega
    omega
  have hdegL3_pair : ∀ v ∈ L3 ∪ L4, ∀ y1 ∈ G.neighborFinset v ∩ L3, ∀ y2 ∈ G.neighborFinset v ∩ L3,
      y1 ≠ y2 →
      ∃ b ∈ L1, ∃ u1 ∈ L2, ∃ u2 ∈ L2,
        u1 ≠ u2 ∧ G.Adj b u1 ∧ G.Adj b u2 ∧
        G.neighborFinset y1 ∩ L2 = {u1} ∧
        G.neighborFinset y2 ∩ L2 = {u2} := by
    intro v hv y1 hy1 y2 hy2 hy12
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
    have ev1 : G.Adj v y1 := (mem_neighborFinset G v y1).1 (mem_inter.mp hy1).1
    have ev2 : G.Adj v y2 := (mem_neighborFinset G v y2).1 (mem_inter.mp hy2).1
    have hy1_3 : y1 ∈ L3 := (mem_inter.mp hy1).2
    have hy2_3 : y2 ∈ L3 := (mem_inter.mp hy2).2
    have hsame : ∀ u1 ∈ G.neighborFinset y1 ∩ L2, ∀ u2 ∈ G.neighborFinset y2 ∩ L2,
        ∀ b1 ∈ L1, G.Adj b1 u1 → ∀ b2 ∈ L1, G.Adj b2 u2 → u1 ≠ u2 ∧ b1 = b2 := by
      intro u1 hu1 u2 hu2 b1 hb1 eb1 b2 hb2 eb2
      have ey1u1 : G.Adj y1 u1 := (mem_neighborFinset G y1 u1).1 (mem_inter.mp hu1).1
      have ey2u2 : G.Adj y2 u2 := (mem_neighborFinset G y2 u2).1 (mem_inter.mp hu2).1
      have hu1_L2 : u1 ∈ L2 := (mem_inter.mp hu1).2
      have hu2_L2 : u2 ∈ L2 := (mem_inter.mp hu2).2
      have hu12 : u1 ≠ u2 := by
        intro he; subst he
        rcases no4_quad no4 ey1u1.symm ev1.symm ev2 ey2u2 with huv | hyy
        · exact hv2 (huv ▸ hu1_L2)
        · exact hy12 hyy
      refine ⟨hu12, ?_⟩
      by_contra hb12
      have hnd : [b1, u1, y1, v, y2, u2, b2, r].Nodup := by
        simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨ne_of_disj h12 hb1 hu1_L2, ne_of_disj h13 hb1 hy1_3,
            fun h => hv1 (h ▸ hb1), ne_of_disj h13 hb1 hy2_3,
            ne_of_disj h12 hb1 hu2_L2, hb12, (ne_of_disj h01 hr0 hb1).symm⟩,
          ⟨ne_of_disj h23 hu1_L2 hy1_3, fun h => hv2 (h ▸ hu1_L2),
            ne_of_disj h23 hu1_L2 hy2_3, hu12, (ne_of_disj h12 hb2 hu1_L2).symm,
            (ne_of_disj h02 hr0 hu1_L2).symm⟩,
          ⟨ev1.ne.symm, hy12, (ne_of_disj h23 hu2_L2 hy1_3).symm,
            (ne_of_disj h13 hb2 hy1_3).symm, (ne_of_disj h03 hr0 hy1_3).symm⟩,
          ⟨ev2.ne, fun h => hv2 (h.symm ▸ hu2_L2), fun h => hv1 (h.symm ▸ hb2),
            fun h => hv0 (h.symm ▸ hr0)⟩,
          ⟨(ne_of_disj h23 hu2_L2 hy2_3).symm, (ne_of_disj h13 hb2 hy2_3).symm,
            (ne_of_disj h03 hr0 hy2_3).symm⟩,
          ⟨(ne_of_disj h12 hb2 hu2_L2).symm, (ne_of_disj h02 hr0 hu2_L2).symm⟩,
          (ne_of_disj h01 hr0 hb2).symm⟩
      exact no8 (cycle8 hnd ((mem_neighborFinset G r b1).1 hb1) eb1 ey1u1.symm ev1.symm
        ev2 ey2u2 eb2.symm ((mem_neighborFinset G r b2).1 hb2).symm)
    obtain ⟨u1, hu1⟩ := (mem_filter.mp hy1_3).2
    obtain ⟨u2, hu2⟩ := (mem_filter.mp hy2_3).2
    have hu1_L2 : u1 ∈ L2 := (mem_inter.mp hu1).2
    have hu2_L2 : u2 ∈ L2 := (mem_inter.mp hu2).2
    obtain ⟨b1, hb1, eb1, _⟩ := hL2_parent u1 hu1_L2
    obtain ⟨b2, hb2, eb2, _⟩ := hL2_parent u2 hu2_L2
    obtain ⟨hu12, hb_eq⟩ := hsame u1 hu1 u2 hu2 b1 hb1 eb1 b2 hb2 eb2
    subst hb_eq
    have hy1_eq : G.neighborFinset y1 ∩ L2 = {u1} := by
      ext u'
      simp only [mem_singleton]
      constructor
      · intro hu'
        by_contra hu'_ne
        obtain ⟨b', hb', eb', _⟩ := hL2_parent u' (mem_inter.mp hu').2
        have hbb1 := (hsame u' hu' u2 hu2 b' hb' eb' b1 hb1 eb2).2
        exact hL3_diff_branch y1 hy1_3 u' hu' u1 hu1 hu'_ne b' hb' eb' b1 hb1 eb1 hbb1
      · rintro rfl; exact hu1
    have hy2_eq : G.neighborFinset y2 ∩ L2 = {u2} := by
      ext u'
      simp only [mem_singleton]
      constructor
      · intro hu'
        by_contra hu'_ne
        obtain ⟨b', hb', eb', _⟩ := hL2_parent u' (mem_inter.mp hu').2
        have hbb1 := (hsame u1 hu1 u' hu' b1 hb1 eb1 b' hb' eb').2
        exact hL3_diff_branch y2 hy2_3 u' hu' u2 hu2 hu'_ne b' hb' eb' b1 hb1 eb2 hbb1.symm
      · rintro rfl; exact hu2
    exact ⟨b1, hb1, u1, hu1_L2, u2, hu2_L2, hu12, eb1, eb2, hy1_eq, hy2_eq⟩
  have hdegL3_le2 : ∀ v ∈ L3 ∪ L4, (G.neighborFinset v ∩ L3).card ≤ 2 := by
    intro v hv
    by_contra hgt
    obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ L3).card)
    have hcard1 : 2 ≤ ((G.neighborFinset v ∩ L3).erase y1).card := by
      rw [card_erase_of_mem hy1]; omega
    obtain ⟨y2, hy2_e, y3, hy3_e, hy23⟩ := one_lt_card.mp (by omega : 1 < ((G.neighborFinset v ∩ L3).erase y1).card)
    have hy12 : y1 ≠ y2 := (mem_erase.mp hy2_e).1.symm
    have hy13 : y1 ≠ y3 := (mem_erase.mp hy3_e).1.symm
    have hy2 : y2 ∈ G.neighborFinset v ∩ L3 := (mem_erase.mp hy2_e).2
    have hy3 : y3 ∈ G.neighborFinset v ∩ L3 := (mem_erase.mp hy3_e).2
    obtain ⟨b, hb, u1, hu1_L2, u2, hu2_L2, hu12, eb1, eb2, hy1_eq, hy2_eq⟩ := hdegL3_pair v hv y1 hy1 y2 hy2 hy12
    obtain ⟨b', hb', u1', _, u3, hu3_L2, hu13, eb1', eb3', hy1_eq', hy3_eq⟩ := hdegL3_pair v hv y1 hy1 y3 hy3 hy13
    have hu1_eq : u1 = u1' := mem_singleton.mp (by rw [← hy1_eq', hy1_eq]; exact mem_singleton_self u1)
    subst hu1_eq
    have hb_eq : b = b' := by
      obtain ⟨bp, _, _, huniq⟩ := hL2_parent u1 hu1_L2
      exact (huniq b hb eb1).trans (huniq b' hb' eb1').symm
    subst hb_eq
    obtain ⟨b'', hb'', u2', _, u3', _, hu23, _, _, hy2_eq', hy3_eq'⟩ := hdegL3_pair v hv y2 hy2 y3 hy3 hy23
    have hu2_eq : u2 = u2' := mem_singleton.mp (by rw [← hy2_eq', hy2_eq]; exact mem_singleton_self u2)
    have hu3_eq : u3 = u3' := mem_singleton.mp (by rw [← hy3_eq', hy3_eq]; exact mem_singleton_self u3)
    have hu23' : u2 ≠ u3 := by rw [hu2_eq, hu3_eq]; exact hu23
    have hsub3 : ({u1, u2, u3} : Finset V) ⊆ (G.neighborFinset b).erase r := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact mem_erase.mpr ⟨(ne_of_disj h02 hr0 hu1_L2).symm, (mem_neighborFinset G b u1).2 eb1⟩
      · rw [hx]; exact mem_erase.mpr ⟨(ne_of_disj h02 hr0 hu2_L2).symm, (mem_neighborFinset G b u2).2 eb2⟩
      · rw [hx]; exact mem_erase.mpr ⟨(ne_of_disj h02 hr0 hu3_L2).symm, (mem_neighborFinset G b u3).2 eb3'⟩
    have hc3 : ({u1, u2, u3} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hu12, hu13]),
        card_insert_of_notMem (by simp [hu23']), card_singleton]
    have hle := card_le_card hsub3
    rw [hc3, hL1_ch_card b hb] at hle
    omega
  let D2_leaf : Finset V := L_leaf.filter fun v => (G.neighborFinset v ∩ L3).card = 2
  let L_leaf_low : Finset V := L_leaf \ D2_leaf
  have hD2_has_low : ∀ v ∈ D2_leaf, 1 ≤ (G.neighborFinset v ∩ L_leaf_low).card := by
    intro v hv
    have hv_leaf : v ∈ L_leaf := (mem_filter.mp hv).1
    have hv3 : v ∈ L3 := (mem_filter.mp hv_leaf).1
    have hv_deg2 : (G.neighborFinset v ∩ L3).card = 2 := (mem_filter.mp hv).2
    obtain ⟨w0, w1, hw01, hv_L3_eq⟩ := card_eq_two.mp hv_deg2
    have hw0_in : w0 ∈ G.neighborFinset v ∩ L3 := by rw [hv_L3_eq]; simp
    have hw1_in : w1 ∈ G.neighborFinset v ∩ L3 := by rw [hv_L3_eq]; simp
    obtain ⟨b', hb', u0', hu0'_L2, u1', hu1'_L2, hu01', eb'0, eb'1, hw0_L2, hw1_L2⟩ :=
      hdegL3_pair v (mem_union_left _ hv3) w0 hw0_in w1 hw1_in hw01
    have hw0_leaf : w0 ∈ L_leaf := mem_filter.mpr ⟨(mem_inter.mp hw0_in).2, by rw [hw0_L2, card_singleton]⟩
    have hw1_leaf : w1 ∈ L_leaf := mem_filter.mpr ⟨(mem_inter.mp hw1_in).2, by rw [hw1_L2, card_singleton]⟩
    by_contra hnone
    have h0_D2 : w0 ∈ D2_leaf := by
      by_contra hnot
      have hw0_low : w0 ∈ G.neighborFinset v ∩ L_leaf_low :=
        mem_inter.mpr ⟨(mem_inter.mp hw0_in).1, mem_sdiff.mpr ⟨hw0_leaf, hnot⟩⟩
      have := card_pos.mpr ⟨w0, hw0_low⟩
      omega
    have h1_D2 : w1 ∈ D2_leaf := by
      by_contra hnot
      have hw1_low : w1 ∈ G.neighborFinset v ∩ L_leaf_low :=
        mem_inter.mpr ⟨(mem_inter.mp hw1_in).1, mem_sdiff.mpr ⟨hw1_leaf, hnot⟩⟩
      have := card_pos.mpr ⟨w1, hw1_low⟩
      omega
    have evw0 : G.Adj v w0 := (mem_neighborFinset G v w0).1 (mem_inter.mp hw0_in).1
    have evw1 : G.Adj v w1 := (mem_neighborFinset G v w1).1 (mem_inter.mp hw1_in).1
    have hw0_3 : w0 ∈ L3 := (mem_inter.mp hw0_in).2
    have hw1_3 : w1 ∈ L3 := (mem_inter.mp hw1_in).2
    obtain ⟨y0, hy0_e⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G w0 v).2 evw0.symm, hv3⟩),
        (mem_filter.mp h0_D2).2]; omega :
      0 < ((G.neighborFinset w0 ∩ L3).erase v).card)
    obtain ⟨y1, hy1_e⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G w1 v).2 evw1.symm, hv3⟩),
        (mem_filter.mp h1_D2).2]; omega :
      0 < ((G.neighborFinset w1 ∩ L3).erase v).card)
    have hy0v : y0 ≠ v := (mem_erase.mp hy0_e).1
    have hy1v : y1 ≠ v := (mem_erase.mp hy1_e).1
    have hy0_in : y0 ∈ G.neighborFinset w0 ∩ L3 := (mem_erase.mp hy0_e).2
    have hy1_in : y1 ∈ G.neighborFinset w1 ∩ L3 := (mem_erase.mp hy1_e).2
    have hv_w0 : v ∈ G.neighborFinset w0 ∩ L3 := mem_inter.mpr ⟨(mem_neighborFinset G w0 v).2 evw0.symm, hv3⟩
    have hv_w1 : v ∈ G.neighborFinset w1 ∩ L3 := mem_inter.mpr ⟨(mem_neighborFinset G w1 v).2 evw1.symm, hv3⟩
    obtain ⟨bv, hbv, uv, huv_L2, uy0, huy0_L2, huv_y0, ebv_v, ebv_y0, hv_L2_eq, hy0_L2_eq⟩ :=
      hdegL3_pair w0 (mem_union_left _ hw0_3) v hv_w0 y0 hy0_in hy0v.symm
    obtain ⟨bv', hbv', uv', _, uy1, huy1_L2, huv_y1, ebv'_v, ebv'_y1, hv_L2_eq', hy1_L2_eq⟩ :=
      hdegL3_pair w1 (mem_union_left _ hw1_3) v hv_w1 y1 hy1_in hy1v.symm
    have huv_eq : uv = uv' := mem_singleton.mp (by rw [← hv_L2_eq', hv_L2_eq]; exact mem_singleton_self uv)
    subst huv_eq
    have hbv_eq : bv = bv' := by
      obtain ⟨bp, _, _, huniq⟩ := hL2_parent uv huv_L2
      exact (huniq bv hbv ebv_v).trans (huniq bv' hbv' ebv'_v).symm
    subst hbv_eq
    have huy_eq : uy0 = uy1 := by
      by_contra hne
      have hsub3 : ({uv, uy0, uy1} : Finset V) ⊆ (G.neighborFinset bv).erase r := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx | hx
        · rw [hx]; exact mem_erase.mpr ⟨(ne_of_disj h02 hr0 huv_L2).symm, (mem_neighborFinset G bv uv).2 ebv_v⟩
        · rw [hx]; exact mem_erase.mpr ⟨(ne_of_disj h02 hr0 huy0_L2).symm, (mem_neighborFinset G bv uy0).2 ebv_y0⟩
        · rw [hx]; exact mem_erase.mpr ⟨(ne_of_disj h02 hr0 huy1_L2).symm, (mem_neighborFinset G bv uy1).2 ebv'_y1⟩
      have hc3 : ({uv, uy0, uy1} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [huv_y0, huv_y1]),
          card_insert_of_notMem (by simp [hne]), card_singleton]
      have hle := card_le_card hsub3
      rw [hc3, hL1_ch_card bv hbv] at hle
      omega
    subst huy_eq
    have ew0y0 : G.Adj w0 y0 := (mem_neighborFinset G w0 y0).1 (mem_inter.mp hy0_in).1
    have ew1y1 : G.Adj w1 y1 := (mem_neighborFinset G w1 y1).1 (mem_inter.mp hy1_in).1
    have hy01 : y0 ≠ y1 := by
      intro he; subst he
      rcases no4_quad no4 evw0 ew0y0 ew1y1.symm evw1.symm with hvy | hww
      · exact hy0v hvy.symm
      · exact hw01 hww
    have hbb' : bv ≠ b' := by
      intro he; subst he
      have ev_uv : G.Adj v uv := (mem_neighborFinset G v uv).1 (mem_inter.mp (by rw [hv_L2_eq]; simp)).1
      have ew0_u0' : G.Adj w0 u0' := (mem_neighborFinset G w0 u0').1 (mem_inter.mp (by rw [hw0_L2]; simp)).1
      by_cases hu : uv = u0'
      · subst hu
        exact htri uv v w0 ev_uv.symm evw0 ew0_u0'
      · have hnd : [uv, v, w0, u0', bv].Nodup := by
          simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨ne_of_disj h23 huv_L2 hv3, ne_of_disj h23 huv_L2 hw0_3, hu, (ne_of_disj h12 hbv huv_L2).symm⟩,
            ⟨evw0.ne, (ne_of_disj h23 hu0'_L2 hv3).symm, (ne_of_disj h13 hbv hv3).symm⟩,
            ⟨(ne_of_disj h23 hu0'_L2 hw0_3).symm, (ne_of_disj h13 hbv hw0_3).symm⟩,
            (ne_of_disj h12 hbv hu0'_L2).symm⟩
        exact no5 (cycle5 hnd ebv_v ev_uv.symm evw0 ew0_u0' eb'0.symm)
    have huy0_ne_u0' : uy0 ≠ u0' := by
      intro he; subst he
      obtain ⟨bp, _, _, huniq⟩ := hL2_parent uy0 huy0_L2
      exact hbb' ((huniq bv hbv ebv_y0).trans (huniq b' hb' eb'0).symm)
    have huy0_ne_u1' : uy0 ≠ u1' := by
      intro he; subst he
      obtain ⟨bp, _, _, huniq⟩ := hL2_parent uy0 huy0_L2
      exact hbb' ((huniq bv hbv ebv_y0).trans (huniq b' hb' eb'1).symm)
    have hw0_ne_y0 : w0 ≠ y0 := ew0y0.ne
    have hw1_ne_y1 : w1 ≠ y1 := ew1y1.ne
    have hw0_ne_y1 : w0 ≠ y1 := by
      intro he; subst he
      exact huy0_ne_u0' (mem_singleton.mp (by rw [← hw0_L2, hy1_L2_eq]; exact mem_singleton_self uy0))
    have hw1_ne_y0 : w1 ≠ y0 := by
      intro he; subst he
      exact huy0_ne_u1' (mem_singleton.mp (by rw [← hw1_L2, hy0_L2_eq]; exact mem_singleton_self uy0))
    have ew0_u0' : G.Adj w0 u0' := (mem_neighborFinset G w0 u0').1 (mem_inter.mp (by rw [hw0_L2]; simp)).1
    have ew1_u1' : G.Adj w1 u1' := (mem_neighborFinset G w1 u1').1 (mem_inter.mp (by rw [hw1_L2]; simp)).1
    have ey0_uy0 : G.Adj y0 uy0 := (mem_neighborFinset G y0 uy0).1 (mem_inter.mp (by rw [hy0_L2_eq]; simp)).1
    have ey1_uy0 : G.Adj y1 uy0 := (mem_neighborFinset G y1 uy0).1 (mem_inter.mp (by rw [hy1_L2_eq]; simp)).1
    have hy0_3 : y0 ∈ L3 := (mem_inter.mp hy0_in).2
    have hy1_3 : y1 ∈ L3 := (mem_inter.mp hy1_in).2
    have hnd : [u0', w0, y0, uy0, y1, w1, u1', b'].Nodup := by
      simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨ne_of_disj h23 hu0'_L2 hw0_3, ne_of_disj h23 hu0'_L2 hy0_3, huy0_ne_u0'.symm,
          ne_of_disj h23 hu0'_L2 hy1_3, ne_of_disj h23 hu0'_L2 hw1_3, hu01',
          (ne_of_disj h12 hb' hu0'_L2).symm⟩,
        ⟨hw0_ne_y0, (ne_of_disj h23 huy0_L2 hw0_3).symm, hw0_ne_y1, hw01,
          (ne_of_disj h23 hu1'_L2 hw0_3).symm, (ne_of_disj h13 hb' hw0_3).symm⟩,
        ⟨(ne_of_disj h23 huy0_L2 hy0_3).symm, hy01, hw1_ne_y0.symm,
          (ne_of_disj h23 hu1'_L2 hy0_3).symm, (ne_of_disj h13 hb' hy0_3).symm⟩,
        ⟨ne_of_disj h23 huy0_L2 hy1_3, ne_of_disj h23 huy0_L2 hw1_3, huy0_ne_u1',
          (ne_of_disj h12 hb' huy0_L2).symm⟩,
        ⟨hw1_ne_y1.symm, (ne_of_disj h23 hu1'_L2 hy1_3).symm, (ne_of_disj h13 hb' hy1_3).symm⟩,
        ⟨(ne_of_disj h23 hu1'_L2 hw1_3).symm, (ne_of_disj h13 hb' hw1_3).symm⟩,
        (ne_of_disj h12 hb' hu1'_L2).symm⟩
    exact no8 (cycle8 hnd eb'0 ew0_u0'.symm ew0y0 ey0_uy0 ey1_uy0.symm ew1y1.symm ew1_u1' eb'1.symm)
  have hD2_le_low : D2_leaf.card ≤ L_leaf_low.card := by
    calc D2_leaf.card = ∑ _v ∈ D2_leaf, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ D2_leaf, (G.neighborFinset v ∩ L_leaf_low).card := sum_le_sum hD2_has_low
      _ = ∑ y ∈ L_leaf_low, (G.neighborFinset y ∩ D2_leaf).card := double_count_adj G D2_leaf L_leaf_low
      _ ≤ ∑ _y ∈ L_leaf_low, 1 := by
          refine sum_le_sum fun y hy => ?_
          have hy_leaf : y ∈ L_leaf := (mem_sdiff.mp hy).1
          have hy3 : y ∈ L3 := (mem_filter.mp hy_leaf).1
          have hy_notD2 : y ∉ D2_leaf := (mem_sdiff.mp hy).2
          have hle2 := hdegL3_le2 y (mem_union_left _ hy3)
          have hne2 : (G.neighborFinset y ∩ L3).card ≠ 2 := fun h => hy_notD2 (mem_filter.mpr ⟨hy_leaf, h⟩)
          have hsub : D2_leaf ⊆ L3 := Subset.trans (filter_subset _ _) (filter_subset _ _)
          have := card_le_card (inter_subset_inter_left hsub (s := G.neighborFinset y))
          omega
      _ = L_leaf_low.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hleaf_le_2low : L_leaf.card ≤ 2 * L_leaf_low.card := by
    have hcard : L_leaf.card = D2_leaf.card + L_leaf_low.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _)]
    omega
  have hlow_to_L4 : ∀ y ∈ L_leaf_low, 1 ≤ (G.neighborFinset y ∩ L4).card := by
    intro y hy
    have hy_leaf : y ∈ L_leaf := (mem_sdiff.mp hy).1
    have hy3 : y ∈ L3 := (mem_filter.mp hy_leaf).1
    have hy_notD2 : y ∉ D2_leaf := (mem_sdiff.mp hy).2
    have hd2_1 : (G.neighborFinset y ∩ L2).card = 1 := (mem_filter.mp hy_leaf).2
    have hdeg3_le1 : (G.neighborFinset y ∩ L3).card ≤ 1 := by
      have hle2 := hdegL3_le2 y (mem_union_left _ hy3)
      have hne2 : (G.neighborFinset y ∩ L3).card ≠ 2 := fun h => hy_notD2 (mem_filter.mpr ⟨hy_leaf, h⟩)
      omega
    have hsub : G.neighborFinset y ⊆ L2 ∪ L3 ∪ L4 := by
      intro x hx
      have eyx : G.Adj y x := (mem_neighborFinset G y x).1 hx
      by_cases hx2 : x ∈ L2
      · exact mem_union_left _ (mem_union_left _ hx2)
      · by_cases hx3 : x ∈ L3
        · exact mem_union_left _ (mem_union_right _ hx3)
        · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_univ x, ?_⟩)
          intro hxB3
          rcases mem_union.mp hxB3 with hxB2 | hx3'
          · simp only [B2, mem_union] at hxB2
            rcases hxB2 with (hx0 | hx1) | hx2'
            · have hxr : x = r := mem_singleton.mp hx0
              rw [hxr] at eyx
              exact Finset.disjoint_left.mp h13 ((mem_neighborFinset G r y).2 eyx.symm) hy3
            · have hyr : y ≠ r := (ne_of_disj h03 hr0 hy3).symm
              have hy2 : y ∈ L2 := mem_image.mpr ⟨⟨x, y⟩,
                mem_sigma.mpr ⟨hx1, mem_erase.mpr ⟨hyr, (mem_neighborFinset G x y).2 eyx.symm⟩⟩, rfl⟩
              exact Finset.disjoint_left.mp h23 hy2 hy3
            · exact hx2 hx2'
          · exact hx3 hx3'
    have h24 : Disjoint L2 L4 := by
      rw [Finset.disjoint_left]
      intro x hx2 hx4
      exact (mem_sdiff.mp hx4).2 (mem_union_left _ (mem_union_right _ hx2))
    have hunion : (G.neighborFinset y ∩ L2) ∪ (G.neighborFinset y ∩ L3) ∪ (G.neighborFinset y ∩ L4) =
        G.neighborFinset y := by
      ext x
      simp only [mem_union, mem_inter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        have hm := hsub hx
        simp only [mem_union] at hm
        rcases hm with (h2 | h3) | h4
        · exact Or.inl (Or.inl ⟨hx, h2⟩)
        · exact Or.inl (Or.inr ⟨hx, h3⟩)
        · exact Or.inr ⟨hx, h4⟩
    have hd23 : Disjoint (G.neighborFinset y ∩ L2) (G.neighborFinset y ∩ L3) :=
      h23.mono inter_subset_right inter_subset_right
    have hd24 : Disjoint (G.neighborFinset y ∩ L2) (G.neighborFinset y ∩ L4) :=
      h24.mono inter_subset_right inter_subset_right
    have hd34 : Disjoint (G.neighborFinset y ∩ L3) (G.neighborFinset y ∩ L4) :=
      h34.mono inter_subset_right inter_subset_right
    have hsum_deg : (G.neighborFinset y ∩ L2).card + (G.neighborFinset y ∩ L3).card +
        (G.neighborFinset y ∩ L4).card = G.degree y := by
      rw [← card_union_of_disjoint hd23,
        ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hd24, hd34⟩),
        hunion, card_neighborFinset_eq_degree]
    have := hmin y
    omega
  have hlow_le_2L4 : L_leaf_low.card ≤ 2 * L4.card := by
    have hsub : L_leaf_low ⊆ L3 := Subset.trans sdiff_subset (filter_subset _ _)
    calc L_leaf_low.card = ∑ _y ∈ L_leaf_low, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ y ∈ L_leaf_low, (G.neighborFinset y ∩ L4).card := sum_le_sum hlow_to_L4
      _ ≤ ∑ y ∈ L3, (G.neighborFinset y ∩ L4).card :=
          sum_le_sum_of_subset hsub
      _ = ∑ z ∈ L4, (G.neighborFinset z ∩ L3).card := double_count_adj G L3 L4
      _ ≤ ∑ _z ∈ L4, 2 := sum_le_sum fun z hz => hdegL3_le2 z (mem_union_right _ hz)
      _ = 2 * L4.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hL4_ge_d : d ≤ 3 * L4.card := by omega
  have hL4_ge2 : 2 ≤ L4.card := by omega
  have hdiam4 : ∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length := by
    obtain ⟨z, hz4⟩ := card_pos.mp (by omega : 0 < L4.card)
    have hzB3 : z ∉ B3 := (mem_sdiff.mp hz4).2
    have hzB2 : z ∉ B2 := fun h => hzB3 (mem_union_left _ h)
    have hz0 : z ∉ L0 := fun h => hzB2 (mem_union_left _ (mem_union_left _ h))
    have hz1 : z ∉ L1 := fun h => hzB2 (mem_union_left _ (mem_union_right _ h))
    have hz2 : z ∉ L2 := fun h => hzB2 (mem_union_right _ h)
    have hz3 : z ∉ L3 := fun h => hzB3 (mem_union_right _ h)
    refine ⟨z, fun p => ?_⟩
    match p with
    | .nil => exact absurd hr0 hz0
    | .cons h1 .nil => exact absurd ((mem_neighborFinset G r z).2 h1) hz1
    | .cons h1 (.cons h2 .nil) =>
      rename_i a
      by_cases hzr : z = r
      · exact absurd (mem_singleton.2 hzr) hz0
      · have hmem : z ∈ L2 := mem_image.2 ⟨⟨a, z⟩,
          mem_sigma.2 ⟨(mem_neighborFinset G r a).2 h1,
            mem_erase.2 ⟨hzr, (mem_neighborFinset G a z).2 h2⟩⟩, rfl⟩
        exact absurd hmem hz2
    | .cons h1 (.cons h2 (.cons h3 .nil)) =>
      rename_i a u
      by_cases hur : u = r
      · rw [hur] at h3
        exact absurd ((mem_neighborFinset G r z).2 h3) hz1
      · have hu2 : u ∈ L2 := mem_image.2 ⟨⟨a, u⟩,
          mem_sigma.2 ⟨(mem_neighborFinset G r a).2 h1,
            mem_erase.2 ⟨hur, (mem_neighborFinset G a u).2 h2⟩⟩, rfl⟩
        have hz3' : z ∈ L3 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, hzB2⟩,
          ⟨u, mem_inter.mpr ⟨(mem_neighborFinset G z u).2 h3.symm, hu2⟩⟩⟩
        exact absurd hz3' hz3
    | .cons _ (.cons _ (.cons _ (.cons _ q))) =>
      simp only [Walk.length_cons]
      omega
  exact ⟨by omega, by omega, by omega, hdiam4⟩
private lemma tri_deg3_fifteen
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {a b c : V} (eab : G.Adj a b) (ebc : G.Adj b c) (eca : G.Adj c a)
    (ha3 : G.degree a = 3) (hb3 : G.degree b = 3) (hc3 : G.degree c = 3) :
    15 ≤ Fintype.card V := by
  have ne_of_disj : ∀ {A B : Finset V} {x y : V}, Disjoint A B → x ∈ A → y ∈ B → x ≠ y :=
    fun h hx hy he => Finset.disjoint_left.mp h hx (he ▸ hy)
  have ext_of : ∀ {u v w : V}, G.Adj u v → G.Adj v w → G.Adj w u → G.degree u = 3 →
      ∃ u' : V, G.Adj u u' ∧ u' ≠ v ∧ u' ≠ w ∧ G.neighborFinset u = {v, w, u'} := by
    intro u v w euv evw ewu hu3
    have hv : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).2 euv
    have hw : w ∈ (G.neighborFinset u).erase v :=
      mem_erase.mpr ⟨evw.ne.symm, (mem_neighborFinset G u w).2 ewu.symm⟩
    have c1 : (((G.neighborFinset u).erase v).erase w).card = 1 := by
      rw [card_erase_of_mem hw, card_erase_of_mem hv, card_neighborFinset_eq_degree, hu3]
    obtain ⟨u', hu'⟩ := card_eq_one.mp c1
    have hu'_m : u' ∈ ((G.neighborFinset u).erase v).erase w := by rw [hu']; exact mem_singleton_self u'
    have hu'w : u' ≠ w := (mem_erase.mp hu'_m).1
    have hu'v : u' ≠ v := (mem_erase.mp (mem_erase.mp hu'_m).2).1
    have euu' : G.Adj u u' := (mem_neighborFinset G u u').1 (mem_erase.mp (mem_erase.mp hu'_m).2).2
    have hN : G.neighborFinset u = {v, w, u'} := by
      rw [← insert_erase hv, ← insert_erase hw, hu']
    exact ⟨u', euu', hu'v, hu'w, hN⟩
  obtain ⟨a1, eaa1, ha1b, ha1c, hNa⟩ := ext_of eab ebc eca ha3
  obtain ⟨b1, ebb1, hb1c, hb1a, hNb⟩ := ext_of ebc eca eab hb3
  obtain ⟨c1, ecc1, hc1a, hc1b, hNc⟩ := ext_of eca eab ebc hc3
  have dist_ext : ∀ {u v w u' v' : V},
      G.Adj u v → G.Adj v w → G.Adj w u →
      G.Adj u u' → u' ≠ v → u' ≠ w →
      G.Adj v v' → v' ≠ w → v' ≠ u → u' ≠ v' ∧ ¬ G.Adj u' v' := by
    intro u v w u' v' euv evw ewu euu' hu'v hu'w evv' hv'w hv'u
    have hne : u' ≠ v' := by
      intro he; subst he
      rcases no4_quad no4 ewu.symm evw.symm evv' euu'.symm with huv | hwu'
      · exact euv.ne huv
      · exact hu'w hwu'.symm
    have hnadj : ¬ G.Adj u' v' := by
      intro e
      rcases no4_quad no4 euv evv' e.symm euu'.symm with huv' | hvu'
      · exact hv'u huv'.symm
      · exact hu'v hvu'.symm
    exact ⟨hne, hnadj⟩
  obtain ⟨ha1b1, hna1b1⟩ := dist_ext eab ebc eca eaa1 ha1b ha1c ebb1 hb1c hb1a
  obtain ⟨hb1c1, hnb1c1⟩ := dist_ext ebc eca eab ebb1 hb1c hb1a ecc1 hc1a hc1b
  obtain ⟨hc1a1, hnc1a1⟩ := dist_ext eca eab ebc ecc1 hc1a hc1b eaa1 ha1b ha1c
  let T : Finset V := {a, b, c}
  let L1 : Finset V := {a1, b1, c1}
  let S6 : Finset V := T ∪ L1
  have hT_card : T.card = 3 := by
    rw [card_insert_of_notMem (by simp [eab.ne, eca.ne.symm]),
      card_insert_of_notMem (by simp [ebc.ne]), card_singleton]
  have hL1_card : L1.card = 3 := by
    rw [card_insert_of_notMem (by simp [ha1b1, hc1a1.symm]),
      card_insert_of_notMem (by simp [hb1c1]), card_singleton]
  have hTL1 : Disjoint T L1 := by
    rw [Finset.disjoint_left]
    intro x hxT hx1
    simp only [T, L1, mem_insert, mem_singleton] at hxT hx1
    rcases hxT with rfl | rfl | rfl <;> rcases hx1 with h | h | h
    · exact eaa1.ne h
    · exact hb1a h.symm
    · exact hc1a h.symm
    · exact ha1b h.symm
    · exact ebb1.ne h
    · exact hc1b h.symm
    · exact ha1c h.symm
    · exact hb1c h.symm
    · exact ecc1.ne h
  have hS6_card : S6.card = 6 := by
    rw [card_union_of_disjoint hTL1, hT_card, hL1_card]
  let L2 : Finset V := (Finset.univ \ S6).filter fun v => (G.neighborFinset v ∩ L1).Nonempty
  let L3 : Finset V := Finset.univ \ (S6 ∪ L2)
  have hS6_L2 : Disjoint S6 L2 := by
    rw [Finset.disjoint_left]
    intro x hx6 hx2
    exact (mem_sdiff.mp (mem_filter.mp hx2).1).2 hx6
  have hS6L2_L3 : Disjoint (S6 ∪ L2) L3 := disjoint_sdiff_self_right
  have hTL2 : Disjoint T L2 := hS6_L2.mono_left subset_union_left
  have hL12 : Disjoint L1 L2 := hS6_L2.mono_left subset_union_right
  have hTL3 : Disjoint T L3 := hS6L2_L3.mono_left (Subset.trans subset_union_left subset_union_left)
  have hL13 : Disjoint L1 L3 := hS6L2_L3.mono_left (Subset.trans subset_union_right subset_union_left)
  have hL23 : Disjoint L2 L3 := hS6L2_L3.mono_left subset_union_right
  have hcard_total : Fintype.card V = 6 + L2.card + L3.card := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (S6 ∪ L2))
    rw [card_union_of_disjoint hS6_L2, hS6_card, card_univ] at h1
    change L3.card + (6 + L2.card) = Fintype.card V at h1
    omega
  have hno_T : ∀ v ∉ S6, Disjoint (G.neighborFinset v) T := by
    intro v hv
    rw [Finset.disjoint_left]
    intro t hvt htT
    have evt : G.Adj t v := ((mem_neighborFinset G v t).1 hvt).symm
    simp only [T, mem_insert, mem_singleton] at htT
    rcases htT with ht | ht | ht
    · rw [ht] at evt
      have hm : v ∈ ({b, c, a1} : Finset V) := by rw [← hNa]; exact (mem_neighborFinset G a v).2 evt
      simp only [mem_insert, mem_singleton] at hm
      exact hv (by rcases hm with rfl | rfl | rfl <;> simp [S6, T, L1])
    · rw [ht] at evt
      have hm : v ∈ ({c, a, b1} : Finset V) := by rw [← hNb]; exact (mem_neighborFinset G b v).2 evt
      simp only [mem_insert, mem_singleton] at hm
      exact hv (by rcases hm with rfl | rfl | rfl <;> simp [S6, T, L1])
    · rw [ht] at evt
      have hm : v ∈ ({a, b, c1} : Finset V) := by rw [← hNc]; exact (mem_neighborFinset G c v).2 evt
      simp only [mem_insert, mem_singleton] at hm
      exact hv (by rcases hm with rfl | rfl | rfl <;> simp [S6, T, L1])
  have hL1_deg_L2 : ∀ u ∈ L1, 2 ≤ (G.neighborFinset u ∩ L2).card := by
    intro u hu
    have hsub : ∀ {t u0 : V}, t ∈ T → u0 ∈ L1 → G.Adj t u0 →
        (∀ t' ∈ T, G.Adj t' u0 → t' = t) →
        (∀ u' ∈ L1, ¬ G.Adj u0 u') →
        G.neighborFinset u0 ∩ L2 = (G.neighborFinset u0).erase t := by
      intro t u0 ht hu0 etu ht_uniq hno_L1
      ext v
      simp only [mem_inter, mem_neighborFinset, mem_erase, L2, mem_filter, mem_sdiff, mem_univ,
        true_and]
      constructor
      · rintro ⟨e, hv6, _⟩
        exact ⟨fun h => hv6 (h ▸ mem_union_left _ ht), e⟩
      · rintro ⟨hvt, e⟩
        refine ⟨e, ?_, ⟨u0, mem_inter.mpr ⟨(mem_neighborFinset G v u0).2 e.symm, hu0⟩⟩⟩
        intro hv6
        rcases mem_union.mp hv6 with hvT | hv1
        · exact hvt (ht_uniq v hvT e.symm)
        · exact hno_L1 v hv1 e
    have hno_L1 : ∀ x ∈ L1, ∀ y ∈ L1, ¬ G.Adj x y := by
      intro x hx y hy e
      simp only [L1, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact G.loopless.irrefl _ e
      · exact hna1b1 e
      · exact hnc1a1 e.symm
      · exact hna1b1 e.symm
      · exact G.loopless.irrefl _ e
      · exact hnb1c1 e
      · exact hnc1a1 e
      · exact hnb1c1 e.symm
      · exact G.loopless.irrefl _ e
    simp only [L1, mem_insert, mem_singleton] at hu
    rcases hu with hu | hu | hu
    · rw [hu]
      have huniq : ∀ t' ∈ T, G.Adj t' a1 → t' = a := by
        intro t' ht' e
        simp only [T, mem_insert, mem_singleton] at ht'
        rcases ht' with ht' | ht' | ht'
        · exact ht'
        · rw [ht'] at e
          have hm : a1 ∈ ({c, a, b1} : Finset V) := by rw [← hNb]; exact (mem_neighborFinset G b a1).2 e
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd h ha1c
          · exact absurd h eaa1.ne.symm
          · exact absurd h ha1b1
        · rw [ht'] at e
          have hm : a1 ∈ ({a, b, c1} : Finset V) := by rw [← hNc]; exact (mem_neighborFinset G c a1).2 e
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd h eaa1.ne.symm
          · exact absurd h ha1b
          · exact absurd h hc1a1.symm
      rw [hsub (by simp [T]) (by simp [L1]) eaa1 huniq (hno_L1 a1 (by simp [L1])),
        card_erase_of_mem ((mem_neighborFinset G a1 a).2 eaa1.symm), card_neighborFinset_eq_degree]
      have := hmin a1; omega
    · rw [hu]
      have huniq : ∀ t' ∈ T, G.Adj t' b1 → t' = b := by
        intro t' ht' e
        simp only [T, mem_insert, mem_singleton] at ht'
        rcases ht' with ht' | ht' | ht'
        · rw [ht'] at e
          have hm : b1 ∈ ({b, c, a1} : Finset V) := by rw [← hNa]; exact (mem_neighborFinset G a b1).2 e
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd h ebb1.ne.symm
          · exact absurd h hb1c
          · exact absurd h ha1b1.symm
        · exact ht'
        · rw [ht'] at e
          have hm : b1 ∈ ({a, b, c1} : Finset V) := by rw [← hNc]; exact (mem_neighborFinset G c b1).2 e
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd h hb1a
          · exact absurd h ebb1.ne.symm
          · exact absurd h hb1c1
      rw [hsub (by simp [T]) (by simp [L1]) ebb1 huniq (hno_L1 b1 (by simp [L1])),
        card_erase_of_mem ((mem_neighborFinset G b1 b).2 ebb1.symm), card_neighborFinset_eq_degree]
      have := hmin b1; omega
    · rw [hu]
      have huniq : ∀ t' ∈ T, G.Adj t' c1 → t' = c := by
        intro t' ht' e
        simp only [T, mem_insert, mem_singleton] at ht'
        rcases ht' with ht' | ht' | ht'
        · rw [ht'] at e
          have hm : c1 ∈ ({b, c, a1} : Finset V) := by rw [← hNa]; exact (mem_neighborFinset G a c1).2 e
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd h hc1b
          · exact absurd h ecc1.ne.symm
          · exact absurd h hc1a1
        · rw [ht'] at e
          have hm : c1 ∈ ({c, a, b1} : Finset V) := by rw [← hNb]; exact (mem_neighborFinset G b c1).2 e
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd h ecc1.ne.symm
          · exact absurd h hc1a
          · exact absurd h hb1c1.symm
        · exact ht'
      rw [hsub (by simp [T]) (by simp [L1]) ecc1 huniq (hno_L1 c1 (by simp [L1])),
        card_erase_of_mem ((mem_neighborFinset G c1 c).2 ecc1.symm), card_neighborFinset_eq_degree]
      have := hmin c1; omega
  have hL1_pair_path : ∀ {p q : V}, p ∈ L1 → q ∈ L1 → p ≠ q →
      ∃ t1 t2 t3 : V, t1 ∈ T ∧ t2 ∈ T ∧ t3 ∈ T ∧
        t1 ≠ t2 ∧ t2 ≠ t3 ∧ t1 ≠ t3 ∧
        G.Adj t1 p ∧ G.Adj t2 q ∧ G.Adj t2 t3 ∧ G.Adj t3 t1 := by
    intro p q hp hq hpq
    simp only [L1, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨a, b, c, by simp [T], by simp [T], by simp [T], eab.ne, ebc.ne, eca.ne.symm, eaa1, ebb1, ebc, eca⟩
    · exact ⟨a, c, b, by simp [T], by simp [T], by simp [T], eca.ne.symm, ebc.ne.symm, eab.ne, eaa1, ecc1, ebc.symm, eab.symm⟩
    · exact ⟨b, a, c, by simp [T], by simp [T], by simp [T], eab.ne.symm, eca.ne.symm, ebc.ne, ebb1, eaa1, eca.symm, ebc.symm⟩
    · exact absurd rfl hpq
    · exact ⟨b, c, a, by simp [T], by simp [T], by simp [T], ebc.ne, eca.ne, eab.ne.symm, ebb1, ecc1, eca, eab⟩
    · exact ⟨c, a, b, by simp [T], by simp [T], by simp [T], eca.ne, eab.ne, ebc.ne.symm, ecc1, eaa1, eab, ebc⟩
    · exact ⟨c, b, a, by simp [T], by simp [T], by simp [T], ebc.ne.symm, eab.ne.symm, eca.ne, ecc1, ebb1, eab.symm, eca.symm⟩
    · exact absurd rfl hpq
  have hdegL2_le1 : ∀ v ∈ L2 ∪ L3, (G.neighborFinset v ∩ L2).card ≤ 1 := by
    intro v hv
    have hvT : v ∉ T := by
      rcases mem_union.mp hv with hv2 | hv3
      · exact fun h => Finset.disjoint_left.mp hTL2 h hv2
      · exact fun h => Finset.disjoint_left.mp hTL3 h hv3
    have hv1 : v ∉ L1 := by
      rcases mem_union.mp hv with hv2 | hv3
      · exact fun h => Finset.disjoint_left.mp hL12 h hv2
      · exact fun h => Finset.disjoint_left.mp hL13 h hv3
    rw [card_le_one]
    intro u1 hu1 u2 hu2
    by_contra hu12
    have ev1 : G.Adj v u1 := (mem_neighborFinset G v u1).1 (mem_inter.mp hu1).1
    have ev2 : G.Adj v u2 := (mem_neighborFinset G v u2).1 (mem_inter.mp hu2).1
    have hu1_2 : u1 ∈ L2 := (mem_inter.mp hu1).2
    have hu2_2 : u2 ∈ L2 := (mem_inter.mp hu2).2
    obtain ⟨p1, hp1⟩ := (mem_filter.mp hu1_2).2
    obtain ⟨p2, hp2⟩ := (mem_filter.mp hu2_2).2
    have ep1 : G.Adj u1 p1 := (mem_neighborFinset G u1 p1).1 (mem_inter.mp hp1).1
    have ep2 : G.Adj u2 p2 := (mem_neighborFinset G u2 p2).1 (mem_inter.mp hp2).1
    have hp1_1 : p1 ∈ L1 := (mem_inter.mp hp1).2
    have hp2_1 : p2 ∈ L1 := (mem_inter.mp hp2).2
    by_cases hp : p1 = p2
    · subst hp
      rcases no4_quad no4 ep1.symm ev1.symm ev2 ep2 with hpv | huu
      · exact hv1 (hpv ▸ hp1_1)
      · exact hu12 huu
    · obtain ⟨t1, t2, t3, ht1, ht2, ht3, ht12, ht23, ht13, et1p1, et2p2, et23, et31⟩ :=
        hL1_pair_path hp1_1 hp2_1 hp
      have hnd : [p1, u1, v, u2, p2, t2, t3, t1].Nodup := by
        simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨ne_of_disj hL12 hp1_1 hu1_2, fun h => hv1 (h ▸ hp1_1), ne_of_disj hL12 hp1_1 hu2_2,
            hp, (ne_of_disj hTL1 ht2 hp1_1).symm, (ne_of_disj hTL1 ht3 hp1_1).symm,
            (ne_of_disj hTL1 ht1 hp1_1).symm⟩,
          ⟨ev1.ne.symm, hu12, ne_of_disj hL12 hp2_1 hu1_2 |>.symm, (ne_of_disj hTL2 ht2 hu1_2).symm,
            (ne_of_disj hTL2 ht3 hu1_2).symm, (ne_of_disj hTL2 ht1 hu1_2).symm⟩,
          ⟨ev2.ne, fun h => hv1 (h.symm ▸ hp2_1), fun h => hvT (h.symm ▸ ht2),
            fun h => hvT (h.symm ▸ ht3), fun h => hvT (h.symm ▸ ht1)⟩,
          ⟨(ne_of_disj hL12 hp2_1 hu2_2).symm, (ne_of_disj hTL2 ht2 hu2_2).symm,
            (ne_of_disj hTL2 ht3 hu2_2).symm, (ne_of_disj hTL2 ht1 hu2_2).symm⟩,
          ⟨(ne_of_disj hTL1 ht2 hp2_1).symm, (ne_of_disj hTL1 ht3 hp2_1).symm,
            (ne_of_disj hTL1 ht1 hp2_1).symm⟩,
          ⟨ht23, ht12.symm⟩, ht13.symm⟩
      exact no8 (cycle8 hnd et1p1 ep1.symm ev1.symm ev2 ep2 et2p2.symm et23 et31)
  let H2 : Finset V := L2.filter fun v => 2 ≤ (G.neighborFinset v ∩ L1).card
  have hH2_le1 : H2.card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    by_contra hxy
    have hx2 : x ∈ L2 := (mem_filter.mp hx).1
    have hy2 : y ∈ L2 := (mem_filter.mp hy).1
    have hxc : 2 ≤ (G.neighborFinset x ∩ L1).card := (mem_filter.mp hx).2
    have hyc : 2 ≤ (G.neighborFinset y ∩ L1).card := (mem_filter.mp hy).2
    have hinter_ne : ((G.neighborFinset x ∩ L1) ∩ (G.neighborFinset y ∩ L1)).Nonempty := by
      rw [← card_pos]
      have hun : ((G.neighborFinset x ∩ L1) ∪ (G.neighborFinset y ∩ L1)).card ≤ L1.card :=
        card_le_card (union_subset inter_subset_right inter_subset_right)
      have hadd := card_union_add_card_inter (G.neighborFinset x ∩ L1) (G.neighborFinset y ∩ L1)
      rw [hL1_card] at hun
      omega
    obtain ⟨q, hq⟩ := hinter_ne
    have hqx : q ∈ G.neighborFinset x ∩ L1 := (mem_inter.mp hq).1
    have hqy : q ∈ G.neighborFinset y ∩ L1 := (mem_inter.mp hq).2
    have hq1 : q ∈ L1 := (mem_inter.mp hqx).2
    obtain ⟨p, hp⟩ := card_pos.mp (by rw [card_erase_of_mem hqx]; omega :
      0 < ((G.neighborFinset x ∩ L1).erase q).card)
    obtain ⟨r', hr'⟩ := card_pos.mp (by rw [card_erase_of_mem hqy]; omega :
      0 < ((G.neighborFinset y ∩ L1).erase q).card)
    have hpq : p ≠ q := (mem_erase.mp hp).1
    have hrq : r' ≠ q := (mem_erase.mp hr').1
    have hp1 : p ∈ L1 := (mem_inter.mp (mem_erase.mp hp).2).2
    have hr1 : r' ∈ L1 := (mem_inter.mp (mem_erase.mp hr').2).2
    have exp : G.Adj x p := (mem_neighborFinset G x p).1 (mem_inter.mp (mem_erase.mp hp).2).1
    have exq : G.Adj x q := (mem_neighborFinset G x q).1 (mem_inter.mp hqx).1
    have eyq : G.Adj y q := (mem_neighborFinset G y q).1 (mem_inter.mp hqy).1
    have eyr : G.Adj y r' := (mem_neighborFinset G y r').1 (mem_inter.mp (mem_erase.mp hr').2).1
    by_cases hpr : p = r'
    · subst hpr
      rcases no4_quad no4 exp.symm exq eyq.symm eyr with hpq' | hxy'
      · exact hpq hpq'
      · exact hxy hxy'
    ·
      obtain ⟨tp, tr', tq, htp, htr', htq, htpr, htrq, htpq, etpp, etrr, etrq', etqp'⟩ :=
        hL1_pair_path hp1 hr1 hpr
      have hnd : [p, x, q, y, r', tr', tq, tp].Nodup := by
        simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨ne_of_disj hL12 hp1 hx2, hpq, ne_of_disj hL12 hp1 hy2, hpr,
            (ne_of_disj hTL1 htr' hp1).symm, (ne_of_disj hTL1 htq hp1).symm,
            (ne_of_disj hTL1 htp hp1).symm⟩,
          ⟨(ne_of_disj hL12 hq1 hx2).symm, hxy, (ne_of_disj hL12 hr1 hx2).symm,
            (ne_of_disj hTL2 htr' hx2).symm, (ne_of_disj hTL2 htq hx2).symm,
            (ne_of_disj hTL2 htp hx2).symm⟩,
          ⟨ne_of_disj hL12 hq1 hy2, hrq.symm, (ne_of_disj hTL1 htr' hq1).symm,
            (ne_of_disj hTL1 htq hq1).symm, (ne_of_disj hTL1 htp hq1).symm⟩,
          ⟨(ne_of_disj hL12 hr1 hy2).symm, (ne_of_disj hTL2 htr' hy2).symm,
            (ne_of_disj hTL2 htq hy2).symm, (ne_of_disj hTL2 htp hy2).symm⟩,
          ⟨(ne_of_disj hTL1 htr' hr1).symm, (ne_of_disj hTL1 htq hr1).symm,
            (ne_of_disj hTL1 htp hr1).symm⟩,
          ⟨htrq, htpr.symm⟩, htpq.symm⟩
      exact no8 (cycle8 hnd etpp exp.symm exq eyq.symm eyr etrr.symm etrq' etqp')
  have hL2_deg_split : ∀ u ∈ L2,
      (G.neighborFinset u ∩ L1).card + (G.neighborFinset u ∩ L2).card +
        (G.neighborFinset u ∩ L3).card = G.degree u := by
    intro u hu
    have hu6 : u ∉ S6 := (mem_sdiff.mp (mem_filter.mp hu).1).2
    have hdisjT := hno_T u hu6
    have hunion : (G.neighborFinset u ∩ L1) ∪ (G.neighborFinset u ∩ L2) ∪ (G.neighborFinset u ∩ L3) =
        G.neighborFinset u := by
      ext v
      simp only [mem_union, mem_inter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv
        by_cases hv1 : v ∈ L1
        · exact Or.inl (Or.inl ⟨hv, hv1⟩)
        · by_cases hv2 : v ∈ L2
          · exact Or.inl (Or.inr ⟨hv, hv2⟩)
          · refine Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_univ v, ?_⟩⟩
            intro hv62
            rcases mem_union.mp hv62 with hv6 | hv2'
            · rcases mem_union.mp hv6 with hvT | hv1'
              · exact Finset.disjoint_left.mp hdisjT hv hvT
              · exact hv1 hv1'
            · exact hv2 hv2'
    have hd12 : Disjoint (G.neighborFinset u ∩ L1) (G.neighborFinset u ∩ L2) :=
      hL12.mono inter_subset_right inter_subset_right
    have hd13 : Disjoint (G.neighborFinset u ∩ L1) (G.neighborFinset u ∩ L3) :=
      hL13.mono inter_subset_right inter_subset_right
    have hd23 : Disjoint (G.neighborFinset u ∩ L2) (G.neighborFinset u ∩ L3) :=
      hL23.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hd12,
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
      hunion, card_neighborFinset_eq_degree]
  have hL3_ge_sum : ∑ u ∈ L2, (G.neighborFinset u ∩ L3).card ≤ L3.card := by
    rw [double_count_adj G L2 L3]
    calc ∑ z ∈ L3, (G.neighborFinset z ∩ L2).card
        ≤ ∑ _z ∈ L3, 1 := sum_le_sum fun z hz => hdegL2_le1 z (mem_union_right _ hz)
      _ = L3.card := by rw [sum_const, smul_eq_mul, mul_one]
  have he12 : 6 ≤ ∑ u ∈ L2, (G.neighborFinset u ∩ L1).card := by
    rw [double_count_adj G L2 L1]
    calc 6 = L1.card * 2 := by rw [hL1_card]
      _ = ∑ _p ∈ L1, 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ L1, (G.neighborFinset p ∩ L2).card := sum_le_sum hL1_deg_L2
  have hlow_L2 : ∀ u ∈ L2 \ H2, (G.neighborFinset u ∩ L1).card = 1 ∧ 1 ≤ (G.neighborFinset u ∩ L3).card := by
    intro u hu
    have hu2 : u ∈ L2 := (mem_sdiff.mp hu).1
    have hu_notH : u ∉ H2 := (mem_sdiff.mp hu).2
    have hpos : 0 < (G.neighborFinset u ∩ L1).card := card_pos.mpr (mem_filter.mp hu2).2
    have hle1 : (G.neighborFinset u ∩ L1).card ≤ 1 := by
      by_contra h
      exact hu_notH (mem_filter.mpr ⟨hu2, by omega⟩)
    have h1 : (G.neighborFinset u ∩ L1).card = 1 := by omega
    have hdeg2 := hdegL2_le1 u (mem_union_left _ hu2)
    have hsp := hL2_deg_split u hu2
    have hmin_u := hmin u
    exact ⟨h1, by omega⟩
  by_cases hH0 : H2.card = 0
  · have hH_emp : H2 = ∅ := card_eq_zero.mp hH0
    have hL2_ge6 : 6 ≤ L2.card := by
      have hsum1 : ∑ u ∈ L2, (G.neighborFinset u ∩ L1).card = L2.card := by
        have h1 : ∀ u ∈ L2, (G.neighborFinset u ∩ L1).card = 1 := fun u hu =>
          (hlow_L2 u (by rw [hH_emp]; exact mem_sdiff.mpr ⟨hu, notMem_empty u⟩)).1
        rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
      omega
    have hL3_ge_L2 : L2.card ≤ L3.card := by
      calc L2.card = ∑ _u ∈ L2, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ u ∈ L2, (G.neighborFinset u ∩ L3).card := sum_le_sum fun u hu =>
            (hlow_L2 u (by rw [hH_emp]; exact mem_sdiff.mpr ⟨hu, notMem_empty u⟩)).2
        _ ≤ L3.card := hL3_ge_sum
    omega
  ·
    have hH1 : H2.card = 1 := by omega
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp hH1
    have hxH : x ∈ H2 := by rw [hx_eq]; exact mem_singleton_self x
    have hx2 : x ∈ L2 := (mem_filter.mp hxH).1
    have hxd1_ge2 : 2 ≤ (G.neighborFinset x ∩ L1).card := (mem_filter.mp hxH).2
    have hxd1_le3 : (G.neighborFinset x ∩ L1).card ≤ 3 := by
      rw [← hL1_card]; exact card_le_card inter_subset_right
    have hL2_split_H : L2 = insert x (L2 \ H2) := by
      rw [hx_eq]
      ext u; simp only [mem_insert, mem_sdiff, mem_singleton]
      by_cases h : u = x
      · subst h; simp [hx2]
      · simp [h]
    have hx_not_rem : x ∉ L2 \ H2 := by rw [hx_eq]; simp
    have hrem_card : (L2 \ H2).card + 1 = L2.card := by
      have h := card_sdiff_add_card_eq_card (filter_subset (fun v => 2 ≤ (G.neighborFinset v ∩ L1).card) L2)
      rw [hH1] at h; exact h
    have hsum_d1 : ∑ u ∈ L2, (G.neighborFinset u ∩ L1).card =
        (G.neighborFinset x ∩ L1).card + (L2 \ H2).card := by
      conv_lhs => rw [hL2_split_H]
      rw [Finset.sum_insert hx_not_rem,
        sum_congr rfl (fun u hu => (hlow_L2 u hu).1),
        sum_const, smul_eq_mul, mul_one]
    have hL3_ge_rem : (L2 \ H2).card ≤ L3.card := by
      calc (L2 \ H2).card = ∑ _u ∈ L2 \ H2, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ u ∈ L2 \ H2, (G.neighborFinset u ∩ L3).card := sum_le_sum fun u hu => (hlow_L2 u hu).2
        _ ≤ ∑ u ∈ L2, (G.neighborFinset u ∩ L3).card := sum_le_sum_of_subset sdiff_subset
        _ ≤ L3.card := hL3_ge_sum
    by_cases hL2_ge6 : 6 ≤ L2.card
    · omega
    · by_cases hxd1_2 : (G.neighborFinset x ∩ L1).card = 2
      ·
        have hL2_5 : L2.card = 5 := by omega
        have heven := even_sum_inter_card G L2
        have hsum_le5 : ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card ≤ 5 := by
          calc ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card
              ≤ ∑ _u ∈ L2, 1 := sum_le_sum fun u hu => hdegL2_le1 u (mem_union_left _ hu)
            _ = L2.card := by rw [sum_const, smul_eq_mul, mul_one]
            _ = 5 := hL2_5
        have hsum_le4 : ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card ≤ 4 := by
          rcases heven with ⟨k, hk⟩
          omega
        have hsum_all : ∑ u ∈ L2, (G.neighborFinset u ∩ L1).card +
            ∑ u ∈ L2, (G.neighborFinset u ∩ L2).card +
            ∑ u ∈ L2, (G.neighborFinset u ∩ L3).card ≥ 15 := by
          rw [← sum_add_distrib, ← sum_add_distrib]
          calc 15 = L2.card * 3 := by rw [hL2_5]
            _ = ∑ _u ∈ L2, 3 := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ L2, G.degree u := sum_le_sum fun u _ => hmin u
            _ = ∑ u ∈ L2, ((G.neighborFinset u ∩ L1).card + (G.neighborFinset u ∩ L2).card +
                  (G.neighborFinset u ∩ L3).card) := sum_congr rfl fun u hu => (hL2_deg_split u hu).symm
        omega
      ·
        have hxd1_3 : (G.neighborFinset x ∩ L1).card = 3 := by omega
        by_cases hL2_5 : 5 ≤ L2.card
        ·
          omega
        ·
          have hL2_4 : L2.card = 4 := by omega
          have hrem_3 : (L2 \ H2).card = 3 := by omega
          have hx_all_L1 : L1 ⊆ G.neighborFinset x := by
            have heq : G.neighborFinset x ∩ L1 = L1 :=
              eq_of_subset_of_card_le inter_subset_right (by rw [hL1_card, hxd1_3])
            intro p hp
            exact (mem_inter.mp (heq ▸ hp)).1
          have hp_rem_ge1 : ∀ p ∈ L1, 1 ≤ (G.neighborFinset p ∩ (L2 \ H2)).card := by
            intro p hp
            have hge2 := hL1_deg_L2 p hp
            have heq : G.neighborFinset p ∩ (L2 \ H2) = (G.neighborFinset p ∩ L2).erase x := by
              rw [hx_eq]
              ext u
              simp only [mem_inter, mem_sdiff, mem_erase, mem_singleton]
              tauto
            rw [heq, card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G p x).2 ((mem_neighborFinset G x p).1 (hx_all_L1 hp)).symm, hx2⟩)]
            omega
          have hp_rem_eq1 : ∀ p ∈ L1, (G.neighborFinset p ∩ (L2 \ H2)).card = 1 := by
            have hsum_eq : ∑ p ∈ L1, (G.neighborFinset p ∩ (L2 \ H2)).card = 3 := by
              rw [double_count_adj G L1 (L2 \ H2),
                sum_congr rfl (fun u hu => (hlow_L2 u hu).1),
                sum_const, smul_eq_mul, mul_one, hrem_3]
            intro p hp
            by_contra hne
            have hge2 : 2 ≤ (G.neighborFinset p ∩ (L2 \ H2)).card := by
              have := hp_rem_ge1 p hp; omega
            have hsum_ge4 : 4 ≤ ∑ q ∈ L1, (G.neighborFinset q ∩ (L2 \ H2)).card := by
              rw [← Finset.add_sum_erase _ _ hp]
              have hrest : (L1.erase p).card ≤ ∑ q ∈ L1.erase p, (G.neighborFinset q ∩ (L2 \ H2)).card := by
                calc (L1.erase p).card = ∑ _q ∈ L1.erase p, 1 := by rw [sum_const, smul_eq_mul, mul_one]
                  _ ≤ ∑ q ∈ L1.erase p, (G.neighborFinset q ∩ (L2 \ H2)).card :=
                      sum_le_sum fun q hq => hp_rem_ge1 q (mem_of_mem_erase hq)
              rw [card_erase_of_mem hp, hL1_card] at hrest
              omega
            omega
          have hrem_indep : ∀ u ∈ L2 \ H2, ∀ v ∈ L2 \ H2, ¬ G.Adj u v := by
            intro u hu v hv euv
            have hu2 : u ∈ L2 := (mem_sdiff.mp hu).1
            have hv2 : v ∈ L2 := (mem_sdiff.mp hv).1
            obtain ⟨p, hp⟩ := (mem_filter.mp hu2).2
            obtain ⟨q, hq⟩ := (mem_filter.mp hv2).2
            have hp1 : p ∈ L1 := (mem_inter.mp hp).2
            have hq1 : q ∈ L1 := (mem_inter.mp hq).2
            have eup : G.Adj u p := (mem_neighborFinset G u p).1 (mem_inter.mp hp).1
            have evq : G.Adj v q := (mem_neighborFinset G v q).1 (mem_inter.mp hq).1
            have hpq : p ≠ q := by
              intro he; subst he
              have hu_p : u ∈ G.neighborFinset p ∩ (L2 \ H2) :=
                mem_inter.mpr ⟨(mem_neighborFinset G p u).2 eup.symm, hu⟩
              have hv_p : v ∈ G.neighborFinset p ∩ (L2 \ H2) :=
                mem_inter.mpr ⟨(mem_neighborFinset G p v).2 evq.symm, hv⟩
              exact euv.ne (card_le_one.mp (by rw [hp_rem_eq1 p hp1]) u hu_p v hv_p)
            have hr'_ex : ((L1.erase p).erase q).Nonempty := by
              rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq1⟩),
                card_erase_of_mem hp1, hL1_card]
              omega
            obtain ⟨r', hr'⟩ := hr'_ex
            have hrq : r' ≠ q := (mem_erase.mp hr').1
            have hrp : r' ≠ p := (mem_erase.mp (mem_erase.mp hr').2).1
            have hr1 : r' ∈ L1 := (mem_erase.mp (mem_erase.mp hr').2).2
            obtain ⟨tp, tr', _, htp, htr', _, htpr, _, _, etpp, etrr, _, _⟩ := hL1_pair_path hp1 hr1 hrp.symm
            have etr_tp : G.Adj tr' tp := by
              simp only [T, mem_insert, mem_singleton] at htp htr'
              rcases htp with rfl | rfl | rfl <;> rcases htr' with rfl | rfl | rfl
              · exact absurd rfl htpr
              · exact eab.symm
              · exact eca
              · exact eab
              · exact absurd rfl htpr
              · exact ebc.symm
              · exact eca.symm
              · exact ebc
              · exact absurd rfl htpr
            have hux : u ≠ x := fun h => hx_not_rem (h ▸ hu)
            have hvx : v ≠ x := fun h => hx_not_rem (h ▸ hv)
            have exq : G.Adj x q := (mem_neighborFinset G x q).1 (hx_all_L1 hq1)
            have exr : G.Adj x r' := (mem_neighborFinset G x r').1 (hx_all_L1 hr1)
            have hnd : [p, u, v, q, x, r', tr', tp].Nodup := by
              simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
                not_or, not_false_eq_true, and_true, or_false]
              exact ⟨⟨ne_of_disj hL12 hp1 hu2, ne_of_disj hL12 hp1 hv2, hpq, ne_of_disj hL12 hp1 hx2,
                  hrp.symm, (ne_of_disj hTL1 htr' hp1).symm, (ne_of_disj hTL1 htp hp1).symm⟩,
                ⟨euv.ne, (ne_of_disj hL12 hq1 hu2).symm, hux, (ne_of_disj hL12 hr1 hu2).symm,
                  (ne_of_disj hTL2 htr' hu2).symm, (ne_of_disj hTL2 htp hu2).symm⟩,
                ⟨(ne_of_disj hL12 hq1 hv2).symm, hvx, (ne_of_disj hL12 hr1 hv2).symm,
                  (ne_of_disj hTL2 htr' hv2).symm, (ne_of_disj hTL2 htp hv2).symm⟩,
                ⟨ne_of_disj hL12 hq1 hx2, hrq.symm, (ne_of_disj hTL1 htr' hq1).symm,
                  (ne_of_disj hTL1 htp hq1).symm⟩,
                ⟨(ne_of_disj hL12 hr1 hx2).symm, (ne_of_disj hTL2 htr' hx2).symm,
                  (ne_of_disj hTL2 htp hx2).symm⟩,
                ⟨(ne_of_disj hTL1 htr' hr1).symm, (ne_of_disj hTL1 htp hr1).symm⟩, htpr.symm⟩
            exact no8 (cycle8 hnd etpp eup.symm euv evq exq.symm exr etrr.symm etr_tp)
          have hrem_deg2_le : ∑ u ∈ L2 \ H2, (G.neighborFinset u ∩ L2).card ≤ 1 := by
            have heq : ∀ u ∈ L2 \ H2, (G.neighborFinset u ∩ L2).card = (G.neighborFinset u ∩ H2).card := by
              intro u hu
              congr 1
              ext v
              simp only [mem_inter, mem_neighborFinset]
              constructor
              · rintro ⟨e, hv2⟩
                refine ⟨e, ?_⟩
                by_contra hv_notH
                exact hrem_indep u hu v (mem_sdiff.mpr ⟨hv2, hv_notH⟩) e
              · rintro ⟨e, hvH⟩
                exact ⟨e, (mem_filter.mp hvH).1⟩
            rw [sum_congr rfl heq, double_count_adj G (L2 \ H2) H2, hx_eq, Finset.sum_singleton]
            exact (card_le_card (inter_subset_inter_left sdiff_subset)).trans
              (hdegL2_le1 x (mem_union_left _ hx2))
          have hsum_rem : ∑ u ∈ L2 \ H2, (G.neighborFinset u ∩ L1).card +
              ∑ u ∈ L2 \ H2, (G.neighborFinset u ∩ L2).card +
              ∑ u ∈ L2 \ H2, (G.neighborFinset u ∩ L3).card ≥ 9 := by
            rw [← sum_add_distrib, ← sum_add_distrib]
            calc 9 = (L2 \ H2).card * 3 := by rw [hrem_3]
              _ = ∑ _u ∈ L2 \ H2, 3 := by rw [sum_const, smul_eq_mul]
              _ ≤ ∑ u ∈ L2 \ H2, G.degree u := sum_le_sum fun u _ => hmin u
              _ = ∑ u ∈ L2 \ H2, ((G.neighborFinset u ∩ L1).card + (G.neighborFinset u ∩ L2).card +
                    (G.neighborFinset u ∩ L3).card) :=
                  sum_congr rfl fun u hu => (hL2_deg_split u (mem_sdiff.mp hu).1).symm
          have hsum_rem_d1 : ∑ u ∈ L2 \ H2, (G.neighborFinset u ∩ L1).card = 3 := by
            rw [sum_congr rfl (fun u hu => (hlow_L2 u hu).1),
              sum_const, smul_eq_mul, mul_one, hrem_3]
          have hL3_ge5 : 5 ≤ L3.card := by
            have hle : ∑ u ∈ L2 \ H2, (G.neighborFinset u ∩ L3).card ≤ L3.card :=
              (sum_le_sum_of_subset sdiff_subset).trans hL3_ge_sum
            omega
          omega
private lemma tri_deg4_t1_twelve
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {c a b x y : V}
    (hNc : G.neighborFinset c = {a, b, x, y})
    (hnd1 : [a, b, x, y].Nodup)
    (hdeg1 : ∀ w ∈ G.neighborFinset c, G.degree w = 3)
    (eab : G.Adj a b) (hnxy : ¬ G.Adj x y) :
    12 ≤ Fintype.card V := by
  simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
    not_or, not_false_eq_true, and_true, or_false] at hnd1
  obtain ⟨⟨hab, hax, hay⟩, ⟨hbx, hby⟩, hxy⟩ := hnd1
  have eca : G.Adj c a := (mem_neighborFinset G c a).1 (by rw [hNc]; simp)
  have ecb : G.Adj c b := (mem_neighborFinset G c b).1 (by rw [hNc]; simp)
  have ecx : G.Adj c x := (mem_neighborFinset G c x).1 (by rw [hNc]; simp)
  have ecy : G.Adj c y := (mem_neighborFinset G c y).1 (by rw [hNc]; simp)
  have hda : G.degree a = 3 := hdeg1 a (by rw [hNc]; simp)
  have hdb : G.degree b = 3 := hdeg1 b (by rw [hNc]; simp)
  have hdx : G.degree x = 3 := hdeg1 x (by rw [hNc]; simp)
  have hdy : G.degree y = 3 := hdeg1 y (by rw [hNc]; simp)
  have hnax : ¬ G.Adj a x := fun e => by
    rcases no4_quad no4 ecb eab.symm e ecx.symm with hca | hbx'
    · exact eca.ne hca
    · exact hbx hbx'
  have hnay : ¬ G.Adj a y := fun e => by
    rcases no4_quad no4 ecb eab.symm e ecy.symm with hca | hby'
    · exact eca.ne hca
    · exact hby hby'
  have hnbx : ¬ G.Adj b x := fun e => by
    rcases no4_quad no4 eca eab e ecx.symm with hcb | hax'
    · exact ecb.ne hcb
    · exact hax hax'
  have hnby : ¬ G.Adj b y := fun e => by
    rcases no4_quad no4 eca eab e ecy.symm with hcb | hay'
    · exact ecb.ne hcb
    · exact hay hay'
  have ext1 : ∀ {w t : V}, G.Adj c w → G.Adj c t → G.Adj w t → G.degree w = 3 →
      ∃ r : V, G.Adj w r ∧ r ≠ c ∧ r ≠ t ∧ G.neighborFinset w = {c, t, r} := by
    intro w t ecw ect ewt hdw
    have hc_in : c ∈ G.neighborFinset w := (mem_neighborFinset G w c).2 ecw.symm
    have ht_in : t ∈ (G.neighborFinset w).erase c :=
      mem_erase.mpr ⟨ect.ne.symm, (mem_neighborFinset G w t).2 ewt⟩
    have hc1 : (((G.neighborFinset w).erase c).erase t).card = 1 := by
      rw [card_erase_of_mem ht_in, card_erase_of_mem hc_in, card_neighborFinset_eq_degree, hdw]
    obtain ⟨r, hr⟩ := card_eq_one.mp hc1
    have hr_m : r ∈ ((G.neighborFinset w).erase c).erase t := by rw [hr]; exact mem_singleton_self r
    exact ⟨r, (mem_neighborFinset G w r).1 (mem_erase.mp (mem_erase.mp hr_m).2).2,
      (mem_erase.mp (mem_erase.mp hr_m).2).1, (mem_erase.mp hr_m).1,
      by rw [← insert_erase hc_in, ← insert_erase ht_in, hr]⟩
  obtain ⟨p, eap, hpc, hpb, hNa⟩ := ext1 eca ecb eab hda
  obtain ⟨q, ebq, hqc, hqa, hNb⟩ := ext1 ecb eca eab.symm hdb
  have ext2 : ∀ {w : V}, G.Adj c w → G.degree w = 3 →
      ∃ u1 u2 : V, u1 ≠ u2 ∧ G.Adj w u1 ∧ G.Adj w u2 ∧ u1 ≠ c ∧ u2 ≠ c ∧
        G.neighborFinset w = {c, u1, u2} := by
    intro w ecw hdw
    have hc_in : c ∈ G.neighborFinset w := (mem_neighborFinset G w c).2 ecw.symm
    have hc2 : ((G.neighborFinset w).erase c).card = 2 := by
      rw [card_erase_of_mem hc_in, card_neighborFinset_eq_degree, hdw]
    obtain ⟨u1, u2, hu12, hEq⟩ := card_eq_two.mp hc2
    have h1 : u1 ∈ (G.neighborFinset w).erase c := by rw [hEq]; simp
    have h2 : u2 ∈ (G.neighborFinset w).erase c := by rw [hEq]; simp
    exact ⟨u1, u2, hu12, (mem_neighborFinset G w u1).1 (mem_erase.mp h1).2,
      (mem_neighborFinset G w u2).1 (mem_erase.mp h2).2,
      (mem_erase.mp h1).1, (mem_erase.mp h2).1,
      by rw [← insert_erase hc_in, hEq]⟩
  obtain ⟨u1, u2, hu12, exu1, exu2, hu1c, hu2c, hNx⟩ := ext2 ecx hdx
  obtain ⟨v1, v2, hv12, eyv1, eyv2, hv1c, hv2c, hNy⟩ := ext2 ecy hdy
  have hno_cross : ∀ {w1 w2 z : V}, G.Adj c w1 → G.Adj c w2 → w1 ≠ w2 →
      G.Adj w1 z → z ≠ c → ¬ G.Adj w2 z := by
    intro w1 w2 z ecw1 ecw2 hw12 ew1z hzc ew2z
    rcases no4_quad no4 ecw1 ew1z ew2z.symm ecw2.symm with hcz | hw
    · exact hzc hcz.symm
    · exact hw12 hw
  have hnot_N1 : ∀ {w z : V}, G.Adj c w → G.Adj w z → z ≠ c →
      (∀ t ∈ G.neighborFinset c, G.Adj w t → z ≠ t) →
      z ∉ ({c, a, b, x, y} : Finset V) := by
    intro w z ecw ewz hzc hnot_adj hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with hz | hz | hz | hz | hz
    · exact hzc hz
    · exact hnot_adj a (by rw [hNc]; simp) (hz ▸ ewz) hz
    · exact hnot_adj b (by rw [hNc]; simp) (hz ▸ ewz) hz
    · exact hnot_adj x (by rw [hNc]; simp) (hz ▸ ewz) hz
    · exact hnot_adj y (by rw [hNc]; simp) (hz ▸ ewz) hz
  have hp_out : p ∉ ({c, a, b, x, y} : Finset V) := by
    refine hnot_N1 eca eap hpc ?_
    intro t ht eat he; subst he
    rw [hNc] at ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact eap.ne rfl
    · exact hpb rfl
    · exact hnax eat
    · exact hnay eat
  have hq_out : q ∉ ({c, a, b, x, y} : Finset V) := by
    refine hnot_N1 ecb ebq hqc ?_
    intro t ht ebt he; subst he
    rw [hNc] at ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hqa rfl
    · exact ebq.ne rfl
    · exact hnbx ebt
    · exact hnby ebt
  have hu1_out : u1 ∉ ({c, a, b, x, y} : Finset V) := by
    refine hnot_N1 ecx exu1 hu1c ?_
    intro t ht ext he; subst he
    rw [hNc] at ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hnax ext.symm
    · exact hnbx ext.symm
    · exact exu1.ne rfl
    · exact hnxy ext
  have hu2_out : u2 ∉ ({c, a, b, x, y} : Finset V) := by
    refine hnot_N1 ecx exu2 hu2c ?_
    intro t ht ext he; subst he
    rw [hNc] at ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hnax ext.symm
    · exact hnbx ext.symm
    · exact exu2.ne rfl
    · exact hnxy ext
  have hv1_out : v1 ∉ ({c, a, b, x, y} : Finset V) := by
    refine hnot_N1 ecy eyv1 hv1c ?_
    intro t ht eyt he; subst he
    rw [hNc] at ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hnay eyt.symm
    · exact hnby eyt.symm
    · exact hnxy eyt.symm
    · exact eyv1.ne rfl
  have hv2_out : v2 ∉ ({c, a, b, x, y} : Finset V) := by
    refine hnot_N1 ecy eyv2 hv2c ?_
    intro t ht eyt he; subst he
    rw [hNc] at ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hnay eyt.symm
    · exact hnby eyt.symm
    · exact hnxy eyt.symm
    · exact eyv2.ne rfl
  have hpq : p ≠ q := fun h => hno_cross eca ecb hab eap hpc (h ▸ ebq)
  have hpu1 : p ≠ u1 := fun h => hno_cross eca ecx hax eap hpc (h ▸ exu1)
  have hpu2 : p ≠ u2 := fun h => hno_cross eca ecx hax eap hpc (h ▸ exu2)
  have hpv1 : p ≠ v1 := fun h => hno_cross eca ecy hay eap hpc (h ▸ eyv1)
  have hpv2 : p ≠ v2 := fun h => hno_cross eca ecy hay eap hpc (h ▸ eyv2)
  have hqu1 : q ≠ u1 := fun h => hno_cross ecb ecx hbx ebq hqc (h ▸ exu1)
  have hqu2 : q ≠ u2 := fun h => hno_cross ecb ecx hbx ebq hqc (h ▸ exu2)
  have hqv1 : q ≠ v1 := fun h => hno_cross ecb ecy hby ebq hqc (h ▸ eyv1)
  have hqv2 : q ≠ v2 := fun h => hno_cross ecb ecy hby ebq hqc (h ▸ eyv2)
  have hu1v1 : u1 ≠ v1 := fun h => hno_cross ecx ecy hxy exu1 hu1c (h ▸ eyv1)
  have hu1v2 : u1 ≠ v2 := fun h => hno_cross ecx ecy hxy exu1 hu1c (h ▸ eyv2)
  have hu2v1 : u2 ≠ v1 := fun h => hno_cross ecx ecy hxy exu2 hu2c (h ▸ eyv1)
  have hu2v2 : u2 ≠ v2 := fun h => hno_cross ecx ecy hxy exu2 hu2c (h ▸ eyv2)
  have hnpq : ¬ G.Adj p q := fun e => by
    rcases no4_quad no4 eab ebq e.symm eap.symm with haq | hbp
    · exact hqa haq.symm
    · exact hpb hbp.symm
  let B1 : Finset V := {c, a, b, x, y}
  let L2 : Finset V := {p, q, u1, u2, v1, v2}
  let B2 : Finset V := B1 ∪ L2
  have hB1_card : B1.card = 5 := by
    simp only [B1]
    rw [card_insert_of_notMem (by simp [eca.ne, ecb.ne, ecx.ne, ecy.ne]),
      card_insert_of_notMem (by simp [hab, hax, hay]),
      card_insert_of_notMem (by simp [hbx, hby]),
      card_insert_of_notMem (by simp [hxy]), card_singleton]
  have hL2_card : L2.card = 6 := by
    simp only [L2]
    rw [card_insert_of_notMem (by simp [hpq, hpu1, hpu2, hpv1, hpv2]),
      card_insert_of_notMem (by simp [hqu1, hqu2, hqv1, hqv2]),
      card_insert_of_notMem (by simp [hu12, hu1v1, hu1v2]),
      card_insert_of_notMem (by simp [hu2v1, hu2v2]),
      card_insert_of_notMem (by simp [hv12]), card_singleton]
  have hB1L2 : Disjoint B1 L2 := by
    rw [Finset.disjoint_right]
    intro z hz
    simp only [L2, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp_out
    · exact hq_out
    · exact hu1_out
    · exact hu2_out
    · exact hv1_out
    · exact hv2_out
  have hB2_card : B2.card = 11 := by
    rw [card_union_of_disjoint hB1L2, hB1_card, hL2_card]
  by_contra hlt
  have hle11 : Fintype.card V ≤ 11 := by omega
  have hB2_univ : B2 = Finset.univ :=
    eq_of_subset_of_card_le (subset_univ B2) (by rw [card_univ, hB2_card]; exact hle11)
  have hhit_uv : ∀ {z t1 t2 : V},
      (z = p ∧ t1 = a ∧ t2 = b) ∨ (z = q ∧ t1 = b ∧ t2 = a) →
      (∃ u ∈ ({u1, u2} : Finset V), G.Adj z u) ∧ (∃ v ∈ ({v1, v2} : Finset V), G.Adj z v) := by
    intro z t1 t2 hcase
    have hsub : (G.neighborFinset z).erase t1 ⊆ {u1, u2, v1, v2} := by
      intro w hw
      have hwt1 : w ≠ t1 := (mem_erase.mp hw).1
      have ezw : G.Adj z w := (mem_neighborFinset G z w).1 (mem_erase.mp hw).2
      have hwB2 : w ∈ B2 := by rw [hB2_univ]; exact mem_univ w
      rcases hcase with ⟨hz, ht1, _⟩ | ⟨hz, ht1, _⟩
      · rw [hz] at ezw; rw [ht1] at hwt1
        simp only [B2, B1, L2, mem_union, mem_insert, mem_singleton] at hwB2
        rcases hwB2 with (hw | hw | hw | hw | hw) | (hw | hw | hw | hw | hw | hw)
        · rw [hw] at ezw
          exact absurd ((mem_neighborFinset G c p).2 ezw.symm)
            (by rw [hNc]; intro h; exact hp_out (mem_insert_of_mem h))
        · exact absurd hw hwt1
        · rw [hw] at ezw; exact absurd ezw.symm (hno_cross eca ecb hab eap hpc)
        · rw [hw] at ezw; exact absurd ezw.symm (hno_cross eca ecx hax eap hpc)
        · rw [hw] at ezw; exact absurd ezw.symm (hno_cross eca ecy hay eap hpc)
        · rw [hw] at ezw; exact absurd ezw (G.loopless.irrefl p)
        · rw [hw] at ezw; exact absurd ezw hnpq
        · simp [hw]
        · simp [hw]
        · simp [hw]
        · simp [hw]
      · rw [hz] at ezw; rw [ht1] at hwt1
        simp only [B2, B1, L2, mem_union, mem_insert, mem_singleton] at hwB2
        rcases hwB2 with (hw | hw | hw | hw | hw) | (hw | hw | hw | hw | hw | hw)
        · rw [hw] at ezw
          exact absurd ((mem_neighborFinset G c q).2 ezw.symm)
            (by rw [hNc]; intro h; exact hq_out (mem_insert_of_mem h))
        · rw [hw] at ezw; exact absurd ezw.symm (hno_cross ecb eca (Ne.symm hab) ebq hqc)
        · exact absurd hw hwt1
        · rw [hw] at ezw; exact absurd ezw.symm (hno_cross ecb ecx hbx ebq hqc)
        · rw [hw] at ezw; exact absurd ezw.symm (hno_cross ecb ecy hby ebq hqc)
        · rw [hw] at ezw; exact absurd ezw.symm hnpq
        · rw [hw] at ezw; exact absurd ezw (G.loopless.irrefl q)
        · simp [hw]
        · simp [hw]
        · simp [hw]
        · simp [hw]
    have hcard_ge2 : 2 ≤ ((G.neighborFinset z).erase t1).card := by
      have ezt1 : G.Adj z t1 := by
        rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact eap.symm
        · exact ebq.symm
      rw [card_erase_of_mem ((mem_neighborFinset G z t1).2 ezt1), card_neighborFinset_eq_degree]
      have := hmin z; omega
    have hz_not_x : z ≠ x := by
      rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact fun h => hp_out (by simp [h])
      · exact fun h => hq_out (by simp [h])
    have hz_not_y : z ≠ y := by
      rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact fun h => hp_out (by simp [h])
      · exact fun h => hq_out (by simp [h])
    have hU_le1 : ((G.neighborFinset z).erase t1 ∩ {u1, u2}).card ≤ 1 := by
      rw [card_le_one]
      intro w1 hw1 w2 hw2
      by_contra hw12
      have ew1 : G.Adj z w1 := (mem_neighborFinset G z w1).1 (mem_erase.mp (mem_inter.mp hw1).1).2
      have ew2 : G.Adj z w2 := (mem_neighborFinset G z w2).1 (mem_erase.mp (mem_inter.mp hw2).1).2
      have exw1 : G.Adj x w1 := by
        have hm := (mem_inter.mp hw1).2; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      have exw2 : G.Adj x w2 := by
        have hm := (mem_inter.mp hw2).2; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      rcases no4_quad no4 exw1 ew1.symm ew2 exw2.symm with hxz | hww
      · exact hz_not_x hxz.symm
      · exact hw12 hww
    have hV_le1 : ((G.neighborFinset z).erase t1 ∩ {v1, v2}).card ≤ 1 := by
      rw [card_le_one]
      intro w1 hw1 w2 hw2
      by_contra hw12
      have ew1 : G.Adj z w1 := (mem_neighborFinset G z w1).1 (mem_erase.mp (mem_inter.mp hw1).1).2
      have ew2 : G.Adj z w2 := (mem_neighborFinset G z w2).1 (mem_erase.mp (mem_inter.mp hw2).1).2
      have eyw1 : G.Adj y w1 := by
        have hm := (mem_inter.mp hw1).2; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      have eyw2 : G.Adj y w2 := by
        have hm := (mem_inter.mp hw2).2; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      rcases no4_quad no4 eyw1 ew1.symm ew2 eyw2.symm with hyz | hww
      · exact hz_not_y hyz.symm
      · exact hw12 hww
    have hunion : ((G.neighborFinset z).erase t1 ∩ {u1, u2}) ∪
        ((G.neighborFinset z).erase t1 ∩ {v1, v2}) = (G.neighborFinset z).erase t1 := by
      ext w
      simp only [mem_union, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw
        have hm := hsub hw
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hw, Or.inl rfl⟩
        · exact Or.inl ⟨hw, Or.inr rfl⟩
        · exact Or.inr ⟨hw, Or.inl rfl⟩
        · exact Or.inr ⟨hw, Or.inr rfl⟩
    have hcard_le : ((G.neighborFinset z).erase t1).card ≤
        ((G.neighborFinset z).erase t1 ∩ {u1, u2}).card +
        ((G.neighborFinset z).erase t1 ∩ {v1, v2}).card := by
      calc ((G.neighborFinset z).erase t1).card
          = (((G.neighborFinset z).erase t1 ∩ {u1, u2}) ∪
              ((G.neighborFinset z).erase t1 ∩ {v1, v2})).card := by rw [hunion]
        _ ≤ _ := card_union_le _ _
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset z).erase t1 ∩ {u1, u2}).card)
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset z).erase t1 ∩ {v1, v2}).card)
    exact ⟨⟨u, (mem_inter.mp hu).2, (mem_neighborFinset G z u).1 (mem_erase.mp (mem_inter.mp hu).1).2⟩,
      ⟨v, (mem_inter.mp hv).2, (mem_neighborFinset G z v).1 (mem_erase.mp (mem_inter.mp hv).1).2⟩⟩
  obtain ⟨⟨up, hup_m, epup⟩, ⟨vp, hvp_m, epvp⟩⟩ := hhit_uv (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨⟨uq, huq_m, equq⟩, ⟨vq, hvq_m, eqvq⟩⟩ := hhit_uv (Or.inr ⟨rfl, rfl, rfl⟩)
  have hup_out : up ∉ B1 := by
    simp only [mem_insert, mem_singleton] at hup_m
    rcases hup_m with rfl | rfl <;> assumption
  have huq_out : uq ∉ B1 := by
    simp only [mem_insert, mem_singleton] at huq_m
    rcases huq_m with rfl | rfl <;> assumption
  have hvp_out : vp ∉ B1 := by
    simp only [mem_insert, mem_singleton] at hvp_m
    rcases hvp_m with rfl | rfl <;> assumption
  have hvq_out : vq ∉ B1 := by
    simp only [mem_insert, mem_singleton] at hvq_m
    rcases hvq_m with rfl | rfl <;> assumption
  have hup_ne_vp : up ≠ vp := by
    simp only [mem_insert, mem_singleton] at hup_m hvp_m
    rcases hup_m with rfl | rfl <;> rcases hvp_m with rfl | rfl <;> assumption
  have hup_ne_p : up ≠ p := epup.ne.symm
  have hup_ne_q : up ≠ q := by
    simp only [mem_insert, mem_singleton] at hup_m
    rcases hup_m with rfl | rfl
    · exact hqu1.symm
    · exact hqu2.symm
  have huq_ne_p : uq ≠ p := by
    simp only [mem_insert, mem_singleton] at huq_m
    rcases huq_m with rfl | rfl
    · exact hpu1.symm
    · exact hpu2.symm
  have huq_ne_q : uq ≠ q := equq.ne.symm
  have hvp_ne_p : vp ≠ p := epvp.ne.symm
  have hvp_ne_q : vp ≠ q := by
    simp only [mem_insert, mem_singleton] at hvp_m
    rcases hvp_m with rfl | rfl
    · exact hqv1.symm
    · exact hqv2.symm
  have hvq_ne_p : vq ≠ p := by
    simp only [mem_insert, mem_singleton] at hvq_m
    rcases hvq_m with rfl | rfl
    · exact hpv1.symm
    · exact hpv2.symm
  have hvq_ne_q : vq ≠ q := eqvq.ne.symm
  have exup : G.Adj x up := by
    simp only [mem_insert, mem_singleton] at hup_m
    rcases hup_m with rfl | rfl <;> assumption
  have exuq : G.Adj x uq := by
    simp only [mem_insert, mem_singleton] at huq_m
    rcases huq_m with rfl | rfl <;> assumption
  have eyvp : G.Adj y vp := by
    simp only [mem_insert, mem_singleton] at hvp_m
    rcases hvp_m with rfl | rfl <;> assumption
  have eyvq : G.Adj y vq := by
    simp only [mem_insert, mem_singleton] at hvq_m
    rcases hvq_m with rfl | rfl <;> assumption
  by_cases hu : up ≠ uq
  · have hnd : [a, p, up, x, uq, q, b, c].Nodup := by
      simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨fun h => hp_out (by simp [h.symm]), fun h => hup_out (by simp [B1, h.symm]),
          hax, fun h => huq_out (by simp [B1, h.symm]), fun h => hq_out (by simp [h.symm]),
          hab, eca.ne.symm⟩,
        ⟨hup_ne_p.symm, fun h => hp_out (by simp [h]), huq_ne_p.symm, hpq,
          fun h => hp_out (by simp [h]), fun h => hp_out (by simp [h])⟩,
        ⟨fun h => hup_out (by simp [B1, h]), hu, hup_ne_q,
          fun h => hup_out (by simp [B1, h]), fun h => hup_out (by simp [B1, h])⟩,
        ⟨fun h => huq_out (by simp [B1, h.symm]), fun h => hq_out (by simp [h.symm]),
          Ne.symm hbx, ecx.ne.symm⟩,
        ⟨huq_ne_q, fun h => huq_out (by simp [B1, h]), fun h => huq_out (by simp [B1, h])⟩,
        ⟨fun h => hq_out (by simp [h]), fun h => hq_out (by simp [h])⟩, ecb.ne.symm⟩
    exact no8 (cycle8 hnd eca eap epup exup.symm exuq equq.symm ebq.symm ecb.symm)
  · by_cases hv : vp ≠ vq
    · have hnd : [a, p, vp, y, vq, q, b, c].Nodup := by
        simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨fun h => hp_out (by simp [h.symm]), fun h => hvp_out (by simp [B1, h.symm]),
            hay, fun h => hvq_out (by simp [B1, h.symm]), fun h => hq_out (by simp [h.symm]),
            hab, eca.ne.symm⟩,
          ⟨hvp_ne_p.symm, fun h => hp_out (by simp [h]), hvq_ne_p.symm, hpq,
            fun h => hp_out (by simp [h]), fun h => hp_out (by simp [h])⟩,
          ⟨fun h => hvp_out (by simp [B1, h]), hv, hvp_ne_q,
            fun h => hvp_out (by simp [B1, h]), fun h => hvp_out (by simp [B1, h])⟩,
          ⟨fun h => hvq_out (by simp [B1, h.symm]), fun h => hq_out (by simp [h.symm]),
            Ne.symm hby, ecy.ne.symm⟩,
          ⟨hvq_ne_q, fun h => hvq_out (by simp [B1, h]), fun h => hvq_out (by simp [B1, h])⟩,
          ⟨fun h => hq_out (by simp [h]), fun h => hq_out (by simp [h])⟩, ecb.ne.symm⟩
      exact no8 (cycle8 hnd eca eap epvp eyvp.symm eyvq eqvq.symm ebq.symm ecb.symm)
    · have hueq : up = uq := not_not.mp hu
      have hveq : vp = vq := not_not.mp hv
      subst hueq; subst hveq
      rcases no4_quad no4 epup equq.symm eqvq epvp.symm with hpq' | huv
      · exact hpq hpq'
      · exact hup_ne_vp huv
private lemma tri_deg4_t2_thirteen
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {c a1 b1 a2 b2 : V}
    (hNc : G.neighborFinset c = {a1, b1, a2, b2})
    (hnd1 : [a1, b1, a2, b2].Nodup)
    (hdeg1 : ∀ w ∈ G.neighborFinset c, G.degree w = 3)
    (e1 : G.Adj a1 b1) (e2 : G.Adj a2 b2) :
    13 ≤ Fintype.card V := by
  simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
    not_or, not_false_eq_true, and_true, or_false] at hnd1
  obtain ⟨⟨ha1b1, ha1a2, ha1b2⟩, ⟨hb1a2, hb1b2⟩, ha2b2⟩ := hnd1
  have eca1 : G.Adj c a1 := (mem_neighborFinset G c a1).1 (by rw [hNc]; simp)
  have ecb1 : G.Adj c b1 := (mem_neighborFinset G c b1).1 (by rw [hNc]; simp)
  have eca2 : G.Adj c a2 := (mem_neighborFinset G c a2).1 (by rw [hNc]; simp)
  have ecb2 : G.Adj c b2 := (mem_neighborFinset G c b2).1 (by rw [hNc]; simp)
  have hda1 : G.degree a1 = 3 := hdeg1 a1 (by rw [hNc]; simp)
  have hdb1 : G.degree b1 = 3 := hdeg1 b1 (by rw [hNc]; simp)
  have hda2 : G.degree a2 = 3 := hdeg1 a2 (by rw [hNc]; simp)
  have hdb2 : G.degree b2 = 3 := hdeg1 b2 (by rw [hNc]; simp)
  have hno_cross_N1 : ∀ {x y z : V}, G.Adj c x → G.Adj c y → G.Adj c z →
      G.Adj x y → z ≠ x → z ≠ y → ¬ G.Adj x z := by
    intro x y z ecx ecy ecz exy hzx hzy exz
    rcases no4_quad no4 ecy exy.symm exz ecz.symm with hcx | hyz
    · exact ecx.ne hcx
    · exact hzy hyz.symm
  have ext1 : ∀ {w t : V}, G.Adj c w → G.Adj c t → G.Adj w t → G.degree w = 3 →
      ∃ r : V, G.Adj w r ∧ r ≠ c ∧ r ≠ t ∧ G.neighborFinset w = {c, t, r} := by
    intro w t ecw ect ewt hdw
    have hc_in : c ∈ G.neighborFinset w := (mem_neighborFinset G w c).2 ecw.symm
    have ht_in : t ∈ (G.neighborFinset w).erase c :=
      mem_erase.mpr ⟨ect.ne.symm, (mem_neighborFinset G w t).2 ewt⟩
    have hc1 : (((G.neighborFinset w).erase c).erase t).card = 1 := by
      rw [card_erase_of_mem ht_in, card_erase_of_mem hc_in, card_neighborFinset_eq_degree, hdw]
    obtain ⟨r, hr⟩ := card_eq_one.mp hc1
    have hr_m : r ∈ ((G.neighborFinset w).erase c).erase t := by rw [hr]; exact mem_singleton_self r
    exact ⟨r, (mem_neighborFinset G w r).1 (mem_erase.mp (mem_erase.mp hr_m).2).2,
      (mem_erase.mp (mem_erase.mp hr_m).2).1, (mem_erase.mp hr_m).1,
      by rw [← insert_erase hc_in, ← insert_erase ht_in, hr]⟩
  obtain ⟨p1, ea1p1, hp1c, hp1b1, hNa1⟩ := ext1 eca1 ecb1 e1 hda1
  obtain ⟨q1, eb1q1, hq1c, hq1a1, hNb1⟩ := ext1 ecb1 eca1 e1.symm hdb1
  obtain ⟨p2, ea2p2, hp2c, hp2b2, hNa2⟩ := ext1 eca2 ecb2 e2 hda2
  obtain ⟨q2, eb2q2, hq2c, hq2a2, hNb2⟩ := ext1 ecb2 eca2 e2.symm hdb2
  have hno_cross : ∀ {w1 w2 z : V}, G.Adj c w1 → G.Adj c w2 → w1 ≠ w2 →
      G.Adj w1 z → z ≠ c → ¬ G.Adj w2 z := by
    intro w1 w2 z ecw1 ecw2 hw12 ew1z hzc ew2z
    rcases no4_quad no4 ecw1 ew1z ew2z.symm ecw2.symm with hcz | hw
    · exact hzc hcz.symm
    · exact hw12 hw
  have hp1_out : p1 ∉ ({c, a1, b1, a2, b2} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hp1c, ea1p1.ne.symm, hp1b1,
      fun h => hno_cross_N1 eca1 ecb1 eca2 e1 (Ne.symm ha1a2) (Ne.symm hb1a2) (h ▸ ea1p1),
      fun h => hno_cross_N1 eca1 ecb1 ecb2 e1 (Ne.symm ha1b2) (Ne.symm hb1b2) (h ▸ ea1p1)⟩
  have hq1_out : q1 ∉ ({c, a1, b1, a2, b2} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hq1c, hq1a1, eb1q1.ne.symm,
      fun h => hno_cross_N1 ecb1 eca1 eca2 e1.symm (Ne.symm hb1a2) (Ne.symm ha1a2) (h ▸ eb1q1),
      fun h => hno_cross_N1 ecb1 eca1 ecb2 e1.symm (Ne.symm hb1b2) (Ne.symm ha1b2) (h ▸ eb1q1)⟩
  have hp2_out : p2 ∉ ({c, a1, b1, a2, b2} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hp2c,
      fun h => hno_cross_N1 eca2 ecb2 eca1 e2 ha1a2 ha1b2 (h ▸ ea2p2),
      fun h => hno_cross_N1 eca2 ecb2 ecb1 e2 hb1a2 hb1b2 (h ▸ ea2p2),
      ea2p2.ne.symm, hp2b2⟩
  have hq2_out : q2 ∉ ({c, a1, b1, a2, b2} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hq2c,
      fun h => hno_cross_N1 ecb2 eca2 eca1 e2.symm ha1b2 ha1a2 (h ▸ eb2q2),
      fun h => hno_cross_N1 ecb2 eca2 ecb1 e2.symm hb1b2 hb1a2 (h ▸ eb2q2),
      hq2a2, eb2q2.ne.symm⟩
  have hp1q1 : p1 ≠ q1 := fun h => hno_cross eca1 ecb1 ha1b1 ea1p1 hp1c (h ▸ eb1q1)
  have hp1p2 : p1 ≠ p2 := fun h => hno_cross eca1 eca2 ha1a2 ea1p1 hp1c (h ▸ ea2p2)
  have hp1q2 : p1 ≠ q2 := fun h => hno_cross eca1 ecb2 ha1b2 ea1p1 hp1c (h ▸ eb2q2)
  have hq1p2 : q1 ≠ p2 := fun h => hno_cross ecb1 eca2 hb1a2 eb1q1 hq1c (h ▸ ea2p2)
  have hq1q2 : q1 ≠ q2 := fun h => hno_cross ecb1 ecb2 hb1b2 eb1q1 hq1c (h ▸ eb2q2)
  have hp2q2 : p2 ≠ q2 := fun h => hno_cross eca2 ecb2 ha2b2 ea2p2 hp2c (h ▸ eb2q2)
  have hnp1q1 : ¬ G.Adj p1 q1 := fun e => by
    rcases no4_quad no4 e1 eb1q1 e.symm ea1p1.symm with h1 | h2
    · exact hq1a1 h1.symm
    · exact hp1b1 h2.symm
  have hnp2q2 : ¬ G.Adj p2 q2 := fun e => by
    rcases no4_quad no4 e2 eb2q2 e.symm ea2p2.symm with h1 | h2
    · exact hq2a2 h1.symm
    · exact hp2b2 h2.symm
  let B1 : Finset V := {c, a1, b1, a2, b2}
  let L2 : Finset V := {p1, q1, p2, q2}
  let B2 : Finset V := B1 ∪ L2
  let L3 : Finset V := Finset.univ \ B2
  have hB1_card : B1.card = 5 := by
    simp only [B1]
    rw [card_insert_of_notMem (by simp [eca1.ne, ecb1.ne, eca2.ne, ecb2.ne]),
      card_insert_of_notMem (by simp [ha1b1, ha1a2, ha1b2]),
      card_insert_of_notMem (by simp [hb1a2, hb1b2]),
      card_insert_of_notMem (by simp [ha2b2]), card_singleton]
  have hL2_card : L2.card = 4 := by
    simp only [L2]
    rw [card_insert_of_notMem (by simp [hp1q1, hp1p2, hp1q2]),
      card_insert_of_notMem (by simp [hq1p2, hq1q2]),
      card_insert_of_notMem (by simp [hp2q2]), card_singleton]
  have hB1L2 : Disjoint B1 L2 := by
    rw [Finset.disjoint_right]
    intro z hz
    simp only [L2, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hB2_card : B2.card = 9 := by
    rw [card_union_of_disjoint hB1L2, hB1_card, hL2_card]
  have hcard_total : Fintype.card V = 9 + L3.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ B2)
    rw [hB2_card, card_univ] at h
    change L3.card + 9 = Fintype.card V at h
    omega
  have hL3_no_B1 : ∀ z ∈ L3, ∀ w ∈ B1, ¬ G.Adj z w := by
    intro z hz w hw ezw
    have hzB2 : z ∉ B2 := (mem_sdiff.mp hz).2
    simp only [B1, mem_insert, mem_singleton] at hw
    rcases hw with hw | hw | hw | hw | hw
    · rw [hw] at ezw
      have hm : z ∈ ({a1, b1, a2, b2} : Finset V) := by rw [← hNc]; exact (mem_neighborFinset G c z).2 ezw.symm
      exact hzB2 (mem_union_left _ (mem_insert_of_mem hm))
    · rw [hw] at ezw
      have hm : z ∈ ({c, b1, p1} : Finset V) := by rw [← hNa1]; exact (mem_neighborFinset G a1 z).2 ezw.symm
      simp only [mem_insert, mem_singleton] at hm
      exact hzB2 (by rcases hm with rfl | rfl | rfl <;> simp [B2, B1, L2])
    · rw [hw] at ezw
      have hm : z ∈ ({c, a1, q1} : Finset V) := by rw [← hNb1]; exact (mem_neighborFinset G b1 z).2 ezw.symm
      simp only [mem_insert, mem_singleton] at hm
      exact hzB2 (by rcases hm with rfl | rfl | rfl <;> simp [B2, B1, L2])
    · rw [hw] at ezw
      have hm : z ∈ ({c, b2, p2} : Finset V) := by rw [← hNa2]; exact (mem_neighborFinset G a2 z).2 ezw.symm
      simp only [mem_insert, mem_singleton] at hm
      exact hzB2 (by rcases hm with rfl | rfl | rfl <;> simp [B2, B1, L2])
    · rw [hw] at ezw
      have hm : z ∈ ({c, a2, q2} : Finset V) := by rw [← hNb2]; exact (mem_neighborFinset G b2 z).2 ezw.symm
      simp only [mem_insert, mem_singleton] at hm
      exact hzB2 (by rcases hm with rfl | rfl | rfl <;> simp [B2, B1, L2])
  let A : Finset V := L3.filter fun z => G.Adj z p1 ∨ G.Adj z q1
  let B : Finset V := L3.filter fun z => G.Adj z p2 ∨ G.Adj z q2
  let C : Finset V := L3 \ (A ∪ B)
  have hside1 : ∀ {z : V}, (G.Adj z p1 ∨ G.Adj z q1) →
      ∃ x1 y1 u1 : V, x1 ∈ ({a1, b1} : Finset V) ∧ y1 ∈ ({a1, b1} : Finset V) ∧
        u1 ∈ ({p1, q1} : Finset V) ∧ x1 ≠ y1 ∧
        G.Adj c y1 ∧ G.Adj y1 x1 ∧ G.Adj x1 u1 ∧ G.Adj u1 z := by
    intro z h
    rcases h with h1 | h1
    · exact ⟨a1, b1, p1, by simp, by simp, by simp, ha1b1, ecb1, e1.symm, ea1p1, h1.symm⟩
    · exact ⟨b1, a1, q1, by simp, by simp, by simp, Ne.symm ha1b1, eca1, e1, eb1q1, h1.symm⟩
  have hside2 : ∀ {z : V}, (G.Adj z p2 ∨ G.Adj z q2) →
      ∃ x2 y2 u2 : V, x2 ∈ ({a2, b2} : Finset V) ∧ y2 ∈ ({a2, b2} : Finset V) ∧
        u2 ∈ ({p2, q2} : Finset V) ∧ x2 ≠ y2 ∧
        G.Adj c y2 ∧ G.Adj y2 x2 ∧ G.Adj x2 u2 ∧ G.Adj u2 z := by
    intro z h
    rcases h with h2 | h2
    · exact ⟨a2, b2, p2, by simp, by simp, by simp, ha2b2, ecb2, e2.symm, ea2p2, h2.symm⟩
    · exact ⟨b2, a2, q2, by simp, by simp, by simp, Ne.symm ha2b2, eca2, e2, eb2q2, h2.symm⟩
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    have hzL3 : z ∈ L3 := (mem_filter.mp hzA).1
    have hzB2 : z ∉ B2 := (mem_sdiff.mp hzL3).2
    obtain ⟨x1, y1, u1, hx1, hy1, hu1, hxy1, ecy1, eyx1, exu1, eu1z⟩ := hside1 (mem_filter.mp hzA).2
    obtain ⟨x2, y2, u2, hx2, hy2, hu2, hxy2, ecy2, eyx2, exu2, eu2z⟩ := hside2 (mem_filter.mp hzB).2
    have hx1_B1 : x1 ∈ B1 := by simp only [mem_insert, mem_singleton] at hx1; rcases hx1 with rfl | rfl <;> simp [B1]
    have hy1_B1 : y1 ∈ B1 := by simp only [mem_insert, mem_singleton] at hy1; rcases hy1 with rfl | rfl <;> simp [B1]
    have hx2_B1 : x2 ∈ B1 := by simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> simp [B1]
    have hy2_B1 : y2 ∈ B1 := by simp only [mem_insert, mem_singleton] at hy2; rcases hy2 with rfl | rfl <;> simp [B1]
    have hu1_L2 : u1 ∈ L2 := by simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl <;> simp [L2]
    have hu2_L2 : u2 ∈ L2 := by simp only [mem_insert, mem_singleton] at hu2; rcases hu2 with rfl | rfl <;> simp [L2]
    have hdisj12 : ∀ p ∈ ({a1, b1} : Finset V), ∀ q ∈ ({a2, b2} : Finset V), p ≠ q := by
      intro p hp q hq
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> assumption
    have hu12 : u1 ≠ u2 := by
      simp only [mem_insert, mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> assumption
    have hne_c : ∀ p ∈ ({a1, b1} : Finset V), p ≠ c := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl; exact eca1.ne.symm; exact ecb1.ne.symm
    have hne_c2 : ∀ p ∈ ({a2, b2} : Finset V), p ≠ c := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl; exact eca2.ne.symm; exact ecb2.ne.symm
    have hnd : [y1, x1, u1, z, u2, x2, y2, c].Nodup := by
      simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨hxy1.symm, fun h => Finset.disjoint_left.mp hB1L2 hy1_B1 (h ▸ hu1_L2),
          fun h => hzB2 (h ▸ mem_union_left _ hy1_B1),
          fun h => Finset.disjoint_left.mp hB1L2 hy1_B1 (h ▸ hu2_L2),
          hdisj12 y1 hy1 x2 hx2, hdisj12 y1 hy1 y2 hy2, hne_c y1 hy1⟩,
        ⟨fun h => Finset.disjoint_left.mp hB1L2 hx1_B1 (h ▸ hu1_L2),
          fun h => hzB2 (h ▸ mem_union_left _ hx1_B1),
          fun h => Finset.disjoint_left.mp hB1L2 hx1_B1 (h ▸ hu2_L2),
          hdisj12 x1 hx1 x2 hx2, hdisj12 x1 hx1 y2 hy2, hne_c x1 hx1⟩,
        ⟨eu1z.ne, hu12, fun h => Finset.disjoint_left.mp hB1L2 hx2_B1 (h.symm ▸ hu1_L2),
          fun h => Finset.disjoint_left.mp hB1L2 hy2_B1 (h.symm ▸ hu1_L2),
          fun h => Finset.disjoint_left.mp hB1L2 (by simp [B1]) (h.symm ▸ hu1_L2)⟩,
        ⟨eu2z.ne.symm, fun h => hzB2 (h ▸ mem_union_left _ hx2_B1),
          fun h => hzB2 (h ▸ mem_union_left _ hy2_B1),
          fun h => hzB2 (h ▸ mem_union_left _ (by simp [B1]))⟩,
        ⟨fun h => Finset.disjoint_left.mp hB1L2 hx2_B1 (h.symm ▸ hu2_L2),
          fun h => Finset.disjoint_left.mp hB1L2 hy2_B1 (h.symm ▸ hu2_L2),
          fun h => Finset.disjoint_left.mp hB1L2 (by simp [B1]) (h.symm ▸ hu2_L2)⟩,
        ⟨hxy2, hne_c2 x2 hx2⟩, hne_c2 y2 hy2⟩
    exact no8 (cycle8 hnd ecy1 eyx1 exu1 eu1z eu2z.symm exu2.symm eyx2.symm ecy2.symm)
  have hno_AB_edge : ∀ z ∈ A, ∀ w ∈ B, ¬ G.Adj z w := by
    intro z hzA w hzB ezw
    have hzB2 : z ∉ B2 := (mem_sdiff.mp (mem_filter.mp hzA).1).2
    have hwB2 : w ∉ B2 := (mem_sdiff.mp (mem_filter.mp hzB).1).2
    obtain ⟨x1, y1, u1, hx1, hy1, hu1, hxy1, ecy1, eyx1, exu1, eu1z⟩ := hside1 (mem_filter.mp hzA).2
    obtain ⟨x2, _, u2, hx2, _, hu2, _, _, _, exu2, eu2w⟩ := hside2 (mem_filter.mp hzB).2
    have ecx2 : G.Adj c x2 := by
      simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> assumption
    have hx1_B1 : x1 ∈ B1 := by simp only [mem_insert, mem_singleton] at hx1; rcases hx1 with rfl | rfl <;> simp [B1]
    have hy1_B1 : y1 ∈ B1 := by simp only [mem_insert, mem_singleton] at hy1; rcases hy1 with rfl | rfl <;> simp [B1]
    have hx2_B1 : x2 ∈ B1 := by simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> simp [B1]
    have hu1_L2 : u1 ∈ L2 := by simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl <;> simp [L2]
    have hu2_L2 : u2 ∈ L2 := by simp only [mem_insert, mem_singleton] at hu2; rcases hu2 with rfl | rfl <;> simp [L2]
    have hdisj12 : ∀ p ∈ ({a1, b1} : Finset V), ∀ q ∈ ({a2, b2} : Finset V), p ≠ q := by
      intro p hp q hq
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> assumption
    have hu12 : u1 ≠ u2 := by
      simp only [mem_insert, mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> assumption
    have hne_c : ∀ p ∈ ({a1, b1} : Finset V), p ≠ c := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl; exact eca1.ne.symm; exact ecb1.ne.symm
    have hnd : [y1, x1, u1, z, w, u2, x2, c].Nodup := by
      simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨hxy1.symm, fun h => Finset.disjoint_left.mp hB1L2 hy1_B1 (h ▸ hu1_L2),
          fun h => hzB2 (h ▸ mem_union_left _ hy1_B1),
          fun h => hwB2 (h ▸ mem_union_left _ hy1_B1),
          fun h => Finset.disjoint_left.mp hB1L2 hy1_B1 (h ▸ hu2_L2),
          hdisj12 y1 hy1 x2 hx2, hne_c y1 hy1⟩,
        ⟨fun h => Finset.disjoint_left.mp hB1L2 hx1_B1 (h ▸ hu1_L2),
          fun h => hzB2 (h ▸ mem_union_left _ hx1_B1),
          fun h => hwB2 (h ▸ mem_union_left _ hx1_B1),
          fun h => Finset.disjoint_left.mp hB1L2 hx1_B1 (h ▸ hu2_L2),
          hdisj12 x1 hx1 x2 hx2, hne_c x1 hx1⟩,
        ⟨eu1z.ne, fun h => hwB2 (h.symm ▸ mem_union_right _ hu1_L2), hu12,
          fun h => Finset.disjoint_left.mp hB1L2 hx2_B1 (h.symm ▸ hu1_L2),
          fun h => Finset.disjoint_left.mp hB1L2 (by simp [B1]) (h.symm ▸ hu1_L2)⟩,
        ⟨ezw.ne, fun h => hzB2 (h ▸ mem_union_right _ hu2_L2),
          fun h => hzB2 (h ▸ mem_union_left _ hx2_B1),
          fun h => hzB2 (h ▸ mem_union_left _ (by simp [B1]))⟩,
        ⟨eu2w.ne.symm, fun h => hwB2 (h ▸ mem_union_left _ hx2_B1),
          fun h => hwB2 (h ▸ mem_union_left _ (by simp [B1]))⟩,
        ⟨fun h => Finset.disjoint_left.mp hB1L2 hx2_B1 (h.symm ▸ hu2_L2),
          fun h => Finset.disjoint_left.mp hB1L2 (by simp [B1]) (h.symm ▸ hu2_L2)⟩,
        ecx2.ne.symm⟩
    exact no8 (cycle8 hnd ecy1 eyx1 exu1 eu1z ezw eu2w.symm exu2.symm ecx2.symm)
  have hno_match : ¬ (G.Adj p1 p2 ∧ G.Adj q1 q2) := by
    rintro ⟨ep, eq⟩
    have hnd : [p1, p2, a2, b2, q2, q1, b1, a1].Nodup := by
      simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨hp1p2, fun h => hp1_out (by simp [h]), fun h => hp1_out (by simp [h]),
          hp1q2, hp1q1, fun h => hp1_out (by simp [h]), fun h => hp1_out (by simp [h])⟩,
        ⟨fun h => hp2_out (by simp [h]), fun h => hp2_out (by simp [h]),
          hp2q2, hq1p2.symm, fun h => hp2_out (by simp [h]), fun h => hp2_out (by simp [h])⟩,
        ⟨ha2b2, fun h => hq2_out (by simp [h.symm]), fun h => hq1_out (by simp [h.symm]),
          Ne.symm hb1a2, Ne.symm ha1a2⟩,
        ⟨fun h => hq2_out (by simp [h.symm]), fun h => hq1_out (by simp [h.symm]),
          Ne.symm hb1b2, Ne.symm ha1b2⟩,
        ⟨hq1q2.symm, fun h => hq2_out (by simp [h]), fun h => hq2_out (by simp [h])⟩,
        ⟨fun h => hq1_out (by simp [h]), fun h => hq1_out (by simp [h])⟩, Ne.symm ha1b1⟩
    exact no8 (cycle8 hnd ea1p1 ep ea2p2.symm e2 eb2q2 eq.symm eb1q1.symm e1.symm)
  have hA_ne : A.Nonempty := by
    by_contra hA_emp
    have hA0 : A = ∅ := not_nonempty_iff_eq_empty.mp hA_emp
    have hp1_sub : (G.neighborFinset p1).erase a1 ⊆ {p2, q2} := by
      intro w hw
      have hwa1 : w ≠ a1 := (mem_erase.mp hw).1
      have epw : G.Adj p1 w := (mem_neighborFinset G p1 w).1 (mem_erase.mp hw).2
      by_cases hwB2 : w ∈ B2
      · simp only [B2, B1, L2, mem_union, mem_insert, mem_singleton] at hwB2
        rcases hwB2 with (hw | hw | hw | hw | hw) | (hw | hw | hw | hw)
        · rw [hw] at epw; exact absurd ((mem_neighborFinset G c p1).2 epw.symm) (by rw [hNc]; intro h; exact hp1_out (mem_insert_of_mem h))
        · exact absurd hw hwa1
        · rw [hw] at epw; exact absurd epw.symm (hno_cross eca1 ecb1 ha1b1 ea1p1 hp1c)
        · rw [hw] at epw; exact absurd epw.symm (hno_cross eca1 eca2 ha1a2 ea1p1 hp1c)
        · rw [hw] at epw; exact absurd epw.symm (hno_cross eca1 ecb2 ha1b2 ea1p1 hp1c)
        · rw [hw] at epw; exact absurd epw (G.loopless.irrefl p1)
        · rw [hw] at epw; exact absurd epw hnp1q1
        · simp [hw]
        · simp [hw]
      · have hwA : w ∈ A := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwB2⟩, Or.inl epw.symm⟩
        rw [hA0] at hwA; exact absurd hwA (notMem_empty w)
    have hq1_sub : (G.neighborFinset q1).erase b1 ⊆ {p2, q2} := by
      intro w hw
      have hwb1 : w ≠ b1 := (mem_erase.mp hw).1
      have eqw : G.Adj q1 w := (mem_neighborFinset G q1 w).1 (mem_erase.mp hw).2
      by_cases hwB2 : w ∈ B2
      · simp only [B2, B1, L2, mem_union, mem_insert, mem_singleton] at hwB2
        rcases hwB2 with (hw | hw | hw | hw | hw) | (hw | hw | hw | hw)
        · rw [hw] at eqw; exact absurd ((mem_neighborFinset G c q1).2 eqw.symm) (by rw [hNc]; intro h; exact hq1_out (mem_insert_of_mem h))
        · rw [hw] at eqw; exact absurd eqw.symm (hno_cross ecb1 eca1 (Ne.symm ha1b1) eb1q1 hq1c)
        · exact absurd hw hwb1
        · rw [hw] at eqw; exact absurd eqw.symm (hno_cross ecb1 eca2 hb1a2 eb1q1 hq1c)
        · rw [hw] at eqw; exact absurd eqw.symm (hno_cross ecb1 ecb2 hb1b2 eb1q1 hq1c)
        · rw [hw] at eqw; exact absurd eqw.symm hnp1q1
        · rw [hw] at eqw; exact absurd eqw (G.loopless.irrefl q1)
        · simp [hw]
        · simp [hw]
      · have hwA : w ∈ A := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwB2⟩, Or.inr eqw.symm⟩
        rw [hA0] at hwA; exact absurd hwA (notMem_empty w)
    have hp1_eq : (G.neighborFinset p1).erase a1 = {p2, q2} :=
      eq_of_subset_of_card_le hp1_sub (by
        rw [card_erase_of_mem ((mem_neighborFinset G p1 a1).2 ea1p1.symm), card_neighborFinset_eq_degree,
          card_insert_of_notMem (by simp [hp2q2]), card_singleton]
        have := hmin p1; omega)
    have hq1_eq : (G.neighborFinset q1).erase b1 = {p2, q2} :=
      eq_of_subset_of_card_le hq1_sub (by
        rw [card_erase_of_mem ((mem_neighborFinset G q1 b1).2 eb1q1.symm), card_neighborFinset_eq_degree,
          card_insert_of_notMem (by simp [hp2q2]), card_singleton]
        have := hmin q1; omega)
    exact hno_match ⟨(mem_neighborFinset G p1 p2).1 (mem_of_mem_erase (by rw [hp1_eq]; simp)),
      (mem_neighborFinset G q1 q2).1 (mem_of_mem_erase (by rw [hq1_eq]; simp))⟩
  have hB_ne : B.Nonempty := by
    by_contra hB_emp
    have hB0 : B = ∅ := not_nonempty_iff_eq_empty.mp hB_emp
    have hp2_sub : (G.neighborFinset p2).erase a2 ⊆ {p1, q1} := by
      intro w hw
      have hwa2 : w ≠ a2 := (mem_erase.mp hw).1
      have epw : G.Adj p2 w := (mem_neighborFinset G p2 w).1 (mem_erase.mp hw).2
      by_cases hwB2 : w ∈ B2
      · simp only [B2, B1, L2, mem_union, mem_insert, mem_singleton] at hwB2
        rcases hwB2 with (hw | hw | hw | hw | hw) | (hw | hw | hw | hw)
        · rw [hw] at epw; exact absurd ((mem_neighborFinset G c p2).2 epw.symm) (by rw [hNc]; intro h; exact hp2_out (mem_insert_of_mem h))
        · rw [hw] at epw; exact absurd epw.symm (hno_cross eca2 eca1 (Ne.symm ha1a2) ea2p2 hp2c)
        · rw [hw] at epw; exact absurd epw.symm (hno_cross eca2 ecb1 (Ne.symm hb1a2) ea2p2 hp2c)
        · exact absurd hw hwa2
        · rw [hw] at epw; exact absurd epw.symm (hno_cross eca2 ecb2 ha2b2 ea2p2 hp2c)
        · simp [hw]
        · simp [hw]
        · rw [hw] at epw; exact absurd epw (G.loopless.irrefl p2)
        · rw [hw] at epw; exact absurd epw hnp2q2
      · have hwB : w ∈ B := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwB2⟩, Or.inl epw.symm⟩
        rw [hB0] at hwB; exact absurd hwB (notMem_empty w)
    have hq2_sub : (G.neighborFinset q2).erase b2 ⊆ {p1, q1} := by
      intro w hw
      have hwb2 : w ≠ b2 := (mem_erase.mp hw).1
      have eqw : G.Adj q2 w := (mem_neighborFinset G q2 w).1 (mem_erase.mp hw).2
      by_cases hwB2 : w ∈ B2
      · simp only [B2, B1, L2, mem_union, mem_insert, mem_singleton] at hwB2
        rcases hwB2 with (hw | hw | hw | hw | hw) | (hw | hw | hw | hw)
        · rw [hw] at eqw; exact absurd ((mem_neighborFinset G c q2).2 eqw.symm) (by rw [hNc]; intro h; exact hq2_out (mem_insert_of_mem h))
        · rw [hw] at eqw; exact absurd eqw.symm (hno_cross ecb2 eca1 (Ne.symm ha1b2) eb2q2 hq2c)
        · rw [hw] at eqw; exact absurd eqw.symm (hno_cross ecb2 ecb1 (Ne.symm hb1b2) eb2q2 hq2c)
        · rw [hw] at eqw; exact absurd eqw.symm (hno_cross ecb2 eca2 (Ne.symm ha2b2) eb2q2 hq2c)
        · exact absurd hw hwb2
        · simp [hw]
        · simp [hw]
        · rw [hw] at eqw; exact absurd eqw.symm hnp2q2
        · rw [hw] at eqw; exact absurd eqw (G.loopless.irrefl q2)
      · have hwB : w ∈ B := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwB2⟩, Or.inr eqw.symm⟩
        rw [hB0] at hwB; exact absurd hwB (notMem_empty w)
    have hp2_eq : (G.neighborFinset p2).erase a2 = {p1, q1} :=
      eq_of_subset_of_card_le hp2_sub (by
        rw [card_erase_of_mem ((mem_neighborFinset G p2 a2).2 ea2p2.symm), card_neighborFinset_eq_degree,
          card_insert_of_notMem (by simp [hp1q1]), card_singleton]
        have := hmin p2; omega)
    have hq2_eq : (G.neighborFinset q2).erase b2 = {p1, q1} :=
      eq_of_subset_of_card_le hq2_sub (by
        rw [card_erase_of_mem ((mem_neighborFinset G q2 b2).2 eb2q2.symm), card_neighborFinset_eq_degree,
          card_insert_of_notMem (by simp [hp1q1]), card_singleton]
        have := hmin q2; omega)
    exact hno_match ⟨((mem_neighborFinset G p2 p1).1 (mem_of_mem_erase (by rw [hp2_eq]; simp))).symm,
      ((mem_neighborFinset G q2 q1).1 (mem_of_mem_erase (by rw [hq2_eq]; simp))).symm⟩
  have hL3_split : L3.card = A.card + B.card + C.card := by
    have hsub : A ∪ B ⊆ L3 := union_subset (filter_subset _ _) (filter_subset _ _)
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [card_union_of_disjoint hAB_disj] at h1
    change C.card + (A.card + B.card) = L3.card at h1
    omega
  have hA_pos : 1 ≤ A.card := card_pos.mpr hA_ne
  have hB_pos : 1 ≤ B.card := card_pos.mpr hB_ne
  by_cases hC0 : C.card = 0
  · have hC_emp : C = ∅ := card_eq_zero.mp hC0
    obtain ⟨z, hzA⟩ := hA_ne
    have hzL3 : z ∈ L3 := (mem_filter.mp hzA).1
    have hNz_sub : G.neighborFinset z ⊆ ({p1, q1} : Finset V) ∪ A.erase z := by
      intro w hw
      have ezw : G.Adj z w := (mem_neighborFinset G z w).1 hw
      by_cases hwB2 : w ∈ B2
      · rcases mem_union.mp hwB2 with hwB1 | hwL2
        · exact absurd ezw (hL3_no_B1 z hzL3 w hwB1)
        · simp only [L2, mem_insert, mem_singleton] at hwL2
          rcases hwL2 with hw | hw | hw | hw
          · exact mem_union_left _ (by simp [hw])
          · exact mem_union_left _ (by simp [hw])
          · rw [hw] at ezw; exact absurd (mem_filter.mpr ⟨hzL3, Or.inl ezw⟩) (Finset.disjoint_left.mp hAB_disj hzA)
          · rw [hw] at ezw; exact absurd (mem_filter.mpr ⟨hzL3, Or.inr ezw⟩) (Finset.disjoint_left.mp hAB_disj hzA)
      · have hwL3 : w ∈ L3 := mem_sdiff.mpr ⟨mem_univ w, hwB2⟩
        by_cases hwA : w ∈ A
        · exact mem_union_right _ (mem_erase.mpr ⟨ezw.ne.symm, hwA⟩)
        · by_cases hwB : w ∈ B
          · exact absurd ezw (hno_AB_edge z hzA w hwB)
          · have hwC : w ∈ C := mem_sdiff.mpr ⟨hwL3, fun h => by rcases mem_union.mp h with h1 | h2; exact hwA h1; exact hwB h2⟩
            rw [hC_emp] at hwC; exact absurd hwC (notMem_empty w)
    have hA_ge2 : 2 ≤ A.card := by
      have h1 := card_le_card hNz_sub
      have h2 := card_union_le ({p1, q1} : Finset V) (A.erase z)
      rw [card_neighborFinset_eq_degree] at h1
      rw [card_insert_of_notMem (by simp [hp1q1]), card_singleton, card_erase_of_mem hzA] at h2
      have := hmin z; omega
    obtain ⟨w, hwB⟩ := hB_ne
    have hwL3 : w ∈ L3 := (mem_filter.mp hwB).1
    have hNw_sub : G.neighborFinset w ⊆ ({p2, q2} : Finset V) ∪ B.erase w := by
      intro u hu
      have ewu : G.Adj w u := (mem_neighborFinset G w u).1 hu
      by_cases huB2 : u ∈ B2
      · rcases mem_union.mp huB2 with huB1 | huL2
        · exact absurd ewu (hL3_no_B1 w hwL3 u huB1)
        · simp only [L2, mem_insert, mem_singleton] at huL2
          rcases huL2 with hu | hu | hu | hu
          · rw [hu] at ewu; exact absurd (mem_filter.mpr ⟨hwL3, Or.inl ewu⟩) (Finset.disjoint_right.mp hAB_disj hwB)
          · rw [hu] at ewu; exact absurd (mem_filter.mpr ⟨hwL3, Or.inr ewu⟩) (Finset.disjoint_right.mp hAB_disj hwB)
          · exact mem_union_left _ (by simp [hu])
          · exact mem_union_left _ (by simp [hu])
      · have huL3 : u ∈ L3 := mem_sdiff.mpr ⟨mem_univ u, huB2⟩
        by_cases huB : u ∈ B
        · exact mem_union_right _ (mem_erase.mpr ⟨ewu.ne.symm, huB⟩)
        · by_cases huA : u ∈ A
          · exact absurd ewu.symm (hno_AB_edge u huA w hwB)
          · have huC : u ∈ C := mem_sdiff.mpr ⟨huL3, fun h => by rcases mem_union.mp h with h1 | h2; exact huA h1; exact huB h2⟩
            rw [hC_emp] at huC; exact absurd huC (notMem_empty u)
    have hB_ge2 : 2 ≤ B.card := by
      have h1 := card_le_card hNw_sub
      have h2 := card_union_le ({p2, q2} : Finset V) (B.erase w)
      rw [card_neighborFinset_eq_degree] at h1
      rw [card_insert_of_notMem (by simp [hp2q2]), card_singleton, card_erase_of_mem hwB] at h2
      have := hmin w; omega
    omega
  · by_cases hC1 : C.card = 1
    · obtain ⟨u, hu_eq⟩ := card_eq_one.mp hC1
      have huC : u ∈ C := by rw [hu_eq]; exact mem_singleton_self u
      have huL3 : u ∈ L3 := (mem_sdiff.mp huC).1
      have hu_notAB : u ∉ A ∪ B := (mem_sdiff.mp huC).2
      have hNu_sub : G.neighborFinset u ⊆ A ∪ B := by
        intro w hw
        have euw : G.Adj u w := (mem_neighborFinset G u w).1 hw
        by_cases hwB2 : w ∈ B2
        · rcases mem_union.mp hwB2 with hwB1 | hwL2
          · exact absurd euw (hL3_no_B1 u huL3 w hwB1)
          · simp only [L2, mem_insert, mem_singleton] at hwL2
            rcases hwL2 with hw | hw | hw | hw
            · rw [hw] at euw; exact absurd (mem_union_left _ (mem_filter.mpr ⟨huL3, Or.inl euw⟩)) hu_notAB
            · rw [hw] at euw; exact absurd (mem_union_left _ (mem_filter.mpr ⟨huL3, Or.inr euw⟩)) hu_notAB
            · rw [hw] at euw; exact absurd (mem_union_right _ (mem_filter.mpr ⟨huL3, Or.inl euw⟩)) hu_notAB
            · rw [hw] at euw; exact absurd (mem_union_right _ (mem_filter.mpr ⟨huL3, Or.inr euw⟩)) hu_notAB
        · have hwL3 : w ∈ L3 := mem_sdiff.mpr ⟨mem_univ w, hwB2⟩
          by_contra hw_notAB
          have hwC : w ∈ C := mem_sdiff.mpr ⟨hwL3, hw_notAB⟩
          rw [hu_eq] at hwC
          exact euw.ne (mem_singleton.mp hwC).symm
      have hAB_ge3 : 3 ≤ A.card + B.card := by
        rw [← card_union_of_disjoint hAB_disj]
        have h1 := card_le_card hNu_sub
        rw [card_neighborFinset_eq_degree] at h1
        have := hmin u; omega
      omega
    ·
      omega
theorem noncubic_tri_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hind : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    (∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a →
      (G.degree a = 3 ∧ G.degree b = 3) ∨
      (G.degree a = 3 ∧ G.degree c = 3) ∨
      (G.degree b = 3 ∧ G.degree c = 3)) ∧
    ((∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3) → 15 ≤ Fintype.card V) ∧
    ((∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) → 12 ≤ Fintype.card V) := by
  have htwo3 : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a →
      (G.degree a = 3 ∧ G.degree b = 3) ∨
      (G.degree a = 3 ∧ G.degree c = 3) ∨
      (G.degree b = 3 ∧ G.degree c = 3) := by
    intro a b c eab ebc eca
    rcases hind eab with ha | hb
    · rcases hind ebc with hb' | hc
      · exact Or.inl ⟨ha, hb'⟩
      · exact Or.inr (Or.inl ⟨ha, hc⟩)
    · rcases hind eca with hc | ha
      · exact Or.inr (Or.inr ⟨hb, hc⟩)
      · exact Or.inl ⟨ha, hb⟩
  have h15 : (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3) → 15 ≤ Fintype.card V := by
    rintro ⟨a, b, c, eab, ebc, eca, ha3, hb3, hc3⟩
    exact tri_deg3_fifteen G hmin no4 no8 eab ebc eca ha3 hb3 hc3
  refine ⟨htwo3, h15, ?_⟩
  have hcaseB : ∀ {a b c : V}, G.Adj a b → G.Adj b c → G.Adj c a →
      4 ≤ G.degree c → 12 ≤ Fintype.card V := by
    intro a b c eab ebc eca hc4
    let d : ℕ := G.degree c
    let N1 : Finset V := G.neighborFinset c
    have hN1_card : N1.card = d := G.card_neighborFinset_eq_degree c
    have hN1_deg : ∀ w ∈ N1, G.degree w = 3 := by
      intro w hw
      rcases hind ((mem_neighborFinset G c w).1 hw) with hc3 | hw3
      · omega
      · exact hw3
    by_cases hd4 : d = 4
    · have ha_in : a ∈ N1 := (mem_neighborFinset G c a).2 eca
      have hb_in : b ∈ N1 := (mem_neighborFinset G c b).2 ebc.symm
      let rem : Finset V := (N1.erase a).erase b
      have hrem_card : rem.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨eab.ne.symm, hb_in⟩),
          card_erase_of_mem ha_in, hN1_card, hd4]
      obtain ⟨x, y, hxy, hrem_eq⟩ := card_eq_two.mp hrem_card
      have hx_m : x ∈ rem := by rw [hrem_eq]; simp
      have hy_m : y ∈ rem := by rw [hrem_eq]; simp
      have hxb : x ≠ b := (mem_erase.mp hx_m).1
      have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hx_m).2).1
      have hyb : y ≠ b := (mem_erase.mp hy_m).1
      have hya : y ≠ a := (mem_erase.mp (mem_erase.mp hy_m).2).1
      have hNc_eq : G.neighborFinset c = {a, b, x, y} := by
        change N1 = {a, b, x, y}
        rw [← insert_erase ha_in,
          ← insert_erase (mem_erase.mpr ⟨eab.ne.symm, hb_in⟩)]
        change insert a (insert b rem) = {a, b, x, y}
        rw [hrem_eq]
      have hnd1 : [a, b, x, y].Nodup := by
        simp only [nodup_cons, List.mem_cons, not_mem_nil, nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨eab.ne, hxa.symm, hya.symm⟩, ⟨hxb.symm, hyb.symm⟩, hxy⟩
      by_cases exy : G.Adj x y
      · have h13 := tri_deg4_t2_thirteen G hmin no4 no8 hNc_eq hnd1 hN1_deg eab exy
        omega
      · exact tri_deg4_t1_twelve G hmin no4 no8 hNc_eq hnd1 hN1_deg eab exy
    ·
      have hd5 : 5 ≤ d := by omega
      have hN1_int_le1 : ∀ w ∈ N1, (G.neighborFinset w ∩ N1).card ≤ 1 := by
        intro w hw
        rw [card_le_one]
        intro u1 hu1 u2 hu2
        by_contra hu12
        have ecu1 : G.Adj c u1 := (mem_neighborFinset G c u1).1 (mem_inter.mp hu1).2
        have ecu2 : G.Adj c u2 := (mem_neighborFinset G c u2).1 (mem_inter.mp hu2).2
        have ewu1 : G.Adj w u1 := (mem_neighborFinset G w u1).1 (mem_inter.mp hu1).1
        have ewu2 : G.Adj w u2 := (mem_neighborFinset G w u2).1 (mem_inter.mp hu2).1
        rcases no4_quad no4 ecu1 ewu1.symm ewu2 ecu2.symm with hcw | huu
        · exact ((mem_neighborFinset G c w).1 hw).ne hcw
        · exact hu12 huu
      let M : Finset V := N1.filter fun w => (G.neighborFinset w ∩ N1).Nonempty
      let I : Finset V := N1 \ M
      have hMI_card : M.card + I.card = d := by
        have h : I.card + M.card = N1.card := card_sdiff_add_card_eq_card (filter_subset _ _)
        rw [hN1_card] at h; omega
      have hM_even : Even M.card := by
        have h1 : ∀ w ∈ M, (G.neighborFinset w ∩ M).card = 1 := by
          intro w hw
          have hw1 : w ∈ N1 := (mem_filter.mp hw).1
          obtain ⟨u, hu⟩ := (mem_filter.mp hw).2
          have ewu : G.Adj w u := (mem_neighborFinset G w u).1 (mem_inter.mp hu).1
          have hu1 : u ∈ N1 := (mem_inter.mp hu).2
          have huM : u ∈ M := mem_filter.mpr ⟨hu1, ⟨w, mem_inter.mpr ⟨(mem_neighborFinset G u w).2 ewu.symm, hw1⟩⟩⟩
          have hge1 : 1 ≤ (G.neighborFinset w ∩ M).card :=
            card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset G w u).2 ewu, huM⟩⟩
          have hle1 : (G.neighborFinset w ∩ M).card ≤ 1 :=
            (card_le_card (inter_subset_inter_left (filter_subset _ _))).trans (hN1_int_le1 w hw1)
          omega
        have hsum : ∑ w ∈ M, (G.neighborFinset w ∩ M).card = M.card := by
          rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
        rw [← hsum]
        exact even_sum_inter_card G M
      let B1 : Finset V := insert c N1
      let P2 : Finset (Σ _w : V, V) := N1.sigma fun w => G.neighborFinset w \ B1
      let f2 : (Σ _w : V, V) → V := fun p => p.2
      have hinj2 : Set.InjOn f2 (P2 : Set _) := by
        rintro ⟨w1, u1⟩ h1 ⟨w2, u2⟩ h2 heq
        change u1 = u2 at heq
        subst heq
        simp only [P2, B1, mem_coe, mem_sigma, mem_sdiff, mem_neighborFinset, mem_insert] at h1 h2
        have hcw1 : G.Adj c w1 := (mem_neighborFinset G c w1).1 h1.1
        have hcw2 : G.Adj c w2 := (mem_neighborFinset G c w2).1 h2.1
        rcases no4_quad no4 hcw1 h1.2.1 h2.2.1.symm hcw2.symm with hcu | hw
        · exact absurd (Or.inl hcu.symm) h1.2.2
        · subst hw; rfl
      let L2 : Finset V := P2.image f2
      have hB1L2 : Disjoint B1 L2 := by
        rw [Finset.disjoint_right]
        intro u hu
        obtain ⟨⟨w, u'⟩, hm, rfl⟩ := mem_image.mp hu
        exact (mem_sdiff.mp (mem_sigma.mp hm).2).2
      have hB1_card : B1.card = 1 + d := by
        have hc_not : c ∉ N1 := by
          rw [mem_neighborFinset]; exact G.loopless.irrefl c
        rw [card_insert_of_notMem hc_not, hN1_card]; omega
      have hP2_card : d + I.card ≤ P2.card := by
        rw [card_sigma]
        have hM_term : ∀ w ∈ M, 1 ≤ (G.neighborFinset w \ B1).card := by
          intro w hw
          have hw1 : w ∈ N1 := (mem_filter.mp hw).1
          have hsub : G.neighborFinset w ∩ B1 ⊆ insert c (G.neighborFinset w ∩ N1) := by
            intro x hx
            obtain ⟨hxw, hxB1⟩ := mem_inter.mp hx
            rcases mem_insert.mp hxB1 with hx | hx1
            · rw [hx]; exact mem_insert_self c _
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hxw, hx1⟩)
          have hle2 : (G.neighborFinset w ∩ B1).card ≤ 2 := by
            have h1 := card_le_card hsub
            have h2 := card_insert_le c (G.neighborFinset w ∩ N1)
            have h3 := hN1_int_le1 w hw1
            omega
          have hsp := card_sdiff_add_card_inter (G.neighborFinset w) B1
          rw [card_neighborFinset_eq_degree, hN1_deg w hw1] at hsp
          omega
        have hI_term : ∀ w ∈ I, 2 ≤ (G.neighborFinset w \ B1).card := by
          intro w hw
          have hw1 : w ∈ N1 := (mem_sdiff.mp hw).1
          have hw_notM : w ∉ M := (mem_sdiff.mp hw).2
          have h0 : G.neighborFinset w ∩ N1 = ∅ := by
            by_contra hne
            exact hw_notM (mem_filter.mpr ⟨hw1, Finset.nonempty_iff_ne_empty.mpr hne⟩)
          have hsub : G.neighborFinset w ∩ B1 ⊆ {c} := by
            intro x hx
            obtain ⟨hxw, hxB1⟩ := mem_inter.mp hx
            rcases mem_insert.mp hxB1 with hx | hx1
            · rw [hx]; exact mem_singleton_self c
            · have : x ∈ G.neighborFinset w ∩ N1 := mem_inter.mpr ⟨hxw, hx1⟩
              rw [h0] at this; exact absurd this (notMem_empty x)
          have hle1 : (G.neighborFinset w ∩ B1).card ≤ 1 := by
            have := card_le_card hsub; rw [card_singleton] at this; exact this
          have hsp := card_sdiff_add_card_inter (G.neighborFinset w) B1
          rw [card_neighborFinset_eq_degree, hN1_deg w hw1] at hsp
          omega
        have hN1_union : M ∪ I = N1 := union_sdiff_of_subset (filter_subset _ _)
        rw [← hN1_union, sum_union disjoint_sdiff_self_right]
        have hsumM : M.card ≤ ∑ w ∈ M, (G.neighborFinset w \ B1).card := by
          calc M.card = ∑ _w ∈ M, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ w ∈ M, (G.neighborFinset w \ B1).card := sum_le_sum hM_term
        have hsumI : 2 * I.card ≤ ∑ w ∈ I, (G.neighborFinset w \ B1).card := by
          calc 2 * I.card = I.card * 2 := by omega
            _ = ∑ _w ∈ I, 2 := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ w ∈ I, (G.neighborFinset w \ B1).card := sum_le_sum hI_term
        omega
      have hL2_card : d + I.card ≤ L2.card := by
        rw [card_image_of_injOn hinj2]; exact hP2_card
      have htotal_ge : 1 + 2 * d + I.card ≤ Fintype.card V := by
        have h1 := card_le_card (subset_univ (B1 ∪ L2))
        rw [card_univ, card_union_of_disjoint hB1L2, hB1_card] at h1
        omega
      by_cases hd6 : 6 ≤ d
      · omega
      · have hd5_eq : d = 5 := by omega
        rcases hM_even with ⟨k, hk⟩
        omega
  rintro ⟨a, b, c, eab, ebc, eca⟩
  rcases htwo3 a b c eab ebc eca with ⟨ha3, hb3⟩ | ⟨ha3, hc3⟩ | ⟨hb3, hc3⟩
  · by_cases hc3 : G.degree c = 3
    · have := h15 ⟨a, b, c, eab, ebc, eca, ha3, hb3, hc3⟩; omega
    · have hc4 : 4 ≤ G.degree c := by have := hmin c; omega
      exact hcaseB eab ebc eca hc4
  · by_cases hb3 : G.degree b = 3
    · have := h15 ⟨a, b, c, eab, ebc, eca, ha3, hb3, hc3⟩; omega
    · have hb4 : 4 ≤ G.degree b := by have := hmin b; omega
      exact hcaseB eca eab ebc hb4
  · by_cases ha3 : G.degree a = 3
    · have := h15 ⟨a, b, c, eab, ebc, eca, ha3, hb3, hc3⟩; omega
    · have ha4 : 4 ≤ G.degree a := by have := hmin a; omega
      exact hcaseB ebc eca eab ha4
end W2NonCubicC8Bounds

namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R2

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

private lemma even_card_of_cubic {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : ∀ x, G.degree x = 3) : Even (Fintype.card V) := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3card : ∑ x : V, G.degree x = 3 * Fintype.card V := by
    rw [sum_congr rfl (fun x _ => h3 x), sum_const, card_univ, smul_eq_mul, mul_comm]
  rw [h3card] at hsum
  exact Nat.even_iff.mpr (by omega)

private lemma deg3_density {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (_hmin : ∀ v : V, 3 ≤ G.degree v)
    (hedge : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) :
    4 * (Finset.univ.filter fun x : V => 4 ≤ G.degree x).card ≤
      3 * (Finset.univ.filter fun x : V => G.degree x = 3).card := by
  classical
  let H := (Finset.univ : Finset V).filter (fun x => 4 ≤ G.degree x)
  let L := (Finset.univ : Finset V).filter (fun x => G.degree x = 3)
  have hdeg_eq : ∑ x ∈ H, G.degree x = ∑ x ∈ H, (L.filter (G.Adj x)).card := by
    refine sum_congr rfl fun x hx => ?_
    have hx4 : 4 ≤ G.degree x := (mem_filter.mp hx).2
    rw [← card_neighborFinset_eq_degree]
    congr 1; ext y
    simp only [L, mem_neighborFinset, mem_filter, mem_univ, true_and]
    exact ⟨fun hxy => ⟨(hedge hxy).resolve_left (by omega), hxy⟩, fun h => h.2⟩
  have hdouble : ∑ x ∈ H, (L.filter (G.Adj x)).card = ∑ y ∈ L, (H.filter (G.Adj y)).card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj x y
    · simp [h, h.symm]
    · have h' : ¬ G.Adj y x := fun e => h e.symm
      simp [h, h']
  have hL_ub : ∑ y ∈ L, (H.filter (G.Adj y)).card ≤ 3 * L.card := by
    calc ∑ y ∈ L, (H.filter (G.Adj y)).card
        ≤ ∑ y ∈ L, (G.neighborFinset y).card :=
          sum_le_sum fun y _ => card_le_card fun x hx => (mem_neighborFinset G y x).2 (mem_filter.mp hx).2
      _ = ∑ _y ∈ L, 3 := sum_congr rfl fun y hy => by rw [card_neighborFinset_eq_degree, (mem_filter.mp hy).2]
      _ = 3 * L.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h4H : 4 * H.card ≤ ∑ x ∈ H, G.degree x := by
    calc 4 * H.card = ∑ _x ∈ H, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ H, G.degree x := sum_le_sum fun x hx => (mem_filter.mp hx).2
  change 4 * H.card ≤ 3 * L.card
  rw [hdeg_eq, hdouble] at h4H
  omega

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

private lemma two_ball_trifree_high {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (hind : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    {r : V} (hr : 4 ≤ G.degree r) : 3 * G.degree r + 1 ≤ Fintype.card V := by
  let L1 := G.neighborFinset r
  let ch : V → Finset V := fun b => (G.neighborFinset b).erase r
  have hch_card : ∀ b ∈ L1, (ch b).card = 2 := fun b hb => by
    have hrb : G.Adj r b := (G.mem_neighborFinset r b).mp hb
    have hb3 : G.degree b = 3 := (hind hrb).resolve_left (by omega)
    rw [card_erase_of_mem ((G.mem_neighborFinset b r).mpr hrb.symm), card_neighborFinset_eq_degree, hb3]
  have hch_disj : ∀ b1 ∈ L1, ∀ b2 ∈ L1, b1 ≠ b2 → Disjoint (ch b1) (ch b2) := by
    intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have hrb1 : G.Adj r b1 := (G.mem_neighborFinset r b1).mp hb1
    have hrb2 : G.Adj r b2 := (G.mem_neighborFinset r b2).mp hb2
    have hb1u : G.Adj b1 u := (G.mem_neighborFinset b1 u).mp (mem_of_mem_erase hu1)
    have hb2u : G.Adj b2 u := (G.mem_neighborFinset b2 u).mp (mem_of_mem_erase hu2)
    have hur : u ≠ r := (mem_erase.mp hu1).1
    refine no4 ⟨r, .cons hrb1 (.cons hb1u (.cons hb2u.symm (.cons hrb2.symm .nil))), ?_, rfl⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨Walk.IsPath.mk' ?_, by show 3 ≤ 4; omega⟩
    show [b1, u, b2, r].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨hb1u.ne, hne, hrb1.ne.symm⟩, ⟨hb2u.ne.symm, hur⟩, hrb2.ne.symm⟩
  let L2 := L1.biUnion ch
  have hL2_card : L2.card = 2 * G.degree r := by
    rw [card_biUnion (fun b1 hb1 b2 hb2 hne => hch_disj b1 hb1 b2 hb2 hne),
      sum_congr rfl hch_card, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, mul_comm]
  have hr_not_L1 : r ∉ L1 := fun h => G.loopless.irrefl r ((G.mem_neighborFinset r r).mp h)
  have hdisj : Disjoint (insert r L1) L2 := by
    rw [Finset.disjoint_right]; intro u hu h1
    obtain ⟨b, hb, hbu⟩ := mem_biUnion.mp hu
    rcases mem_insert.mp h1 with rfl | huL1
    · exact (mem_erase.mp hbu).1 rfl
    · exact htri r b u ((G.mem_neighborFinset r b).mp hb)
        ((G.mem_neighborFinset b u).mp (mem_of_mem_erase hbu))
        ((G.mem_neighborFinset r u).mp huL1).symm
  have hle : ((insert r L1) ∪ L2).card ≤ Fintype.card V := by
    rw [← card_univ]; exact card_le_card (subset_univ _)
  rw [card_union_of_disjoint hdisj, card_insert_of_notMem hr_not_L1,
    card_neighborFinset_eq_degree, hL2_card] at hle
  omega

/-- Branch 1: 2-connected cubic `C₄, C₈, C₁₆`-free graphs. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) → Even (Fintype.card V) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 16) →
    16 ≤ Fintype.card V →
    ((∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
      18 ≤ Fintype.card V ∧ (∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length)) →
    ((∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
      (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
      22 ≤ Fintype.card V ∧ (∀ r : V, ∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length)) →
    ((∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
      (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
      (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      34 ≤ Fintype.card V ∧
      ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 7) → 46 ≤ Fintype.card V)) →
    (∀ c : V → Fin 2, (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) →
      (Finset.univ.filter fun v => c v = 0).card = (Finset.univ.filter fun v => c v = 1).card ∧
      (∀ i : Fin 2, 16 ≤ (Finset.univ.filter fun v => c v = i).card) ∧
      32 ≤ Fintype.card V ∧ (∀ r : V, ∃ z : V, c z = c r ∧ ∀ p : G.Walk r z, 4 ≤ p.length)) →
    (∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 5 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

/-- Branch 2: 2-connected non-cubic bipartite `C₄, C₈, C₁₆`-free graphs, independent `V_{≥ 4}`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → 3 ≤ G.minDegree → (∃ r : V, 4 ≤ G.degree r) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 16) →
    4 * (Finset.univ.filter fun x : V => 4 ≤ G.degree x).card ≤
      3 * (Finset.univ.filter fun x : V => G.degree x = 3).card →
    33 ≤ Fintype.card V →
    (∃ c : V → Fin 2, (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) ∧
      ∀ r : V, 4 ≤ G.degree r →
        19 ≤ (Finset.univ.filter fun v => c v = c r).card ∧
        (5 ≤ G.degree r → 36 ≤ Fintype.card V) ∧
        3 * G.degree r + 6 ≤ Fintype.card V ∧
        (∃ z : V, c z = c r ∧ ∀ p : G.Walk r z, 4 ≤ p.length)) →
    (∃ (m : ℕ) (f : Fin m → V), 6 ≤ m ∧ Even m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 5 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

/-- Branch 3: 2-connected non-cubic non-bipartite triangle-free `C₄, C₈, C₁₆`-free graphs, independent `V_{≥ 4}`. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → 3 ≤ G.minDegree → (∃ r : V, 4 ≤ G.degree r) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ ∃ c : V → Fin 2, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 16) →
    4 * (Finset.univ.filter fun x : V => 4 ≤ G.degree x).card ≤
      3 * (Finset.univ.filter fun x : V => G.degree x = 3).card →
    (∀ r : V, 4 ≤ G.degree r → 3 * G.degree r + 1 ≤ Fintype.card V) →
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
      26 ≤ Fintype.card V ∧ ∀ r : V, 4 ≤ G.degree r →
        5 * G.degree r + 6 ≤ Fintype.card V ∧ (∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length)) →
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
      (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      45 ≤ Fintype.card V ∧ ∀ r : V, 4 ≤ G.degree r →
        11 * G.degree r + 1 ≤ Fintype.card V ∧
        ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 7) →
          15 * G.degree r + 1 ≤ Fintype.card V ∧ 61 ≤ Fintype.card V)) →
    (∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 5 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

/-- Branch 4: 2-connected non-cubic triangle-containing `C₄, C₈, C₁₆`-free graphs, independent `V_{≥ 4}`. -/
def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → 3 ≤ G.minDegree → (∃ r : V, 4 ≤ G.degree r) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 16) →
    4 * (Finset.univ.filter fun x : V => 4 ≤ G.degree x).card ≤
      3 * (Finset.univ.filter fun x : V => G.degree x = 3).card →
    12 ≤ Fintype.card V →
    ((∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3) → 15 ≤ Fintype.card V) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      (G.degree a = 3 ∧ G.degree b = 3) ∨
      (G.degree a = 3 ∧ G.degree c = 3) ∨
      (G.degree b = 3 ∧ G.degree c = 3)) →
    (∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 5 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R1.H1 := by
  intro h1 h2 h3 h4 V G _ _ hmin hcut hedge
  classical
  have : Nonempty V := nonempty_of_minDegree_ge3 hmin
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
  have hind : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3 := fun _ _ h => hedge _ _ h
  have hconn : G.Connected := connected_of_two_conn_min3 hdeg3 hcut
  have hbr : ∀ ⦃a b : V⦄, G.Adj a b → ¬ G.IsBridge s(a, b) := fun _ _ h =>
    bridgeless_of_two_conn_min3 hdeg3 hcut h
  by_cases hc4 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4
  · obtain ⟨v, w, hcyc, hlen⟩ := hc4; exact ⟨2, v, w, le_rfl, hcyc, by simpa using hlen⟩
  by_cases hc8 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8
  · obtain ⟨v, w, hcyc, hlen⟩ := hc8; exact ⟨3, v, w, by decide, hcyc, by simpa using hlen⟩
  by_cases hc16 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 16
  · obtain ⟨v, w, hcyc, hlen⟩ := hc16; exact ⟨4, v, w, by decide, hcyc, by simpa using hlen⟩
  have hhole5 := W2HoleP5.exists_hole_ge_five (G := G) hdeg3 hc4
  have hp5 : ∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4 := by
    by_contra hno
    exact hc4 (W2HoleP5.c4_of_p5_free (G := G) hdeg3 hno)
  by_cases hcub : ∀ v : V, G.degree v = 3
  · have hev : Even (Fintype.card V) := even_card_of_cubic hcub
    have h16 : 16 ≤ Fintype.card V := W2CubicC8Bounds.cubic_sixteen_of_no_c4_c8 G hcub hc4 hc8
    have htf : (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
        18 ≤ Fintype.card V ∧ (∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length) := fun htri =>
      W2CubicC8Bounds.cubic_trifree_eighteen_and_diam4_of_no_c4_c8 G hcub htri hc4 hc8
    have hg6 : (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
        (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
        22 ≤ Fintype.card V ∧ (∀ r : V, ∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length) := fun htri no5 =>
      W2CubicC8Bounds.cubic_girth6_twentytwo_and_diam4 G hcub htri hc4 no5 hc8
    have hg7 : (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
        (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
        (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
        34 ≤ Fintype.card V ∧
        ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 7) → 46 ≤ Fintype.card V) :=
      fun htri no5 no6 =>
        let r := W2CubicC8Bounds.cubic_girth7_thirtyfour G hcub htri hc4 no5 no6 hc8
        ⟨r.1, r.2.1⟩
    have hbip_c : ∀ c : V → Fin 2, (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) →
        (Finset.univ.filter fun v => c v = 0).card = (Finset.univ.filter fun v => c v = 1).card ∧
        (∀ i : Fin 2, 16 ≤ (Finset.univ.filter fun v => c v = i).card) ∧
        32 ≤ Fintype.card V ∧ (∀ r : V, ∃ z : V, c z = c r ∧ ∀ p : G.Walk r z, 4 ≤ p.length) :=
      fun c hc => W2BipIndepC8.bipartite_cubic_thirty_two G hcub c hc hc4 hc8
    obtain ⟨k, v, w, hk5, hcyc, hlen⟩ :=
      h1 V G hconn hcub hev hcut hbr hc4 hc8 hc16 h16 htf hg6 hg7 hbip_c hhole5 hp5
    exact ⟨k, v, w, by omega, hcyc, hlen⟩
  · have hex4 : ∃ r : V, 4 ≤ G.degree r := by
      by_contra hnone
      apply hcub
      intro v
      have hge := hdeg3 v
      have hlt : ¬ 4 ≤ G.degree v := fun h => hnone ⟨v, h⟩
      omega
    have hdens := deg3_density hdeg3 hind
    by_cases hbip : ∃ c : V → Fin 2, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v
    · obtain ⟨c, hc⟩ := hbip
      obtain ⟨r0, hr0⟩ := hex4
      have h33 : 33 ≤ Fintype.card V :=
        (W2BipIndepC8.bipartite_noncubic_indep_thirty_three G hdeg3 hind c hc hc4 hc8 r0 hr0).2.1
      have hbip_r : ∀ r : V, 4 ≤ G.degree r →
          19 ≤ (Finset.univ.filter fun v => c v = c r).card ∧
          (5 ≤ G.degree r → 36 ≤ Fintype.card V) ∧
          3 * G.degree r + 6 ≤ Fintype.card V ∧
          (∃ z : V, c z = c r ∧ ∀ p : G.Walk r z, 4 ≤ p.length) := fun r hr =>
        let res := W2BipIndepC8.bipartite_noncubic_indep_thirty_three G hdeg3 hind c hc hc4 hc8 r hr
        ⟨res.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩
      have hhole_even : ∃ (m : ℕ) (f : Fin m → V), 6 ≤ m ∧ Even m ∧ Function.Injective f ∧
          ∀ i j : Fin m, G.Adj (f i) (f j) ↔
            (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
        obtain ⟨m, f, hm5, hinj, hadj⟩ := hhole5
        have hev := even_of_bipartite_hole hc (by omega) hadj
        have hne5 : m ≠ 5 := by rintro rfl; exact absurd hev (by decide)
        exact ⟨m, f, by omega, hev, hinj, hadj⟩
      obtain ⟨k, v, w, hk5, hcyc, hlen⟩ :=
        h2 V G hconn hmin ⟨r0, hr0⟩ hcut hbr hedge hc4 hc8 hc16 hdens h33 ⟨c, hc, hbip_r⟩ hhole_even hp5
      exact ⟨k, v, w, by omega, hcyc, hlen⟩
    · by_cases htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a
      · have h2b : ∀ r : V, 4 ≤ G.degree r → 3 * G.degree r + 1 ≤ Fintype.card V := fun r hr =>
          two_ball_trifree_high htri hc4 hind hr
        have hg6 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
            26 ≤ Fintype.card V ∧ ∀ r : V, 4 ≤ G.degree r →
              5 * G.degree r + 6 ≤ Fintype.card V ∧ (∃ z : V, ∀ p : G.Walk r z, 4 ≤ p.length) := by
          intro no5
          obtain ⟨r0, hr0⟩ := hex4
          refine ⟨(W2NonCubicC8Bounds.noncubic_girth6_bound G hdeg3 hind htri hc4 no5 hc8 r0 hr0).2.2.1,
            fun r hr => ?_⟩
          have res := W2NonCubicC8Bounds.noncubic_girth6_bound G hdeg3 hind htri hc4 no5 hc8 r hr
          exact ⟨res.1, res.2.2.2⟩
        have hg7 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
            (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
            45 ≤ Fintype.card V ∧ ∀ r : V, 4 ≤ G.degree r →
              11 * G.degree r + 1 ≤ Fintype.card V ∧
              ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 7) →
                15 * G.degree r + 1 ≤ Fintype.card V ∧ 61 ≤ Fintype.card V) := by
          intro no5 no6
          obtain ⟨r0, hr0⟩ := hex4
          refine ⟨(W2NonCubicC8Bounds.noncubic_girth7_fortyfive G hdeg3 hind htri hc4 no5 no6 hc8 r0 hr0).2.1,
            fun r hr => ?_⟩
          have res := W2NonCubicC8Bounds.noncubic_girth7_fortyfive G hdeg3 hind htri hc4 no5 no6 hc8 r hr
          exact ⟨res.1, res.2.2.2⟩
        obtain ⟨k, v, w, hk5, hcyc, hlen⟩ :=
          h3 V G hconn hmin hex4 hcut hbr hedge htri hbip hc4 hc8 hc16 hdens h2b hg6 hg7 hhole5 hp5
        exact ⟨k, v, w, by omega, hcyc, hlen⟩
      · have htri_ex : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
          push Not at htri
          exact htri
        have htb := W2NonCubicC8Bounds.noncubic_tri_bound G hdeg3 hind hc4 hc8
        obtain ⟨k, v, w, hk5, hcyc, hlen⟩ :=
          h4 V G hconn hmin hex4 hcut hbr hedge htri_ex hc4 hc8 hc16 hdens (htb.2.2 htri_ex) htb.2.1 htb.1 hhole5 hp5
        exact ⟨k, v, w, by omega, hcyc, hlen⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R2
