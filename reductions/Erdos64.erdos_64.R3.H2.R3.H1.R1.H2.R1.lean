import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1
import Mathlib

/-!
# Minimal Mixed 2-Cut Decomposition Reduction for Erdos64.erdos_64.R3.H2.R3.H1.R1.H2

Given a finite 2-connected graph G with minimum degree >= 3 in which every high-degree edge
(deg a >= 4, deg b >= 4) is separated by a mixed 2-cut (z, S), choosing a mixed 2-cut S of
minimum cardinality yields a connected induced subgraph H = G[S] in which every vertex x != z
has H.degree x >= 3 and NO edge inside S \ {z} joins two vertices of degree >= 4 (proved via
connectedness of both cut sides and cut-crossing minimality). Collapsing the degree-1 case
H.degree z = 1 to G[S \ {z}] reduces the entire problem to a strictly smaller connected
subgraph K that is high-degree-independent outside at most one special vertex r, lifting the
target to k >= 5 (excluding C4, C8, C16) across three branches:
- H1: minimum degree >= 3, triangle-free, |W| >= 10, diam >= 3, induced hole >= 5, induced P5;
- H2: minimum degree >= 3, contains a triangle, diam >= 3, induced hole >= 5, induced P5;
- H3: one degree-2 vertex r, all other degrees >= 3, |W| >= 7.

This is not a proof of the Erdos-Gyarfas conjecture.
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

namespace Diam2Proof
open SimpleGraph Finset
open scoped Classical
private theorem exists_cycle4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
private theorem exists_cycle8 {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (n02 : v0 ≠ v2) (n03 : v0 ≠ v3) (n04 : v0 ≠ v4) (n05 : v0 ≠ v5) (n06 : v0 ≠ v6)
    (n13 : v1 ≠ v3) (n14 : v1 ≠ v4) (n15 : v1 ≠ v5) (n16 : v1 ≠ v6) (n17 : v1 ≠ v7)
    (n24 : v2 ≠ v4) (n25 : v2 ≠ v5) (n26 : v2 ≠ v6) (n27 : v2 ≠ v7)
    (n35 : v3 ≠ v5) (n36 : v3 ≠ v6) (n37 : v3 ≠ v7)
    (n46 : v4 ≠ v6) (n47 : v4 ≠ v7)
    (n57 : v5 ≠ v7) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8 := by
  refine ⟨v0, .cons e01 (.cons e12 (.cons e23 (.cons e34 (.cons e45 (.cons e56 (.cons e67 (.cons e70 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, e01.ne.symm, e12.ne, e23.ne, e34.ne, e45.ne, e56.ne, e67.ne, e70.ne,
    n02.symm, n03.symm, n04.symm, n05.symm, n06.symm,
    n13, n14, n15, n16, n17, n24, n25, n26, n27, n35, n36, n37, n46, n47, n57]
private theorem exists_third_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v) (x a b : V) :
    ∃ y : V, G.Adj x y ∧ y ≠ a ∧ y ≠ b := by
  have hlt : ({a, b} : Finset V).card < (G.neighborFinset x).card := by
    have hcard : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    have hdeg := hmin x
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  obtain ⟨y, hyN, hyAB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hyN
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyAB
  exact ⟨y, hxy, hyAB.1, hyAB.2⟩
private theorem exists_common_nbr {V : Type*} {G : SimpleGraph V}
    (hdiam : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ z : V, G.Adj u z ∧ G.Adj z v := by
  obtain ⟨p, hp⟩ := hdiam u v
  cases p with
  | nil => exact (hne rfl).elim
  | cons h1 p1 =>
    cases p1 with
    | nil => exact (hnadj h1).elim
    | cons h2 p2 =>
      cases p2 with
      | nil => exact ⟨_, h1, h2⟩
      | cons _ _ => simp only [Walk.length_cons] at hp; omega
private theorem tf_edge_c5_no_disjoint_pair {V : Type*} {G : SimpleGraph V}
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {a b u₁ w₁ z₁ u₂ w₂ z₂ : V}
    (hab : G.Adj a b)
    (hu₁b : u₁ ≠ b) (hw₁a : w₁ ≠ a) (hu₂b : u₂ ≠ b) (hw₂a : w₂ ≠ a)
    (hau₁ : G.Adj a u₁) (hu₁z₁ : G.Adj u₁ z₁) (hz₁w₁ : G.Adj z₁ w₁) (hw₁b : G.Adj w₁ b)
    (hau₂ : G.Adj a u₂) (hu₂z₂ : G.Adj u₂ z₂) (hz₂w₂ : G.Adj z₂ w₂) (hw₂b : G.Adj w₂ b) :
    u₁ = u₂ ∨ w₁ = w₂ := by
  by_contra hne
  push Not at hne
  obtain ⟨hu12, hw12⟩ := hne
  have haz₁ : a ≠ z₁ := fun h => htf a b w₁ hab hw₁b.symm (h ▸ hz₁w₁.symm)
  have haz₂ : a ≠ z₂ := fun h => htf a b w₂ hab hw₂b.symm (h ▸ hz₂w₂.symm)
  have hbz₁ : b ≠ z₁ := fun h => htf a b u₁ hab (h ▸ hu₁z₁.symm) hau₁.symm
  have hbz₂ : b ≠ z₂ := fun h => htf a b u₂ hab (h ▸ hu₂z₂.symm) hau₂.symm
  have hu₁w₁ : u₁ ≠ w₁ := fun h => htf a b u₁ hab (h ▸ hw₁b.symm) hau₁.symm
  have hu₁w₂ : u₁ ≠ w₂ := fun h => htf a b u₁ hab (h ▸ hw₂b.symm) hau₁.symm
  have hu₂w₁ : u₂ ≠ w₁ := fun h => htf a b u₂ hab (h ▸ hw₁b.symm) hau₂.symm
  have hu₂w₂ : u₂ ≠ w₂ := fun h => htf a b u₂ hab (h ▸ hw₂b.symm) hau₂.symm
  have hu₁z₂ : u₁ ≠ z₂ := fun h => htf a u₁ u₂ hau₁ (h ▸ hu₂z₂.symm) hau₂.symm
  have hu₂z₁ : u₂ ≠ z₁ := fun h => htf a u₁ u₂ hau₁ (h ▸ hu₁z₁) hau₂.symm
  have hw₁z₂ : w₁ ≠ z₂ := fun h => htf b w₁ w₂ hw₁b.symm (h ▸ hz₂w₂) hw₂b
  have hw₂z₁ : w₂ ≠ z₁ := fun h => htf b w₁ w₂ hw₁b.symm (h ▸ hz₁w₁.symm) hw₂b
  have hz12 : z₁ ≠ z₂ := fun h => by
    obtain ⟨w, c, hc, hl⟩ := exists_cycle4 hau₁ hu₁z₁ (h ▸ hu₂z₂.symm) hau₂.symm haz₁ hu12
    exact hno4 w c hc hl
  obtain ⟨w, c, hc, hl⟩ := exists_cycle8
    hau₁ hu₁z₁ hz₁w₁ hw₁b hw₂b.symm hz₂w₂.symm hu₂z₂.symm hau₂.symm
    haz₁ hw₁a.symm hab.ne hw₂a.symm haz₂
    hu₁w₁ hu₁b hu₁w₂ hu₁z₂ hu12
    hbz₁.symm hw₂z₁.symm hz12 hu₂z₁.symm
    hw12 hw₁z₂ hu₂w₁.symm
    hbz₂ hu₂b.symm
    hu₂w₂.symm
  exact hno8 w c hc hl
private theorem tf_no_diam2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : Nonempty V) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    (hdiam : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) : False := by
  obtain ⟨a⟩ := hne
  have hda : 3 ≤ (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]; exact hmin a
  obtain ⟨b, hbN⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card)
  have hab : G.Adj a b := (G.mem_neighborFinset a b).mp hbN
  have hda_rem : 2 ≤ ((G.neighborFinset a).erase b).card := by
    rw [Finset.card_erase_of_mem hbN]; omega
  obtain ⟨u₁, hu₁m, u₂, hu₂m, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset a).erase b).card)
  have hu₁b : u₁ ≠ b := (Finset.mem_erase.mp hu₁m).1
  have hu₂b : u₂ ≠ b := (Finset.mem_erase.mp hu₂m).1
  have hau₁ : G.Adj a u₁ := (G.mem_neighborFinset a u₁).mp (Finset.mem_erase.mp hu₁m).2
  have hau₂ : G.Adj a u₂ := (G.mem_neighborFinset a u₂).mp (Finset.mem_erase.mp hu₂m).2
  have hdb : 3 ≤ (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]; exact hmin b
  have haNb : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
  have hdb_rem : 2 ≤ ((G.neighborFinset b).erase a).card := by
    rw [Finset.card_erase_of_mem haNb]; omega
  obtain ⟨w₁, hw₁m, w₂, hw₂m, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset b).erase a).card)
  have hw₁a : w₁ ≠ a := (Finset.mem_erase.mp hw₁m).1
  have hw₂a : w₂ ≠ a := (Finset.mem_erase.mp hw₂m).1
  have hbw₁ : G.Adj b w₁ := (G.mem_neighborFinset b w₁).mp (Finset.mem_erase.mp hw₁m).2
  have hbw₂ : G.Adj b w₂ := (G.mem_neighborFinset b w₂).mp (Finset.mem_erase.mp hw₂m).2
  have hpair : ∀ u w, G.Adj a u → u ≠ b → G.Adj b w → w ≠ a →
      ∃ z, G.Adj u z ∧ G.Adj z w := by
    intro u w hau hub hbw hwa
    have huw_ne : u ≠ w := fun h => htf a b u hab (h ▸ hbw) hau.symm
    have huw_nadj : ¬ G.Adj u w := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hau h hbw.symm hab.symm hwa.symm hub
      exact hno4 r c hc hl
    exact exists_common_nbr hdiam huw_ne huw_nadj
  obtain ⟨z₁, hu₁z₁, hz₁w₁⟩ := hpair u₁ w₁ hau₁ hu₁b hbw₁ hw₁a
  obtain ⟨z₂, hu₂z₂, hz₂w₂⟩ := hpair u₂ w₂ hau₂ hu₂b hbw₂ hw₂a
  rcases tf_edge_c5_no_disjoint_pair htf hno4 hno8 hab hu₁b hw₁a hu₂b hw₂a
      hau₁ hu₁z₁ hz₁w₁ hbw₁.symm hau₂ hu₂z₂ hz₂w₂ hbw₂.symm with h | h
  · exact hu12 h
  · exact hw12 h
theorem diam2_has_c4_or_c8 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin_deg : 3 ≤ G.minDegree)
    (hdiam : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  by_contra hno
  have hne : Nonempty V := by
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    have h0 : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
    omega
  have hmin : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hmin_deg (G.minDegree_le_degree v)
  have hmin_cl : ∀ (v : V) (i : Fintype (G.neighborSet v)), 3 ≤ @SimpleGraph.degree V G v i :=
    fun v _ => by convert hmin v
  have hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 := fun w c hc hl =>
    hno ⟨2, w, c, by omega, hc, by simpa using hl⟩
  have hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8 := fun w c hc hl =>
    hno ⟨3, w, c, by omega, hc, by simpa using hl⟩
  by_cases htri : ∃ v a b : V, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v
  · obtain ⟨v, a, b, hva, hab, hbv⟩ := htri
    obtain ⟨a', haa', ha'v, ha'b⟩ := exists_third_nbr (fun x => hmin_cl x _) a v b
    obtain ⟨b', hbb', hb'v, hb'a⟩ := exists_third_nbr (fun x => hmin_cl x _) b v a
    have hna'v : ¬ G.Adj a' v := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hbv.symm hab.symm haa' h hva.ne ha'b.symm
      exact hno4 r c hc hl
    have hna'b : ¬ G.Adj a' b := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hbv hva haa' h hab.ne.symm ha'v.symm
      exact hno4 r c hc hl
    have hnb'v : ¬ G.Adj b' v := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hva hab hbb' h hbv.ne.symm hb'a.symm
      exact hno4 r c hc hl
    have hnb'a : ¬ G.Adj b' a := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hva.symm hbv.symm hbb' h hab.ne hb'v.symm
      exact hno4 r c hc hl
    have ha'b' : a' ≠ b' := fun h => hna'b (h ▸ hbb'.symm)
    have hna'b' : ¬ G.Adj a' b' := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 haa' h hbb'.symm hab.symm hb'a.symm ha'b
      exact hno4 r c hc hl
    obtain ⟨z, ha'z, hzb'⟩ := exists_common_nbr hdiam ha'b' hna'b'
    have hzv : z ≠ v := fun h => hna'v (h ▸ ha'z)
    have hza : z ≠ a := fun h => hnb'a (h ▸ hzb'.symm)
    have hzb : z ≠ b := fun h => hna'b (h ▸ ha'z)
    have hnzv : ¬ G.Adj z v := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hva haa' ha'z h ha'v.symm hza.symm
      exact hno4 r c hc hl
    have hnza : ¬ G.Adj z a := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hab hbb' hzb'.symm h hb'a.symm hzb.symm
      exact hno4 r c hc hl
    have hnzb : ¬ G.Adj z b := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hab.symm haa' ha'z h ha'b.symm hza.symm
      exact hno4 r c hc hl
    obtain ⟨w, hzw, hwv⟩ := exists_common_nbr hdiam hzv hnzv
    have hwa : w ≠ a := fun h => hnza (h ▸ hzw)
    have hwb : w ≠ b := fun h => hnzb (h ▸ hzw)
    have hwa' : w ≠ a' := fun h => hna'v (h ▸ hwv)
    have hwb' : w ≠ b' := fun h => hnb'v (h ▸ hwv)
    have hnwa : ¬ G.Adj w a := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 h hab hbv hwv.symm hwb hva.ne.symm
      exact hno4 r c hc hl
    have hnwb : ¬ G.Adj w b := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 h hab.symm hva.symm hwv.symm hwa hbv.ne
      exact hno4 r c hc hl
    have hnwa' : ¬ G.Adj w a' := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 h haa'.symm hva.symm hwv.symm hwa ha'v
      exact hno4 r c hc hl
    have hnwb' : ¬ G.Adj w b' := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 h hbb'.symm hbv hwv.symm hwb hb'v
      exact hno4 r c hc hl
    obtain ⟨w', hww', hw'v, hw'z⟩ := exists_third_nbr (fun x => hmin_cl x _) w v z
    have hw'a : w' ≠ a := fun h => hnwa (h ▸ hww')
    have hw'b : w' ≠ b := fun h => hnwb (h ▸ hww')
    have hw'a' : w' ≠ a' := fun h => hnwa' (h ▸ hww')
    have hw'b' : w' ≠ b' := fun h => hnwb' (h ▸ hww')
    have hnw'a : ¬ G.Adj w' a := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hwv.symm hww' h hva.symm hw'v.symm hwa
      exact hno4 r c hc hl
    have hnw'b : ¬ G.Adj w' b := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hwv.symm hww' h hbv hw'v.symm hwb
      exact hno4 r c hc hl
    by_cases hw'z_adj : G.Adj w' z
    ·
      have hnw'v : ¬ G.Adj w' v := fun h => by
        obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hwv.symm hzw.symm hw'z_adj.symm h hzv.symm hww'.ne
        exact hno4 r c hc hl
      have hnw'a' : ¬ G.Adj w' a' := fun h => by
        obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hww' h ha'z hzw hwa' hw'z
        exact hno4 r c hc hl
      have hnw'b' : ¬ G.Adj w' b' := fun h => by
        obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hww' h hzb'.symm hzw hwb' hw'z
        exact hno4 r c hc hl
      obtain ⟨w'', hw'w'', hw''w, hw''z⟩ := exists_third_nbr (fun x => hmin_cl x _) w' w z
      have hw''v : w'' ≠ v := fun h => hnw'v (h ▸ hw'w'')
      have hw''a : w'' ≠ a := fun h => hnw'a (h ▸ hw'w'')
      have hw''b : w'' ≠ b := fun h => hnw'b (h ▸ hw'w'')
      have hw''a' : w'' ≠ a' := fun h => hnw'a' (h ▸ hw'w'')
      have hw''b' : w'' ≠ b' := fun h => hnw'b' (h ▸ hw'w'')
      by_cases hw''a_adj : G.Adj w'' a
      ·
        obtain ⟨r, c, hc, hl⟩ := exists_cycle8
          hbv.symm hbb' hzb'.symm hzw hww' hw'w'' hw''a_adj hva.symm
          hb'v.symm hzv.symm hwv.ne.symm hw'v.symm hw''v.symm
          hzb.symm hwb.symm hw'b.symm hw''b.symm hab.ne.symm
          hwb'.symm hw'b'.symm hw''b'.symm hb'a
          hw'z.symm hw''z.symm hza
          hw''w.symm hwa
          hw'a
        exact hno8 r c hc hl
      · by_cases hw''b_adj : G.Adj w'' b
        ·
          obtain ⟨r, c, hc, hl⟩ := exists_cycle8
            hva haa' ha'z hzw hww' hw'w'' hw''b_adj hbv
            ha'v.symm hzv.symm hwv.ne.symm hw'v.symm hw''v.symm
            hza.symm hwa.symm hw'a.symm hw''a.symm hab.ne
            hwa'.symm hw'a'.symm hw''a'.symm ha'b
            hw'z.symm hw''z.symm hzb
            hw''w.symm hwb
            hw'b
          exact hno8 r c hc hl
        · have hnw''v : ¬ G.Adj w'' v := fun h => by
            obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hwv.symm hww' hw'w'' h hw'v.symm hw''w.symm
            exact hno4 r c hc hl
          obtain ⟨q, hw''q, hqv⟩ := exists_common_nbr hdiam hw''v hnw''v
          have hqa : q ≠ a := fun h => hw''a_adj (h ▸ hw''q)
          have hqb : q ≠ b := fun h => hw''b_adj (h ▸ hw''q)
          have hqa' : q ≠ a' := fun h => hna'v (h ▸ hqv)
          have hqz : q ≠ z := fun h => hnzv (h ▸ hqv)
          have hqw' : q ≠ w' := fun h => hnw'v (h ▸ hqv)
          obtain ⟨r, c, hc, hl⟩ := exists_cycle8
            hbv.symm hab.symm haa' ha'z hw'z_adj.symm hw'w'' hw''q hqv
            hva.ne ha'v.symm hzv.symm hw'v.symm hw''v.symm
            ha'b.symm hzb.symm hw'b.symm hw''b.symm hqb.symm
            hza.symm hw'a.symm hw''a.symm hqa.symm
            hw'a'.symm hw''a'.symm hqa'.symm
            hw''z.symm hqz.symm
            hqw'.symm
          exact hno8 r c hc hl
    ·
      by_cases hw'a'_adj : G.Adj w' a'
      · have hnw'b' : ¬ G.Adj w' b' := fun h => by
          obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hw'a'_adj ha'z hzb' h.symm hw'z ha'b'
          exact hno4 r c hc hl
        obtain ⟨p, hw'p, hpb'⟩ := exists_common_nbr hdiam hw'b' hnw'b'
        have hpa : p ≠ a := fun h => hnw'a (h ▸ hw'p)
        have hpb : p ≠ b := fun h => hnw'b (h ▸ hw'p)
        have hpa' : p ≠ a' := fun h => hna'b' (h ▸ hpb')
        have hpz : p ≠ z := fun h => hw'z_adj (h ▸ hw'p)
        have hpw : p ≠ w := fun h => hnwb' (h ▸ hpb')
        obtain ⟨r, c, hc, hl⟩ := exists_cycle8
          hw'p hpb' hbb'.symm hab.symm haa' ha'z hzw hww'
          hw'b' hw'b hw'a hw'a' hw'z
          hpb hpa hpa' hpz hpw
          hb'a ha'b'.symm hzb'.ne.symm hwb'.symm
          ha'b.symm hzb.symm hwb.symm
          hza.symm hwa.symm
          hwa'.symm
        exact hno8 r c hc hl
      · obtain ⟨p, hw'p, hpa'⟩ := exists_common_nbr hdiam hw'a' hw'a'_adj
        have hpa : p ≠ a := fun h => hnw'a (h ▸ hw'p)
        have hpb : p ≠ b := fun h => hnw'b (h ▸ hw'p)
        have hpb' : p ≠ b' := fun h => hna'b' (h ▸ hpa'.symm)
        have hpz : p ≠ z := fun h => hw'z_adj (h ▸ hw'p)
        have hpw : p ≠ w := fun h => hnwa' (h ▸ hpa')
        obtain ⟨r, c, hc, hl⟩ := exists_cycle8
          hw'p hpa' haa'.symm hab hbb' hzb'.symm hzw hww'
          hw'a' hw'a hw'b hw'b' hw'z
          hpa hpb hpb' hpz hpw
          ha'b ha'b' ha'z.ne hwa'.symm
          hb'a.symm hza.symm hwa.symm
          hzb.symm hwb.symm
          hwb'.symm
        exact hno8 r c hc hl
  · have htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj z x := fun x y z h1 h2 h3 =>
      htri ⟨x, y, z, h1, h2, h3⟩
    exact tf_no_diam2 hne (fun x => hmin_cl x _) htf hno4 hno8 hdiam
end Diam2Proof

namespace W2MixedCutDecomp
open SimpleGraph Finset
private lemma mem_sym2_eq_iff {V : Type*} {x y a b : V} :
    s(x, y) = s(a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) :=
  Sym2.eq_iff
private def IsMixedCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∃ z a b : V, z ∈ S ∧ a ∈ S ∧ a ≠ z ∧ b ∉ S ∧
    G.Adj a b ∧ 3 < G.degree a ∧ 3 < G.degree b ∧
    ∀ x ∈ S, x ≠ z → ∀ y, y ∉ S → G.Adj x y → s(x, y) = s(a, b)
private lemma mixedCut_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {z a b : V}
    (hz : z ∈ S) (ha : a ∈ S) (haz : a ≠ z) (hb : b ∉ S)
    (hab : G.Adj a b) (hda : 3 < G.degree a) (hdb : 3 < G.degree b)
    (hcut : ∀ x ∈ S, x ≠ z → ∀ y, y ∉ S → G.Adj x y → s(x, y) = s(a, b)) :
    let S' : Finset V := insert z (univ \ S)
    z ∈ S' ∧ b ∈ S' ∧ b ≠ z ∧ a ∉ S' ∧
      G.Adj b a ∧ 3 < G.degree b ∧ 3 < G.degree a ∧
      ∀ x ∈ S', x ≠ z → ∀ y, y ∉ S' → G.Adj x y → s(x, y) = s(b, a) := by
  intro S'
  have hbz : b ≠ z := fun h => hb (h ▸ hz)
  have hz' : z ∈ S' := mem_insert_self z _
  have hb' : b ∈ S' := mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ b, hb⟩)
  have ha' : a ∉ S' := by
    simp only [S', mem_insert, mem_sdiff, mem_univ, true_and, not_or]
    exact ⟨haz, not_not.mpr ha⟩
  refine ⟨hz', hb', hbz, ha', hab.symm, hdb, hda, ?_⟩
  intro x hx hxz y hy hxy
  have hx_notS : x ∉ S := by
    simp only [S', mem_insert, mem_sdiff, mem_univ, true_and] at hx
    exact hx.resolve_left hxz
  have hy_S : y ∈ S ∧ y ≠ z := by
    simp only [S', mem_insert, mem_sdiff, mem_univ, true_and, not_or, not_not] at hy
    exact ⟨hy.2, hy.1⟩
  have heq := hcut y hy_S.1 hy_S.2 x hx_notS hxy.symm
  rw [Sym2.eq_swap] at heq
  rw [heq, Sym2.eq_swap]
private lemma cut_side_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hblock : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    {S : Finset V} {z a b : V}
    (ha : a ∈ S) (haz : a ≠ z) (hb : b ∉ S)
    (hcut : ∀ x ∈ S, x ≠ z → ∀ y, y ∉ S → G.Adj x y → s(x, y) = s(a, b)) :
    (G.induce (S.erase z : Set V)).Connected := by
  classical
  let K := G.induce (S.erase z : Set V)
  have ha_er : a ∈ S.erase z := mem_erase.mpr ⟨haz, ha⟩
  have hreach_a : ∀ x : S.erase z, K.Reachable ⟨a, ha_er⟩ x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot
    let T : Set V := {x | x = z ∨ ∃ hx : x ∈ S.erase z, ¬ K.Reachable ⟨a, ha_er⟩ ⟨x, hx⟩}
    have hzT : z ∈ T := Or.inl rfl
    have hwT : w.val ∈ T ∧ w.val ≠ z :=
      ⟨Or.inr ⟨w.property, hw⟩, (mem_erase.mp w.property).1⟩
    have ha_notT : a ∉ T := by
      rintro (rfl | ⟨hx, hnr⟩)
      · exact haz rfl
      · exact hnr (Reachable.refl _)
    obtain ⟨x, hxT, hxz, y, hy_notT, hxy⟩ := hblock z T hzT ⟨w.val, hwT.1, hwT.2⟩ ⟨a, ha_notT⟩
    obtain ⟨hx_er, hx_nr⟩ := hxT.resolve_left hxz
    have hxS : x ∈ S := (mem_erase.mp hx_er).2
    have hxa : x ≠ a := fun h => hx_nr (by subst h; exact Reachable.refl _)
    have hyz : y ≠ z := fun h => hy_notT (Or.inl h)
    by_cases hyS : y ∈ S
    · have hy_er : y ∈ S.erase z := mem_erase.mpr ⟨hyz, hyS⟩
      have hy_r : K.Reachable ⟨a, ha_er⟩ ⟨y, hy_er⟩ := by
        by_contra hnr
        exact hy_notT (Or.inr ⟨hy_er, hnr⟩)
      have hK_adj : K.Adj ⟨y, hy_er⟩ ⟨x, hx_er⟩ := hxy.symm
      exact hx_nr (hy_r.trans hK_adj.reachable)
    · have heq := hcut x hxS hxz y hyS hxy
      rcases mem_sym2_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hxa rfl
      · exact hb hxS
  have : Nonempty (S.erase z : Set V) := ⟨⟨a, ha_er⟩⟩
  refine SimpleGraph.Connected.mk (fun u v => (hreach_a u).symm.trans (hreach_a v))
private lemma walk_mem_of_not_cross {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A : Set V)
    (hstep : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A) :
    ∀ {u v : V}, G.Walk u v → u ∈ A → v ∈ A := by
  intro u v p
  induction p with
  | nil => exact id
  | cons hadj _ ih => intro hu; exact ih (hstep _ hu _ hadj)
theorem exists_minimal_cut_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hblock : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    (hhigh : ∃ a b : V, G.Adj a b ∧ 3 < G.degree a ∧ 3 < G.degree b)
    (hcuts : ∀ a b : V, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
      ∃ z : V, ∃ S : Set V, z ∈ S ∧
        ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
        ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) :
    ∃ (S : Finset V) (z : V) (_hz : z ∈ S),
      let H := G.induce (S : Set V)
      H.Connected ∧
      (G.induce (S.erase z : Set V)).Connected ∧
      (∀ x : S, x.val ≠ z → 3 ≤ H.degree x) ∧
      (∀ x y : S, H.Adj x y → x.val ≠ z → y.val ≠ z → H.degree x = 3 ∨ H.degree y = 3) := by
  classical
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => hmin.trans (G.minDegree_le_degree v)
  have hex_cut : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ IsMixedCut G S := by
    obtain ⟨a, b, hab, hda, hdb⟩ := hhigh
    obtain ⟨z, S0, hz0, hside, hcut0⟩ := hcuts a b hab hda hdb
    let Sf : Finset V := S0.toFinset
    have hmem : ∀ x, x ∈ Sf ↔ x ∈ S0 := fun x => Set.mem_toFinset
    rcases hside with ⟨ha, haz, hb⟩ | ⟨hb, hbz, ha⟩
    · exact ⟨Sf.card, Sf, rfl, z, a, b, (hmem z).mpr hz0, (hmem a).mpr ha, haz,
        fun h => hb ((hmem b).mp h), hab, hda, hdb,
        fun x hx hxz y hy hxy => hcut0 x ((hmem x).mp hx) hxz y (fun h => hy ((hmem y).mpr h)) hxy⟩
    · refine ⟨Sf.card, Sf, rfl, z, b, a, (hmem z).mpr hz0, (hmem b).mpr hb, hbz,
        fun h => ha ((hmem a).mp h), hab.symm, hdb, hda, ?_⟩
      intro x hx hxz y hy hxy
      have heq := hcut0 x ((hmem x).mp hx) hxz y (fun h => hy ((hmem y).mpr h)) hxy
      rw [heq, Sym2.eq_swap]
  let n0 := Nat.find hex_cut
  obtain ⟨S, hScard, z, a, b, hzS, haS, haz, hbS, hab, hda, hdb, hcut⟩ := Nat.find_spec hex_cut
  have hS_min : ∀ S' : Finset V, IsMixedCut G S' → S.card ≤ S'.card := by
    intro S' hS'
    rw [hScard]
    exact Nat.find_min' hex_cut ⟨S', rfl, hS'⟩
  have hconn_er : (G.induce (S.erase z : Set V)).Connected :=
    cut_side_connected G hblock haS haz hbS hcut
  have hcompl := mixedCut_compl G hzS haS haz hbS hab hda hdb hcut
  let Sc : Finset V := insert z (univ \ S)
  let Uout : Finset V := univ \ S
  have hSc_er : Sc.erase z = Uout := by
    ext x
    simp only [Sc, Uout, mem_erase, mem_insert, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨hxz, rfl | hx⟩
      · exact (hxz rfl).elim
      · exact hx
    · intro hx; exact ⟨fun h => hx (h ▸ hzS), Or.inr hx⟩
  have hconn_out : (G.induce (Uout : Set V)).Connected := by
    have h1 := cut_side_connected G hblock hcompl.2.1 hcompl.2.2.1 hcompl.2.2.2.1
      hcompl.2.2.2.2.2.2.2
    change (G.induce (Sc.erase z : Set V)).Connected at h1
    rwa [hSc_er] at h1
  have hz_has_nbr : ∃ w ∈ S.erase z, G.Adj z w := by
    have ha_ge2 : 2 ≤ ((G.neighborFinset a).erase b |>.erase z).card := by
      have h1 : (G.neighborFinset a).card = G.degree a := card_neighborFinset_eq_degree G a
      have h2 : ((G.neighborFinset a).erase b).card = G.degree a - 1 := by
        rw [card_erase_of_mem ((G.mem_neighborFinset a b).mpr hab), h1]
      have h3 : ((G.neighborFinset a).erase b).card - 1 ≤ (((G.neighborFinset a).erase b).erase z).card := by
        by_cases hmem : z ∈ (G.neighborFinset a).erase b
        · rw [card_erase_of_mem hmem]
        · rw [erase_eq_of_notMem hmem]; omega
      omega
    obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset a).erase b |>.erase z).card)
    have hw0_z : w0 ≠ z := (mem_erase.mp hw0).1
    have hw0_b : w0 ≠ b := (mem_erase.mp (mem_erase.mp hw0).2).1
    have haw0 : G.Adj a w0 := (G.mem_neighborFinset a w0).mp (mem_erase.mp (mem_erase.mp hw0).2).2
    have hw0S : w0 ∈ S := by
      by_contra hnot
      have heq := hcut a haS haz w0 hnot haw0
      rcases mem_sym2_eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hw0_b rfl
      · exact hbS (h1 ▸ haS)
    have hwa0 : w0 ≠ a := haw0.ne.symm
    have hz_not : z ∉ (S.erase z : Set V) := by simp
    obtain ⟨x, hx_er, hxa, y, hy_not, hxy⟩ :=
      hblock a (S.erase z : Set V) (mem_erase.mpr ⟨haz, haS⟩)
        ⟨w0, mem_erase.mpr ⟨hw0_z, hw0S⟩, hwa0⟩ ⟨z, hz_not⟩
    have hxS : x ∈ S := (mem_erase.mp hx_er).2
    have hxz : x ≠ z := (mem_erase.mp hx_er).1
    have hyS : y ∈ S := by
      by_contra hnot
      have heq := hcut x hxS hxz y hnot hxy
      rcases mem_sym2_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hxa rfl
      · exact hbS hxS
    have hyz : y = z := by
      by_contra hne
      exact hy_not (mem_erase.mpr ⟨hne, hyS⟩)
    rw [hyz] at hxy
    exact ⟨x, hx_er, hxy.symm⟩
  let H := G.induce (S : Set V)
  have hH_conn : H.Connected := by
    obtain ⟨w0, hw0_er, hzw0⟩ := hz_has_nbr
    have hreach_z : ∀ x : S, H.Reachable ⟨z, hzS⟩ x := by
      intro x
      by_cases hxz : x.val = z
      · have : x = ⟨z, hzS⟩ := Subtype.ext hxz; rw [this]
      · have hx_er : x.val ∈ S.erase z := mem_erase.mpr ⟨hxz, x.property⟩
        obtain ⟨p⟩ := hconn_er ⟨w0, hw0_er⟩ ⟨x.val, hx_er⟩
        have hlift_p : H.Reachable ⟨w0, (mem_erase.mp hw0_er).2⟩ x := by
          let φ : (G.induce (S.erase z : Set V)) →g H :=
            ⟨fun u => ⟨u.val, (mem_erase.mp u.property).2⟩, fun h => h⟩
          exact ⟨p.map φ⟩
        have hstep : H.Adj ⟨z, hzS⟩ ⟨w0, (mem_erase.mp hw0_er).2⟩ := hzw0
        exact hstep.reachable.trans hlift_p
    have : Nonempty (S : Set V) := ⟨⟨z, hzS⟩⟩
    exact SimpleGraph.Connected.mk (fun u v => (hreach_z u).symm.trans (hreach_z v))
  have hH_deg_other : ∀ x : S, x.val ≠ z → x.val ≠ a → H.degree x = G.degree x.val := by
    intro x hxz hxa
    have hsub : G.neighborSet x.val ⊆ (S : Set V) := by
      intro y hxy
      by_contra hy_notS
      have heq := hcut x.val x.property hxz y hy_notS hxy
      rcases mem_sym2_eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxa h1
      · exact hbS (h1 ▸ x.property)
    convert SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (s := (S : Set V)) hsub
  have hH_deg_a : H.degree ⟨a, haS⟩ = G.degree a - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have himg : (H.neighborFinset ⟨a, haS⟩).image Subtype.val = (G.neighborFinset a).erase b := by
      ext y
      simp only [mem_image, H.mem_neighborFinset, mem_erase, G.mem_neighborFinset]
      constructor
      · rintro ⟨⟨y', hy'S⟩, hay', rfl⟩
        exact ⟨fun h => hbS (h ▸ hy'S), hay'⟩
      · rintro ⟨hyb, hay⟩
        have hyS : y ∈ S := by
          by_contra hnot
          have heq := hcut a haS haz y hnot hay
          rcases mem_sym2_eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hyb rfl
          · exact hbS (h1 ▸ haS)
        exact ⟨⟨y, hyS⟩, hay, rfl⟩
    rw [← card_image_of_injective _ Subtype.val_injective, himg,
      card_erase_of_mem ((G.mem_neighborFinset a b).mpr hab), card_neighborFinset_eq_degree]
  have hH_deg3 : ∀ x : S, x.val ≠ z → 3 ≤ H.degree x := by
    intro x hxz
    by_cases hxa : x.val = a
    · have : x = ⟨a, haS⟩ := Subtype.ext hxa
      rw [this, hH_deg_a]; omega
    · rw [hH_deg_other x hxz hxa]; exact hdeg3 x.val
  have hno_high_in : ∀ u v : V, u ∈ S → v ∈ S → u ≠ z → v ≠ z → G.Adj u v →
      ¬ (3 < G.degree u ∧ 3 < G.degree v) := by
    intro u v huS hvS huz hvz huv ⟨hdu, hdv⟩
    obtain ⟨z', S0, hz'0, hside, hcut0⟩ := hcuts u v huv hdu hdv
    let S' : Finset V := S0.toFinset
    have hmem' : ∀ x, x ∈ S' ↔ x ∈ S0 := fun x => Set.mem_toFinset
    have hcut_sym : ∃ A' B' : Finset V,
        z' ∈ A' ∧ z' ∈ B' ∧
        (∀ x, x ∈ A' ∨ x ∈ B') ∧ (∀ x, x ∈ A' → x ∈ B' → x = z') ∧
        ((u ∈ A' ∧ u ≠ z' ∧ v ∈ B' ∧ v ≠ z') ∨ (v ∈ A' ∧ v ≠ z' ∧ u ∈ B' ∧ u ≠ z')) ∧
        IsMixedCut G A' ∧ IsMixedCut G B' ∧
        (∀ x ∈ A', x ≠ z' → ∀ y ∈ B', y ≠ z' → G.Adj x y → s(x, y) = s(u, v)) := by
      rcases hside with ⟨hu0, huz', hv0⟩ | ⟨hv0, hvz', hu0⟩
      · have hA_cut : ∀ x ∈ S', x ≠ z' → ∀ y, y ∉ S' → G.Adj x y → s(x, y) = s(u, v) :=
          fun x hx hxz' y hy hxy =>
            hcut0 x ((hmem' x).mp hx) hxz' y (fun h => hy ((hmem' y).mpr h)) hxy
        have hcomp' := mixedCut_compl G ((hmem' z').mpr hz'0) ((hmem' u).mpr hu0) huz'
          (fun h => hv0 ((hmem' v).mp h)) huv hdu hdv hA_cut
        let B' := insert z' (univ \ S')
        refine ⟨S', B', (hmem' z').mpr hz'0, hcomp'.1, ?_, ?_,
          Or.inl ⟨(hmem' u).mpr hu0, huz', hcomp'.2.1, hcomp'.2.2.1⟩,
          ⟨z', u, v, (hmem' z').mpr hz'0, (hmem' u).mpr hu0, huz',
            fun h => hv0 ((hmem' v).mp h), huv, hdu, hdv, hA_cut⟩,
          ⟨z', v, u, hcomp'.1, hcomp'.2.1, hcomp'.2.2.1, hcomp'.2.2.2.1,
            hcomp'.2.2.2.2.1, hcomp'.2.2.2.2.2.1, hcomp'.2.2.2.2.2.2.1, hcomp'.2.2.2.2.2.2.2⟩,
          ?_⟩
        · intro x; by_cases hx : x ∈ S'
          · exact Or.inl hx
          · exact Or.inr (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ x, hx⟩))
        · intro x hxA hxB
          simp only [B', mem_insert, mem_sdiff, mem_univ, true_and] at hxB
          exact hxB.resolve_right (not_not.mpr hxA)
        · intro x hxA hxz' y hyB hyz' hxy
          have hy_notA : y ∉ S' := by
            simp only [B', mem_insert, mem_sdiff, mem_univ, true_and] at hyB
            exact hyB.resolve_left hyz'
          exact hA_cut x hxA hxz' y hy_notA hxy
      · have hA_cut : ∀ x ∈ S', x ≠ z' → ∀ y, y ∉ S' → G.Adj x y → s(x, y) = s(v, u) := by
          intro x hx hxz' y hy hxy
          have heq := hcut0 x ((hmem' x).mp hx) hxz' y (fun h => hy ((hmem' y).mpr h)) hxy
          rw [heq, Sym2.eq_swap]
        have hcomp' := mixedCut_compl G ((hmem' z').mpr hz'0) ((hmem' v).mpr hv0) hvz'
          (fun h => hu0 ((hmem' u).mp h)) huv.symm hdv hdu hA_cut
        let B' := insert z' (univ \ S')
        refine ⟨S', B', (hmem' z').mpr hz'0, hcomp'.1, ?_, ?_,
          Or.inr ⟨(hmem' v).mpr hv0, hvz', hcomp'.2.1, hcomp'.2.2.1⟩,
          ⟨z', v, u, (hmem' z').mpr hz'0, (hmem' v).mpr hv0, hvz',
            fun h => hu0 ((hmem' u).mp h), huv.symm, hdv, hdu, hA_cut⟩,
          ⟨z', u, v, hcomp'.1, hcomp'.2.1, hcomp'.2.2.1, hcomp'.2.2.2.1,
            hcomp'.2.2.2.2.1, hcomp'.2.2.2.2.2.1, hcomp'.2.2.2.2.2.2.1, hcomp'.2.2.2.2.2.2.2⟩,
          ?_⟩
        · intro x; by_cases hx : x ∈ S'
          · exact Or.inl hx
          · exact Or.inr (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ x, hx⟩))
        · intro x hxA hxB
          simp only [B', mem_insert, mem_sdiff, mem_univ, true_and] at hxB
          exact hxB.resolve_right (not_not.mpr hxA)
        · intro x hxA hxz' y hyB hyz' hxy
          have hy_notA : y ∉ S' := by
            simp only [B', mem_insert, mem_sdiff, mem_univ, true_and] at hyB
            exact hyB.resolve_left hyz'
          have heq := hA_cut x hxA hxz' y hy_notA hxy
          rw [heq, Sym2.eq_swap]
    obtain ⟨A', B', hz'A, hz'B, hcov, hinter, hsep, hmcA, hmcB, hcross⟩ := hcut_sym
    by_cases hz'S : z' ∈ S
    · have hbn : b ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ b, hbS⟩
      have hbz' : b ≠ z' := fun h => hbS (h ▸ hz'S)
      rcases hcov b with hbA | hbB
      ·
        have hout_A : ∀ y, y ∉ S → y ∈ A' ∧ y ≠ z' := by
          intro y hyS
          have hyn : y ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ y, hyS⟩
          obtain ⟨p⟩ := hconn_out ⟨b, hbn⟩ ⟨y, hyn⟩
          exact walk_mem_of_not_cross (G.induce (Uout : Set V))
            {w | w.val ∈ A' ∧ w.val ≠ z'}
            (fun x hx w hxw => by
              have hwS : w.val ∉ S := (mem_sdiff.mp w.property).2
              have hwz' : w.val ≠ z' := fun h => hwS (h ▸ hz'S)
              rcases hcov w.val with hwA | hwB
              · exact ⟨hwA, hwz'⟩
              · have heq := hcross x.val hx.1 hx.2 w.val hwB hwz' hxw
                have hxS : x.val ∉ S := (mem_sdiff.mp x.property).2
                rcases mem_sym2_eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact (hxS (h1 ▸ huS)).elim
                · exact (hxS (h1 ▸ hvS)).elim)
            p ⟨hbA, hbz'⟩
        have hBsub : B' ⊆ S := by
          intro x hxB
          by_contra hxS
          obtain ⟨hxA, hxz'⟩ := hout_A x hxS
          exact hxz' (hinter x hxA hxB)
        have hlt : B'.card < S.card := by
          refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun heq => ?_⟩)
          rcases hsep with ⟨huA, huz', _, _⟩ | ⟨hvA, hvz', _, _⟩
          · exact huz' (hinter u huA (heq ▸ huS))
          · exact hvz' (hinter v hvA (heq ▸ hvS))
        have := hS_min B' hmcB
        omega
      ·
        have hout_B : ∀ y, y ∉ S → y ∈ B' ∧ y ≠ z' := by
          intro y hyS
          have hyn : y ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ y, hyS⟩
          obtain ⟨p⟩ := hconn_out ⟨b, hbn⟩ ⟨y, hyn⟩
          exact walk_mem_of_not_cross (G.induce (Uout : Set V))
            {w | w.val ∈ B' ∧ w.val ≠ z'}
            (fun x hx w hxw => by
              have hwS : w.val ∉ S := (mem_sdiff.mp w.property).2
              have hwz' : w.val ≠ z' := fun h => hwS (h ▸ hz'S)
              rcases hcov w.val with hwA | hwB
              · have heq := hcross w.val hwA hwz' x.val hx.1 hx.2 hxw.symm
                have hxS : x.val ∉ S := (mem_sdiff.mp x.property).2
                rcases mem_sym2_eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact (hxS (h2 ▸ hvS)).elim
                · exact (hxS (h2 ▸ huS)).elim
              · exact ⟨hwB, hwz'⟩)
            p ⟨hbB, hbz'⟩
        have hAsub : A' ⊆ S := by
          intro x hxA
          by_contra hxS
          obtain ⟨hxB, hxz'⟩ := hout_B x hxS
          exact hxz' (hinter x hxA hxB)
        have hlt : A'.card < S.card := by
          refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAsub, fun heq => ?_⟩)
          rcases hsep with ⟨_, _, hvB, hvz'⟩ | ⟨_, _, huB, huz'⟩
          · exact hvz' (hinter v (heq ▸ hvS) hvB)
          · exact huz' (hinter u (heq ▸ huS) huB)
        have := hS_min A' hmcA
        omega
    ·
      have hcase2 : ∀ (P Q : Finset V) (p q : V),
          z ∈ P → (∀ x, x ∈ P ∨ x ∈ Q) → (∀ x, x ∈ P → x ∈ Q → x = z') →
          p ∈ P → q ∈ Q → p ∈ S → q ∈ S → p ≠ z → q ≠ z →
          G.Adj p q → 3 < G.degree p → 3 < G.degree q →
          (∀ x ∈ P, x ≠ z' → ∀ y ∈ Q, y ≠ z' → G.Adj x y → s(x, y) = s(p, q)) → False := by
        intro P Q p q hzP hcovPQ hinterPQ hpP hqQ hpS hqS hpz hqz hpq hdp hdq hcrossPQ
        have hz_notQ : z ∉ Q := fun hzQ => hz'S (hinterPQ z hzP hzQ ▸ hzS)
        have hnotz'_S : ∀ x ∈ S, x ≠ z' := fun x hx h => hz'S (h ▸ hx)
        by_cases haQ : a ∈ Q
        ·
          let Sstar : Finset V := P ∩ S
          have ha_not : a ∉ Sstar := fun h => hnotz'_S a haS (hinterPQ a (mem_inter.mp h).1 haQ)
          have hq_not : q ∉ Sstar := fun h => hnotz'_S q hqS (hinterPQ q (mem_inter.mp h).1 hqQ)
          have hmc_star : IsMixedCut G Sstar := by
            refine ⟨z, p, q, mem_inter.mpr ⟨hzP, hzS⟩, mem_inter.mpr ⟨hpP, hpS⟩, hpz, hq_not,
              hpq, hdp, hdq, ?_⟩
            intro x hx hxz y hy hxy
            have hxP : x ∈ P := (mem_inter.mp hx).1
            have hxS : x ∈ S := (mem_inter.mp hx).2
            by_cases hyS : y ∈ S
            · have hy_notP : y ∉ P := fun hyP => hy (mem_inter.mpr ⟨hyP, hyS⟩)
              have hyQ : y ∈ Q := (hcovPQ y).resolve_left hy_notP
              exact hcrossPQ x hxP (hnotz'_S x hxS) y hyQ (hnotz'_S y hyS) hxy
            · have heq := hcut x hxS hxz y hyS hxy
              rcases mem_sym2_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact (ha_not hx).elim
              · exact (hbS hxS).elim
          have hlt : Sstar.card < S.card :=
            card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun heq => hq_not (heq ▸ hqS)⟩)
          have := hS_min Sstar hmc_star
          omega
        ·
          let T : Finset V := Q ∩ S
          have hqT : q ∈ T := mem_inter.mpr ⟨hqQ, hqS⟩
          have hp_notT : p ∉ T := fun h => hnotz'_S p hpS (hinterPQ p hpP (mem_inter.mp h).1)
          have hex_other : ∃ w ∈ T, w ≠ q := by
            have hq_ge : 2 ≤ ((G.neighborFinset q).erase p).card := by
              rw [card_erase_of_mem ((G.mem_neighborFinset q p).mpr hpq.symm),
                card_neighborFinset_eq_degree]
              omega
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset q).erase p).card)
            have hwp : w ≠ p := (mem_erase.mp hw).1
            have hqw : G.Adj q w := (G.mem_neighborFinset q w).mp (mem_erase.mp hw).2
            have hwS : w ∈ S := by
              by_contra hnot
              have heq := hcut q hqS hqz w hnot hqw
              rcases mem_sym2_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact haQ hqQ
              · exact hbS hqS
            have hwQ : w ∈ Q := by
              by_contra hnot
              have hwP : w ∈ P := (hcovPQ w).resolve_right hnot
              have heq := hcrossPQ w hwP (hnotz'_S w hwS) q hqQ (hnotz'_S q hqS) hqw.symm
              rcases mem_sym2_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, _⟩
              · exact hwp rfl
              · exact (hnotz'_S q hqS (hinterPQ q (h1 ▸ hwP) hqQ)).elim
            exact ⟨w, mem_inter.mpr ⟨hwQ, hwS⟩, hqw.ne.symm⟩
          obtain ⟨w, hwT, hwq⟩ := hex_other
          obtain ⟨x, hxT, hxq, y, hy_notT, hxy⟩ :=
            hblock q (T : Set V) hqT ⟨w, hwT, hwq⟩ ⟨p, hp_notT⟩
          have hxQ : x ∈ Q := (mem_inter.mp hxT).1
          have hxS : x ∈ S := (mem_inter.mp hxT).2
          have hxz : x ≠ z := fun h => hz_notQ (h ▸ hxQ)
          by_cases hyS : y ∈ S
          · have hy_notQ : y ∉ Q := fun hyQ => hy_notT (mem_inter.mpr ⟨hyQ, hyS⟩)
            have hyP : y ∈ P := (hcovPQ y).resolve_right hy_notQ
            have heq := hcrossPQ y hyP (hnotz'_S y hyS) x hxQ (hnotz'_S x hxS) hxy.symm
            rcases mem_sym2_eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hxp⟩
            · exact hxq rfl
            · exact hnotz'_S p hpS (hinterPQ p hpP (hxp ▸ hxQ))
          · have heq := hcut x hxS hxz y hyS hxy
            rcases mem_sym2_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact haQ hxQ
            · exact hbS hxS
      rcases hcov z with hzA | hzB
      · rcases hsep with ⟨huA, _, hvB, _⟩ | ⟨hvA, _, huB, _⟩
        · exact hcase2 A' B' u v hzA hcov hinter huA hvB huS hvS huz hvz huv hdu hdv hcross
        · exact hcase2 A' B' v u hzA hcov hinter hvA huB hvS huS hvz huz huv.symm hdv hdu
            (fun x hxA hxz' y hyB hyz' hxy => by rw [hcross x hxA hxz' y hyB hyz' hxy, Sym2.eq_swap])
      · rcases hsep with ⟨huA, _, hvB, _⟩ | ⟨hvA, _, huB, _⟩
        · exact hcase2 B' A' v u hzB (fun x => (hcov x).symm) (fun x hB hA => hinter x hA hB)
            hvB huA hvS huS hvz huz huv.symm hdv hdu
            (fun x hxB hxz' y hyA hyz' hxy => by
              have heq := hcross y hyA hyz' x hxB hxz' hxy.symm
              rw [Sym2.eq_swap] at heq
              rw [heq, Sym2.eq_swap])
        · exact hcase2 B' A' u v hzB (fun x => (hcov x).symm) (fun x hB hA => hinter x hA hB)
            huB hvA huS hvS huz hvz huv hdu hdv
            (fun x hxB hxz' y hyA hyz' hxy => by
              have heq := hcross y hyA hyz' x hxB hxz' hxy.symm
              rwa [Sym2.eq_swap] at heq)
  have hH_indep : ∀ x y : S, H.Adj x y → x.val ≠ z → y.val ≠ z → H.degree x = 3 ∨ H.degree y = 3 := by
    intro x y hxy hxz hyz
    have hnot := hno_high_in x.val y.val x.property y.property hxz hyz hxy
    have hdx3 := hdeg3 x.val
    have hdy3 := hdeg3 y.val
    have h3 : G.degree x.val = 3 ∨ G.degree y.val = 3 := by omega
    rcases h3 with hx3 | hy3
    · left
      have hxa : x.val ≠ a := fun h => by rw [h] at hx3; omega
      rw [hH_deg_other x hxz hxa, hx3]
    · right
      have hya : y.val ≠ a := fun h => by rw [h] at hy3; omega
      rw [hH_deg_other y hyz hya, hy3]
  exact ⟨S, z, hzS, hH_conn, hconn_er, hH_deg3, hH_indep⟩
theorem collapse_minimal_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (z : V) (hz : z ∈ S)
    (hH_conn : (G.induce (S : Set V)).Connected)
    (hconn_er : (G.induce (S.erase z : Set V)).Connected)
    (hH_deg3 : ∀ x : S, x.val ≠ z → 3 ≤ (G.induce (S : Set V)).degree x)
    (hH_indep : ∀ x y : S, (G.induce (S : Set V)).Adj x y → x.val ≠ z → y.val ≠ z →
      (G.induce (S : Set V)).degree x = 3 ∨ (G.induce (S : Set V)).degree y = 3) :
    (∃ (T : Finset V) (r : T),
      let K := G.induce (T : Set V)
      K.Connected ∧ (∀ x : T, 3 ≤ K.degree x) ∧
      (∀ x y : T, K.Adj x y → x ≠ r → y ≠ r → K.degree x = 3 ∨ K.degree y = 3)) ∨
    (∃ (T : Finset V) (r : T),
      let K := G.induce (T : Set V)
      K.Connected ∧ K.degree r = 2 ∧ (∀ x : T, x ≠ r → 3 ≤ K.degree x) ∧
      (∀ x y : T, K.Adj x y → x ≠ r → y ≠ r → K.degree x = 3 ∨ K.degree y = 3)) := by
  classical
  let H := G.induce (S : Set V)
  by_cases hdz3 : 3 ≤ H.degree ⟨z, hz⟩
  · left
    refine ⟨S, ⟨z, hz⟩, hH_conn, ?_, ?_⟩
    · intro x
      by_cases hxz : x.val = z
      · have hxe : x = ⟨z, hz⟩ := Subtype.ext hxz
        rw [hxe]; exact hdz3
      · exact hH_deg3 x hxz
    · intro x y hxy hxr hyr
      exact hH_indep x y hxy (fun h => hxr (Subtype.ext h)) (fun h => hyr (Subtype.ext h))
  · by_cases hdz2 : H.degree ⟨z, hz⟩ = 2
    · right
      refine ⟨S, ⟨z, hz⟩, hH_conn, hdz2, ?_, ?_⟩
      · intro x hxr; exact hH_deg3 x (fun h => hxr (Subtype.ext h))
      · intro x y hxy hxr hyr
        exact hH_indep x y hxy (fun h => hxr (Subtype.ext h)) (fun h => hyr (Subtype.ext h))
    ·
      have hdz_pos : 0 < H.degree ⟨z, hz⟩ := by
        have hne_er : (S.erase z).Nonempty := by
          obtain ⟨u⟩ := hconn_er.nonempty
          exact ⟨u.val, u.property⟩
        obtain ⟨u, hu_er⟩ := hne_er
        obtain ⟨p⟩ := hH_conn ⟨z, hz⟩ ⟨u, (mem_erase.mp hu_er).2⟩
        cases p with
        | nil => exact ((mem_erase.mp hu_er).1 rfl).elim
        | cons hadj _ =>
          rw [← card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨_, (H.mem_neighborFinset _ _).mpr hadj⟩
      have hdz1 : H.degree ⟨z, hz⟩ = 1 := by omega
      rw [← card_neighborFinset_eq_degree] at hdz1
      obtain ⟨z1, hz1_eq⟩ := card_eq_one.mp hdz1
      have hzz1 : H.Adj ⟨z, hz⟩ z1 :=
        (H.mem_neighborFinset _ _).mp (by rw [hz1_eq]; exact mem_singleton_self z1)
      have hz1_ne : z1.val ≠ z := fun h =>
        H.loopless.irrefl ⟨z, hz⟩ ((show z1 = ⟨z, hz⟩ from Subtype.ext h) ▸ hzz1.symm)
      have hz1_er : z1.val ∈ S.erase z := mem_erase.mpr ⟨hz1_ne, z1.property⟩
      let K := G.induce (S.erase z : Set V)
      have hK_deg_other : ∀ x : S.erase z, x.val ≠ z1.val →
          K.degree x = H.degree ⟨x.val, (mem_erase.mp x.property).2⟩ := by
        intro x hx1
        have hnot_adj_z : ¬ H.Adj ⟨z, hz⟩ ⟨x.val, (mem_erase.mp x.property).2⟩ := by
          intro hadj
          have hmem : (⟨x.val, (mem_erase.mp x.property).2⟩ : S) ∈ H.neighborFinset ⟨z, hz⟩ :=
            (H.mem_neighborFinset _ _).mpr hadj
          rw [hz1_eq, mem_singleton] at hmem
          exact hx1 (congrArg Subtype.val hmem)
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine card_bij (fun (y : S.erase z) _ => (⟨y.val, (mem_erase.mp y.property).2⟩ : S)) ?_ ?_ ?_
        · intro y hy; exact (H.mem_neighborFinset _ _).mpr ((K.mem_neighborFinset _ _).mp hy)
        · intro y1 _ y2 _ heq; exact Subtype.ext (congrArg (Subtype.val : S → V) heq)
        · intro w hw
          have hxw : H.Adj ⟨x.val, (mem_erase.mp x.property).2⟩ w := (H.mem_neighborFinset _ _).mp hw
          have hwz : w.val ≠ z := fun h => hnot_adj_z ((show w = ⟨z, hz⟩ from Subtype.ext h) ▸ hxw.symm)
          exact ⟨⟨w.val, mem_erase.mpr ⟨hwz, w.property⟩⟩, (K.mem_neighborFinset _ _).mpr hxw, rfl⟩
      have hK_deg_z1 : K.degree ⟨z1.val, hz1_er⟩ + 1 = H.degree z1 := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have hmem_z : ⟨z, hz⟩ ∈ H.neighborFinset z1 := (H.mem_neighborFinset _ _).mpr hzz1.symm
        have hbij : (K.neighborFinset ⟨z1.val, hz1_er⟩).card = ((H.neighborFinset z1).erase ⟨z, hz⟩).card := by
          refine card_bij (fun (y : S.erase z) _ => (⟨y.val, (mem_erase.mp y.property).2⟩ : S)) ?_ ?_ ?_
          · intro y hy
            exact mem_erase.mpr ⟨fun h => (mem_erase.mp y.property).1 (congrArg Subtype.val h),
              (H.mem_neighborFinset _ _).mpr ((K.mem_neighborFinset _ _).mp hy)⟩
          · intro y1 _ y2 _ heq; exact Subtype.ext (congrArg (Subtype.val : S → V) heq)
          · intro w hw
            have hwz : w.val ≠ z := fun h => (mem_erase.mp hw).1 (Subtype.ext h)
            have hz1w : H.Adj z1 w := (H.mem_neighborFinset _ _).mp (mem_erase.mp hw).2
            exact ⟨⟨w.val, mem_erase.mpr ⟨hwz, w.property⟩⟩, (K.mem_neighborFinset _ _).mpr hz1w, rfl⟩
        rw [hbij, card_erase_of_mem hmem_z]
        have hpos : 0 < (H.neighborFinset z1).card := card_pos.mpr ⟨⟨z, hz⟩, hmem_z⟩
        omega
      have hK_indep : ∀ x y : S.erase z, K.Adj x y →
          x ≠ ⟨z1.val, hz1_er⟩ → y ≠ ⟨z1.val, hz1_er⟩ → K.degree x = 3 ∨ K.degree y = 3 := by
        intro x y hxy hx1 hy1
        rw [hK_deg_other x (fun h => hx1 (Subtype.ext h)),
            hK_deg_other y (fun h => hy1 (Subtype.ext h))]
        exact hH_indep ⟨x.val, (mem_erase.mp x.property).2⟩ ⟨y.val, (mem_erase.mp y.property).2⟩
          hxy (mem_erase.mp x.property).1 (mem_erase.mp y.property).1
      have hHz1_ge3 : 3 ≤ H.degree z1 := hH_deg3 z1 hz1_ne
      by_cases hKz1 : 3 ≤ K.degree ⟨z1.val, hz1_er⟩
      · left
        refine ⟨S.erase z, ⟨z1.val, hz1_er⟩, hconn_er, ?_, hK_indep⟩
        intro x
        by_cases hx1 : x.val = z1.val
        · have hxe : x = ⟨z1.val, hz1_er⟩ := Subtype.ext hx1
          rw [hxe]; exact hKz1
        · rw [hK_deg_other x hx1]; exact hH_deg3 _ (mem_erase.mp x.property).1
      · right
        refine ⟨S.erase z, ⟨z1.val, hz1_er⟩, hconn_er, ?_, ?_, hK_indep⟩
        · change K.degree ⟨z1.val, hz1_er⟩ = 2; omega
        · intro x hx1
          rw [hK_deg_other x (fun h => hx1 (Subtype.ext h))]
          exact hH_deg3 _ (mem_erase.mp x.property).1
theorem ten_of_tri_free_minDeg3 {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hmin : ∀ v : W, 3 ≤ H.degree v)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hno4 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) :
    10 ≤ Fintype.card W := by
  classical
  have hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y := by
    intro a x b y e1 e2 e3 e4
    by_contra h
    push Not at h
    have hnd : ([x, b, y, a] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨e2.ne, h.2, e1.ne.symm⟩, ⟨e3.ne, h.1.symm⟩, e4.ne⟩
    refine hno4 ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ?_, rfl⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨Walk.IsPath.mk' hnd, by simp⟩
  obtain ⟨u⟩ := ‹Nonempty W›
  let N1 := H.neighborFinset u
  let N2 := N1.biUnion (fun a => (H.neighborFinset a).erase u)
  have hN1 : 3 ≤ N1.card := by rw [card_neighborFinset_eq_degree]; exact hmin u
  have hN2 : 6 ≤ N2.card := by
    rw [card_biUnion]
    · calc 6 = 3 * 2 := rfl
        _ ≤ N1.card * 2 := Nat.mul_le_mul_right 2 hN1
        _ = ∑ _a ∈ N1, 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ N1, ((H.neighborFinset a).erase u).card := sum_le_sum fun a ha => by
            have hau : H.Adj a u := ((H.mem_neighborFinset u a).mp ha).symm
            rw [card_erase_of_mem ((H.mem_neighborFinset a u).mpr hau), card_neighborFinset_eq_degree]
            have := hmin a; omega
    · intro a1 ha1 a2 ha2 hne
      change Disjoint ((H.neighborFinset a1).erase u) ((H.neighborFinset a2).erase u)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [mem_erase, H.mem_neighborFinset] at hw1 hw2
      rcases hc4 u a1 w a2 ((H.mem_neighborFinset u a1).mp ha1) hw1.2 hw2.2.symm
          ((H.mem_neighborFinset u a2).mp ha2).symm with h | h
      · exact hw1.1 h.symm
      · exact hne h
  have hd01 : Disjoint ({u} : Finset W) N1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    have hxu : x = u := mem_singleton.mp hx0
    rw [hxu] at hx1
    exact H.loopless.irrefl u ((H.mem_neighborFinset u u).mp hx1)
  have hd02 : Disjoint ({u} : Finset W) N2 := by
    rw [Finset.disjoint_left]; intro x hx0 hx2
    have hxu : x = u := mem_singleton.mp hx0
    rw [hxu] at hx2
    obtain ⟨a, _, ha2⟩ := mem_biUnion.mp hx2
    exact (mem_erase.mp ha2).1 rfl
  have hd12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨a, ha1, hax⟩ := mem_biUnion.mp hx2
    exact htri u a x ((H.mem_neighborFinset u a).mp ha1)
      ((H.mem_neighborFinset a x).mp (mem_erase.mp hax).2)
      ((H.mem_neighborFinset u x).mp hx1).symm
  have hd01_2 : Disjoint ({u} ∪ N1) N2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hle := card_le_univ (({u} ∪ N1) ∪ N2)
  rw [card_union_of_disjoint hd01_2, card_union_of_disjoint hd01, card_singleton] at hle
  omega
theorem seven_of_one_deg2_c4_free {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W)
    (hr2 : H.degree r = 2) (h3 : ∀ x : W, x ≠ r → 3 ≤ H.degree x)
    (hno4 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) :
    7 ≤ Fintype.card W := by
  classical
  have hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y := by
    intro a x b y e1 e2 e3 e4
    by_contra h
    push Not at h
    have hnd : ([x, b, y, a] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨e2.ne, h.2, e1.ne.symm⟩, ⟨e3.ne, h.1.symm⟩, e4.ne⟩
    refine hno4 ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ?_, rfl⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨Walk.IsPath.mk' hnd, by simp⟩
  have hnr : (H.neighborFinset r).card = 2 := by rw [card_neighborFinset_eq_degree, hr2]
  obtain ⟨a, b, hab_ne, hr_eq⟩ := card_eq_two.mp hnr
  have hra : H.Adj r a := (H.mem_neighborFinset r a).mp (by rw [hr_eq]; simp)
  have hrb : H.Adj r b := (H.mem_neighborFinset r b).mp (by rw [hr_eq]; simp)
  have har : a ≠ r := hra.ne.symm
  have hbr : b ≠ r := hrb.ne.symm
  have hnb_r : ∀ x : W, H.Adj r x → x = a ∨ x = b := fun x hrx => by
    have : x ∈ ({a, b} : Finset W) := hr_eq ▸ (H.mem_neighborFinset r x).mpr hrx
    simpa using this
  by_cases hab : H.Adj a b
  ·
    have hca_pos : 0 < (((H.neighborFinset a).erase r).erase b).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbr, (H.mem_neighborFinset a b).mpr hab⟩),
        card_erase_of_mem ((H.mem_neighborFinset a r).mpr hra.symm), card_neighborFinset_eq_degree]
      have := h3 a har; omega
    obtain ⟨c, hc⟩ := card_pos.mp hca_pos
    have hcb : c ≠ b := (mem_erase.mp hc).1
    have hcr : c ≠ r := (mem_erase.mp (mem_erase.mp hc).2).1
    have hac : H.Adj a c := (H.mem_neighborFinset a c).mp (mem_erase.mp (mem_erase.mp hc).2).2
    have hca : c ≠ a := hac.ne.symm
    have hdb_pos : 0 < (((H.neighborFinset b).erase r).erase a).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨har, (H.mem_neighborFinset b a).mpr hab.symm⟩),
        card_erase_of_mem ((H.mem_neighborFinset b r).mpr hrb.symm), card_neighborFinset_eq_degree]
      have := h3 b hbr; omega
    obtain ⟨d, hd⟩ := card_pos.mp hdb_pos
    have hda : d ≠ a := (mem_erase.mp hd).1
    have hdr : d ≠ r := (mem_erase.mp (mem_erase.mp hd).2).1
    have hbd : H.Adj b d := (H.mem_neighborFinset b d).mp (mem_erase.mp (mem_erase.mp hd).2).2
    have hdb : d ≠ b := hbd.ne.symm
    have hcd_ne : c ≠ d := fun h => by
      subst h
      rcases hc4 r a c b hra hac hbd.symm hrb.symm with h1 | h2
      · exact hcr h1.symm
      · exact hab_ne h2
    have hnc_r : ¬ H.Adj c r := fun h => by
      rcases hnb_r c h.symm with rfl | rfl
      · exact hca rfl
      · exact hcb rfl
    have hnc_b : ¬ H.Adj c b := fun h => by
      rcases hc4 r a c b hra hac h hrb.symm with h1 | h2
      · exact hcr h1.symm
      · exact hab_ne h2
    have he_pos : 0 < (((H.neighborFinset c).erase a).erase d).card := by
      have h1 : ((H.neighborFinset c).erase a).card = H.degree c - 1 := by
        rw [card_erase_of_mem ((H.mem_neighborFinset c a).mpr hac.symm), card_neighborFinset_eq_degree]
      have h2 : (((H.neighborFinset c).erase a).erase d).card ≥ ((H.neighborFinset c).erase a).card - 1 := by
        by_cases hmem : d ∈ (H.neighborFinset c).erase a
        · rw [card_erase_of_mem hmem]
        · rw [erase_eq_of_notMem hmem]; omega
      have := h3 c hcr; omega
    obtain ⟨e, he⟩ := card_pos.mp he_pos
    have hed : e ≠ d := (mem_erase.mp he).1
    have hea : e ≠ a := (mem_erase.mp (mem_erase.mp he).2).1
    have hce : H.Adj c e := (H.mem_neighborFinset c e).mp (mem_erase.mp (mem_erase.mp he).2).2
    have hec : e ≠ c := hce.ne.symm
    have her : e ≠ r := fun h => hnc_r (h ▸ hce)
    have heb : e ≠ b := fun h => hnc_b (h ▸ hce)
    have hne_r : ¬ H.Adj e r := fun h => by
      rcases hnb_r e h.symm with rfl | rfl
      · exact hea rfl
      · exact heb rfl
    have hne_b : ¬ H.Adj e b := fun h => by
      rcases hc4 a c e b hac hce h hab.symm with h1 | h2
      · exact hea h1.symm
      · exact hcb h2
    by_cases hae : H.Adj a e
    ·
      have hnd_r : ¬ H.Adj d r := fun h => by
        rcases hnb_r d h.symm with rfl | rfl
        · exact hda rfl
        · exact hdb rfl
      have hnd_a : ¬ H.Adj d a := fun h => by
        rcases hc4 r b d a hrb hbd h hra.symm with h1 | h2
        · exact hdr h1.symm
        · exact hab_ne h2.symm
      have hnd_e : ¬ H.Adj d e := fun h => by
        rcases hc4 a e d b hae h.symm hbd.symm hab.symm with h1 | h2
        · exact hda h1.symm
        · exact heb h2
      have hf_pos : 0 < (((H.neighborFinset d).erase b).erase c).card := by
        have h1 : ((H.neighborFinset d).erase b).card = H.degree d - 1 := by
          rw [card_erase_of_mem ((H.mem_neighborFinset d b).mpr hbd.symm), card_neighborFinset_eq_degree]
        have h2 : (((H.neighborFinset d).erase b).erase c).card ≥ ((H.neighborFinset d).erase b).card - 1 := by
          by_cases hmem : c ∈ (H.neighborFinset d).erase b
          · rw [card_erase_of_mem hmem]
          · rw [erase_eq_of_notMem hmem]; omega
        have := h3 d hdr; omega
      obtain ⟨f, hf⟩ := card_pos.mp hf_pos
      have hfc : f ≠ c := (mem_erase.mp hf).1
      have hfb : f ≠ b := (mem_erase.mp (mem_erase.mp hf).2).1
      have hdf : H.Adj d f := (H.mem_neighborFinset d f).mp (mem_erase.mp (mem_erase.mp hf).2).2
      have hfd : f ≠ d := hdf.ne.symm
      have hfr : f ≠ r := fun h => hnd_r (h ▸ hdf)
      have hfa : f ≠ a := fun h => hnd_a (h ▸ hdf)
      have hfe : f ≠ e := fun h => hnd_e (h ▸ hdf)
      have hcard7 : ({r, a, b, c, d, e, f} : Finset W).card = 7 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_insert_of_notMem, card_pair hfe.symm] <;>
        simp [har.symm, hbr.symm, hcr.symm, hdr.symm, her.symm, hfr.symm,
          hab_ne, hca.symm, hda.symm, hea.symm, hfa.symm,
          hcb.symm, hdb.symm, heb.symm, hfb.symm, hcd_ne, hec.symm, hfc.symm, hed.symm, hfd.symm]
      have hle := card_le_univ ({r, a, b, c, d, e, f} : Finset W)
      rw [hcard7] at hle; exact hle
    ·
      have hf_pos : 0 < (((H.neighborFinset e).erase c).erase d).card := by
        have h1 : ((H.neighborFinset e).erase c).card = H.degree e - 1 := by
          rw [card_erase_of_mem ((H.mem_neighborFinset e c).mpr hce.symm), card_neighborFinset_eq_degree]
        have h2 : (((H.neighborFinset e).erase c).erase d).card ≥ ((H.neighborFinset e).erase c).card - 1 := by
          by_cases hmem : d ∈ (H.neighborFinset e).erase c
          · rw [card_erase_of_mem hmem]
          · rw [erase_eq_of_notMem hmem]; omega
        have := h3 e her; omega
      obtain ⟨f, hf⟩ := card_pos.mp hf_pos
      have hfd : f ≠ d := (mem_erase.mp hf).1
      have hfc : f ≠ c := (mem_erase.mp (mem_erase.mp hf).2).1
      have hef : H.Adj e f := (H.mem_neighborFinset e f).mp (mem_erase.mp (mem_erase.mp hf).2).2
      have hfe : f ≠ e := hef.ne.symm
      have hfr : f ≠ r := fun h => hne_r (h ▸ hef)
      have hfa : f ≠ a := fun h => hae (h ▸ hef).symm
      have hfb : f ≠ b := fun h => hne_b (h ▸ hef)
      have hcard7 : ({r, a, b, c, d, e, f} : Finset W).card = 7 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_insert_of_notMem, card_pair hfe.symm] <;>
        simp [har.symm, hbr.symm, hcr.symm, hdr.symm, her.symm, hfr.symm,
          hab_ne, hca.symm, hda.symm, hea.symm, hfa.symm,
          hcb.symm, hdb.symm, heb.symm, hfb.symm, hcd_ne, hec.symm, hfc.symm, hed.symm, hfd.symm]
      have hle := card_le_univ ({r, a, b, c, d, e, f} : Finset W)
      rw [hcard7] at hle; exact hle
  ·
    let A := (H.neighborFinset a).erase r
    let B := (H.neighborFinset b).erase r
    have hA : 2 ≤ A.card := by
      rw [card_erase_of_mem ((H.mem_neighborFinset a r).mpr hra.symm), card_neighborFinset_eq_degree]
      have := h3 a har; omega
    have hB : 2 ≤ B.card := by
      rw [card_erase_of_mem ((H.mem_neighborFinset b r).mpr hrb.symm), card_neighborFinset_eq_degree]
      have := h3 b hbr; omega
    have hdAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      rw [mem_erase, H.mem_neighborFinset] at hxA hxB
      rcases hc4 r a x b hra hxA.2 hxB.2.symm hrb.symm with h | h
      · exact hxA.1 h.symm
      · exact hab_ne h
    have hd0A : Disjoint ({r, a, b} : Finset W) A := by
      rw [Finset.disjoint_left]; intro x hx0 hxA
      rw [mem_erase, H.mem_neighborFinset] at hxA
      simp only [mem_insert, mem_singleton] at hx0
      rcases hx0 with hx | hx | hx
      · exact hxA.1 hx
      · rw [hx] at hxA; exact H.loopless.irrefl a hxA.2
      · rw [hx] at hxA; exact hab hxA.2
    have hd0B : Disjoint ({r, a, b} : Finset W) B := by
      rw [Finset.disjoint_left]; intro x hx0 hxB
      rw [mem_erase, H.mem_neighborFinset] at hxB
      simp only [mem_insert, mem_singleton] at hx0
      rcases hx0 with hx | hx | hx
      · exact hxB.1 hx
      · rw [hx] at hxB; exact hab hxB.2.symm
      · rw [hx] at hxB; exact H.loopless.irrefl b hxB.2
    have h0 : ({r, a, b} : Finset W).card = 3 := by
      rw [card_insert_of_notMem, card_pair hab_ne]
      simp [har.symm, hbr.symm]
    have hle := card_le_univ (({r, a, b} : Finset W) ∪ (A ∪ B))
    rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd0A, hd0B⟩),
      card_union_of_disjoint hdAB, h0] at hle
    omega
end W2MixedCutDecomp

namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H2_R1

open SimpleGraph Finset

/-- Triangle-free minimum-degree-3 branch: connected `C₃, C₄, C₈, C₁₆`-free graph on at least 10
vertices with minimum degree at least 3, diameter at least 3, an induced hole of length at least 5,
an induced `P₅`, and high-degree independence outside at most one special vertex `r`, lifting the
target to `5 ≤ k`. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v : W, 3 ≤ H.degree v) →
    (∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 16) →
    (∃ r : W, ∀ x y : W, H.Adj x y → x ≠ r → y ≠ r → H.degree x = 3 ∨ H.degree y = 3) →
    10 ≤ Fintype.card W →
    (∃ u v : W, ∀ p : H.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → W), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, H.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ (k : ℕ) (v : W) (c : H.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Triangle-containing minimum-degree-3 branch: connected `C₄, C₈, C₁₆`-free graph containing a
triangle with minimum degree at least 3, diameter at least 3, an induced hole of length at least 5,
an induced `P₅`, and high-degree independence outside at most one special vertex `r`, lifting the
target to `5 ≤ k`. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v : W, 3 ≤ H.degree v) →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 16) →
    (∃ r : W, ∀ x y : W, H.Adj x y → x ≠ r → y ≠ r → H.degree x = 3 ∨ H.degree y = 3) →
    (∃ u v : W, ∀ p : H.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → W), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, H.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ (k : ℕ) (v : W) (c : H.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Single degree-2 vertex branch: connected `C₄, C₈, C₁₆`-free graph on at least 7 vertices with
one vertex `r` of degree 2, every other vertex of degree at least 3, and every edge avoiding `r`
having an endpoint of degree 3, lifting the target to `5 ≤ k`. -/
def H3 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected →
    (∃ r : W, H.degree r = 2 ∧ (∀ x : W, x ≠ r → 3 ≤ H.degree x) ∧
      (∀ x y : W, H.Adj x y → x ≠ r → y ≠ r → H.degree x = 3 ∨ H.degree y = 3)) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 16) →
    7 ≤ Fintype.card W →
    ∃ (k : ℕ) (v : W) (c : H.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1.H2 := by
  intro hH1 hH2 hH3 V G _ _ hmin hblock hhigh _hpeel hcuts
  classical
  by_cases hpow : ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k
  · exact hpow
  · exfalso
    have hnopow : ∀ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k → c.IsCycle → c.length ≠ 2 ^ k := by
      intro k v c hk hc hlen
      exact hpow ⟨k, v, c, hk, hc, hlen⟩
    have hlift_cyc : ∀ (T : Finset V) (L : ℕ),
        (∃ (v : T) (c : (G.induce (T : Set V)).Walk v v), c.IsCycle ∧ c.length = L) →
        ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = L := by
      rintro T L ⟨v, c, hc, hlen⟩
      let emb : G.induce (T : Set V) ↪g G := Embedding.induce (T : Set V)
      exact ⟨emb v, c.map emb.toHom, hc.map emb.injective, by rw [Walk.length_map]; exact hlen⟩
    obtain ⟨S, z, hzS, hH_conn, hconn_er, hH_deg3, hH_indep⟩ :=
      W2MixedCutDecomp.exists_minimal_cut_subgraph G hmin hblock hhigh hcuts
    rcases W2MixedCutDecomp.collapse_minimal_cut G S z hzS hH_conn hconn_er hH_deg3 hH_indep with
      ⟨T, r, hK_conn, hK_deg3, hK_indep⟩ | ⟨T, r, hK_conn, hK_r2, hK_deg3, hK_indep⟩
    · let K := G.induce (T : Set V)
      have hneT : Nonempty (T : Set V) := ⟨r⟩
      have hno4 : ¬ ∃ (v : T) (w : K.Walk v v), w.IsCycle ∧ w.length = 4 := by
        intro h; obtain ⟨v, c, hc, hl⟩ := hlift_cyc T 4 h; exact hnopow 2 v c le_rfl hc hl
      have hno8 : ¬ ∃ (v : T) (w : K.Walk v v), w.IsCycle ∧ w.length = 8 := by
        intro h; obtain ⟨v, c, hc, hl⟩ := hlift_cyc T 8 h; exact hnopow 3 v c (by decide) hc hl
      have hno16 : ¬ ∃ (v : T) (w : K.Walk v v), w.IsCycle ∧ w.length = 16 := by
        intro h; obtain ⟨v, c, hc, hl⟩ := hlift_cyc T 16 h; exact hnopow 4 v c (by decide) hc hl
      have hK_min : 3 ≤ K.minDegree := K.le_minDegree_of_forall_le_degree 3 hK_deg3
      have hdiam : ∃ u v : T, ∀ p : K.Walk u v, 3 ≤ p.length := by
        by_contra hnot
        push Not at hnot
        have hdiam2 : ∀ u v : T, ∃ p : K.Walk u v, p.length ≤ 2 := by
          intro u v
          obtain ⟨p, hp⟩ := hnot u v
          exact ⟨p, by omega⟩
        obtain ⟨k, v, c, hk, hc, hlen⟩ := Diam2Proof.diam2_has_c4_or_c8 hK_min hdiam2
        obtain ⟨v', c', hc', hlen'⟩ := hlift_cyc T (2 ^ k) ⟨v, c, hc, hlen⟩
        exact hnopow k v' c' hk hc' hlen'
      have hhole5 := W2HoleP5.exists_hole_ge_five (G := K) hK_deg3 hno4
      have hp5 : ∃ v0 v1 v2 v3 v4 : T, [v0, v1, v2, v3, v4].Nodup ∧
          K.Adj v0 v1 ∧ K.Adj v1 v2 ∧ K.Adj v2 v3 ∧ K.Adj v3 v4 ∧
          ¬ K.Adj v0 v2 ∧ ¬ K.Adj v0 v3 ∧ ¬ K.Adj v0 v4 ∧
          ¬ K.Adj v1 v3 ∧ ¬ K.Adj v1 v4 ∧ ¬ K.Adj v2 v4 := by
        by_contra hno
        exact hno4 (W2HoleP5.c4_of_p5_free (G := K) hK_deg3 hno)
      by_cases htri : ∃ a b c : T, K.Adj a b ∧ K.Adj b c ∧ K.Adj c a
      · obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
          hH2 T K hK_conn hK_deg3 htri hno4 hno8 hno16 ⟨r, hK_indep⟩ hdiam hhole5 hp5
        obtain ⟨v', c', hc', hlen'⟩ := hlift_cyc T (2 ^ k) ⟨v, c, hc, hlen⟩
        exact hnopow k v' c' (by omega) hc' hlen'
      · have hnotri : ∀ a b c : T, K.Adj a b → K.Adj b c → ¬ K.Adj c a :=
          fun a b c e1 e2 e3 => htri ⟨a, b, c, e1, e2, e3⟩
        have h10 : 10 ≤ Fintype.card T :=
          W2MixedCutDecomp.ten_of_tri_free_minDeg3 K hK_deg3 hnotri hno4
        obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
          hH1 T K hK_conn hK_deg3 hnotri hno4 hno8 hno16 ⟨r, hK_indep⟩ h10 hdiam hhole5 hp5
        obtain ⟨v', c', hc', hlen'⟩ := hlift_cyc T (2 ^ k) ⟨v, c, hc, hlen⟩
        exact hnopow k v' c' (by omega) hc' hlen'
    · let K := G.induce (T : Set V)
      have hno4 : ¬ ∃ (v : T) (w : K.Walk v v), w.IsCycle ∧ w.length = 4 := by
        intro h; obtain ⟨v, c, hc, hl⟩ := hlift_cyc T 4 h; exact hnopow 2 v c le_rfl hc hl
      have hno8 : ¬ ∃ (v : T) (w : K.Walk v v), w.IsCycle ∧ w.length = 8 := by
        intro h; obtain ⟨v, c, hc, hl⟩ := hlift_cyc T 8 h; exact hnopow 3 v c (by decide) hc hl
      have hno16 : ¬ ∃ (v : T) (w : K.Walk v v), w.IsCycle ∧ w.length = 16 := by
        intro h; obtain ⟨v, c, hc, hl⟩ := hlift_cyc T 16 h; exact hnopow 4 v c (by decide) hc hl
      have h7 : 7 ≤ Fintype.card T :=
        W2MixedCutDecomp.seven_of_one_deg2_c4_free K r hK_r2 hK_deg3 hno4
      obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
        hH3 T K hK_conn ⟨r, hK_r2, hK_deg3, hK_indep⟩ hno4 hno8 hno16 h7
      obtain ⟨v', c', hc', hlen'⟩ := hlift_cyc T (2 ^ k) ⟨v, c, hc, hlen⟩
      exact hnopow k v' c' (by omega) hc' hlen'

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H2_R1
