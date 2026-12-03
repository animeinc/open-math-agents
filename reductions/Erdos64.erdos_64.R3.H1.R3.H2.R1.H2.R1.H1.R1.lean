import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1_H1_R1

namespace W3ClawFreeNoC5

open scoped Classical

private lemma mk_c4 {V : Type} (G : SimpleGraph V)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) : False := by
  let w : G.Walk a a := .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))
  have hcyc : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
    · simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
      tauto
    · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]
      tauto
  exact hno4 a w hcyc rfl

private lemma mk_c8 {V : Type} (G : SimpleGraph V)
    (hno8 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 8)
    {x0 x1 x2 x3 x4 x5 x6 x7 : V}
    (hnd : [x0, x1, x2, x3, x4, x5, x6, x7].Nodup)
    (e0 : G.Adj x0 x1) (e1 : G.Adj x1 x2) (e2 : G.Adj x2 x3) (e3 : G.Adj x3 x4)
    (e4 : G.Adj x4 x5) (e5 : G.Adj x5 x6) (e6 : G.Adj x6 x7) (e7 : G.Adj x7 x0) : False := by
  let w : G.Walk x0 x0 :=
    .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil)))))))
  have hp :
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x0 ≠ x4 ∧ x0 ≠ x5 ∧ x0 ≠ x6 ∧ x0 ≠ x7 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x1 ≠ x5 ∧ x1 ≠ x6 ∧ x1 ≠ x7 ∧
      x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ x2 ≠ x6 ∧ x2 ≠ x7 ∧
      x3 ≠ x4 ∧ x3 ≠ x5 ∧ x3 ≠ x6 ∧ x3 ≠ x7 ∧
      x4 ≠ x5 ∧ x4 ≠ x6 ∧ x4 ≠ x7 ∧
      x5 ≠ x6 ∧ x5 ≠ x7 ∧ x6 ≠ x7 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2.1, hnd.1.2.2.2.2.1, hnd.1.2.2.2.2.2.1, hnd.1.2.2.2.2.2.2,
      hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2.1, hnd.2.1.2.2.2.1, hnd.2.1.2.2.2.2.1, hnd.2.1.2.2.2.2.2,
      hnd.2.2.1.1, hnd.2.2.1.2.1, hnd.2.2.1.2.2.1, hnd.2.2.1.2.2.2.1, hnd.2.2.1.2.2.2.2,
      hnd.2.2.2.1.1, hnd.2.2.2.1.2.1, hnd.2.2.2.1.2.2.1, hnd.2.2.2.1.2.2.2,
      hnd.2.2.2.2.1.1, hnd.2.2.2.2.1.2.1, hnd.2.2.2.2.1.2.2,
      hnd.2.2.2.2.2.1.1, hnd.2.2.2.2.2.1.2, hnd.2.2.2.2.2.2⟩
  have hcyc : w.IsCycle := by
    obtain ⟨h01, h02, h03, h04, h05, h06, h07, h12, h13, h14, h15, h16, h17,
      h23, h24, h25, h26, h27, h34, h35, h36, h37, h45, h46, h47, h56, h57, h67⟩ := hp
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
    · simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
      refine ⟨⟨by simp [h02, h12], by simp [h02, h03, h12, h13], by simp [h03, h04, h13, h14],
          by simp [h04, h05, h14, h15], by simp [h05, h06, h15, h16], by simp [h06, h07, h16, h17],
          by simp [h07, h17]⟩,
        ⟨by simp [h13, h23], by simp [h13, h14, h23, h24], by simp [h14, h15, h24, h25],
          by simp [h15, h16, h25, h26], by simp [h16, h17, h26, h27], by simp [h17, h01.symm]⟩,
        ⟨by simp [h24, h34], by simp [h24, h25, h34, h35], by simp [h25, h26, h35, h36],
          by simp [h26, h27, h36, h37], by simp [h27, h02.symm, h37, h03.symm]⟩,
        ⟨by simp [h35, h45], by simp [h35, h36, h45, h46], by simp [h36, h37, h46, h47],
          by simp [h37, h03.symm, h47, h04.symm]⟩,
        ⟨by simp [h46, h56], by simp [h46, h47, h56, h57], by simp [h47, h04.symm, h57, h05.symm]⟩,
        ⟨by simp [h57, h67], by simp [h57, h05.symm, h67, h06.symm]⟩,
        by simp [h06.symm, h07.symm]⟩
    · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨h12, h13, h14, h15, h16, h17, h01.symm⟩,
        ⟨h23, h24, h25, h26, h27, h02.symm⟩,
        ⟨h34, h35, h36, h37, h03.symm⟩,
        ⟨h45, h46, h47, h04.symm⟩,
        ⟨h56, h57, h05.symm⟩,
        ⟨h67, h06.symm⟩, h07.symm⟩
  exact hno8 x0 w hcyc rfl

private lemma no_two_consec_U {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hnac : ¬ G.Adj a c) (hac : a ≠ c) :
    (∃ t : V, G.Adj a t ∧ G.Adj b t) ∨ (∃ t : V, G.Adj b t ∧ G.Adj c t) := by
  have hge3 : 3 ≤ (G.neighborFinset b).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hmin (G.minDegree_le_degree b)
  have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset b := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · exact h ▸ (G.mem_neighborFinset b a).mpr hab.symm
    · exact h ▸ (G.mem_neighborFinset b c).mpr hbc
  have hpos : 0 < (G.neighborFinset b \ {a, c}).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hac]; omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨htN, htnac⟩ := Finset.mem_sdiff.mp ht
  have hbt : G.Adj b t := (G.mem_neighborFinset b t).mp htN
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htnac
  rcases hcf b a c t hab.symm hbc hbt hac (Ne.symm htnac.2) (Ne.symm htnac.1) with h | h | h
  · exact (hnac h).elim
  · exact Or.inr ⟨t, hbt, h⟩
  · exact Or.inl ⟨t, h, hbt⟩

/-- Every claw-free `{C4, C8}`-free graph with `3 ≤ G.minDegree` is `C5`-free! -/
theorem clawfree_no_c5 {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 8)
    (v : V) (c : G.Walk v v) (hc : c.IsCycle) : c.length ≠ 5 := by
  intro hlen
  let v0 := c.getVert 0
  let v1 := c.getVert 1
  let v2 := c.getVert 2
  let v3 := c.getVert 3
  let v4 := c.getVert 4
  have he01 : G.Adj v0 v1 := c.adj_getVert_succ (i := 0) (by omega)
  have he12 : G.Adj v1 v2 := c.adj_getVert_succ (i := 1) (by omega)
  have he23 : G.Adj v2 v3 := c.adj_getVert_succ (i := 2) (by omega)
  have he34 : G.Adj v3 v4 := c.adj_getVert_succ (i := 3) (by omega)
  have he40 : G.Adj v4 v0 := by
    have := c.adj_getVert_succ (i := 4) (by omega)
    have h5 : c.getVert 5 = v0 := by
      dsimp only [v0]; rw [← hlen, c.getVert_length, c.getVert_zero]
    rwa [h5] at this
  have hne_ij : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → c.getVert i ≠ c.getVert j := by
    intro i j hi hj hij heq
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hget : ∀ t (ht : t < 5), c.support.tail[t]'(by simp; omega) = c.getVert (t + 1) := by
      intro t ht; rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
    have h50 : c.getVert 5 = c.getVert 0 := by rw [← hlen, c.getVert_length, c.getVert_zero]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : c.support.tail[4]'(by simp; omega) = c.support.tail[j - 1]'(by simp; omega) := by
        rw [hget 4 (by omega), hget (j - 1) (by omega), show j - 1 + 1 = j by omega]
        exact h50.trans heq
      have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega
    · by_cases hj0 : j = 0
      · subst hj0
        have h1 : c.support.tail[i - 1]'(by simp; omega) = c.support.tail[4]'(by simp; omega) := by
          rw [hget (i - 1) (by omega), hget 4 (by omega), show i - 1 + 1 = i by omega]
          exact heq.trans h50.symm
        have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega
      · have h1 : c.support.tail[i - 1]'(by simp; omega) = c.support.tail[j - 1]'(by simp; omega) := by
          rw [hget (i - 1) (by omega), hget (j - 1) (by omega), show i - 1 + 1 = i by omega,
            show j - 1 + 1 = j by omega]
          exact heq
        have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega
  -- Helper: any chordless 5-cycle with 3 triangle edges (either 0,1,2 or 0,1,3) yields a C8!
  have hkill : ∀ (a0 a1 a2 a3 a4 : V),
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 →
      a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      G.Adj a0 a1 → G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 → G.Adj a4 a0 →
      (∃ t0, G.Adj a0 t0 ∧ G.Adj a1 t0) →
      (∃ t1, G.Adj a1 t1 ∧ G.Adj a2 t1) →
      ((∃ t2, G.Adj a2 t2 ∧ G.Adj a3 t2) ∨ (∃ t3, G.Adj a3 t3 ∧ G.Adj a4 t3)) → False := by
    intro a0 a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      e01 e12 e23 e34 e40 ⟨t0, h0t0, h1t0⟩ ⟨t1, h1t1, h2t1⟩ hthird
    have hnc02 : ¬ G.Adj a0 a2 := fun h => mk_c4 G hno4 h02 h03 h04 h23 h24 h34 h e23 e34 e40
    have hnc03 : ¬ G.Adj a0 a3 := fun h => mk_c4 G hno4 h01 h02 h03 h12 h13 h23 e01 e12 e23 h.symm
    have hnc13 : ¬ G.Adj a1 a3 := fun h => mk_c4 G hno4 h13 h14 h01.symm h34 h03.symm h04.symm h e34 e40 e01
    have hnc14 : ¬ G.Adj a1 a4 := fun h => mk_c4 G hno4 h12 h13 h14 h23 h24 h34 e12 e23 e34 h.symm
    have hnc24 : ¬ G.Adj a2 a4 := fun h => mk_c4 G hno4 h24 h02.symm h12.symm h04.symm h14.symm h01 h e40 e01 e12
    have ht0_out : t0 ≠ a0 ∧ t0 ≠ a1 ∧ t0 ≠ a2 ∧ t0 ≠ a3 ∧ t0 ≠ a4 :=
      ⟨h0t0.ne.symm, h1t0.ne.symm, fun h => hnc02 (h ▸ h0t0), fun h => hnc03 (h ▸ h0t0), fun h => hnc14 (h ▸ h1t0)⟩
    have ht1_out : t1 ≠ a0 ∧ t1 ≠ a1 ∧ t1 ≠ a2 ∧ t1 ≠ a3 ∧ t1 ≠ a4 :=
      ⟨fun h => hnc02 (h ▸ h2t1).symm, h1t1.ne.symm, h2t1.ne.symm, fun h => hnc13 (h ▸ h1t1), fun h => hnc24 (h ▸ h2t1)⟩
    have ht01 : t0 ≠ t1 := fun h =>
      mk_c4 G hno4 ht0_out.1.symm h02 h01 ht0_out.2.2.1 ht0_out.2.1 h12.symm h0t0 (h ▸ h2t1.symm) e12.symm e01.symm
    rcases hthird with ⟨t2, h2t2, h3t2⟩ | ⟨t3, h3t3, h4t3⟩
    · have ht2_out : t2 ≠ a0 ∧ t2 ≠ a1 ∧ t2 ≠ a2 ∧ t2 ≠ a3 ∧ t2 ≠ a4 :=
        ⟨fun h => hnc02 (h ▸ h2t2).symm, fun h => hnc13 (h ▸ h3t2).symm, h2t2.ne.symm, h3t2.ne.symm, fun h => hnc24 (h ▸ h2t2)⟩
      have ht12 : t1 ≠ t2 := fun h =>
        mk_c4 G hno4 ht1_out.2.1.symm h13 h12 ht1_out.2.2.2.1 ht1_out.2.2.1 h23.symm h1t1 (h ▸ h3t2.symm) e23.symm e12.symm
      have ht02 : t0 ≠ t2 := fun h =>
        mk_c4 G hno4 ht0_out.1.symm h02 h01 ht0_out.2.2.1 ht0_out.2.1 h12.symm h0t0 (h ▸ h2t2.symm) e12.symm e01.symm
      have hnd : [a0, t0, a1, t1, a2, t2, a3, a4].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ht0_out.1.symm, h01, ht1_out.1.symm, h02, ht2_out.1.symm, h03, h04⟩,
          ⟨ht0_out.2.1, ht01, ht0_out.2.2.1, ht02, ht0_out.2.2.2.1, ht0_out.2.2.2.2⟩,
          ⟨ht1_out.2.1.symm, h12, ht2_out.2.1.symm, h13, h14⟩,
          ⟨ht1_out.2.2.1, ht12, ht1_out.2.2.2.1, ht1_out.2.2.2.2⟩,
          ⟨ht2_out.2.2.1.symm, h23, h24⟩,
          ⟨ht2_out.2.2.2.1, ht2_out.2.2.2.2⟩, h34⟩
      exact mk_c8 G hno8 hnd h0t0 h1t0.symm h1t1 h2t1.symm h2t2 h3t2.symm e34 e40
    · have ht3_out : t3 ≠ a0 ∧ t3 ≠ a1 ∧ t3 ≠ a2 ∧ t3 ≠ a3 ∧ t3 ≠ a4 :=
        ⟨fun h => hnc03 (h ▸ h3t3).symm, fun h => hnc13 (h ▸ h3t3).symm, fun h => hnc24 (h ▸ h4t3).symm, h3t3.ne.symm, h4t3.ne.symm⟩
      have ht03 : t0 ≠ t3 := fun h =>
        mk_c4 G hno4 ht0_out.1.symm h03 h04 ht0_out.2.2.2.1 ht0_out.2.2.2.2 h34 h0t0 (h ▸ h3t3.symm) e34 e40
      have ht13 : t1 ≠ t3 := fun h =>
        mk_c4 G hno4 ht1_out.2.1.symm h13 h12 ht1_out.2.2.2.1 ht1_out.2.2.1 h23.symm h1t1 (h ▸ h3t3.symm) e23.symm e12.symm
      have hnd : [a0, t0, a1, t1, a2, a3, t3, a4].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ht0_out.1.symm, h01, ht1_out.1.symm, h02, h03, ht3_out.1.symm, h04⟩,
          ⟨ht0_out.2.1, ht01, ht0_out.2.2.1, ht0_out.2.2.2.1, ht03, ht0_out.2.2.2.2⟩,
          ⟨ht1_out.2.1.symm, h12, h13, ht3_out.2.1.symm, h14⟩,
          ⟨ht1_out.2.2.1, ht1_out.2.2.2.1, ht13, ht1_out.2.2.2.2⟩,
          ⟨h23, ht3_out.2.2.1.symm, h24⟩,
          ⟨ht3_out.2.2.2.1.symm, h34⟩, ht3_out.2.2.2.2⟩
      exact mk_c8 G hno8 hnd h0t0 h1t0.symm h1t1 h2t1.symm e23 h3t3 h4t3.symm e40
  have h01 : v0 ≠ v1 := hne_ij 0 1 (by omega) (by omega) (by omega)
  have h02 : v0 ≠ v2 := hne_ij 0 2 (by omega) (by omega) (by omega)
  have h03 : v0 ≠ v3 := hne_ij 0 3 (by omega) (by omega) (by omega)
  have h04 : v0 ≠ v4 := hne_ij 0 4 (by omega) (by omega) (by omega)
  have h12 : v1 ≠ v2 := hne_ij 1 2 (by omega) (by omega) (by omega)
  have h13 : v1 ≠ v3 := hne_ij 1 3 (by omega) (by omega) (by omega)
  have h14 : v1 ≠ v4 := hne_ij 1 4 (by omega) (by omega) (by omega)
  have h23 : v2 ≠ v3 := hne_ij 2 3 (by omega) (by omega) (by omega)
  have h24 : v2 ≠ v4 := hne_ij 2 4 (by omega) (by omega) (by omega)
  have h34 : v3 ≠ v4 := hne_ij 3 4 (by omega) (by omega) (by omega)
  have hnc02 : ¬ G.Adj v0 v2 := fun h => mk_c4 G hno4 h02 h03 h04 h23 h24 h34 h he23 he34 he40
  have hnc03 : ¬ G.Adj v0 v3 := fun h => mk_c4 G hno4 h01 h02 h03 h12 h13 h23 he01 he12 he23 h.symm
  have hnc13 : ¬ G.Adj v1 v3 := fun h => mk_c4 G hno4 h13 h14 h01.symm h34 h03.symm h04.symm h he34 he40 he01
  have hnc14 : ¬ G.Adj v1 v4 := fun h => mk_c4 G hno4 h12 h13 h14 h23 h24 h34 he12 he23 he34 h.symm
  have hnc24 : ¬ G.Adj v2 v4 := fun h => mk_c4 G hno4 h24 h02.symm h12.symm h04.symm h14.symm h01 h he40 he01 he12
  have p01 := no_two_consec_U G hmin hcf he01 he12 hnc02 h02
  have p12 := no_two_consec_U G hmin hcf he12 he23 hnc13 h13
  have p23 := no_two_consec_U G hmin hcf he23 he34 hnc24 h24
  have p34 := no_two_consec_U G hmin hcf he34 he40 (fun h => hnc03 h.symm) h03.symm
  have p40 := no_two_consec_U G hmin hcf he40 he01 (fun h => hnc14 h.symm) h14.symm
  -- At least one cyclic rotation has (P_i ∧ P_{i+1}) ∧ (P_{i+2} ∨ P_{i+3})!
  rcases p01 with h0 | h1
  · rcases p23 with h2 | h3
    · rcases p40 with h4 | _
      · exact hkill v4 v0 v1 v2 v3 h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23
          he40 he01 he12 he23 he34 h4 h0 (Or.inr h2)
      · rcases p12 with h1 | _
        · exact hkill v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
            he01 he12 he23 he34 he40 h0 h1 (Or.inl h2)
        · rcases p34 with h3' | h4'
          · exact hkill v2 v3 v4 v0 v1 h23 h24 h02.symm h12.symm h34 h03.symm h13.symm h04.symm h14.symm h01
              he23 he34 he40 he01 he12 h2 h3' (Or.inr h0)
          · exact hkill v4 v0 v1 v2 v3 h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23
              he40 he01 he12 he23 he34 h4' h0 (Or.inr h2)
    · rcases p12 with h1 | h2
      · exact hkill v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
          he01 he12 he23 he34 he40 h0 h1 (Or.inr h3)
      · exact hkill v2 v3 v4 v0 v1 h23 h24 h02.symm h12.symm h34 h03.symm h13.symm h04.symm h14.symm h01
          he23 he34 he40 he01 he12 h2 h3 (Or.inr h0)
  · rcases p34 with h3 | h4
    · rcases p23 with h2 | _
      · exact hkill v1 v2 v3 v4 v0 h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm
          he12 he23 he34 he40 he01 h1 h2 (Or.inl h3)
      · rcases p40 with h4' | h0'
        · exact hkill v3 v4 v0 v1 v2 h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12
            he34 he40 he01 he12 he23 h3 h4' (Or.inr h1)
        · exact hkill v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
            he01 he12 he23 he34 he40 h0' h1 (Or.inr h3)
    · rcases p23 with h2 | h3
      · exact hkill v1 v2 v3 v4 v0 h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm
          he12 he23 he34 he40 he01 h1 h2 (Or.inr h4)
      · exact hkill v3 v4 v0 v1 v2 h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12
          he34 he40 he01 he12 he23 h3 h4 (Or.inr h1)

end W3ClawFreeNoC5

/-! Purely analytic order lower bounds for finite cubic graphs avoiding
    cycles of lengths 3, 4, 6, 7, 8, 11, 12 (and 13):
    - With a C_5: at least 60 vertices.
    - With a C_9 (and no C_5): at least 54 vertices.
    - With a C_10 (and no C_5, C_9): at least 60 vertices.
    - With girth at least 11: at least 94 vertices (Moore depth-5 tree).
    Combining these gives at least 54 vertices unconditionally. -/

namespace W3ClawFreeCubic162

open SimpleGraph Finset

/-! Section 1: Cycle, ring, arc, and cubic-neighbor helpers -/

private lemma isCycle_three_le_length {W : Type*} {Q : SimpleGraph W}
    {v : W} {c : Q.Walk v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons h1 p1 =>
    cases p1 with
    | nil => exact (Q.irrefl h1).elim
    | cons h2 p2 =>
      cases p2 with
      | nil =>
        have hnd := hc.edges_nodup
        simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_singleton] at hnd
        exact (hnd.1 Sym2.eq_swap).elim
      | cons h3 p3 =>
        simp only [Walk.length_cons]
        omega

private lemma exists_walk_of_chain {W : Type*} {Q : SimpleGraph W} :
    ∀ (l : List W) (a b : W) (hne : l ≠ []), l.IsChain Q.Adj →
      l.head hne = a → l.getLast hne = b →
      ∃ p : Q.Walk a b, p.support = l ∧ p.length + 1 = l.length
  | [], _, _, hne, _, _, _ => (hne rfl).elim
  | [x], a, b, _, _, ha, hb => by
    simp only [List.head_cons, List.getLast_singleton] at ha hb
    subst ha; subst hb
    exact ⟨Walk.nil, rfl, rfl⟩
  | x :: y :: rest, a, b, _, hch, ha, hb => by
    simp only [List.head_cons] at ha
    subst ha
    have hab : Q.Adj x y := (List.isChain_cons_cons.mp hch).1
    have htail : (y :: rest).IsChain Q.Adj := (List.isChain_cons_cons.mp hch).2
    have hb' : (y :: rest).getLast (by simp) = b := by
      simpa [List.getLast_cons] using hb
    obtain ⟨p, hsup, hlen⟩ := exists_walk_of_chain (y :: rest) y b (by simp) htail rfl hb'
    refine ⟨Walk.cons hab p, ?_, ?_⟩
    · rw [Walk.support_cons, hsup]
    · rw [Walk.length_cons]
      simp only [List.length_cons] at hlen ⊢
      omega

private lemma not_mem_edges_of_isPath_two_le {W : Type*} {Q : SimpleGraph W}
    {u v : W} (p : Q.Walk v u) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | cons h1 p' =>
    rename_i x
    have hsup : (Walk.cons h1 p').support = v :: p'.support := rfl
    have hnd : (v :: p'.support).Nodup := hsup ▸ hp.support_nodup
    have hv_not : v ∉ p'.support := (List.nodup_cons.mp hnd).1
    have hp'_nd : p'.support.Nodup := (List.nodup_cons.mp hnd).2
    have hlen' : 1 ≤ p'.length := by simp at hlen; omega
    have hxu : x ≠ u := by
      intro hEq
      subst hEq
      cases p' with
      | nil => simp at hlen'
      | cons h2 q =>
        have hu_mem : x ∈ q.support := Walk.end_mem_support q
        exact (List.nodup_cons.mp hp'_nd).1 hu_mem
    have hvu : v ≠ u := fun hEq => hv_not (hEq ▸ Walk.end_mem_support p')
    simp only [Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, ?_⟩
    · intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨huv, _⟩ | ⟨hux, _⟩
      · exact hvu huv.symm
      · exact hxu hux.symm
    · intro hmem
      exact hv_not (Walk.mem_support_of_mem_edges hmem (by simp))

private lemma exists_cycle_of_ring {W : Type*} {Q : SimpleGraph W}
    (l : List W) (hlen : 3 ≤ l.length) (hnd : l.Nodup)
    (hch : l.IsChain Q.Adj) (hcl : ∀ h : l ≠ [], Q.Adj (l.getLast h) (l.head h)) :
    ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = l.length := by
  have hne : l ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨p, hsup, hplen⟩ := exists_walk_of_chain l (l.head hne) (l.getLast hne) hne hch rfl rfl
  have hp_path : p.IsPath := Walk.IsPath.mk' (by rw [hsup]; exact hnd)
  have hnotmem : s(l.getLast hne, l.head hne) ∉ p.edges :=
    not_mem_edges_of_isPath_two_le p hp_path (by omega)
  refine ⟨l.getLast hne, Walk.cons (hcl hne) p, ?_, ?_⟩
  · exact (Walk.cons_isCycle_iff p (hcl hne)).mpr ⟨hp_path, hnotmem⟩
  · simp [Walk.length_cons, hplen]

private lemma fin_val_one_of_gt {k : ℕ} [NeZero k] (hk : 1 < k) : (1 : Fin k).val = 1 := by
  rw [Fin.val_one' k]
  exact Nat.mod_eq_of_lt hk

private lemma exists_ring_of_cycle {W : Type*} {Q : SimpleGraph W}
    {v0 : W} {c : Q.Walk v0 v0} (hc : c.IsCycle) {k : ℕ} [NeZero k]
    (hk : c.length = k) (hk3 : 3 ≤ k) :
    ∃ v : Fin k → W, Function.Injective v ∧ ∀ i : Fin k, Q.Adj (v i) (v (i + 1)) := by
  refine ⟨fun i => c.getVert i.val, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    have hsup_len : c.support.length = k + 1 := by rw [Walk.length_support, hk]
    have htail_nd : c.support.tail.Nodup := hc.support_nodup
    have hdrop_eq : ∀ r : Fin k,
        c.getVert r.val = c.support.tail[if r.val = 0 then k - 1 else r.val - 1]'(by
          simp [List.length_tail, hsup_len]; split_ifs <;> omega) := by
      intro r
      by_cases hr : r.val = 0
      · simp only [hr, ↓reduceIte]
        have h1 : c.getVert 0 = c.getVert c.length := by
          rw [Walk.getVert_zero, Walk.getVert_length]
        rw [h1, Walk.getVert_eq_support_getElem c le_rfl]
        rw [List.getElem_tail]
        congr 1
        omega
      · simp only [hr, ↓reduceIte]
        rw [Walk.getVert_eq_support_getElem c (by omega)]
        rw [List.getElem_tail]
        congr 1
        omega
    rw [hdrop_eq i, hdrop_eq j] at hij
    let fi : Fin c.support.tail.length :=
      ⟨if i.val = 0 then k - 1 else i.val - 1, by simp [List.length_tail, hsup_len]; split_ifs <;> omega⟩
    let fj : Fin c.support.tail.length :=
      ⟨if j.val = 0 then k - 1 else j.val - 1, by simp [List.length_tail, hsup_len]; split_ifs <;> omega⟩
    have hidx : fi = fj := (List.nodup_iff_injective_getElem.mp htail_nd) hij
    ext
    have hidx' : (if i.val = 0 then k - 1 else i.val - 1) =
        (if j.val = 0 then k - 1 else j.val - 1) := congrArg Fin.val hidx
    split_ifs at hidx' with hi hj hj <;> omega
  · intro i
    have hsucc := c.adj_getVert_succ (by omega : i.val < c.length)
    have h1k : (1 : Fin k).val = 1 := fin_val_one_of_gt (by omega)
    by_cases hi : i.val + 1 < k
    · have hval : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, h1k]
        exact Nat.mod_eq_of_lt hi
      simpa [hval] using hsucc
    · have hi_eq : i.val + 1 = k := by omega
      have hval : (i + 1).val = 0 := by
        rw [Fin.val_add, h1k, hi_eq, Nat.mod_self]
      have hgv : c.getVert (i.val + 1) = c.getVert 0 := by
        rw [hi_eq, ← hk, Walk.getVert_length, Walk.getVert_zero]
      simpa [hval, hgv] using hsucc

private lemma fin_sub_add_sub {k : ℕ} [NeZero k] {i j : Fin k} (hij : i ≠ j) :
    (j - i).val + (i - j).val = k := by
  have hne1 : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hne2 : i - j ≠ 0 := sub_ne_zero.mpr hij
  have hpos1 : 0 < (j - i).val := Nat.pos_of_ne_zero (fun h => hne1 (Fin.ext h))
  have hpos2 : 0 < (i - j).val := Nat.pos_of_ne_zero (fun h => hne2 (Fin.ext h))
  have hlt1 : (j - i).val < k := (j - i).isLt
  have hlt2 : (i - j).val < k := (i - j).isLt
  have hsum : ((j - i).val + (i - j).val) % k = 0 := by
    have h0 : ((j - i) + (i - j)).val = (0 : Fin k).val := congrArg Fin.val (by simp)
    rw [Fin.val_add, Fin.val_zero] at h0
    exact h0
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hm1 : m = 1 := by nlinarith
  rw [hm, hm1, mul_one]

private lemma exists_arc_fwd {W : Type*} {Q : SimpleGraph W} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (v : Fin k → W) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, Q.Adj (v i) (v (i + 1)))
    (i j : Fin k) :
    ∃ arc : List W,
      arc.length = (j - i).val + 1 ∧
      arc.Nodup ∧
      arc.IsChain Q.Adj ∧
      (∀ x ∈ arc, ∃ r : Fin k, x = v r) ∧
      (∀ h : arc ≠ [], arc.head h = v i) ∧
      (∀ h : arc ≠ [], arc.getLast h = v j) := by
  let d := (j - i).val
  let arc := (List.range (d + 1)).map (fun t : ℕ => v (i + ⟨t % k, Nat.mod_lt t (by omega)⟩))
  have hdlt : d < k := (j - i).isLt
  have hlen : arc.length = d + 1 := by simp [arc]
  have hnd : arc.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    have hfin := add_left_cancel (hv_inj hab)
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    rw [Nat.mod_eq_of_lt (by omega : a < k), Nat.mod_eq_of_lt (by omega : b < k)] at hval
    exact hval
  have hch : arc.IsChain Q.Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    simp only [arc, List.length_map, List.length_range] at ht
    simp only [arc, List.getElem_map, List.getElem_range]
    have hstep : i + (⟨(t + 1) % k, Nat.mod_lt (t + 1) (by omega)⟩ : Fin k) =
        (i + ⟨t % k, Nat.mod_lt t (by omega)⟩) + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add, Fin.val_add, fin_val_one_of_gt (by omega)]
      dsimp only
      calc (i.val + (t + 1) % k) % k
          = (i.val + (t + 1)) % k := Nat.add_mod_mod _ _ _
        _ = ((i.val + t) + 1) % k := by rw [add_assoc]
        _ = ((i.val + t) % k + 1) % k := (Nat.mod_add_mod _ _ _).symm
        _ = ((i.val + t % k) % k + 1) % k := by rw [Nat.add_mod_mod]
    rw [hstep]
    exact hv_adj (i + ⟨t % k, Nat.mod_lt t (by omega)⟩)
  have hmem : ∀ x ∈ arc, ∃ r : Fin k, x = v r := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    exact ⟨i + ⟨t % k, Nat.mod_lt t (by omega)⟩, rfl⟩
  have hhd : ∀ h : arc ≠ [], arc.head h = v i := by
    intro h
    rw [List.head_eq_getElem]
    simp only [arc, List.getElem_map, List.getElem_range]
    have h0 : (⟨0 % k, Nat.mod_lt 0 (by omega)⟩ : Fin k) = 0 := Fin.ext (by simp)
    rw [h0, add_zero]
  have hlt : ∀ h : arc ≠ [], arc.getLast h = v j := by
    intro h
    rw [List.getLast_eq_getElem]
    simp only [arc, List.length_map, List.length_range, Nat.add_sub_cancel,
      List.getElem_map, List.getElem_range]
    have hd_cast : (⟨d % k, Nat.mod_lt d (by omega)⟩ : Fin k) = j - i := by
      apply Fin.ext
      dsimp only [d]
      exact Nat.mod_eq_of_lt hdlt
    rw [hd_cast, add_sub_cancel]
  exact ⟨arc, hlen, hnd, hch, hmem, hhd, hlt⟩

private lemma cycle_of_fwd_arc_ext {W : Type*} {Q : SimpleGraph W} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (v : Fin k → W) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, Q.Adj (v i) (v (i + 1)))
    (i j : Fin k) (hij : i ≠ j)
    (ext : List W) (hext_ne : ext ≠ []) (hext_nd : ext.Nodup) (hext_ch : ext.IsChain Q.Adj)
    (hext_disj : ∀ x ∈ ext, ∀ r : Fin k, x ≠ v r)
    (h1 : Q.Adj (v j) (ext.head hext_ne))
    (h2 : Q.Adj (ext.getLast hext_ne) (v i)) :
    ∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (j - i).val + 1 + ext.length := by
  obtain ⟨arc, harc_len, harc_nd, harc_ch, harc_mem, harc_hd, harc_lt⟩ :=
    exists_arc_fwd hk v hv_inj hv_adj i j
  have harc_ne : arc ≠ [] := List.length_pos_iff.mp (by omega)
  have hd_pos : 1 ≤ (j - i).val := by
    have hne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
  have hext_pos : 1 ≤ ext.length := List.length_pos_iff.mpr hext_ne
  let cyc := arc ++ ext
  have hcyc_len : cyc.length = (j - i).val + 1 + ext.length := by
    simp only [cyc, List.length_append, harc_len]
  have hcyc_nd : cyc.Nodup := by
    rw [List.nodup_append]
    refine ⟨harc_nd, hext_nd, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨r, rfl⟩ := harc_mem a ha
    exact hext_disj (v r) hb r rfl
  have hcyc_ch : cyc.IsChain Q.Adj := by
    refine List.IsChain.append harc_ch hext_ch (fun x hx y hy => ?_)
    have hx' : x = arc.getLast harc_ne := by
      rw [List.getLast?_eq_some_getLast harc_ne] at hx
      exact Option.some.inj hx.symm
    have hy' : y = ext.head hext_ne := by
      rw [List.head?_eq_some_head hext_ne] at hy
      exact Option.some.inj hy.symm
    rw [hx', hy', harc_lt harc_ne]
    exact h1
  have hcyc_cl : ∀ h : cyc ≠ [], Q.Adj (cyc.getLast h) (cyc.head h) := by
    intro h
    have hlast : cyc.getLast h = ext.getLast hext_ne :=
      List.getLast_append_of_ne_nil _ hext_ne
    have hhead : cyc.head h = arc.head harc_ne :=
      List.head_append_of_ne_nil harc_ne
    rw [hlast, hhead, harc_hd harc_ne]
    exact h2
  obtain ⟨u, c, hc, hlen⟩ := exists_cycle_of_ring cyc (by omega) hcyc_nd hcyc_ch hcyc_cl
  exact ⟨u, c, hc, hlen.trans hcyc_len⟩

private lemma cycle_of_arc_ext {W : Type*} {Q : SimpleGraph W} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (v : Fin k → W) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, Q.Adj (v i) (v (i + 1)))
    (i j : Fin k) (hij : i ≠ j)
    (ext : List W) (hext_ne : ext ≠ []) (hext_nd : ext.Nodup) (hext_ch : ext.IsChain Q.Adj)
    (hext_disj : ∀ x ∈ ext, ∀ r : Fin k, x ≠ v r)
    (h1 : Q.Adj (v j) (ext.head hext_ne))
    (h2 : Q.Adj (ext.getLast hext_ne) (v i)) :
    (∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (j - i).val + 1 + ext.length) ∧
    (∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (i - j).val + 1 + ext.length) := by
  refine ⟨cycle_of_fwd_arc_ext hk v hv_inj hv_adj i j hij ext hext_ne hext_nd hext_ch hext_disj h1 h2, ?_⟩
  have hrev_ne : ext.reverse ≠ [] := by simp [hext_ne]
  have hrev_nd : ext.reverse.Nodup := List.nodup_reverse.mpr hext_nd
  have hrev_ch : ext.reverse.IsChain Q.Adj :=
    List.isChain_reverse.mpr (hext_ch.imp fun _ _ h => h.symm)
  have hrev_disj : ∀ x ∈ ext.reverse, ∀ r : Fin k, x ≠ v r := fun x hx =>
    hext_disj x (List.mem_reverse.mp hx)
  have h1' : Q.Adj (v i) (ext.reverse.head hrev_ne) := by
    rw [List.head_reverse]
    exact h2.symm
  have h2' : Q.Adj (ext.reverse.getLast hrev_ne) (v j) := by
    rw [List.getLast_reverse]
    exact h1.symm
  obtain ⟨u, c, hc, hlen⟩ :=
    cycle_of_fwd_arc_ext hk v hv_inj hv_adj j i hij.symm ext.reverse hrev_ne hrev_nd hrev_ch
      hrev_disj h1' h2'
  exact ⟨u, c, hc, by simpa using hlen⟩

private lemma cycle_of_chord {W : Type*} {Q : SimpleGraph W} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (v : Fin k → W) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, Q.Adj (v i) (v (i + 1)))
    (i j : Fin k) (hij : i ≠ j) (h1 : j ≠ i + 1) (h2 : i ≠ j + 1)
    (hadj : Q.Adj (v i) (v j)) :
    (∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (j - i).val + 1) ∧
    (∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (i - j).val + 1) := by
  have hfwd : ∀ (a b : Fin k), a ≠ b → b ≠ a + 1 → Q.Adj (v b) (v a) →
      ∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (b - a).val + 1 := by
    intro a b hab hba1 hba
    obtain ⟨arc, harc_len, harc_nd, harc_ch, _, harc_hd, harc_lt⟩ :=
      exists_arc_fwd hk v hv_inj hv_adj a b
    have hd_ge2 : 2 ≤ (b - a).val := by
      have hne0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hne1 : b - a ≠ 1 := fun h => hba1 (by rw [← h, add_sub_cancel])
      have h0 : (b - a).val ≠ 0 := fun h => hne0 (Fin.ext h)
      have h1' : (b - a).val ≠ 1 := fun h => hne1 (Fin.ext (by
        rw [fin_val_one_of_gt (by omega)]; exact h))
      omega
    have hcl : ∀ h : arc ≠ [], Q.Adj (arc.getLast h) (arc.head h) := by
      intro h
      rw [harc_lt h, harc_hd h]
      exact hba
    obtain ⟨u, c, hc, hlen⟩ := exists_cycle_of_ring arc (by omega) harc_nd harc_ch hcl
    exact ⟨u, c, hc, hlen.trans harc_len⟩
  exact ⟨hfwd i j hij h1 hadj.symm, hfwd j i hij.symm h2 hadj⟩

private lemma exists_third_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    {Q : SimpleGraph W} [DecidableRel Q.Adj] {x a b : W}
    (hdeg : Q.degree x = 3) (hab : a ≠ b) (ha : Q.Adj x a) (hb : Q.Adj x b) :
    ∃ y : W, Q.Adj x y ∧ y ≠ a ∧ y ≠ b ∧ ∀ z, Q.Adj x z → z = a ∨ z = b ∨ z = y := by
  let S := ((Q.neighborFinset x).erase a).erase b
  have ha_mem : a ∈ Q.neighborFinset x := (Q.mem_neighborFinset x a).mpr ha
  have hb_mem : b ∈ (Q.neighborFinset x).erase a :=
    mem_erase.mpr ⟨hab.symm, (Q.mem_neighborFinset x b).mpr hb⟩
  have hcard : S.card = 1 := by
    rw [card_erase_of_mem hb_mem, card_erase_of_mem ha_mem,
      Q.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨y, hy⟩ := card_eq_one.mp hcard
  have hy_mem : y ∈ S := by rw [hy]; exact mem_singleton_self y
  have h1 := mem_erase.mp hy_mem
  have h2 := mem_erase.mp h1.2
  have hyb : y ≠ b := h1.1
  have hya : y ≠ a := h2.1
  have hyx : Q.Adj x y := (Q.mem_neighborFinset x y).mp h2.2
  refine ⟨y, hyx, hya, hyb, ?_⟩
  intro z hz
  by_cases hza : z = a
  · exact Or.inl hza
  · by_cases hzb : z = b
    · exact Or.inr (Or.inl hzb)
    · right; right
      have hzS : z ∈ S :=
        mem_erase.mpr ⟨hzb, mem_erase.mpr ⟨hza, (Q.mem_neighborFinset x z).mpr hz⟩⟩
      rw [hy] at hzS
      exact mem_singleton.mp hzS

private lemma exists_two_other_neighbors {W : Type*} [Fintype W] [DecidableEq W]
    {Q : SimpleGraph W} [DecidableRel Q.Adj] {x a : W}
    (hdeg : Q.degree x = 3) (ha : Q.Adj x a) :
    ∃ f : Fin 2 → W, Function.Injective f ∧ (∀ c : Fin 2, Q.Adj x (f c) ∧ f c ≠ a) ∧
      ∀ z, Q.Adj x z → z = a ∨ ∃ c : Fin 2, z = f c := by
  let S := (Q.neighborFinset x).erase a
  have ha_mem : a ∈ Q.neighborFinset x := (Q.mem_neighborFinset x a).mpr ha
  have hcard : S.card = 2 := by
    rw [card_erase_of_mem ha_mem, Q.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨y0, y1, hne, hS⟩ := card_eq_two.mp hcard
  have hy0 : y0 ∈ S := by rw [hS]; simp
  have hy1 : y1 ∈ S := by rw [hS]; simp
  let f : Fin 2 → W := fun c => if c = 0 then y0 else y1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro c1 c2 hc
    fin_cases c1 <;> fin_cases c2
    · rfl
    · exact (hne (by simpa [f] using hc)).elim
    · exact (hne (by simpa [f] using hc.symm)).elim
    · rfl
  · intro c
    fin_cases c
    · obtain ⟨h0a, h0x⟩ := mem_erase.mp hy0
      exact ⟨(Q.mem_neighborFinset x y0).mp h0x, h0a⟩
    · obtain ⟨h1a, h1x⟩ := mem_erase.mp hy1
      exact ⟨(Q.mem_neighborFinset x y1).mp h1x, h1a⟩
  · intro z hz
    by_cases hza : z = a
    · exact Or.inl hza
    · right
      have hzS : z ∈ S := mem_erase.mpr ⟨hza, (Q.mem_neighborFinset x z).mpr hz⟩
      rw [hS, mem_insert, mem_singleton] at hzS
      rcases hzS with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩

private lemma exists_neighbor_outside_of_unique_and_at_most_one
    {W : Type*} [Fintype W] [DecidableEq W]
    {Q : SimpleGraph W} [DecidableRel Q.Adj] {x p : W}
    (hdeg : Q.degree x = 3) (S1 S2 : Finset W)
    (hS1 : ∀ y ∈ S1, Q.Adj x y → y = p)
    (hS2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, Q.Adj x y1 → Q.Adj x y2 → y1 = y2) :
    ∃ y : W, Q.Adj x y ∧ y ∉ S1 ∧ y ∉ S2 := by
  have hc1 : (Q.neighborFinset x ∩ S1).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    rw [mem_inter, Q.mem_neighborFinset] at ha hb
    exact (hS1 a ha.2 ha.1).trans (hS1 b hb.2 hb.1).symm
  have hc2 : (Q.neighborFinset x ∩ S2).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    rw [mem_inter, Q.mem_neighborFinset] at ha hb
    exact hS2 a ha.2 b hb.2 ha.1 hb.1
  have hcu : (Q.neighborFinset x ∩ (S1 ∪ S2)).card ≤ 2 := by
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (by omega)
  have hpos : 0 < ((Q.neighborFinset x) \ (S1 ∪ S2)).card := by
    have hsplit : (Q.neighborFinset x).card =
        ((Q.neighborFinset x) \ (S1 ∪ S2)).card + (Q.neighborFinset x ∩ (S1 ∪ S2)).card := by
      rw [add_comm]
      exact (card_inter_add_card_sdiff _ _).symm
    rw [Q.card_neighborFinset_eq_degree, hdeg] at hsplit
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  rw [mem_sdiff, Q.mem_neighborFinset, mem_union, not_or] at hy
  exact ⟨y, hy.1, hy.2.1, hy.2.2⟩

private lemma fin_add_one_ne_sub_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    i + 1 ≠ i - 1 := by
  intro h
  have h1 : (i + 1) + 1 = i := by
    have := congrArg (· + 1) h
    rwa [sub_add_cancel] at this
  have h2 : (i.val + 2) % k = i.val := by
    have hv := congrArg Fin.val h1
    rw [Fin.val_add, Fin.val_add, fin_val_one_of_gt (by omega), Nat.mod_add_mod] at hv
    exact hv
  have hi : i.val < k := i.isLt
  by_cases hlt : i.val + 2 < k
  · rw [Nat.mod_eq_of_lt hlt] at h2
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega

/-! Section 2: C_5 case (at least 60 vertices) -/

theorem cubic_c5_order_ge_60
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
      c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12)
    (hc5 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 5) :
    60 ≤ Fintype.card W := by
  classical
  obtain ⟨v0, c0, hc0, hc0_len⟩ := hc5
  obtain ⟨v, hv_inj, hv_adj⟩ := exists_ring_of_cycle hc0 hc0_len (by omega)
  -- No chords on C_5 (any chord gives a C_3)
  have hv_no_chord : ∀ i j : Fin 5, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → ¬ Q.Adj (v i) (v j) := by
    intro i j hij h1 h2 hadj
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_chord (by omega) v hv_inj hv_adj i j hij h1 h2 hadj
    have hsum := fin_sub_add_sub hij
    have hf1 := (hforb _ c1 hc1).1
    have hf2 := (hforb _ c2 hc2).1
    have hd1 : (j - i).val ≠ 0 := fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm
    have hd2 : (i - j).val ≠ 0 := fun h => hij (sub_eq_zero.mp (Fin.ext h))
    have hd1' : (j - i).val ≠ 1 := fun h => h1 (by
      have : j - i = 1 := Fin.ext (by rw [fin_val_one_of_gt (by omega)]; exact h)
      rw [← this, add_sub_cancel])
    have hd2' : (i - j).val ≠ 1 := fun h => h2 (by
      have : i - j = 1 := Fin.ext (by rw [fin_val_one_of_gt (by omega)]; exact h)
      rw [← this, add_sub_cancel])
    omega
  -- Layer 1: u i is the unique neighbor of v i outside {v(i+1), v(i-1)}
  have hu_ex : ∀ i : Fin 5, ∃ y : W, Q.Adj (v i) y ∧ y ≠ v (i + 1) ∧ y ≠ v (i - 1) ∧
      ∀ z, Q.Adj (v i) z → z = v (i + 1) ∨ z = v (i - 1) ∨ z = y := by
    intro i
    have hne : v (i + 1) ≠ v (i - 1) := fun h => fin_add_one_ne_sub_one (by omega) i (hv_inj h)
    have hprev : Q.Adj (v i) (v (i - 1)) := by
      have := hv_adj (i - 1)
      rw [sub_add_cancel] at this
      exact this.symm
    exact exists_third_neighbor (hdeg (v i)) hne (hv_adj i) hprev
  let u : Fin 5 → W := fun i => (hu_ex i).choose
  have hu_adj : ∀ i : Fin 5, Q.Adj (v i) (u i) := fun i => (hu_ex i).choose_spec.1
  have hu_ne_succ : ∀ i : Fin 5, u i ≠ v (i + 1) := fun i => (hu_ex i).choose_spec.2.1
  have hu_ne_pred : ∀ i : Fin 5, u i ≠ v (i - 1) := fun i => (hu_ex i).choose_spec.2.2.1
  have hu_disj0 : ∀ i r : Fin 5, u i ≠ v r := by
    intro i r hir
    have hadj : Q.Adj (v i) (v r) := hir ▸ hu_adj i
    have hne : i ≠ r := fun h => Q.irrefl (h ▸ hadj)
    have h1 : r ≠ i + 1 := fun h => hu_ne_succ i (hir.trans (congrArg v h))
    have h2 : i ≠ r + 1 := fun h => hu_ne_pred i (hir.trans (congrArg v (by
      rw [h, add_sub_cancel_right])))
    exact hv_no_chord i r hne h1 h2 hadj
  have hu_no_other_v : ∀ i j : Fin 5, Q.Adj (u i) (v j) → i = j := by
    intro i j hadj
    by_contra hij
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u i] (by simp) (by simp) (by simp)
        (fun x hx r => by simp only [List.mem_singleton] at hx; subst hx; exact hu_disj0 i r)
        (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
    have hsum := fin_sub_add_sub hij
    have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    simp only [List.length_singleton] at hl1 hl2
    omega
  have hu_inj : Function.Injective u := by
    intro i j hij
    exact hu_no_other_v i j (hij ▸ (hu_adj j).symm)
  have hu_indep : ∀ i j : Fin 5, ¬ Q.Adj (u i) (u j) := by
    intro i j hadj
    have hij : i ≠ j := fun h => Q.irrefl (h ▸ hadj)
    have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
    have hnd : [u j, u i].Nodup := by simp [hne_u]
    have hch : [u j, u i].IsChain Q.Adj := by simp [hadj.symm]
    have hdisj : ∀ x ∈ [u j, u i], ∀ r : Fin 5, x ≠ v r := by
      intro x hx r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hu_disj0 j r
      · exact hu_disj0 i r
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u j, u i] (by simp) hnd hch hdisj
        (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
    have hsum := fin_sub_add_sub hij
    have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    simp only [List.length_cons, List.length_nil] at hl1 hl2
    omega
  -- Layer 2: w i a (2 neighbors of u i other than v i)
  have hw_ex : ∀ i : Fin 5, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ a : Fin 2, Q.Adj (u i) (f a) ∧ f a ≠ v i) ∧
      ∀ y, Q.Adj (u i) y → y = v i ∨ ∃ a : Fin 2, y = f a :=
    fun i => exists_two_other_neighbors (hdeg (u i)) (hu_adj i).symm
  let w : Fin 5 → Fin 2 → W := fun i => (hw_ex i).choose
  have hw_inj_same : ∀ i : Fin 5, Function.Injective (w i) := fun i => (hw_ex i).choose_spec.1
  have hw_adj : ∀ i a, Q.Adj (u i) (w i a) := fun i a => ((hw_ex i).choose_spec.2.1 a).1
  have hw_ne_v : ∀ i a, w i a ≠ v i := fun i a => ((hw_ex i).choose_spec.2.1 a).2
  have hw_cover : ∀ i y, Q.Adj (u i) y → y = v i ∨ ∃ a : Fin 2, y = w i a :=
    fun i => (hw_ex i).choose_spec.2.2
  have hw_disj0 : ∀ i a r, w i a ≠ v r := by
    intro i a r hEq
    have hri := hu_no_other_v i r (hEq ▸ hw_adj i a)
    exact hw_ne_v i a (hEq.trans (congrArg v hri.symm))
  have hw_disj1 : ∀ i a r, w i a ≠ u r := by
    intro i a r hEq
    exact hu_indep i r (hEq ▸ hw_adj i a)
  have hw_inj : ∀ i a j b, w i a = w j b → i = j ∧ a = b := by
    intro i a j b hEq
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, hw_inj_same i hEq⟩
    · have hnd : [u j, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 i a j).symm, fun h => hij (hu_inj h).symm⟩, hw_disj1 i a i⟩
      have hch : [u j, w i a, u i].IsChain Q.Adj := by
        simp [hEq ▸ hw_adj j b, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [u j, w i a, u i], ∀ r : Fin 5, x ≠ v r := by
        intro x hx r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u j, w i a, u i] (by simp) hnd hch
          hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hw_indep : ∀ i a j b, ¬ Q.Adj (w i a) (w j b) := by
    intro i a j b hadj
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun h => Q.irrefl (h ▸ hadj)
      have hne_w : w i a ≠ w i b := fun h => hab (hw_inj_same i h)
      have hnd : [u i, w i a, w i b].Nodup := by
        simp [Ne.symm (hw_disj1 i a i), Ne.symm (hw_disj1 i b i), hne_w]
      have hch : [u i, w i a, w i b].IsChain Q.Adj := by simp [hw_adj i a, hadj]
      obtain ⟨_, c, hc, hlen⟩ := exists_cycle_of_ring [u i, w i a, w i b] (by simp) hnd hch
        (fun _ => by simpa using (hw_adj i b).symm)
      exact (hforb _ c hc).1 (by simpa using hlen)
    · have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
      have hne_w : w j b ≠ w i a := fun h => hij (hw_inj j b i a h).1.symm
      have hnd : [u j, w j b, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 j b j).symm, (hw_disj1 i a j).symm, hne_u⟩,
          ⟨hne_w, hw_disj1 j b i⟩, hw_disj1 i a i⟩
      have hch : [u j, w j b, w i a, u i].IsChain Q.Adj := by
        simp [hw_adj j b, hadj.symm, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [u j, w j b, w i a, u i], ∀ r : Fin 5, x ≠ v r := by
        intro x hx r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 j b r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u j, w j b, w i a, u i] (by simp)
          hnd hch hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hw_no_v : ∀ i a r, ¬ Q.Adj (w i a) (v r) := by
    intro i a r hadj
    by_cases hir : i = r
    · subst hir
      have hnd : [v i, u i, w i a].Nodup := by
        simp [Ne.symm (hu_disj0 i i), Ne.symm (hw_disj0 i a i), Ne.symm (hw_disj1 i a i)]
      have hch : [v i, u i, w i a].IsChain Q.Adj := by simp [hu_adj i, hw_adj i a]
      obtain ⟨_, c, hc, hlen⟩ := exists_cycle_of_ring [v i, u i, w i a] (by simp) hnd hch
        (fun _ => by simpa using hadj)
      exact (hforb _ c hc).1 (by simpa using hlen)
    · have hnd : [w i a, u i].Nodup := by simp [hw_disj1 i a i]
      have hch : [w i a, u i].IsChain Q.Adj := by simp [(hw_adj i a).symm]
      have hdisj : ∀ x ∈ [w i a, u i], ∀ s : Fin 5, x ≠ v s := by
        intro x hx s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hw_disj0 i a s
        · exact hu_disj0 i s
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i r hir [w i a, u i] (by simp) hnd hch hdisj
          (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hir
      have hd1 : 1 ≤ (r - i).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - r).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hw_no_other_u : ∀ i a r, Q.Adj (w i a) (u r) → r = i := by
    intro i a r hadj
    rcases hw_cover r (w i a) hadj.symm with hvEq | ⟨b, hwEq⟩
    · exact (hw_disj0 i a r hvEq).elim
    · exact (hw_inj i a r b hwEq).1.symm
  -- Layer 3: z i a c (2 neighbors of w i a other than u i)
  have hz_ex : ∀ i a, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ c : Fin 2, Q.Adj (w i a) (f c) ∧ f c ≠ u i) ∧
      ∀ y, Q.Adj (w i a) y → y = u i ∨ ∃ c : Fin 2, y = f c :=
    fun i a => exists_two_other_neighbors (hdeg (w i a)) (hw_adj i a).symm
  let z : Fin 5 → Fin 2 → Fin 2 → W := fun i a => (hz_ex i a).choose
  have hz_inj_same : ∀ i a, Function.Injective (z i a) := fun i a => (hz_ex i a).choose_spec.1
  have hz_adj : ∀ i a c, Q.Adj (w i a) (z i a c) := fun i a c => ((hz_ex i a).choose_spec.2.1 c).1
  have hz_ne_u : ∀ i a c, z i a c ≠ u i := fun i a c => ((hz_ex i a).choose_spec.2.1 c).2
  have hz_cover : ∀ i a y, Q.Adj (w i a) y → y = u i ∨ ∃ c : Fin 2, y = z i a c :=
    fun i a => (hz_ex i a).choose_spec.2.2
  have hz_disj0 : ∀ i a c r, z i a c ≠ v r := fun i a c r hEq =>
    hw_no_v i a r (hEq ▸ hz_adj i a c)
  have hz_disj1 : ∀ i a c r, z i a c ≠ u r := by
    intro i a c r hEq
    have hri := hw_no_other_u i a r (hEq ▸ hz_adj i a c)
    exact hz_ne_u i a c (hEq.trans (congrArg u hri))
  have hz_disj2 : ∀ i a c j b, z i a c ≠ w j b := fun i a c j b hEq =>
    hw_indep i a j b (hEq ▸ hz_adj i a c)
  have hz_inj : ∀ i a c j b d, z i a c = z j b d → i = j ∧ a = b ∧ c = d := by
    intro i a c j b d hEq
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b
      · subst hab
        exact ⟨rfl, rfl, hz_inj_same i a hEq⟩
      · have hne_w : w i a ≠ w i b := fun h => hab (hw_inj_same i h)
        have hnd : [u i, w i a, z i a c, w i b].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true, not_or, not_false_eq_true]
          refine ⟨⟨(hw_disj1 i a i).symm, (hz_disj1 i a c i).symm, (hw_disj1 i b i).symm⟩,
            ⟨(hz_disj2 i a c i a).symm, hne_w⟩, hz_disj2 i a c i b⟩
        have hch : [u i, w i a, z i a c, w i b].IsChain Q.Adj := by
          simp [hw_adj i a, hz_adj i a c, (hEq ▸ hz_adj i b d).symm]
        obtain ⟨_, cyc, hcyc, hlen⟩ := exists_cycle_of_ring [u i, w i a, z i a c, w i b]
          (by simp) hnd hch (fun _ => by simpa using (hw_adj i b).symm)
        exact ((hforb _ cyc hcyc).2.1 (by simpa using hlen)).elim
    · have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
      have hne_w : w j b ≠ w i a := fun h => hij (hw_inj j b i a h).1.symm
      have hnd : [u j, w j b, z i a c, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 j b j).symm, (hz_disj1 i a c j).symm, (hw_disj1 i a j).symm, hne_u⟩,
          ⟨(hz_disj2 i a c j b).symm, hne_w, hw_disj1 j b i⟩,
          ⟨hz_disj2 i a c i a, hz_disj1 i a c i⟩, hw_disj1 i a i⟩
      have hch : [u j, w j b, z i a c, w i a, u i].IsChain Q.Adj := by
        simp [hw_adj j b, hEq ▸ hz_adj j b d, (hz_adj i a c).symm, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [u j, w j b, z i a c, w i a, u i], ∀ r : Fin 5, x ≠ v r := by
        intro x hx r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 j b r
        · exact hz_disj0 i a c r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u j, w j b, z i a c, w i a, u i]
          (by simp) hnd hch hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  -- Neighbors of z i a c in L0 ∪ L1 ∪ L2: only w i a!
  have hz_no_v : ∀ i a c r, ¬ Q.Adj (z i a c) (v r) := by
    intro i a c r hadj
    by_cases hir : i = r
    · subst hir
      have hnd : [v i, u i, w i a, z i a c].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hu_disj0 i i).symm, (hw_disj0 i a i).symm, (hz_disj0 i a c i).symm⟩,
          ⟨(hw_disj1 i a i).symm, (hz_disj1 i a c i).symm⟩, (hz_disj2 i a c i a).symm⟩
      have hch : [v i, u i, w i a, z i a c].IsChain Q.Adj := by
        simp [hu_adj i, hw_adj i a, hz_adj i a c]
      obtain ⟨_, cyc, hcyc, hlen⟩ := exists_cycle_of_ring [v i, u i, w i a, z i a c]
        (by simp) hnd hch (fun _ => by simpa using hadj)
      exact (hforb _ cyc hcyc).2.1 (by simpa using hlen)
    · have hnd : [z i a c, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        exact ⟨⟨hz_disj2 i a c i a, hz_disj1 i a c i⟩, hw_disj1 i a i⟩
      have hch : [z i a c, w i a, u i].IsChain Q.Adj := by
        simp [(hz_adj i a c).symm, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [z i a c, w i a, u i], ∀ s : Fin 5, x ≠ v s := by
        intro x hx s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hz_disj0 i a c s
        · exact hw_disj0 i a s
        · exact hu_disj0 i s
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i r hir [z i a c, w i a, u i] (by simp)
          hnd hch hdisj (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hir
      have hd1 : 1 ≤ (r - i).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - r).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hz_no_u : ∀ i a c r, ¬ Q.Adj (z i a c) (u r) := by
    intro i a c r hadj
    rcases hw_cover r (z i a c) hadj.symm with hvEq | ⟨b, hwEq⟩
    · exact hz_disj0 i a c r hvEq
    · exact hz_disj2 i a c r b hwEq
  have hz_no_other_w : ∀ i a c j b, Q.Adj (z i a c) (w j b) → j = i ∧ b = a := by
    intro i a c j b hadj
    rcases hz_cover j b (z i a c) hadj.symm with huEq | ⟨d, hzEq⟩
    · exact (hz_disj1 i a c j huEq).elim
    · obtain ⟨hij, hab, _⟩ := hz_inj i a c j b d hzEq
      exact ⟨hij.symm, hab.symm⟩
  -- Key unified lemma: any x outside L0 ∪ L1 ∪ L2 has at most one neighbor in L3!
  have hz_unique_nbr : ∀ (x : W),
      (∀ r, x ≠ v r) → (∀ r, x ≠ u r) → (∀ r s, x ≠ w r s) →
      ∀ i a c j b d, Q.Adj x (z i a c) → Q.Adj x (z j b d) →
      i = j ∧ a = b ∧ c = d := by
    intro x hx0 hx1 hx2 i a c j b d hadj1 hadj2
    by_contra hne
    have hxz1 : x ≠ z i a c := fun h => Q.irrefl (h ▸ hadj1)
    have hxz2 : x ≠ z j b d := fun h => Q.irrefl (h ▸ hadj2)
    have hne_z : z i a c ≠ z j b d := fun h => hne (hz_inj i a c j b d h)
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b
      · subst hab
        have hnd : [w i a, z i a c, x, z i a d].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true, not_or, not_false_eq_true]
          refine ⟨⟨(hz_disj2 i a c i a).symm, (hx2 i a).symm, (hz_disj2 i a d i a).symm⟩,
            ⟨hxz1.symm, hne_z⟩, hxz2⟩
        have hch : [w i a, z i a c, x, z i a d].IsChain Q.Adj := by
          simp [hz_adj i a c, hadj1.symm, hadj2]
        obtain ⟨_, cyc, hcyc, hlen⟩ := exists_cycle_of_ring [w i a, z i a c, x, z i a d]
          (by simp) hnd hch (fun _ => by simpa using (hz_adj i a d).symm)
        exact (hforb _ cyc hcyc).2.1 (by simpa using hlen)
      · have hne_w : w i a ≠ w i b := fun h => hab (hw_inj_same i h)
        have hnd : [u i, w i a, z i a c, x, z i b d, w i b].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true, not_or, not_false_eq_true]
          refine ⟨⟨(hw_disj1 i a i).symm, (hz_disj1 i a c i).symm, (hx1 i).symm,
              (hz_disj1 i b d i).symm, (hw_disj1 i b i).symm⟩,
            ⟨(hz_disj2 i a c i a).symm, (hx2 i a).symm, (hz_disj2 i b d i a).symm, hne_w⟩,
            ⟨hxz1.symm, hne_z, hz_disj2 i a c i b⟩,
            ⟨hxz2, hx2 i b⟩,
            hz_disj2 i b d i b⟩
        have hch : [u i, w i a, z i a c, x, z i b d, w i b].IsChain Q.Adj := by
          simp [hw_adj i a, hz_adj i a c, hadj1.symm, hadj2, (hz_adj i b d).symm]
        obtain ⟨_, cyc, hcyc, hlen⟩ :=
          exists_cycle_of_ring [u i, w i a, z i a c, x, z i b d, w i b]
            (by simp) hnd hch (fun _ => by simpa using (hw_adj i b).symm)
        exact (hforb _ cyc hcyc).2.2.1 (by simpa using hlen)
    · have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
      have hne_w : w j b ≠ w i a := fun h => hij (hw_inj j b i a h).1.symm
      have hnd : [u j, w j b, z j b d, x, z i a c, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 j b j).symm, (hz_disj1 j b d j).symm, (hx1 j).symm,
            (hz_disj1 i a c j).symm, (hw_disj1 i a j).symm, hne_u⟩,
          ⟨(hz_disj2 j b d j b).symm, (hx2 j b).symm, (hz_disj2 i a c j b).symm, hne_w,
            hw_disj1 j b i⟩,
          ⟨hxz2.symm, hne_z.symm, hz_disj2 j b d i a, hz_disj1 j b d i⟩,
          ⟨hxz1, hx2 i a, hx1 i⟩,
          ⟨hz_disj2 i a c i a, hz_disj1 i a c i⟩,
          hw_disj1 i a i⟩
      have hch : [u j, w j b, z j b d, x, z i a c, w i a, u i].IsChain Q.Adj := by
        simp [hw_adj j b, hz_adj j b d, hadj2.symm, hadj1, (hz_adj i a c).symm, (hw_adj i a).symm]
      have hdisj : ∀ y ∈ [u j, w j b, z j b d, x, z i a c, w i a, u i], ∀ r : Fin 5, y ≠ v r := by
        intro y hy r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 j b r
        · exact hz_disj0 j b d r
        · exact hx0 r
        · exact hz_disj0 i a c r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij
          [u j, w j b, z j b d, x, z i a c, w i a, u i] (by simp) hnd hch hdisj
          (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  -- Layer 4: each z i a c has a neighbor t i a c outside L0 ∪ L1 ∪ L2 ∪ L3
  let S0 : Finset W := Finset.univ.image v
  let S1 : Finset W := Finset.univ.image u
  let S2 : Finset W := Finset.univ.image (fun p : Fin 5 × Fin 2 => w p.1 p.2)
  let S3 : Finset W := Finset.univ.image (fun p : Fin 5 × Fin 2 × Fin 2 => z p.1 p.2.1 p.2.2)
  have ht_ex : ∀ i a c, ∃ y : W, Q.Adj (z i a c) y ∧
      (∀ r, y ≠ v r) ∧ (∀ r, y ≠ u r) ∧ (∀ j b, y ≠ w j b) ∧ (∀ j b d, y ≠ z j b d) := by
    intro i a c
    have huniq1 : ∀ y ∈ S0 ∪ S1 ∪ S2, Q.Adj (z i a c) y → y = w i a := by
      intro y hy hadj
      simp only [S0, S1, S2, mem_union, mem_image, mem_univ, true_and] at hy
      rcases hy with (⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨⟨j, b⟩, rfl⟩
      · exact (hz_no_v i a c r hadj).elim
      · exact (hz_no_u i a c r hadj).elim
      · obtain ⟨rfl, rfl⟩ := hz_no_other_w i a c j b hadj
        rfl
    have huniq2 : ∀ y1 ∈ S3, ∀ y2 ∈ S3, Q.Adj (z i a c) y1 → Q.Adj (z i a c) y2 → y1 = y2 := by
      intro y1 hy1 y2 hy2 h1 h2
      simp only [S3, mem_image, mem_univ, true_and] at hy1 hy2
      rcases hy1 with ⟨⟨j1, b1, d1⟩, rfl⟩
      rcases hy2 with ⟨⟨j2, b2, d2⟩, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := hz_unique_nbr (z i a c) (hz_disj0 i a c) (hz_disj1 i a c)
        (hz_disj2 i a c) j1 b1 d1 j2 b2 d2 h1 h2
      rfl
    obtain ⟨y, hadj, hy1, hy2⟩ := exists_neighbor_outside_of_unique_and_at_most_one
      (hdeg (z i a c)) (S0 ∪ S1 ∪ S2) S3 huniq1 huniq2
    refine ⟨y, hadj, ?_, ?_, ?_, ?_⟩
    · intro r hEq
      exact hy1 (by simp only [S0, mem_union, mem_image, mem_univ, true_and]; exact Or.inl (Or.inl ⟨r, hEq.symm⟩))
    · intro r hEq
      exact hy1 (by simp only [S1, mem_union, mem_image, mem_univ, true_and]; exact Or.inl (Or.inr ⟨r, hEq.symm⟩))
    · intro j b hEq
      exact hy1 (by simp only [S2, mem_union, mem_image, mem_univ, true_and]; exact Or.inr ⟨(j, b), hEq.symm⟩)
    · intro j b d hEq
      exact hy2 (by simp only [S3, mem_image, mem_univ, true_and]; exact ⟨(j, b, d), hEq.symm⟩)
  let t : Fin 5 → Fin 2 → Fin 2 → W := fun i a c => (ht_ex i a c).choose
  have ht_adj : ∀ i a c, Q.Adj (z i a c) (t i a c) := fun i a c => (ht_ex i a c).choose_spec.1
  have ht_disj0 : ∀ i a c r, t i a c ≠ v r := fun i a c => (ht_ex i a c).choose_spec.2.1
  have ht_disj1 : ∀ i a c r, t i a c ≠ u r := fun i a c => (ht_ex i a c).choose_spec.2.2.1
  have ht_disj2 : ∀ i a c j b, t i a c ≠ w j b := fun i a c => (ht_ex i a c).choose_spec.2.2.2.1
  have ht_disj3 : ∀ i a c j b d, t i a c ≠ z j b d := fun i a c => (ht_ex i a c).choose_spec.2.2.2.2
  have ht_inj : ∀ i a c j b d, t i a c = t j b d → i = j ∧ a = b ∧ c = d := by
    intro i a c j b d hEq
    exact hz_unique_nbr (t i a c) (ht_disj0 i a c) (ht_disj1 i a c) (ht_disj2 i a c)
      i a c j b d (ht_adj i a c).symm (hEq ▸ (ht_adj j b d).symm)
  -- Inject 5 + 5 + 10 + 20 + 20 = 60 vertices into W
  let emb : Fin 5 ⊕ Fin 5 ⊕ (Fin 5 × Fin 2) ⊕ (Fin 5 × Fin 2 × Fin 2) ⊕ (Fin 5 × Fin 2 × Fin 2) → W
    | Sum.inl i => v i
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr (Sum.inl p)) => w p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => z p.1 p.2.1 p.2.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => t p.1 p.2.1 p.2.2
  have hemb : Function.Injective emb := by
    rintro (i | i | ⟨i, a⟩ | ⟨i, a, c⟩ | ⟨i, a, c⟩)
      (j | j | ⟨j, b⟩ | ⟨j, b, d⟩ | ⟨j, b, d⟩) h <;> simp only [emb] at h
    · exact congrArg Sum.inl (hv_inj h)
    · exact (hu_disj0 j i h.symm).elim
    · exact (hw_disj0 j b i h.symm).elim
    · exact (hz_disj0 j b d i h.symm).elim
    · exact (ht_disj0 j b d i h.symm).elim
    · exact (hu_disj0 i j h).elim
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (hu_inj h)
    · exact (hw_disj1 j b i h.symm).elim
    · exact (hz_disj1 j b d i h.symm).elim
    · exact (ht_disj1 j b d i h.symm).elim
    · exact (hw_disj0 i a j h).elim
    · exact (hw_disj1 i a j h).elim
    · obtain ⟨rfl, rfl⟩ := hw_inj i a j b h; rfl
    · exact (hz_disj2 j b d i a h.symm).elim
    · exact (ht_disj2 j b d i a h.symm).elim
    · exact (hz_disj0 i a c j h).elim
    · exact (hz_disj1 i a c j h).elim
    · exact (hz_disj2 i a c j b h).elim
    · obtain ⟨rfl, rfl, rfl⟩ := hz_inj i a c j b d h; rfl
    · exact (ht_disj3 j b d i a c h.symm).elim
    · exact (ht_disj0 i a c j h).elim
    · exact (ht_disj1 i a c j h).elim
    · exact (ht_disj2 i a c j b h).elim
    · exact (ht_disj3 i a c j b d h).elim
    · obtain ⟨rfl, rfl, rfl⟩ := ht_inj i a c j b d h; rfl
  have hcard := Fintype.card_le_of_injective emb hemb
  simp at hcard
  exact hcard

/-! Section 3: Unified C_9 / C_10 cases (at least 54 / 60 vertices) -/

private lemma cubic_ck_order_ge_6k
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    {k : ℕ} [NeZero k] (hk : k = 9 ∨ k = 10)
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧
      c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧
      (k = 10 → c.length ≠ 9))
    (hck : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = k) :
    6 * k ≤ Fintype.card W := by
  classical
  have hk3 : 3 ≤ k := by omega
  obtain ⟨v0, c0, hc0, hc0_len⟩ := hck
  obtain ⟨v, hv_inj, hv_adj⟩ := exists_ring_of_cycle hc0 hc0_len hk3
  -- No chords on C_k (gives length 3..6)
  have hv_no_chord : ∀ i j : Fin k, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → ¬ Q.Adj (v i) (v j) := by
    intro i j hij h1 h2 hadj
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_chord hk3 v hv_inj hv_adj i j hij h1 h2 hadj
    have hsum := fin_sub_add_sub hij
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    have hd1 : (j - i).val ≠ 0 := fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm
    have hd2 : (i - j).val ≠ 0 := fun h => hij (sub_eq_zero.mp (Fin.ext h))
    have hd1' : (j - i).val ≠ 1 := fun h => h1 (by
      have : j - i = 1 := Fin.ext (by rw [fin_val_one_of_gt (by omega)]; exact h)
      rw [← this, add_sub_cancel])
    have hd2' : (i - j).val ≠ 1 := fun h => h2 (by
      have : i - j = 1 := Fin.ext (by rw [fin_val_one_of_gt (by omega)]; exact h)
      rw [← this, add_sub_cancel])
    omega
  -- Layer 1: u i
  have hu_ex : ∀ i : Fin k, ∃ y : W, Q.Adj (v i) y ∧ y ≠ v (i + 1) ∧ y ≠ v (i - 1) ∧
      ∀ z, Q.Adj (v i) z → z = v (i + 1) ∨ z = v (i - 1) ∨ z = y := by
    intro i
    have hne : v (i + 1) ≠ v (i - 1) := fun h => fin_add_one_ne_sub_one hk3 i (hv_inj h)
    have hprev : Q.Adj (v i) (v (i - 1)) := by
      have := hv_adj (i - 1)
      rw [sub_add_cancel] at this
      exact this.symm
    exact exists_third_neighbor (hdeg (v i)) hne (hv_adj i) hprev
  let u : Fin k → W := fun i => (hu_ex i).choose
  have hu_adj : ∀ i : Fin k, Q.Adj (v i) (u i) := fun i => (hu_ex i).choose_spec.1
  have hu_ne_succ : ∀ i : Fin k, u i ≠ v (i + 1) := fun i => (hu_ex i).choose_spec.2.1
  have hu_ne_pred : ∀ i : Fin k, u i ≠ v (i - 1) := fun i => (hu_ex i).choose_spec.2.2.1
  have hu_disj0 : ∀ i r : Fin k, u i ≠ v r := by
    intro i r hir
    have hadj : Q.Adj (v i) (v r) := hir ▸ hu_adj i
    have hne : i ≠ r := fun h => Q.irrefl (h ▸ hadj)
    have h1 : r ≠ i + 1 := fun h => hu_ne_succ i (hir.trans (congrArg v h))
    have h2 : i ≠ r + 1 := fun h => hu_ne_pred i (hir.trans (congrArg v (by
      rw [h, add_sub_cancel_right])))
    exact hv_no_chord i r hne h1 h2 hadj
  have hu_no_other_v : ∀ i j : Fin k, Q.Adj (u i) (v j) → i = j := by
    intro i j hadj
    by_contra hij
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_arc_ext hk3 v hv_inj hv_adj i j hij [u i] (by simp) (by simp) (by simp)
        (fun x hx r => by simp only [List.mem_singleton] at hx; subst hx; exact hu_disj0 i r)
        (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
    have hsum := fin_sub_add_sub hij
    have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    simp only [List.length_singleton] at hl1 hl2
    omega
  have hu_inj : Function.Injective u := fun i j hij => hu_no_other_v i j (hij ▸ (hu_adj j).symm)
  have hu_indep : ∀ i j : Fin k, ¬ Q.Adj (u i) (u j) := by
    intro i j hadj
    have hij : i ≠ j := fun h => Q.irrefl (h ▸ hadj)
    have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
    have hnd : [u j, u i].Nodup := by simp [hne_u]
    have hch : [u j, u i].IsChain Q.Adj := by simp [hadj.symm]
    have hdisj : ∀ x ∈ [u j, u i], ∀ r : Fin k, x ≠ v r := by
      intro x hx r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hu_disj0 j r
      · exact hu_disj0 i r
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_arc_ext hk3 v hv_inj hv_adj i j hij [u j, u i] (by simp) hnd hch hdisj
        (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
    have hsum := fin_sub_add_sub hij
    have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    simp only [List.length_cons, List.length_nil] at hl1 hl2
    omega
  -- Layer 2: w i a
  have hw_ex : ∀ i : Fin k, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ a : Fin 2, Q.Adj (u i) (f a) ∧ f a ≠ v i) ∧
      ∀ y, Q.Adj (u i) y → y = v i ∨ ∃ a : Fin 2, y = f a :=
    fun i => exists_two_other_neighbors (hdeg (u i)) (hu_adj i).symm
  let w : Fin k → Fin 2 → W := fun i => (hw_ex i).choose
  have hw_inj_same : ∀ i : Fin k, Function.Injective (w i) := fun i => (hw_ex i).choose_spec.1
  have hw_adj : ∀ i a, Q.Adj (u i) (w i a) := fun i a => ((hw_ex i).choose_spec.2.1 a).1
  have hw_ne_v : ∀ i a, w i a ≠ v i := fun i a => ((hw_ex i).choose_spec.2.1 a).2
  have hw_cover : ∀ i y, Q.Adj (u i) y → y = v i ∨ ∃ a : Fin 2, y = w i a :=
    fun i => (hw_ex i).choose_spec.2.2
  have hw_disj0 : ∀ i a r, w i a ≠ v r := by
    intro i a r hEq
    have hri := hu_no_other_v i r (hEq ▸ hw_adj i a)
    exact hw_ne_v i a (hEq.trans (congrArg v hri.symm))
  have hw_disj1 : ∀ i a r, w i a ≠ u r := fun i a r hEq => hu_indep i r (hEq ▸ hw_adj i a)
  have hw_inj : ∀ i a j b, w i a = w j b → i = j ∧ a = b := by
    intro i a j b hEq
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, hw_inj_same i hEq⟩
    · have hnd : [u j, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 i a j).symm, fun h => hij (hu_inj h).symm⟩, hw_disj1 i a i⟩
      have hch : [u j, w i a, u i].IsChain Q.Adj := by
        simp [hEq ▸ hw_adj j b, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [u j, w i a, u i], ∀ r : Fin k, x ≠ v r := by
        intro x hx r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext hk3 v hv_inj hv_adj i j hij [u j, w i a, u i] (by simp) hnd hch
          hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      rcases hk with rfl | rfl
      · omega
      · have h9a := hf1.2.2.2.2.2.2.2.2 rfl
        have h9b := hf2.2.2.2.2.2.2.2.2 rfl
        omega
  have hw_no_v : ∀ i a r, ¬ Q.Adj (w i a) (v r) := by
    intro i a r hadj
    by_cases hir : i = r
    · subst hir
      have hnd : [v i, u i, w i a].Nodup := by
        simp [Ne.symm (hu_disj0 i i), Ne.symm (hw_disj0 i a i), Ne.symm (hw_disj1 i a i)]
      have hch : [v i, u i, w i a].IsChain Q.Adj := by simp [hu_adj i, hw_adj i a]
      obtain ⟨_, c, hc, hlen⟩ := exists_cycle_of_ring [v i, u i, w i a] (by simp) hnd hch
        (fun _ => by simpa using hadj)
      exact (hforb _ c hc).1 (by simpa using hlen)
    · have hnd : [w i a, u i].Nodup := by simp [hw_disj1 i a i]
      have hch : [w i a, u i].IsChain Q.Adj := by simp [(hw_adj i a).symm]
      have hdisj : ∀ x ∈ [w i a, u i], ∀ s : Fin k, x ≠ v s := by
        intro x hx s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hw_disj0 i a s
        · exact hu_disj0 i s
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext hk3 v hv_inj hv_adj i r hir [w i a, u i] (by simp) hnd hch hdisj
          (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hir
      have hd1 : 1 ≤ (r - i).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - r).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hw_no_other_u : ∀ i a r, Q.Adj (w i a) (u r) → r = i := by
    intro i a r hadj
    rcases hw_cover r (w i a) hadj.symm with hvEq | ⟨b, hwEq⟩
    · exact (hw_disj0 i a r hvEq).elim
    · exact (hw_inj i a r b hwEq).1.symm
  -- Key unified lemma: any x outside L0 ∪ L1 has at most one neighbor in L2!
  have hw_unique_nbr : ∀ (x : W), (∀ r, x ≠ v r) → (∀ r, x ≠ u r) →
      ∀ i a j b, Q.Adj x (w i a) → Q.Adj x (w j b) → i = j ∧ a = b := by
    intro x hx0 hx1 i a j b hadj1 hadj2
    by_contra hne
    have hxw1 : x ≠ w i a := fun h => Q.irrefl (h ▸ hadj1)
    have hxw2 : x ≠ w j b := fun h => Q.irrefl (h ▸ hadj2)
    have hne_w : w i a ≠ w j b := fun h => hne (hw_inj i a j b h)
    by_cases hij : i = j
    · subst hij
      have hnd : [u i, w i a, x, w i b].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 i a i).symm, (hx1 i).symm, (hw_disj1 i b i).symm⟩,
          ⟨hxw1.symm, hne_w⟩, hxw2⟩
      have hch : [u i, w i a, x, w i b].IsChain Q.Adj := by
        simp [hw_adj i a, hadj1.symm, hadj2]
      obtain ⟨_, cyc, hcyc, hlen⟩ := exists_cycle_of_ring [u i, w i a, x, w i b]
        (by simp) hnd hch (fun _ => by simpa using (hw_adj i b).symm)
      exact (hforb _ cyc hcyc).2.1 (by simpa using hlen)
    · have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
      have hnd : [u j, w j b, x, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 j b j).symm, (hx1 j).symm, (hw_disj1 i a j).symm, hne_u⟩,
          ⟨hxw2.symm, hne_w.symm, hw_disj1 j b i⟩,
          ⟨hxw1, hx1 i⟩, hw_disj1 i a i⟩
      have hch : [u j, w j b, x, w i a, u i].IsChain Q.Adj := by
        simp [hw_adj j b, hadj2.symm, hadj1, (hw_adj i a).symm]
      have hdisj : ∀ y ∈ [u j, w j b, x, w i a, u i], ∀ r : Fin k, y ≠ v r := by
        intro y hy r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 j b r
        · exact hx0 r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext hk3 v hv_inj hv_adj i j hij [u j, w j b, x, w i a, u i]
          (by simp) hnd hch hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      rcases hk with rfl | rfl
      · omega
      · have h9a := hf1.2.2.2.2.2.2.2.2 rfl
        have h9b := hf2.2.2.2.2.2.2.2.2 rfl
        omega
  -- Layer 3: each w i a has a neighbor z i a outside L0 ∪ L1 ∪ L2
  let S0 : Finset W := Finset.univ.image v
  let S1 : Finset W := Finset.univ.image u
  let S2 : Finset W := Finset.univ.image (fun p : Fin k × Fin 2 => w p.1 p.2)
  have hz_ex : ∀ i a, ∃ y : W, Q.Adj (w i a) y ∧
      (∀ r, y ≠ v r) ∧ (∀ r, y ≠ u r) ∧ (∀ j b, y ≠ w j b) := by
    intro i a
    have huniq1 : ∀ y ∈ S0 ∪ S1, Q.Adj (w i a) y → y = u i := by
      intro y hy hadj
      simp only [S0, S1, mem_union, mem_image, mem_univ, true_and] at hy
      rcases hy with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact (hw_no_v i a r hadj).elim
      · rw [hw_no_other_u i a r hadj]
    have huniq2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, Q.Adj (w i a) y1 → Q.Adj (w i a) y2 → y1 = y2 := by
      intro y1 hy1 y2 hy2 h1 h2
      simp only [S2, mem_image, mem_univ, true_and] at hy1 hy2
      rcases hy1 with ⟨⟨j1, b1⟩, rfl⟩
      rcases hy2 with ⟨⟨j2, b2⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := hw_unique_nbr (w i a) (hw_disj0 i a) (hw_disj1 i a) j1 b1 j2 b2 h1 h2
      rfl
    obtain ⟨y, hadj, hy1, hy2⟩ := exists_neighbor_outside_of_unique_and_at_most_one
      (hdeg (w i a)) (S0 ∪ S1) S2 huniq1 huniq2
    refine ⟨y, hadj, ?_, ?_, ?_⟩
    · intro r hEq
      exact hy1 (by simp only [S0, mem_union, mem_image, mem_univ, true_and]; exact Or.inl ⟨r, hEq.symm⟩)
    · intro r hEq
      exact hy1 (by simp only [S1, mem_union, mem_image, mem_univ, true_and]; exact Or.inr ⟨r, hEq.symm⟩)
    · intro j b hEq
      exact hy2 (by simp only [S2, mem_image, mem_univ, true_and]; exact ⟨(j, b), hEq.symm⟩)
  let z : Fin k → Fin 2 → W := fun i a => (hz_ex i a).choose
  have hz_adj : ∀ i a, Q.Adj (w i a) (z i a) := fun i a => (hz_ex i a).choose_spec.1
  have hz_disj0 : ∀ i a r, z i a ≠ v r := fun i a => (hz_ex i a).choose_spec.2.1
  have hz_disj1 : ∀ i a r, z i a ≠ u r := fun i a => (hz_ex i a).choose_spec.2.2.1
  have hz_disj2 : ∀ i a j b, z i a ≠ w j b := fun i a => (hz_ex i a).choose_spec.2.2.2
  have hz_inj : ∀ i a j b, z i a = z j b → i = j ∧ a = b := fun i a j b hEq =>
    hw_unique_nbr (z i a) (hz_disj0 i a) (hz_disj1 i a) i a j b
      (hz_adj i a).symm (hEq ▸ (hz_adj j b).symm)
  -- Inject k + k + 2k + 2k = 6k vertices into W
  let emb : Fin k ⊕ Fin k ⊕ (Fin k × Fin 2) ⊕ (Fin k × Fin 2) → W
    | Sum.inl i => v i
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr (Sum.inl p)) => w p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr p)) => z p.1 p.2
  have hemb : Function.Injective emb := by
    rintro (i | i | ⟨i, a⟩ | ⟨i, a⟩) (j | j | ⟨j, b⟩ | ⟨j, b⟩) h <;> simp only [emb] at h
    · exact congrArg Sum.inl (hv_inj h)
    · exact (hu_disj0 j i h.symm).elim
    · exact (hw_disj0 j b i h.symm).elim
    · exact (hz_disj0 j b i h.symm).elim
    · exact (hu_disj0 i j h).elim
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (hu_inj h)
    · exact (hw_disj1 j b i h.symm).elim
    · exact (hz_disj1 j b i h.symm).elim
    · exact (hw_disj0 i a j h).elim
    · exact (hw_disj1 i a j h).elim
    · obtain ⟨rfl, rfl⟩ := hw_inj i a j b h; rfl
    · exact (hz_disj2 j b i a h.symm).elim
    · exact (hz_disj0 i a j h).elim
    · exact (hz_disj1 i a j h).elim
    · exact (hz_disj2 i a j b h).elim
    · obtain ⟨rfl, rfl⟩ := hz_inj i a j b h; rfl
  have hcard := Fintype.card_le_of_injective emb hemb
  simp at hcard
  omega

theorem cubic_c9_order_ge_54
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧
      c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12)
    (hc9 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 9) :
    54 ≤ Fintype.card W :=
  cubic_ck_order_ge_6k (k := 9) (Or.inl rfl) hdeg
    (fun v c hc => by
      have h := hforb v c hc
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, fun h910 => by omega⟩)
    hc9

theorem cubic_c10_order_ge_60
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧
      c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 9 ∧ c.length ≠ 11 ∧ c.length ≠ 12)
    (hc10 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 10) :
    60 ≤ Fintype.card W :=
  cubic_ck_order_ge_6k (k := 10) (Or.inr rfl) hdeg
    (fun v c hc => by
      have h := hforb v c hc
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, fun _ => h.2.2.2.2.2.2.1⟩)
    hc10

/-! Section 4: Moore depth-5 bound (girth at least 11 implies at least 94 vertices) -/

private lemma no_backtrack_nodup_6 {V : Type*} {G : SimpleGraph V}
    (noShort : ∀ l : List V, 3 ≤ l.length → l.length ≤ 10 → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False) :
    ∀ (l : List V), l.length ≤ 6 → l.IsChain G.Adj →
      (∀ (a b c : V) (pre suf : List V), l = pre ++ a :: b :: c :: suf → a ≠ c) →
      l.Nodup
  | [] => fun _ _ _ => List.nodup_nil
  | x :: xs => fun hlen hch hnb => by
      have hxs_ch : xs.IsChain G.Adj := List.IsChain.tail hch
      have hxs_nb : ∀ (a b c : V) (pre suf : List V), xs = pre ++ a :: b :: c :: suf → a ≠ c :=
        fun a b c pre suf heq => hnb a b c (x :: pre) suf (by simp [heq])
      have hxs_nd : xs.Nodup :=
        no_backtrack_nodup_6 noShort xs (by simp at hlen; omega) hxs_ch hxs_nb
      rw [List.nodup_cons]
      refine ⟨?_, hxs_nd⟩
      intro hx
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hx
      cases pre with
      | nil =>
        simp only [List.nil_append] at hch
        exact G.irrefl (List.isChain_cons_cons.mp hch).1
      | cons y rest =>
        cases rest with
        | nil =>
          exact hnb x y x [] suf rfl rfl
        | cons z rest' =>
          let cyc := x :: y :: z :: rest'
          have hcyc_len1 : 3 ≤ cyc.length := by simp [cyc]
          have hcyc_len2 : cyc.length ≤ 10 := by simp [cyc] at *; omega
          have hcyc_nd : cyc.Nodup := by
            have hsub : (y :: z :: rest' ++ [x]).Nodup := by
              have hpre : (y :: z :: rest' ++ x :: suf).Nodup := by simpa using hxs_nd
              exact hpre.sublist (by simp)
            have hxn : x ∉ y :: z :: rest' := by
              rw [List.nodup_append] at hsub
              intro hm
              exact hsub.2.2 x hm x (by simp) rfl
            have hynd : (y :: z :: rest').Nodup := by
              have hpre : (y :: z :: rest' ++ x :: suf).Nodup := by simpa using hxs_nd
              exact hpre.sublist (List.sublist_append_left ..)
            exact List.nodup_cons.mpr ⟨hxn, hynd⟩
          have hcyc_ch : cyc.IsChain G.Adj := by
            have : (cyc ++ x :: suf).IsChain G.Adj := by simpa [cyc] using hch
            exact List.IsChain.left_of_append this
          have hcyc_close : ∀ h : cyc ≠ [], G.Adj (cyc.getLast h) (cyc.head h) := by
            intro _
            have h1 : (cyc ++ x :: suf).IsChain G.Adj := by simpa [cyc] using hch
            exact List.IsChain.rel_getLast_head_of_append h1 (by simp [cyc]) (by simp)
          exact noShort cyc hcyc_len1 hcyc_len2 hcyc_nd hcyc_ch hcyc_close

private lemma first_hit {V : Type*} [DecidableEq V] :
    ∀ (l t : List V), (∃ x ∈ l, x ∈ t) →
      ∃ (pre : List V) (w : V) (suf : List V),
        l = pre ++ w :: suf ∧ w ∈ t ∧ ∀ u ∈ pre, u ∉ t
  | [], _, ⟨_, hm, _⟩ => by cases hm
  | a :: as, t, hex => by
      by_cases ha : a ∈ t
      · exact ⟨[], a, as, rfl, ha, by simp⟩
      · have hex' : ∃ x ∈ as, x ∈ t := by
          rcases hex with ⟨x, hx, hxt⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact (ha hxt).elim
          · exact ⟨x, hmem, hxt⟩
        obtain ⟨pre, w, suf, heq, hwt, hdisj⟩ := first_hit as t hex'
        refine ⟨a :: pre, w, suf, by simp [heq], hwt, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hm
        · exact ha
        · exact hdisj u hm

private lemma two_paths_contradiction_6 {V : Type*} {G : SimpleGraph V}
    (noShort : ∀ l : List V, 3 ≤ l.length → l.length ≤ 10 → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False) :
    ∀ (n : ℕ) (p q : List V), p.length + q.length ≤ n →
      (hp : p ≠ []) → (hq : q ≠ []) →
      p.length ≤ 6 → q.length ≤ 6 →
      p.Nodup → q.Nodup →
      p.IsChain G.Adj → q.IsChain G.Adj →
      p.head hp = q.head hq →
      p.getLast hp = q.getLast hq →
      p ≠ q → False
  | 0, p, _, hsum, hp, _, _, _, _, _, _, _, _, _, _ => by
      have : 0 < p.length := List.length_pos_iff.mpr hp
      omega
  | n + 1, p, q, hsum, hp, hq, hpl, hql, hpnd, hqnd, hpch, hqch, hhd, hlt, hne => by
      classical
      cases p with
      | nil => exact (hp rfl).elim
      | cons a ps =>
        cases q with
        | nil => exact (hq rfl).elim
        | cons a' qs =>
          simp only [List.head_cons] at hhd
          subst hhd
          cases ps with
          | nil =>
            cases qs with
            | nil => exact hne rfl
            | cons y qss =>
              simp only [List.getLast_singleton] at hlt
              have hm : (a :: y :: qss).getLast (by simp) ∈ y :: qss := by
                rw [List.getLast_cons (by simp)]
                exact List.getLast_mem _
              rw [← hlt] at hm
              exact (List.nodup_cons.mp hqnd).1 hm
          | cons x pss =>
            cases qs with
            | nil =>
              simp only [List.getLast_singleton] at hlt
              have hm : (a :: x :: pss).getLast (by simp) ∈ x :: pss := by
                rw [List.getLast_cons (by simp)]
                exact List.getLast_mem _
              rw [hlt] at hm
              exact (List.nodup_cons.mp hpnd).1 hm
            | cons y qss =>
              by_cases hxy : x = y
              · subst hxy
                have hne' : x :: pss ≠ x :: qss := fun h => hne (by rw [h])
                have hlt' : (x :: pss).getLast (by simp) = (x :: qss).getLast (by simp) := by
                  simpa [List.getLast_cons] using hlt
                exact two_paths_contradiction_6 noShort n (x :: pss) (x :: qss)
                  (by simp at hsum ⊢; omega) (by simp) (by simp)
                  (by simp at hpl ⊢; omega) (by simp at hql ⊢; omega)
                  (List.nodup_cons.mp hpnd).2 (List.nodup_cons.mp hqnd).2
                  (List.IsChain.tail hpch) (List.IsChain.tail hqch)
                  rfl hlt' hne'
              · have hex : ∃ w ∈ x :: pss, w ∈ y :: qss := by
                  refine ⟨(x :: pss).getLast (by simp), List.getLast_mem _, ?_⟩
                  have : (x :: pss).getLast (by simp) = (y :: qss).getLast (by simp) := by
                    simpa [List.getLast_cons] using hlt
                  rw [this]
                  exact List.getLast_mem _
                obtain ⟨pre1, w, suf1, hp_eq, hw_in, hdisj⟩ := first_hit (x :: pss) (y :: qss) hex
                obtain ⟨pre2, suf2, hq_eq⟩ := List.append_of_mem hw_in
                let seg1 := a :: pre1
                let seg2 := pre2 ++ [w]
                let cyc := seg1 ++ seg2.reverse
                have hseg1_sub : seg1 <+: a :: x :: pss := ⟨w :: suf1, by simp [seg1, hp_eq]⟩
                have hseg2_sub : seg2 <+: y :: qss := ⟨suf2, by simp [seg2, hq_eq]⟩
                have ha_not_q : a ∉ y :: qss := (List.nodup_cons.mp hqnd).1
                have ha_not_seg2 : a ∉ seg2 := fun hm => ha_not_q (hseg2_sub.subset hm)
                have hseg1_nd : seg1.Nodup := hpnd.sublist hseg1_sub.sublist
                have hseg2_nd : seg2.Nodup := (List.nodup_cons.mp hqnd).2.sublist hseg2_sub.sublist
                have hcyc_nd : cyc.Nodup := by
                  rw [List.nodup_append]
                  refine ⟨hseg1_nd, List.nodup_reverse.mpr hseg2_nd, ?_⟩
                  intro u hu v hv heq
                  subst heq
                  rw [List.mem_reverse] at hv
                  rcases List.mem_cons.mp hu with rfl | hupre
                  · exact ha_not_seg2 hv
                  · exact hdisj u hupre (hseg2_sub.subset hv)
                have hseg1_len : seg1.length ≤ 5 := by
                  have h1 : (a :: (pre1 ++ w :: suf1)).length = (a :: x :: pss).length :=
                    congrArg List.length (congrArg (a :: ·) hp_eq.symm)
                  simp [seg1] at h1 hpl ⊢; omega
                have hseg2_len : seg2.length ≤ 5 := by
                  have h2 : (pre2 ++ w :: suf2).length = (y :: qss).length := by rw [← hq_eq]
                  simp [seg2] at h2 hql ⊢; omega
                have hcyc_len_hi : cyc.length ≤ 10 := by simp [cyc]; omega
                have hcyc_len_lo : 3 ≤ cyc.length := by
                  have h1 : 1 ≤ seg1.length := by simp [seg1]
                  have h2 : 1 ≤ seg2.length := by simp [seg2]
                  by_contra hlt3
                  have hs1 : seg1.length = 1 := by simp [cyc] at hlt3; omega
                  have hs2 : seg2.length = 1 := by simp [cyc] at hlt3; omega
                  have hpre1_nil : pre1 = [] := by simp [seg1] at hs1; exact hs1
                  have hpre2_nil : pre2 = [] := by simp [seg2] at hs2; exact hs2
                  subst hpre1_nil; subst hpre2_nil
                  simp only [List.nil_append] at hp_eq hq_eq
                  have hx : x = w := (List.cons.inj hp_eq).1
                  have hy : y = w := (List.cons.inj hq_eq).1
                  exact hxy (hx.trans hy.symm)
                have hseg1_ch : seg1.IsChain G.Adj := by
                  obtain ⟨t, ht⟩ := hseg1_sub
                  exact List.IsChain.left_of_append (ht ▸ hpch)
                have hseg2_ch : seg2.IsChain G.Adj := by
                  obtain ⟨t, ht⟩ := hseg2_sub
                  exact List.IsChain.left_of_append (ht ▸ (List.IsChain.tail hqch))
                have hseg2_rev_ch : seg2.reverse.IsChain G.Adj := by
                  rw [List.isChain_reverse]
                  exact hseg2_ch.imp (fun _ _ h => h.symm)
                have hlink : G.Adj (seg1.getLast (by simp [seg1]))
                    (seg2.reverse.head (by simp [seg2])) := by
                  have hseg2_hd : seg2.reverse.head (by simp [seg2]) = w := by simp [seg2]
                  rw [hseg2_hd]
                  have h1 : (seg1 ++ w :: suf1).IsChain G.Adj := by simpa [seg1, hp_eq] using hpch
                  exact List.IsChain.rel_getLast_head_of_append h1 (by simp [seg1]) (by simp)
                have hcyc_ch : cyc.IsChain G.Adj := by
                  exact List.IsChain.append hseg1_ch hseg2_rev_ch (fun u hu v hv => by
                    have hu' : u = seg1.getLast (by simp [seg1]) := by
                      rw [List.getLast?_eq_some_getLast (by simp [seg1])] at hu
                      exact Option.some.inj hu.symm
                    have hv' : v = seg2.reverse.head (by simp [seg2]) := by
                      rw [List.head?_eq_some_head (by simp [seg2])] at hv
                      exact Option.some.inj hv.symm
                    rw [hu', hv']; exact hlink)
                have hcyc_close : ∀ h : cyc ≠ [], G.Adj (cyc.getLast h) (cyc.head h) := by
                  intro h
                  have hcy_hd : cyc.head h = a := by simp [cyc, seg1]
                  have hcy_lt : cyc.getLast h = y := by
                    rw [List.getLast_append_of_ne_nil _ (by simp [seg2]), List.getLast_reverse]
                    cases pre2 with
                    | nil => simp only [List.nil_append] at hq_eq; simp [seg2, (List.cons.inj hq_eq).1]
                    | cons z zs => simp only [List.cons_append] at hq_eq; simp [seg2, (List.cons.inj hq_eq).1]
                  rw [hcy_hd, hcy_lt]
                  exact (List.isChain_cons_cons.mp hqch).1.symm
                exact noShort cyc hcyc_len_lo hcyc_len_hi hcyc_nd hcyc_ch hcyc_close

private lemma exists_nbPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v0 : V) (cub : ∀ v, G.degree v = 3) :
    ∀ d : ℕ, ∃ S : Finset (List V),
      (∀ l ∈ S,
        l.length = d + 1 ∧ l.IsChain G.Adj ∧
        (∀ h : l ≠ [], l.getLast h = v0) ∧
        (∀ (a b c : V) (pre suf : List V), l = pre ++ a :: b :: c :: suf → a ≠ c)) ∧
      S.card = if d = 0 then 1 else 3 * 2 ^ (d - 1)
  | 0 => by
      refine ⟨{[v0]}, fun l hl => ?_, by simp⟩
      rw [mem_singleton] at hl; subst hl
      refine ⟨rfl, by simp, fun _ => rfl, ?_⟩
      intro a b c pre suf heq
      have := congrArg List.length heq; simp at this; omega
  | 1 => by
      refine ⟨(G.neighborFinset v0).image (fun a => [a, v0]), fun l hl => ?_, ?_⟩
      · rw [mem_image] at hl
        obtain ⟨a, ha, rfl⟩ := hl
        have hadj : G.Adj a v0 := ((G.mem_neighborFinset v0 a).mp ha).symm
        refine ⟨rfl, by simp [hadj], fun _ => rfl, ?_⟩
        intro x y z pre suf heq
        have := congrArg List.length heq; simp at this; omega
      · rw [card_image_of_injective]
        · rw [G.card_neighborFinset_eq_degree, cub v0]; rfl
        · intro a b h; exact (List.cons.inj h).1
  | n + 2 => by
      obtain ⟨prevS, hspec, hcard⟩ := exists_nbPaths G v0 cub (n + 1)
      let step : List V → Finset (List V) := fun l =>
        match l with
        | u :: prev :: rest => ((G.neighborFinset u).erase prev).image (fun x => x :: u :: prev :: rest)
        | _ => ∅
      have hdisj : (prevS : Set (List V)).PairwiseDisjoint step := by
        intro l1 _ l2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        cases l1 with
        | nil => simp [step] at hw1
        | cons u1 r1 =>
          cases r1 with
          | nil => simp [step] at hw1
          | cons p1 t1 =>
            cases l2 with
            | nil => simp [step] at hw2
            | cons u2 r2 =>
              cases r2 with
              | nil => simp [step] at hw2
              | cons p2 t2 =>
                rcases mem_image.mp hw1 with ⟨x1, _, rfl⟩
                rcases mem_image.mp hw2 with ⟨x2, _, heq⟩
                exact hne (List.cons.inj heq).2.symm
      refine ⟨prevS.biUnion step, fun l hl => ?_, ?_⟩
      · rw [mem_biUnion] at hl
        obtain ⟨base, hbase, hl'⟩ := hl
        obtain ⟨blen, bch, blast, bnb⟩ := hspec base hbase
        cases base with
        | nil => simp [step] at hl'
        | cons u rest =>
          cases rest with
          | nil => simp [step] at hl'
          | cons prev tail =>
            rcases mem_image.mp hl' with ⟨x, hx, rfl⟩
            obtain ⟨hxne, hxadj⟩ := mem_erase.mp hx
            have hux : G.Adj x u := ((G.mem_neighborFinset u x).mp hxadj).symm
            refine ⟨by simp [blen], List.isChain_cons_cons.mpr ⟨hux, bch⟩, ?_, ?_⟩
            · intro _; rw [List.getLast_cons (by simp)]; exact blast (by simp)
            · intro a b c pre suf heq
              cases pre with
              | nil =>
                simp only [List.nil_append] at heq
                rcases List.cons.inj heq with ⟨rfl, h2⟩
                rcases List.cons.inj h2 with ⟨rfl, h3⟩
                rcases List.cons.inj h3 with ⟨rfl, _⟩
                exact hxne
              | cons hd pre' =>
                exact bnb a b c pre' suf (List.cons.inj heq).2
      · rw [card_biUnion hdisj]
        have heach : ∀ base ∈ prevS, (step base).card = 2 := by
          intro base hbase
          obtain ⟨blen, bch, _, _⟩ := hspec base hbase
          cases base with
          | nil => simp at blen
          | cons u rest =>
            cases rest with
            | nil => simp at blen
            | cons prev tail =>
              simp only [step]
              rw [card_image_of_injective _ (fun x y h => (List.cons.inj h).1)]
              have hp : prev ∈ G.neighborFinset u :=
                (G.mem_neighborFinset u prev).mpr (List.isChain_cons_cons.mp bch).1
              rw [card_erase_of_mem hp, G.card_neighborFinset_eq_degree, cub u]
        rw [sum_congr rfl heach, sum_const, smul_eq_mul, hcard]
        have hne1 : n + 1 ≠ 0 := by omega
        have hne2 : n + 2 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte, show n + 1 - 1 = n by omega,
          show n + 2 - 1 = n + 1 by omega, pow_succ]
        ring

theorem cubic_girth11_order_ge_94
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    [Nonempty W]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hgirth : ∀ (v : W) (c : Q.Walk v v), c.IsCycle → 11 ≤ c.length) :
    94 ≤ Fintype.card W := by
  classical
  have noShort : ∀ l : List W, 3 ≤ l.length → l.length ≤ 10 → l.Nodup → l.IsChain Q.Adj →
      (∀ h : l ≠ [], Q.Adj (l.getLast h) (l.head h)) → False := by
    intro l hlo hhi hnd hch hcl
    obtain ⟨v, c, hc, hlen⟩ := exists_cycle_of_ring l hlo hnd hch hcl
    have := hgirth v c hc
    omega
  obtain ⟨v0⟩ := ‹Nonempty W›
  let nbS : ℕ → Finset (List W) := fun d => (exists_nbPaths Q v0 hdeg d).choose
  have hnbSpec : ∀ d, (∀ l ∈ nbS d,
        l.length = d + 1 ∧ l.IsChain Q.Adj ∧
        (∀ h : l ≠ [], l.getLast h = v0) ∧
        (∀ (a b c : W) (pre suf : List W), l = pre ++ a :: b :: c :: suf → a ≠ c)) ∧
      (nbS d).card = if d = 0 then 1 else 3 * 2 ^ (d - 1) :=
    fun d => (exists_nbPaths Q v0 hdeg d).choose_spec
  let S := (Finset.range 6).biUnion nbS
  have hdisj : ((Finset.range 6) : Set ℕ).PairwiseDisjoint nbS := by
    intro i _ j _ hneij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    have h1 := ((hnbSpec i).1 l hl1).1
    have h2 := ((hnbSpec j).1 l hl2).1
    omega
  have hScard : S.card = 94 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ d ∈ Finset.range 6, (nbS d).card =
        ∑ d ∈ Finset.range 6, (if d = 0 then 1 else 3 * 2 ^ (d - 1)) :=
      sum_congr rfl fun d _ => (hnbSpec d).2
    rw [hsum]
    decide
  have hinj : Set.InjOn (fun l : List W => l.headD v0) (S : Set (List W)) := by
    intro p hp q hq heq
    by_contra hne_pq
    obtain ⟨dp, hdp, hp'⟩ := mem_biUnion.mp hp
    obtain ⟨dq, hdq, hq'⟩ := mem_biUnion.mp hq
    obtain ⟨plen, pch, plast, pnb⟩ := (hnbSpec dp).1 p hp'
    obtain ⟨qlen, qch, qlast, qnb⟩ := (hnbSpec dq).1 q hq'
    have hdp6 : dp < 6 := mem_range.mp hdp
    have hdq6 : dq < 6 := mem_range.mp hdq
    have hp_ne : p ≠ [] := List.length_pos_iff.mp (by omega)
    have hq_ne : q ≠ [] := List.length_pos_iff.mp (by omega)
    have hpnd : p.Nodup := no_backtrack_nodup_6 noShort p (by omega) pch pnb
    have hqnd : q.Nodup := no_backtrack_nodup_6 noShort q (by omega) qch qnb
    have hpr_ch : p.reverse.IsChain Q.Adj := List.isChain_reverse.mpr (pch.imp fun _ _ h => h.symm)
    have hqr_ch : q.reverse.IsChain Q.Adj := List.isChain_reverse.mpr (qch.imp fun _ _ h => h.symm)
    have hpr_hd : p.reverse.head (by simp [hp_ne]) = v0 := by rw [List.head_reverse]; exact plast hp_ne
    have hqr_hd : q.reverse.head (by simp [hq_ne]) = v0 := by rw [List.head_reverse]; exact qlast hq_ne
    have hpr_lt : p.reverse.getLast (by simp [hp_ne]) = p.headD v0 := by
      rw [List.getLast_reverse]
      cases p with | nil => exact (hp_ne rfl).elim | cons a as => rfl
    have hqr_lt : q.reverse.getLast (by simp [hq_ne]) = q.headD v0 := by
      rw [List.getLast_reverse]
      cases q with | nil => exact (hq_ne rfl).elim | cons a as => rfl
    exact two_paths_contradiction_6 noShort 12 p.reverse q.reverse
      (by simp [plen, qlen]; omega) (by simp [hp_ne]) (by simp [hq_ne])
      (by simp [plen]; omega) (by simp [qlen]; omega)
      (List.nodup_reverse.mpr hpnd) (List.nodup_reverse.mpr hqnd)
      hpr_ch hqr_ch (hpr_hd.trans hqr_hd.symm) (hpr_lt.trans (heq.trans hqr_lt.symm))
      (fun h => hne_pq (List.reverse_injective h))
  have hle := Finset.card_le_univ (S.image (fun l => l.headD v0))
  rw [Finset.card_image_of_injOn hinj, hScard] at hle
  exact hle

theorem cubic_girth14_order_ge_60
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    [Nonempty W]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hgirth : ∀ (v : W) (c : Q.Walk v v), c.IsCycle → 14 ≤ c.length) :
    60 ≤ Fintype.card W := by
  have h94 := cubic_girth11_order_ge_94 hdeg (fun v c hc => by have := hgirth v c hc; omega)
  omega

/-! Section 5: Main unconditional lower bound -/

theorem cubic_order_ge_54_of_avoid_34678_11_12
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    [Nonempty W]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
      c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12) :
    54 ≤ Fintype.card W := by
  by_cases h5 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 5
  · have h60 := cubic_c5_order_ge_60 hdeg hforb h5
    omega
  · push Not at h5
    by_cases h9 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 9
    · exact cubic_c9_order_ge_54 hdeg
        (fun v c hc => by
          have h := hforb v c hc
          exact ⟨h.1, h.2.1, h5 v c hc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
            h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
        h9
    · push Not at h9
      by_cases h10 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 10
      · have h60 := cubic_c10_order_ge_60 hdeg
          (fun v c hc => by
            have h := hforb v c hc
            exact ⟨h.1, h.2.1, h5 v c hc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
              h9 v c hc, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
          h10
        omega
      · push Not at h10
        have h94 := cubic_girth11_order_ge_94 hdeg (fun v c hc => by
          have h3 := isCycle_three_le_length hc
          have h := hforb v c hc
          have hc5 := h5 v c hc
          have hc9 := h9 v c hc
          have hc10 := h10 v c hc
          omega)
        omega

theorem cubic_order_ge_54_of_avoid_34678_11_12_13
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    [Nonempty W]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
      c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13) :
    54 ≤ Fintype.card W :=
  cubic_order_ge_54_of_avoid_34678_11_12 hdeg (fun v c hc => by
    have h := hforb v c hc
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)

end W3ClawFreeCubic162

namespace W3CubicGirth17

open scoped Classical

private lemma mem_support_append_or {W : Type} {Q : SimpleGraph W} :
    ∀ {u v w : W} (p : Q.Walk u v) (q : Q.Walk v w) {z : W},
      z ∈ (p.append q).support → z ∈ p.support ∨ z ∈ q.support
  | _, _, _, .nil, _, _, hz => Or.inr hz
  | _, _, _, .cons _ r, q, _, hz => by
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
    rcases hz with rfl | hz'
    · exact Or.inl (Or.inl rfl)
    · rcases mem_support_append_or r q hz' with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

private lemma exists_walk_to_getVert {W : Type} {Q : SimpleGraph W} :
    ∀ {u v : W} (p : Q.Walk u v) (i : ℕ), i ≤ p.length →
      ∃ q : Q.Walk u (p.getVert i), q.length = i
  | _, _, .nil, 0, _ => ⟨.nil, rfl⟩
  | _, _, .cons _ _, 0, _ => ⟨.nil, rfl⟩
  | _, _, .cons h r, i + 1, hi => by
    obtain ⟨q, hq⟩ := exists_walk_to_getVert r i (by simp at hi; omega)
    exact ⟨.cons h q, by simp [hq]⟩

private lemma cycle_of_path_and_edge {W : Type} {Q : SimpleGraph W}
    {x y : W} (hxy : Q.Adj x y) (q : Q.Walk y x) (hq : q.IsPath) (hlen : 2 ≤ q.length) :
    ∃ c : Q.Walk x x, c.IsCycle ∧ c.length = q.length + 1 := by
  let c : Q.Walk x x := .cons hxy q
  have hcyc : c.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hq, ?_⟩
    intro hmem
    have hx_last : q.getVert q.length = x := q.getVert_length
    have hy_zero : q.getVert 0 = y := q.getVert_zero
    have hmem_idx : ∃ i : ℕ, i < q.length ∧ s(q.getVert i, q.getVert (i + 1)) = s(x, y) := by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      rw [SimpleGraph.Walk.length_edges] at hi
      refine ⟨i, hi, ?_⟩
      rwa [SimpleGraph.Walk.getElem_edges] at heq
    obtain ⟨i, hi, heq⟩ := hmem_idx
    have hnd := hq.support_nodup
    have hget : ∀ t (ht : t ≤ q.length), q.support[t]'(by simp; omega) = q.getVert t :=
      fun t ht => (SimpleGraph.Walk.getVert_eq_support_getElem q ht).symm
    have hinj : ∀ a b, a ≤ q.length → b ≤ q.length → q.getVert a = q.getVert b → a = b := by
      intro a b ha hb hab
      rw [← hget a ha, ← hget b hb] at hab
      exact (List.Nodup.getElem_inj_iff hnd).mp hab
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi1 : i = q.length := hinj i q.length (by omega) le_rfl (h1.trans hx_last.symm)
      omega
    · have hi0 : i = 0 := hinj i 0 (by omega) (Nat.zero_le _) (h1.trans hy_zero.symm)
      have hi1 : i + 1 = q.length := hinj (i + 1) q.length (by omega) le_rfl (h2.trans hx_last.symm)
      omega
  exact ⟨c, hcyc, rfl⟩

/-- Any cubic graph of girth ≥ 17 has at least 766 vertices (exact Moore bound `1 + 3 * (2^8 - 1)`). -/
theorem cubic_girth17_order_ge_766 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hne : Nonempty W)
    (hcub : ∀ v : W, Q.degree v = 3)
    (hgirth : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → 17 ≤ c.length) :
    766 ≤ Fintype.card W := by
  obtain ⟨v0⟩ := hne
  let B : ℕ → Finset W := fun k =>
    Finset.univ.filter (fun w : W => ∃ p : Q.Walk v0 w, p.length ≤ k)
  let S : ℕ → Finset W := fun k => B (k + 1) \ B k
  have hB0 : (B 0).card = 1 := by
    have heq : B 0 = {v0} := by
      ext w; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨p, hp⟩; cases p with | nil => rfl | cons _ _ => simp at hp
      · rintro rfl; exact ⟨.nil, le_rfl⟩
    rw [heq, Finset.card_singleton]
  have hBmono : ∀ k, B k ⊆ B (k + 1) := fun k w hw => by
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩
  have hS0 : (S 0).card = 3 := by
    have heq : S 0 = Q.neighborFinset v0 := by
      ext w; simp only [S, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨p, hp⟩, hno⟩
        cases p with
        | nil => exact (hno ⟨.nil, le_rfl⟩).elim
        | @cons _ y _ hvy q =>
          cases q with
          | nil => exact hvy
          | cons _ _ => simp at hp
      · intro hvw
        refine ⟨⟨.cons hvw .nil, by simp⟩, ?_⟩
        rintro ⟨p, hp⟩
        cases p with
        | nil => exact Q.loopless.irrefl _ hvw
        | cons _ _ => simp at hp
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hcub v0]
  have hwalk_supp_B : ∀ {k : ℕ} {w : W} (p : Q.Walk v0 w), p.length ≤ k →
      ∀ z ∈ p.support, z ∈ B k := by
    intro k w p hp z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.takeUntil z hz,
      le_trans (p.length_takeUntil_le_length hz) hp⟩
  -- 1. For k ≤ 6, no two vertices in S k are adjacent!
  have hS_indep : ∀ k : ℕ, k ≤ 6 → ∀ x ∈ S k, ∀ y ∈ S k, ¬ Q.Adj x y := by
    intro k hk x hx y hy hxy
    obtain ⟨hx1, hxk⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy1, hyk⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨px, hpx⟩ := (Finset.mem_filter.mp hx1).2
    obtain ⟨py, hpy⟩ := (Finset.mem_filter.mp hy1).2
    let w0 : Q.Walk y x := py.reverse.append px
    let q : Q.Walk y x := w0.bypass
    have hq_path : q.IsPath := w0.bypass_isPath
    have hq_len_le : q.length ≤ 2 * k + 2 := by
      have h1 : q.length ≤ w0.length := SimpleGraph.Walk.length_bypass_le_length w0
      have h2 : w0.length = py.length + px.length := by
        simp [w0, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      omega
    have hedge_Bk : ∀ {u : W} (p : Q.Walk v0 u), p.length ≤ k + 1 →
        ∀ e ∈ p.edges, ∃ a ∈ e, a ∈ B k := by
      intro u p hp e he
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp he
      rw [SimpleGraph.Walk.length_edges] at hi
      rw [SimpleGraph.Walk.getElem_edges] at heq
      obtain ⟨qi, hqi⟩ := exists_walk_to_getVert p i (by omega)
      refine ⟨p.getVert i, heq ▸ Sym2.mem_mk_left _ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, qi, by omega⟩⟩
    have hq_len_ge2 : 2 ≤ q.length := by
      have hne1 : q.length ≠ 1 := by
        intro h1
        have he_mem : s(y, x) ∈ q.edges := by
          cases hq_eq : q with
          | nil => rw [hq_eq] at h1; simp at h1
          | @cons _ z _ hyz r =>
            cases r with
            | nil => simp
            | cons _ _ => rw [hq_eq] at h1; simp at h1
        have he_w0 : s(y, x) ∈ w0.edges := SimpleGraph.Walk.edges_toPath_subset_edges w0 he_mem
        rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.mem_append,
          List.mem_reverse] at he_w0
        have hexB : ∃ a ∈ s(y, x), a ∈ B k := by
          rcases he_w0 with h | h
          · exact hedge_Bk py hpy _ h
          · exact hedge_Bk px hpx _ h
        obtain ⟨a, hae, haB⟩ := hexB
        rw [Sym2.mem_iff] at hae
        rcases hae with rfl | rfl
        · exact hyk haB
        · exact hxk haB
      have hne0 : q.length ≠ 0 := by
        intro h0; exact hxy.ne (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
      omega
    obtain ⟨c, hc, hclen⟩ := cycle_of_path_and_edge hxy q hq_path hq_len_ge2
    have := hgirth x c hc
    omega
  -- 2. For k ≤ 7, any z ∉ B k has at most one neighbor in B k!
  have hunique_in_Bk : ∀ k : ℕ, k ≤ 7 → ∀ z : W, z ∉ B k →
      ∀ x1 ∈ B k, ∀ x2 ∈ B k, Q.Adj x1 z → Q.Adj x2 z → x1 = x2 := by
    intro k hk z hzk x1 hx1 x2 hx2 h1z h2z
    by_contra h12
    obtain ⟨p1, hp1⟩ := (Finset.mem_filter.mp hx1).2
    obtain ⟨p2, hp2⟩ := (Finset.mem_filter.mp hx2).2
    let w0 : Q.Walk x1 x2 := p1.reverse.append p2
    let q : Q.Walk x1 x2 := w0.bypass
    have hq_path : q.IsPath := w0.bypass_isPath
    have hq_len_le : q.length ≤ 2 * k := by
      have h1 : q.length ≤ w0.length := SimpleGraph.Walk.length_bypass_le_length w0
      have h2 : w0.length = p1.length + p2.length := by
        simp [w0, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      omega
    have hz_not_q : z ∉ q.support := by
      intro hz
      have hzw : z ∈ w0.support := SimpleGraph.Walk.support_toPath_subset_support w0 hz
      have hsub := mem_support_append_or p1.reverse p2 hzw
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hsub
      rcases hsub with h | h
      · exact hzk (hwalk_supp_B p1 hp1 z h)
      · exact hzk (hwalk_supp_B p2 hp2 z h)
    let q' : Q.Walk x1 z := q.concat h2z
    have hq'_path : q'.IsPath := SimpleGraph.Walk.IsPath.concat hq_path hz_not_q h2z
    have hq_pos : 1 ≤ q.length := by
      by_contra h0
      exact h12 (SimpleGraph.Walk.eq_of_length_eq_zero (p := q) (by omega))
    have hq'_len : 2 ≤ q'.length := by rw [SimpleGraph.Walk.length_concat]; omega
    obtain ⟨c, hc, hclen⟩ := cycle_of_path_and_edge h1z.symm q' hq'_path hq'_len
    have := hgirth z c hc
    rw [SimpleGraph.Walk.length_concat] at hclen
    omega
  -- 3. Therefore |S (k + 1)| = 2 * |S k| for all k ≤ 6!
  have hS_double : ∀ k : ℕ, k ≤ 6 → (S (k + 1)).card = 2 * (S k).card := by
    intro k hk
    have hchild_card : ∀ x ∈ S k, (Q.neighborFinset x \ B (k + 1)).card = 2 := by
      intro x hx
      obtain ⟨hx1, hxk⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hx1).2
      have hplen : p.length = k + 1 := by
        by_contra hne; exact hxk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)
      have hex_par : ∃ y ∈ B k, Q.Adj y x := by
        cases hr : p.reverse with
        | nil =>
          have : p.reverse.length = 0 := by rw [hr]; rfl
          rw [SimpleGraph.Walk.length_reverse] at this; omega
        | @cons _ y _ hxy r =>
          have hrl : r.length = k := by
            have : p.reverse.length = r.length + 1 := by rw [hr]; rfl
            rw [SimpleGraph.Walk.length_reverse] at this; omega
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.reverse,
            by rw [SimpleGraph.Walk.length_reverse]; omega⟩, hxy.symm⟩
      obtain ⟨y, hyk, hyx⟩ := hex_par
      have heq : Q.neighborFinset x \ B (k + 1) = Q.neighborFinset x \ {y} := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
        refine ⟨fun ⟨hxw, hwn⟩ => ⟨hxw, fun h => hwn (h ▸ hBmono k hyk)⟩, fun ⟨hxw, hwy⟩ => ⟨hxw, fun hw1 => ?_⟩⟩
        by_cases hwk : w ∈ B k
        · exact hwy (hunique_in_Bk k (by omega) x hxk w hwk y hyk hxw.symm hyx)
        · exact hS_indep k hk x hx w (Finset.mem_sdiff.mpr ⟨hw1, hwk⟩) hxw
      have hym : y ∈ Q.neighborFinset x := (Q.mem_neighborFinset x y).mpr hyx.symm
      rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hym),
        SimpleGraph.card_neighborFinset_eq_degree, hcub x, Finset.card_singleton]
    have hdisj : Set.PairwiseDisjoint (S k : Set W) (fun x => Q.neighborFinset x \ B (k + 1)) := by
      intro x1 hx1 x2 hx2 h12
      exact Finset.disjoint_left.mpr (fun z hz1 hz2 => by
        obtain ⟨h1z, hzn⟩ := Finset.mem_sdiff.mp hz1
        obtain ⟨h2z, _⟩ := Finset.mem_sdiff.mp hz2
        exact h12 (hunique_in_Bk (k + 1) (by omega) z hzn x1 (Finset.mem_sdiff.mp hx1).1
          x2 (Finset.mem_sdiff.mp hx2).1 ((Q.mem_neighborFinset x1 z).mp h1z)
          ((Q.mem_neighborFinset x2 z).mp h2z)))
    have hbiU : S (k + 1) = (S k).biUnion (fun x => Q.neighborFinset x \ B (k + 1)) := by
      ext z; simp only [S, Finset.mem_biUnion, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz2, hz1⟩
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hz2).2
        have hplen : p.length = k + 2 := by
          by_contra hne; exact hz1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)
        cases hr : p.reverse with
        | nil =>
          have : p.reverse.length = 0 := by rw [hr]; rfl
          rw [SimpleGraph.Walk.length_reverse] at this; omega
        | @cons _ x _ hzx r =>
          have hrl : r.length = k + 1 := by
            have : p.reverse.length = r.length + 1 := by rw [hr]; rfl
            rw [SimpleGraph.Walk.length_reverse] at this; omega
          have hx1 : x ∈ B (k + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩
          have hxk : x ∉ B k := fun hx0 => by
            obtain ⟨px, hpx⟩ := (Finset.mem_filter.mp hx0).2
            exact hz1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, px.concat hzx.symm,
              by rw [SimpleGraph.Walk.length_concat]; omega⟩)
          exact ⟨x, ⟨hx1, hxk⟩, hzx.symm, hz1⟩
      · rintro ⟨x, ⟨hx1, _⟩, hxz, hz1⟩
        obtain ⟨px, hpx⟩ := (Finset.mem_filter.mp hx1).2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, px.concat hxz,
          by rw [SimpleGraph.Walk.length_concat]; omega⟩, hz1⟩
    rw [hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl hchild_card,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hB_add : ∀ k, (B (k + 1)).card = (B k).card + (S k).card := fun k => by
    have := Finset.card_sdiff_add_card_eq_card (hBmono k); dsimp only [S]; omega
  have hS1 : (S 1).card = 6 := by have h : (S 1).card = 2 * (S 0).card := hS_double 0 (by omega); omega
  have hS2 : (S 2).card = 12 := by have h : (S 2).card = 2 * (S 1).card := hS_double 1 (by omega); omega
  have hS3 : (S 3).card = 24 := by have h : (S 3).card = 2 * (S 2).card := hS_double 2 (by omega); omega
  have hS4 : (S 4).card = 48 := by have h : (S 4).card = 2 * (S 3).card := hS_double 3 (by omega); omega
  have hS5 : (S 5).card = 96 := by have h : (S 5).card = 2 * (S 4).card := hS_double 4 (by omega); omega
  have hS6 : (S 6).card = 192 := by have h : (S 6).card = 2 * (S 5).card := hS_double 5 (by omega); omega
  have hS7 : (S 7).card = 384 := by have h : (S 7).card = 2 * (S 6).card := hS_double 6 (by omega); omega
  have hB1 : (B 1).card = 4 := by have h : (B 1).card = (B 0).card + (S 0).card := hB_add 0; omega
  have hB2 : (B 2).card = 10 := by have h : (B 2).card = (B 1).card + (S 1).card := hB_add 1; omega
  have hB3 : (B 3).card = 22 := by have h : (B 3).card = (B 2).card + (S 2).card := hB_add 2; omega
  have hB4 : (B 4).card = 46 := by have h : (B 4).card = (B 3).card + (S 3).card := hB_add 3; omega
  have hB5 : (B 5).card = 94 := by have h : (B 5).card = (B 4).card + (S 4).card := hB_add 4; omega
  have hB6 : (B 6).card = 190 := by have h : (B 6).card = (B 5).card + (S 5).card := hB_add 5; omega
  have hB7 : (B 7).card = 382 := by have h : (B 7).card = (B 6).card + (S 6).card := hB_add 6; omega
  have hB8 : (B 8).card = 766 := by have h : (B 8).card = (B 7).card + (S 7).card := hB_add 7; omega
  have hle : (B 8).card ≤ Fintype.card W := Finset.card_le_univ (B 8)
  omega

end W3CubicGirth17
private lemma cycle_three_le_len {W : Type} {Q : SimpleGraph W}
    {v : W} {c : Q.Walk v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons h1 p1 =>
    cases p1 with
    | nil => exact (Q.irrefl h1).elim
    | cons h2 p2 =>
      cases p2 with
      | nil =>
        have hnd := hc.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_singleton] at hnd
        exact (hnd.1 Sym2.eq_swap).elim
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons]
        omega

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    180 ≤ Fintype.card V →
    (∀ v : V, ∃ u : V, ∀ p : G.Walk v u, 10 ≤ p.length) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      (∀ B : W, Q.degree B = 3) ∧
      60 ≤ Fintype.card W ∧
      Even (Fintype.card W) ∧
      Fintype.card V = 3 * Fintype.card W ∧
      (∃ (w : W) (c : Q.Walk w w), c.IsCycle ∧ c.length = 5) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
        c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13 ∧
        c.length ≠ 14 ∧ c.length ≠ 15 ∧ c.length ≠ 16) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        ∃ R : ℕ, c.length ≤ R ∧
          R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
          ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    162 ≤ Fintype.card V →
    (∀ v : V, ∃ u : V, ∀ p : G.Walk v u, 10 ≤ p.length) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      (∀ B : W, Q.degree B = 3) ∧
      54 ≤ Fintype.card W ∧
      Even (Fintype.card W) ∧
      Fintype.card V = 3 * Fintype.card W ∧
      (∃ (w : W) (c : Q.Walk w w), c.IsCycle ∧ c.length = 9) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        9 ≤ c.length ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13 ∧
        c.length ≠ 14 ∧ c.length ≠ 15 ∧ c.length ≠ 16) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        ∃ R : ℕ, c.length ≤ R ∧
          R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
          ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    180 ≤ Fintype.card V →
    (∀ v : V, ∃ u : V, ∀ p : G.Walk v u, 10 ≤ p.length) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      (∀ B : W, Q.degree B = 3) ∧
      60 ≤ Fintype.card W ∧
      Even (Fintype.card W) ∧
      Fintype.card V = 3 * Fintype.card W ∧
      (∃ (w : W) (c : Q.Walk w w), c.IsCycle ∧ c.length = 10) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        10 ≤ c.length ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13 ∧
        c.length ≠ 14 ∧ c.length ≠ 15 ∧ c.length ≠ 16) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        ∃ R : ℕ, c.length ≤ R ∧
          R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
          ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    2298 ≤ Fintype.card V →
    (∀ v : V, ∃ u : V, ∀ p : G.Walk v u, 10 ≤ p.length) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      (∀ B : W, Q.degree B = 3) ∧
      766 ≤ Fintype.card W ∧
      Even (Fintype.card W) ∧
      Fintype.card V = 3 * Fintype.card W ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle → 17 ≤ c.length) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        ∃ R : ℕ, c.length ≤ R ∧
          R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
          ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hcub hblock hcf hnocyc hV162 hdiam10 hquot
  obtain ⟨W, _, Q, _, hQ3, hW54, hWeven, hV3W, hQforb, hlift⟩ := hquot
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hmin : 3 ≤ G.minDegree :=
    G.le_minDegree_of_forall_le_degree 3 (fun v => by rw [hcub v])
  have hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 :=
    fun v c hc => (hnocyc v c hc).1
  have hno8 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 8 :=
    fun v c hc => (hnocyc v c hc).2.1
  have hno5 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 5 :=
    W3ClawFreeNoC5.clawfree_no_c5 G hmin hcf hno4 hno8
  have hnocyc5 : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16 :=
    fun v c hc => ⟨(hnocyc v c hc).1, hno5 v c hc, (hnocyc v c hc).2.1, (hnocyc v c hc).2.2⟩
  have hQforb7 : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
      c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12 := by
    intro v c hc
    have h := hQforb v c hc
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  by_cases h5 : ∃ (w : W) (c : Q.Walk w w), c.IsCycle ∧ c.length = 5
  · have hW60 : 60 ≤ Fintype.card W :=
      W3ClawFreeCubic162.cubic_c5_order_ge_60 hQ3 hQforb7 h5
    have hV180 : 180 ≤ Fintype.card V := by omega
    exact hH1 V G hcub hblock hcf hnocyc5 hV180 hdiam10
      ⟨W, inferInstance, Q, inferInstance, hQ3, hW60, hWeven, hV3W, h5, hQforb, hlift⟩
  · push Not at h5
    by_cases h9 : ∃ (w : W) (c : Q.Walk w w), c.IsCycle ∧ c.length = 9
    · have hg9 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
          9 ≤ c.length ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13 ∧
          c.length ≠ 14 ∧ c.length ≠ 15 ∧ c.length ≠ 16 := by
        intro w c hc
        have h3 := cycle_three_le_len hc
        have hf := hQforb w c hc
        have hc5 := h5 w c hc
        refine ⟨by omega, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2⟩
      exact hH2 V G hcub hblock hcf hnocyc5 hV162 hdiam10
        ⟨W, inferInstance, Q, inferInstance, hQ3, hW54, hWeven, hV3W, h9, hg9, hlift⟩
    · push Not at h9
      by_cases h10 : ∃ (w : W) (c : Q.Walk w w), c.IsCycle ∧ c.length = 10
      · have hW60 : 60 ≤ Fintype.card W :=
          W3ClawFreeCubic162.cubic_c10_order_ge_60 hQ3 (fun v c hc => by
            have h := hQforb7 v c hc
            exact ⟨h.1, h.2.1, h5 v c hc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
              h9 v c hc, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩) h10
        have hV180 : 180 ≤ Fintype.card V := by omega
        have hg10 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
            10 ≤ c.length ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13 ∧
            c.length ≠ 14 ∧ c.length ≠ 15 ∧ c.length ≠ 16 := by
          intro w c hc
          have h3 := cycle_three_le_len hc
          have hf := hQforb w c hc
          have hc5 := h5 w c hc
          have hc9 := h9 w c hc
          refine ⟨by omega, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
            hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2⟩
        exact hH3 V G hcub hblock hcf hnocyc5 hV180 hdiam10
          ⟨W, inferInstance, Q, inferInstance, hQ3, hW60, hWeven, hV3W, h10, hg10, hlift⟩
      · push Not at h10
        have hg17 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → 17 ≤ c.length := by
          intro w c hc
          have h3 := cycle_three_le_len hc
          have hf := hQforb w c hc
          have hc5 := h5 w c hc
          have hc9 := h9 w c hc
          have hc10 := h10 w c hc
          omega
        have hW766 : 766 ≤ Fintype.card W :=
          W3CubicGirth17.cubic_girth17_order_ge_766 Q inferInstance hQ3 hg17
        have hV2298 : 2298 ≤ Fintype.card V := by omega
        exact hH4 V G hcub hblock hcf hnocyc5 hV2298 hdiam10
          ⟨W, inferInstance, Q, inferInstance, hQ3, hW766, hWeven, hV3W, hg17, hlift⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1_H1_R1
