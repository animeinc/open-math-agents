import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3_H2_R1
import Mathlib

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1


namespace W3ClawFreeOrder30

open scoped Classical

private lemma bip33_has_c6_bool
    (e00 e01 e02 e10 e11 e12 e20 e21 e22 : Bool)
    (hr0 : 2 ≤ (if e00 then 1 else 0) + (if e01 then 1 else 0) + (if e02 then 1 else 0))
    (hr1 : 2 ≤ (if e10 then 1 else 0) + (if e11 then 1 else 0) + (if e12 then 1 else 0))
    (hr2 : 2 ≤ (if e20 then 1 else 0) + (if e21 then 1 else 0) + (if e22 then 1 else 0))
    (hc0 : 2 ≤ (if e00 then 1 else 0) + (if e10 then 1 else 0) + (if e20 then 1 else 0))
    (hc1 : 2 ≤ (if e01 then 1 else 0) + (if e11 then 1 else 0) + (if e21 then 1 else 0))
    (hc2 : 2 ≤ (if e02 then 1 else 0) + (if e12 then 1 else 0) + (if e22 then 1 else 0)) :
    (e00 && e10 && e11 && e21 && e22 && e02) ∨
    (e00 && e10 && e12 && e22 && e21 && e01) ∨
    (e01 && e11 && e10 && e20 && e22 && e02) ∨
    (e01 && e11 && e12 && e22 && e20 && e00) ∨
    (e02 && e12 && e10 && e20 && e21 && e01) ∨
    (e02 && e12 && e11 && e21 && e20 && e00) := by
  revert hr0 hr1 hr2 hc0 hc1 hc2
  cases e00 <;> cases e01 <;> cases e02 <;>
    cases e10 <;> cases e11 <;> cases e12 <;>
    cases e20 <;> cases e21 <;> cases e22 <;> decide

private lemma deg_sum_c6_ge_23 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hc6 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val))
    {a0 a1 a2 a3 a4 a5 : W}
    (hnd : [a0, a1, a2, a3, a4, a5].Nodup)
    (h01 : Q.Adj a0 a1) (h12 : Q.Adj a1 a2) (h23 : Q.Adj a2 a3)
    (h34 : Q.Adj a3 a4) (h45 : Q.Adj a4 a5) (h50 : Q.Adj a5 a0) :
    23 ≤ Q.degree a0 + Q.degree a1 + Q.degree a2 + Q.degree a3 + Q.degree a4 + Q.degree a5 := by
  let c : Q.Walk a0 a0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil)))))
  have hpairs :
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a0 ≠ a5 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a5 ∧
      a2 ≠ a3 ∧ a2 ≠ a4 ∧ a2 ≠ a5 ∧
      a3 ≠ a4 ∧ a3 ≠ a5 ∧ a4 ≠ a5 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  have hcyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, Sym2.eq_iff]
      tauto
    · simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true]
      tauto
  have hlen : c.length = 6 := rfl
  have h23 := hc6 a0 c hcyc hlen
  have hsum : ∑ i : Fin c.length, Q.degree (c.getVert i.val) =
      Q.degree a0 + Q.degree a1 + Q.degree a2 + Q.degree a3 + Q.degree a4 + Q.degree a5 := by
    change ∑ i : Fin 6, Q.degree (c.getVert i.val) = _
    rw [Fin.sum_univ_six]
    rfl
  omega

private lemma deg_sum_c7_ge_24 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hc7 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 7 →
      24 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val))
    {a0 a1 a2 a3 a4 a5 a6 : W}
    (hnd : [a0, a1, a2, a3, a4, a5, a6].Nodup)
    (h01 : Q.Adj a0 a1) (h12 : Q.Adj a1 a2) (h23 : Q.Adj a2 a3)
    (h34 : Q.Adj a3 a4) (h45 : Q.Adj a4 a5) (h56 : Q.Adj a5 a6) (h60 : Q.Adj a6 a0) :
    24 ≤ Q.degree a0 + Q.degree a1 + Q.degree a2 + Q.degree a3 +
      Q.degree a4 + Q.degree a5 + Q.degree a6 := by
  let c : Q.Walk a0 a0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h60 .nil))))))
  have hpairs :
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a0 ≠ a5 ∧ a0 ≠ a6 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a5 ∧ a1 ≠ a6 ∧
      a2 ≠ a3 ∧ a2 ≠ a4 ∧ a2 ≠ a5 ∧ a2 ≠ a6 ∧
      a3 ≠ a4 ∧ a3 ≠ a5 ∧ a3 ≠ a6 ∧
      a4 ≠ a5 ∧ a4 ≠ a6 ∧ a5 ≠ a6 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  have hcyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, Sym2.eq_iff]
      tauto
    · simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true]
      tauto
  have hlen : c.length = 7 := rfl
  have h24 := hc7 a0 c hcyc hlen
  have hsum : ∑ i : Fin c.length, Q.degree (c.getVert i.val) =
      Q.degree a0 + Q.degree a1 + Q.degree a2 + Q.degree a3 +
        Q.degree a4 + Q.degree a5 + Q.degree a6 := by
    change ∑ i : Fin 7, Q.degree (c.getVert i.val) = _
    rw [Fin.sum_univ_seven]
    rfl
  omega

private lemma bip33_has_c6 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hc6 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val))
    {a0 a1 a2 b0 b1 b2 : W}
    (hnd : [a0, a1, a2, b0, b1, b2].Nodup)
    (hsum_lt : Q.degree a0 + Q.degree a1 + Q.degree a2 +
      Q.degree b0 + Q.degree b1 + Q.degree b2 < 23)
    (ha0 : 2 ≤ (({b0, b1, b2} : Finset W).filter (Q.Adj a0)).card)
    (ha1 : 2 ≤ (({b0, b1, b2} : Finset W).filter (Q.Adj a1)).card)
    (ha2 : 2 ≤ (({b0, b1, b2} : Finset W).filter (Q.Adj a2)).card)
    (hb0 : 2 ≤ (({a0, a1, a2} : Finset W).filter (Q.Adj b0)).card)
    (hb1 : 2 ≤ (({a0, a1, a2} : Finset W).filter (Q.Adj b1)).card)
    (hb2 : 2 ≤ (({a0, a1, a2} : Finset W).filter (Q.Adj b2)).card) : False := by
  have hp :
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ b0 ∧ a0 ≠ b1 ∧ a0 ≠ b2 ∧
      a1 ≠ a2 ∧ a1 ≠ b0 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧
      a2 ≠ b0 ∧ a2 ≠ b1 ∧ a2 ≠ b2 ∧
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  have hcard3 : ∀ (x y z : W) (p : W → Prop) [DecidablePred p], x ≠ y → x ≠ z → y ≠ z →
      (({x, y, z} : Finset W).filter p).card =
        (if decide (p x) then 1 else 0) + (if decide (p y) then 1 else 0) +
        (if decide (p z) then 1 else 0) := by
    intro x y z p _ hxy hxz hyz
    have h1 : x ∉ ({y, z} : Finset W) := by simp [hxy, hxz]
    have h2 : y ∉ ({z} : Finset W) := by simp [hyz]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp_all
  have hr0 : 2 ≤ (if decide (Q.Adj a0 b0) then 1 else 0) +
      (if decide (Q.Adj a0 b1) then 1 else 0) + (if decide (Q.Adj a0 b2) then 1 else 0) := by
    have h := hcard3 b0 b1 b2 (Q.Adj a0) hp.2.2.2.2.2.2.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    omega
  have hr1 : 2 ≤ (if decide (Q.Adj a1 b0) then 1 else 0) +
      (if decide (Q.Adj a1 b1) then 1 else 0) + (if decide (Q.Adj a1 b2) then 1 else 0) := by
    have h := hcard3 b0 b1 b2 (Q.Adj a1) hp.2.2.2.2.2.2.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    omega
  have hr2 : 2 ≤ (if decide (Q.Adj a2 b0) then 1 else 0) +
      (if decide (Q.Adj a2 b1) then 1 else 0) + (if decide (Q.Adj a2 b2) then 1 else 0) := by
    have h := hcard3 b0 b1 b2 (Q.Adj a2) hp.2.2.2.2.2.2.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    omega
  have hsym : ∀ x y : W, decide (Q.Adj y x) = decide (Q.Adj x y) := by
    intro x y; simp [SimpleGraph.adj_comm]
  have hc0 : 2 ≤ (if decide (Q.Adj a0 b0) then 1 else 0) +
      (if decide (Q.Adj a1 b0) then 1 else 0) + (if decide (Q.Adj a2 b0) then 1 else 0) := by
    have h := hcard3 a0 a1 a2 (Q.Adj b0) hp.1 hp.2.1 hp.2.2.2.2.2.1
    rw [hsym a0 b0, hsym a1 b0, hsym a2 b0] at h
    omega
  have hc1 : 2 ≤ (if decide (Q.Adj a0 b1) then 1 else 0) +
      (if decide (Q.Adj a1 b1) then 1 else 0) + (if decide (Q.Adj a2 b1) then 1 else 0) := by
    have h := hcard3 a0 a1 a2 (Q.Adj b1) hp.1 hp.2.1 hp.2.2.2.2.2.1
    rw [hsym a0 b1, hsym a1 b1, hsym a2 b1] at h
    omega
  have hc2 : 2 ≤ (if decide (Q.Adj a0 b2) then 1 else 0) +
      (if decide (Q.Adj a1 b2) then 1 else 0) + (if decide (Q.Adj a2 b2) then 1 else 0) := by
    have h := hcard3 a0 a1 a2 (Q.Adj b2) hp.1 hp.2.1 hp.2.2.2.2.2.1
    rw [hsym a0 b2, hsym a1 b2, hsym a2 b2] at h
    omega
  have hres := bip33_has_c6_bool
    (decide (Q.Adj a0 b0)) (decide (Q.Adj a0 b1)) (decide (Q.Adj a0 b2))
    (decide (Q.Adj a1 b0)) (decide (Q.Adj a1 b1)) (decide (Q.Adj a1 b2))
    (decide (Q.Adj a2 b0)) (decide (Q.Adj a2 b1)) (decide (Q.Adj a2 b2))
    hr0 hr1 hr2 hc0 hc1 hc2
  have huse : ∀ {x0 x1 x2 : W},
      a0 ≠ x0 → a0 ≠ x1 → a0 ≠ x2 →
      a1 ≠ x0 → a1 ≠ x1 → a1 ≠ x2 →
      a2 ≠ x0 → a2 ≠ x1 → a2 ≠ x2 →
      x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
      Q.degree x0 + Q.degree x1 + Q.degree x2 = Q.degree b0 + Q.degree b1 + Q.degree b2 →
      Q.Adj a0 x0 → Q.Adj a1 x0 → Q.Adj a1 x1 → Q.Adj a2 x1 → Q.Adj a2 x2 → Q.Adj a0 x2 →
      False := by
    intro x0 x1 x2 h00 h01 h02 h10 h11 h12 h20 h21 h22 hx01 hx02 hx12 hdeq h1 h2 h3 h4 h5 h6
    have hnd' : [a0, x0, a1, x1, a2, x2].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨h00, hp.1, h01, hp.2.1, h02⟩, ⟨h10.symm, hx01, h20.symm, hx02⟩,
        ⟨h11, hp.2.2.2.2.2.1, h12⟩, ⟨h21.symm, hx12⟩, h22⟩
    have h23 := deg_sum_c6_ge_23 Q hc6 hnd' h1 h2.symm h3 h4.symm h5 h6.symm
    omega
  obtain ⟨ha01, ha02, ha0b0, ha0b1, ha0b2, ha12, ha1b0, ha1b1, ha1b2,
    ha2b0, ha2b1, ha2b2, hb01, hb02, hb12⟩ := hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
  rcases hres with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ |
    ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ |
    ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ |
    ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ |
    ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ |
    ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · exact huse ha0b0 ha0b1 ha0b2 ha1b0 ha1b1 ha1b2 ha2b0 ha2b1 ha2b2 hb01 hb02 hb12 (by omega) h1 h2 h3 h4 h5 h6
  · exact huse ha0b0 ha0b2 ha0b1 ha1b0 ha1b2 ha1b1 ha2b0 ha2b2 ha2b1 hb02 hb01 hb12.symm (by omega) h1 h2 h3 h4 h5 h6
  · exact huse ha0b1 ha0b0 ha0b2 ha1b1 ha1b0 ha1b2 ha2b1 ha2b0 ha2b2 hb01.symm hb12 hb02 (by omega) h1 h2 h3 h4 h5 h6
  · exact huse ha0b1 ha0b2 ha0b0 ha1b1 ha1b2 ha1b0 ha2b1 ha2b2 ha2b0 hb12 hb01.symm hb02.symm (by omega) h1 h2 h3 h4 h5 h6
  · exact huse ha0b2 ha0b0 ha0b1 ha1b2 ha1b0 ha1b1 ha2b2 ha2b0 ha2b1 hb02.symm hb12.symm hb01 (by omega) h1 h2 h3 h4 h5 h6
  · exact huse ha0b2 ha0b1 ha0b0 ha1b2 ha1b1 ha1b0 ha2b2 ha2b1 ha2b0 hb12.symm hb02.symm hb01.symm (by omega) h1 h2 h3 h4 h5 h6

private lemma sum_deg_sub_3 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hmin : 3 ≤ Q.minDegree) :
    ∑ B : W, (Q.degree B - 3) + 3 * Fintype.card W = 2 * Q.edgeFinset.card := by
  have hge3 : ∀ B : W, 3 ≤ Q.degree B := fun B => le_trans hmin (Q.minDegree_le_degree B)
  have h1 : ∑ B : W, (Q.degree B - 3) + ∑ _B : W, 3 = ∑ B : W, Q.degree B := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun B _ => Nat.sub_add_cancel (hge3 B))
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    Q.sum_degrees_eq_twice_card_edges] at h1
  exact h1

private lemma card_eq_two_elems {W : Type} {S : Finset W} (hS : S.card = 2) :
    ∃ a b : W, a ≠ b ∧ S = {a, b} := by
  rw [Finset.card_eq_two] at hS
  exact hS

private lemma card_eq_three_elems {W : Type} {S : Finset W} (hS : S.card = 3) :
    ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} := by
  rw [Finset.card_eq_three] at hS
  exact hS

private lemma card_eq_four_elems {W : Type} {S : Finset W} (hS : S.card = 4) :
    ∃ a b c d : W, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ S = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h3 : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hS]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := card_eq_three_elems h3
  have hab : a ≠ b := fun h => (Finset.notMem_erase a S) (heq ▸ by simp [h])
  have hac : a ≠ c := fun h => (Finset.notMem_erase a S) (heq ▸ by simp [h])
  have had : a ≠ d := fun h => (Finset.notMem_erase a S) (heq ▸ by simp [h])
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  rw [← Finset.insert_erase ha, heq]

/-- Eliminate V = 27 (W = 7, E = 12). -/
private lemma no_W7_E12 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hmin : 3 ≤ Q.minDegree)
    (hW : Fintype.card W = 7)
    (hE : Q.edgeFinset.card = 12)
    (htri : ∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
      12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃)
    (hc4 : ∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
      Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
      13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄)
    (hc6 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val)) : False := by
  have hge3 : ∀ B : W, 3 ≤ Q.degree B := fun B => le_trans hmin (Q.minDegree_le_degree B)
  have hex_sum : ∑ B : W, (Q.degree B - 3) = 3 := by
    have := sum_deg_sub_3 Q hmin; omega
  have hle6 : ∀ B : W, Q.degree B ≤ 6 := by
    intro B
    have := Finset.single_le_sum (f := fun x : W => Q.degree x - 3)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
    omega
  by_cases h6 : ∃ B0 : W, Q.degree B0 = 6
  · obtain ⟨B0, hB0⟩ := h6
    have hrest3 : ∀ B : W, B ≠ B0 → Q.degree B = 3 := by
      intro B hne
      have hsp := Finset.add_sum_erase Finset.univ (fun x : W => Q.degree x - 3) (Finset.mem_univ B0)
      have hle := Finset.single_le_sum (f := fun x : W => Q.degree x - 3)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ B⟩)
      have := hge3 B; omega
    let R : Finset W := Finset.univ.erase B0
    have hRcard : R.card = 6 := by rw [Finset.card_erase_of_mem (Finset.mem_univ B0), Finset.card_univ, hW]
    have hB0adj : ∀ x ∈ R, Q.Adj B0 x := by
      have hfull : Q.neighborFinset B0 = R := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.mpr
          ⟨((Q.mem_neighborFinset B0 x).mp hx).ne.symm, Finset.mem_univ _⟩) ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree, hB0, hRcard]
      intro x hx; exact (Q.mem_neighborFinset B0 x).mp (hfull.symm ▸ hx)
    have hRdeg : ∀ x ∈ R, (Q.neighborFinset x \ {B0}).card = 2 := by
      intro x hx
      have hxne : x ≠ B0 := (Finset.mem_erase.mp hx).1
      have hB0m : B0 ∈ Q.neighborFinset x := (Q.mem_neighborFinset x B0).mpr (hB0adj x hx).symm
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hB0m),
        SimpleGraph.card_neighborFinset_eq_degree, hrest3 x hxne, Finset.card_singleton]
    have hRsub : ∀ x ∈ R, Q.neighborFinset x \ {B0} ⊆ R := by
      intro x _ y hy
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
      exact Finset.mem_erase.mpr ⟨hy.2, Finset.mem_univ _⟩
    have hRdeg_other : ∀ x ∈ R, ∀ y ∈ R, Q.Adj x y →
        ∃ z ∈ R, z ≠ y ∧ Q.Adj x z ∧ ∀ w ∈ R, Q.Adj x w → w = y ∨ w = z := by
      intro x hx y hy hxy
      obtain ⟨u, v, huv, heq⟩ := card_eq_two_elems (hRdeg x hx)
      have hym : y ∈ Q.neighborFinset x \ {B0} := Finset.mem_sdiff.mpr
        ⟨(Q.mem_neighborFinset x y).mpr hxy, Finset.notMem_singleton.mpr (Finset.mem_erase.mp hy).1⟩
      rw [heq, Finset.mem_insert, Finset.mem_singleton] at hym
      have hRmem : ∀ w, w ∈ ({u, v} : Finset W) → w ∈ R ∧ Q.Adj x w := by
        intro w hw
        have hw' : w ∈ Q.neighborFinset x \ {B0} := heq.symm ▸ hw
        exact ⟨hRsub x hx hw', (Q.mem_neighborFinset x w).mp (Finset.mem_sdiff.mp hw').1⟩
      rcases hym with rfl | rfl
      · refine ⟨v, (hRmem v (by simp)).1, huv.symm, (hRmem v (by simp)).2, fun w hw hxw => ?_⟩
        have hwm : w ∈ Q.neighborFinset x \ {B0} := Finset.mem_sdiff.mpr
          ⟨(Q.mem_neighborFinset x w).mpr hxw, Finset.notMem_singleton.mpr (Finset.mem_erase.mp hw).1⟩
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at hwm; exact hwm
      · refine ⟨u, (hRmem u (by simp)).1, huv, (hRmem u (by simp)).2, fun w hw hxw => ?_⟩
        have hwm : w ∈ Q.neighborFinset x \ {B0} := Finset.mem_sdiff.mpr
          ⟨(Q.mem_neighborFinset x w).mpr hxw, Finset.notMem_singleton.mpr (Finset.mem_erase.mp hw).1⟩
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at hwm; exact hwm.symm
    have hno_tri_R : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, Q.Adj x y → Q.Adj y z → ¬ Q.Adj z x := by
      intro x hx y hy z hz hxy hyz hzx
      have := htri x y z hxy hyz hzx
      have := hrest3 x (Finset.mem_erase.mp hx).1
      have := hrest3 y (Finset.mem_erase.mp hy).1
      have := hrest3 z (Finset.mem_erase.mp hz).1
      omega
    have hno_c4_R : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ w ∈ R,
        x ≠ z → y ≠ w → Q.Adj x y → Q.Adj y z → Q.Adj z w → ¬ Q.Adj w x := by
      intro x hx y hy z hz w hw hxz hyw hxy hyz hzw hwx
      have := hc4 x y z w hxz hyw hxy hyz hzw hwx
      have := hrest3 x (Finset.mem_erase.mp hx).1
      have := hrest3 y (Finset.mem_erase.mp hy).1
      have := hrest3 z (Finset.mem_erase.mp hz).1
      have := hrest3 w (Finset.mem_erase.mp hw).1
      omega
    obtain ⟨a0, ha0R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    obtain ⟨a1, b1, ha1b1, hNa0⟩ := card_eq_two_elems (hRdeg a0 ha0R)
    have ha1_in : a1 ∈ Q.neighborFinset a0 \ {B0} := hNa0.symm ▸ Finset.mem_insert_self a1 {b1}
    have hb1_in : b1 ∈ Q.neighborFinset a0 \ {B0} := hNa0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)
    have ha1R : a1 ∈ R := hRsub a0 ha0R ha1_in
    have hb1R : b1 ∈ R := hRsub a0 ha0R hb1_in
    have h0a1 : Q.Adj a0 a1 := (Q.mem_neighborFinset a0 a1).mp (Finset.mem_sdiff.mp ha1_in).1
    have h0b1 : Q.Adj a0 b1 := (Q.mem_neighborFinset a0 b1).mp (Finset.mem_sdiff.mp hb1_in).1
    have ha0_nb : ∀ w ∈ R, Q.Adj a0 w → w = a1 ∨ w = b1 := by
      intro w hw h0w
      have hwm : w ∈ Q.neighborFinset a0 \ {B0} := Finset.mem_sdiff.mpr
        ⟨(Q.mem_neighborFinset a0 w).mpr h0w, Finset.notMem_singleton.mpr (Finset.mem_erase.mp hw).1⟩
      rw [hNa0, Finset.mem_insert, Finset.mem_singleton] at hwm; exact hwm
    obtain ⟨a2, ha2R, ha2ne0, h12, ha1_nb⟩ := hRdeg_other a1 ha1R a0 ha0R h0a1.symm
    have ha2neb1 : a2 ≠ b1 := fun h => hno_tri_R a0 ha0R a1 ha1R b1 hb1R h0a1 (h ▸ h12) h0b1.symm
    obtain ⟨a3, ha3R, ha3ne1, h23, ha2_nb⟩ := hRdeg_other a2 ha2R a1 ha1R h12.symm
    have ha3ne0 : a3 ≠ a0 := fun h => by
      rcases ha0_nb a2 ha2R (h ▸ h23.symm) with rfl | rfl
      · exact Q.loopless.irrefl _ h12
      · exact ha2neb1 rfl
    have ha3neb1 : a3 ≠ b1 := fun h =>
      hno_c4_R a0 ha0R a1 ha1R a2 ha2R b1 hb1R ha2ne0.symm ha1b1 h0a1 h12 (h ▸ h23) h0b1.symm
    obtain ⟨a4, ha4R, ha4ne2, h34, ha3_nb⟩ := hRdeg_other a3 ha3R a2 ha2R h23.symm
    have ha4ne0 : a4 ≠ a0 := fun h => by
      rcases ha0_nb a3 ha3R (h ▸ h34.symm) with rfl | rfl
      · exact ha3ne1 rfl
      · exact ha3neb1 rfl
    have ha4ne1 : a4 ≠ a1 := fun h => by
      rcases ha1_nb a3 ha3R (h ▸ h34.symm) with rfl | rfl
      · exact ha3ne0 rfl
      · exact Q.loopless.irrefl _ h23
    by_cases ha4b1 : a4 = b1
    · -- C5 = {a0, a1, a2, a3, b1}; 6th vertex z ∈ R has 2 neighbors in R, must touch C5, impossible!
      let C5 : Finset W := {a0, a1, a2, a3, b1}
      have hC5sub : C5 ⊆ R := by intro x hx; simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hC5card : C5.card ≤ 5 := by
        have h1 := Finset.card_insert_le a0 ({a1, a2, a3, b1} : Finset W)
        have h2 := Finset.card_insert_le a1 ({a2, a3, b1} : Finset W)
        have h3 := Finset.card_insert_le a2 ({a3, b1} : Finset W)
        have h4 := Finset.card_le_two (a := a3) (b := b1)
        change C5.card ≤ ({a1, a2, a3, b1} : Finset W).card + 1 at h1
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hC5sub, hRcard]; omega : 0 < (R \ C5).card)
      obtain ⟨hzR, hzC5⟩ := Finset.mem_sdiff.mp hz
      have hzne : z ≠ a0 ∧ z ≠ a1 ∧ z ≠ a2 ∧ z ≠ a3 ∧ z ≠ b1 := by
        simp only [C5, Finset.mem_insert, Finset.mem_singleton, not_or] at hzC5; exact hzC5
      have h3b1 : Q.Adj a3 b1 := ha4b1 ▸ h34
      have hb1_nb : ∀ w ∈ R, Q.Adj b1 w → w = a0 ∨ w = a3 := by
        obtain ⟨u, huR, hune, hb1u, hnb⟩ := hRdeg_other b1 hb1R a0 ha0R h0b1.symm
        rcases hnb a3 ha3R h3b1.symm with h | rfl
        · exact (ha3ne0 h).elim
        · exact hnb
      have hsubz : Q.neighborFinset z \ {B0} ⊆ ∅ := by
        intro w hw
        have hwR := hRsub z hzR hw
        have hzw := (Q.mem_neighborFinset z w).mp (Finset.mem_sdiff.mp hw).1
        by_cases hwC : w ∈ C5
        · exfalso
          simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hwC
          rcases hwC with rfl | rfl | rfl | rfl | rfl
          · rcases ha0_nb z hzR hzw.symm with h | h
            · exact hzne.2.1 h
            · exact hzne.2.2.2.2 h
          · rcases ha1_nb z hzR hzw.symm with h | h
            · exact hzne.1 h
            · exact hzne.2.2.1 h
          · rcases ha2_nb z hzR hzw.symm with h | h
            · exact hzne.2.1 h
            · exact hzne.2.2.2.1 h
          · rcases ha3_nb z hzR hzw.symm with h | h
            · exact hzne.2.2.1 h
            · exact hzne.2.2.2.2 (ha4b1 ▸ h)
          · rcases hb1_nb z hzR hzw.symm with h | h
            · exact hzne.1 h
            · exact hzne.2.2.2.1 h
        · -- Then w ∈ R \ C5 and w ≠ z, so |R \ C5| >= 2, wait C5 has 5 distinct elements so |R \ C5| = 1!
          have hC5_eq5 : C5.card = 5 := by
            have h01 : a0 ≠ a1 := h0a1.ne
            have h02 : a0 ≠ a2 := ha2ne0.symm
            have h03 : a0 ≠ a3 := ha3ne0.symm
            have h0b : a0 ≠ b1 := h0b1.ne
            have h12' : a1 ≠ a2 := h12.ne
            have h13 : a1 ≠ a3 := ha3ne1.symm
            have h23' : a2 ≠ a3 := h23.ne
            rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h0b]),
              Finset.card_insert_of_notMem (by simp [h12', h13, ha1b1]),
              Finset.card_insert_of_notMem (by simp [h23', ha2neb1]),
              Finset.card_pair ha3neb1]
          have hcard1 : (R \ C5).card = 1 := by rw [Finset.card_sdiff_of_subset hC5sub, hRcard, hC5_eq5]
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
          have hz' : z = u := Finset.mem_singleton.mp (hu ▸ hz)
          have hw' : w = u := Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨hwR, hwC⟩)
          exact (Q.loopless.irrefl _ (hz'.trans hw'.symm ▸ hzw)).elim
      have := Finset.card_le_card hsubz; rw [hRdeg z hzR, Finset.card_empty] at this; omega
    · -- All 6 vertices a0, a1, a2, a3, a4, b1 are distinct and fill R!
      have hR_eq : R = {a0, a1, a2, a3, a4, b1} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        · have h01 : a0 ≠ a1 := h0a1.ne
          have h02 : a0 ≠ a2 := ha2ne0.symm
          have h03 : a0 ≠ a3 := ha3ne0.symm
          have h04 : a0 ≠ a4 := ha4ne0.symm
          have h0b : a0 ≠ b1 := h0b1.ne
          have h12' : a1 ≠ a2 := h12.ne
          have h13 : a1 ≠ a3 := ha3ne1.symm
          have h14 : a1 ≠ a4 := ha4ne1.symm
          have h23' : a2 ≠ a3 := h23.ne
          have h24 : a2 ≠ a4 := ha4ne2.symm
          have h34' : a3 ≠ a4 := h34.ne
          rw [hRcard,
            Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04, h0b]),
            Finset.card_insert_of_notMem (by simp [h12', h13, h14, ha1b1]),
            Finset.card_insert_of_notMem (by simp [h23', h24, ha2neb1]),
            Finset.card_insert_of_notMem (by simp [h34', ha3neb1]),
            Finset.card_pair ha4b1]
      obtain ⟨w, hwR, hwne0, hb1w, _⟩ := hRdeg_other b1 hb1R a0 ha0R h0b1.symm
      have hw4 : w = a4 := by
        rw [hR_eq] at hwR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with h | h | h | h | h | h
        · exact (hwne0 h).elim
        · exact (hno_tri_R a0 ha0R a1 ha1R b1 hb1R h0a1 (h ▸ hb1w).symm h0b1.symm).elim
        · exact (hno_c4_R a0 ha0R a1 ha1R a2 ha2R b1 hb1R ha2ne0.symm ha1b1 h0a1 h12 (h ▸ hb1w).symm h0b1.symm).elim
        · rcases ha3_nb b1 hb1R (h ▸ hb1w).symm with h' | h'
          · exact (ha2neb1 h'.symm).elim
          · exact (ha4b1 h'.symm).elim
        · exact h
        · exact (Q.loopless.irrefl _ (h ▸ hb1w)).elim
      have h4b1 : Q.Adj a4 b1 := (hw4 ▸ hb1w).symm
      have hnd6 : [a0, a1, a2, a3, a4, b1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h0a1.ne, ha2ne0.symm, ha3ne0.symm, ha4ne0.symm, h0b1.ne⟩,
          ⟨h12.ne, ha3ne1.symm, ha4ne1.symm, ha1b1⟩,
          ⟨h23.ne, ha4ne2.symm, ha2neb1⟩, ⟨h34.ne, ha3neb1⟩, ha4b1⟩
      have h23 := deg_sum_c6_ge_23 Q hc6 hnd6 h0a1 h12 h23 h34 h4b1 h0b1.symm
      have := hrest3 a0 (Finset.mem_erase.mp ha0R).1
      have := hrest3 a1 (Finset.mem_erase.mp ha1R).1
      have := hrest3 a2 (Finset.mem_erase.mp ha2R).1
      have := hrest3 a3 (Finset.mem_erase.mp ha3R).1
      have := hrest3 a4 (Finset.mem_erase.mp ha4R).1
      have := hrest3 b1 (Finset.mem_erase.mp hb1R).1
      omega
  · by_cases h5 : ∃ B0 : W, Q.degree B0 = 5
    · obtain ⟨B0, hB0⟩ := h5
      have hsp0 := Finset.add_sum_erase Finset.univ (fun x : W => Q.degree x - 3) (Finset.mem_univ B0)
      have hsum_er : ∑ x ∈ Finset.univ.erase B0, (Q.degree x - 3) = 1 := by omega
      have hex1 : ∃ B1 ∈ Finset.univ.erase B0, Q.degree B1 - 3 ≠ 0 := by
        by_contra h
        push Not at h
        have := Finset.sum_eq_zero h
        omega
      obtain ⟨B1, hB1er, hB1ne0⟩ := hex1
      have hB1ne : B1 ≠ B0 := (Finset.mem_erase.mp hB1er).1
      have hsp1 := Finset.add_sum_erase (Finset.univ.erase B0) (fun x : W => Q.degree x - 3) hB1er
      have hB1 : Q.degree B1 = 4 := by have := hge3 B1; omega
      have hrest3 : ∀ B : W, B ≠ B0 → B ≠ B1 → Q.degree B = 3 := by
        intro B hne0 hne1
        have hle := Finset.single_le_sum (f := fun x : W => Q.degree x - 3)
          (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hne1, Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ B⟩⟩)
        have := hge3 B; omega
      let A : Finset W := Q.neighborFinset B0 \ {B1}
      have hA_indep : ∀ a ∈ A, ∀ b ∈ A, ¬ Q.Adj a b := by
        intro a ha b hb hab
        have hBa := (Q.mem_neighborFinset B0 a).mp (Finset.mem_sdiff.mp ha).1
        have hBb := (Q.mem_neighborFinset B0 b).mp (Finset.mem_sdiff.mp hb).1
        have ha1 : a ≠ B1 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha).2
        have hb1 : b ≠ B1 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hb).2
        have := htri B0 a b hBa hab hBb.symm
        have := hrest3 a hBa.ne.symm ha1
        have := hrest3 b hBb.ne.symm hb1
        omega
      by_cases hadj : Q.Adj B0 B1
      · have hAcard : A.card = 4 := by
          have hmem : B1 ∈ Q.neighborFinset B0 := (Q.mem_neighborFinset B0 B1).mpr hadj
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem),
            SimpleGraph.card_neighborFinset_eq_degree, hB0, Finset.card_singleton]
        let S : Finset W := insert B0 (insert B1 A)
        have hB1notA : B1 ∉ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)
        have hB0notA : B0 ∉ A := fun h => Q.loopless.irrefl _ ((Q.mem_neighborFinset B0 B0).mp (Finset.mem_sdiff.mp h).1)
        have hScard : S.card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [hB1ne.symm, hB0notA]),
            Finset.card_insert_of_notMem hB1notA, hAcard]
        have hcomp : (Finset.univ \ S).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW, hScard]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcomp
        have hall_B1 : ∀ a ∈ A, Q.Adj a B1 := by
          intro a ha
          have hBa := (Q.mem_neighborFinset B0 a).mp (Finset.mem_sdiff.mp ha).1
          have ha1 : a ≠ B1 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha).2
          have ha3 := hrest3 a hBa.ne.symm ha1
          have hsub : Q.neighborFinset a \ {B0} ⊆ {B1, z} := by
            intro y hy
            obtain ⟨hyN, hy0⟩ := Finset.mem_sdiff.mp hy
            have hay := (Q.mem_neighborFinset a y).mp hyN
            rw [Finset.mem_insert, Finset.mem_singleton]
            by_cases hy1 : y = B1
            · exact Or.inl hy1
            · right
              have hyS : y ∉ S := by
                intro h
                simp only [S, Finset.mem_insert] at h
                rcases h with rfl | rfl | hyA
                · exact hy0 (Finset.mem_singleton_self _)
                · exact hy1 rfl
                · exact hA_indep a ha y hyA hay
              exact Finset.mem_singleton.mp (hz ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyS⟩)
          have hcard2 : (Q.neighborFinset a \ {B0}).card = 2 := by
            have hB0m : B0 ∈ Q.neighborFinset a := (Q.mem_neighborFinset a B0).mpr hBa.symm
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hB0m),
              SimpleGraph.card_neighborFinset_eq_degree, ha3, Finset.card_singleton]
          have hB1z : B1 ≠ z := fun h => by
            have hzS : z ∉ S := (Finset.mem_sdiff.mp (hz.symm ▸ Finset.mem_singleton_self z)).2
            exact hzS (h ▸ by simp [S])
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hB1z, hcard2])
          have hB1m : B1 ∈ Q.neighborFinset a \ {B0} := heq.symm ▸ by simp
          exact (Q.mem_neighborFinset a B1).mp (Finset.mem_sdiff.mp hB1m).1
        have hsub : insert B0 A ⊆ Q.neighborFinset B1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hx0 | hxA
          · exact hx0 ▸ (Q.mem_neighborFinset B1 B0).mpr hadj.symm
          · exact (Q.mem_neighborFinset B1 x).mpr (hall_B1 x hxA).symm
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hB0notA, hAcard, SimpleGraph.card_neighborFinset_eq_degree, hB1] at hc
        omega
      · have hAeq : A = Q.neighborFinset B0 := Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_singleton_right.mpr (fun h => hadj ((Q.mem_neighborFinset B0 B1).mp h)))
        have hAcard : A.card = 5 := by rw [hAeq, SimpleGraph.card_neighborFinset_eq_degree, hB0]
        obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have hBa := (Q.mem_neighborFinset B0 a).mp (hAeq ▸ haA)
        have ha1 : a ≠ B1 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp haA).2
        have hsub : Q.neighborFinset a ⊆ {B0, B1} := by
          intro y hy
          have hay := (Q.mem_neighborFinset a y).mp hy
          by_cases hy0 : y = B0
          · simp [hy0]
          · by_cases hy1 : y = B1
            · simp [hy1]
            · exfalso
              have hAfull : A = (Finset.univ.erase B0).erase B1 := by
                refine Finset.eq_of_subset_of_card_le ?_ ?_
                · intro x hx
                  have hBx := (Q.mem_neighborFinset B0 x).mp (hAeq ▸ hx)
                  exact Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx).2,
                    Finset.mem_erase.mpr ⟨hBx.ne.symm, Finset.mem_univ _⟩⟩
                · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hB1ne, Finset.mem_univ _⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hW, hAcard]
              have hyA : y ∈ A := hAfull.symm ▸ Finset.mem_erase.mpr ⟨hy1, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩⟩
              exact hA_indep a haA y hyA hay
        have hc := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, hrest3 a hBa.ne.symm ha1] at hc
        have := Finset.card_le_two (a := B0) (b := B1)
        omega
    · -- All vertices have degree 3 or 4, so |U| = 3 (deg 4) and |D| = 4 (deg 3)!
      have hdeg34 : ∀ B : W, Q.degree B = 3 ∨ Q.degree B = 4 := by
        intro B
        have h1 := hge3 B; have h2 := hle6 B
        by_contra h
        have h56 : Q.degree B = 5 ∨ Q.degree B = 6 := by omega
        rcases h56 with hB5 | hB6
        · exact h5 ⟨B, hB5⟩
        · exact h6 ⟨B, hB6⟩
      let U : Finset W := Finset.univ.filter (fun B : W => Q.degree B = 4)
      let D : Finset W := Finset.univ.filter (fun B : W => Q.degree B = 3)
      have hUcard : U.card = 3 := by
        have hsumU : ∑ B : W, (Q.degree B - 3) = U.card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl (fun B _ => ?_)
          rcases hdeg34 B with h | h <;> simp [h]
        omega
      have hDcard : D.card = 4 := by
        have hdisj : Disjoint U D := Finset.disjoint_filter.mpr (fun _ _ h4 h3 => by omega)
        have hunion : U ∪ D = Finset.univ := by
          ext B; simp only [U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (hdeg34 B).symm
        have hc := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, hW, hUcard] at hc; omega
      obtain ⟨u1, u2, u3, hu12, hu13, hu23, hUeq⟩ := card_eq_three_elems hUcard
      obtain ⟨d1, d2, d3, d4, hd12, hd13, hd14, hd23, hd24, hd34, hDeq⟩ := card_eq_four_elems hDcard
      have hUdeg : ∀ u ∈ U, Q.degree u = 4 := fun u hu => (Finset.mem_filter.mp hu).2
      have hDdeg : ∀ d ∈ D, Q.degree d = 3 := fun d hd => (Finset.mem_filter.mp hd).2
      have hUD_disj : ∀ u ∈ U, ∀ d ∈ D, u ≠ d := fun u hu d hd h => by
        have := hUdeg u hu; have := hDdeg d hd; rw [h] at *; omega
      have hno_tri_D : ∀ a b c : W, a ∈ D → Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a := by
        intro a b c ha hab hbc hca
        have := htri a b c hab hbc hca
        have := hDdeg a ha
        have hb4 : Q.degree b ≤ 4 := by rcases hdeg34 b with h | h <;> omega
        have hc4' : Q.degree c ≤ 4 := by rcases hdeg34 c with h | h <;> omega
        omega
      have hmemU_or_D : ∀ x : W, x ∈ U ∨ x ∈ D := fun x => by
        rcases hdeg34 x with h | h
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hND_ge : ∀ u ∈ U, (Q.neighborFinset u ∩ D).card + (Q.neighborFinset u ∩ U).card = 4 := by
        intro u hu
        have hdisj : Disjoint (Q.neighborFinset u ∩ D) (Q.neighborFinset u ∩ U) :=
          Finset.disjoint_left.mpr (fun x h1 h2 => hUD_disj x (Finset.mem_inter.mp h2).2 x (Finset.mem_inter.mp h1).2 rfl)
        have hun : (Q.neighborFinset u ∩ D) ∪ (Q.neighborFinset u ∩ U) = Q.neighborFinset u := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter]
          exact ⟨fun h => h.elim And.left And.left, fun hx => (hmemU_or_D x).elim (fun h => Or.inr ⟨hx, h⟩) (fun h => Or.inl ⟨hx, h⟩)⟩
        rw [← Finset.card_union_of_disjoint hdisj, hun, SimpleGraph.card_neighborFinset_eq_degree, hUdeg u hu]
      have hND_disj : ∀ u v : W, Q.Adj u v → Disjoint (Q.neighborFinset u ∩ D) (Q.neighborFinset v ∩ D) := by
        intro u v huv
        exact Finset.disjoint_left.mpr (fun d hdu hdv =>
          hno_tri_D d u v (Finset.mem_inter.mp hdu).2
            ((Q.mem_neighborFinset u d).mp (Finset.mem_inter.mp hdu).1).symm huv
            ((Q.mem_neighborFinset v d).mp (Finset.mem_inter.mp hdv).1))
      -- Check edges inside U = {u1, u2, u3}
      have hpair_case : ∀ x y z : W, U = {x, y, z} → x ≠ y → x ≠ z → y ≠ z →
          Q.Adj x y → ¬ Q.Adj x z → ¬ Q.Adj y z → False := by
        intro x y z hU' hxy hxz hyz haxy hnxz hnyz
        have hzU : z ∈ U := hU' ▸ by simp
        have hxU : x ∈ U := hU' ▸ by simp
        have hyU : y ∈ U := hU' ▸ by simp
        have hzU0 : (Q.neighborFinset z ∩ U).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hzw, hwU⟩ := Finset.mem_inter.mp hw
          have hzw' := (Q.mem_neighborFinset z w).mp hzw
          rw [hU'] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
          rcases hwU with rfl | rfl | rfl
          · exact hnxz hzw'.symm
          · exact hnyz hzw'.symm
          · exact Q.loopless.irrefl _ hzw'
        have hzD : Q.neighborFinset z ∩ D = D :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := hND_ge z hzU; omega)
        have hD_indep : ∀ a ∈ D, ∀ b ∈ D, ¬ Q.Adj a b := fun a ha b hb hab =>
          hno_tri_D a b z ha hab
            ((Q.mem_neighborFinset z b).mp (Finset.mem_inter.mp (hzD.symm ▸ hb)).1).symm
            ((Q.mem_neighborFinset z a).mp (Finset.mem_inter.mp (hzD.symm ▸ ha)).1)
        have hd1D : d1 ∈ D := hDeq ▸ by simp
        have hsub : Q.neighborFinset d1 ⊆ U := by
          intro w hw
          rcases hmemU_or_D w with hwU | hwD
          · exact hwU
          · exact (hD_indep d1 hd1D w hwD ((Q.mem_neighborFinset d1 w).mp hw)).elim
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [SimpleGraph.card_neighborFinset_eq_degree, hDdeg d1 hd1D, hUcard])
        have hx1 : Q.Adj d1 x := (Q.mem_neighborFinset d1 x).mp (heq.symm ▸ hxU)
        have hy1 : Q.Adj d1 y := (Q.mem_neighborFinset d1 y).mp (heq.symm ▸ hyU)
        exact hno_tri_D d1 x y hd1D hx1 haxy hy1.symm
      have hpath_case : ∀ x y z : W, U = {x, y, z} → x ≠ y → x ≠ z → y ≠ z →
          Q.Adj x y → Q.Adj x z → False := by
        intro x y z hU' hxy hxz hyz haxy haxz
        have hxU : x ∈ U := hU' ▸ by simp
        have hyU : y ∈ U := hU' ▸ by simp
        have hzU : z ∈ U := hU' ▸ by simp
        have hxU_le : (Q.neighborFinset x ∩ U).card ≤ 2 := by
          have hsub : Q.neighborFinset x ∩ U ⊆ {y, z} := by
            intro w hw; obtain ⟨hxw, hwU⟩ := Finset.mem_inter.mp hw
            rw [hU'] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU ⊢
            rcases hwU with h | rfl | rfl
            · exact (Q.loopless.irrefl _ (h ▸ (Q.mem_neighborFinset x w).mp hxw)).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        have hxD : 2 ≤ (Q.neighborFinset x ∩ D).card := by have := hND_ge x hxU; omega
        by_cases hayz : Q.Adj y z
        · have hyU_le : (Q.neighborFinset y ∩ U).card ≤ 2 := by
            have hsub : Q.neighborFinset y ∩ U ⊆ {x, z} := by
              intro w hw; obtain ⟨hyw, hwU⟩ := Finset.mem_inter.mp hw
              rw [hU'] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU ⊢
              rcases hwU with rfl | h | rfl
              · exact Or.inl rfl
              · exact (Q.loopless.irrefl _ (h ▸ (Q.mem_neighborFinset y w).mp hyw)).elim
              · exact Or.inr rfl
            exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
          have hzU_le : (Q.neighborFinset z ∩ U).card ≤ 2 := by
            have hsub : Q.neighborFinset z ∩ U ⊆ {x, y} := by
              intro w hw; obtain ⟨hzw, hwU⟩ := Finset.mem_inter.mp hw
              rw [hU'] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU ⊢
              rcases hwU with rfl | rfl | h
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (Q.loopless.irrefl _ (h ▸ (Q.mem_neighborFinset z w).mp hzw)).elim
            exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
          have hyD : 2 ≤ (Q.neighborFinset y ∩ D).card := by have := hND_ge y hyU; omega
          have hzD : 2 ≤ (Q.neighborFinset z ∩ D).card := by have := hND_ge z hzU; omega
          have h12 := hND_disj x y haxy
          have h13 := hND_disj x z haxz
          have h23 := hND_disj y z hayz
          have hsub : (Q.neighborFinset x ∩ D) ∪ (Q.neighborFinset y ∩ D) ∪ (Q.neighborFinset z ∩ D) ⊆ D :=
            Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) Finset.inter_subset_right
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
            Finset.card_union_of_disjoint h12, hDcard] at hc
          omega
        · have hyU_le : (Q.neighborFinset y ∩ U).card ≤ 1 := by
            have hsub : Q.neighborFinset y ∩ U ⊆ {x} := by
              intro w hw; obtain ⟨hyw, hwU⟩ := Finset.mem_inter.mp hw
              have hyw' := (Q.mem_neighborFinset y w).mp hyw
              rw [hU'] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU ⊢
              rcases hwU with rfl | rfl | rfl
              · rfl
              · exact (Q.loopless.irrefl _ hyw').elim
              · exact (hayz hyw').elim
            exact le_trans (Finset.card_le_card hsub) (by simp)
          have hyD : 3 ≤ (Q.neighborFinset y ∩ D).card := by have := hND_ge y hyU; omega
          have hsub : (Q.neighborFinset x ∩ D) ∪ (Q.neighborFinset y ∩ D) ⊆ D :=
            Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint (hND_disj x y haxy), hDcard] at hc
          omega
      by_cases h12 : Q.Adj u1 u2
      · by_cases h13 : Q.Adj u1 u3
        · exact hpath_case u1 u2 u3 hUeq hu12 hu13 hu23 h12 h13
        · by_cases h23 : Q.Adj u2 u3
          · exact hpath_case u2 u1 u3 (by rw [hUeq]; ext w; simp [or_left_comm]) hu12.symm hu23 hu13 h12.symm h23
          · exact hpair_case u1 u2 u3 hUeq hu12 hu13 hu23 h12 h13 h23
      · by_cases h13 : Q.Adj u1 u3
        · by_cases h23 : Q.Adj u2 u3
          · exact hpath_case u3 u1 u2 (by rw [hUeq]; ext w; simp [or_comm, or_left_comm]) hu13.symm hu23.symm hu12 h13.symm h23.symm
          · exact hpair_case u1 u3 u2 (by rw [hUeq]; ext w; simp [or_comm]) hu13 hu12 hu23.symm h13 h12 (fun h => h23 h.symm)
        · by_cases h23 : Q.Adj u2 u3
          · exact hpair_case u2 u3 u1 (by rw [hUeq]; ext w; simp [or_comm, or_left_comm]) hu23 hu12.symm hu13.symm h23 (fun h => h12 h.symm) (fun h => h13 h.symm)
          · -- U is independent! Every u ∈ U is adjacent to ALL of D! C6 = [u1, d1, u2, d2, u3, d3]
            have hall_D : ∀ u ∈ U, ∀ d ∈ D, Q.Adj u d := by
              intro u hu d hd
              have huU0 : (Q.neighborFinset u ∩ U).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro w hw; obtain ⟨huw, hwU⟩ := Finset.mem_inter.mp hw
                have huw' := (Q.mem_neighborFinset u w).mp huw
                rw [hUeq] at hu hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hwU
                rcases hu with rfl | rfl | rfl <;> rcases hwU with rfl | rfl | rfl
                · exact Q.loopless.irrefl _ huw'
                · exact h12 huw'
                · exact h13 huw'
                · exact h12 huw'.symm
                · exact Q.loopless.irrefl _ huw'
                · exact h23 huw'
                · exact h13 huw'.symm
                · exact h23 huw'.symm
                · exact Q.loopless.irrefl _ huw'
              have heq : Q.neighborFinset u ∩ D = D :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := hND_ge u hu; omega)
              exact (Q.mem_neighborFinset u d).mp (Finset.mem_inter.mp (heq.symm ▸ hd)).1
            have hu1U : u1 ∈ U := hUeq ▸ by simp
            have hu2U : u2 ∈ U := hUeq ▸ by simp
            have hu3U : u3 ∈ U := hUeq ▸ by simp
            have hd1D : d1 ∈ D := hDeq ▸ by simp
            have hd2D : d2 ∈ D := hDeq ▸ by simp
            have hd3D : d3 ∈ D := hDeq ▸ by simp
            have hnd6 : [u1, d1, u2, d2, u3, d3].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              refine ⟨⟨hUD_disj u1 hu1U d1 hd1D, hu12, hUD_disj u1 hu1U d2 hd2D, hu13, hUD_disj u1 hu1U d3 hd3D⟩,
                ⟨(hUD_disj u2 hu2U d1 hd1D).symm, hd12, (hUD_disj u3 hu3U d1 hd1D).symm, hd13⟩,
                ⟨hUD_disj u2 hu2U d2 hd2D, hu23, hUD_disj u2 hu2U d3 hd3D⟩,
                ⟨(hUD_disj u3 hu3U d2 hd2D).symm, hd23⟩, hUD_disj u3 hu3U d3 hd3D⟩
            have h23' := deg_sum_c6_ge_23 Q hc6 hnd6
              (hall_D u1 hu1U d1 hd1D) (hall_D u2 hu2U d1 hd1D).symm
              (hall_D u2 hu2U d2 hd2D) (hall_D u3 hu3U d2 hd2D).symm
              (hall_D u3 hu3U d3 hd3D) (hall_D u1 hu1U d3 hd3D).symm
            have := hUdeg u1 hu1U; have := hUdeg u2 hu2U; have := hUdeg u3 hu3U
            have := hDdeg d1 hd1D; have := hDdeg d2 hd2D; have := hDdeg d3 hd3D
            omega

/-- Eliminate V = 28 (W = 8, E = 13). -/
private lemma no_W8_E13 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hmin : 3 ≤ Q.minDegree)
    (hW : Fintype.card W = 8)
    (hE : Q.edgeFinset.card = 13)
    (htri : ∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
      12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃)
    (hc6 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val))
    (hc7 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 7 →
      24 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val)) : False := by
  have hge3 : ∀ B : W, 3 ≤ Q.degree B := fun B => le_trans hmin (Q.minDegree_le_degree B)
  have hex_sum : ∑ B : W, (Q.degree B - 3) = 2 := by
    have := sum_deg_sub_3 Q hmin; omega
  have htri_free : ∀ a b c : W, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a := by
    intro a b c hab hbc hca
    have hneab : a ≠ b := hab.ne
    have hneac : a ≠ c := hca.ne.symm
    have hnebc : b ≠ c := hbc.ne
    have hsub : ({a, b, c} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset (f := fun x : W => Q.degree x - 3) hsub
    rw [hex_sum, Finset.sum_insert (by simp [hneab, hneac]),
      Finset.sum_insert (by simp [hnebc]), Finset.sum_singleton] at hs
    have := htri a b c hab hbc hca
    have := hge3 a; have := hge3 b; have := hge3 c
    omega
  by_cases h5 : ∃ B0 : W, Q.degree B0 = 5
  · obtain ⟨B0, hB0⟩ := h5
    have hrest3 : ∀ B : W, B ≠ B0 → Q.degree B = 3 := by
      intro B hne
      have hsp := Finset.add_sum_erase Finset.univ (fun x : W => Q.degree x - 3) (Finset.mem_univ B0)
      have hle := Finset.single_le_sum (f := fun x : W => Q.degree x - 3)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ B⟩)
      have := hge3 B; omega
    let N0 := Q.neighborFinset B0
    let R := Finset.univ \ insert B0 N0
    have hN0c : N0.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hB0]
    have hB0n : B0 ∉ N0 := fun h => Q.loopless.irrefl _ ((Q.mem_neighborFinset B0 B0).mp h)
    have hRc : R.card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW,
        Finset.card_insert_of_notMem hB0n, hN0c]
    obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hxne : x ≠ B0 := fun h => (Finset.mem_sdiff.mp hxR).2 (by simp [h])
    have hall : ∀ a ∈ N0, Q.Adj a x := by
      intro a ha
      have hBa := (Q.mem_neighborFinset B0 a).mp ha
      have hsub : Q.neighborFinset a \ {B0} ⊆ R := by
        intro y hy
        obtain ⟨hyN, hy0⟩ := Finset.mem_sdiff.mp hy
        have hay := (Q.mem_neighborFinset a y).mp hyN
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
        rcases Finset.mem_insert.mp h with rfl | hyN0
        · exact hy0 (Finset.mem_singleton_self _)
        · exact htri_free B0 a y hBa hay ((Q.mem_neighborFinset B0 y).mp hyN0).symm
      have hc2 : (Q.neighborFinset a \ {B0}).card = 2 := by
        have hB0m : B0 ∈ Q.neighborFinset a := (Q.mem_neighborFinset a B0).mpr hBa.symm
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hB0m),
          SimpleGraph.card_neighborFinset_eq_degree, hrest3 a hBa.ne.symm, Finset.card_singleton]
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact (Q.mem_neighborFinset a x).mp (Finset.mem_sdiff.mp (heq.symm ▸ hxR)).1
    have hsubN : N0 ⊆ Q.neighborFinset x := fun a ha => (Q.mem_neighborFinset x a).mpr (hall a ha).symm
    have hc := Finset.card_le_card hsubN
    rw [hN0c, SimpleGraph.card_neighborFinset_eq_degree, hrest3 x hxne] at hc
    omega
  · -- Exactly two vertices u, v of degree 4, and 6 of degree 3!
    have hle4 : ∀ B : W, Q.degree B ≤ 4 := by
      intro B
      have hle := Finset.single_le_sum (f := fun x : W => Q.degree x - 3)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
      by_contra h
      exact h5 ⟨B, by omega⟩
    let U : Finset W := Finset.univ.filter (fun B : W => Q.degree B = 4)
    have hUcard : U.card = 2 := by
      have hsumU : ∑ B : W, (Q.degree B - 3) = U.card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl (fun B _ => ?_)
        have := hge3 B; have := hle4 B
        by_cases h4 : Q.degree B = 4
        · simp [h4]
        · simp [h4]; omega
      omega
    obtain ⟨u, v, huv, hUeq⟩ := card_eq_two_elems hUcard
    have huU : u ∈ U := hUeq.symm ▸ Finset.mem_insert_self u {v}
    have hvU : v ∈ U := hUeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hu4 : Q.degree u = 4 := (Finset.mem_filter.mp huU).2
    have hv4 : Q.degree v = 4 := (Finset.mem_filter.mp hvU).2
    have hrest3 : ∀ B : W, B ≠ u → B ≠ v → Q.degree B = 3 := by
      intro B hnu hnv
      have hnotU : B ∉ U := by rw [hUeq]; simp [hnu, hnv]
      have hne4 : Q.degree B ≠ 4 := fun h => hnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have := hge3 B; have := hle4 B; omega
    by_cases hadj : Q.Adj u v
    · let A : Finset W := Q.neighborFinset u \ {v}
      let B : Finset W := Q.neighborFinset v \ {u}
      have hAc : A.card = 3 := by
        have hm : v ∈ Q.neighborFinset u := (Q.mem_neighborFinset u v).mpr hadj
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm),
          SimpleGraph.card_neighborFinset_eq_degree, hu4, Finset.card_singleton]
      have hBc : B.card = 3 := by
        have hm : u ∈ Q.neighborFinset v := (Q.mem_neighborFinset v u).mpr hadj.symm
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm),
          SimpleGraph.card_neighborFinset_eq_degree, hv4, Finset.card_singleton]
      have hABdisj : Disjoint A B := Finset.disjoint_left.mpr (fun x hxA hxB =>
        htri_free u v x hadj ((Q.mem_neighborFinset v x).mp (Finset.mem_sdiff.mp hxB).1)
          ((Q.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hxA).1).symm)
      have hu_nA : u ∉ A := fun h => Q.loopless.irrefl _ ((Q.mem_neighborFinset u u).mp (Finset.mem_sdiff.mp h).1)
      have hv_nA : v ∉ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)
      have hu_nB : u ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)
      have hv_nB : v ∉ B := fun h => Q.loopless.irrefl _ ((Q.mem_neighborFinset v v).mp (Finset.mem_sdiff.mp h).1)
      have huniv : insert u (insert v (A ∪ B)) = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_insert_of_notMem (by simp [huv, hu_nA, hu_nB]),
          Finset.card_insert_of_notMem (by simp [hv_nA, hv_nB]),
          Finset.card_union_of_disjoint hABdisj, hAc, hBc, Finset.card_univ, hW]
      obtain ⟨a0, a1, a2, ha01, ha02, ha12, hAeq⟩ := card_eq_three_elems hAc
      obtain ⟨b0, b1, b2, hb01, hb02, hb12, hBeq⟩ := card_eq_three_elems hBc
      have hA_to_B : ∀ a ∈ A, (B.filter (Q.Adj a)).card = 2 := by
        intro a ha
        have hua := (Q.mem_neighborFinset u a).mp (Finset.mem_sdiff.mp ha).1
        have ha3 : Q.degree a = 3 := hrest3 a hua.ne.symm (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha).2)
        have heq : B.filter (Q.Adj a) = Q.neighborFinset a \ {u} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
            SimpleGraph.mem_neighborFinset]
          refine ⟨fun ⟨hyB, hay⟩ => ⟨hay, fun h => hu_nB (h ▸ hyB)⟩, fun ⟨hay, hyu⟩ => ⟨?_, hay⟩⟩
          have hyuniv : y ∈ insert u (insert v (A ∪ B)) := huniv.symm ▸ Finset.mem_univ y
          simp only [Finset.mem_insert, Finset.mem_union] at hyuniv
          rcases hyuniv with hyu' | hyv' | hyA | hyB
          · exact (hyu hyu').elim
          · exact (htri_free u v a hadj (hyv' ▸ hay).symm hua.symm).elim
          · exact (htri_free u a y hua hay ((Q.mem_neighborFinset u y).mp (Finset.mem_sdiff.mp hyA).1).symm).elim
          · exact hyB
        rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ((Q.mem_neighborFinset a u).mpr hua.symm)),
          SimpleGraph.card_neighborFinset_eq_degree, ha3, Finset.card_singleton]
      have hB_to_A : ∀ b ∈ B, (A.filter (Q.Adj b)).card = 2 := by
        intro b hb
        have hvb := (Q.mem_neighborFinset v b).mp (Finset.mem_sdiff.mp hb).1
        have hb3 : Q.degree b = 3 := hrest3 b (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hb).2) hvb.ne.symm
        have heq : A.filter (Q.Adj b) = Q.neighborFinset b \ {v} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
            SimpleGraph.mem_neighborFinset]
          refine ⟨fun ⟨hyA, hby⟩ => ⟨hby, fun h => hv_nA (h ▸ hyA)⟩, fun ⟨hby, hyv⟩ => ⟨?_, hby⟩⟩
          have hyuniv : y ∈ insert u (insert v (A ∪ B)) := huniv.symm ▸ Finset.mem_univ y
          simp only [Finset.mem_insert, Finset.mem_union] at hyuniv
          rcases hyuniv with hyu' | hyv' | hyA | hyB
          · exact (htri_free u v b hadj hvb (hyu' ▸ hby)).elim
          · exact (hyv hyv').elim
          · exact hyA
          · exact (htri_free v b y hvb hby ((Q.mem_neighborFinset v y).mp (Finset.mem_sdiff.mp hyB).1).symm).elim
        rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ((Q.mem_neighborFinset b v).mpr hvb.symm)),
          SimpleGraph.card_neighborFinset_eq_degree, hb3, Finset.card_singleton]
      have hdisj_pt : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h =>
        Finset.disjoint_left.mp hABdisj ha (h ▸ hb)
      have ha0A : a0 ∈ A := hAeq ▸ by simp
      have ha1A : a1 ∈ A := hAeq ▸ by simp
      have ha2A : a2 ∈ A := hAeq ▸ by simp
      have hb0B : b0 ∈ B := hBeq ▸ by simp
      have hb1B : b1 ∈ B := hBeq ▸ by simp
      have hb2B : b2 ∈ B := hBeq ▸ by simp
      have hnd6 : [a0, a1, a2, b0, b1, b2].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨ha01, ha02, hdisj_pt a0 ha0A b0 hb0B, hdisj_pt a0 ha0A b1 hb1B, hdisj_pt a0 ha0A b2 hb2B⟩,
          ⟨ha12, hdisj_pt a1 ha1A b0 hb0B, hdisj_pt a1 ha1A b1 hb1B, hdisj_pt a1 ha1A b2 hb2B⟩,
          ⟨hdisj_pt a2 ha2A b0 hb0B, hdisj_pt a2 ha2A b1 hb1B, hdisj_pt a2 ha2A b2 hb2B⟩,
          ⟨hb01, hb02⟩, hb12⟩
      have hdegA : ∀ a ∈ A, Q.degree a = 3 := fun a ha =>
        hrest3 a ((Q.mem_neighborFinset u a).mp (Finset.mem_sdiff.mp ha).1).ne.symm
          (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha).2)
      have hdegB : ∀ b ∈ B, Q.degree b = 3 := fun b hb =>
        hrest3 b (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hb).2)
          ((Q.mem_neighborFinset v b).mp (Finset.mem_sdiff.mp hb).1).ne.symm
      exact bip33_has_c6 Q hc6 hnd6
        (by rw [hdegA a0 ha0A, hdegA a1 ha1A, hdegA a2 ha2A, hdegB b0 hb0B, hdegB b1 hb1B, hdegB b2 hb2B]; omega)
        (by rw [← hBeq]; exact le_of_eq (hA_to_B a0 ha0A).symm)
        (by rw [← hBeq]; exact le_of_eq (hA_to_B a1 ha1A).symm)
        (by rw [← hBeq]; exact le_of_eq (hA_to_B a2 ha2A).symm)
        (by rw [← hAeq]; exact le_of_eq (hB_to_A b0 hb0B).symm)
        (by rw [← hAeq]; exact le_of_eq (hB_to_A b1 hb1B).symm)
        (by rw [← hAeq]; exact le_of_eq (hB_to_A b2 hb2B).symm)
    · -- u and v are NOT adjacent!
      let A : Finset W := Q.neighborFinset u
      let R : Finset W := Finset.univ \ insert u A
      have hAc : A.card = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hu4]
      have hu_nA : u ∉ A := fun h => Q.loopless.irrefl _ ((Q.mem_neighborFinset u u).mp h)
      have hv_nA : v ∉ A := fun h => hadj ((Q.mem_neighborFinset u v).mp h)
      have hRc : R.card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW,
          Finset.card_insert_of_notMem hu_nA, hAc]
      have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huv.symm, hv_nA]⟩
      have hR2c : (R.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvR, hRc]
      obtain ⟨x, y, hxy, hR2eq⟩ := card_eq_two_elems hR2c
      have hReq : R = {v, x, y} := by rw [← Finset.insert_erase hvR, hR2eq]
      have hvx : v ≠ x := fun h => (Finset.notMem_erase v R) (hR2eq ▸ by simp [h])
      have hvy : v ≠ y := fun h => (Finset.notMem_erase v R) (hR2eq ▸ by simp [h])
      have hxR : x ∈ R := hReq ▸ by simp
      have hyR : y ∈ R := hReq ▸ by simp
      have hxne_u : x ≠ u := fun h => (Finset.mem_sdiff.mp hxR).2 (by simp [h])
      have hyne_u : y ≠ u := fun h => (Finset.mem_sdiff.mp hyR).2 (by simp [h])
      have hx3 : Q.degree x = 3 := hrest3 x hxne_u hvx.symm
      have hy3 : Q.degree y = 3 := hrest3 y hyne_u hvy.symm
      -- Every a ∈ A has 2 neighbors in R, so sum_{r ∈ R} |N(r) ∩ A| = 8!
      have hA_to_R : ∀ a ∈ A, (Q.neighborFinset a ∩ R).card = 2 := by
        intro a ha
        have hua := (Q.mem_neighborFinset u a).mp ha
        have ha3 : Q.degree a = 3 := hrest3 a hua.ne.symm (fun h => hv_nA (h ▸ ha))
        have heq : Q.neighborFinset a ∩ R = Q.neighborFinset a \ {u} := by
          ext w; simp only [R, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_insert, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
          refine ⟨fun ⟨haw, hwn⟩ => ⟨haw, fun h => hwn (Or.inl h)⟩, fun ⟨haw, hwu⟩ => ⟨haw, ?_⟩⟩
          intro h; rcases h with rfl | hwA
          · exact hwu rfl
          · exact htri_free u a w hua haw ((Q.mem_neighborFinset u w).mp hwA).symm
        rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ((Q.mem_neighborFinset a u).mpr hua.symm)),
          SimpleGraph.card_neighborFinset_eq_degree, ha3, Finset.card_singleton]
      have hsum_AR : ∑ r ∈ R, (Q.neighborFinset r ∩ A).card = 8 := by
        have hdbl : ∑ r ∈ R, (Q.neighborFinset r ∩ A).card = ∑ a ∈ A, (Q.neighborFinset a ∩ R).card := by
          calc ∑ r ∈ R, (Q.neighborFinset r ∩ A).card
              = ∑ r ∈ R, ∑ a ∈ A, if Q.Adj r a then 1 else 0 := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
                congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, and_comm]
            _ = ∑ a ∈ A, ∑ r ∈ R, if Q.Adj a r then 1 else 0 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun r _ => by simp [SimpleGraph.adj_comm]))
            _ = ∑ a ∈ A, (Q.neighborFinset a ∩ R).card := by
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
                congr 1; ext r; simp [SimpleGraph.mem_neighborFinset, and_comm]
        rw [hdbl, Finset.sum_congr rfl (fun a ha => hA_to_R a ha), Finset.sum_const, hAc]
        norm_num
      have hR_split : ∀ r ∈ R, (Q.neighborFinset r ∩ A).card + (Q.neighborFinset r ∩ R).card = Q.degree r := by
        intro r hr
        have hdisj : Disjoint (Q.neighborFinset r ∩ A) (Q.neighborFinset r ∩ R) :=
          Finset.disjoint_left.mpr (fun w h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp h1).2)))
        have hun : (Q.neighborFinset r ∩ A) ∪ (Q.neighborFinset r ∩ R) = Q.neighborFinset r := by
          ext w; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          refine ⟨fun h => h.elim And.left And.left, fun hrw => ?_⟩
          by_cases hwA : w ∈ A
          · exact Or.inl ⟨hrw, hwA⟩
          · right; refine ⟨hrw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩⟩
            rcases Finset.mem_insert.mp h with hwu | hwA'
            · exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert.mpr (Or.inr ((Q.mem_neighborFinset u r).mpr (hwu ▸ hrw).symm)))
            · exact hwA hwA'
        rw [← Finset.card_union_of_disjoint hdisj, hun, SimpleGraph.card_neighborFinset_eq_degree]
      have hsum_RR : (Q.neighborFinset v ∩ R).card + (Q.neighborFinset x ∩ R).card +
          (Q.neighborFinset y ∩ R).card = 2 := by
        have hv1 := hR_split v hvR
        have hx1 := hR_split x hxR
        have hy1 := hR_split y hyR
        rw [hReq, Finset.sum_insert (by simp [hvx, hvy]), Finset.sum_insert (by simp [hxy]),
          Finset.sum_singleton] at hsum_AR
        omega
      -- Helper: if r1 ~ r2 in R, their A-neighborhoods are disjoint
      have hAR_disj : ∀ r1 r2 : W, Q.Adj r1 r2 → Disjoint (Q.neighborFinset r1 ∩ A) (Q.neighborFinset r2 ∩ A) :=
        fun r1 r2 h12 => Finset.disjoint_left.mpr (fun a h1 h2 =>
          htri_free r1 r2 a h12 ((Q.mem_neighborFinset r2 a).mp (Finset.mem_inter.mp h2).1)
            ((Q.mem_neighborFinset r1 a).mp (Finset.mem_inter.mp h1).1).symm)
      have hvx_imp : ¬ Q.Adj v x := by
        intro h1
        have hvv : 1 ≤ (Q.neighborFinset v ∩ R).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset v x).mpr h1, hxR⟩⟩
        have hxx : 1 ≤ (Q.neighborFinset x ∩ R).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x v).mpr h1.symm, hvR⟩⟩
        have hv_c : (Q.neighborFinset v ∩ R).card = 1 := by omega
        have hx_c : (Q.neighborFinset x ∩ R).card = 1 := by omega
        have hvA : (Q.neighborFinset v ∩ A).card = 3 := by have := hR_split v hvR; omega
        have hxA : (Q.neighborFinset x ∩ A).card = 2 := by have := hR_split x hxR; omega
        have hc := Finset.card_le_card (Finset.union_subset
          (Finset.inter_subset_right (s₁ := Q.neighborFinset v) (s₂ := A))
          (Finset.inter_subset_right (s₁ := Q.neighborFinset x) (s₂ := A)))
        rw [Finset.card_union_of_disjoint (hAR_disj v x h1), hvA, hxA, hAc] at hc; omega
      have hvy_imp : ¬ Q.Adj v y := by
        intro h1
        have hvv : 1 ≤ (Q.neighborFinset v ∩ R).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset v y).mpr h1, hyR⟩⟩
        have hyy : 1 ≤ (Q.neighborFinset y ∩ R).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset y v).mpr h1.symm, hvR⟩⟩
        have hv_c : (Q.neighborFinset v ∩ R).card = 1 := by omega
        have hy_c : (Q.neighborFinset y ∩ R).card = 1 := by omega
        have hvA : (Q.neighborFinset v ∩ A).card = 3 := by have := hR_split v hvR; omega
        have hyA : (Q.neighborFinset y ∩ A).card = 2 := by have := hR_split y hyR; omega
        have hc := Finset.card_le_card (Finset.union_subset
          (Finset.inter_subset_right (s₁ := Q.neighborFinset v) (s₂ := A))
          (Finset.inter_subset_right (s₁ := Q.neighborFinset y) (s₂ := A)))
        rw [Finset.card_union_of_disjoint (hAR_disj v y h1), hvA, hyA, hAc] at hc; omega
      -- Therefore v has 0 neighbors in R, so x ~ y!
      have hvR0 : (Q.neighborFinset v ∩ R).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; obtain ⟨hvw, hwR⟩ := Finset.mem_inter.mp hw
        have hvw' := (Q.mem_neighborFinset v w).mp hvw
        rw [hReq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with rfl | rfl | rfl
        · exact Q.loopless.irrefl _ hvw'
        · exact hvx_imp hvw'
        · exact hvy_imp hvw'
      have hxy_adj : Q.Adj x y := by
        by_contra hnx
        have hxR0 : (Q.neighborFinset x ∩ R).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; obtain ⟨hxw, hwR⟩ := Finset.mem_inter.mp hw
          have hxw' := (Q.mem_neighborFinset x w).mp hxw
          rw [hReq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl
          · exact hvx_imp hxw'.symm
          · exact Q.loopless.irrefl _ hxw'
          · exact hnx hxw'
        have hyR0 : (Q.neighborFinset y ∩ R).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; obtain ⟨hyw, hwR⟩ := Finset.mem_inter.mp hw
          have hyw' := (Q.mem_neighborFinset y w).mp hyw
          rw [hReq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl
          · exact hvy_imp hyw'.symm
          · exact hnx hyw'.symm
          · exact Q.loopless.irrefl _ hyw'
        omega
      have hvA_eq : Q.neighborFinset v ∩ A = A :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := hR_split v hvR; omega)
      have hxR1 : (Q.neighborFinset x ∩ R).card = 1 := by
        have hge : 1 ≤ (Q.neighborFinset x ∩ R).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x y).mpr hxy_adj, hyR⟩⟩
        have hge2 : 1 ≤ (Q.neighborFinset y ∩ R).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset y x).mpr hxy_adj.symm, hxR⟩⟩
        omega
      have hyR1 : (Q.neighborFinset y ∩ R).card = 1 := by omega
      have hxAc : (Q.neighborFinset x ∩ A).card = 2 := by have := hR_split x hxR; omega
      have hyAc : (Q.neighborFinset y ∩ A).card = 2 := by have := hR_split y hyR; omega
      obtain ⟨a1, a2, ha12, hxAeq⟩ := card_eq_two_elems hxAc
      obtain ⟨a3, ha3⟩ := Finset.card_pos.mp (by omega : 0 < (Q.neighborFinset y ∩ A).card)
      have ha1_in : a1 ∈ Q.neighborFinset x ∩ A := hxAeq.symm ▸ Finset.mem_insert_self a1 {a2}
      have ha2_in : a2 ∈ Q.neighborFinset x ∩ A := hxAeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2)
      have ha1x : Q.Adj a1 x := ((Q.mem_neighborFinset x a1).mp (Finset.mem_inter.mp ha1_in).1).symm
      have ha2x : Q.Adj a2 x := ((Q.mem_neighborFinset x a2).mp (Finset.mem_inter.mp ha2_in).1).symm
      have ha1A : a1 ∈ A := (Finset.mem_inter.mp ha1_in).2
      have ha2A : a2 ∈ A := (Finset.mem_inter.mp ha2_in).2
      have ha3y : Q.Adj y a3 := (Q.mem_neighborFinset y a3).mp (Finset.mem_inter.mp ha3).1
      have ha3A : a3 ∈ A := (Finset.mem_inter.mp ha3).2
      have ha13 : a1 ≠ a3 := fun h =>
        Finset.disjoint_left.mp (hAR_disj x y hxy_adj) ha1_in (h ▸ ha3)
      have ha23 : a2 ≠ a3 := fun h =>
        Finset.disjoint_left.mp (hAR_disj x y hxy_adj) ha2_in (h ▸ ha3)
      have hA_nR : ∀ a ∈ A, ∀ r ∈ R, a ≠ r := fun a ha r hr h =>
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert.mpr (Or.inr (h ▸ ha)))
      have hA_nu : ∀ a ∈ A, a ≠ u := fun a ha h => hu_nA (h ▸ ha)
      have hnd7 : [u, a1, x, y, a3, v, a2].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(hA_nu a1 ha1A).symm, hxne_u.symm, hyne_u.symm, (hA_nu a3 ha3A).symm, huv, (hA_nu a2 ha2A).symm⟩,
          ⟨hA_nR a1 ha1A x hxR, hA_nR a1 ha1A y hyR, ha13, hA_nR a1 ha1A v hvR, ha12⟩,
          ⟨hxy, (hA_nR a3 ha3A x hxR).symm, hvx.symm, (hA_nR a2 ha2A x hxR).symm⟩,
          ⟨(hA_nR a3 ha3A y hyR).symm, hvy.symm, (hA_nR a2 ha2A y hyR).symm⟩,
          ⟨hA_nR a3 ha3A v hvR, ha23.symm⟩, (hA_nR a2 ha2A v hvR).symm⟩
      have hva3 : Q.Adj a3 v := ((Q.mem_neighborFinset v a3).mp (Finset.mem_inter.mp (hvA_eq.symm ▸ ha3A)).1).symm
      have hva2 : Q.Adj v a2 := (Q.mem_neighborFinset v a2).mp (Finset.mem_inter.mp (hvA_eq.symm ▸ ha2A)).1
      have hua1 : Q.Adj u a1 := (Q.mem_neighborFinset u a1).mp ha1A
      have hua2 : Q.Adj a2 u := ((Q.mem_neighborFinset u a2).mp ha2A).symm
      have h24 := deg_sum_c7_ge_24 Q hc7 hnd7 hua1 ha1x hxy_adj ha3y hva3 hva2 hua2
      have ha1_3 := hrest3 a1 (hA_nu a1 ha1A) (hA_nR a1 ha1A v hvR)
      have ha2_3 := hrest3 a2 (hA_nu a2 ha2A) (hA_nR a2 ha2A v hvR)
      have ha3_3 := hrest3 a3 (hA_nu a3 ha3A) (hA_nR a3 ha3A v hvR)
      omega

/-- Eliminate V = 29 (W = 9, E = 14). -/
private lemma no_W9_E14 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hmin : 3 ≤ Q.minDegree)
    (hW : Fintype.card W = 9)
    (hE : Q.edgeFinset.card = 14)
    (htri : ∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
      12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃)
    (hc4 : ∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
      Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
      13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄)
    (hc6 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val)) : False := by
  have hge3 : ∀ B : W, 3 ≤ Q.degree B := fun B => le_trans hmin (Q.minDegree_le_degree B)
  have hex_sum : ∑ B : W, (Q.degree B - 3) = 1 := by
    have := sum_deg_sub_3 Q hmin; omega
  have hexB0 : ∃ B0 : W, Q.degree B0 - 3 ≠ 0 := by
    by_contra h; push Not at h; have := Finset.sum_eq_zero (s := Finset.univ) (fun x _ => h x); omega
  obtain ⟨B0, hB0ne0⟩ := hexB0
  have hsp0 := Finset.add_sum_erase Finset.univ (fun x : W => Q.degree x - 3) (Finset.mem_univ B0)
  have hB0 : Q.degree B0 = 4 := by have := hge3 B0; omega
  have hrest3 : ∀ B : W, B ≠ B0 → Q.degree B = 3 := by
    intro B hne
    have hle := Finset.single_le_sum (f := fun x : W => Q.degree x - 3)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ B⟩)
    have := hge3 B; omega
  have hle4 : ∀ B : W, Q.degree B ≤ 4 := fun B => by
    by_cases h : B = B0
    · rw [h, hB0]
    · rw [hrest3 B h]; omega
  have htri_free : ∀ a b c : W, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a := by
    intro a b c hab hbc hca
    have hsub : ({a, b, c} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset (f := fun x : W => Q.degree x - 3) hsub
    rw [hex_sum, Finset.sum_insert (by simp [hab.ne, hca.ne.symm]),
      Finset.sum_insert (by simp [hbc.ne]), Finset.sum_singleton] at hs
    have := htri a b c hab hbc hca
    have := hge3 a; have := hge3 b; have := hge3 c; omega
  let N0 : Finset W := Q.neighborFinset B0
  let R : Finset W := Finset.univ \ insert B0 N0
  have hN0c : N0.card = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hB0]
  have hB0_nN0 : B0 ∉ N0 := fun h => Q.loopless.irrefl _ ((Q.mem_neighborFinset B0 B0).mp h)
  have hRc : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW,
      Finset.card_insert_of_notMem hB0_nN0, hN0c]
  have hN0_to_R : ∀ a ∈ N0, (Q.neighborFinset a ∩ R).card = 2 := by
    intro a ha
    have hBa := (Q.mem_neighborFinset B0 a).mp ha
    have ha3 := hrest3 a hBa.ne.symm
    have heq : Q.neighborFinset a ∩ R = Q.neighborFinset a \ {B0} := by
      ext w; simp only [R, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      refine ⟨fun ⟨haw, hwn⟩ => ⟨haw, fun h => hwn (Or.inl h)⟩, fun ⟨haw, hw0⟩ => ⟨haw, ?_⟩⟩
      intro h; rcases h with rfl | hwN0
      · exact hw0 rfl
      · exact htri_free B0 a w hBa haw ((Q.mem_neighborFinset B0 w).mp hwN0).symm
    rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ((Q.mem_neighborFinset a B0).mpr hBa.symm)),
      SimpleGraph.card_neighborFinset_eq_degree, ha3, Finset.card_singleton]
  have hsum_NR : ∑ r ∈ R, (Q.neighborFinset r ∩ N0).card = 8 := by
    have hdbl : ∑ r ∈ R, (Q.neighborFinset r ∩ N0).card = ∑ a ∈ N0, (Q.neighborFinset a ∩ R).card := by
      calc ∑ r ∈ R, (Q.neighborFinset r ∩ N0).card
          = ∑ r ∈ R, ∑ a ∈ N0, if Q.Adj r a then 1 else 0 := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, and_comm]
        _ = ∑ a ∈ N0, ∑ r ∈ R, if Q.Adj a r then 1 else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun r _ => by simp [SimpleGraph.adj_comm]))
        _ = ∑ a ∈ N0, (Q.neighborFinset a ∩ R).card := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext r; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hdbl, Finset.sum_congr rfl (fun a ha => hN0_to_R a ha), Finset.sum_const, hN0c]
    norm_num
  have hR_split : ∀ r ∈ R, (Q.neighborFinset r ∩ N0).card + (Q.neighborFinset r ∩ R).card = 3 := by
    intro r hr
    have hrne : r ≠ B0 := fun h => (Finset.mem_sdiff.mp hr).2 (by simp [h])
    have hdisj : Disjoint (Q.neighborFinset r ∩ N0) (Q.neighborFinset r ∩ R) :=
      Finset.disjoint_left.mpr (fun w h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp h1).2)))
    have hun : (Q.neighborFinset r ∩ N0) ∪ (Q.neighborFinset r ∩ R) = Q.neighborFinset r := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      refine ⟨fun h => h.elim And.left And.left, fun hrw => ?_⟩
      by_cases hwN0 : w ∈ N0
      · exact Or.inl ⟨hrw, hwN0⟩
      · right; refine ⟨hrw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩⟩
        rcases Finset.mem_insert.mp h with hw0 | hwN0'
        · exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert.mpr (Or.inr ((Q.mem_neighborFinset B0 r).mpr (hw0 ▸ hrw).symm)))
        · exact hwN0 hwN0'
    rw [← Finset.card_union_of_disjoint hdisj, hun, SimpleGraph.card_neighborFinset_eq_degree, hrest3 r hrne]
  have hsum_RR : ∑ r ∈ R, (Q.neighborFinset r ∩ R).card = 4 := by
    have htot : ∑ r ∈ R, ((Q.neighborFinset r ∩ N0).card + (Q.neighborFinset r ∩ R).card) = 12 := by
      rw [Finset.sum_congr rfl hR_split, Finset.sum_const, hRc]; norm_num
    rw [Finset.sum_add_distrib, hsum_NR] at htot; omega
  have hRdeg_le2 : ∀ r ∈ R, (Q.neighborFinset r ∩ R).card ≤ 2 := by
    intro r hr
    by_contra hge3'
    have h3 : (Q.neighborFinset r ∩ R).card = 3 := by
      have hsub : Q.neighborFinset r ∩ R ⊆ R.erase r := fun w hw =>
        Finset.mem_erase.mpr ⟨((Q.mem_neighborFinset r w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hr, hRc] at hc; omega
    have hge1 : ∀ w ∈ R.erase r, 1 ≤ (Q.neighborFinset w ∩ R).card := by
      intro w hw
      have heq : Q.neighborFinset r ∩ R = R.erase r :=
        Finset.eq_of_subset_of_card_le (fun u hu => Finset.mem_erase.mpr
          ⟨((Q.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1).ne.symm, (Finset.mem_inter.mp hu).2⟩)
          (by rw [Finset.card_erase_of_mem hr, hRc, h3])
      have hrw := (Q.mem_neighborFinset r w).mp (Finset.mem_inter.mp (heq.symm ▸ hw)).1
      exact Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset w r).mpr hrw.symm, hr⟩⟩
    have hsp := Finset.add_sum_erase R (fun x => (Q.neighborFinset x ∩ R).card) hr
    have hsum_er : 3 ≤ ∑ w ∈ R.erase r, (Q.neighborFinset w ∩ R).card := by
      calc 3 = ∑ _w ∈ R.erase r, 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem hr, hRc]; norm_num
        _ ≤ ∑ w ∈ R.erase r, (Q.neighborFinset w ∩ R).card := Finset.sum_le_sum hge1
    omega
  have hN0_nR : ∀ a ∈ N0, ∀ r ∈ R, a ≠ r := fun a ha r hr h =>
    (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert.mpr (Or.inr (h ▸ ha)))
  by_cases hdeg2 : ∃ x2 ∈ R, (Q.neighborFinset x2 ∩ R).card = 2
  · obtain ⟨x2, hx2R, hx2c⟩ := hdeg2
    obtain ⟨x1, x3, hx13, hx2eq⟩ := card_eq_two_elems hx2c
    have hx1_in : x1 ∈ Q.neighborFinset x2 ∩ R := hx2eq.symm ▸ Finset.mem_insert_self x1 {x3}
    have hx3_in : x3 ∈ Q.neighborFinset x2 ∩ R := hx2eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x3)
    have hx1R : x1 ∈ R := (Finset.mem_inter.mp hx1_in).2
    have hx3R : x3 ∈ R := (Finset.mem_inter.mp hx3_in).2
    have h21 : Q.Adj x2 x1 := (Q.mem_neighborFinset x2 x1).mp (Finset.mem_inter.mp hx1_in).1
    have h23 : Q.Adj x2 x3 := (Q.mem_neighborFinset x2 x3).mp (Finset.mem_inter.mp hx3_in).1
    have hx21 : x2 ≠ x1 := h21.ne
    have hx23 : x2 ≠ x3 := h23.ne
    have hrem : (R \ {x1, x2, x3}).card = 1 := by
      have hsub : ({x1, x2, x3} : Finset W) ⊆ R := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hRc,
        Finset.card_insert_of_notMem (by simp [hx21.symm, hx13]),
        Finset.card_pair hx23]
    obtain ⟨x4, hx4eq⟩ := Finset.card_eq_one.mp hrem
    have hx4R : x4 ∈ R := (Finset.mem_sdiff.mp (hx4eq.symm ▸ Finset.mem_singleton_self x4)).1
    have hx4n : x4 ≠ x1 ∧ x4 ≠ x2 ∧ x4 ≠ x3 := by
      have h := (Finset.mem_sdiff.mp (hx4eq.symm ▸ Finset.mem_singleton_self x4)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    have hReq : R = {x1, x2, x3, x4} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      · rw [hRc, Finset.card_insert_of_notMem (by simp [hx21.symm, hx13, hx4n.1.symm]),
          Finset.card_insert_of_notMem (by simp [hx23, hx4n.2.1.symm]),
          Finset.card_pair hx4n.2.2.symm]
    have hx1c : 1 ≤ (Q.neighborFinset x1 ∩ R).card :=
      Finset.card_pos.mpr ⟨x2, Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x1 x2).mpr h21.symm, hx2R⟩⟩
    have hx3c : 1 ≤ (Q.neighborFinset x3 ∩ R).card :=
      Finset.card_pos.mpr ⟨x2, Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x3 x2).mpr h23.symm, hx2R⟩⟩
    have hsum4 : (Q.neighborFinset x1 ∩ R).card + (Q.neighborFinset x2 ∩ R).card +
        (Q.neighborFinset x3 ∩ R).card + (Q.neighborFinset x4 ∩ R).card = 4 := by
      have h1 : ∑ r ∈ ({x1, x2, x3, x4} : Finset W), (Q.neighborFinset r ∩ R).card = 4 := by
        rw [← hReq, hsum_RR]
      rw [Finset.sum_insert (by simp [hx21.symm, hx13, hx4n.1.symm]),
        Finset.sum_insert (by simp [hx23, hx4n.2.1.symm]),
        Finset.sum_insert (by simp [hx4n.2.2.symm]), Finset.sum_singleton] at h1
      omega
    have hx1R1 : (Q.neighborFinset x1 ∩ R).card = 1 := by omega
    have hx3R1 : (Q.neighborFinset x3 ∩ R).card = 1 := by omega
    have hx4R0 : (Q.neighborFinset x4 ∩ R).card = 0 := by omega
    have hx2N1 : (Q.neighborFinset x2 ∩ N0).card = 1 := by have := hR_split x2 hx2R; omega
    obtain ⟨a1, ha1eq⟩ := Finset.card_eq_one.mp hx2N1
    have ha1N0 : a1 ∈ N0 := (Finset.mem_inter.mp (ha1eq.symm ▸ Finset.mem_singleton_self a1)).2
    have h2a1 : Q.Adj x2 a1 := (Q.mem_neighborFinset x2 a1).mp (Finset.mem_inter.mp (ha1eq.symm ▸ Finset.mem_singleton_self a1)).1
    have ha1_n1 : ¬ Q.Adj a1 x1 := fun h => htri_free x2 x1 a1 h21 h.symm h2a1.symm
    have ha1_n3 : ¬ Q.Adj a1 x3 := fun h => htri_free x2 x3 a1 h23 h.symm h2a1.symm
    have ha1_4 : Q.Adj a1 x4 := by
      have hsub : Q.neighborFinset a1 ∩ R ⊆ {x2, x4} := by
        intro w hw; obtain ⟨haw, hwR⟩ := Finset.mem_inter.mp hw
        have haw' := (Q.mem_neighborFinset a1 w).mp haw
        rw [hReq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
        rcases hwR with rfl | rfl | rfl | rfl
        · exact (ha1_n1 haw').elim
        · exact Or.inl rfl
        · exact (ha1_n3 haw').elim
        · exact Or.inr rfl
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hx4n.2.1.symm, hN0_to_R a1 ha1N0])
      exact (Q.mem_neighborFinset a1 x4).mp (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x4))).1
    let A' : Finset W := N0.erase a1
    have hA'c : A'.card = 3 := by rw [Finset.card_erase_of_mem ha1N0, hN0c]
    obtain ⟨a2, a3, a4, ha23, ha24, ha34, hA'eq⟩ := card_eq_three_elems hA'c
    have hA'_to_R' : ∀ a ∈ A', (({x1, x3, x4} : Finset W).filter (Q.Adj a)).card = 2 := by
      intro a ha
      have haN0 : a ∈ N0 := Finset.mem_of_mem_erase ha
      have hane1 : a ≠ a1 := (Finset.mem_erase.mp ha).1
      have hna2 : ¬ Q.Adj a x2 := fun h =>
        hane1 (Finset.mem_singleton.mp (ha1eq ▸ Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x2 a).mpr h.symm, haN0⟩))
      have heq : ({x1, x3, x4} : Finset W).filter (Q.Adj a) = Q.neighborFinset a ∩ R := by
        ext w; simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          hReq, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hw, haw⟩ => ⟨haw, ?_⟩, fun ⟨haw, hw⟩ => ⟨?_, haw⟩⟩
        · rcases hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rcases hw with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hna2 haw).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      rw [heq, hN0_to_R a haN0]
    have hx1_to_A' : (A'.filter (Q.Adj x1)).card = 2 := by
      have heq : A'.filter (Q.Adj x1) = Q.neighborFinset x1 ∩ N0 := by
        ext w; simp only [A', Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨⟨_, hwN0⟩, h1w⟩ => ⟨h1w, hwN0⟩, fun ⟨h1w, hwN0⟩ => ⟨⟨fun h => ha1_n1 (h ▸ h1w.symm), hwN0⟩, h1w⟩⟩
      rw [heq]; have := hR_split x1 hx1R; omega
    have hx3_to_A' : (A'.filter (Q.Adj x3)).card = 2 := by
      have heq : A'.filter (Q.Adj x3) = Q.neighborFinset x3 ∩ N0 := by
        ext w; simp only [A', Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨⟨_, hwN0⟩, h3w⟩ => ⟨h3w, hwN0⟩, fun ⟨h3w, hwN0⟩ => ⟨⟨fun h => ha1_n3 (h ▸ h3w.symm), hwN0⟩, h3w⟩⟩
      rw [heq]; have := hR_split x3 hx3R; omega
    have hx4_to_A' : (A'.filter (Q.Adj x4)).card = 2 := by
      have heq : A'.filter (Q.Adj x4) = (Q.neighborFinset x4 ∩ N0).erase a1 := by
        ext w; simp only [A', Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨⟨hne, hwN0⟩, h4w⟩ => ⟨hne, h4w, hwN0⟩, fun ⟨hne, h4w, hwN0⟩ => ⟨⟨hne, hwN0⟩, h4w⟩⟩
      have hm : a1 ∈ Q.neighborFinset x4 ∩ N0 := Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x4 a1).mpr ha1_4.symm, ha1N0⟩
      rw [heq, Finset.card_erase_of_mem hm]; have := hR_split x4 hx4R; omega
    have ha2A' : a2 ∈ A' := hA'eq ▸ by simp
    have ha3A' : a3 ∈ A' := hA'eq ▸ by simp
    have ha4A' : a4 ∈ A' := hA'eq ▸ by simp
    have ha2N0 : a2 ∈ N0 := Finset.mem_of_mem_erase ha2A'
    have ha3N0 : a3 ∈ N0 := Finset.mem_of_mem_erase ha3A'
    have ha4N0 : a4 ∈ N0 := Finset.mem_of_mem_erase ha4A'
    have hnd6 : [a2, a3, a4, x1, x3, x4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨ha23, ha24, hN0_nR a2 ha2N0 x1 hx1R, hN0_nR a2 ha2N0 x3 hx3R, hN0_nR a2 ha2N0 x4 hx4R⟩,
        ⟨ha34, hN0_nR a3 ha3N0 x1 hx1R, hN0_nR a3 ha3N0 x3 hx3R, hN0_nR a3 ha3N0 x4 hx4R⟩,
        ⟨hN0_nR a4 ha4N0 x1 hx1R, hN0_nR a4 ha4N0 x3 hx3R, hN0_nR a4 ha4N0 x4 hx4R⟩,
        ⟨hx13, hx4n.1.symm⟩, hx4n.2.2.symm⟩
    have hdeg3 : ∀ w : W, w ∈ N0 ∨ w ∈ R → Q.degree w = 3 := by
      intro w hw
      refine hrest3 w ?_
      rcases hw with hwN | hwR
      · exact ((Q.mem_neighborFinset B0 w).mp hwN).ne.symm
      · exact fun h => (Finset.mem_sdiff.mp hwR).2 (by simp [h])
    exact bip33_has_c6 Q hc6 hnd6
      (by rw [hdeg3 a2 (Or.inl ha2N0), hdeg3 a3 (Or.inl ha3N0), hdeg3 a4 (Or.inl ha4N0),
            hdeg3 x1 (Or.inr hx1R), hdeg3 x3 (Or.inr hx3R), hdeg3 x4 (Or.inr hx4R)]; omega)
      (le_of_eq (hA'_to_R' a2 ha2A').symm)
      (le_of_eq (hA'_to_R' a3 ha3A').symm)
      (le_of_eq (hA'_to_R' a4 ha4A').symm)
      (by rw [← hA'eq]; exact le_of_eq hx1_to_A'.symm)
      (by rw [← hA'eq]; exact le_of_eq hx3_to_A'.symm)
      (by rw [← hA'eq]; exact le_of_eq hx4_to_A'.symm)
  · -- Every r ∈ R has deg_R(r) = 1: matching x1 ~ x2 and x3 ~ x4!
    have hRdeg1 : ∀ r ∈ R, (Q.neighborFinset r ∩ R).card = 1 := by
      have hle1 : ∀ r ∈ R, (Q.neighborFinset r ∩ R).card ≤ 1 := by
        intro r hr
        have hle2 := hRdeg_le2 r hr
        by_contra h
        exact hdeg2 ⟨r, hr, by omega⟩
      intro r hr
      by_contra hne1
      have h0 : (Q.neighborFinset r ∩ R).card = 0 := by have := hle1 r hr; omega
      have hsp := Finset.add_sum_erase R (fun x => (Q.neighborFinset x ∩ R).card) hr
      have hsum_er : ∑ w ∈ R.erase r, (Q.neighborFinset w ∩ R).card ≤ 3 := by
        calc ∑ w ∈ R.erase r, (Q.neighborFinset w ∩ R).card
            ≤ ∑ _w ∈ R.erase r, 1 := Finset.sum_le_sum (fun w hw => hle1 w (Finset.mem_of_mem_erase hw))
          _ = 3 := by rw [Finset.sum_const, Finset.card_erase_of_mem hr, hRc]; norm_num
      omega
    obtain ⟨x1, hx1R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    obtain ⟨x2, hx2eq⟩ := Finset.card_eq_one.mp (hRdeg1 x1 hx1R)
    have hx2R : x2 ∈ R := (Finset.mem_inter.mp (hx2eq.symm ▸ Finset.mem_singleton_self x2)).2
    have h12 : Q.Adj x1 x2 := (Q.mem_neighborFinset x1 x2).mp (Finset.mem_inter.mp (hx2eq.symm ▸ Finset.mem_singleton_self x2)).1
    have hRrem : (R \ {x1, x2}).card = 2 := by
      have hsub : ({x1, x2} : Finset W) ⊆ R := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hRc, Finset.card_pair h12.ne]
    obtain ⟨x3, x4, hx34, hRrem_eq⟩ := card_eq_two_elems hRrem
    have hx3_in : x3 ∈ R \ {x1, x2} := hRrem_eq.symm ▸ Finset.mem_insert_self x3 {x4}
    have hx4_in : x4 ∈ R \ {x1, x2} := hRrem_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x4)
    have hx3R : x3 ∈ R := (Finset.mem_sdiff.mp hx3_in).1
    have hx4R : x4 ∈ R := (Finset.mem_sdiff.mp hx4_in).1
    have hx3n12 : x3 ≠ x1 ∧ x3 ≠ x2 := by
      have h := (Finset.mem_sdiff.mp hx3_in).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    have hx4n12 : x4 ≠ x1 ∧ x4 ≠ x2 := by
      have h := (Finset.mem_sdiff.mp hx4_in).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    have h34 : Q.Adj x3 x4 := by
      obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp (hRdeg1 x3 hx3R)
      have hwR : w ∈ R := (Finset.mem_inter.mp (hweq.symm ▸ Finset.mem_singleton_self w)).2
      have h3w : Q.Adj x3 w := (Q.mem_neighborFinset x3 w).mp (Finset.mem_inter.mp (hweq.symm ▸ Finset.mem_singleton_self w)).1
      have hw1 : w ≠ x1 := fun h => by
        have hx3m : x3 ∈ Q.neighborFinset x1 ∩ R := Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x1 x3).mpr (h ▸ h3w).symm, hx3R⟩
        rw [hx2eq, Finset.mem_singleton] at hx3m; exact hx3n12.2 hx3m
      have hw2 : w ≠ x2 := fun h => by
        have h21m : x1 ∈ Q.neighborFinset x2 ∩ R := Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x2 x1).mpr h12.symm, hx1R⟩
        have h23m : x3 ∈ Q.neighborFinset x2 ∩ R := Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x2 x3).mpr (h ▸ h3w).symm, hx3R⟩
        obtain ⟨u, hueq⟩ := Finset.card_eq_one.mp (hRdeg1 x2 hx2R)
        rw [hueq, Finset.mem_singleton] at h21m h23m
        exact hx3n12.1 (h23m.trans h21m.symm)
      have hwrem : w ∈ R \ {x1, x2} := Finset.mem_sdiff.mpr ⟨hwR, by simp [hw1, hw2]⟩
      rw [hRrem_eq, Finset.mem_insert, Finset.mem_singleton] at hwrem
      rcases hwrem with rfl | rfl
      · exact (Q.loopless.irrefl _ h3w).elim
      · exact h3w
    have hReq : R = {x1, x2, x3, x4} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      · rw [hRc, Finset.card_insert_of_notMem (by simp [h12.ne, hx3n12.1.symm, hx4n12.1.symm]),
          Finset.card_insert_of_notMem (by simp [hx3n12.2.symm, hx4n12.2.symm]),
          Finset.card_pair hx34]
    -- Every a ∈ N0 has 1 neighbor in {x1, x2} and 1 in {x3, x4}!
    have ha_pair : ∀ a ∈ N0, (Q.Adj a x1 ∨ Q.Adj a x2) ∧ (Q.Adj a x3 ∨ Q.Adj a x4) := by
      intro a ha
      obtain ⟨r1, r2, hr12, hreq⟩ := card_eq_two_elems (hN0_to_R a ha)
      have hr1_in : r1 ∈ Q.neighborFinset a ∩ R := hreq.symm ▸ Finset.mem_insert_self r1 {r2}
      have hr2_in : r2 ∈ Q.neighborFinset a ∩ R := hreq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r2)
      have hr1R : r1 ∈ R := (Finset.mem_inter.mp hr1_in).2
      have hr2R : r2 ∈ R := (Finset.mem_inter.mp hr2_in).2
      have har1 : Q.Adj a r1 := (Q.mem_neighborFinset a r1).mp (Finset.mem_inter.mp hr1_in).1
      have har2 : Q.Adj a r2 := (Q.mem_neighborFinset a r2).mp (Finset.mem_inter.mp hr2_in).1
      rw [hReq] at hr1R hr2R
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr1R hr2R
      rcases hr1R with rfl | rfl | rfl | rfl <;> rcases hr2R with rfl | rfl | rfl | rfl
      · exact (hr12 rfl).elim
      · exact (htri_free a _ _ har1 h12 har2.symm).elim
      · exact ⟨Or.inl har1, Or.inl har2⟩
      · exact ⟨Or.inl har1, Or.inr har2⟩
      · exact (htri_free a _ _ har1 h12.symm har2.symm).elim
      · exact (hr12 rfl).elim
      · exact ⟨Or.inr har1, Or.inl har2⟩
      · exact ⟨Or.inr har1, Or.inr har2⟩
      · exact ⟨Or.inl har2, Or.inl har1⟩
      · exact ⟨Or.inr har2, Or.inl har1⟩
      · exact (hr12 rfl).elim
      · exact (htri_free a _ _ har1 h34 har2.symm).elim
      · exact ⟨Or.inl har2, Or.inr har1⟩
      · exact ⟨Or.inr har2, Or.inr har1⟩
      · exact (htri_free a _ _ har1 h34.symm har2.symm).elim
      · exact (hr12 rfl).elim
    have hx1N0 : (Q.neighborFinset x1 ∩ N0).card = 2 := by have := hR_split x1 hx1R; have := hRdeg1 x1 hx1R; omega
    have hx2N0 : (Q.neighborFinset x2 ∩ N0).card = 2 := by have := hR_split x2 hx2R; have := hRdeg1 x2 hx2R; omega
    have hx3N0 : (Q.neighborFinset x3 ∩ N0).card = 2 := by have := hR_split x3 hx3R; have := hRdeg1 x3 hx3R; omega
    obtain ⟨a1, a2, ha12, hx1A⟩ := card_eq_two_elems hx1N0
    have ha1_in : a1 ∈ Q.neighborFinset x1 ∩ N0 := hx1A.symm ▸ Finset.mem_insert_self a1 {a2}
    have ha2_in : a2 ∈ Q.neighborFinset x1 ∩ N0 := hx1A.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2)
    have ha1N0 : a1 ∈ N0 := (Finset.mem_inter.mp ha1_in).2
    have ha2N0 : a2 ∈ N0 := (Finset.mem_inter.mp ha2_in).2
    have h1a1 : Q.Adj x1 a1 := (Q.mem_neighborFinset x1 a1).mp (Finset.mem_inter.mp ha1_in).1
    have h1a2 : Q.Adj x1 a2 := (Q.mem_neighborFinset x1 a2).mp (Finset.mem_inter.mp ha2_in).1
    have hN0rem : (N0 \ {a1, a2}).card = 2 := by
      have hsub : ({a1, a2} : Finset W) ⊆ N0 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hN0c, Finset.card_pair ha12]
    obtain ⟨a3, a4, ha34, hN0rem_eq⟩ := card_eq_two_elems hN0rem
    have ha3_in : a3 ∈ N0 \ {a1, a2} := hN0rem_eq.symm ▸ Finset.mem_insert_self a3 {a4}
    have ha4_in : a4 ∈ N0 \ {a1, a2} := hN0rem_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a4)
    have ha3N0 : a3 ∈ N0 := (Finset.mem_sdiff.mp ha3_in).1
    have ha4N0 : a4 ∈ N0 := (Finset.mem_sdiff.mp ha4_in).1
    have ha3n12 : a3 ≠ a1 ∧ a3 ≠ a2 := by
      have h := (Finset.mem_sdiff.mp ha3_in).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    have ha4n12 : a4 ≠ a1 ∧ a4 ≠ a2 := by
      have h := (Finset.mem_sdiff.mp ha4_in).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    have h2a3 : Q.Adj x2 a3 := by
      rcases (ha_pair a3 ha3N0).1 with h | h
      · exfalso
        have hm : a3 ∈ Q.neighborFinset x1 ∩ N0 := Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x1 a3).mpr h.symm, ha3N0⟩
        rw [hx1A, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> [exact ha3n12.1 rfl; exact ha3n12.2 rfl]
      · exact h.symm
    have h2a4 : Q.Adj x2 a4 := by
      rcases (ha_pair a4 ha4N0).1 with h | h
      · exfalso
        have hm : a4 ∈ Q.neighborFinset x1 ∩ N0 := Finset.mem_inter.mpr ⟨(Q.mem_neighborFinset x1 a4).mpr h.symm, ha4N0⟩
        rw [hx1A, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> [exact ha4n12.1 rfl; exact ha4n12.2 rfl]
      · exact h.symm
    have hdeg3 : ∀ w : W, w ∈ N0 ∨ w ∈ R → Q.degree w = 3 := fun w hw =>
      hrest3 w (hw.elim (fun h => ((Q.mem_neighborFinset B0 w).mp h).ne.symm)
        (fun h heq => (Finset.mem_sdiff.mp h).2 (by simp [heq])))
    -- Clean C4 elimination for y ∈ {x3, x4}:
    have hno_same_34 : ∀ y : W, y = x3 ∨ y = x4 → Q.Adj a1 y → ¬ Q.Adj a2 y := by
      intro y hy ha1y ha2y
      have hyR : y ∈ R := hy.elim (fun h => h ▸ hx3R) (fun h => h ▸ hx4R)
      have hx1ny : x1 ≠ y := hy.elim (fun h => h ▸ hx3n12.1.symm) (fun h => h ▸ hx4n12.1.symm)
      have h13 := hc4 a1 x1 a2 y ha12 hx1ny h1a1.symm h1a2 ha2y ha1y.symm
      rw [hdeg3 a1 (Or.inl ha1N0), hdeg3 x1 (Or.inr hx1R), hdeg3 a2 (Or.inl ha2N0), hdeg3 y (Or.inr hyR)] at h13
      omega
    have hno_same_34' : ∀ y : W, y = x3 ∨ y = x4 → Q.Adj a3 y → ¬ Q.Adj a4 y := by
      intro y hy ha3y ha4y
      have hyR : y ∈ R := hy.elim (fun h => h ▸ hx3R) (fun h => h ▸ hx4R)
      have hx2ny : x2 ≠ y := hy.elim (fun h => h ▸ hx3n12.2.symm) (fun h => h ▸ hx4n12.2.symm)
      have h13 := hc4 a3 x2 a4 y ha34 hx2ny h2a3.symm h2a4 ha4y ha3y.symm
      rw [hdeg3 a3 (Or.inl ha3N0), hdeg3 x2 (Or.inr hx2R), hdeg3 a4 (Or.inl ha4N0), hdeg3 y (Or.inr hyR)] at h13
      omega
    -- So exactly one of {a1, a2} connects to x3 (call it u1) and one of {a3, a4} connects to x3 (call it u3),
    -- while the OTHER of {a3, a4} (call it u4) still connects to x2 and B0!
    -- Wait: [B0, u1, x3, u3, x2, u4] is ALWAYS a C6!
    have hex_u1 : ∃ u1 ∈ N0, (u1 = a1 ∨ u1 = a2) ∧ Q.Adj u1 x3 := by
      rcases (ha_pair a1 ha1N0).2 with h1 | h1
      · exact ⟨a1, ha1N0, Or.inl rfl, h1⟩
      · rcases (ha_pair a2 ha2N0).2 with h2 | h2
        · exact ⟨a2, ha2N0, Or.inr rfl, h2⟩
        · exact (hno_same_34 x4 (Or.inr rfl) h1 h2).elim
    have hex_u34 : ∃ u3 u4 : W, u3 ∈ N0 ∧ u4 ∈ N0 ∧ u3 ≠ u4 ∧
        (u3 = a3 ∨ u3 = a4) ∧ (u4 = a3 ∨ u4 = a4) ∧
        Q.Adj u3 x3 ∧ Q.Adj x2 u3 ∧ Q.Adj x2 u4 := by
      rcases (ha_pair a3 ha3N0).2 with h3 | h3
      · exact ⟨a3, a4, ha3N0, ha4N0, ha34, Or.inl rfl, Or.inr rfl, h3, h2a3, h2a4⟩
      · rcases (ha_pair a4 ha4N0).2 with h4 | h4
        · exact ⟨a4, a3, ha4N0, ha3N0, ha34.symm, Or.inr rfl, Or.inl rfl, h4, h2a4, h2a3⟩
        · exact (hno_same_34' x4 (Or.inr rfl) h3 h4).elim
    obtain ⟨u1, hu1N0, hu1_12, hu1x3⟩ := hex_u1
    obtain ⟨u3, u4, hu3N0, hu4N0, hu34, hu3_34, hu4_34, hu3x3, hx2u3, hx2u4⟩ := hex_u34
    have hu13 : u1 ≠ u3 := by
      rcases hu1_12 with rfl | rfl <;> rcases hu3_34 with rfl | rfl
      · exact ha3n12.1.symm
      · exact ha4n12.1.symm
      · exact ha3n12.2.symm
      · exact ha4n12.2.symm
    have hu14 : u1 ≠ u4 := by
      rcases hu1_12 with rfl | rfl <;> rcases hu4_34 with rfl | rfl
      · exact ha3n12.1.symm
      · exact ha4n12.1.symm
      · exact ha3n12.2.symm
      · exact ha4n12.2.symm
    have hB0_nR : ∀ r ∈ R, B0 ≠ r := fun r hr h => (Finset.mem_sdiff.mp hr).2 (by simp [h])
    have hB0_nN : ∀ a ∈ N0, B0 ≠ a := fun a ha h => hB0_nN0 (h ▸ ha)
    have hnd6 : [B0, u1, x3, u3, x2, u4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hB0_nN u1 hu1N0, hB0_nR x3 hx3R, hB0_nN u3 hu3N0, hB0_nR x2 hx2R, hB0_nN u4 hu4N0⟩,
        ⟨hN0_nR u1 hu1N0 x3 hx3R, hu13, hN0_nR u1 hu1N0 x2 hx2R, hu14⟩,
        ⟨(hN0_nR u3 hu3N0 x3 hx3R).symm, hx3n12.2, (hN0_nR u4 hu4N0 x3 hx3R).symm⟩,
        ⟨hN0_nR u3 hu3N0 x2 hx2R, hu34⟩, (hN0_nR u4 hu4N0 x2 hx2R).symm⟩
    have h23 := deg_sum_c6_ge_23 Q hc6 hnd6
      ((Q.mem_neighborFinset B0 u1).mp hu1N0) hu1x3 hu3x3.symm hx2u3.symm hx2u4
      ((Q.mem_neighborFinset B0 u4).mp hu4N0).symm
    rw [hB0, hdeg3 u1 (Or.inl hu1N0), hdeg3 x3 (Or.inr hx3R), hdeg3 u3 (Or.inl hu3N0),
      hdeg3 x2 (Or.inr hx2R), hdeg3 u4 (Or.inl hu4N0)] at h23
    omega

/-- Main theorem: any non-cubic claw-free Erdős 64 quotient satisfies `30 ≤ |V|`. -/
theorem clawfree_noncubic_order_ge_30
    {V W : Type} [Fintype V] [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hmin : 3 ≤ Q.minDegree)
    (hW6 : 6 ≤ Fintype.card W)
    (hV27 : 27 ≤ Fintype.card V)
    (horder : Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card)
    (hcard_ge : 3 * Fintype.card W + 2 ≤ Fintype.card V)
    (htri : ∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
      12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃)
    (hc4 : ∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
      Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
      13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄)
    (hc6 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val))
    (hc7 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 7 →
      24 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val)) :
    30 ≤ Fintype.card V := by
  by_contra hlt
  have hcases : (Fintype.card W = 7 ∧ Q.edgeFinset.card = 12) ∨
      (Fintype.card W = 8 ∧ Q.edgeFinset.card = 13) ∨
      (Fintype.card W = 9 ∧ Q.edgeFinset.card = 14) := by omega
  rcases hcases with ⟨hW, hE⟩ | ⟨hW, hE⟩ | ⟨hW, hE⟩
  · exact no_W7_E12 Q hmin hW hE htri hc4 hc6
  · exact no_W8_E13 Q hmin hW hE htri hc6 hc7
  · exact no_W9_E14 Q hmin hW hE htri hc4 hc6

end W3ClawFreeOrder30


namespace W3ClawFreeDiam

open scoped Classical

private lemma deg4_edge_in_tri {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {x p : V} (hx4 : G.degree x = 4) (hxp : G.Adj x p) :
    ∃ t : V, G.Adj x t ∧ G.Adj p t := by
  by_contra hnotri
  push Not at hnotri
  have hS : (G.neighborFinset x \ {p}).card = 3 := by
    have hm : p ∈ G.neighborFinset x := (G.mem_neighborFinset x p).mpr hxp
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm),
      SimpleGraph.card_neighborFinset_eq_degree, hx4, Finset.card_singleton]
  obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp hS
  have ha_in : a ∈ G.neighborFinset x \ {p} := heq.symm ▸ Finset.mem_insert_self a {b, c}
  have hb_in : b ∈ G.neighborFinset x \ {p} := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})
  have hc_in : c ∈ G.neighborFinset x \ {p} := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (Finset.mem_sdiff.mp ha_in).1
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (Finset.mem_sdiff.mp hb_in).1
  have hxc : G.Adj x c := (G.mem_neighborFinset x c).mp (Finset.mem_sdiff.mp hc_in).1
  have hap : a ≠ p := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha_in).2
  have hbp : b ≠ p := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hb_in).2
  have hcp : c ≠ p := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hc_in).2
  have hpa : ¬ G.Adj p a := hnotri a hxa
  have hpb : ¬ G.Adj p b := hnotri b hxb
  have hpc : ¬ G.Adj p c := hnotri c hxc
  have h1 : G.Adj a b := by
    rcases hcf x p a b hxp hxa hxb hap.symm hab hbp.symm with h | h | h
    · exact (hpa h).elim
    · exact h
    · exact (hpb h).elim
  have h2 : G.Adj b c := by
    rcases hcf x p b c hxp hxb hxc hbp.symm hbc hcp.symm with h | h | h
    · exact (hpb h).elim
    · exact h
    · exact (hpc h).elim
  let w : G.Walk x x := .cons hxa (.cons h1 (.cons h2 (.cons hxc.symm .nil)))
  have hcyc : w.IsCycle := by
    have hxa_ne : x ≠ a := hxa.ne
    have hxb_ne : x ≠ b := hxb.ne
    have hxc_ne : x ≠ c := hxc.ne
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
    · simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
      tauto
    · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]
      tauto
  exact hno4 x w hcyc rfl

private lemma deg3_unique_tri {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {x : V} (hx3 : G.degree x = 3) :
    ∃ a b u : V, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧
      G.neighborFinset x = {a, b, u} ∧
      G.Adj a b ∧ ¬ G.Adj a u ∧ ¬ G.Adj b u := by
  have hcard : (G.neighborFinset x).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hx3]
  obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp hcard
  have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (heq.symm ▸ Finset.mem_insert_self a {b, c})
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))
  have hxc : G.Adj x c := (G.mem_neighborFinset x c).mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
  have hno_path3 : ∀ p q r : V, p ≠ q → p ≠ r → q ≠ r →
      G.Adj x p → G.Adj x q → G.Adj x r → G.Adj p q → ¬ G.Adj q r := by
    intro p q r hpq hpr hqr hxp hxq hxr h1 h2
    let w : G.Walk x x := .cons hxp (.cons h1 (.cons h2 (.cons hxr.symm .nil)))
    have hcyc : w.IsCycle := by
      have hx1 : x ≠ p := hxp.ne; have hx2 : x ≠ q := hxq.ne; have hx3' : x ≠ r := hxr.ne
      refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
      · simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
        tauto
      · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, not_false_eq_true, and_true]
        tauto
    exact hno4 x w hcyc rfl
  rcases hcf x a b c hxa hxb hxc hab hbc hac with h | h | h
  · exact ⟨a, b, c, hab, hac, hbc, heq, h,
      fun h' => hno_path3 b a c hab.symm hbc hac hxb hxa hxc h.symm h',
      fun h' => hno_path3 a b c hab hac hbc hxa hxb hxc h h'⟩
  · exact ⟨b, c, a, hbc, hab.symm, hac.symm, by rw [heq]; ext w; simp [or_comm, or_left_comm], h,
      fun h' => hno_path3 c b a hbc.symm hac.symm hab.symm hxc hxb hxa h.symm h',
      fun h' => hno_path3 b c a hbc hab.symm hac.symm hxb hxc hxa h h'⟩
  · exact ⟨a, c, b, hac, hab, hbc.symm, by rw [heq]; ext w; simp [or_comm], h,
      fun h' => hno_path3 c a b hac.symm hbc.symm hab hxc hxa hxb h.symm h',
      fun h' => hno_path3 a c b hac hab hbc.symm hxa hxc hxb h h'⟩

/-- Every deg-3 vertex in a claw-free `{C4}`-free graph with `deg ∈ {3,4}` and `23 ≤ |V|` has eccentricity ≥ 4. -/
theorem clawfree_diam_ge_4 {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 3 ∨ G.degree v = 4)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    (hV : 23 ≤ Fintype.card V)
    (v0 : V) (hv0 : G.degree v0 = 3) :
    ∃ u : V, ∀ p : G.Walk v0 u, 4 ≤ p.length := by
  let B : ℕ → Finset V := fun k =>
    Finset.univ.filter (fun w : V => ∃ p : G.Walk v0 w, p.length ≤ k)
  have hB0 : (B 0).card = 1 := by
    have heq : B 0 = {v0} := by
      ext w; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨p, hp⟩; cases p with | nil => rfl | cons _ _ => simp at hp
      · rintro rfl; exact ⟨.nil, le_rfl⟩
    rw [heq, Finset.card_singleton]
  have hBmono : ∀ k, B k ⊆ B (k + 1) := by
    intro k w hw
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩
  have hN1_sub : B 1 \ B 0 ⊆ G.neighborFinset v0 := by
    intro w hw
    obtain ⟨hw1, hw0⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw1).2
    cases p with
    | nil => exact (hw0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .nil, le_rfl⟩)).elim
    | @cons _ y _ hvy q =>
      cases q with
      | nil => exact (G.mem_neighborFinset v0 w).mpr hvy
      | cons _ _ => simp at hp
  have hS1 : (B 1 \ B 0).card ≤ 3 := by
    have := Finset.card_le_card hN1_sub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv0] at this; exact this
  -- Every x ∈ B (k+1) \ B k (k ≥ 0) has at most 2 neighbors outside B (k+1)!
  have hstep_deg : ∀ k : ℕ, ∀ x ∈ B (k + 1) \ B k,
      (G.neighborFinset x \ B (k + 1)).card ≤ 2 := by
    intro k x hx
    obtain ⟨hx1, hxk⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hx1).2
    have hpen : ∃ y ∈ B k, G.Adj y x := by
      have hplen : p.length = k + 1 := by
        by_contra hne
        exact hxk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)
      cases hr : p.reverse with
      | nil =>
        have : p.reverse.length = 0 := by rw [hr]; rfl
        rw [SimpleGraph.Walk.length_reverse] at this; omega
      | @cons _ y _ hxy q =>
        have hql : q.length = k := by
          have : p.reverse.length = q.length + 1 := by rw [hr]; rfl
          rw [SimpleGraph.Walk.length_reverse] at this; omega
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.reverse,
          by rw [SimpleGraph.Walk.length_reverse]; omega⟩, hxy.symm⟩
    obtain ⟨y, hyk, hyx⟩ := hpen
    have hy1 : y ∈ B (k + 1) := hBmono k hyk
    rcases hdeg x with hx3 | hx4
    · have hm : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hyx.symm
      have hsub : G.neighborFinset x \ B (k + 1) ⊆ G.neighborFinset x \ {y} :=
        Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hy1)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm),
        SimpleGraph.card_neighborFinset_eq_degree, hx3, Finset.card_singleton] at hc
      exact hc
    · obtain ⟨t, hxt, hyt⟩ := deg4_edge_in_tri G hcf hno4 hx4 hyx.symm
      have ht1 : t ∈ B (k + 1) := by
        obtain ⟨py, hpy⟩ := (Finset.mem_filter.mp hyk).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, py.concat hyt, by rw [SimpleGraph.Walk.length_concat]; omega⟩
      have hsub : G.neighborFinset x \ B (k + 1) ⊆ G.neighborFinset x \ {y, t} := by
        refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) ?_
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hyt_sub : ({y, t} : Finset V) ⊆ G.neighborFinset x := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · exact h ▸ (G.mem_neighborFinset x y).mpr hyx.symm
        · exact h ▸ (G.mem_neighborFinset x t).mpr hxt
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hyt_sub, SimpleGraph.card_neighborFinset_eq_degree, hx4,
        Finset.card_pair hyt.ne] at hc
      exact hc
  -- Every z ∈ B (k+2) \ B (k+1) lies in G.neighborFinset x \ B (k+1) for some x ∈ B (k+1) \ B k!
  have hstep_card : ∀ k : ℕ, (B (k + 2) \ B (k + 1)).card ≤ 2 * (B (k + 1) \ B k).card := by
    intro k
    have hsub : B (k + 2) \ B (k + 1) ⊆ (B (k + 1) \ B k).biUnion (fun x => G.neighborFinset x \ B (k + 1)) := by
      intro z hz
      obtain ⟨hz2, hz1⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hz2).2
      have hplen : p.length = k + 2 := by
        by_contra hne
        exact hz1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)
      -- reverse p to peel off the last edge!
      cases hr : p.reverse with
      | nil =>
        have : p.reverse.length = 0 := by rw [hr]; rfl
        rw [SimpleGraph.Walk.length_reverse] at this; omega
      | @cons _ x _ hzx q =>
        have hql : q.length = k + 1 := by
          have : p.reverse.length = q.length + 1 := by rw [hr]; rfl
          rw [SimpleGraph.Walk.length_reverse] at this; omega
        have hx1 : x ∈ B (k + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩
        have hxk : x ∉ B k := by
          intro hx0
          obtain ⟨px, hpx⟩ := (Finset.mem_filter.mp hx0).2
          exact hz1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, px.concat hzx.symm, by rw [SimpleGraph.Walk.length_concat]; omega⟩)
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx1, hxk⟩,
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x z).mpr hzx.symm, hz1⟩⟩
    calc (B (k + 2) \ B (k + 1)).card
        ≤ ((B (k + 1) \ B k).biUnion (fun x => G.neighborFinset x \ B (k + 1))).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ B (k + 1) \ B k, (G.neighborFinset x \ B (k + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ B (k + 1) \ B k, 2 := Finset.sum_le_sum (fun x hx => hstep_deg k x hx)
      _ = 2 * (B (k + 1) \ B k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS2 : (B 2 \ B 1).card ≤ 6 := by
    have h : (B 2 \ B 1).card ≤ 2 * (B 1 \ B 0).card := hstep_card 0
    omega
  have hS3 : (B 3 \ B 2).card ≤ 12 := by
    have h : (B 3 \ B 2).card ≤ 2 * (B 2 \ B 1).card := hstep_card 1
    omega
  have hB_add : ∀ k, (B (k + 1)).card = (B k).card + (B (k + 1) \ B k).card := by
    intro k
    have := Finset.card_sdiff_add_card_eq_card (hBmono k)
    omega
  have hB3 : (B 3).card ≤ 22 := by
    have h0 : (B 1).card = (B 0).card + (B 1 \ B 0).card := hB_add 0
    have h1 : (B 2).card = (B 1).card + (B 2 \ B 1).card := hB_add 1
    have h2 : (B 3).card = (B 2).card + (B 3 \ B 2).card := hB_add 2
    omega
  have hex : (Finset.univ \ B 3).card > 0 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hex
  have hu3 : u ∉ B 3 := (Finset.mem_sdiff.mp hu).2
  refine ⟨u, fun p => ?_⟩
  by_contra hlt
  exact hu3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)

/-- Every vertex in a cubic claw-free `{C4}`-free graph with `155 ≤ |V|` has eccentricity ≥ 10. -/
theorem clawfree_cubic_diam_ge_10 {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : ∀ v : V, G.degree v = 3)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    (hV : 155 ≤ Fintype.card V)
    (v0 : V) :
    ∃ u : V, ∀ p : G.Walk v0 u, 10 ≤ p.length := by
  let B : ℕ → Finset V := fun k =>
    Finset.univ.filter (fun w : V => ∃ p : G.Walk v0 w, p.length ≤ k)
  let S : ℕ → Finset V := fun k => B (k + 1) \ B k
  let T : ℕ → Finset V := fun k =>
    (S k).filter (fun x => ∃ y ∈ B k, G.Adj y x ∧ ∃ t : V, G.Adj y t ∧ G.Adj x t)
  let U : ℕ → Finset V := fun k =>
    (S k).filter (fun x => ¬ ∃ y ∈ B k, G.Adj y x ∧ ∃ t : V, G.Adj y t ∧ G.Adj x t)
  have hB0 : (B 0).card = 1 := by
    have heq : B 0 = {v0} := by
      ext w; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨p, hp⟩; cases p with | nil => rfl | cons _ _ => simp at hp
      · rintro rfl; exact ⟨.nil, le_rfl⟩
    rw [heq, Finset.card_singleton]
  have hBmono : ∀ k, B k ⊆ B (k + 1) := by
    intro k w hw
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩
  have hS_split : ∀ k, (S k).card = (T k).card + (U k).card := fun k =>
    (Finset.card_filter_add_card_filter_not _).symm
  -- Base case k = 0: S 0 = N(v0) = {a, b, u} with a ~ b, so |T 0| ≤ 2 and |U 0| ≤ 1!
  have hbase : (T 0).card ≤ 2 ∧ (U 0).card ≤ 1 := by
    obtain ⟨a, b, u, hab, hau, hbu, hNv0, hab_adj, hnau, hnbu⟩ := deg3_unique_tri G hcf hno4 (hcub v0)
    have hS0_sub : S 0 ⊆ {a, b, u} := by
      intro w hw
      obtain ⟨hw1, hw0⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw1).2
      cases p with
      | nil => exact (hw0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .nil, le_rfl⟩)).elim
      | @cons _ y _ hvy q =>
        cases q with
        | nil => exact hNv0 ▸ (G.mem_neighborFinset v0 w).mpr hvy
        | cons _ _ => simp at hp
    have hu_notT : u ∉ T 0 := by
      intro huT
      obtain ⟨_, y, hy0, hyu, t, hyt, hut⟩ := Finset.mem_filter.mp huT
      have hy_eq : y = v0 := by
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hy0).2
        cases p with | nil => rfl | cons _ _ => simp at hp
      have ht_mem : t ∈ ({a, b, u} : Finset V) := hNv0 ▸ (G.mem_neighborFinset v0 t).mpr (hy_eq ▸ hyt)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
      rcases ht_mem with rfl | rfl | rfl
      · exact hnau hut.symm
      · exact hnbu hut.symm
      · exact G.loopless.irrefl _ hut
    have hT0_sub : T 0 ⊆ {a, b} := by
      intro w hw
      have hw3 := hS0_sub (Finset.mem_filter.mp hw).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw3 ⊢
      rcases hw3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hu_notT hw).elim
    have hU0_sub : U 0 ⊆ {u} := by
      intro w hw
      obtain ⟨hwS, hnot⟩ := Finset.mem_filter.mp hw
      have hw3 := hS0_sub hwS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw3 ⊢
      have hv0_in : v0 ∈ B 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .nil, le_rfl⟩
      have hva : G.Adj v0 a := (G.mem_neighborFinset v0 a).mp (hNv0.symm ▸ Finset.mem_insert_self a {b, u})
      have hvb : G.Adj v0 b := (G.mem_neighborFinset v0 b).mp (hNv0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {u}))
      rcases hw3 with rfl | rfl | rfl
      · exact (hnot ⟨v0, hv0_in, hva, b, hvb, hab_adj⟩).elim
      · exact (hnot ⟨v0, hv0_in, hvb, a, hva, hab_adj.symm⟩).elim
      · rfl
    exact ⟨le_trans (Finset.card_le_card hT0_sub) Finset.card_le_two,
      le_trans (Finset.card_le_card hU0_sub) (by simp)⟩
  -- Inductive step: |T (k+1)| ≤ 2 * |U k| and |U (k+1)| ≤ |T k|!
  have hstep_rec : ∀ k : ℕ, (T (k + 1)).card ≤ 2 * (U k).card ∧ (U (k + 1)).card ≤ (T k).card := by
    intro k
    have hparent : ∀ z ∈ S (k + 1), ∃ x ∈ S k, G.Adj x z := by
      intro z hz
      obtain ⟨hz2, hz1⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hz2).2
      have hplen : p.length = k + 2 := by
        by_contra hne; exact hz1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)
      cases hr : p.reverse with
      | nil =>
        have : p.reverse.length = 0 := by rw [hr]; rfl
        rw [SimpleGraph.Walk.length_reverse] at this; omega
      | @cons _ x _ hzx q =>
        have hql : q.length = k + 1 := by
          have : p.reverse.length = q.length + 1 := by rw [hr]; rfl
          rw [SimpleGraph.Walk.length_reverse] at this; omega
        have hx1 : x ∈ B (k + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩
        have hxk : x ∉ B k := fun hx0 => by
          obtain ⟨px, hpx⟩ := (Finset.mem_filter.mp hx0).2
          exact hz1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, px.concat hzx.symm, by rw [SimpleGraph.Walk.length_concat]; omega⟩)
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hx1, hxk⟩, hzx.symm⟩
    -- Key structural facts for x ∈ T k vs x ∈ U k:
    -- 1. If x ∈ T k, x has at most 1 neighbor outside B (k+1), and ANY neighbor z of x outside B (k+1) has NO triangle with x!
    have hT_out : ∀ x ∈ T k, (G.neighborFinset x \ B (k + 1)).card ≤ 1 ∧
        ∀ z ∈ G.neighborFinset x \ B (k + 1), ∀ t : V, ¬ (G.Adj x t ∧ G.Adj z t) := by
      intro x hx
      obtain ⟨hxS, y, hyk, hyx, t0, hyt0, hxt0⟩ := Finset.mem_filter.mp hx
      have hy1 : y ∈ B (k + 1) := hBmono k hyk
      have ht0_1 : t0 ∈ B (k + 1) := by
        obtain ⟨py, hpy⟩ := (Finset.mem_filter.mp hyk).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, py.concat hyt0, by rw [SimpleGraph.Walk.length_concat]; omega⟩
      have hyt0_sub : ({y, t0} : Finset V) ⊆ G.neighborFinset x := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h
        · exact h ▸ (G.mem_neighborFinset x y).mpr hyx.symm
        · exact h ▸ (G.mem_neighborFinset x t0).mpr hxt0
      have hsub : G.neighborFinset x \ B (k + 1) ⊆ G.neighborFinset x \ {y, t0} := by
        refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) ?_
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hc1 : (G.neighborFinset x \ B (k + 1)).card ≤ 1 := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hyt0_sub, SimpleGraph.card_neighborFinset_eq_degree,
          hcub x, Finset.card_pair hyt0.ne] at hc
        exact hc
      refine ⟨hc1, fun z hz t ⟨hxt, hzt⟩ => ?_⟩
      obtain ⟨hzN, hzB⟩ := Finset.mem_sdiff.mp hz
      have hxz := (G.mem_neighborFinset x z).mp hzN
      obtain ⟨a, b, u, hab, hau, hbu, hNx, hab_adj, hnau, hnbu⟩ := deg3_unique_tri G hcf hno4 (hcub x)
      have hy_m : y ∈ ({a, b, u} : Finset V) := hNx ▸ (G.mem_neighborFinset x y).mpr hyx.symm
      have ht0_m : t0 ∈ ({a, b, u} : Finset V) := hNx ▸ (G.mem_neighborFinset x t0).mpr hxt0
      have hz_m : z ∈ ({a, b, u} : Finset V) := hNx ▸ hzN
      have ht_m : t ∈ ({a, b, u} : Finset V) := hNx ▸ (G.mem_neighborFinset x t).mpr hxt
      -- Since y ~ t0 and z ∉ {y, t0}, z must be u, so z is not adjacent to a or b!
      have hzy : z ≠ y := fun h => hzB (h ▸ hy1)
      have hzt0 : z ≠ t0 := fun h => hzB (h ▸ ht0_1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_m ht0_m hz_m ht_m
      rcases hy_m with rfl | rfl | rfl <;> rcases ht0_m with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hyt0
      · rcases hz_m with rfl | rfl | rfl
        · exact hzy rfl
        · exact hzt0 rfl
        · rcases ht_m with rfl | rfl | rfl
          · exact hnau hzt.symm
          · exact hnbu hzt.symm
          · exact G.loopless.irrefl _ hzt
      · exact hnau hyt0
      · rcases hz_m with rfl | rfl | rfl
        · exact hzt0 rfl
        · exact hzy rfl
        · rcases ht_m with rfl | rfl | rfl
          · exact hnau hzt.symm
          · exact hnbu hzt.symm
          · exact G.loopless.irrefl _ hzt
      · exact G.loopless.irrefl _ hyt0
      · exact hnbu hyt0
      · exact hnau hyt0.symm
      · exact hnbu hyt0.symm
      · exact G.loopless.irrefl _ hyt0
    -- 2. If x ∈ U k, x has at most 2 neighbors outside B (k+1), and EVERY neighbor z of x outside B (k+1) IS in a triangle with x!
    have hU_out : ∀ x ∈ U k, (G.neighborFinset x \ B (k + 1)).card ≤ 2 ∧
        ∀ z ∈ G.neighborFinset x \ B (k + 1), ∃ t : V, G.Adj x t ∧ G.Adj z t := by
      intro x hx
      obtain ⟨hxS, hnot⟩ := Finset.mem_filter.mp hx
      have hpx : ∃ y ∈ B k, G.Adj y x := by
        obtain ⟨hx1, hxk⟩ := Finset.mem_sdiff.mp hxS
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hx1).2
        have hplen : p.length = k + 1 := by
          by_contra hne; exact hxk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)
        cases hr : p.reverse with
        | nil =>
          have : p.reverse.length = 0 := by rw [hr]; rfl
          rw [SimpleGraph.Walk.length_reverse] at this; omega
        | @cons _ y _ hxy q =>
          have hql : q.length = k := by
            have : p.reverse.length = q.length + 1 := by rw [hr]; rfl
            rw [SimpleGraph.Walk.length_reverse] at this; omega
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩, hxy.symm⟩
      obtain ⟨y, hyk, hyx⟩ := hpx
      have hy1 : y ∈ B (k + 1) := hBmono k hyk
      have hc2 : (G.neighborFinset x \ B (k + 1)).card ≤ 2 := by
        have hsub : G.neighborFinset x \ B (k + 1) ⊆ G.neighborFinset x \ {y} :=
          Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hy1)
        have hm : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hyx.symm
        have hc := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm),
          SimpleGraph.card_neighborFinset_eq_degree, hcub x, Finset.card_singleton] at hc
        exact hc
      refine ⟨hc2, fun z hz => ?_⟩
      obtain ⟨hzN, hzB⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨a, b, u, hab, hau, hbu, hNx, hab_adj, hnau, hnbu⟩ := deg3_unique_tri G hcf hno4 (hcub x)
      have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (hNx.symm ▸ Finset.mem_insert_self a {b, u})
      have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (hNx.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {u}))
      have hy_m : y ∈ ({a, b, u} : Finset V) := hNx ▸ (G.mem_neighborFinset x y).mpr hyx.symm
      have hz_m : z ∈ ({a, b, u} : Finset V) := hNx ▸ hzN
      have hzy : z ≠ y := fun h => hzB (h ▸ hy1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_m hz_m
      have hyu : y = u := by
        rcases hy_m with h | h | h
        · exact (hnot ⟨a, h ▸ hyk, h ▸ hyx, b, hab_adj, hxb⟩).elim
        · exact (hnot ⟨b, h ▸ hyk, h ▸ hyx, a, hab_adj.symm, hxa⟩).elim
        · exact h
      subst hyu
      rcases hz_m with rfl | rfl | rfl
      · exact ⟨b, hxb, hab_adj⟩
      · exact ⟨a, hxa, hab_adj.symm⟩
      · exact (hzy rfl).elim
    -- Now bound T (k+1) and U (k+1)!
    have hTsub : T (k + 1) ⊆ (U k).biUnion (fun x => G.neighborFinset x \ B (k + 1)) := by
      intro z hz
      obtain ⟨hzS, x, hx1, hxz, t, hxt, hzt⟩ := Finset.mem_filter.mp hz
      have hzB : z ∉ B (k + 1) := (Finset.mem_sdiff.mp hzS).2
      have hxk : x ∉ B k := fun hx0 => by
        obtain ⟨px, hpx⟩ := (Finset.mem_filter.mp hx0).2
        exact hzB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, px.concat hxz, by rw [SimpleGraph.Walk.length_concat]; omega⟩)
      have hxS : x ∈ S k := Finset.mem_sdiff.mpr ⟨hx1, hxk⟩
      have hxU : x ∈ U k := by
        by_contra hnotU
        have hxT : x ∈ T k := by
          simp only [U, Finset.mem_filter, not_and, Classical.not_not] at hnotU
          exact Finset.mem_filter.mpr ⟨hxS, hnotU hxS⟩
        exact (hT_out x hxT).2 z (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hzB⟩) t ⟨hxt, hzt⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hzB⟩⟩
    have hUsub : U (k + 1) ⊆ (T k).biUnion (fun x => G.neighborFinset x \ B (k + 1)) := by
      intro z hz
      obtain ⟨hzS, hnot⟩ := Finset.mem_filter.mp hz
      have hzB : z ∉ B (k + 1) := (Finset.mem_sdiff.mp hzS).2
      obtain ⟨x, hxS, hxz⟩ := hparent z hzS
      have hx1 : x ∈ B (k + 1) := (Finset.mem_sdiff.mp hxS).1
      have hxT : x ∈ T k := by
        by_contra hnotT
        have hxU : x ∈ U k := Finset.mem_filter.mpr ⟨hxS, fun h => hnotT (Finset.mem_filter.mpr ⟨hxS, h⟩)⟩
        obtain ⟨t, hxt, hzt⟩ := (hU_out x hxU).2 z (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hzB⟩)
        exact hnot ⟨x, hx1, hxz, t, hxt, hzt⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hzB⟩⟩
    constructor
    · calc (T (k + 1)).card
          ≤ ((U k).biUnion (fun x => G.neighborFinset x \ B (k + 1))).card := Finset.card_le_card hTsub
        _ ≤ ∑ x ∈ U k, (G.neighborFinset x \ B (k + 1)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ U k, 2 := Finset.sum_le_sum (fun x hx => (hU_out x hx).1)
        _ = 2 * (U k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · calc (U (k + 1)).card
          ≤ ((T k).biUnion (fun x => G.neighborFinset x \ B (k + 1))).card := Finset.card_le_card hUsub
        _ ≤ ∑ x ∈ T k, (G.neighborFinset x \ B (k + 1)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ T k, 1 := Finset.sum_le_sum (fun x hx => (hT_out x hx).1)
        _ = (T k).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hB_add : ∀ k, (B (k + 1)).card = (B k).card + (S k).card := fun k => by
    have := Finset.card_sdiff_add_card_eq_card (hBmono k); dsimp only [S]; omega
  have hT0 : (T 0).card ≤ 2 := hbase.1
  have hU0 : (U 0).card ≤ 1 := hbase.2
  have hT1 : (T 1).card ≤ 2 := by have := (hstep_rec 0).1; change (T 1).card ≤ 2 * (U 0).card at this; omega
  have hU1 : (U 1).card ≤ 2 := by have := (hstep_rec 0).2; change (U 1).card ≤ (T 0).card at this; omega
  have hT2 : (T 2).card ≤ 4 := by have := (hstep_rec 1).1; change (T 2).card ≤ 2 * (U 1).card at this; omega
  have hU2 : (U 2).card ≤ 2 := by have := (hstep_rec 1).2; change (U 2).card ≤ (T 1).card at this; omega
  have hT3 : (T 3).card ≤ 4 := by have := (hstep_rec 2).1; change (T 3).card ≤ 2 * (U 2).card at this; omega
  have hU3 : (U 3).card ≤ 4 := by have := (hstep_rec 2).2; change (U 3).card ≤ (T 2).card at this; omega
  have hT4 : (T 4).card ≤ 8 := by have := (hstep_rec 3).1; change (T 4).card ≤ 2 * (U 3).card at this; omega
  have hU4 : (U 4).card ≤ 4 := by have := (hstep_rec 3).2; change (U 4).card ≤ (T 3).card at this; omega
  have hT5 : (T 5).card ≤ 8 := by have := (hstep_rec 4).1; change (T 5).card ≤ 2 * (U 4).card at this; omega
  have hU5 : (U 5).card ≤ 8 := by have := (hstep_rec 4).2; change (U 5).card ≤ (T 4).card at this; omega
  have hT6 : (T 6).card ≤ 16 := by have := (hstep_rec 5).1; change (T 6).card ≤ 2 * (U 5).card at this; omega
  have hU6 : (U 6).card ≤ 8 := by have := (hstep_rec 5).2; change (U 6).card ≤ (T 5).card at this; omega
  have hT7 : (T 7).card ≤ 16 := by have := (hstep_rec 6).1; change (T 7).card ≤ 2 * (U 6).card at this; omega
  have hU7 : (U 7).card ≤ 16 := by have := (hstep_rec 6).2; change (U 7).card ≤ (T 6).card at this; omega
  have hT8 : (T 8).card ≤ 32 := by have := (hstep_rec 7).1; change (T 8).card ≤ 2 * (U 7).card at this; omega
  have hU8 : (U 8).card ≤ 16 := by have := (hstep_rec 7).2; change (U 8).card ≤ (T 7).card at this; omega
  have hB1 : (B 1).card ≤ 4 := by have h : (B 1).card = (B 0).card + (S 0).card := hB_add 0; have := hS_split 0; omega
  have hB2 : (B 2).card ≤ 8 := by have h : (B 2).card = (B 1).card + (S 1).card := hB_add 1; have := hS_split 1; omega
  have hB3 : (B 3).card ≤ 14 := by have h : (B 3).card = (B 2).card + (S 2).card := hB_add 2; have := hS_split 2; omega
  have hB4 : (B 4).card ≤ 22 := by have h : (B 4).card = (B 3).card + (S 3).card := hB_add 3; have := hS_split 3; omega
  have hB5 : (B 5).card ≤ 34 := by have h : (B 5).card = (B 4).card + (S 4).card := hB_add 4; have := hS_split 4; omega
  have hB6 : (B 6).card ≤ 50 := by have h : (B 6).card = (B 5).card + (S 5).card := hB_add 5; have := hS_split 5; omega
  have hB7 : (B 7).card ≤ 74 := by have h : (B 7).card = (B 6).card + (S 6).card := hB_add 6; have := hS_split 6; omega
  have hB8 : (B 8).card ≤ 106 := by have h : (B 8).card = (B 7).card + (S 7).card := hB_add 7; have := hS_split 7; omega
  have hB9 : (B 9).card ≤ 154 := by have h : (B 9).card = (B 8).card + (S 8).card := hB_add 8; have := hS_split 8; omega
  have hex : (Finset.univ \ B 9).card > 0 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hex
  have hu9 : u ∉ B 9 := (Finset.mem_sdiff.mp hu).2
  refine ⟨u, fun p => ?_⟩
  by_contra hlt
  exact hu9 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)

end W3ClawFreeDiam

open scoped Classical

private lemma tri_deg_sum_from_lift {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hlift : ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
      ∃ R : ℕ, c.length ≤ R ∧
        R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
        ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))
    (B₁ B₂ B₃ : W) (h12 : Q.Adj B₁ B₂) (h23 : Q.Adj B₂ B₃) (h31 : Q.Adj B₃ B₁) :
    12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ := by
  let c : Q.Walk B₁ B₁ := .cons h12 (.cons h23 (.cons h31 .nil))
  have h12n : B₁ ≠ B₂ := h12.ne
  have h23n : B₂ ≠ B₃ := h23.ne
  have h31n : B₃ ≠ B₁ := h31.ne
  have hcyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
      tauto
    · simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]
      tauto
  obtain ⟨R, hRge, hRle, hno⟩ := hlift B₁ c hcyc
  have hlen : c.length = 3 := rfl
  have hsum : ∑ i : Fin c.length, Q.degree (c.getVert i.val) =
      Q.degree B₁ + Q.degree B₂ + Q.degree B₃ := by
    change ∑ i : Fin 3, Q.degree (c.getVert i.val) = _
    rw [Fin.sum_univ_three]; rfl
  have hno8 := hno 3 (by decide)
  norm_num [hlen] at hRge hRle hno8
  omega

private lemma c4_deg_sum_from_lift {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hlift : ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
      ∃ R : ℕ, c.length ≤ R ∧
        R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
        ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))
    (B₁ B₂ B₃ B₄ : W) (h13 : B₁ ≠ B₃) (h24 : B₂ ≠ B₄)
    (h12 : Q.Adj B₁ B₂) (h23 : Q.Adj B₂ B₃) (h34 : Q.Adj B₃ B₄) (h41 : Q.Adj B₄ B₁) :
    13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄ := by
  let c : Q.Walk B₁ B₁ := .cons h12 (.cons h23 (.cons h34 (.cons h41 .nil)))
  have h12n : B₁ ≠ B₂ := h12.ne
  have h23n : B₂ ≠ B₃ := h23.ne
  have h34n : B₃ ≠ B₄ := h34.ne
  have h41n : B₄ ≠ B₁ := h41.ne
  have hcyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
      tauto
    · simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]
      tauto
  obtain ⟨R, hRge, hRle, hno⟩ := hlift B₁ c hcyc
  have hlen : c.length = 4 := rfl
  have hsum : ∑ i : Fin c.length, Q.degree (c.getVert i.val) =
      Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄ := by
    change ∑ i : Fin 4, Q.degree (c.getVert i.val) = _
    rw [Fin.sum_univ_four]; rfl
  have hno8 := hno 3 (by decide)
  norm_num [hlen] at hRge hRle hno8
  omega

private lemma c6_deg_sum_from_lift {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hlift : ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
      ∃ R : ℕ, c.length ≤ R ∧
        R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
        ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))
    (w : W) (c : Q.Walk w w) (hc : c.IsCycle) (hlen : c.length = 6) :
    23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) := by
  obtain ⟨R, hRge, hRle, hno⟩ := hlift w c hc
  have hno16 := hno 4 (by decide)
  norm_num [hlen] at hRge hRle hno16
  omega

private lemma c7_deg_sum_from_lift {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hlift : ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
      ∃ R : ℕ, c.length ≤ R ∧
        R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
        ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))
    (w : W) (c : Q.Walk w w) (hc : c.IsCycle) (hlen : c.length = 7) :
    24 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) := by
  obtain ⟨R, hRge, hRle, hno⟩ := hlift w c hc
  have hno16 := hno 4 (by decide)
  norm_num [hlen] at hRge hRle hno16
  omega

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    162 ≤ Fintype.card V →
    (∀ v : V, ∃ u : V, ∀ p : G.Walk v u, 10 ≤ p.length) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      (∀ B : W, Q.degree B = 3) ∧
      54 ≤ Fintype.card W ∧
      Even (Fintype.card W) ∧
      Fintype.card V = 3 * Fintype.card W ∧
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
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v : V, G.degree v = 3 ∨ G.degree v = 4) →
    (∃ v : V, G.degree v = 3) →
    (∃ v : V, G.degree v = 4) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    30 ≤ Fintype.card V →
    (∀ v : V, G.degree v = 3 → ∃ u : V, ∀ p : G.Walk v u, 4 ≤ p.length) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      3 ≤ Q.minDegree ∧
      (∃ B : W, 4 ≤ Q.degree B) ∧
      6 ≤ Fintype.card W ∧
      Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card ∧
      3 * Fintype.card W + 2 ≤ Fintype.card V ∧
      (Even (Fintype.card W) → 3 * Fintype.card W + 4 ≤ Fintype.card V) ∧
      (∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
        12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃) ∧
      (∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
        Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
        13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        ∃ R : ℕ, c.length ≤ R ∧
          R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
          ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1.H2 := by
  intro hH1 hH2 V G _ _ hmin hblock hdeg34 hd3 hcf hnocyc hcub162 hnc27 hquot _ _
  obtain ⟨W, _, Q, _, hQmin, horder, hQcub, hQnc, hlift⟩ := hquot
  have hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 :=
    fun v c hc => (hnocyc v c hc).1
  by_cases hcub : ∀ v : V, G.degree v = 3
  · have hV162 : 162 ≤ Fintype.card V := hcub162 hcub
    obtain ⟨hQ3, hW54⟩ := hQcub hcub
    have hhand := Q.sum_degrees_eq_twice_card_edges
    have hsum3 : ∑ B : W, Q.degree B = 3 * Fintype.card W := by
      rw [Finset.sum_congr rfl (fun B _ => hQ3 B), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hWeven : Even (Fintype.card W) := by
      rw [Nat.even_iff]; omega
    have hV3W : Fintype.card V = 3 * Fintype.card W := by omega
    have hQforbid : ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
        c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13 ∧
        c.length ≠ 14 ∧ c.length ≠ 15 ∧ c.length ≠ 16 := by
      intro w c hc
      obtain ⟨R, hRge, hRle, hno⟩ := hlift w c hc
      have hcsum : ∑ i : Fin c.length, Q.degree (c.getVert i.val) = 3 * c.length := by
        rw [Finset.sum_congr rfl (fun i _ => hQ3 _), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_comm]
      have hReq : R = c.length := by omega
      have h3 := hno 3 (by decide)
      have h4 := hno 4 (by decide)
      have h5 := hno 5 (by decide)
      norm_num [hReq] at h3 h4 h5
      omega
    have hdiam10 : ∀ v : V, ∃ u : V, ∀ p : G.Walk v u, 10 ≤ p.length :=
      W3ClawFreeDiam.clawfree_cubic_diam_ge_10 G hcub hcf hno4 (by omega)
    exact hH1 V G hcub hblock hcf hnocyc hV162 hdiam10
      ⟨W, inferInstance, Q, inferInstance, hQ3, hW54, hWeven, hV3W, hQforbid, hlift⟩
  · have hex4 : ∃ v : V, G.degree v = 4 := by
      by_contra h
      push Not at h
      exact hcub (fun v => (hdeg34 v).resolve_right (h v))
    have hV27 : 27 ≤ Fintype.card V := hnc27 hex4
    obtain ⟨⟨B4, hB4⟩, hW6⟩ := hQnc hex4
    have hQge3 : ∀ B : W, 3 ≤ Q.degree B := fun B => le_trans hQmin (Q.minDegree_le_degree B)
    have hhand := Q.sum_degrees_eq_twice_card_edges
    have hsum_gt : 3 * Fintype.card W + 1 ≤ ∑ B : W, Q.degree B := by
      have hsp := Finset.add_sum_erase Finset.univ (fun B : W => Q.degree B) (Finset.mem_univ B4)
      have hrest : 3 * (Finset.univ.erase B4).card ≤ ∑ B ∈ Finset.univ.erase B4, Q.degree B := by
        calc 3 * (Finset.univ.erase B4).card = ∑ _B ∈ Finset.univ.erase B4, 3 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ B ∈ Finset.univ.erase B4, Q.degree B := Finset.sum_le_sum (fun B _ => hQge3 B)
      have hcer : (Finset.univ.erase B4).card + 1 = Fintype.card W := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ B4), Finset.card_univ]
        have : 0 < Fintype.card W := by omega
        omega
      omega
    have hcard_ge : 3 * Fintype.card W + 2 ≤ Fintype.card V := by omega
    have hcard_even : Even (Fintype.card W) → 3 * Fintype.card W + 4 ≤ Fintype.card V := by
      rintro ⟨m, hm⟩; omega
    have htri := tri_deg_sum_from_lift Q hlift
    have hc4 := c4_deg_sum_from_lift Q hlift
    have hc6 := c6_deg_sum_from_lift Q hlift
    have hc7 := c7_deg_sum_from_lift Q hlift
    have hV30 : 30 ≤ Fintype.card V :=
      W3ClawFreeOrder30.clawfree_noncubic_order_ge_30 Q hQmin hW6 hV27 horder hcard_ge htri hc4 hc6 hc7
    have hdiam4 : ∀ v : V, G.degree v = 3 → ∃ u : V, ∀ p : G.Walk v u, 4 ≤ p.length :=
      W3ClawFreeDiam.clawfree_diam_ge_4 G hdeg34 hcf hno4 (by omega)
    exact hH2 V G hmin hblock hdeg34 hd3 hex4 hcf hnocyc hV30 hdiam4
      ⟨W, inferInstance, Q, inferInstance, hQmin, ⟨B4, hB4⟩, hW6, horder, hcard_ge, hcard_even,
        htri, hc4, hlift⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1
