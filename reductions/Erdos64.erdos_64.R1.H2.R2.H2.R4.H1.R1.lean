import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R4
import Mathlib

/-!
# Structural, Quotient, and Order Reduction for 4-Regular C4-Free Graphs with a Triangle-Free Vertex

For any finite 4-regular C4-free graph H containing a triangle-free vertex v0, we restrict
to the connected component of v0 (which is connected, 4-regular, and bridgeless), lift the
target to k >= 5 (excluding C8 and C16), and split into four disjoint branches:
- H1 (triangle-free, girth 5, C5 present): 40 <= |W| and diameter >= 4;
- H2 (triangle-free, girth >= 6): 33 <= |W| via P4-free shell double-counting around an edge,
  every vertex of eccentricity >= 3, 125 <= |W| and eccentricity >= 4 when C6-free, and
  161 <= |W| when C6, C7-free;
- H3 (mixed, bowtie-free): 33 <= |W| via layer-3 multi-port counting around an isolated triangle,
  every vertex of eccentricity >= 3, and a connected {4, 6}-regular mixed quotient Q on m >= 12
  vertices with triangle degree sum >= 16 and every C4 containing a degree-6 vertex;
- H4 (mixed, bowtie): triangular cactus T with an explicit leaf triangle, simple cactus quotient,
  33 <= |W|, and every vertex of eccentricity >= 3.

This is not a proof of the Erdos-Gyarfas conjecture.
-/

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
end W2QuarticStruct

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
  let L0 : Finset W := {r}
  let L1 : Finset W := H.neighborFinset r
  have hr0 : r ∈ L0 := mem_singleton_self r
  have hL1_card : L1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 r]
  have h01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_singleton_left, mem_neighborFinset]
    exact H.loopless.irrefl r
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
  ·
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
  ·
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
  have hdiam4 : ∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length :=
    diam4_of_c5_partition H h4 htri c hc_adj C rfl hc_mem N1 (fun _ => rfl) hN1_disj
      L1 L2 L3 P1 P2 hL1_mem_N1 hN1_sub_L1 rfl rfl hL2_notC hL3_notC hL3_notL1
      hL2_no_C_adj hL3_no_C_adj hL3_no_L1_adj hL1_deg_le_one T (fun _ => rfl) rfl rfl
      (fun hP1e => by rw [hP1e, card_empty] at hP12_sum; omega)
      hP1_type hP2_type hRuleA hRuleC hP2_nbr_L2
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

namespace W2QuarticTri
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V}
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
  exact W2QuarticStruct.copy_of_isCycle (by omega) w hw hl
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
    have hT_il : T.Adj (f i) (z i) := (hT _ _).2 ⟨hz_l i, f (nxt i), hf_step i, (hz_r i).symm⟩
    have hT_ir : T.Adj (z i) (f (nxt i)) := (hT _ _).2 ⟨hz_r i, f i, (hz_l i).symm, hf_step i⟩
    have hT_jl : T.Adj (f j) (z i) := (hT _ _).2 ⟨hij ▸ hz_l j, f (nxt j), hf_step j, (hij ▸ hz_r j).symm⟩
    have hT_jr : T.Adj (z i) (f (nxt j)) := (hT _ _).2 ⟨hij ▸ hz_r j, f j, (hij ▸ hz_l j).symm, hf_step j⟩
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
      ·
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
          ·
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
          ·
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
theorem cycle_copy_of_chain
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

namespace W2MixedC5Quotient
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
  exact W2CactusQuotient.cycle_copy_of_chain hge3 ((L1 ++ L2) ++ L3) hne123 hlen hnd123 hc123 hwrap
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
  exact W2CactusQuotient.cycle_copy_of_chain hge3 (((L1 ++ L2) ++ L3) ++ L4) hne1234 hlen hnd1234 hc1234 hwrap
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
theorem exists_mixed_quotient_c5
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (hno_bow : ∀ v a b c d : W,
      H.Adj v a → H.Adj v b → H.Adj a b →
      H.Adj v c → H.Adj v d → H.Adj c d →
      (c = a ∧ d = b) ∨ (c = b ∧ d = a))
    (htri : ∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)
    (htfv : ∃ v : W, ∀ a b : W, H.Adj v a → H.Adj v b → ¬ H.Adj a b) :
    ∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj) (q : W → Fin m),
      Q.Connected ∧
      (∀ v : Fin m, Q.degree v = 4 ∨ Q.degree v = 6) ∧
      (∃ v : Fin m, Q.degree v = 6) ∧
      (∃ v : Fin m, Q.degree v = 4) ∧
      3 * (univ.filter fun v : Fin m => Q.degree v = 6).card +
        (univ.filter fun v : Fin m => Q.degree v = 4).card = Fintype.card W ∧
      (∀ i : Fin m, Q.degree i = 6 ↔ (univ.filter fun x : W => q x = i).card = 3) ∧
      (∀ i : Fin m, Q.degree i = 4 ↔ (univ.filter fun x : W => q x = i).card = 1) ∧
      (∀ i j : Fin m, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ H.Adj u v) ∧
      (∀ i1 i2 i3 : Fin m, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i1 →
        16 ≤ Q.degree i1 + Q.degree i2 + Q.degree i3) ∧
      (∀ i1 i2 i3 i4 : Fin m, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i4 → Q.Adj i4 i1 →
        i1 ≠ i3 → i2 ≠ i4 →
        Q.degree i1 = 6 ∨ Q.degree i2 = 6 ∨ Q.degree i3 = 6 ∨ Q.degree i4 = 6) := by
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
  have hswitch_deg6 : ∀ {i : Fin m} {x y : W}, q x = i → q y = i → x ≠ y → Q.degree i = 6 := by
    intro i x y hx hy hxy
    rcases hQ_deg i with hd4 | hd6
    · exfalso
      have h1 := (hfiber_iff_deg4 i).1 hd4
      exact hxy (Finset.card_le_one.mp (le_of_eq h1) x (by simp [hx]) y (by simp [hy]))
    · exact hd6
  have hQ_tri_deg : ∀ i1 i2 i3 : Fin m, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i1 →
      16 ≤ Q.degree i1 + Q.degree i2 + Q.degree i3 := by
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
    · exfalso
      have eq1 : f1 = a1 := by by_contra h; simp [k1, h] at hD0
      have eq2 : b2 = c2 := by by_contra h; simp [k2, h] at hD0
      have eq3 : d3 = e3 := by by_contra h; simp [k3, h] at hD0
      subst eq1 eq2 eq3
      exact h12 (ha1.symm.trans ((htri_same e12 e23 e31).trans hb2))
    · exfalso
      have hsum : (1 + k1) + (1 + k2) + (1 + k3) = 4 := by omega
      have hcyc := hseg3 (1 + k1) (1 + k2) (1 + k3) hv1 hv2 hv3 (by omega)
      rw [hsum] at hcyc
      exact hno4 hcyc
    · have hd1 : 4 + 2 * k1 ≤ Q.degree i1 := by
        by_cases h : f1 = a1
        · rcases hQ_deg i1 with hd | hd <;> simp [k1, h, hd]
        · have := hswitch_deg6 hf1 ha1 h; simp [k1, h, this]
      have hd2 : 4 + 2 * k2 ≤ Q.degree i2 := by
        by_cases h : b2 = c2
        · rcases hQ_deg i2 with hd | hd <;> simp [k2, h, hd]
        · have := hswitch_deg6 hb2 hc2 h; simp [k2, h, this]
      have hd3 : 4 + 2 * k3 ≤ Q.degree i3 := by
        by_cases h : d3 = e3
        · rcases hQ_deg i3 with hd | hd <;> simp [k3, h, hd]
        · have := hswitch_deg6 hd3 he3 h; simp [k3, h, this]
      omega
    · exfalso
      have ne1 : f1 ≠ a1 := by intro h; simp [k1, h] at hD3; omega
      have ne2 : b2 ≠ c2 := by intro h; simp [k2, h] at hD3; omega
      have ne3 : d3 ≠ e3 := by intro h; simp [k3, h] at hD3; omega
      exact hno8 (hseg3 3 3 2 (Or.inr ⟨ne1, Or.inr rfl⟩) (Or.inr ⟨ne2, Or.inr rfl⟩)
        (Or.inr ⟨ne3, Or.inl rfl⟩) (by omega))
  have hQ_c4_deg : ∀ i1 i2 i3 i4 : Fin m,
      Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i4 → Q.Adj i4 i1 →
      i1 ≠ i3 → i2 ≠ i4 →
      Q.degree i1 = 6 ∨ Q.degree i2 = 6 ∨ Q.degree i3 = 6 ∨ Q.degree i4 = 6 := by
    intro i1 i2 i3 i4 h12_q h23_q h34_q h41_q h13 h24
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
    · exfalso
      have hsum : (1 + k1) + (1 + k2) + (1 + k3) + (1 + k4) = 4 := by omega
      have hcyc := hseg4 (1 + k1) (1 + k2) (1 + k3) (1 + k4) hv1 hv2 hv3 hv4 (by omega)
      rw [hsum] at hcyc
      exact hno4 hcyc
    · by_cases c1 : h1 ≠ a1
      · exact Or.inl (hswitch_deg6 hh1 ha1 c1)
      · by_cases c2' : b2 ≠ c2
        · exact Or.inr (Or.inl (hswitch_deg6 hb2 hc2 c2'))
        · by_cases c3 : d3 ≠ e3
          · exact Or.inr (Or.inr (Or.inl (hswitch_deg6 hd3 he3 c3)))
          · by_cases c4 : f4 ≠ g4
            · exact Or.inr (Or.inr (Or.inr (hswitch_deg6 hf4 hg4 c4)))
            · push Not at c1 c2' c3 c4
              simp [k1, k2, k3, k4, c1, c2', c3, c4] at hD1
    · exfalso
      have hw1 : (h1 = a1 ∧ 1 + 2 * k1 = 1) ∨ (h1 ≠ a1 ∧ (1 + 2 * k1 = 2 ∨ 1 + 2 * k1 = 3)) := by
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
    · exfalso
      by_cases h1eq : h1 = a1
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
    · exfalso
      have ne1 : h1 ≠ a1 := by intro h; simp [k1, h] at hD4; omega
      have ne2 : b2 ≠ c2 := by intro h; simp [k2, h] at hD4; omega
      have ne3 : d3 ≠ e3 := by intro h; simp [k3, h] at hD4; omega
      have ne4 : f4 ≠ g4 := by intro h; simp [k4, h] at hD4; omega
      exact hno8 (hseg4 2 2 2 2 (Or.inr ⟨ne1, Or.inl rfl⟩) (Or.inr ⟨ne2, Or.inl rfl⟩)
        (Or.inr ⟨ne3, Or.inl rfl⟩) (Or.inr ⟨ne4, Or.inl rfl⟩) (by omega))
  exact ⟨m, Q, inferInstance, q, hQ_conn, hQ_deg, hQ_has6, hQ_has4,
    hcard_eq, hfiber_iff_deg6, hfiber_iff_deg4, fun _ _ => Iff.rfl, hQ_tri_deg, hQ_c4_deg⟩
end W2MixedC5Quotient

namespace W2QuarticC5TriOrder
open SimpleGraph Finset
private lemma fin8_sub_eq_one_imp (i j : Fin 8) (h : (i - j).val = 1) : i = j + 1 := by
  revert i j h
  decide
private lemma cycle8_of_adj {W : Type*} {H : SimpleGraph W}
    {v0 v1 v2 v3 v4 v5 v6 v7 : W}
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (e01 : H.Adj v0 v1) (e12 : H.Adj v1 v2) (e23 : H.Adj v2 v3) (e34 : H.Adj v3 v4)
    (e45 : H.Adj v4 v5) (e56 : H.Adj v5 v6) (e67 : H.Adj v6 v7) (e70 : H.Adj v7 v0) :
    SimpleGraph.cycleGraph 8 ⊑ H := by
  let L : List W := [v0, v1, v2, v3, v4, v5, v6, v7]
  have hlen : L.length = 8 := rfl
  let f : Fin 8 → W := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hstep : ∀ i : Fin 8, H.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · exact e01
    · exact e12
    · exact e23
    · exact e34
    · exact e45
    · exact e56
    · exact e67
    · exact e70
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj'] at hij
  rcases hij with h | h
  · rw [fin8_sub_eq_one_imp i j h]
    exact (hstep j).symm
  · rw [fin8_sub_eq_one_imp j i h]
    exact hstep i
private lemma double_count_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (X Y : Finset W) :
    ∑ x ∈ X, (H.neighborFinset x ∩ Y).card = ∑ y ∈ Y, (H.neighborFinset y ∩ X).card := by
  have hL : ∑ x ∈ X, (H.neighborFinset x ∩ Y).card =
      ∑ x ∈ X, ∑ y ∈ Y, if H.Adj x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp only [mem_inter, mem_filter, H.mem_neighborFinset]
    exact ⟨fun ⟨hxy, hy⟩ => ⟨hy, hxy⟩, fun ⟨hy, hxy⟩ => ⟨hxy, hy⟩⟩
  have hR : ∑ y ∈ Y, (H.neighborFinset y ∩ X).card =
      ∑ y ∈ Y, ∑ x ∈ X, if H.Adj x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp only [mem_inter, mem_filter, H.mem_neighborFinset]
    exact ⟨fun ⟨hyx, hx⟩ => ⟨hx, hyx.symm⟩, fun ⟨hx, hxy⟩ => ⟨hxy.symm, hx⟩⟩
  rw [hL, hR, Finset.sum_comm]
private lemma master_multiport_bound
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (M S1 L3 : Finset W)
    (hMS : Disjoint M S1)
    (hM_deg : ∀ w ∈ M,
      (H.neighborFinset w ∩ (M ∪ S1)).card + (H.neighborFinset w ∩ L3).card = 2)
    (hS_deg : ∀ u ∈ S1,
      (H.neighborFinset u ∩ (M ∪ S1)).card + (H.neighborFinset u ∩ L3).card = 3)
    (hdeg2 : ∀ u ∈ M ∪ S1 ∪ L3, (H.neighborFinset u ∩ (M ∪ S1)).card ≤ 2)
    (hmrule : ∀ u ∈ M ∪ S1 ∪ L3, ∀ w ∈ M, H.Adj u w →
      (H.neighborFinset u ∩ (M ∪ S1)).card ≤ 1) :
    2 * M.card + S1.card ≤ 2 * L3.card := by
  classical
  have hinter_split : ∀ u : W,
      (H.neighborFinset u ∩ (M ∪ S1)).card =
        (H.neighborFinset u ∩ M).card + (H.neighborFinset u ∩ S1).card := by
    intro u
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_of_disjoint (hMS.mono Finset.inter_subset_right Finset.inter_subset_right)
  let M_mm : Finset W := M.filter (fun w => ∃ w' ∈ M, H.Adj w w')
  let M_rem : Finset W := M \ M_mm
  have hM_part : M_mm.card + M_rem.card = M.card := by
    simpa [M_rem, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun w => ∃ w' ∈ M, H.Adj w w') M)
  have hMmm_M : ∀ w ∈ M_mm, (H.neighborFinset w ∩ M).card = 1 := by
    intro w hw
    obtain ⟨hwM, w', hw'M, hww'⟩ := mem_filter.mp hw
    have hle1 := hmrule w (mem_union_left _ (mem_union_left _ hwM)) w' hw'M hww'
    have hge1 : 1 ≤ (H.neighborFinset w ∩ M).card :=
      Finset.card_pos.mpr ⟨w', mem_inter.mpr ⟨(H.mem_neighborFinset w w').mpr hww', hw'M⟩⟩
    have hsp := hinter_split w
    omega
  have hMmm_S : ∀ w ∈ M_mm, (H.neighborFinset w ∩ S1).card = 0 := by
    intro w hw
    obtain ⟨hwM, w', hw'M, hww'⟩ := mem_filter.mp hw
    have hle1 := hmrule w (mem_union_left _ (mem_union_left _ hwM)) w' hw'M hww'
    have hM1 := hMmm_M w hw
    have hsp := hinter_split w
    omega
  have hMrem_M : ∀ w ∈ M_rem, (H.neighborFinset w ∩ M).card = 0 := by
    intro w hw
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w' hw'
    obtain ⟨hwM, hnot⟩ := mem_sdiff.mp hw
    obtain ⟨hww', hw'M⟩ := mem_inter.mp hw'
    exact hnot (mem_filter.mpr ⟨hwM, w', hw'M, (H.mem_neighborFinset w w').mp hww'⟩)
  let c_mm : ℕ := M_mm.card
  let e_ms : ℕ := ∑ w ∈ M, (H.neighborFinset w ∩ S1).card
  let E_M : ℕ := ∑ w ∈ M, (H.neighborFinset w ∩ L3).card
  let E_S : ℕ := ∑ u ∈ S1, (H.neighborFinset u ∩ L3).card
  have hsum_M_M : ∑ w ∈ M, (H.neighborFinset w ∩ M).card = c_mm := by
    have hdisj : Disjoint M_mm M_rem := Finset.disjoint_sdiff
    have hunion : M_mm ∪ M_rem = M := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun w => (H.neighborFinset w ∩ M).card) hdisj
    rw [hunion] at hsp
    rw [hsp]
    rw [Finset.sum_congr rfl (fun w hw => hMmm_M w hw), Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl (fun w hw => hMrem_M w hw), Finset.sum_const_zero, add_zero]
  have he_ms_bound : 2 * c_mm + e_ms ≤ 2 * M.card := by
    have hdisj : Disjoint M_mm M_rem := Finset.disjoint_sdiff
    have hunion : M_mm ∪ M_rem = M := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have heq : e_ms = ∑ w ∈ M_rem, (H.neighborFinset w ∩ S1).card := by
      have hsp := Finset.sum_union (f := fun w => (H.neighborFinset w ∩ S1).card) hdisj
      rw [hunion] at hsp
      change ∑ w ∈ M, (H.neighborFinset w ∩ S1).card = _
      rw [hsp, Finset.sum_congr rfl (fun w hw => hMmm_S w hw), Finset.sum_const_zero, zero_add]
    have hle : e_ms ≤ 2 * M_rem.card := by
      rw [heq]
      calc ∑ w ∈ M_rem, (H.neighborFinset w ∩ S1).card
          ≤ ∑ _w ∈ M_rem, 2 := Finset.sum_le_sum fun w hw => by
            have hwM : w ∈ M := (mem_sdiff.mp hw).1
            have := hM_deg w hwM
            have := hinter_split w
            omega
        _ = 2 * M_rem.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [c_mm]
    omega
  have hEM_eq : E_M + c_mm + e_ms = 2 * M.card := by
    have hsum : ∑ w ∈ M,
        ((H.neighborFinset w ∩ M).card + (H.neighborFinset w ∩ S1).card +
          (H.neighborFinset w ∩ L3).card) = 2 * M.card := by
      have hterm : ∀ w ∈ M,
          (H.neighborFinset w ∩ M).card + (H.neighborFinset w ∩ S1).card +
            (H.neighborFinset w ∩ L3).card = 2 := by
        intro w hw
        have := hM_deg w hw
        have := hinter_split w
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_M_M] at hsum
    change c_mm + e_ms + E_M = 2 * M.card at hsum
    omega
  let S1_m : Finset W := S1.filter (fun u => ∃ w ∈ M, H.Adj u w)
  let S1_o : Finset W := S1 \ S1_m
  have hS1_part : S1_m.card + S1_o.card = S1.card := by
    simpa [S1_o, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => ∃ w ∈ M, H.Adj u w) S1)
  have hS1m_M : ∀ u ∈ S1_m, (H.neighborFinset u ∩ M).card = 1 := by
    intro u hu
    obtain ⟨huS, w, hwM, huw⟩ := mem_filter.mp hu
    have hle1 := hmrule u (mem_union_left _ (mem_union_right _ huS)) w hwM huw
    have hge1 : 1 ≤ (H.neighborFinset u ∩ M).card :=
      Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset u w).mpr huw, hwM⟩⟩
    have hsp := hinter_split u
    omega
  have hS1m_L3 : ∀ u ∈ S1_m, (H.neighborFinset u ∩ L3).card = 2 := by
    intro u hu
    obtain ⟨huS, w, hwM, huw⟩ := mem_filter.mp hu
    have hle1 := hmrule u (mem_union_left _ (mem_union_right _ huS)) w hwM huw
    have hM1 := hS1m_M u hu
    have hsp := hinter_split u
    have hd := hS_deg u huS
    omega
  have hS1o_M : ∀ u ∈ S1_o, (H.neighborFinset u ∩ M).card = 0 := by
    intro u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨huS, hnot⟩ := mem_sdiff.mp hu
    obtain ⟨huw, hwM⟩ := mem_inter.mp hw
    exact hnot (mem_filter.mpr ⟨huS, w, hwM, (H.mem_neighborFinset u w).mp huw⟩)
  have he_ms_eq_S1m : e_ms = S1_m.card := by
    dsimp only [e_ms]
    rw [double_count_adj H M S1]
    have hdisj : Disjoint S1_m S1_o := Finset.disjoint_sdiff
    have hunion : S1_m ∪ S1_o = S1 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun u => (H.neighborFinset u ∩ M).card) hdisj
    rw [hunion] at hsp
    rw [hsp, Finset.sum_congr rfl (fun u hu => hS1m_M u hu), Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl (fun u hu => hS1o_M u hu), Finset.sum_const_zero, add_zero]
  have hES_ge : S1.card + e_ms ≤ E_S := by
    have hdisj : Disjoint S1_m S1_o := Finset.disjoint_sdiff
    have hunion : S1_m ∪ S1_o = S1 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have h1 : E_S = ∑ u ∈ S1_m, (H.neighborFinset u ∩ L3).card +
        ∑ u ∈ S1_o, (H.neighborFinset u ∩ L3).card := by
      have hsp := Finset.sum_union (f := fun u => (H.neighborFinset u ∩ L3).card) hdisj
      rw [hunion] at hsp
      exact hsp
    have h2 : ∑ u ∈ S1_m, (H.neighborFinset u ∩ L3).card = 2 * S1_m.card := by
      rw [Finset.sum_congr rfl (fun u hu => hS1m_L3 u hu), Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : S1_o.card ≤ ∑ u ∈ S1_o, (H.neighborFinset u ∩ L3).card := by
      calc S1_o.card = ∑ _u ∈ S1_o, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ u ∈ S1_o, (H.neighborFinset u ∩ L3).card := Finset.sum_le_sum fun u hu => by
          have huS : u ∈ S1 := (mem_sdiff.mp hu).1
          have hd := hS_deg u huS
          have h2u := hdeg2 u (mem_union_left _ (mem_union_right _ huS))
          omega
    omega
  let L3_M : Finset W := L3.filter (fun t => ∃ w ∈ M, H.Adj t w)
  let L3_S : Finset W := L3 \ L3_M
  have hL3_part : L3_M.card + L3_S.card = L3.card := by
    simpa [L3_S, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t => ∃ w ∈ M, H.Adj t w) L3)
  have hL3M_M : ∀ t ∈ L3_M, (H.neighborFinset t ∩ M).card = 1 := by
    intro t ht
    obtain ⟨htL3, w, hwM, htw⟩ := mem_filter.mp ht
    have hle1 := hmrule t (mem_union_right _ htL3) w hwM htw
    have hge1 : 1 ≤ (H.neighborFinset t ∩ M).card :=
      Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hwM⟩⟩
    have hsp := hinter_split t
    omega
  have hL3M_S : ∀ t ∈ L3_M, (H.neighborFinset t ∩ S1).card = 0 := by
    intro t ht
    obtain ⟨htL3, w, hwM, htw⟩ := mem_filter.mp ht
    have hle1 := hmrule t (mem_union_right _ htL3) w hwM htw
    have hM1 := hL3M_M t ht
    have hsp := hinter_split t
    omega
  have hL3S_M : ∀ t ∈ L3_S, (H.neighborFinset t ∩ M).card = 0 := by
    intro t ht
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨htL3, hnot⟩ := mem_sdiff.mp ht
    obtain ⟨htw, hwM⟩ := mem_inter.mp hw
    exact hnot (mem_filter.mpr ⟨htL3, w, hwM, (H.mem_neighborFinset t w).mp htw⟩)
  have hEM_eq_L3M : E_M = L3_M.card := by
    dsimp only [E_M]
    rw [double_count_adj H M L3]
    have hdisj : Disjoint L3_M L3_S := Finset.disjoint_sdiff
    have hunion : L3_M ∪ L3_S = L3 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ M).card) hdisj
    rw [hunion] at hsp
    rw [hsp, Finset.sum_congr rfl (fun t ht => hL3M_M t ht), Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl (fun t ht => hL3S_M t ht), Finset.sum_const_zero, add_zero]
  have hES_le_L3S : E_S ≤ 2 * L3_S.card := by
    dsimp only [E_S]
    rw [double_count_adj H S1 L3]
    have hdisj : Disjoint L3_M L3_S := Finset.disjoint_sdiff
    have hunion : L3_M ∪ L3_S = L3 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ S1).card) hdisj
    rw [hunion] at hsp
    rw [hsp, Finset.sum_congr rfl (fun t ht => hL3M_S t ht), Finset.sum_const_zero, zero_add]
    calc ∑ t ∈ L3_S, (H.neighborFinset t ∩ S1).card
        ≤ ∑ _t ∈ L3_S, 2 := Finset.sum_le_sum fun t ht => by
          have htL3 : t ∈ L3 := (mem_sdiff.mp ht).1
          have h2t := hdeg2 t (mem_union_right _ htL3)
          have hsp := hinter_split t
          omega
      _ = 2 * L3_S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega
private lemma c8_cross_sector_step
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 r3 q1 q2 w1 w2 u : W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e23 : H.Adj r2 r3) (e31 : H.Adj r3 r1)
    (hq1 : q1 ∈ L1) (hq2 : q2 ∈ L1) (hq12 : q1 ≠ q2)
    (e1q1 : H.Adj r1 q1) (e2q2 : H.Adj r2 q2)
    (hw1 : w1 ∈ L2) (hw2 : w2 ∈ L2) (hw12 : w1 ≠ w2)
    (hu_not : u ∉ L0 ∪ L1) (huw1 : H.Adj u w1) (huw2 : H.Adj u w2)
    (hw1q : H.Adj w1 q1) (hw2q : H.Adj w2 q2) : False := by
  have h_r_q : ∀ r ∈ L0, ∀ q ∈ L1, r ≠ q := fun r hr q hq h => (Finset.disjoint_left.mp h01) hr (h ▸ hq)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have h_s_u : ∀ s ∈ L0 ∪ L1, s ≠ u := fun s hs h => hu_not (h ▸ hs)
  have hnd : [r1, q1, w1, u, w2, q2, r2, r3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h_r_q r1 hr1 q1 hq1, h_s_w r1 (mem_union_left _ hr1) w1 hw1,
        h_s_u r1 (mem_union_left _ hr1), h_s_w r1 (mem_union_left _ hr1) w2 hw2,
        h_r_q r1 hr1 q2 hq2, hr12, hr31.symm⟩,
      ⟨h_s_w q1 (mem_union_right _ hq1) w1 hw1, h_s_u q1 (mem_union_right _ hq1),
        h_s_w q1 (mem_union_right _ hq1) w2 hw2, hq12,
        (h_r_q r2 hr2 q1 hq1).symm, (h_r_q r3 hr3 q1 hq1).symm⟩,
      ⟨(H.ne_of_adj huw1).symm, hw12, (h_s_w q2 (mem_union_right _ hq2) w1 hw1).symm,
        (h_s_w r2 (mem_union_left _ hr2) w1 hw1).symm,
        (h_s_w r3 (mem_union_left _ hr3) w1 hw1).symm⟩,
      ⟨H.ne_of_adj huw2, (h_s_u q2 (mem_union_right _ hq2)).symm,
        (h_s_u r2 (mem_union_left _ hr2)).symm, (h_s_u r3 (mem_union_left _ hr3)).symm⟩,
      ⟨(h_s_w q2 (mem_union_right _ hq2) w2 hw2).symm,
        (h_s_w r2 (mem_union_left _ hr2) w2 hw2).symm,
        (h_s_w r3 (mem_union_left _ hr3) w2 hw2).symm⟩,
      ⟨(h_r_q r2 hr2 q2 hq2).symm, (h_r_q r3 hr3 q2 hq2).symm⟩,
      hr23⟩
  exact hno8 (cycle8_of_adj hnd e1q1 hw1q.symm huw1.symm huw2 hw2q e2q2.symm e23 e31)
private lemma c8_three_port_kill
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 r3 : W} {S1' S2' S3' : Finset W} {p1 p2 p3 q1 q2 w0 w1 : W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e12 : H.Adj r1 r2) (e23 : H.Adj r2 r3) (e31 : H.Adj r3 r1)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (hS3sub : S3' ⊆ L1)
    (d12 : Disjoint S1' S2') (d13 : Disjoint S1' S3') (d23 : Disjoint S2' S3')
    (hp1 : p1 ∈ S1') (hp2 : p2 ∈ S2') (hp3 : p3 ∈ S3') (hq1 : q1 ∈ S1') (hq2 : q2 ∈ S2')
    (ar1p1 : H.Adj r1 p1) (ar2p2 : H.Adj r2 p2) (ar3p3 : H.Adj r3 p3)
    (ar1q1 : H.Adj r1 q1) (ar2q2 : H.Adj r2 q2)
    (hw0 : w0 ∈ L2) (hw1 : w1 ∈ L2) (hne : w1 ≠ w0)
    (w0p1 : H.Adj w0 p1) (w0p2 : H.Adj w0 p2) (w0p3 : H.Adj w0 p3)
    (w1q1 : H.Adj w1 q1) (w1q2 : H.Adj w1 q2) : False := by
  have h_r_l1 : ∀ r ∈ L0, ∀ x ∈ L1, r ≠ x := fun r hr x hx h => (Finset.disjoint_left.mp h01) hr (h ▸ hx)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  by_cases h1 : q1 = p1
  · by_cases h2 : q2 = p2
    · subst q1; subst q2
      rcases hc4 p1 w0 p2 w1 w0p1.symm w0p2 w1q2.symm w1q1 with h | h
      · exact (Finset.disjoint_left.mp d12) hp1 (h ▸ hp2)
      · exact hne h.symm
    · subst q1
      have hnd : [r2, q2, w1, p1, w0, p3, r3, r1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h_r_l1 r2 hr2 q2 (hS2sub hq2), h_s_w r2 (mem_union_left _ hr2) w1 hw1,
            h_r_l1 r2 hr2 p1 (hS1sub hp1), h_s_w r2 (mem_union_left _ hr2) w0 hw0,
            h_r_l1 r2 hr2 p3 (hS3sub hp3), hr23, hr12.symm⟩,
          ⟨h_s_w q2 (mem_union_right _ (hS2sub hq2)) w1 hw1,
            (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hq2)),
            h_s_w q2 (mem_union_right _ (hS2sub hq2)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d23) hq2 (h ▸ hp3)),
            (h_r_l1 r3 hr3 q2 (hS2sub hq2)).symm, (h_r_l1 r1 hr1 q2 (hS2sub hq2)).symm⟩,
          ⟨(h_s_w p1 (mem_union_right _ (hS1sub hp1)) w1 hw1).symm, hne,
            (h_s_w p3 (mem_union_right _ (hS3sub hp3)) w1 hw1).symm,
            (h_s_w r3 (mem_union_left _ hr3) w1 hw1).symm,
            (h_s_w r1 (mem_union_left _ hr1) w1 hw1).symm⟩,
          ⟨h_s_w p1 (mem_union_right _ (hS1sub hp1)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d13) hp1 (h ▸ hp3)),
            (h_r_l1 r3 hr3 p1 (hS1sub hp1)).symm, (h_r_l1 r1 hr1 p1 (hS1sub hp1)).symm⟩,
          ⟨(h_s_w p3 (mem_union_right _ (hS3sub hp3)) w0 hw0).symm,
            (h_s_w r3 (mem_union_left _ hr3) w0 hw0).symm,
            (h_s_w r1 (mem_union_left _ hr1) w0 hw0).symm⟩,
          ⟨(h_r_l1 r3 hr3 p3 (hS3sub hp3)).symm, (h_r_l1 r1 hr1 p3 (hS3sub hp3)).symm⟩,
          hr31⟩
      exact hno8 (cycle8_of_adj hnd ar2q2 w1q2.symm w1q1 w0p1.symm w0p3 ar3p3.symm e31 e12)
  · by_cases h2 : q2 = p2
    · subst q2
      have hnd : [r1, q1, w1, p2, w0, p3, r3, r2].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h_r_l1 r1 hr1 q1 (hS1sub hq1), h_s_w r1 (mem_union_left _ hr1) w1 hw1,
            h_r_l1 r1 hr1 p2 (hS2sub hp2), h_s_w r1 (mem_union_left _ hr1) w0 hw0,
            h_r_l1 r1 hr1 p3 (hS3sub hp3), hr31.symm, hr12⟩,
          ⟨h_s_w q1 (mem_union_right _ (hS1sub hq1)) w1 hw1,
            (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hp2)),
            h_s_w q1 (mem_union_right _ (hS1sub hq1)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d13) hq1 (h ▸ hp3)),
            (h_r_l1 r3 hr3 q1 (hS1sub hq1)).symm, (h_r_l1 r2 hr2 q1 (hS1sub hq1)).symm⟩,
          ⟨(h_s_w p2 (mem_union_right _ (hS2sub hp2)) w1 hw1).symm, hne,
            (h_s_w p3 (mem_union_right _ (hS3sub hp3)) w1 hw1).symm,
            (h_s_w r3 (mem_union_left _ hr3) w1 hw1).symm,
            (h_s_w r2 (mem_union_left _ hr2) w1 hw1).symm⟩,
          ⟨h_s_w p2 (mem_union_right _ (hS2sub hp2)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d23) hp2 (h ▸ hp3)),
            (h_r_l1 r3 hr3 p2 (hS2sub hp2)).symm, (h_r_l1 r2 hr2 p2 (hS2sub hp2)).symm⟩,
          ⟨(h_s_w p3 (mem_union_right _ (hS3sub hp3)) w0 hw0).symm,
            (h_s_w r3 (mem_union_left _ hr3) w0 hw0).symm,
            (h_s_w r2 (mem_union_left _ hr2) w0 hw0).symm⟩,
          ⟨(h_r_l1 r3 hr3 p3 (hS3sub hp3)).symm, (h_r_l1 r2 hr2 p3 (hS3sub hp3)).symm⟩,
          hr23.symm⟩
      exact hno8 (cycle8_of_adj hnd ar1q1 w1q1.symm w1q2 w0p2.symm w0p3 ar3p3.symm e23.symm e12.symm)
    · have hnd : [r1, p1, w0, p2, r2, q2, w1, q1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h_r_l1 r1 hr1 p1 (hS1sub hp1), h_s_w r1 (mem_union_left _ hr1) w0 hw0,
            h_r_l1 r1 hr1 p2 (hS2sub hp2), hr12, h_r_l1 r1 hr1 q2 (hS2sub hq2),
            h_s_w r1 (mem_union_left _ hr1) w1 hw1, h_r_l1 r1 hr1 q1 (hS1sub hq1)⟩,
          ⟨h_s_w p1 (mem_union_right _ (hS1sub hp1)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hp2)),
            (h_r_l1 r2 hr2 p1 (hS1sub hp1)).symm,
            (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hq2)),
            h_s_w p1 (mem_union_right _ (hS1sub hp1)) w1 hw1, Ne.symm h1⟩,
          ⟨(h_s_w p2 (mem_union_right _ (hS2sub hp2)) w0 hw0).symm,
            (h_s_w r2 (mem_union_left _ hr2) w0 hw0).symm,
            (h_s_w q2 (mem_union_right _ (hS2sub hq2)) w0 hw0).symm, Ne.symm hne,
            (h_s_w q1 (mem_union_right _ (hS1sub hq1)) w0 hw0).symm⟩,
          ⟨(h_r_l1 r2 hr2 p2 (hS2sub hp2)).symm, Ne.symm h2,
            h_s_w p2 (mem_union_right _ (hS2sub hp2)) w1 hw1,
            (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hp2))⟩,
          ⟨h_r_l1 r2 hr2 q2 (hS2sub hq2), h_s_w r2 (mem_union_left _ hr2) w1 hw1,
            h_r_l1 r2 hr2 q1 (hS1sub hq1)⟩,
          ⟨h_s_w q2 (mem_union_right _ (hS2sub hq2)) w1 hw1,
            (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hq2))⟩,
          (h_s_w q1 (mem_union_right _ (hS1sub hq1)) w1 hw1).symm⟩
      exact hno8 (cycle8_of_adj hnd ar1p1 w0p1.symm w0p2 ar2p2.symm ar2q2 w1q2.symm w1q1 ar1q1.symm)
private lemma c8_no_pivot
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 r3 : W} {S1' S2' S3' : Finset W} {p1 p2 p3 w1 w2 : W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e12 : H.Adj r1 r2) (e23 : H.Adj r2 r3)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (hS3sub : S3' ⊆ L1)
    (d12 : Disjoint S1' S2') (d13 : Disjoint S1' S3') (d23 : Disjoint S2' S3')
    (hp1 : p1 ∈ S1') (hp2 : p2 ∈ S2') (hp3 : p3 ∈ S3')
    (ar1p1 : H.Adj r1 p1) (ar3p3 : H.Adj r3 p3)
    (hw1 : w1 ∈ L2) (hw2 : w2 ∈ L2) (hw12 : w1 ≠ w2)
    (w1p1 : H.Adj w1 p1) (w1p2 : H.Adj w1 p2) (w2p2 : H.Adj w2 p2) (w2p3 : H.Adj w2 p3) :
    False := by
  have h_r_l1 : ∀ r ∈ L0, ∀ x ∈ L1, r ≠ x := fun r hr x hx h => (Finset.disjoint_left.mp h01) hr (h ▸ hx)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have hnd : [r1, p1, w1, p2, w2, p3, r3, r2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h_r_l1 r1 hr1 p1 (hS1sub hp1), h_s_w r1 (mem_union_left _ hr1) w1 hw1,
        h_r_l1 r1 hr1 p2 (hS2sub hp2), h_s_w r1 (mem_union_left _ hr1) w2 hw2,
        h_r_l1 r1 hr1 p3 (hS3sub hp3), hr31.symm, hr12⟩,
      ⟨h_s_w p1 (mem_union_right _ (hS1sub hp1)) w1 hw1,
        (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hp2)),
        h_s_w p1 (mem_union_right _ (hS1sub hp1)) w2 hw2,
        (fun h => (Finset.disjoint_left.mp d13) hp1 (h ▸ hp3)),
        (h_r_l1 r3 hr3 p1 (hS1sub hp1)).symm, (h_r_l1 r2 hr2 p1 (hS1sub hp1)).symm⟩,
      ⟨(h_s_w p2 (mem_union_right _ (hS2sub hp2)) w1 hw1).symm, hw12,
        (h_s_w p3 (mem_union_right _ (hS3sub hp3)) w1 hw1).symm,
        (h_s_w r3 (mem_union_left _ hr3) w1 hw1).symm,
        (h_s_w r2 (mem_union_left _ hr2) w1 hw1).symm⟩,
      ⟨h_s_w p2 (mem_union_right _ (hS2sub hp2)) w2 hw2,
        (fun h => (Finset.disjoint_left.mp d23) hp2 (h ▸ hp3)),
        (h_r_l1 r3 hr3 p2 (hS2sub hp2)).symm, (h_r_l1 r2 hr2 p2 (hS2sub hp2)).symm⟩,
      ⟨(h_s_w p3 (mem_union_right _ (hS3sub hp3)) w2 hw2).symm,
        (h_s_w r3 (mem_union_left _ hr3) w2 hw2).symm,
        (h_s_w r2 (mem_union_left _ hr2) w2 hw2).symm⟩,
      ⟨(h_r_l1 r3 hr3 p3 (hS3sub hp3)).symm, (h_r_l1 r2 hr2 p3 (hS3sub hp3)).symm⟩,
      hr23.symm⟩
  exact hno8 (cycle8_of_adj hnd ar1p1 w1p1.symm w1p2 w2p2.symm w2p3 ar3p3.symm e23.symm e12.symm)
private lemma c8_no_match2
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 : W} {S1' S2' : Finset W} {p1 q1 p2 q2 w1 w2 : W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr12 : r1 ≠ r2)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (d12 : Disjoint S1' S2')
    (hp1 : p1 ∈ S1') (hq1 : q1 ∈ S1') (hpq1 : p1 ≠ q1)
    (hp2 : p2 ∈ S2') (hq2 : q2 ∈ S2') (hpq2 : p2 ≠ q2)
    (ar1p1 : H.Adj r1 p1) (ar1q1 : H.Adj r1 q1) (ar2p2 : H.Adj r2 p2) (ar2q2 : H.Adj r2 q2)
    (hw1 : w1 ∈ L2) (hw2 : w2 ∈ L2)
    (w1p1 : H.Adj w1 p1) (w1p2 : H.Adj w1 p2) (w2q1 : H.Adj w2 q1) (w2q2 : H.Adj w2 q2) :
    False := by
  have h_r_l1 : ∀ r ∈ L0, ∀ x ∈ L1, r ≠ x := fun r hr x hx h => (Finset.disjoint_left.mp h01) hr (h ▸ hx)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have hw12 : w1 ≠ w2 := by
    rintro rfl
    rcases hc4 p1 w1 q1 r1 w1p1.symm w2q1 ar1q1.symm ar1p1 with h | h
    · exact hpq1 h
    · exact h_s_w r1 (mem_union_left _ hr1) w1 hw1 h.symm
  have hnd : [r1, p1, w1, p2, r2, q2, w2, q1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h_r_l1 r1 hr1 p1 (hS1sub hp1), h_s_w r1 (mem_union_left _ hr1) w1 hw1,
        h_r_l1 r1 hr1 p2 (hS2sub hp2), hr12, h_r_l1 r1 hr1 q2 (hS2sub hq2),
        h_s_w r1 (mem_union_left _ hr1) w2 hw2, h_r_l1 r1 hr1 q1 (hS1sub hq1)⟩,
      ⟨h_s_w p1 (mem_union_right _ (hS1sub hp1)) w1 hw1,
        (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hp2)),
        (h_r_l1 r2 hr2 p1 (hS1sub hp1)).symm,
        (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hq2)),
        h_s_w p1 (mem_union_right _ (hS1sub hp1)) w2 hw2, hpq1⟩,
      ⟨(h_s_w p2 (mem_union_right _ (hS2sub hp2)) w1 hw1).symm,
        (h_s_w r2 (mem_union_left _ hr2) w1 hw1).symm,
        (h_s_w q2 (mem_union_right _ (hS2sub hq2)) w1 hw1).symm, hw12,
        (h_s_w q1 (mem_union_right _ (hS1sub hq1)) w1 hw1).symm⟩,
      ⟨(h_r_l1 r2 hr2 p2 (hS2sub hp2)).symm, hpq2,
        h_s_w p2 (mem_union_right _ (hS2sub hp2)) w2 hw2,
        (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hp2))⟩,
      ⟨h_r_l1 r2 hr2 q2 (hS2sub hq2), h_s_w r2 (mem_union_left _ hr2) w2 hw2,
        h_r_l1 r2 hr2 q1 (hS1sub hq1)⟩,
      ⟨h_s_w q2 (mem_union_right _ (hS2sub hq2)) w2 hw2,
        (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hq2))⟩,
      (h_s_w q1 (mem_union_right _ (hS1sub hq1)) w2 hw2).symm⟩
  exact hno8 (cycle8_of_adj hnd ar1p1 w1p1.symm w1p2 ar2p2.symm ar2q2 w2q2.symm w2q1 ar1q1.symm)
private lemma c8_two_port_parent_iso
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r3 : W} {S1' S2' S3' : Finset W} {p q r w0 u v : W}
    (hr1 : r1 ∈ L0) (hr3 : r3 ∈ L0) (hr13 : r1 ≠ r3) (er13 : H.Adj r1 r3)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (hS3sub : S3' ⊆ L1)
    (d12 : Disjoint S1' S2') (d13 : Disjoint S1' S3')
    (hp : p ∈ S1') (hq : q ∈ S2') (hr : r ∈ S3') (hrq : r ≠ q)
    (ar1p : H.Adj r1 p) (ar3r : H.Adj r3 r)
    (hw0 : w0 ∈ L2) (hu : u ∈ L2) (hv : v ∈ L2)
    (huw0 : u ≠ w0) (hvw0 : v ≠ w0) (huv : u ≠ v)
    (w0p : H.Adj w0 p) (w0q : H.Adj w0 q) (vq : H.Adj v q) (ur : H.Adj u r) :
    ¬ H.Adj u v := by
  intro huv_adj
  have h_r_l1 : ∀ x ∈ L0, ∀ y ∈ L1, x ≠ y := fun x hx y hy h => (Finset.disjoint_left.mp h01) hx (h ▸ hy)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have hnd : [r1, p, w0, q, v, u, r, r3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h_r_l1 r1 hr1 p (hS1sub hp), h_s_w r1 (mem_union_left _ hr1) w0 hw0,
        h_r_l1 r1 hr1 q (hS2sub hq), h_s_w r1 (mem_union_left _ hr1) v hv,
        h_s_w r1 (mem_union_left _ hr1) u hu, h_r_l1 r1 hr1 r (hS3sub hr), hr13⟩,
      ⟨h_s_w p (mem_union_right _ (hS1sub hp)) w0 hw0,
        (fun h => (Finset.disjoint_left.mp d12) hp (h ▸ hq)),
        h_s_w p (mem_union_right _ (hS1sub hp)) v hv,
        h_s_w p (mem_union_right _ (hS1sub hp)) u hu,
        (fun h => (Finset.disjoint_left.mp d13) hp (h ▸ hr)),
        (h_r_l1 r3 hr3 p (hS1sub hp)).symm⟩,
      ⟨(h_s_w q (mem_union_right _ (hS2sub hq)) w0 hw0).symm, hvw0.symm, huw0.symm,
        (h_s_w r (mem_union_right _ (hS3sub hr)) w0 hw0).symm,
        (h_s_w r3 (mem_union_left _ hr3) w0 hw0).symm⟩,
      ⟨h_s_w q (mem_union_right _ (hS2sub hq)) v hv,
        h_s_w q (mem_union_right _ (hS2sub hq)) u hu, hrq.symm,
        (h_r_l1 r3 hr3 q (hS2sub hq)).symm⟩,
      ⟨huv.symm, (h_s_w r (mem_union_right _ (hS3sub hr)) v hv).symm,
        (h_s_w r3 (mem_union_left _ hr3) v hv).symm⟩,
      ⟨(h_s_w r (mem_union_right _ (hS3sub hr)) u hu).symm,
        (h_s_w r3 (mem_union_left _ hr3) u hu).symm⟩,
      (h_r_l1 r3 hr3 r (hS3sub hr)).symm⟩
  exact hno8 (cycle8_of_adj hnd ar1p w0p.symm w0q vq.symm huv_adj.symm ur ar3r.symm er13.symm)
private lemma bip_twoport_bound
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 M2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2) (hM2sub : M2 ⊆ L2)
    (r1 r2 : W) (S1' S2' : Finset W)
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr12 : r1 ≠ r2)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (d12 : Disjoint S1' S2')
    (hS1c : S1'.card = 2) (hS2c : S2'.card = 2)
    (hS1a : ∀ x ∈ S1', H.Adj r1 x) (hS2a : ∀ y ∈ S2', H.Adj r2 y) :
    let MXY := M2.filter (fun w => (∃ x ∈ S1', H.Adj w x) ∧ (∃ y ∈ S2', H.Adj w y))
    let VXY := (S1' ∪ S2').filter (fun u => ∃ w ∈ MXY, H.Adj w u)
    MXY.card ≤ 2 ∧ (MXY.Nonempty → MXY.card + 1 ≤ VXY.card) := by
  classical
  intro MXY VXY
  have huniq_pair : ∀ w1 ∈ MXY, ∀ w2 ∈ MXY, ∀ x ∈ S1', ∀ y ∈ S2',
      H.Adj w1 x → H.Adj w1 y → H.Adj w2 x → H.Adj w2 y → w1 = w2 := by
    intro w1 _ w2 _ x hx y hy e1x e1y e2x e2y
    rcases hc4 x w1 y w2 e1x.symm e1y e2y.symm e2x with h | h
    · exact ((Finset.disjoint_left.mp d12) hx (h ▸ hy)).elim
    · exact h
  have hle2 : MXY.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨w1, hw1, w2, hw2, w3, hw3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    obtain ⟨hw1M2, ⟨x1, hx1, e1x⟩, ⟨y1, hy1, e1y⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, ⟨x2, hx2, e2x⟩, ⟨y2, hy2, e2y⟩⟩ := mem_filter.mp hw2
    obtain ⟨hw3M2, ⟨x3, hx3, e3x⟩, ⟨y3, hy3, e3y⟩⟩ := mem_filter.mp hw3
    have hshare : ∀ wa wb xa xb ya yb, wa ∈ MXY → wb ∈ MXY → wa ∈ L2 → wb ∈ L2 → wa ≠ wb →
        xa ∈ S1' → xb ∈ S1' → ya ∈ S2' → yb ∈ S2' →
        H.Adj wa xa → H.Adj wa ya → H.Adj wb xb → H.Adj wb yb →
        (xa = xb ∧ ya ≠ yb) ∨ (xa ≠ xb ∧ ya = yb) := by
      intro wa wb xa xb ya yb hwa hwb hwaL hwbL hwne hxa hxb hya hyb eax eay ebx eby
      by_cases hx : xa = xb
      · by_cases hy : ya = yb
        · subst hx; subst hy
          exact (hwne (huniq_pair wa hwa wb hwb xa hxa ya hya eax eay ebx eby)).elim
        · exact Or.inl ⟨hx, hy⟩
      · by_cases hy : ya = yb
        · exact Or.inr ⟨hx, hy⟩
        · exact (c8_no_match2 hc4 hno8 h01 h012 hr1 hr2 hr12 hS1sub hS2sub d12
            hxa hxb hx hya hyb hy (hS1a xa hxa) (hS1a xb hxb) (hS2a ya hya) (hS2a yb hyb)
            hwaL hwbL eax eay ebx eby).elim
    have h12s := hshare w1 w2 x1 x2 y1 y2 hw1 hw2 (hM2sub hw1M2) (hM2sub hw2M2) h12 hx1 hx2 hy1 hy2 e1x e1y e2x e2y
    have h13s := hshare w1 w3 x1 x3 y1 y3 hw1 hw3 (hM2sub hw1M2) (hM2sub hw3M2) h13 hx1 hx3 hy1 hy3 e1x e1y e3x e3y
    have h23s := hshare w2 w3 x2 x3 y2 y3 hw2 hw3 (hM2sub hw2M2) (hM2sub hw3M2) h23 hx2 hx3 hy2 hy3 e2x e2y e3x e3y
    have hno3 : ∀ (T : Finset W), T.card = 2 → ∀ u1 u2 u3, u1 ∈ T → u2 ∈ T → u3 ∈ T →
        u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → False := by
      intro T hTc u1 u2 u3 h1 h2 h3 n12 n13 n23
      have hc3 : ({u1, u2, u3} : Finset W).card = 3 := by
        rw [card_insert_of_notMem (by simp [n12, n13]), card_pair n23]
      have hle := Finset.card_le_card (show ({u1, u2, u3} : Finset W) ⊆ T by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      omega
    rcases h12s with ⟨hx12, hy12⟩ | ⟨hx12, hy12⟩ <;>
      rcases h13s with ⟨hx13, hy13⟩ | ⟨hx13, hy13⟩ <;>
      rcases h23s with ⟨hx23, hy23⟩ | ⟨hx23, hy23⟩
    · exact hno3 S2' hS2c y1 y2 y3 hy1 hy2 hy3 hy12 hy13 hy23
    · exact hx23 (hx12.symm.trans hx13)
    · exact hx13 (hx12.trans hx23)
    · exact hy12 (hy13.trans hy23.symm)
    · exact hx12 (hx13.trans hx23.symm)
    · exact hy13 (hy12.trans hy23)
    · exact hy23 (hy12.symm.trans hy13)
    · exact hno3 S1' hS1c x1 x2 x3 hx1 hx2 hx3 hx12 hx13 hx23
  refine ⟨hle2, fun hne => ?_⟩
  by_cases hc1 : MXY.card = 1
  · obtain ⟨w1, hw1⟩ := hne
    obtain ⟨_, ⟨x1, hx1, e1x⟩, ⟨y1, hy1, e1y⟩⟩ := mem_filter.mp hw1
    have hsub : ({x1, y1} : Finset W) ⊆ VXY := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨mem_union_left _ hx1, w1, hw1, e1x⟩
      · exact mem_filter.mpr ⟨mem_union_right _ hy1, w1, hw1, e1y⟩
    have hne_xy : x1 ≠ y1 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy1)
    have := Finset.card_le_card hsub; rw [card_pair hne_xy] at this; omega
  · have hc2 : MXY.card = 2 := by have := Finset.card_pos.mpr hne; omega
    obtain ⟨w1, w2, h12, hMXY_eq⟩ := Finset.card_eq_two.mp hc2
    have hw1 : w1 ∈ MXY := by rw [hMXY_eq]; simp
    have hw2 : w2 ∈ MXY := by rw [hMXY_eq]; simp
    obtain ⟨hw1M2, ⟨x1, hx1, e1x⟩, ⟨y1, hy1, e1y⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, ⟨x2, hx2, e2x⟩, ⟨y2, hy2, e2y⟩⟩ := mem_filter.mp hw2
    by_cases hx : x1 = x2
    · have hy : y1 ≠ y2 := by
        intro heq; subst hx; subst heq
        exact h12 (huniq_pair w1 hw1 w2 hw2 x1 hx1 y1 hy1 e1x e1y e2x e2y)
      have hsub : ({x1, y1, y2} : Finset W) ⊆ VXY := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_union_left _ hx1, w1, hw1, e1x⟩
        · exact mem_filter.mpr ⟨mem_union_right _ hy1, w1, hw1, e1y⟩
        · exact mem_filter.mpr ⟨mem_union_right _ hy2, w2, hw2, e2y⟩
      have hxy1 : x1 ≠ y1 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy1)
      have hxy2 : x1 ≠ y2 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy2)
      have := Finset.card_le_card hsub
      rw [card_insert_of_notMem (by simp [hxy1, hxy2]), card_pair hy] at this; omega
    · have hy : y1 = y2 := by
        by_contra hne_y
        exact c8_no_match2 hc4 hno8 h01 h012 hr1 hr2 hr12 hS1sub hS2sub d12
          hx1 hx2 hx hy1 hy2 hne_y (hS1a x1 hx1) (hS1a x2 hx2) (hS2a y1 hy1) (hS2a y2 hy2)
          (hM2sub hw1M2) (hM2sub hw2M2) e1x e1y e2x e2y
      have hsub : ({x1, x2, y1} : Finset W) ⊆ VXY := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_union_left _ hx1, w1, hw1, e1x⟩
        · exact mem_filter.mpr ⟨mem_union_left _ hx2, w2, hw2, e2x⟩
        · exact mem_filter.mpr ⟨mem_union_right _ hy1, w1, hw1, e1y⟩
      have hxy1 : x1 ≠ y1 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy1)
      have hxy2 : x2 ≠ y1 := fun h => (Finset.disjoint_left.mp d12) hx2 (h ▸ hy1)
      have := Finset.card_le_card hsub
      rw [card_insert_of_notMem (by simp [hx, hxy1]), card_pair hxy2] at this; omega
private lemma deg_L2_le2_and_mrule
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {a b c : W} {L0 A B C L1 L2 L3 M : Finset W}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (ha0 : a ∈ L0) (hb0 : b ∈ L0) (hc0 : c ∈ L0)
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2) (h0123 : Disjoint (L0 ∪ L1 ∪ L2) L3)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAc : A.card = 2) (hBc : B.card = 2) (hCc : C.card = 2)
    (hAsub : A ⊆ L1) (hBsub : B ⊆ L1) (hCsub : C ⊆ L1)
    (hL1_eq : L1 = A ∪ B ∪ C)
    (hA_adj : ∀ x ∈ A, H.Adj a x) (hB_adj : ∀ x ∈ B, H.Adj b x) (hC_adj : ∀ x ∈ C, H.Adj c x)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hM_sub : M ⊆ L2)
    (hM_two : ∀ w ∈ M,
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)) ∨
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)) ∨
      ((∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z))) :
    (∀ u ∈ L2 ∪ L3, ∀ w1 w2 p1 p2, w1 ∈ L2 → w2 ∈ L2 → w1 ≠ w2 →
      H.Adj u w1 → H.Adj u w2 → p1 ∈ L1 → p2 ∈ L1 → H.Adj w1 p1 → H.Adj w2 p2 →
      ¬ ((p1 ∈ A ∧ p2 ∈ B) ∨ (p1 ∈ A ∧ p2 ∈ C) ∨ (p1 ∈ B ∧ p2 ∈ C))) ∧
    (∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2) ∧
    (∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1) := by
  classical
  have hu_not_S01 : ∀ u ∈ L2 ∪ L3, u ∉ L0 ∪ L1 := by
    intro u hu huS
    rcases mem_union.mp hu with hu2 | hu3
    · exact (Finset.disjoint_left.mp h012) huS hu2
    · exact (Finset.disjoint_left.mp h0123) (mem_union_left _ huS) hu3
  have hcross : ∀ u ∈ L2 ∪ L3, ∀ w1 w2 p1 p2, w1 ∈ L2 → w2 ∈ L2 → w1 ≠ w2 →
      H.Adj u w1 → H.Adj u w2 → p1 ∈ L1 → p2 ∈ L1 → H.Adj w1 p1 → H.Adj w2 p2 →
      ¬ ((p1 ∈ A ∧ p2 ∈ B) ∨ (p1 ∈ A ∧ p2 ∈ C) ∨ (p1 ∈ B ∧ p2 ∈ C)) := by
    intro u hu w1 w2 p1 p2 hw1 hw2 hw12 huw1 huw2 hp1 hp2 hw1p1 hw2p2 hdiff
    rcases hdiff with ⟨hp1A, hp2B⟩ | ⟨hp1A, hp2C⟩ | ⟨hp1B, hp2C⟩
    · exact c8_cross_sector_step hno8 h01 h012 ha0 hb0 hc0 hab_ne hbc_ne hca_ne hbc hca
        hp1 hp2 (fun h => (Finset.disjoint_left.mp hAB) hp1A (h ▸ hp2B))
        (hA_adj p1 hp1A) (hB_adj p2 hp2B) hw1 hw2 hw12 (hu_not_S01 u hu) huw1 huw2 hw1p1 hw2p2
    · exact c8_cross_sector_step hno8 h01 h012 ha0 hc0 hb0 hca_ne.symm hbc_ne.symm hab_ne.symm hbc.symm hab.symm
        hp1 hp2 (fun h => (Finset.disjoint_left.mp hAC) hp1A (h ▸ hp2C))
        (hA_adj p1 hp1A) (hC_adj p2 hp2C) hw1 hw2 hw12 (hu_not_S01 u hu) huw1 huw2 hw1p1 hw2p2
    · exact c8_cross_sector_step hno8 h01 h012 hb0 hc0 ha0 hbc_ne hca_ne hab_ne hca hab
        hp1 hp2 (fun h => (Finset.disjoint_left.mp hBC) hp1B (h ▸ hp2C))
        (hB_adj p1 hp1B) (hC_adj p2 hp2C) hw1 hw2 hw12 (hu_not_S01 u hu) huw1 huw2 hw1p1 hw2p2
  have hsec : ∀ p ∈ L1, p ∈ A ∨ p ∈ B ∨ p ∈ C := by
    intro p hp; rw [hL1_eq] at hp
    rcases mem_union.mp hp with hAB' | hC'
    · rcases mem_union.mp hAB' with hA' | hB'
      · exact Or.inl hA'
      · exact Or.inr (Or.inl hB')
    · exact Or.inr (Or.inr hC')
  have hdeg2 : ∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2 := by
    intro u hu
    by_contra hgt
    push Not at hgt
    obtain ⟨w1, hw1, w2, hw2, w3, hw3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    obtain ⟨huw1, hw1L2⟩ := mem_inter.mp hw1
    obtain ⟨huw2, hw2L2⟩ := mem_inter.mp hw2
    obtain ⟨huw3, hw3L2⟩ := mem_inter.mp hw3
    have e1 := (H.mem_neighborFinset u w1).mp huw1
    have e2 := (H.mem_neighborFinset u w2).mp huw2
    have e3 := (H.mem_neighborFinset u w3).mp huw3
    obtain ⟨p1, hp1, hw1p1⟩ := hL2_par w1 hw1L2
    obtain ⟨p2, hp2, hw2p2⟩ := hL2_par w2 hw2L2
    obtain ⟨p3, hp3, hw3p3⟩ := hL2_par w3 hw3L2
    have hsame_p : ∀ wi wj pi pj, wi ≠ wj → H.Adj u wi → H.Adj u wj →
        pi ∈ L1 → H.Adj wi pi → H.Adj wj pj → pi ≠ pj := by
      intro wi wj pi pj hwij hui huj hpi hwip hwjp heq
      subst heq
      rcases hc4 wi u wj pi hui.symm huj hwjp hwip.symm with h | h
      · exact hwij h
      · exact hu_not_S01 u hu (h ▸ mem_union_right _ hpi)
    have hp12 := hsame_p w1 w2 p1 p2 h12 e1 e2 hp1 hw1p1 hw2p2
    have hp13 := hsame_p w1 w3 p1 p3 h13 e1 e3 hp1 hw1p1 hw3p3
    have hp23 := hsame_p w2 w3 p2 p3 h23 e2 e3 hp2 hw2p2 hw3p3
    have hsame_s : ∀ wi wj pi pj, wi ∈ L2 → wj ∈ L2 → wi ≠ wj → H.Adj u wi → H.Adj u wj →
        pi ∈ L1 → pj ∈ L1 → H.Adj wi pi → H.Adj wj pj →
        (pi ∈ A ∧ pj ∈ A) ∨ (pi ∈ B ∧ pj ∈ B) ∨ (pi ∈ C ∧ pj ∈ C) := by
      intro wi wj pi pj hwi hwj hwij hui huj hpi hpj hwip hwjp
      have h1 := hcross u hu wi wj pi pj hwi hwj hwij hui huj hpi hpj hwip hwjp
      have h2 := hcross u hu wj wi pj pi hwj hwi hwij.symm huj hui hpj hpi hwjp hwip
      rcases hsec pi hpi with hA1 | hB1 | hC1 <;> rcases hsec pj hpj with hA2 | hB2 | hC2
      · exact Or.inl ⟨hA1, hA2⟩
      · exact (h1 (Or.inl ⟨hA1, hB2⟩)).elim
      · exact (h1 (Or.inr (Or.inl ⟨hA1, hC2⟩))).elim
      · exact (h2 (Or.inl ⟨hA2, hB1⟩)).elim
      · exact Or.inr (Or.inl ⟨hB1, hB2⟩)
      · exact (h1 (Or.inr (Or.inr ⟨hB1, hC2⟩))).elim
      · exact (h2 (Or.inr (Or.inl ⟨hA2, hC1⟩))).elim
      · exact (h2 (Or.inr (Or.inr ⟨hB2, hC1⟩))).elim
      · exact Or.inr (Or.inr ⟨hC1, hC2⟩)
    have h12s := hsame_s w1 w2 p1 p2 hw1L2 hw2L2 h12 e1 e2 hp1 hp2 hw1p1 hw2p2
    have h13s := hsame_s w1 w3 p1 p3 hw1L2 hw3L2 h13 e1 e3 hp1 hp3 hw1p1 hw3p3
    have hcard3 : ({p1, p2, p3} : Finset W).card = 3 := by
      rw [card_insert_of_notMem (by simp [hp12, hp13]), card_pair hp23]
    rcases h12s with ⟨h1A, h2A⟩ | ⟨h1B, h2B⟩ | ⟨h1C, h2C⟩
    · have h3A : p3 ∈ A := by
        rcases h13s with ⟨_, h3A⟩ | ⟨h1B, _⟩ | ⟨h1C, _⟩
        · exact h3A
        · exact ((Finset.disjoint_left.mp hAB) h1A h1B).elim
        · exact ((Finset.disjoint_left.mp hAC) h1A h1C).elim
      have hle := Finset.card_le_card (show ({p1, p2, p3} : Finset W) ⊆ A by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      omega
    · have h3B : p3 ∈ B := by
        rcases h13s with ⟨h1A, _⟩ | ⟨_, h3B⟩ | ⟨h1C, _⟩
        · exact ((Finset.disjoint_left.mp hAB) h1A h1B).elim
        · exact h3B
        · exact ((Finset.disjoint_left.mp hBC) h1B h1C).elim
      have hle := Finset.card_le_card (show ({p1, p2, p3} : Finset W) ⊆ B by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      omega
    · have h3C : p3 ∈ C := by
        rcases h13s with ⟨h1A, _⟩ | ⟨h1B, _⟩ | ⟨_, h3C⟩
        · exact ((Finset.disjoint_left.mp hAC) h1A h1C).elim
        · exact ((Finset.disjoint_left.mp hBC) h1B h1C).elim
        · exact h3C
      have hle := Finset.card_le_card (show ({p1, p2, p3} : Finset W) ⊆ C by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      omega
  have hmrule : ∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1 := by
    intro u hu w hwM huw
    refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
    by_contra h12
    have hwL2 : w ∈ L2 := hM_sub hwM
    have hw1L2 : w1 ∈ L2 := (mem_inter.mp hw1).2
    have hw2L2 : w2 ∈ L2 := (mem_inter.mp hw2).2
    have huw1 : H.Adj u w1 := (H.mem_neighborFinset u w1).mp (mem_inter.mp hw1).1
    have huw2 : H.Adj u w2 := (H.mem_neighborFinset u w2).mp (mem_inter.mp hw2).1
    have ⟨w', hw'L2, huw', hww'⟩ : ∃ w' ∈ L2, H.Adj u w' ∧ w ≠ w' := by
      by_cases h : w = w1
      · exact ⟨w2, hw2L2, huw2, h ▸ h12⟩
      · exact ⟨w1, hw1L2, huw1, h⟩
    obtain ⟨p', hp', hw'p'⟩ := hL2_par w' hw'L2
    rcases hsec p' hp' with hp'A | hp'B | hp'C
    · rcases hM_two w hwM with ⟨_, ⟨y, hyB, hwy⟩⟩ | ⟨_, ⟨z, hzC, hwz⟩⟩ | ⟨⟨y, hyB, hwy⟩, _⟩
      · exact hcross u hu w' w p' y hw'L2 hwL2 hww'.symm huw' huw hp' (hBsub hyB) hw'p' hwy (Or.inl ⟨hp'A, hyB⟩)
      · exact hcross u hu w' w p' z hw'L2 hwL2 hww'.symm huw' huw hp' (hCsub hzC) hw'p' hwz (Or.inr (Or.inl ⟨hp'A, hzC⟩))
      · exact hcross u hu w' w p' y hw'L2 hwL2 hww'.symm huw' huw hp' (hBsub hyB) hw'p' hwy (Or.inl ⟨hp'A, hyB⟩)
    · rcases hM_two w hwM with ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨_, ⟨z, hzC, hwz⟩⟩
      · exact hcross u hu w w' x p' hwL2 hw'L2 hww' huw huw' (hAsub hxA) hp' hwx hw'p' (Or.inl ⟨hxA, hp'B⟩)
      · exact hcross u hu w w' x p' hwL2 hw'L2 hww' huw huw' (hAsub hxA) hp' hwx hw'p' (Or.inl ⟨hxA, hp'B⟩)
      · exact hcross u hu w' w p' z hw'L2 hwL2 hww'.symm huw' huw hp' (hCsub hzC) hw'p' hwz (Or.inr (Or.inr ⟨hp'B, hzC⟩))
    · rcases hM_two w hwM with ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨y, hyB, hwy⟩, _⟩
      · exact hcross u hu w w' x p' hwL2 hw'L2 hww' huw huw' (hAsub hxA) hp' hwx hw'p' (Or.inr (Or.inl ⟨hxA, hp'C⟩))
      · exact hcross u hu w w' x p' hwL2 hw'L2 hww' huw huw' (hAsub hxA) hp' hwx hw'p' (Or.inr (Or.inl ⟨hxA, hp'C⟩))
      · exact hcross u hu w w' y p' hwL2 hw'L2 hww' huw huw' (hBsub hyB) hp' hwy hw'p' (Or.inr (Or.inr ⟨hyB, hp'C⟩))
  exact ⟨hcross, hdeg2, hmrule⟩
private lemma leaf_case_thirty_three
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {a b c c1 c2 : W} {L0 A B C L1 L2 L3 M M2 M3 M_AB M_AC M_BC V_AB V_AC V_BC : Finset W}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (ha0 : a ∈ L0) (hb0 : b ∈ L0) (hc0 : c ∈ L0)
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2) (_h0123 : Disjoint (L0 ∪ L1 ∪ L2) L3)
    (hS0123_card : (L0 ∪ L1 ∪ L2 ∪ L3).card = 9 + L2.card + L3.card)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAc : A.card = 2) (hBc : B.card = 2) (hCc : C.card = 2)
    (hAsub : A ⊆ L1) (hBsub : B ⊆ L1) (hCsub : C ⊆ L1)
    (hL1_eq : L1 = A ∪ B ∪ C)
    (hc12_ne : c1 ≠ c2) (hC_eq : C = {c1, c2}) (hc12 : H.Adj c1 c2)
    (hA_adj : ∀ x ∈ A, H.Adj a x) (hB_adj : ∀ x ∈ B, H.Adj b x) (hC_adj : ∀ x ∈ C, H.Adj c x)
    (hdeg_A_L2 : ∀ x ∈ A, (H.neighborFinset x ∩ L2).card = 3)
    (hdeg_B_L2 : ∀ y ∈ B, (H.neighborFinset y ∩ L2).card = 3)
    (hdeg_C_L2 : ∀ z ∈ C, (H.neighborFinset z ∩ L2).card = 2)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hL2_nbrs_split : ∀ w ∈ L2,
      (H.neighborFinset w ∩ L1).card + (H.neighborFinset w ∩ L2).card +
        (H.neighborFinset w ∩ L3).card = 4)
    (hL1_deg_split : ∀ w : W,
      (H.neighborFinset w ∩ L1).card =
        (H.neighborFinset w ∩ A).card + (H.neighborFinset w ∩ B).card +
          (H.neighborFinset w ∩ C).card)
    (hle1_A : ∀ w ∈ L2, (H.neighborFinset w ∩ A).card ≤ 1)
    (hle1_B : ∀ w ∈ L2, (H.neighborFinset w ∩ B).card ≤ 1)
    (hle1_C : ∀ w ∈ L2, (H.neighborFinset w ∩ C).card ≤ 1)
    (hL2_degL1_bounds : ∀ w ∈ L2, 1 ≤ (H.neighborFinset w ∩ L1).card ∧ (H.neighborFinset w ∩ L1).card ≤ 3)
    (hM_eq : M = L2.filter (fun w => 2 ≤ (H.neighborFinset w ∩ L1).card))
    (hM2_eq : M2 = L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 2))
    (hM3_eq : M3 = L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 3))
    (hM_eq_M23 : M = M2 ∪ M3) (hM_card_eq : M.card = M2.card + M3.card)
    (hL2_card_formula : L2.card + 2 * M3.card + M2.card = ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card)
    (hM_two : ∀ w ∈ M,
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)) ∨
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)) ∨
      ((∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)))
    (h3port_iso : ∀ w0 ∈ M3, ∀ w1 ∈ M, w1 = w0)
    (hMAB_eq : M_AB = M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)))
    (hMAC_eq : M_AC = M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)))
    (hMBC_eq : M_BC = M2.filter (fun w => (∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)))
    (hVAB_eq : V_AB = (A ∪ B).filter (fun u => ∃ w ∈ M_AB, H.Adj w u))
    (hVAC_eq : V_AC = (A ∪ C).filter (fun u => ∃ w ∈ M_AC, H.Adj w u))
    (hVBC_eq : V_BC = (B ∪ C).filter (fun u => ∃ w ∈ M_BC, H.Adj w u))
    (hM2_card_sum : M2.card = M_AB.card + M_AC.card + M_BC.card)
    (hM2_disj_AC_BC : Disjoint M_AC M_BC)
    (hV_disj_AB_AC : Disjoint V_AB V_AC) (hV_disj_AB_BC : Disjoint V_AB V_BC)
    (hAB_b : M_AB.card ≤ 2 ∧ (M_AB.Nonempty → M_AB.card + 1 ≤ V_AB.card))
    (hAC_b : M_AC.card ≤ 2 ∧ (M_AC.Nonempty → M_AC.card + 1 ≤ V_AC.card))
    (hBC_b : M_BC.card ≤ 2 ∧ (M_BC.Nonempty → M_BC.card + 1 ≤ V_BC.card))
    (hcross : ∀ u ∈ L2 ∪ L3, ∀ w1 w2 p1 p2, w1 ∈ L2 → w2 ∈ L2 → w1 ≠ w2 →
      H.Adj u w1 → H.Adj u w2 → p1 ∈ L1 → p2 ∈ L1 → H.Adj w1 p1 → H.Adj w2 p2 →
      ¬ ((p1 ∈ A ∧ p2 ∈ B) ∨ (p1 ∈ A ∧ p2 ∈ C) ∨ (p1 ∈ B ∧ p2 ∈ C)))
    (hdeg_L2_le2 : ∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2)
    (hmrule_L2 : ∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1) :
    33 ≤ Fintype.card W := by
  classical
  have hM_sub : M ⊆ L2 := hM_eq ▸ Finset.filter_subset _ _
  have hc1C : c1 ∈ C := by rw [hC_eq]; simp
  have hc2C : c2 ∈ C := by rw [hC_eq]; simp
  have h_r_l1 : ∀ x ∈ L0, ∀ y ∈ L1, x ≠ y := fun x hx y hy h => (Finset.disjoint_left.mp h01) hx (h ▸ hy)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have he1_eq : ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card = 16 := by
    rw [hL1_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.sum_union hAB]
    rw [Finset.sum_congr rfl hdeg_A_L2, Finset.sum_congr rfl hdeg_B_L2, Finset.sum_congr rfl hdeg_C_L2]
    rw [Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hAc, hBc, hCc]
  let L2_Z : Finset W := L2.filter (fun w => ∃ z ∈ C, H.Adj w z)
  let L2_XY : Finset W := L2 \ L2_Z
  have hL2Z_card : L2_Z.card = 4 := by
    have hsum : ∑ z ∈ C, (H.neighborFinset z ∩ L2).card = 4 := by
      rw [Finset.sum_congr rfl hdeg_C_L2, Finset.sum_const, smul_eq_mul, hCc]
    have hsum2 : ∑ w ∈ L2_Z, (H.neighborFinset w ∩ C).card = 4 := by
      rw [← hsum, double_count_adj H C L2]
      have hdisj : Disjoint L2_Z L2_XY := Finset.disjoint_sdiff
      have hunion : L2_Z ∪ L2_XY = L2 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hsp := Finset.sum_union (f := fun w => (H.neighborFinset w ∩ C).card) hdisj
      rw [hunion] at hsp; rw [hsp]
      have hzero : ∀ w ∈ L2_XY, (H.neighborFinset w ∩ C).card = 0 := by
        intro w hw
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, z, (mem_inter.mp hz).2,
          (H.mem_neighborFinset w z).mp (mem_inter.mp hz).1⟩)
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, add_zero]
    have h1 : ∀ w ∈ L2_Z, (H.neighborFinset w ∩ C).card = 1 := by
      intro w hw
      obtain ⟨hwL2, z, hzC, hwz⟩ := mem_filter.mp hw
      have hge := Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hzC⟩⟩
      have hle := hle1_C w hwL2; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hsum2
    exact hsum2
  have hkill_leaf_c8 : ∀ {r1 r2 : W} {S1' : Finset W} {p w1 w2 z z' : W},
      r1 ∈ L0 → r2 ∈ L0 → r1 ≠ r2 → r1 ≠ c → r2 ≠ c →
      H.Adj r1 r2 → H.Adj r2 c → H.Adj r1 p → p ∈ S1' → S1' ⊆ L1 → Disjoint S1' C →
      w1 ∈ L2 → w2 ∈ L2 → w1 ≠ w2 → H.Adj w1 p → H.Adj w1 w2 →
      z ∈ C → z' ∈ C → z ≠ z' → H.Adj w2 z → H.Adj z z' → False := by
    intro r1 r2 S1' p w1 w2 z z' hr1 hr2 hr12 hr1c hr2c er12 er2c er1p hpS hSsub dSC
      hw1L2 hw2L2 hw12 hw1p h12 hzC hz'C hzz'_ne hw2z hzz'
    have hpL1 : p ∈ L1 := hSsub hpS
    have hnd : [r1, p, w1, w2, z, z', c, r2].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨h_r_l1 r1 hr1 p hpL1, h_s_w r1 (mem_union_left _ hr1) w1 hw1L2,
          h_s_w r1 (mem_union_left _ hr1) w2 hw2L2, h_r_l1 r1 hr1 z (hCsub hzC),
          h_r_l1 r1 hr1 z' (hCsub hz'C), hr1c, hr12⟩,
        ⟨h_s_w p (mem_union_right _ hpL1) w1 hw1L2, h_s_w p (mem_union_right _ hpL1) w2 hw2L2,
          (fun h => (Finset.disjoint_left.mp dSC) hpS (h ▸ hzC)),
          (fun h => (Finset.disjoint_left.mp dSC) hpS (h ▸ hz'C)),
          (h_r_l1 c hc0 p hpL1).symm, (h_r_l1 r2 hr2 p hpL1).symm⟩,
        ⟨hw12, (h_s_w z (mem_union_right _ (hCsub hzC)) w1 hw1L2).symm,
          (h_s_w z' (mem_union_right _ (hCsub hz'C)) w1 hw1L2).symm,
          (h_s_w c (mem_union_left _ hc0) w1 hw1L2).symm,
          (h_s_w r2 (mem_union_left _ hr2) w1 hw1L2).symm⟩,
        ⟨(h_s_w z (mem_union_right _ (hCsub hzC)) w2 hw2L2).symm,
          (h_s_w z' (mem_union_right _ (hCsub hz'C)) w2 hw2L2).symm,
          (h_s_w c (mem_union_left _ hc0) w2 hw2L2).symm,
          (h_s_w r2 (mem_union_left _ hr2) w2 hw2L2).symm⟩,
        ⟨hzz'_ne, (h_r_l1 c hc0 z (hCsub hzC)).symm, (h_r_l1 r2 hr2 z (hCsub hzC)).symm⟩,
        ⟨(h_r_l1 c hc0 z' (hCsub hz'C)).symm, (h_r_l1 r2 hr2 z' (hCsub hz'C)).symm⟩,
        hr2c.symm⟩
    exact hno8 (cycle8_of_adj hnd er1p hw1p.symm h12 hw2z hzz' (hC_adj z' hz'C).symm er2c.symm er12.symm)
  have hno_edge_XY_Z : ∀ w1 ∈ L2_XY, ∀ w2 ∈ L2_Z, ¬ H.Adj w1 w2 := by
    intro w1 hw1 w2 hw2 h12
    have hw1L2 : w1 ∈ L2 := (mem_sdiff.mp hw1).1
    obtain ⟨hw2L2, z, hzC, hw2z⟩ := mem_filter.mp hw2
    obtain ⟨z', hz'C, hzz'_ne, hzz'⟩ : ∃ z' ∈ C, z ≠ z' ∧ H.Adj z z' := by
      rw [hC_eq] at hzC; simp only [mem_insert, mem_singleton] at hzC
      rcases hzC with rfl | rfl
      · exact ⟨c2, hc2C, hc12_ne, hc12⟩
      · exact ⟨c1, hc1C, hc12_ne.symm, hc12.symm⟩
    obtain ⟨p, hpL1, hw1p⟩ := hL2_par w1 hw1L2
    have hp_notC : p ∉ C := fun h => (mem_sdiff.mp hw1).2 (mem_filter.mpr ⟨hw1L2, p, h, hw1p⟩)
    rw [hL1_eq] at hpL1
    rcases mem_union.mp hpL1 with hpAB | hpC
    · rcases mem_union.mp hpAB with hpA | hpB
      · exact hkill_leaf_c8 ha0 hb0 hab_ne hca_ne.symm hbc_ne hab hbc (hA_adj p hpA) hpA hAsub hAC
          hw1L2 hw2L2 (H.ne_of_adj h12) hw1p h12 hzC hz'C hzz'_ne hw2z hzz'
      · exact hkill_leaf_c8 hb0 ha0 hab_ne.symm hbc_ne hca_ne.symm hab.symm hca.symm (hB_adj p hpB) hpB hBsub hBC
          hw1L2 hw2L2 (H.ne_of_adj h12) hw1p h12 hzC hz'C hzz'_ne hw2z hzz'
    · exact hp_notC hpC
  have hno_edge_c1_c2 : ∀ w1 ∈ L2, ∀ w2 ∈ L2, H.Adj w1 c1 → H.Adj w2 c2 → ¬ H.Adj w1 w2 := by
    intro w1 hw1 w2 hw2 e1 e2 h12
    rcases hc4 c1 w1 w2 c2 e1.symm h12 e2 hc12.symm with h | h
    · exact h_s_w c1 (mem_union_right _ (hCsub hc1C)) w2 hw2 h
    · exact h_s_w c2 (mem_union_right _ (hCsub hc2C)) w1 hw1 h.symm
  have hmport_Z_deg0 : ∀ w ∈ L2_Z ∩ M, (H.neighborFinset w ∩ L2).card = 0 := by
    intro w hw
    obtain ⟨hwZ, hwM⟩ := mem_inter.mp hw
    obtain ⟨hwL2, z, hzC, hwz⟩ := mem_filter.mp hwZ
    obtain ⟨z', hz'C, hzz'_ne, hzz'⟩ : ∃ z' ∈ C, z ≠ z' ∧ H.Adj z z' := by
      rw [hC_eq] at hzC; simp only [mem_insert, mem_singleton] at hzC
      rcases hzC with rfl | rfl
      · exact ⟨c2, hc2C, hc12_ne, hc12⟩
      · exact ⟨c1, hc1C, hc12_ne.symm, hc12.symm⟩
    have hp_ex : ∃ p ∈ A ∪ B, H.Adj w p := by
      rcases hM_two w hwM with ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨y, hyB, hwy⟩, _⟩
      · exact ⟨x, mem_union_left _ hxA, hwx⟩
      · exact ⟨x, mem_union_left _ hxA, hwx⟩
      · exact ⟨y, mem_union_right _ hyB, hwy⟩
    obtain ⟨p, hpAB, hwp⟩ := hp_ex
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hwu_m, huL2⟩ := mem_inter.mp hu
    have hwu : H.Adj w u := (H.mem_neighborFinset w u).mp hwu_m
    by_cases huZ : u ∈ L2_Z
    · obtain ⟨_, zu, hzuC, huzu⟩ := mem_filter.mp huZ
      by_cases hzeq : zu = z
      · subst hzeq
        rcases mem_union.mp hpAB with hpA | hpB
        · exact hkill_leaf_c8 ha0 hb0 hab_ne hca_ne.symm hbc_ne hab hbc (hA_adj p hpA) hpA hAsub hAC
            hwL2 huL2 (H.ne_of_adj hwu) hwp hwu hzC hz'C hzz'_ne huzu hzz'
        · exact hkill_leaf_c8 hb0 ha0 hab_ne.symm hbc_ne hca_ne.symm hab.symm hca.symm (hB_adj p hpB) hpB hBsub hBC
            hwL2 huL2 (H.ne_of_adj hwu) hwp hwu hzC hz'C hzz'_ne huzu hzz'
      · rw [hC_eq] at hzC hzuC; simp only [mem_insert, mem_singleton] at hzC hzuC
        rcases hzC with rfl | rfl <;> rcases hzuC with rfl | rfl
        · exact hzeq rfl
        · exact hno_edge_c1_c2 w hwL2 u huL2 hwz huzu hwu
        · exact hno_edge_c1_c2 u huL2 w hwL2 huzu hwz hwu.symm
        · exact hzeq rfl
    · exact hno_edge_XY_Z u (mem_sdiff.mpr ⟨huL2, huZ⟩) w hwZ hwu.symm
  have hno_both_AC_BC : ¬ (M_AC.Nonempty ∧ M_BC.Nonempty) := by
    rintro ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM2_disj_AC_BC) hw1 (h ▸ hw2)
    rw [hMAC_eq] at hw1; rw [hMBC_eq] at hw2
    obtain ⟨hw1M2, ⟨x, hxA, hw1x⟩, ⟨z1, hz1C, hw1z1⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, ⟨y, hyB, hw2y⟩, ⟨z2, hz2C, hw2z2⟩⟩ := mem_filter.mp hw2
    have hw1L2 : w1 ∈ L2 := (mem_filter.mp (hM2_eq ▸ hw1M2)).1
    have hw2L2 : w2 ∈ L2 := (mem_filter.mp (hM2_eq ▸ hw2M2)).1
    by_cases hz : z1 = z2
    · subst hz
      exact c8_no_pivot hno8 h01 h012 ha0 hc0 hb0 hca_ne.symm hbc_ne.symm hab_ne.symm hca.symm hbc.symm
        hAsub hCsub hBsub hAC hAB hBC.symm hxA hz1C hyB (hA_adj x hxA) (hB_adj y hyB)
        hw1L2 hw2L2 hw12 hw1x hw1z1 hw2z2 hw2y
    · have hzz : H.Adj z1 z2 := by
        rw [hC_eq] at hz1C hz2C; simp only [mem_insert, mem_singleton] at hz1C hz2C
        rcases hz1C with rfl | rfl <;> rcases hz2C with rfl | rfl
        · exact (hz rfl).elim
        · exact hc12
        · exact hc12.symm
        · exact (hz rfl).elim
      have hnd : [a, x, w1, z1, z2, w2, y, b].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h_r_l1 a ha0 x (hAsub hxA), h_s_w a (mem_union_left _ ha0) w1 hw1L2,
            h_r_l1 a ha0 z1 (hCsub hz1C), h_r_l1 a ha0 z2 (hCsub hz2C),
            h_s_w a (mem_union_left _ ha0) w2 hw2L2, h_r_l1 a ha0 y (hBsub hyB), hab_ne⟩,
          ⟨h_s_w x (mem_union_right _ (hAsub hxA)) w1 hw1L2,
            (fun h => (Finset.disjoint_left.mp hAC) hxA (h ▸ hz1C)),
            (fun h => (Finset.disjoint_left.mp hAC) hxA (h ▸ hz2C)),
            h_s_w x (mem_union_right _ (hAsub hxA)) w2 hw2L2,
            (fun h => (Finset.disjoint_left.mp hAB) hxA (h ▸ hyB)),
            (h_r_l1 b hb0 x (hAsub hxA)).symm⟩,
          ⟨(h_s_w z1 (mem_union_right _ (hCsub hz1C)) w1 hw1L2).symm,
            (h_s_w z2 (mem_union_right _ (hCsub hz2C)) w1 hw1L2).symm, hw12,
            (h_s_w y (mem_union_right _ (hBsub hyB)) w1 hw1L2).symm,
            (h_s_w b (mem_union_left _ hb0) w1 hw1L2).symm⟩,
          ⟨hz, h_s_w z1 (mem_union_right _ (hCsub hz1C)) w2 hw2L2,
            (fun h => (Finset.disjoint_left.mp hBC) hyB (h ▸ hz1C)),
            (h_r_l1 b hb0 z1 (hCsub hz1C)).symm⟩,
          ⟨h_s_w z2 (mem_union_right _ (hCsub hz2C)) w2 hw2L2,
            (fun h => (Finset.disjoint_left.mp hBC) hyB (h ▸ hz2C)),
            (h_r_l1 b hb0 z2 (hCsub hz2C)).symm⟩,
          ⟨(h_s_w y (mem_union_right _ (hBsub hyB)) w2 hw2L2).symm,
            (h_s_w b (mem_union_left _ hb0) w2 hw2L2).symm⟩,
          (h_r_l1 b hb0 y (hBsub hyB)).symm⟩
      exact hno8 (cycle8_of_adj hnd (hA_adj x hxA) hw1x.symm hw1z1 hzz hw2z2.symm hw2y (hB_adj y hyB).symm hab.symm)
  let L3_Z : Finset W := L3.filter (fun t => ∃ w ∈ L2_Z, H.Adj t w)
  let L3_XY : Finset W := L3.filter (fun t => ∃ w ∈ L2_XY, H.Adj t w)
  have hL3_disj : Disjoint L3_Z L3_XY := by
    rw [Finset.disjoint_left]
    intro t htZ htXY
    obtain ⟨htL3, wZ, hwZ, htwZ⟩ := mem_filter.mp htZ
    obtain ⟨_, wXY, hwXY, htwXY⟩ := mem_filter.mp htXY
    have hwZL2 : wZ ∈ L2 := (mem_filter.mp hwZ).1
    have hwXYL2 : wXY ∈ L2 := (mem_sdiff.mp hwXY).1
    have hne_w : wXY ≠ wZ := fun h => (mem_sdiff.mp hwXY).2 (h ▸ hwZ)
    obtain ⟨_, z, hzC, hwZz⟩ := mem_filter.mp hwZ
    obtain ⟨p, hpL1, hwXYp⟩ := hL2_par wXY hwXYL2
    have hp_notC : p ∉ C := fun h => (mem_sdiff.mp hwXY).2 (mem_filter.mpr ⟨hwXYL2, p, h, hwXYp⟩)
    rw [hL1_eq] at hpL1
    rcases mem_union.mp hpL1 with hpAB | hpC
    · rcases mem_union.mp hpAB with hpA | hpB
      · exact hcross t (mem_union_right _ htL3) wXY wZ p z hwXYL2 hwZL2 hne_w htwXY htwZ
          (hAsub hpA) (hCsub hzC) hwXYp hwZz (Or.inr (Or.inl ⟨hpA, hzC⟩))
      · exact hcross t (mem_union_right _ htL3) wXY wZ p z hwXYL2 hwZL2 hne_w htwXY htwZ
          (hBsub hpB) (hCsub hzC) hwXYp hwZz (Or.inr (Or.inr ⟨hpB, hzC⟩))
    · exact hp_notC hpC
  have hL3_sum : L3_Z.card + L3_XY.card ≤ L3.card := by
    rw [← Finset.card_union_of_disjoint hL3_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  let M_XY : Finset W := L2_XY ∩ M
  let S1_XY : Finset W := L2_XY \ M
  have hL2XY_eq : M_XY ∪ S1_XY = L2_XY := by
    dsimp only [M_XY, S1_XY]; rw [Finset.union_comm]; exact Finset.sdiff_union_inter L2_XY M
  have hMXY_eq : M_XY = M_AB := by
    ext w
    rw [hMAB_eq]
    simp only [M_XY, L2_XY, L2_Z, mem_inter, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨⟨hwL2, hnotZ⟩, hwM⟩
      have hnot3 : w ∉ M3 := by
        intro hw3
        have hd3 := (mem_filter.mp (hM3_eq ▸ hw3)).2
        have hsp := hL1_deg_split w
        have hA1 := hle1_A w hwL2; have hB1 := hle1_B w hwL2
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ C).card)
        exact hnotZ ⟨hwL2, z, (mem_inter.mp hz).2, (H.mem_neighborFinset w z).mp (mem_inter.mp hz).1⟩
      have hw2 : w ∈ M2 := by
        rw [hM_eq_M23] at hwM; rcases mem_union.mp hwM with h | h; exact h; exact (hnot3 h).elim
      rcases hM_two w hwM with h | ⟨_, z, hzC, hwz⟩ | ⟨_, z, hzC, hwz⟩
      · exact ⟨hw2, h⟩
      · exact (hnotZ ⟨hwL2, z, hzC, hwz⟩).elim
      · exact (hnotZ ⟨hwL2, z, hzC, hwz⟩).elim
    · rintro ⟨hw2, hA, hB⟩
      have hwL2 : w ∈ L2 := (mem_filter.mp (hM2_eq ▸ hw2)).1
      have hwM : w ∈ M := by rw [hM_eq_M23]; exact mem_union_left _ hw2
      refine ⟨⟨hwL2, fun ⟨_, z, hzC, hwz⟩ => ?_⟩, hwM⟩
      have hd2 := (mem_filter.mp (hM2_eq ▸ hw2)).2
      have hsp := hL1_deg_split w
      obtain ⟨x, hxA, hwx⟩ := hA; obtain ⟨y, hyB, hwy⟩ := hB
      have pA : 1 ≤ (H.neighborFinset w ∩ A).card :=
        Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨(H.mem_neighborFinset w x).mpr hwx, hxA⟩⟩
      have pB : 1 ≤ (H.neighborFinset w ∩ B).card :=
        Finset.card_pos.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset w y).mpr hwy, hyB⟩⟩
      have pC : 1 ≤ (H.neighborFinset w ∩ C).card :=
        Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hzC⟩⟩
      omega
  have hL2XY_nbr_eq : ∀ u ∈ L2_XY, H.neighborFinset u ∩ L2 = H.neighborFinset u ∩ L2_XY := by
    intro u hu; ext w; simp only [mem_inter, H.mem_neighborFinset]
    exact ⟨fun ⟨huw, hwL2⟩ => ⟨huw, mem_sdiff.mpr ⟨hwL2, fun hwZ => hno_edge_XY_Z u hu w hwZ huw⟩⟩,
      fun ⟨huw, hwXY⟩ => ⟨huw, (mem_sdiff.mp hwXY).1⟩⟩
  have hL2XY_L3_eq : ∀ u ∈ L2_XY, H.neighborFinset u ∩ L3 = H.neighborFinset u ∩ L3_XY := by
    intro u hu; ext t; simp only [mem_inter, L3_XY, mem_filter, H.mem_neighborFinset]
    exact ⟨fun ⟨hut, htL3⟩ => ⟨hut, htL3, u, hu, hut.symm⟩, fun ⟨hut, htL3, _⟩ => ⟨hut, htL3⟩⟩
  have hL3XY_bound : 2 * M_XY.card + S1_XY.card ≤ 2 * L3_XY.card := by
    refine master_multiport_bound H M_XY S1_XY L3_XY
      (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right) ?_ ?_ ?_ ?_
    · intro w hw
      rw [hL2XY_eq]
      have hwXY : w ∈ L2_XY := (mem_inter.mp hw).1
      have hwL2 : w ∈ L2 := (mem_sdiff.mp hwXY).1
      have hwM2 : w ∈ M2 := (mem_filter.mp (hMAB_eq ▸ (hMXY_eq ▸ hw))).1
      rw [← hL2XY_nbr_eq w hwXY, ← hL2XY_L3_eq w hwXY]
      have htot := hL2_nbrs_split w hwL2
      have hd2 := (mem_filter.mp (hM2_eq ▸ hwM2)).2
      omega
    · intro u hu
      rw [hL2XY_eq]
      have huXY : u ∈ L2_XY := (mem_sdiff.mp hu).1
      have huL2 : u ∈ L2 := (mem_sdiff.mp huXY).1
      have hu_notM : u ∉ M := (mem_sdiff.mp hu).2
      rw [← hL2XY_nbr_eq u huXY, ← hL2XY_L3_eq u huXY]
      have htot := hL2_nbrs_split u huL2
      have hb := hL2_degL1_bounds u huL2
      have hlt : ¬ (2 ≤ (H.neighborFinset u ∩ L1).card) := fun h => hu_notM (hM_eq ▸ mem_filter.mpr ⟨huL2, h⟩)
      omega
    · intro u hu
      rw [hL2XY_eq] at hu ⊢
      have hu23 : u ∈ L2 ∪ L3 := by
        rcases mem_union.mp hu with h1 | h2
        · exact mem_union_left _ (mem_sdiff.mp h1).1
        · exact mem_union_right _ (mem_filter.mp h2).1
      exact (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)).trans
        (hdeg_L2_le2 u hu23)
    · intro u hu w hw huw
      rw [hL2XY_eq] at hu ⊢
      have hu23 : u ∈ L2 ∪ L3 := by
        rcases mem_union.mp hu with h1 | h2
        · exact mem_union_left _ (mem_sdiff.mp h1).1
        · exact mem_union_right _ (mem_filter.mp h2).1
      exact (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)).trans
        (hmrule_L2 u hu23 w (mem_inter.mp hw).2 huw)
  let M_Z : Finset W := L2_Z ∩ M
  let S1_Z : Finset W := L2_Z \ M
  have hL2Z_split : M_Z.card + S1_Z.card = 4 := by
    have h1 : M_Z ∪ S1_Z = L2_Z := by
      dsimp only [M_Z, S1_Z]; rw [Finset.union_comm]; exact Finset.sdiff_union_inter L2_Z M
    rw [← hL2Z_card, ← h1]
    exact (Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right)).symm
  have hM_split_Z_XY : M.card = M_Z.card + M_XY.card := by
    have h1 : M_Z ∪ M_XY = M := by
      ext w; simp only [M_Z, M_XY, L2_XY, mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hz : w ∈ L2_Z
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨⟨hM_sub h, hz⟩, h⟩
    rw [← h1]
    exact Finset.card_union_of_disjoint
      ((Finset.disjoint_sdiff : Disjoint L2_Z L2_XY).mono Finset.inter_subset_left Finset.inter_subset_left)
  have hS1Z_degL2_le1 : ∀ u ∈ S1_Z, (H.neighborFinset u ∩ L2).card ≤ 1 := by
    intro u hu
    obtain ⟨huZ, _⟩ := mem_sdiff.mp hu
    obtain ⟨huL2, zu, hzuC, huzu⟩ := mem_filter.mp huZ
    have hsub : H.neighborFinset u ∩ L2 ⊆ (H.neighborFinset zu ∩ L2).erase u := by
      intro v hv
      obtain ⟨huv_m, hvL2⟩ := mem_inter.mp hv
      have huv : H.Adj u v := (H.mem_neighborFinset u v).mp huv_m
      have hvZ : v ∈ L2_Z := by
        by_contra hnotZ; exact hno_edge_XY_Z v (mem_sdiff.mpr ⟨hvL2, hnotZ⟩) u huZ huv.symm
      obtain ⟨_, zv, hzvC, hvzv⟩ := mem_filter.mp hvZ
      have hzeq : zv = zu := by
        by_contra hne_z
        rw [hC_eq] at hzuC hzvC; simp only [mem_insert, mem_singleton] at hzuC hzvC
        rcases hzuC with rfl | rfl <;> rcases hzvC with rfl | rfl
        · exact hne_z rfl
        · exact hno_edge_c1_c2 u huL2 v hvL2 huzu hvzv huv
        · exact hno_edge_c1_c2 v hvL2 u huL2 hvzv huzu huv.symm
        · exact hne_z rfl
      exact mem_erase.mpr ⟨(H.ne_of_adj huv).symm,
        mem_inter.mpr ⟨(H.mem_neighborFinset zu v).mpr (hzeq ▸ hvzv.symm), hvL2⟩⟩
    have hcard := Finset.card_le_card hsub
    have hu_in : u ∈ H.neighborFinset zu ∩ L2 :=
      mem_inter.mpr ⟨(H.mem_neighborFinset zu u).mpr huzu.symm, huL2⟩
    rw [card_erase_of_mem hu_in, hdeg_C_L2 zu hzuC] at hcard; omega
  have hS1Z_degL3_ge2 : ∀ u ∈ S1_Z, 2 ≤ (H.neighborFinset u ∩ L3_Z).card := by
    intro u hu
    have huZ : u ∈ L2_Z := (mem_sdiff.mp hu).1
    have huL2 : u ∈ L2 := (mem_filter.mp huZ).1
    have hu_notM : u ∉ M := (mem_sdiff.mp hu).2
    have hL3_eq : H.neighborFinset u ∩ L3 = H.neighborFinset u ∩ L3_Z := by
      ext t; simp only [mem_inter, L3_Z, mem_filter, H.mem_neighborFinset]
      exact ⟨fun ⟨hut, htL3⟩ => ⟨hut, htL3, u, huZ, hut.symm⟩, fun ⟨hut, htL3, _⟩ => ⟨hut, htL3⟩⟩
    rw [← hL3_eq]
    have htot := hL2_nbrs_split u huL2; have hb := hL2_degL1_bounds u huL2
    have hlt : ¬ (2 ≤ (H.neighborFinset u ∩ L1).card) := fun h => hu_notM (hM_eq ▸ mem_filter.mpr ⟨huL2, h⟩)
    have hle1 := hS1Z_degL2_le1 u hu; omega
  have hS1Z_degL3_eq3_of_sibM : ∀ z ∈ C, ∀ w ∈ M_Z, ∀ u ∈ S1_Z,
      H.Adj z w → H.Adj z u → (H.neighborFinset u ∩ L3_Z).card = 3 := by
    intro z hzC w hwM u huS hzw hzu
    have huZ : u ∈ L2_Z := (mem_sdiff.mp huS).1
    have huL2 : u ∈ L2 := (mem_filter.mp huZ).1
    have hwZ : w ∈ L2_Z := (mem_inter.mp hwM).1
    have hwL2 : w ∈ L2 := (mem_filter.mp hwZ).1
    have huw_ne : u ≠ w := fun h => (mem_sdiff.mp huS).2 (h ▸ (mem_inter.mp hwM).2)
    have hpair : H.neighborFinset z ∩ L2 = {w, u} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset z w).mpr hzw, hwL2⟩
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset z u).mpr hzu, huL2⟩
      · rw [hdeg_C_L2 z hzC, card_pair huw_ne.symm]
    have hdeg0 : (H.neighborFinset u ∩ L2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨huv_m, hvL2⟩ := mem_inter.mp hv
      have huv : H.Adj u v := (H.mem_neighborFinset u v).mp huv_m
      have hvZ : v ∈ L2_Z := by
        by_contra hnotZ; exact hno_edge_XY_Z v (mem_sdiff.mpr ⟨hvL2, hnotZ⟩) u huZ huv.symm
      obtain ⟨_, zv, hzvC, hvzv⟩ := mem_filter.mp hvZ
      have hzeq : zv = z := by
        by_contra hne_z
        rw [hC_eq] at hzC hzvC; simp only [mem_insert, mem_singleton] at hzC hzvC
        rcases hzC with rfl | rfl <;> rcases hzvC with rfl | rfl
        · exact hne_z rfl
        · exact hno_edge_c1_c2 u huL2 v hvL2 hzu.symm hvzv huv
        · exact hno_edge_c1_c2 v hvL2 u huL2 hvzv hzu.symm huv.symm
        · exact hne_z rfl
      have hv_in : v ∈ ({w, u} : Finset W) := by
        rw [← hpair]; exact mem_inter.mpr ⟨(H.mem_neighborFinset z v).mpr (hzeq ▸ hvzv.symm), hvL2⟩
      simp only [mem_insert, mem_singleton] at hv_in
      rcases hv_in with hv_in | hv_in
      · have hw0 := hmport_Z_deg0 w hwM
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hw0
        exact hw0 u (mem_inter.mpr ⟨(H.mem_neighborFinset w u).mpr (hv_in ▸ huv).symm, huL2⟩)
      · exact H.loopless.irrefl u (hv_in ▸ huv)
    have hL3_eq : H.neighborFinset u ∩ L3 = H.neighborFinset u ∩ L3_Z := by
      ext t; simp only [mem_inter, L3_Z, mem_filter, H.mem_neighborFinset]
      exact ⟨fun ⟨hut, htL3⟩ => ⟨hut, htL3, u, huZ, hut.symm⟩, fun ⟨hut, htL3, _⟩ => ⟨hut, htL3⟩⟩
    rw [← hL3_eq]
    have htot := hL2_nbrs_split u huL2; have hb := hL2_degL1_bounds u huL2
    have hlt : ¬ (2 ≤ (H.neighborFinset u ∩ L1).card) := fun h => (mem_sdiff.mp huS).2 (hM_eq ▸ mem_filter.mpr ⟨huL2, h⟩)
    omega
  let L3_ZM : Finset W := L3_Z.filter (fun t => ∃ w ∈ M_Z, H.Adj t w)
  let L3_ZS : Finset W := L3_Z \ L3_ZM
  have hL3Z_part : L3_ZM.card + L3_ZS.card = L3_Z.card := by
    simpa [L3_ZS, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t => ∃ w ∈ M_Z, H.Adj t w) L3_Z)
  have hL3ZM_card : L3_ZM.card = ∑ w ∈ M_Z, (H.neighborFinset w ∩ L3_Z).card := by
    rw [double_count_adj H M_Z L3_Z]
    have hdisj : Disjoint L3_ZM L3_ZS := Finset.disjoint_sdiff
    have hunion : L3_ZM ∪ L3_ZS = L3_Z := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ M_Z).card) hdisj
    rw [hunion] at hsp; rw [hsp]
    have h1 : ∀ t ∈ L3_ZM, (H.neighborFinset t ∩ M_Z).card = 1 := by
      intro t ht
      obtain ⟨htZ, w, hwM, htw⟩ := mem_filter.mp ht
      have hle1 := hmrule_L2 t (mem_union_right _ (mem_filter.mp htZ).1) w (mem_inter.mp hwM).2 htw
      have hsub : H.neighborFinset t ∩ M_Z ⊆ H.neighborFinset t ∩ L2 :=
        Finset.inter_subset_inter_left (Finset.inter_subset_right.trans hM_sub)
      have hge1 := Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hwM⟩⟩
      have := Finset.card_le_card hsub; omega
    have h0 : ∀ t ∈ L3_ZS, (H.neighborFinset t ∩ M_Z).card = 0 := by
      intro t ht; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, w, (mem_inter.mp hw).2,
        (H.mem_neighborFinset t w).mp (mem_inter.mp hw).1⟩)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, add_zero]
  have hL3ZS_bound : ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card ≤ 2 * L3_ZS.card := by
    rw [double_count_adj H S1_Z L3_Z]
    have hdisj : Disjoint L3_ZM L3_ZS := Finset.disjoint_sdiff
    have hunion : L3_ZM ∪ L3_ZS = L3_Z := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ S1_Z).card) hdisj
    rw [hunion] at hsp; rw [hsp]
    have h0 : ∀ t ∈ L3_ZM, (H.neighborFinset t ∩ S1_Z).card = 0 := by
      intro t ht
      obtain ⟨htZ, w, hwM, htw⟩ := mem_filter.mp ht
      have hle1 := hmrule_L2 t (mem_union_right _ (mem_filter.mp htZ).1) w (mem_inter.mp hwM).2 htw
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨htu_m, huS⟩ := mem_inter.mp hu
      have huw : u ≠ w := fun h => (mem_sdiff.mp huS).2 (h ▸ (mem_inter.mp hwM).2)
      have hpair_sub : ({w, u} : Finset W) ⊆ H.neighborFinset t ∩ L2 := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hM_sub (mem_inter.mp hwM).2⟩
        · rw [hv]; exact mem_inter.mpr ⟨htu_m, (mem_filter.mp (mem_sdiff.mp huS).1).1⟩
      have := Finset.card_le_card hpair_sub; rw [card_pair huw.symm] at this; omega
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, zero_add]
    calc ∑ t ∈ L3_ZS, (H.neighborFinset t ∩ S1_Z).card
        ≤ ∑ _t ∈ L3_ZS, 2 := Finset.sum_le_sum fun t ht => by
          have htL3 : t ∈ L3 := (mem_filter.mp (mem_sdiff.mp ht).1).1
          have hsub : H.neighborFinset t ∩ S1_Z ⊆ H.neighborFinset t ∩ L2 :=
            Finset.inter_subset_inter_left (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
          exact (Finset.card_le_card hsub).trans (hdeg_L2_le2 t (mem_union_right _ htL3))
      _ = 2 * L3_ZS.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  by_cases hM3_ne : M3.Nonempty
  · obtain ⟨w0, hw0⟩ := hM3_ne
    have hM_eq_w0 : M = {w0} := by
      ext w; simp only [mem_singleton]
      exact ⟨fun hw => h3port_iso w0 hw0 w hw, fun h => h ▸ (by rw [hM_eq_M23]; exact mem_union_right _ hw0)⟩
    have hM3_card : M3.card = 1 := by
      have hle := Finset.card_le_card (show M3 ⊆ M by rw [hM_eq_M23]; exact Finset.subset_union_right)
      rw [hM_eq_w0, card_singleton] at hle
      have hge := Finset.card_pos.mpr ⟨w0, hw0⟩; omega
    have hM2_card : M2.card = 0 := by
      have : M.card = 1 := by rw [hM_eq_w0, card_singleton]
      omega
    have hL2_card : L2.card = 14 := by omega
    have hw0_L2 : w0 ∈ L2 := (mem_filter.mp (hM3_eq ▸ hw0)).1
    have hw0_degC : (H.neighborFinset w0 ∩ C).card = 1 := by
      have h3 := (mem_filter.mp (hM3_eq ▸ hw0)).2
      have hsp := hL1_deg_split w0
      have hA1 := hle1_A w0 hw0_L2; have hB1 := hle1_B w0 hw0_L2; have hC1 := hle1_C w0 hw0_L2; omega
    obtain ⟨z0, hz0_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ C).card)
    have hz0C : z0 ∈ C := (mem_inter.mp hz0_in).2
    have hw0z0 : H.Adj w0 z0 := (H.mem_neighborFinset w0 z0).mp (mem_inter.mp hz0_in).1
    have hw0_Z : w0 ∈ L2_Z := mem_filter.mpr ⟨hw0_L2, z0, hz0C, hw0z0⟩
    have hMZ_eq : M_Z = {w0} := by
      ext w; simp only [M_Z, mem_inter, hM_eq_w0, mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hw0_Z, h⟩⟩
    have hMXY_card : M_XY.card = 0 := by
      have : M.card = 1 := by rw [hM_eq_w0, card_singleton]
      have : M_Z.card = 1 := by rw [hMZ_eq, card_singleton]
      omega
    have hL2XY_card : L2_XY.card = 10 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun w => ∃ z ∈ C, H.Adj w z) L2)
      change L2_XY.card + L2_Z.card = L2.card at this; omega
    have hS1XY_card : S1_XY.card = 10 := by
      have h1 := Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right : Disjoint M_XY S1_XY)
      rw [hL2XY_eq] at h1; omega
    have hL3ZM_1 : L3_ZM.card = 1 := by
      rw [hL3ZM_card, hMZ_eq, Finset.sum_singleton]
      have hL3_eq : H.neighborFinset w0 ∩ L3 = H.neighborFinset w0 ∩ L3_Z := by
        ext t; simp only [mem_inter, L3_Z, mem_filter, H.mem_neighborFinset]
        exact ⟨fun ⟨ht1, ht2⟩ => ⟨ht1, ht2, w0, hw0_Z, ht1.symm⟩, fun ⟨ht1, ht2, _⟩ => ⟨ht1, ht2⟩⟩
      rw [← hL3_eq]
      have htot := hL2_nbrs_split w0 hw0_L2
      have h0 := hmport_Z_deg0 w0 (by change w0 ∈ M_Z; rw [hMZ_eq]; simp)
      have h3 := (mem_filter.mp (hM3_eq ▸ hw0)).2; omega
    have hw0_in_z0 : w0 ∈ H.neighborFinset z0 ∩ L2 :=
      mem_inter.mpr ⟨(H.mem_neighborFinset z0 w0).mpr hw0z0.symm, hw0_L2⟩
    obtain ⟨u0, hu0_er⟩ := Finset.card_pos.mp
      (by rw [card_erase_of_mem hw0_in_z0, hdeg_C_L2 z0 hz0C]; omega : 0 < ((H.neighborFinset z0 ∩ L2).erase w0).card)
    obtain ⟨hu0_ne, hu0_in⟩ := mem_erase.mp hu0_er
    obtain ⟨hz0u0_m, hu0L2⟩ := mem_inter.mp hu0_in
    have hz0u0 : H.Adj z0 u0 := (H.mem_neighborFinset z0 u0).mp hz0u0_m
    have hu0_S1Z : u0 ∈ S1_Z :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu0L2, z0, hz0C, hz0u0.symm⟩, by rw [hM_eq_w0, mem_singleton]; exact hu0_ne⟩
    have hu0_deg3 := hS1Z_degL3_eq3_of_sibM z0 hz0C w0 (by rw [hMZ_eq]; simp) u0 hu0_S1Z hw0z0.symm hz0u0
    have hS1Z_sum_ge7 : 7 ≤ ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card := by
      rw [← Finset.add_sum_erase _ _ hu0_S1Z, hu0_deg3]
      have hrest : 2 * (S1_Z.erase u0).card ≤ ∑ u ∈ S1_Z.erase u0, (H.neighborFinset u ∩ L3_Z).card := by
        calc 2 * (S1_Z.erase u0).card = ∑ _u ∈ S1_Z.erase u0, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ S1_Z.erase u0, (H.neighborFinset u ∩ L3_Z).card :=
            Finset.sum_le_sum fun u hu => hS1Z_degL3_ge2 u (mem_of_mem_erase hu)
      have hMZ1 : M_Z.card = 1 := by rw [hMZ_eq, card_singleton]
      have her : (S1_Z.erase u0).card = 2 := by rw [card_erase_of_mem hu0_S1Z]; omega
      omega
    have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
    rw [hS0123_card] at hle_univ; omega
  · have hM3_card : M3.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hM3_ne)
    have hM_eq_M2 : M = M2 := by
      rw [hM_eq_M23, Finset.not_nonempty_iff_eq_empty.mp hM3_ne, Finset.union_empty]
    have hMZ_card_le2 : M_Z.card ≤ 2 := by
      have hMZ_eq_ACBC : M_Z.card = M_AC.card + M_BC.card := by
        have : M.card = M2.card := by rw [hM_eq_M2]
        rw [hMXY_eq] at hM_split_Z_XY; omega
      by_cases hAC_ne : M_AC.Nonempty
      · have hBC0 : M_BC.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (fun h => hno_both_AC_BC ⟨hAC_ne, h⟩))
        omega
      · have hAC0 : M_AC.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAC_ne)
        omega
    have hMXY_card_le2 : M_XY.card ≤ 2 := by rw [hMXY_eq]; exact hAB_b.1
    have hL2_card : L2.card + M_Z.card + M_XY.card = 16 := by
      have : M.card = M2.card := by rw [hM_eq_M2]
      omega
    have hS1XY_card : S1_XY.card + M_Z.card + 2 * M_XY.card = 12 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun w => ∃ z ∈ C, H.Adj w z) L2)
      change L2_XY.card + L2_Z.card = L2.card at h1
      have h2 := Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right : Disjoint M_XY S1_XY)
      rw [hL2XY_eq] at h2; omega
    have hL3ZM_eq : L3_ZM.card = 2 * M_Z.card := by
      rw [hL3ZM_card]
      have hterm : ∀ w ∈ M_Z, (H.neighborFinset w ∩ L3_Z).card = 2 := by
        intro w hw
        have hwZ : w ∈ L2_Z := (mem_inter.mp hw).1
        have hwL2 : w ∈ L2 := (mem_filter.mp hwZ).1
        have hw2 : w ∈ M2 := hM_eq_M2 ▸ (mem_inter.mp hw).2
        have hL3_eq : H.neighborFinset w ∩ L3 = H.neighborFinset w ∩ L3_Z := by
          ext t; simp only [mem_inter, L3_Z, mem_filter, H.mem_neighborFinset]
          exact ⟨fun ⟨ht1, ht2⟩ => ⟨ht1, ht2, w, hwZ, ht1.symm⟩, fun ⟨ht1, ht2, _⟩ => ⟨ht1, ht2⟩⟩
        rw [← hL3_eq]
        have htot := hL2_nbrs_split w hwL2
        have h0 := hmport_Z_deg0 w hw
        have hd2 := (mem_filter.mp (hM2_eq ▸ hw2)).2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    by_cases hboth2 : M_Z.card = 2 ∧ M_XY.card = 2
    · obtain ⟨hMZ2, hMXY2⟩ := hboth2
      have hVAB3 : 3 ≤ V_AB.card := by
        have := hAB_b.2 (Finset.card_pos.mp (by rw [← hMXY_eq]; omega))
        rw [← hMXY_eq] at this; omega
      have hZ_split : (H.neighborFinset c1 ∩ M_Z).card = 1 ∧ (H.neighborFinset c2 ∩ M_Z).card = 1 := by
        have hV_MZ_C : ∀ (X : Finset W) (M_XC V_XC : Finset W),
            (X = A ∧ M_XC = M_AC ∧ V_XC = V_AC) ∨ (X = B ∧ M_XC = M_BC ∧ V_XC = V_BC) →
            M_XC.card = 2 →
            (H.neighborFinset c1 ∩ M_Z).card = 1 ∧ (H.neighborFinset c2 ∩ M_Z).card = 1 := by
          intro X M_XC V_XC hcase hcard2
          have hVXC3 : 3 ≤ V_XC.card := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · have := hAC_b.2 (Finset.card_pos.mp (by omega)); omega
            · have := hBC_b.2 (Finset.card_pos.mp (by omega)); omega
          have hVXC_disj_AB : Disjoint V_AB V_XC := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact hV_disj_AB_AC
            · exact hV_disj_AB_BC
          have hVXC_sub : V_XC ⊆ X ∪ C := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · rw [hVAC_eq]; exact Finset.filter_subset _ _
            · rw [hVBC_eq]; exact Finset.filter_subset _ _
          have hX_sub_AB : X ⊆ A ∪ B := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact Finset.subset_union_left
            · exact Finset.subset_union_right
          have hXC_disj : Disjoint X C := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact hAC
            · exact hBC
          have hVXC_X_le1 : (V_XC ∩ X).card ≤ 1 := by
            have hsub : V_AB ∪ (V_XC ∩ X) ⊆ A ∪ B :=
              Finset.union_subset (hVAB_eq ▸ Finset.filter_subset _ _) (Finset.inter_subset_right.trans hX_sub_AB)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint (hVXC_disj_AB.mono_right Finset.inter_subset_left)] at hle
            rw [Finset.card_union_of_disjoint hAB, hAc, hBc] at hle; omega
          have hVXC_C_eq2 : (V_XC ∩ C).card = 2 := by
            have hun : V_XC = (V_XC ∩ X) ∪ (V_XC ∩ C) := by
              rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hVXC_sub]
            have hcard_un := congrArg Finset.card hun
            rw [Finset.card_union_of_disjoint (hXC_disj.mono Finset.inter_subset_right Finset.inter_subset_right)] at hcard_un
            have hle2 : (V_XC ∩ C).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hCc])
            omega
          have hVXC_C_eq : V_XC ∩ C = C :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hCc, hVXC_C_eq2])
          have hMXC_sub_MZ : M_XC ⊆ M_Z := by
            intro w hw
            have ⟨hw2, z, hzC, hwz⟩ : w ∈ M2 ∧ ∃ z ∈ C, H.Adj w z := by
              rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · rw [hMAC_eq] at hw; exact ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.2⟩
              · rw [hMBC_eq] at hw; exact ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.2⟩
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hM2_eq ▸ hw2)).1, z, hzC, hwz⟩, hM_eq_M2 ▸ hw2⟩
          have hge_c1 : 1 ≤ (H.neighborFinset c1 ∩ M_Z).card := by
            have hc1_in : c1 ∈ V_XC := (mem_inter.mp (hVXC_C_eq.symm ▸ hc1C)).1
            have ⟨w, hw, hwc1⟩ : ∃ w ∈ M_XC, H.Adj w c1 := by
              rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · rw [hVAC_eq] at hc1_in; exact (mem_filter.mp hc1_in).2
              · rw [hVBC_eq] at hc1_in; exact (mem_filter.mp hc1_in).2
            exact Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset c1 w).mpr hwc1.symm, hMXC_sub_MZ hw⟩⟩
          have hge_c2 : 1 ≤ (H.neighborFinset c2 ∩ M_Z).card := by
            have hc2_in : c2 ∈ V_XC := (mem_inter.mp (hVXC_C_eq.symm ▸ hc2C)).1
            have ⟨w, hw, hwc2⟩ : ∃ w ∈ M_XC, H.Adj w c2 := by
              rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · rw [hVAC_eq] at hc2_in; exact (mem_filter.mp hc2_in).2
              · rw [hVBC_eq] at hc2_in; exact (mem_filter.mp hc2_in).2
            exact Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset c2 w).mpr hwc2.symm, hMXC_sub_MZ hw⟩⟩
          have hsum_MZ : (H.neighborFinset c1 ∩ M_Z).card + (H.neighborFinset c2 ∩ M_Z).card = 2 := by
            have h1 : ∑ z ∈ C, (H.neighborFinset z ∩ M_Z).card =
                (H.neighborFinset c1 ∩ M_Z).card + (H.neighborFinset c2 ∩ M_Z).card := by
              rw [hC_eq, Finset.sum_pair hc12_ne]
            rw [← h1, double_count_adj H C M_Z]
            have hterm : ∀ w ∈ M_Z, (H.neighborFinset w ∩ C).card = 1 := by
              intro w hw
              obtain ⟨hwL2, z, hzC, hwz⟩ := mem_filter.mp (mem_inter.mp hw).1
              have hge := Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hzC⟩⟩
              have hle := hle1_C w hwL2; omega
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one, hMZ2]
          omega
        have hMZ_eq_ACBC : M_Z.card = M_AC.card + M_BC.card := by
          have : M.card = M2.card := by rw [hM_eq_M2]
          rw [hMXY_eq] at hM_split_Z_XY; omega
        by_cases hAC_ne : M_AC.Nonempty
        · have hBC0 : M_BC.card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (fun h => hno_both_AC_BC ⟨hAC_ne, h⟩))
          exact hV_MZ_C A M_AC V_AC (Or.inl ⟨rfl, rfl, rfl⟩) (by omega)
        · have hAC0 : M_AC.card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAC_ne)
          exact hV_MZ_C B M_BC V_BC (Or.inr ⟨rfl, rfl, rfl⟩) (by omega)
      have hS1Z_all3 : ∀ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card = 3 := by
        intro u hu
        obtain ⟨huZ, _⟩ := mem_sdiff.mp hu
        obtain ⟨_, z, hzC, huz⟩ := mem_filter.mp huZ
        have hpos : 0 < (H.neighborFinset z ∩ M_Z).card := by
          rw [hC_eq] at hzC; simp only [mem_insert, mem_singleton] at hzC
          rcases hzC with rfl | rfl <;> omega
        obtain ⟨w, hw_in⟩ := Finset.card_pos.mp hpos
        obtain ⟨hzw_m, hwM⟩ := mem_inter.mp hw_in
        exact hS1Z_degL3_eq3_of_sibM z hzC w hwM u hu ((H.mem_neighborFinset z w).mp hzw_m) huz.symm
      have hS1Z_sum6 : ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card = 6 := by
        rw [Finset.sum_congr rfl hS1Z_all3, Finset.sum_const, smul_eq_mul]; omega
      have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
      rw [hS0123_card] at hle_univ; omega
    · have hS1Z_sum : 2 * S1_Z.card ≤ ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card := by
        calc 2 * S1_Z.card = ∑ _u ∈ S1_Z, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card := Finset.sum_le_sum hS1Z_degL3_ge2
      have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
      rw [hS0123_card] at hle_univ; omega
private lemma star_leaf_deg_le1
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 M : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 r3 p1 p2 : W} {P1 P2 P3 M12 M13 : Finset W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e12 : H.Adj r1 r2) (e23 : H.Adj r2 r3) (e31 : H.Adj r3 r1)
    (hP1sub : P1 ⊆ L1) (hP2sub : P2 ⊆ L1) (hP3sub : P3 ⊆ L1)
    (d12 : Disjoint P1 P2) (d13 : Disjoint P1 P3) (d23 : Disjoint P2 P3)
    (hP1_eq : P1 = {p1, p2}) (hP3_pos : 0 < P3.card)
    (hL1_un : P1 ∪ P2 ∪ P3 = L1)
    (aP1 : ∀ x ∈ P1, H.Adj r1 x) (aP2 : ∀ y ∈ P2, H.Adj r2 y) (aP3 : ∀ z ∈ P3, H.Adj r3 z)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hM_deg2 : ∀ w ∈ M, (H.neighborFinset w ∩ L1).card = 2)
    (hM12_sub : M12 ⊆ M) (hM13_sub : M13 ⊆ M) (hM_sub : M ⊆ L2)
    (hex_P2 : ∀ y ∈ P2, ∃ w ∈ M12, H.Adj w p1 ∧ H.Adj w y)
    (hex_P3 : ∀ z ∈ P3, ∃ w ∈ M13, H.Adj w p2 ∧ H.Adj w z)
    (hmrule_L2 : ∀ u ∈ L2, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1)
    {u r : W} (huL2 : u ∈ L2) (hrP2 : r ∈ P2) (hur : H.Adj u r) :
    (H.neighborFinset u ∩ L2).card ≤ 1 := by
  classical
  have hp1_P1 : p1 ∈ P1 := by rw [hP1_eq]; simp
  have hp2_P1 : p2 ∈ P1 := by rw [hP1_eq]; simp
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  refine Finset.card_le_one.mpr fun v1 hv1 v2 hv2 => ?_
  by_contra hv12
  have hv1L2 : v1 ∈ L2 := (mem_inter.mp hv1).2
  have hv2L2 : v2 ∈ L2 := (mem_inter.mp hv2).2
  have huv1 : H.Adj u v1 := (H.mem_neighborFinset u v1).mp (mem_inter.mp hv1).1
  have huv2 : H.Adj u v2 := (H.mem_neighborFinset u v2).mp (mem_inter.mp hv2).1
  have hnotM_of_adj : ∀ v, v ∈ H.neighborFinset u ∩ L2 → v ∉ M := by
    intro v hv hM
    have := hmrule_L2 u huL2 v hM ((H.mem_neighborFinset u v).mp (mem_inter.mp hv).1)
    have hsub : ({v1, v2} : Finset W) ⊆ H.neighborFinset u ∩ L2 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rw [card_pair hv12] at this; omega
  have hv1_notM : v1 ∉ M := hnotM_of_adj v1 hv1
  have hv2_notM : v2 ∉ M := hnotM_of_adj v2 hv2
  obtain ⟨q1, hq1L1, hv1q1⟩ := hL2_par v1 hv1L2
  obtain ⟨q2, hq2L1, hv2q2⟩ := hL2_par v2 hv2L2
  have hq12 : q1 ≠ q2 := by
    rintro rfl
    rcases hc4 v1 u v2 q1 huv1.symm huv2 hv2q2 hv1q1.symm with h | h
    · exact hv12 h
    · exact h_s_w q1 (mem_union_right _ hq1L1) u huL2 h.symm
  have hsec_eq : ∀ x ∈ L1, x ∈ P1 ∨ x ∈ P2 ∨ x ∈ P3 := by
    intro x hx; rw [← hL1_un] at hx
    rcases mem_union.mp hx with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hu_notS01 : u ∉ L0 ∪ L1 := fun h => (Finset.disjoint_left.mp h012) h huL2
  have hsame_P : (q1 ∈ P1 ∧ q2 ∈ P1) ∨ (q1 ∈ P2 ∧ q2 ∈ P2) ∨ (q1 ∈ P3 ∧ q2 ∈ P3) := by
    rcases hsec_eq q1 hq1L1 with h1 | h1 | h1 <;> rcases hsec_eq q2 hq2L1 with h2 | h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact (c8_cross_sector_step hno8 h01 h012 hr1 hr2 hr3 hr12 hr23 hr31 e23 e31
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d12) h1 (h ▸ h2)) (aP1 q1 h1) (aP2 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact (c8_cross_sector_step hno8 h01 h012 hr1 hr3 hr2 hr31.symm hr23.symm hr12.symm e23.symm e12.symm
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d13) h1 (h ▸ h2)) (aP1 q1 h1) (aP3 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact (c8_cross_sector_step hno8 h01 h012 hr2 hr1 hr3 hr12.symm hr31.symm hr23.symm e31.symm e23.symm
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d12) h2 (h ▸ h1)) (aP2 q1 h1) (aP1 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact (c8_cross_sector_step hno8 h01 h012 hr2 hr3 hr1 hr23 hr31 hr12 e31 e12
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d23) h1 (h ▸ h2)) (aP2 q1 h1) (aP3 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact (c8_cross_sector_step hno8 h01 h012 hr3 hr1 hr2 hr31 hr12 hr23 e12 e23
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d13) h2 (h ▸ h1)) (aP3 q1 h1) (aP1 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact (c8_cross_sector_step hno8 h01 h012 hr3 hr2 hr1 hr23.symm hr12.symm hr31.symm e12.symm e31.symm
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d23) h2 (h ▸ h1)) (aP3 q1 h1) (aP2 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hu_ne_of_M13 : ∀ z ∈ P3, ∀ w0 ∈ M13, H.Adj w0 p2 → H.Adj w0 z → u ≠ w0 := by
    intro z hz w0 hw0 hw0p2 hw0z heq
    subst heq
    have h2 := hM_deg2 u (hM13_sub hw0)
    have hsub3 : ({p2, z, r} : Finset W) ⊆ H.neighborFinset u ∩ L1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact mem_inter.mpr ⟨(H.mem_neighborFinset u p2).mpr hw0p2, hP1sub hp2_P1⟩
      · rw [hx]; exact mem_inter.mpr ⟨(H.mem_neighborFinset u z).mpr hw0z, hP3sub hz⟩
      · rw [hx]; exact mem_inter.mpr ⟨(H.mem_neighborFinset u r).mpr hur, hP2sub hrP2⟩
    have hp2z : p2 ≠ z := fun h => (Finset.disjoint_left.mp d13) hp2_P1 (h ▸ hz)
    have hp2r : p2 ≠ r := fun h => (Finset.disjoint_left.mp d12) hp2_P1 (h ▸ hrP2)
    have hzr : z ≠ r := fun h => (Finset.disjoint_left.mp d23) hrP2 (h ▸ hz)
    have := Finset.card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hp2z, hp2r]), card_pair hzr] at this; omega
  rcases hsame_P with ⟨h1P1, h2P1⟩ | ⟨h1P2, h2P2⟩ | ⟨h1P3, _⟩
  · have ⟨v, hvL2, hv_notM, huv, hvp2⟩ : ∃ v ∈ L2, v ∉ M ∧ H.Adj u v ∧ H.Adj v p2 := by
      rw [hP1_eq] at h1P1 h2P1; simp only [mem_insert, mem_singleton] at h1P1 h2P1
      rcases h1P1 with rfl | rfl <;> rcases h2P1 with rfl | rfl
      · exact (hq12 rfl).elim
      · exact ⟨v2, hv2L2, hv2_notM, huv2, hv2q2⟩
      · exact ⟨v1, hv1L2, hv1_notM, huv1, hv1q1⟩
      · exact (hq12 rfl).elim
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hP3_pos
    obtain ⟨w0, hw0M13, hw0p2, hw0z0⟩ := hex_P3 z0 hz0
    exact c8_two_port_parent_iso hno8 h01 h012 hr3 hr2 hr23.symm e23.symm hP3sub hP1sub hP2sub
      d13.symm d23.symm hz0 hp2_P1 hrP2 (fun h => (Finset.disjoint_left.mp d12) hp2_P1 (h ▸ hrP2))
      (aP3 z0 hz0) (aP2 r hrP2) (hM_sub (hM13_sub hw0M13)) huL2 hvL2
      (hu_ne_of_M13 z0 hz0 w0 hw0M13 hw0p2 hw0z0) (fun h => hv_notM (h ▸ hM13_sub hw0M13))
      (H.ne_of_adj huv) hw0z0 hw0p2 hvp2 hur huv
  · have ⟨v, r', hr'P2, hr'r, hvL2, hv_notM, huv, hvr'⟩ :
        ∃ v r', r' ∈ P2 ∧ r' ≠ r ∧ v ∈ L2 ∧ v ∉ M ∧ H.Adj u v ∧ H.Adj v r' := by
      by_cases h1 : q1 = r
      · exact ⟨v2, q2, h2P2, (h1 ▸ hq12).symm, hv2L2, hv2_notM, huv2, hv2q2⟩
      · exact ⟨v1, q1, h1P2, h1, hv1L2, hv1_notM, huv1, hv1q1⟩
    obtain ⟨w0, hw0M12, hw0p1, hw0r'⟩ := hex_P2 r' hr'P2
    have hu_ne_w0 : u ≠ w0 := by
      rintro rfl
      rcases hc4 r u r' r2 hur.symm hw0r' (aP2 r' hr'P2).symm (aP2 r hrP2) with h | h
      · exact hr'r h.symm
      · exact h_s_w r2 (mem_union_left _ hr2) u huL2 h.symm
    exact c8_two_port_parent_iso hno8 h01 h012 hr1 hr2 hr12 e12 hP1sub hP2sub hP2sub
      d12 d12 hp1_P1 hr'P2 hrP2 hr'r.symm
      (aP1 p1 hp1_P1) (aP2 r hrP2) (hM_sub (hM12_sub hw0M12)) huL2 hvL2
      hu_ne_w0 (fun h => hv_notM (h ▸ hM12_sub hw0M12)) (H.ne_of_adj huv) hw0p1 hw0r' hvr' hur huv
  · obtain ⟨w0, hw0M13, hw0p2, hw0q1⟩ := hex_P3 q1 h1P3
    exact c8_two_port_parent_iso hno8 h01 h012 hr1 hr2 hr12 e12 hP1sub hP3sub hP2sub
      d13 d12 hp2_P1 h1P3 hrP2 (fun h => (Finset.disjoint_left.mp d23) hrP2 (h ▸ h1P3))
      (aP1 p2 hp2_P1) (aP2 r hrP2) (hM_sub (hM13_sub hw0M13)) huL2 hv1L2
      (hu_ne_of_M13 q1 h1P3 w0 hw0M13 hw0p2 hw0q1) (fun h => hv1_notM (h ▸ hM13_sub hw0M13))
      (H.ne_of_adj huv1) hw0p2 hw0q1 hv1q1 hur huv1
private lemma iso_star_boost_ge10
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 L3 M S1 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    (hM_sub : M ⊆ L2) (hS1_eq : S1 = L2 \ M) (hM_c4 : M.card = 4) (hS1_c10 : S1.card = 10)
    (hM_deg2 : ∀ w ∈ M, (H.neighborFinset w ∩ L1).card = 2)
    (hS1_deg1 : ∀ u ∈ S1, (H.neighborFinset u ∩ L1).card = 1)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hL2_nbrs_split : ∀ w ∈ L2,
      (H.neighborFinset w ∩ L1).card + (H.neighborFinset w ∩ L2).card +
        (H.neighborFinset w ∩ L3).card = 4)
    (hdeg_L2_le2 : ∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2)
    (hmrule_L2 : ∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1)
    (r1 r2 r3 : W) (P1 P2 P3 : Finset W)
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e12 : H.Adj r1 r2) (e23 : H.Adj r2 r3) (e31 : H.Adj r3 r1)
    (hP1sub : P1 ⊆ L1) (hP2sub : P2 ⊆ L1) (hP3sub : P3 ⊆ L1)
    (d12 : Disjoint P1 P2) (d13 : Disjoint P1 P3) (d23 : Disjoint P2 P3)
    (hP1c : P1.card = 2) (hP2c : P2.card = 2) (hP3c : P3.card = 2)
    (aP1 : ∀ x ∈ P1, H.Adj r1 x) (aP2 : ∀ y ∈ P2, H.Adj r2 y) (aP3 : ∀ z ∈ P3, H.Adj r3 z)
    (hdeg3 : ∀ x ∈ P2, (H.neighborFinset x ∩ L2).card = 3)
    (hL1_un : P1 ∪ P2 ∪ P3 = L1)
    (hM12_c : (M.filter (fun w => (∃ x ∈ P1, H.Adj w x) ∧ (∃ y ∈ P2, H.Adj w y))).card = 2)
    (hM13_c : (M.filter (fun w => (∃ x ∈ P1, H.Adj w x) ∧ (∃ z ∈ P3, H.Adj w z))).card = 2) :
    10 ≤ L3.card := by
  classical
  let M12 := M.filter (fun w => (∃ x ∈ P1, H.Adj w x) ∧ (∃ y ∈ P2, H.Adj w y))
  let M13 := M.filter (fun w => (∃ x ∈ P1, H.Adj w x) ∧ (∃ z ∈ P3, H.Adj w z))
  let V12 := (P1 ∪ P2).filter (fun u => ∃ w ∈ M12, H.Adj w u)
  let V13 := (P1 ∪ P3).filter (fun u => ∃ w ∈ M13, H.Adj w u)
  have hM12_disj_M13 : Disjoint M12 M13 := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨hwM, ⟨x, hx1, hwx⟩, ⟨y, hy2, hwy⟩⟩ := mem_filter.mp h1
    obtain ⟨_, _, ⟨z, hz3, hwz⟩⟩ := mem_filter.mp h2
    have hd2 := hM_deg2 w hwM
    have hxy : x ≠ y := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy2)
    have hxz : x ≠ z := fun h => (Finset.disjoint_left.mp d13) hx1 (h ▸ hz3)
    have hyz : y ≠ z := fun h => (Finset.disjoint_left.mp d23) hy2 (h ▸ hz3)
    have hsub3 : ({x, y, z} : Finset W) ⊆ H.neighborFinset w ∩ L1 := by
      intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with hv | hv | hv
      · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w x).mpr hwx, hP1sub hx1⟩
      · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w y).mpr hwy, hP2sub hy2⟩
      · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hP3sub hz3⟩
    have := Finset.card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz] at this; omega
  have hM_eq_1213 : M = M12 ∪ M13 := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
    rw [Finset.card_union_of_disjoint hM12_disj_M13, hM12_c, hM13_c, hM_c4]
  have hV12_disj_V13 : Disjoint V12 V13 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨hu12, w1, hw1, hw1u⟩ := mem_filter.mp hu1
    obtain ⟨hu13, w2, hw2, hw2u⟩ := mem_filter.mp hu2
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM12_disj_M13) hw1 (h ▸ hw2)
    have hu1P : u ∈ P1 := by
      rcases mem_union.mp hu12 with h | h
      · exact h
      · rcases mem_union.mp hu13 with h1 | h3
        · exact h1
        · exact ((Finset.disjoint_left.mp d23) h h3).elim
    obtain ⟨hw1M, _, ⟨y, hy2, hw1y⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M, _, ⟨z, hz3, hw2z⟩⟩ := mem_filter.mp hw2
    exact c8_no_pivot hno8 h01 h012 hr2 hr1 hr3 hr12.symm hr31.symm hr23.symm e12.symm e31.symm
      hP2sub hP1sub hP3sub d12.symm d23 d13 hy2 hu1P hz3 (aP2 y hy2) (aP3 z hz3)
      (hM_sub hw1M) (hM_sub hw2M) hw12 hw1y hw1u hw2u hw2z
  have hM12_card : M12.card = 2 := hM12_c
  have hM13_card : M13.card = 2 := hM13_c
  have hb12 := bip_twoport_bound H hc4 hno8 h01 h012 hM_sub r1 r2 P1 P2 hr1 hr2 hr12 hP1sub hP2sub d12 hP1c hP2c aP1 aP2
  have hb13 := bip_twoport_bound H hc4 hno8 h01 h012 hM_sub r1 r3 P1 P3 hr1 hr3 hr31.symm hP1sub hP3sub d13 hP1c hP3c aP1 aP3
  have hV12_ge3 : 3 ≤ V12.card := by
    have hpos : M12.Nonempty := Finset.card_pos.mp (by omega)
    have h := hb12.2 hpos
    change M12.card + 1 ≤ V12.card at h; omega
  have hV13_ge3 : 3 ≤ V13.card := by
    have hpos : M13.Nonempty := Finset.card_pos.mp (by omega)
    have h := hb13.2 hpos
    change M13.card + 1 ≤ V13.card at h; omega
  have hV12_P1_ge1 : 1 ≤ (V12 ∩ P1).card := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < M12.card)
    obtain ⟨_, ⟨x, hx1, hwx⟩, _⟩ := mem_filter.mp hw
    exact Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w, hw, hwx⟩, hx1⟩⟩
  have hV13_P1_ge1 : 1 ≤ (V13 ∩ P1).card := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < M13.card)
    obtain ⟨_, ⟨x, hx1, hwx⟩, _⟩ := mem_filter.mp hw
    exact Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w, hw, hwx⟩, hx1⟩⟩
  have hV_P1_sum : (V12 ∩ P1).card + (V13 ∩ P1).card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint (hV12_disj_V13.mono Finset.inter_subset_left Finset.inter_subset_left)]
    exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by rw [hP1c])
  have hV12_P1_eq1 : (V12 ∩ P1).card = 1 := by omega
  have hV13_P1_eq1 : (V13 ∩ P1).card = 1 := by omega
  obtain ⟨p1, hp1_eq⟩ := Finset.card_eq_one.mp hV12_P1_eq1
  obtain ⟨p2, hp2_eq⟩ := Finset.card_eq_one.mp hV13_P1_eq1
  have hp1_in : p1 ∈ V12 ∩ P1 := by rw [hp1_eq]; simp
  have hp2_in : p2 ∈ V13 ∩ P1 := by rw [hp2_eq]; simp
  have hp1_P1 : p1 ∈ P1 := (mem_inter.mp hp1_in).2
  have hp2_P1 : p2 ∈ P1 := (mem_inter.mp hp2_in).2
  have hp12_ne : p1 ≠ p2 := fun h => (Finset.disjoint_left.mp hV12_disj_V13) (mem_inter.mp hp1_in).1 (h ▸ (mem_inter.mp hp2_in).1)
  have hP1_eq : P1 = {p1, p2} :=
    (Finset.eq_of_subset_of_card_le
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [hP1c, card_pair hp12_ne])).symm
  have hV12_P2_eq : V12 ∩ P2 = P2 := by
    have hun : V12 = (V12 ∩ P1) ∪ (V12 ∩ P2) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint (d12.mono Finset.inter_subset_right Finset.inter_subset_right)] at hc
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hP2c]; omega)
  have hV13_P3_eq : V13 ∩ P3 = P3 := by
    have hun : V13 = (V13 ∩ P1) ∪ (V13 ∩ P3) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint (d13.mono Finset.inter_subset_right Finset.inter_subset_right)] at hc
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hP3c]; omega)
  have hex_P2 : ∀ y ∈ P2, ∃ w ∈ M12, H.Adj w p1 ∧ H.Adj w y := by
    intro y hy
    have hyV : y ∈ V12 := (mem_inter.mp (hV12_P2_eq.symm ▸ hy)).1
    obtain ⟨_, w, hw, hwy⟩ := mem_filter.mp hyV
    obtain ⟨_, ⟨x, hx1, hwx⟩, _⟩ := mem_filter.mp hw
    have hx_in : x ∈ V12 ∩ P1 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w, hw, hwx⟩, hx1⟩
    rw [hp1_eq, mem_singleton] at hx_in
    exact ⟨w, hw, hx_in ▸ hwx, hwy⟩
  have hex_P3 : ∀ z ∈ P3, ∃ w ∈ M13, H.Adj w p2 ∧ H.Adj w z := by
    intro z hz
    have hzV : z ∈ V13 := (mem_inter.mp (hV13_P3_eq.symm ▸ hz)).1
    obtain ⟨_, w, hw, hwz⟩ := mem_filter.mp hzV
    obtain ⟨_, ⟨x, hx1, hwx⟩, _⟩ := mem_filter.mp hw
    have hx_in : x ∈ V13 ∩ P1 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w, hw, hwx⟩, hx1⟩
    rw [hp2_eq, mem_singleton] at hx_in
    exact ⟨w, hw, hx_in ▸ hwx, hwz⟩
  have hdeg_le1_P2 : ∀ u ∈ L2, ∀ r ∈ P2, H.Adj u r → (H.neighborFinset u ∩ L2).card ≤ 1 :=
    fun u hu r hr hur => star_leaf_deg_le1 H hc4 hno8 h01 h012 hr1 hr2 hr3 hr12 hr23 hr31 e12 e23 e31
      hP1sub hP2sub hP3sub d12 d13 d23 hP1_eq (by omega) hL1_un aP1 aP2 aP3 hL2_par hM_deg2
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hM_sub hex_P2 hex_P3
      (fun u' hu' w hw => hmrule_L2 u' (mem_union_left _ hu') w hw) hu hr hur
  have hdeg_le1_P3 : ∀ u ∈ L2, ∀ r ∈ P3, H.Adj u r → (H.neighborFinset u ∩ L2).card ≤ 1 := by
    intro u hu r hr hur
    have hP1_swap : P1 = {p2, p1} := by rw [hP1_eq, Finset.pair_comm]
    have hL1_swap : P1 ∪ P3 ∪ P2 = L1 := by
      rw [← hL1_un]; rw [Finset.union_assoc, Finset.union_comm P3 P2, ← Finset.union_assoc]
    exact star_leaf_deg_le1 H hc4 hno8 h01 h012 hr1 hr3 hr2 hr31.symm hr23.symm hr12.symm
      e31.symm e23.symm e12.symm hP1sub hP3sub hP2sub d13 d12 d23.symm hP1_swap (by omega) hL1_swap
      aP1 aP3 aP2 hL2_par hM_deg2 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hM_sub
      hex_P3 hex_P2 (fun u' hu' w hw => hmrule_L2 u' (mem_union_left _ hu') w hw) hu hr hur
  have hEM_ge4 : 4 ≤ ∑ w ∈ M, (H.neighborFinset w ∩ L3).card := by
    calc 4 = ∑ _w ∈ M, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hM_c4]
      _ ≤ ∑ w ∈ M, (H.neighborFinset w ∩ L3).card := Finset.sum_le_sum fun w hw => by
        have hwL2 : w ∈ L2 := hM_sub hw
        have htot := hL2_nbrs_split w hwL2
        have hd2 := hM_deg2 w hw
        have hle1 : (H.neighborFinset w ∩ L2).card ≤ 1 := by
          rw [hM_eq_1213] at hw
          rcases mem_union.mp hw with h12 | h13
          · obtain ⟨_, _, ⟨y, hy2, hwy⟩⟩ := mem_filter.mp h12
            exact hdeg_le1_P2 w hwL2 y hy2 hwy
          · obtain ⟨_, _, ⟨z, hz3, hwz⟩⟩ := mem_filter.mp h13
            exact hdeg_le1_P3 w hwL2 z hz3 hwz
        omega
  obtain ⟨y0, hy0P2⟩ := Finset.card_pos.mp (by omega : 0 < P2.card)
  have hy0_M_le1 : (H.neighborFinset y0 ∩ M).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
    obtain ⟨hyw1, hw1M⟩ := mem_inter.mp hw1
    obtain ⟨hyw2, hw2M⟩ := mem_inter.mp hw2
    have hnot13 : ∀ w ∈ M13, ¬ H.Adj y0 w := by
      intro w hw hwy
      obtain ⟨hwM, ⟨x, hx1, hwx⟩, ⟨z, hz3, hwz⟩⟩ := mem_filter.mp hw
      have hd2 := hM_deg2 w hwM
      have hsub3 : ({x, y0, z} : Finset W) ⊆ H.neighborFinset w ∩ L1 := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with hv | hv | hv
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w x).mpr hwx, hP1sub hx1⟩
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w y0).mpr hwy.symm, hP2sub hy0P2⟩
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hP3sub hz3⟩
      have hxy : x ≠ y0 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy0P2)
      have hxz : x ≠ z := fun h => (Finset.disjoint_left.mp d13) hx1 (h ▸ hz3)
      have hyz : y0 ≠ z := fun h => (Finset.disjoint_left.mp d23) hy0P2 (h ▸ hz3)
      have := Finset.card_le_card hsub3
      rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz] at this; omega
    have hw1_12 : w1 ∈ M12 := by
      rw [hM_eq_1213] at hw1M; rcases mem_union.mp hw1M with h | h
      · exact h
      · exact (hnot13 w1 h ((H.mem_neighborFinset y0 w1).mp hyw1)).elim
    have hw2_12 : w2 ∈ M12 := by
      rw [hM_eq_1213] at hw2M; rcases mem_union.mp hw2M with h | h
      · exact h
      · exact (hnot13 w2 h ((H.mem_neighborFinset y0 w2).mp hyw2)).elim
    obtain ⟨_, ⟨x1, hx1, hw1x1⟩, _⟩ := mem_filter.mp hw1_12
    obtain ⟨_, ⟨x2, hx2, hw2x2⟩, _⟩ := mem_filter.mp hw2_12
    have hx1_eq : x1 = p1 := by
      have h : x1 ∈ V12 ∩ P1 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w1, hw1_12, hw1x1⟩, hx1⟩
      rw [hp1_eq, mem_singleton] at h; exact h
    have hx2_eq : x2 = p1 := by
      have h : x2 ∈ V12 ∩ P1 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx2, w2, hw2_12, hw2x2⟩, hx2⟩
      rw [hp1_eq, mem_singleton] at h; exact h
    rcases hc4 p1 w1 y0 w2 (hx1_eq ▸ hw1x1).symm ((H.mem_neighborFinset y0 w1).mp hyw1).symm
        ((H.mem_neighborFinset y0 w2).mp hyw2) (hx2_eq ▸ hw2x2) with h | h
    · exact ((Finset.disjoint_left.mp d12) hp1_P1 (h ▸ hy0P2)).elim
    · exact h
  have hy0_S1_pos : 0 < (H.neighborFinset y0 ∩ S1).card := by
    have h3 := hdeg3 y0 hy0P2
    have hL2_eq : M ∪ S1 = L2 := hS1_eq ▸ Finset.union_sdiff_of_subset hM_sub
    have hun : H.neighborFinset y0 ∩ L2 = (H.neighborFinset y0 ∩ M) ∪ (H.neighborFinset y0 ∩ S1) := by
      rw [← Finset.inter_union_distrib_left, hL2_eq]
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint
      ((hS1_eq ▸ Finset.disjoint_sdiff).mono Finset.inter_subset_right Finset.inter_subset_right)] at hc
    omega
  obtain ⟨u0, hu0_in⟩ := Finset.card_pos.mp hy0_S1_pos
  obtain ⟨hy0u0_m, hu0S1⟩ := mem_inter.mp hu0_in
  have hu0_L2 : u0 ∈ L2 := (mem_sdiff.mp (hS1_eq ▸ hu0S1)).1
  have hu0_degL3_ge2 : 2 ≤ (H.neighborFinset u0 ∩ L3).card := by
    have hle1 := hdeg_le1_P2 u0 hu0_L2 y0 hy0P2 ((H.mem_neighborFinset y0 u0).mp hy0u0_m).symm
    have htot := hL2_nbrs_split u0 hu0_L2
    have hd1 := hS1_deg1 u0 hu0S1; omega
  have hES_ge11 : 11 ≤ ∑ u ∈ S1, (H.neighborFinset u ∩ L3).card := by
    rw [← Finset.add_sum_erase _ _ hu0S1]
    have hrest : (S1.erase u0).card ≤ ∑ u ∈ S1.erase u0, (H.neighborFinset u ∩ L3).card := by
      calc (S1.erase u0).card = ∑ _u ∈ S1.erase u0, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ u ∈ S1.erase u0, (H.neighborFinset u ∩ L3).card := Finset.sum_le_sum fun u hu => by
          have huS := mem_of_mem_erase hu
          have huL2 := (mem_sdiff.mp (hS1_eq ▸ huS)).1
          have htot := hL2_nbrs_split u huL2; have hd1 := hS1_deg1 u huS
          have h2 := hdeg_L2_le2 u (mem_union_left _ huL2); omega
    rw [card_erase_of_mem hu0S1, hS1_c10] at hrest; omega
  let L3_M : Finset W := L3.filter (fun t => ∃ w ∈ M, H.Adj t w)
  let L3_S : Finset W := L3 \ L3_M
  have hL3_part : L3_M.card + L3_S.card = L3.card := by
    simpa [L3_S, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t => ∃ w ∈ M, H.Adj t w) L3)
  have hL3M_eq : L3_M.card = ∑ w ∈ M, (H.neighborFinset w ∩ L3).card := by
    rw [double_count_adj H M L3]
    have hdisj : Disjoint L3_M L3_S := Finset.disjoint_sdiff
    have hunion : L3_M ∪ L3_S = L3 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ M).card) hdisj
    rw [hunion] at hsp; rw [hsp]
    have h1 : ∀ t ∈ L3_M, (H.neighborFinset t ∩ M).card = 1 := by
      intro t ht
      obtain ⟨htL3, w, hwM, htw⟩ := mem_filter.mp ht
      have hle1 := hmrule_L2 t (mem_union_right _ htL3) w hwM htw
      have hsub : H.neighborFinset t ∩ M ⊆ H.neighborFinset t ∩ L2 := Finset.inter_subset_inter_left hM_sub
      have hge1 := Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hwM⟩⟩
      have := Finset.card_le_card hsub; omega
    have h0 : ∀ t ∈ L3_S, (H.neighborFinset t ∩ M).card = 0 := by
      intro t ht; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, w, (mem_inter.mp hw).2,
        (H.mem_neighborFinset t w).mp (mem_inter.mp hw).1⟩)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, add_zero]
  have hES_le : ∑ u ∈ S1, (H.neighborFinset u ∩ L3).card ≤ 2 * L3_S.card := by
    rw [double_count_adj H S1 L3]
    have hdisj : Disjoint L3_M L3_S := Finset.disjoint_sdiff
    have hunion : L3_M ∪ L3_S = L3 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ S1).card) hdisj
    rw [hunion] at hsp; rw [hsp]
    have h0 : ∀ t ∈ L3_M, (H.neighborFinset t ∩ S1).card = 0 := by
      intro t ht
      obtain ⟨htL3, w, hwM, htw⟩ := mem_filter.mp ht
      have hle1 := hmrule_L2 t (mem_union_right _ htL3) w hwM htw
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨htu_m, huS⟩ := mem_inter.mp hu
      have huw : u ≠ w := fun h => (mem_sdiff.mp (hS1_eq ▸ huS)).2 (h ▸ hwM)
      have hpair_sub : ({w, u} : Finset W) ⊆ H.neighborFinset t ∩ L2 := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hM_sub hwM⟩
        · rw [hv]; exact mem_inter.mpr ⟨htu_m, (mem_sdiff.mp (hS1_eq ▸ huS)).1⟩
      have := Finset.card_le_card hpair_sub; rw [card_pair huw.symm] at this; omega
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, zero_add]
    calc ∑ t ∈ L3_S, (H.neighborFinset t ∩ S1).card
        ≤ ∑ _t ∈ L3_S, 2 := Finset.sum_le_sum fun t ht =>
          (Finset.card_le_card (Finset.inter_subset_inter_left (hS1_eq ▸ Finset.sdiff_subset))).trans
            (hdeg_L2_le2 t (mem_union_right _ (mem_sdiff.mp ht).1))
      _ = 2 * L3_S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega
private lemma iso_case_thirty_three
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {a b c : W} {L0 A B C L1 L2 L3 M M2 M3 S1 M_AB M_AC M_BC V_AB V_AC V_BC : Finset W}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (ha0 : a ∈ L0) (hb0 : b ∈ L0) (hc0 : c ∈ L0)
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    (hS0123_card : (L0 ∪ L1 ∪ L2 ∪ L3).card = 9 + L2.card + L3.card)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAc : A.card = 2) (hBc : B.card = 2) (hCc : C.card = 2)
    (hAsub : A ⊆ L1) (hBsub : B ⊆ L1) (hCsub : C ⊆ L1)
    (hL1_eq : L1 = A ∪ B ∪ C)
    (hA_adj : ∀ x ∈ A, H.Adj a x) (hB_adj : ∀ x ∈ B, H.Adj b x) (hC_adj : ∀ x ∈ C, H.Adj c x)
    (hdeg_A_L2 : ∀ x ∈ A, (H.neighborFinset x ∩ L2).card = 3)
    (hdeg_B_L2 : ∀ y ∈ B, (H.neighborFinset y ∩ L2).card = 3)
    (hdeg_C_L2 : ∀ z ∈ C, (H.neighborFinset z ∩ L2).card = 3)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hL2_nbrs_split : ∀ w ∈ L2,
      (H.neighborFinset w ∩ L1).card + (H.neighborFinset w ∩ L2).card +
        (H.neighborFinset w ∩ L3).card = 4)
    (hL2_degL1_bounds : ∀ w ∈ L2, 1 ≤ (H.neighborFinset w ∩ L1).card ∧ (H.neighborFinset w ∩ L1).card ≤ 3)
    (hM_eq : M = L2.filter (fun w => 2 ≤ (H.neighborFinset w ∩ L1).card))
    (hM2_eq : M2 = L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 2))
    (hM3_eq : M3 = L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 3))
    (hS1_eq : S1 = L2 \ M)
    (hM_eq_M23 : M = M2 ∪ M3) (hM_card_eq : M.card = M2.card + M3.card)
    (hL2_card_formula : L2.card + 2 * M3.card + M2.card = ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card)
    (h3port_iso : ∀ w0 ∈ M3, ∀ w1 ∈ M, w1 = w0)
    (hMAB_eq : M_AB = M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)))
    (hMAC_eq : M_AC = M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)))
    (hMBC_eq : M_BC = M2.filter (fun w => (∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)))
    (hM2_card_sum : M2.card = M_AB.card + M_AC.card + M_BC.card)
    (hV_sum_le6 : V_AB.card + V_AC.card + V_BC.card ≤ 6)
    (hAB_b : M_AB.card ≤ 2 ∧ (M_AB.Nonempty → M_AB.card + 1 ≤ V_AB.card))
    (hAC_b : M_AC.card ≤ 2 ∧ (M_AC.Nonempty → M_AC.card + 1 ≤ V_AC.card))
    (hBC_b : M_BC.card ≤ 2 ∧ (M_BC.Nonempty → M_BC.card + 1 ≤ V_BC.card))
    (hdeg_L2_le2 : ∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2)
    (hmrule_L2 : ∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1) :
    33 ≤ Fintype.card W := by
  classical
  have hM_sub : M ⊆ L2 := hM_eq ▸ Finset.filter_subset _ _
  have hS1_deg1 : ∀ u ∈ S1, (H.neighborFinset u ∩ L1).card = 1 := by
    intro u hu
    have huL2 := (mem_sdiff.mp (hS1_eq ▸ hu)).1
    have hu_notM := (mem_sdiff.mp (hS1_eq ▸ hu)).2
    have hb := hL2_degL1_bounds u huL2
    have hlt : ¬ (2 ≤ (H.neighborFinset u ∩ L1).card) := fun h => hu_notM (hM_eq ▸ mem_filter.mpr ⟨huL2, h⟩)
    omega
  have he1_eq : ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card = 18 := by
    rw [hL1_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.sum_union hAB]
    rw [Finset.sum_congr rfl hdeg_A_L2, Finset.sum_congr rfl hdeg_B_L2, Finset.sum_congr rfl hdeg_C_L2]
    rw [Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hAc, hBc, hCc]
  by_cases hM3_ne : M3.Nonempty
  · obtain ⟨w0, hw0⟩ := hM3_ne
    have hM_eq_w0 : M = {w0} := by
      ext w; simp only [mem_singleton]
      exact ⟨fun hw => h3port_iso w0 hw0 w hw, fun h => h ▸ (by rw [hM_eq_M23]; exact mem_union_right _ hw0)⟩
    have hM3_card : M3.card = 1 := by
      have hle := Finset.card_le_card (show M3 ⊆ M by rw [hM_eq_M23]; exact Finset.subset_union_right)
      rw [hM_eq_w0, card_singleton] at hle
      have hge := Finset.card_pos.mpr ⟨w0, hw0⟩; omega
    have hM2_card : M2.card = 0 := by
      have : M.card = 1 := by rw [hM_eq_w0, card_singleton]
      omega
    have hL2_card : L2.card = 16 := by omega
    have hS1_card : S1.card = 15 := by
      have := Finset.card_sdiff_add_card_eq_card hM_sub
      rw [← hS1_eq, hM_eq_w0, card_singleton] at this; omega
    have hw0_L2 : w0 ∈ L2 := (mem_filter.mp (hM3_eq ▸ hw0)).1
    have hL3_ge8 : 8 ≤ L3.card := by
      let E_S : ℕ := ∑ u ∈ S1, (H.neighborFinset u ∩ L3).card
      by_cases hw0_to_L3 : (H.neighborFinset w0 ∩ L3).card = 1
      · obtain ⟨t0, ht0_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ L3).card)
        obtain ⟨hw0t0_m, ht0L3⟩ := mem_inter.mp ht0_in
        have hw0t0 : H.Adj w0 t0 := (H.mem_neighborFinset w0 t0).mp hw0t0_m
        have ht0_no_S1 : (H.neighborFinset t0 ∩ S1).card = 0 := by
          have hle1 := hmrule_L2 t0 (mem_union_right _ ht0L3) w0 (by rw [hM_eq_w0]; simp) hw0t0.symm
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu
          obtain ⟨ht0u_m, huS⟩ := mem_inter.mp hu
          have huw0 : u ≠ w0 := fun h => (mem_sdiff.mp (hS1_eq ▸ huS)).2 (by rw [h, hM_eq_w0]; simp)
          have hpair_sub : ({w0, u} : Finset W) ⊆ H.neighborFinset t0 ∩ L2 := by
            intro v hv; simp only [mem_insert, mem_singleton] at hv
            rcases hv with hv | hv
            · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset t0 w0).mpr hw0t0.symm, hw0_L2⟩
            · rw [hv]; exact mem_inter.mpr ⟨ht0u_m, (mem_sdiff.mp (hS1_eq ▸ huS)).1⟩
          have := Finset.card_le_card hpair_sub; rw [card_pair huw0.symm] at this; omega
        have hES_ge15 : 15 ≤ E_S := by
          calc 15 = ∑ _u ∈ S1, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hS1_card]
            _ ≤ E_S := Finset.sum_le_sum fun u hu => by
              have huL2 := (mem_sdiff.mp (hS1_eq ▸ hu)).1
              have htot := hL2_nbrs_split u huL2; have hd1 := hS1_deg1 u hu
              have h2 := hdeg_L2_le2 u (mem_union_left _ huL2); omega
        have hES_le : E_S ≤ 2 * (L3.erase t0).card := by
          dsimp only [E_S]
          rw [double_count_adj H S1 L3, ← Finset.add_sum_erase _ _ ht0L3, ht0_no_S1, zero_add]
          calc ∑ t ∈ L3.erase t0, (H.neighborFinset t ∩ S1).card
              ≤ ∑ _t ∈ L3.erase t0, 2 := Finset.sum_le_sum fun t ht =>
                (Finset.card_le_card (Finset.inter_subset_inter_left (hS1_eq ▸ Finset.sdiff_subset))).trans
                  (hdeg_L2_le2 t (mem_union_right _ (mem_of_mem_erase ht)))
            _ = 2 * (L3.erase t0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [card_erase_of_mem ht0L3] at hES_le; omega
      · have hw0_L2_1 : (H.neighborFinset w0 ∩ L2).card = 1 := by
          have htot := hL2_nbrs_split w0 hw0_L2; have h3 := (mem_filter.mp (hM3_eq ▸ hw0)).2; omega
        obtain ⟨u0, hu0_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ L2).card)
        obtain ⟨hw0u0_m, hu0L2⟩ := mem_inter.mp hu0_in
        have hw0u0 : H.Adj w0 u0 := (H.mem_neighborFinset w0 u0).mp hw0u0_m
        have hu0_S1 : u0 ∈ S1 :=
          hS1_eq ▸ mem_sdiff.mpr ⟨hu0L2, by rw [hM_eq_w0, mem_singleton]; exact (H.ne_of_adj hw0u0).symm⟩
        have hu0_degL3 : (H.neighborFinset u0 ∩ L3).card = 2 := by
          have hle1 := hmrule_L2 u0 (mem_union_left _ hu0L2) w0 (by rw [hM_eq_w0]; simp) hw0u0.symm
          have hge1 := Finset.card_pos.mpr ⟨w0, mem_inter.mpr ⟨(H.mem_neighborFinset u0 w0).mpr hw0u0.symm, hw0_L2⟩⟩
          have htot := hL2_nbrs_split u0 hu0L2; have hd1 := hS1_deg1 u0 hu0_S1; omega
        have hES_ge16 : 16 ≤ E_S := by
          dsimp only [E_S]; rw [← Finset.add_sum_erase _ _ hu0_S1, hu0_degL3]
          have hrest : (S1.erase u0).card ≤ ∑ u ∈ S1.erase u0, (H.neighborFinset u ∩ L3).card := by
            calc (S1.erase u0).card = ∑ _u ∈ S1.erase u0, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
              _ ≤ ∑ u ∈ S1.erase u0, (H.neighborFinset u ∩ L3).card := Finset.sum_le_sum fun u hu => by
                have huS := mem_of_mem_erase hu; have huL2 := (mem_sdiff.mp (hS1_eq ▸ huS)).1
                have htot := hL2_nbrs_split u huL2; have hd1 := hS1_deg1 u huS
                have h2 := hdeg_L2_le2 u (mem_union_left _ huL2); omega
          rw [card_erase_of_mem hu0_S1, hS1_card] at hrest; omega
        have hES_le : E_S ≤ 2 * L3.card := by
          dsimp only [E_S]; rw [double_count_adj H S1 L3]
          calc ∑ t ∈ L3, (H.neighborFinset t ∩ S1).card
              ≤ ∑ _t ∈ L3, 2 := Finset.sum_le_sum fun t ht =>
                (Finset.card_le_card (Finset.inter_subset_inter_left (hS1_eq ▸ Finset.sdiff_subset))).trans
                  (hdeg_L2_le2 t (mem_union_right _ ht))
            _ = 2 * L3.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
    have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
    rw [hS0123_card] at hle_univ; omega
  · have hM3_card : M3.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hM3_ne)
    have hM_eq_M2 : M = M2 := by
      rw [hM_eq_M23, Finset.not_nonempty_iff_eq_empty.mp hM3_ne, Finset.union_empty]
    have hL2_eq : M ∪ S1 = L2 := hS1_eq ▸ Finset.union_sdiff_of_subset hM_sub
    have hL2_card : L2.card + M2.card = 18 := by omega
    have hS1_card : S1.card + 2 * M2.card = 18 := by
      have := Finset.card_sdiff_add_card_eq_card hM_sub
      rw [← hS1_eq, hM_eq_M2] at this; omega
    have hL3_ge9 : 9 ≤ L3.card := by
      have hmb : 2 * M.card + S1.card ≤ 2 * L3.card := by
        refine master_multiport_bound H M S1 L3 (hS1_eq ▸ Finset.disjoint_sdiff) ?_ ?_ ?_ ?_
        · intro w hw; rw [hL2_eq]
          have htot := hL2_nbrs_split w (hM_sub hw)
          have hd2 := (mem_filter.mp (hM2_eq ▸ (hM_eq_M2 ▸ hw))).2; omega
        · intro u hu; rw [hL2_eq]
          have htot := hL2_nbrs_split u (mem_sdiff.mp (hS1_eq ▸ hu)).1
          have hd1 := hS1_deg1 u hu; omega
        · intro u hu; rw [hL2_eq] at hu ⊢; exact hdeg_L2_le2 u hu
        · intro u hu w hw huw; rw [hL2_eq] at hu ⊢; exact hmrule_L2 u hu w hw huw
      rw [hM_eq_M2] at hmb; omega
    have h1 : M_AB.card = 0 ∨ M_AB.card + 1 ≤ V_AB.card := by
      by_cases h : M_AB.Nonempty; · exact Or.inr (hAB_b.2 h)
      · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
    have h2 : M_AC.card = 0 ∨ M_AC.card + 1 ≤ V_AC.card := by
      by_cases h : M_AC.Nonempty; · exact Or.inr (hAC_b.2 h)
      · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
    have h3 : M_BC.card = 0 ∨ M_BC.card + 1 ≤ V_BC.card := by
      by_cases h : M_BC.Nonempty; · exact Or.inr (hBC_b.2 h)
      · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
    have b1 := hAB_b.1; have b2 := hAC_b.1; have b3 := hBC_b.1
    by_cases hM2_le3 : M2.card ≤ 3
    · have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
      rw [hS0123_card] at hle_univ; omega
    · have hM2_eq4 : M2.card = 4 := by omega
      have hM_c4 : M.card = 4 := by rw [hM_eq_M2, hM2_eq4]
      have hS1_c10 : S1.card = 10 := by omega
      have hM_deg2 : ∀ w ∈ M, (H.neighborFinset w ∩ L1).card = 2 := by
        intro w hw
        have hw2 : w ∈ M2 := hM_eq_M2 ▸ hw
        rw [hM2_eq] at hw2
        exact (mem_filter.mp hw2).2
      have h2_cases : (M_AB.card = 2 ∧ M_AC.card = 2) ∨
          (M_AB.card = 2 ∧ M_BC.card = 2) ∨ (M_AC.card = 2 ∧ M_BC.card = 2) := by omega
      have hL3_ge10 : 10 ≤ L3.card := by
        rcases h2_cases with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
        · exact iso_star_boost_ge10 H hc4 hno8 h01 h012 hM_sub hS1_eq hM_c4 hS1_c10 hM_deg2 hS1_deg1
            hL2_par hL2_nbrs_split hdeg_L2_le2 hmrule_L2 a b c A B C ha0 hb0 hc0 hab_ne hbc_ne hca_ne
            hab hbc hca hAsub hBsub hCsub hAB hAC hBC hAc hBc hCc hA_adj hB_adj hC_adj hdeg_B_L2 hL1_eq.symm
            (by rw [hM_eq_M2, ← hMAB_eq]; exact c1) (by rw [hM_eq_M2, ← hMAC_eq]; exact c2)
        · have hM_BA : (M.filter (fun w => (∃ x ∈ B, H.Adj w x) ∧ (∃ y ∈ A, H.Adj w y))).card = 2 := by
            rw [hM_eq_M2, ← c1, hMAB_eq]; congr 1; ext w; simp only [mem_filter]
            exact ⟨fun ⟨h, hB, hA⟩ => ⟨h, hA, hB⟩, fun ⟨h, hA, hB⟩ => ⟨h, hB, hA⟩⟩
          have hL1_un : B ∪ A ∪ C = L1 := by rw [hL1_eq, Finset.union_comm B A]
          exact iso_star_boost_ge10 H hc4 hno8 h01 h012 hM_sub hS1_eq hM_c4 hS1_c10 hM_deg2 hS1_deg1
            hL2_par hL2_nbrs_split hdeg_L2_le2 hmrule_L2 b a c B A C hb0 ha0 hc0 hab_ne.symm hca_ne.symm hbc_ne.symm
            hab.symm hca.symm hbc.symm hBsub hAsub hCsub hAB.symm hBC hAC hBc hAc hCc hB_adj hA_adj hC_adj
            hdeg_A_L2 hL1_un hM_BA (by rw [hM_eq_M2, ← hMBC_eq]; exact c2)
        · have hM_CA : (M.filter (fun w => (∃ x ∈ C, H.Adj w x) ∧ (∃ y ∈ A, H.Adj w y))).card = 2 := by
            rw [hM_eq_M2, ← c1, hMAC_eq]; congr 1; ext w; simp only [mem_filter]
            exact ⟨fun ⟨h, hC, hA⟩ => ⟨h, hA, hC⟩, fun ⟨h, hA, hC⟩ => ⟨h, hC, hA⟩⟩
          have hM_CB : (M.filter (fun w => (∃ x ∈ C, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y))).card = 2 := by
            rw [hM_eq_M2, ← c2, hMBC_eq]; congr 1; ext w; simp only [mem_filter]
            exact ⟨fun ⟨h, hC, hB⟩ => ⟨h, hB, hC⟩, fun ⟨h, hB, hC⟩ => ⟨h, hC, hB⟩⟩
          have hL1_un : C ∪ A ∪ B = L1 := by rw [hL1_eq, Finset.union_assoc, Finset.union_comm C (A ∪ B)]
          exact iso_star_boost_ge10 H hc4 hno8 h01 h012 hM_sub hS1_eq hM_c4 hS1_c10 hM_deg2 hS1_deg1
            hL2_par hL2_nbrs_split hdeg_L2_le2 hmrule_L2 c a b C A B hc0 ha0 hb0 hca_ne hab_ne hbc_ne
            hca hab hbc hCsub hAsub hBsub hAC.symm hBC.symm hAB hCc hAc hBc hC_adj hA_adj hB_adj
            hdeg_A_L2 hL1_un hM_CA hM_CB
      have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
      rw [hS0123_card] at hle_univ; omega
theorem thirty_three_of_leaf_or_isolated_triangle
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (a b c : W) (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (hiso_a : ∀ u v : W, H.Adj a u → H.Adj a v → H.Adj u v → ({u, v} : Finset W) = {b, c})
    (hiso_b : ∀ u v : W, H.Adj b u → H.Adj b v → H.Adj u v → ({u, v} : Finset W) = {a, c}) :
    33 ≤ Fintype.card W := by
  classical
  have hab_ne : a ≠ b := H.ne_of_adj hab
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  have hca_ne : c ≠ a := H.ne_of_adj hca
  let L0 : Finset W := {a, b, c}
  let A : Finset W := ((H.neighborFinset a).erase b).erase c
  let B : Finset W := ((H.neighborFinset b).erase a).erase c
  let C : Finset W := ((H.neighborFinset c).erase a).erase b
  have ha0 : a ∈ L0 := by simp [L0]
  have hb0 : b ∈ L0 := by simp [L0]
  have hc0 : c ∈ L0 := by simp [L0]
  have hL0_card : L0.card = 3 := by
    rw [card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]), card_pair hbc_ne]
  have hA_card : A.card = 2 := by
    have hbN : b ∈ H.neighborFinset a := (H.mem_neighborFinset a b).mpr hab
    have hcN : c ∈ (H.neighborFinset a).erase b :=
      mem_erase.mpr ⟨hbc_ne.symm, (H.mem_neighborFinset a c).mpr hca.symm⟩
    rw [card_erase_of_mem hcN, card_erase_of_mem hbN, card_neighborFinset_eq_degree, h4 a]
  have hB_card : B.card = 2 := by
    have haN : a ∈ H.neighborFinset b := (H.mem_neighborFinset b a).mpr hab.symm
    have hcN : c ∈ (H.neighborFinset b).erase a :=
      mem_erase.mpr ⟨hca_ne, (H.mem_neighborFinset b c).mpr hbc⟩
    rw [card_erase_of_mem hcN, card_erase_of_mem haN, card_neighborFinset_eq_degree, h4 b]
  have hC_card : C.card = 2 := by
    have haN : a ∈ H.neighborFinset c := (H.mem_neighborFinset c a).mpr hca
    have hbN : b ∈ (H.neighborFinset c).erase a :=
      mem_erase.mpr ⟨hab_ne.symm, (H.mem_neighborFinset c b).mpr hbc.symm⟩
    rw [card_erase_of_mem hbN, card_erase_of_mem haN, card_neighborFinset_eq_degree, h4 c]
  have hA_adj : ∀ x ∈ A, H.Adj a x := fun x hx =>
    (H.mem_neighborFinset a x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
  have hB_adj : ∀ x ∈ B, H.Adj b x := fun x hx =>
    (H.mem_neighborFinset b x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
  have hC_adj : ∀ x ∈ C, H.Adj c x := fun x hx =>
    (H.mem_neighborFinset c x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
  have hA_notL0 : Disjoint L0 A := by
    rw [Finset.disjoint_left]; intro x hxL0 hxA
    have hx_nb := mem_of_mem_erase (mem_of_mem_erase hxA)
    have hxc : x ≠ c := (mem_erase.mp hxA).1
    have hxb : x ≠ b := (mem_erase.mp (mem_of_mem_erase hxA)).1
    simp only [L0, mem_insert, mem_singleton] at hxL0
    rcases hxL0 with rfl | rfl | rfl
    · exact H.loopless.irrefl x ((H.mem_neighborFinset x x).mp hx_nb)
    · exact hxb rfl
    · exact hxc rfl
  have hB_notL0 : Disjoint L0 B := by
    rw [Finset.disjoint_left]; intro x hxL0 hxB
    have hx_nb := mem_of_mem_erase (mem_of_mem_erase hxB)
    have hxc : x ≠ c := (mem_erase.mp hxB).1
    have hxa : x ≠ a := (mem_erase.mp (mem_of_mem_erase hxB)).1
    simp only [L0, mem_insert, mem_singleton] at hxL0
    rcases hxL0 with rfl | rfl | rfl
    · exact hxa rfl
    · exact H.loopless.irrefl x ((H.mem_neighborFinset x x).mp hx_nb)
    · exact hxc rfl
  have hC_notL0 : Disjoint L0 C := by
    rw [Finset.disjoint_left]; intro x hxL0 hxC
    have hx_nb := mem_of_mem_erase (mem_of_mem_erase hxC)
    have hxb : x ≠ b := (mem_erase.mp hxC).1
    have hxa : x ≠ a := (mem_erase.mp (mem_of_mem_erase hxC)).1
    simp only [L0, mem_insert, mem_singleton] at hxL0
    rcases hxL0 with rfl | rfl | rfl
    · exact hxa rfl
    · exact hxb rfl
    · exact H.loopless.irrefl x ((H.mem_neighborFinset x x).mp hx_nb)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    rcases hc4 a x b c (hA_adj x hxA) (hB_adj x hxB).symm hbc hca with h | h
    · exact hab_ne h
    · exact (mem_erase.mp hxA).1 h
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    rcases hc4 a x c b (hA_adj x hxA) (hC_adj x hxC).symm hbc.symm hab.symm with h | h
    · exact hca_ne.symm h
    · exact (mem_erase.mp (mem_of_mem_erase hxA)).1 h
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x hxB hxC
    rcases hc4 b x c a (hB_adj x hxB) (hC_adj x hxC).symm hca hab with h | h
    · exact hbc_ne h
    · exact (mem_erase.mp (mem_of_mem_erase hxB)).1 h
  obtain ⟨c1, c2, hc12_ne, hC_eq⟩ := Finset.card_eq_two.mp hC_card
  let L1 : Finset W := A ∪ B ∪ C
  have hL1_card : L1.card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)]
    rw [Finset.card_union_of_disjoint hAB, hA_card, hB_card, hC_card]
  have h01 : Disjoint L0 L1 :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hA_notL0, hB_notL0⟩, hC_notL0⟩
  have hAsub : A ⊆ L1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hBsub : B ⊆ L1 := Finset.subset_union_right.trans Finset.subset_union_left
  have hCsub : C ⊆ L1 := Finset.subset_union_right
  have hno_A_bc : ∀ x ∈ A, ¬ H.Adj x b ∧ ¬ H.Adj x c := by
    intro x hx; constructor
    · intro hxb; exact (Finset.disjoint_left.mp hAB) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1,
        mem_erase.mpr ⟨(H.ne_of_adj (hA_adj x hx)).symm, (H.mem_neighborFinset b x).mpr hxb.symm⟩⟩)
    · intro hxc; exact (Finset.disjoint_left.mp hAC) hx (mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hx)).1,
        mem_erase.mpr ⟨(H.ne_of_adj (hA_adj x hx)).symm, (H.mem_neighborFinset c x).mpr hxc.symm⟩⟩)
  have hno_B_ac : ∀ x ∈ B, ¬ H.Adj x a ∧ ¬ H.Adj x c := by
    intro x hx; constructor
    · intro hxa; exact (Finset.disjoint_left.mp hAB) (mem_erase.mpr ⟨(mem_erase.mp hx).1,
        mem_erase.mpr ⟨(H.ne_of_adj (hB_adj x hx)).symm, (H.mem_neighborFinset a x).mpr hxa.symm⟩⟩) hx
    · intro hxc; exact (Finset.disjoint_left.mp hBC) hx (mem_erase.mpr ⟨(H.ne_of_adj (hB_adj x hx)).symm,
        mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hx)).1, (H.mem_neighborFinset c x).mpr hxc.symm⟩⟩)
  have hno_C_ab : ∀ x ∈ C, ¬ H.Adj x a ∧ ¬ H.Adj x b := by
    intro x hx; constructor
    · intro hxa; exact (Finset.disjoint_left.mp hAC) (mem_erase.mpr ⟨(H.ne_of_adj (hC_adj x hx)).symm,
        mem_erase.mpr ⟨(mem_erase.mp hx).1, (H.mem_neighborFinset a x).mpr hxa.symm⟩⟩) hx
    · intro hxb; exact (Finset.disjoint_left.mp hBC) (mem_erase.mpr ⟨(H.ne_of_adj (hC_adj x hx)).symm,
        mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hx)).1, (H.mem_neighborFinset b x).mpr hxb.symm⟩⟩) hx
  have hno_AB_edge : ∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y := by
    intro x hx y hy hxy
    rcases hc4 a x y b (hA_adj x hx) hxy (hB_adj y hy).symm hab.symm with h | h
    · exact (Finset.disjoint_left.mp hB_notL0) ha0 (h ▸ hy)
    · exact (Finset.disjoint_left.mp hA_notL0) hb0 (h.symm ▸ hx)
  have hno_AC_edge : ∀ x ∈ A, ∀ z ∈ C, ¬ H.Adj x z := by
    intro x hx z hz hxz
    rcases hc4 a x z c (hA_adj x hx) hxz (hC_adj z hz).symm hca with h | h
    · exact (Finset.disjoint_left.mp hC_notL0) ha0 (h ▸ hz)
    · exact (Finset.disjoint_left.mp hA_notL0) hc0 (h.symm ▸ hx)
  have hno_BC_edge : ∀ y ∈ B, ∀ z ∈ C, ¬ H.Adj y z := by
    intro y hy z hz hyz
    rcases hc4 b y z c (hB_adj y hy) hyz (hC_adj z hz).symm hbc.symm with h | h
    · exact (Finset.disjoint_left.mp hC_notL0) hb0 (h ▸ hz)
    · exact (Finset.disjoint_left.mp hB_notL0) hc0 (h.symm ▸ hy)
  have hno_AA_edge : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y := by
    intro x hx y hy hxy
    have hpair := hiso_a x y (hA_adj x hx) (hA_adj y hy) hxy
    have hx_in : x ∈ ({b, c} : Finset W) := by rw [← hpair]; simp
    have hxL0 : x ∈ L0 := by simp only [mem_insert, mem_singleton] at hx_in; rcases hx_in with rfl | rfl <;> assumption
    exact (Finset.disjoint_left.mp hA_notL0) hxL0 hx
  have hno_BB_edge : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y := by
    intro x hx y hy hxy
    have hpair := hiso_b x y (hB_adj x hx) (hB_adj y hy) hxy
    have hx_in : x ∈ ({a, c} : Finset W) := by rw [← hpair]; simp
    have hxL0 : x ∈ L0 := by simp only [mem_insert, mem_singleton] at hx_in; rcases hx_in with rfl | rfl <;> assumption
    exact (Finset.disjoint_left.mp hB_notL0) hxL0 hx
  let L2 : Finset W := (Finset.univ \ (L0 ∪ L1)).filter (fun w => ∃ u ∈ L1, H.Adj w u)
  let L3 : Finset W := (Finset.univ \ (L0 ∪ L1 ∪ L2)).filter (fun t => ∃ w ∈ L2, H.Adj t w)
  have h012 : Disjoint (L0 ∪ L1) L2 := Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)
  have h0123 : Disjoint (L0 ∪ L1 ∪ L2) L3 := Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)
  have hS0123_card : (L0 ∪ L1 ∪ L2 ∪ L3).card = 9 + L2.card + L3.card := by
    rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
      Finset.card_union_of_disjoint h01, hL0_card, hL1_card]
  have hN_L0_sub : ∀ v ∈ L0, H.neighborFinset v ⊆ L0 ∪ L1 := by
    intro v hv w hw
    simp only [L0, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · by_cases hwb : w = b
      · exact mem_union_left _ (hwb ▸ hb0)
      · by_cases hwc : w = c
        · exact mem_union_left _ (hwc ▸ hc0)
        · exact mem_union_right _ (hAsub (mem_erase.mpr ⟨hwc, mem_erase.mpr ⟨hwb, hw⟩⟩))
    · by_cases hwa : w = a
      · exact mem_union_left _ (hwa ▸ ha0)
      · by_cases hwc : w = c
        · exact mem_union_left _ (hwc ▸ hc0)
        · exact mem_union_right _ (hBsub (mem_erase.mpr ⟨hwc, mem_erase.mpr ⟨hwa, hw⟩⟩))
    · by_cases hwa : w = a
      · exact mem_union_left _ (hwa ▸ ha0)
      · by_cases hwb : w = b
        · exact mem_union_left _ (hwb ▸ hb0)
        · exact mem_union_right _ (hCsub (mem_erase.mpr ⟨hwb, mem_erase.mpr ⟨hwa, hw⟩⟩))
  have hL2_nbrs_split : ∀ w ∈ L2,
      (H.neighborFinset w ∩ L1).card + (H.neighborFinset w ∩ L2).card +
        (H.neighborFinset w ∩ L3).card = 4 := by
    intro w hw
    have hsub : H.neighborFinset w ⊆ L1 ∪ L2 ∪ L3 := by
      intro z hz
      have hwz := (H.mem_neighborFinset w z).mp hz
      by_cases hzS01 : z ∈ L0 ∪ L1
      · rcases mem_union.mp hzS01 with hzL0 | hzL1
        · exact ((mem_sdiff.mp (mem_filter.mp hw).1).2 (hN_L0_sub z hzL0 ((H.mem_neighborFinset z w).mpr hwz.symm))).elim
        · exact mem_union_left _ (mem_union_left _ hzL1)
      · by_cases hzL2 : z ∈ L2
        · exact mem_union_left _ (mem_union_right _ hzL2)
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, ?_⟩, w, hw, hwz.symm⟩)
          intro hzS012; rcases mem_union.mp hzS012 with h1 | h2; exact hzS01 h1; exact hzL2 h2
    have h12 : Disjoint L1 L2 := h012.mono_left Finset.subset_union_right
    have h123 : Disjoint (L1 ∪ L2) L3 :=
      h0123.mono_left (Finset.union_subset_union_left Finset.subset_union_right)
    have heq : H.neighborFinset w =
        (H.neighborFinset w ∩ L1) ∪ (H.neighborFinset w ∩ L2) ∪ (H.neighborFinset w ∩ L3) := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
        Finset.inter_eq_left.mpr hsub]
    have hcard := congrArg Finset.card heq
    rw [card_neighborFinset_eq_degree, h4 w] at hcard
    rw [Finset.card_union_of_disjoint (h123.mono
      (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
        (Finset.inter_subset_right.trans Finset.subset_union_right)) Finset.inter_subset_right)] at hcard
    rw [Finset.card_union_of_disjoint (h12.mono Finset.inter_subset_right Finset.inter_subset_right)] at hcard
    exact hcard.symm
  have hdeg_A_L2 : ∀ x ∈ A, (H.neighborFinset x ∩ L2).card = 3 := by
    intro x hx
    have hsub : H.neighborFinset x ∩ (L0 ∪ L1) = {a} := by
      ext z; simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hxz, hzS⟩
        rcases mem_union.mp hzS with hzL0 | hzL1
        · simp only [L0, mem_insert, mem_singleton] at hzL0
          rcases hzL0 with rfl | rfl | rfl
          · rfl
          · exact ((hno_A_bc x hx).1 hxz).elim
          · exact ((hno_A_bc x hx).2 hxz).elim
        · rcases mem_union.mp hzL1 with hzAB | hzC
          · rcases mem_union.mp hzAB with hzA | hzB
            · exact (hno_AA_edge x hx z hzA hxz).elim
            · exact (hno_AB_edge x hx z hzB hxz).elim
          · exact (hno_AC_edge x hx z hzC hxz).elim
      · rintro rfl; exact ⟨(hA_adj x hx).symm, mem_union_left _ ha0⟩
    have hL2_eq : H.neighborFinset x ∩ L2 = H.neighborFinset x \ (L0 ∪ L1) := by
      ext z; simp only [L2, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, H.mem_neighborFinset]
      exact ⟨fun ⟨hxz, hzS, _⟩ => ⟨hxz, hzS⟩, fun ⟨hxz, hzS⟩ => ⟨hxz, hzS, x, hAsub hx, hxz.symm⟩⟩
    rw [hL2_eq]
    have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset x) (L0 ∪ L1)
    rw [hsub, card_singleton, card_neighborFinset_eq_degree, h4 x] at hadd; omega
  have hdeg_B_L2 : ∀ y ∈ B, (H.neighborFinset y ∩ L2).card = 3 := by
    intro y hy
    have hsub : H.neighborFinset y ∩ (L0 ∪ L1) = {b} := by
      ext z; simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hyz, hzS⟩
        rcases mem_union.mp hzS with hzL0 | hzL1
        · simp only [L0, mem_insert, mem_singleton] at hzL0
          rcases hzL0 with rfl | rfl | rfl
          · exact ((hno_B_ac y hy).1 hyz).elim
          · rfl
          · exact ((hno_B_ac y hy).2 hyz).elim
        · rcases mem_union.mp hzL1 with hzAB | hzC
          · rcases mem_union.mp hzAB with hzA | hzB
            · exact (hno_AB_edge z hzA y hy hyz.symm).elim
            · exact (hno_BB_edge y hy z hzB hyz).elim
          · exact (hno_BC_edge y hy z hzC hyz).elim
      · rintro rfl; exact ⟨(hB_adj y hy).symm, mem_union_left _ hb0⟩
    have hL2_eq : H.neighborFinset y ∩ L2 = H.neighborFinset y \ (L0 ∪ L1) := by
      ext z; simp only [L2, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, H.mem_neighborFinset]
      exact ⟨fun ⟨hyz, hzS, _⟩ => ⟨hyz, hzS⟩, fun ⟨hyz, hzS⟩ => ⟨hyz, hzS, y, hBsub hy, hyz.symm⟩⟩
    rw [hL2_eq]
    have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset y) (L0 ∪ L1)
    rw [hsub, card_singleton, card_neighborFinset_eq_degree, h4 y] at hadd; omega
  have hle1_A : ∀ w ∈ L2, (H.neighborFinset w ∩ A).card ≤ 1 := by
    intro w hw; refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hwx, hxA⟩ := mem_inter.mp hx; obtain ⟨hwy, hyA⟩ := mem_inter.mp hy
    rcases hc4 x w y a ((H.mem_neighborFinset w x).mp hwx).symm
        ((H.mem_neighborFinset w y).mp hwy) (hA_adj y hyA).symm (hA_adj x hxA) with h | h
    · exact h
    · exact ((mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_union_left _ (h ▸ ha0))).elim
  have hle1_B : ∀ w ∈ L2, (H.neighborFinset w ∩ B).card ≤ 1 := by
    intro w hw; refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hwx, hxB⟩ := mem_inter.mp hx; obtain ⟨hwy, hyB⟩ := mem_inter.mp hy
    rcases hc4 x w y b ((H.mem_neighborFinset w x).mp hwx).symm
        ((H.mem_neighborFinset w y).mp hwy) (hB_adj y hyB).symm (hB_adj x hxB) with h | h
    · exact h
    · exact ((mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_union_left _ (h ▸ hb0))).elim
  have hle1_C : ∀ w ∈ L2, (H.neighborFinset w ∩ C).card ≤ 1 := by
    intro w hw; refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hwx, hxC⟩ := mem_inter.mp hx; obtain ⟨hwy, hyC⟩ := mem_inter.mp hy
    rcases hc4 x w y c ((H.mem_neighborFinset w x).mp hwx).symm
        ((H.mem_neighborFinset w y).mp hwy) (hC_adj y hyC).symm (hC_adj x hxC) with h | h
    · exact h
    · exact ((mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_union_left _ (h ▸ hc0))).elim
  have hL1_deg_split : ∀ w : W,
      (H.neighborFinset w ∩ L1).card =
        (H.neighborFinset w ∩ A).card + (H.neighborFinset w ∩ B).card + (H.neighborFinset w ∩ C).card := by
    intro w
    have h1 : H.neighborFinset w ∩ L1 =
        (H.neighborFinset w ∩ A) ∪ (H.neighborFinset w ∩ B) ∪ (H.neighborFinset w ∩ C) := by
      dsimp only [L1]; rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
    rw [h1, Finset.card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩).mono
      (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
        (Finset.inter_subset_right.trans Finset.subset_union_right)) Finset.inter_subset_right)]
    rw [Finset.card_union_of_disjoint (hAB.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hL2_degL1_bounds : ∀ w ∈ L2, 1 ≤ (H.neighborFinset w ∩ L1).card ∧ (H.neighborFinset w ∩ L1).card ≤ 3 := by
    intro w hw
    obtain ⟨_, u, huL1, hwu⟩ := mem_filter.mp hw
    have hge1 := Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨(H.mem_neighborFinset w u).mpr hwu, huL1⟩⟩
    have hle3 : (H.neighborFinset w ∩ L1).card ≤ 3 := by
      rw [hL1_deg_split w]; have := hle1_A w hw; have := hle1_B w hw; have := hle1_C w hw; omega
    exact ⟨hge1, hle3⟩
  let M : Finset W := L2.filter (fun w => 2 ≤ (H.neighborFinset w ∩ L1).card)
  let M3 : Finset W := L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 3)
  let M2 : Finset W := L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 2)
  let S1 : Finset W := L2 \ M
  have hM_sub : M ⊆ L2 := Finset.filter_subset _ _
  have hM_eq_M23 : M = M2 ∪ M3 := by
    ext w; simp only [M, M2, M3, mem_filter, mem_union]
    constructor
    · rintro ⟨hw, hge2⟩
      have hle3 := (hL2_degL1_bounds w hw).2
      rcases (by omega : (H.neighborFinset w ∩ L1).card = 2 ∨ (H.neighborFinset w ∩ L1).card = 3) with h2 | h3
      · exact Or.inl ⟨hw, h2⟩
      · exact Or.inr ⟨hw, h3⟩
    · rintro (⟨hw, h2⟩ | ⟨hw, h3⟩) <;> exact ⟨hw, by omega⟩
  have hM23_disj : Disjoint M2 M3 := by
    rw [Finset.disjoint_left]; intro w hw2 hw3
    have h2 := (mem_filter.mp hw2).2; have h3 := (mem_filter.mp hw3).2; omega
  have hM_card_eq : M.card = M2.card + M3.card := by
    rw [hM_eq_M23, Finset.card_union_of_disjoint hM23_disj]
  have hM_two : ∀ w ∈ M,
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)) ∨
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)) ∨
      ((∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)) := by
    intro w hw
    obtain ⟨hwL2, hge2⟩ := mem_filter.mp hw
    have hsp := hL1_deg_split w
    have hA1 := hle1_A w hwL2; have hB1 := hle1_B w hwL2; have hC1 := hle1_C w hwL2
    have hpos : ∀ X : Finset W, 1 ≤ (H.neighborFinset w ∩ X).card → ∃ x ∈ X, H.Adj w x := fun X hX => by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ X).card)
      exact ⟨x, (mem_inter.mp hx).2, (H.mem_neighborFinset w x).mp (mem_inter.mp hx).1⟩
    by_cases ha_p : 1 ≤ (H.neighborFinset w ∩ A).card
    · by_cases hb_p : 1 ≤ (H.neighborFinset w ∩ B).card
      · exact Or.inl ⟨hpos A ha_p, hpos B hb_p⟩
      · exact Or.inr (Or.inl ⟨hpos A ha_p, hpos C (by omega)⟩)
    · exact Or.inr (Or.inr ⟨hpos B (by omega), hpos C (by omega)⟩)
  have hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p := fun w hw => (mem_filter.mp hw).2
  obtain ⟨hcross, hdeg_L2_le2, hmrule_L2⟩ := deg_L2_le2_and_mrule H hc4 hno8 hab_ne hbc_ne hca_ne
    hab hbc hca ha0 hb0 hc0 h01 h012 h0123 hAB hAC hBC hA_card hB_card hC_card hAsub hBsub hCsub rfl
    hA_adj hB_adj hC_adj hL2_par hM_sub hM_two
  have h3port_iso : ∀ w0 ∈ M3, ∀ w1 ∈ M, w1 = w0 := by
    intro w0 hw0 w1 hw1; by_contra hne
    have hw0L2 : w0 ∈ L2 := (mem_filter.mp hw0).1
    have hw1L2 : w1 ∈ L2 := hM_sub hw1
    have hw0_deg3 := (mem_filter.mp hw0).2
    have hsp0 := hL1_deg_split w0
    have hA0 := hle1_A w0 hw0L2; have hB0 := hle1_B w0 hw0L2; have hC0 := hle1_C w0 hw0L2
    obtain ⟨pa, hpa_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ A).card)
    obtain ⟨pb, hpb_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ B).card)
    obtain ⟨pc, hpc_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ C).card)
    have hpaA := (mem_inter.mp hpa_in).2; have hpbB := (mem_inter.mp hpb_in).2; have hpcC := (mem_inter.mp hpc_in).2
    have hw0pa := (H.mem_neighborFinset w0 pa).mp (mem_inter.mp hpa_in).1
    have hw0pb := (H.mem_neighborFinset w0 pb).mp (mem_inter.mp hpb_in).1
    have hw0pc := (H.mem_neighborFinset w0 pc).mp (mem_inter.mp hpc_in).1
    rcases hM_two w1 hw1 with ⟨⟨qa, hqaA, hw1qa⟩, ⟨qb, hqbB, hw1qb⟩⟩ |
        ⟨⟨qa, hqaA, hw1qa⟩, ⟨qc, hqcC, hw1qc⟩⟩ | ⟨⟨qb, hqbB, hw1qb⟩, ⟨qc, hqcC, hw1qc⟩⟩
    · exact c8_three_port_kill hc4 hno8 h01 h012 ha0 hb0 hc0 hab_ne hbc_ne hca_ne hab hbc hca
        hAsub hBsub hCsub hAB hAC hBC hpaA hpbB hpcC hqaA hqbB (hA_adj pa hpaA) (hB_adj pb hpbB)
        (hC_adj pc hpcC) (hA_adj qa hqaA) (hB_adj qb hqbB) hw0L2 hw1L2 hne hw0pa hw0pb hw0pc hw1qa hw1qb
    · exact c8_three_port_kill hc4 hno8 h01 h012 ha0 hc0 hb0 hca_ne.symm hbc_ne.symm hab_ne.symm
        hca.symm hbc.symm hab.symm hAsub hCsub hBsub hAC hAB hBC.symm hpaA hpcC hpbB hqaA hqcC
        (hA_adj pa hpaA) (hC_adj pc hpcC) (hB_adj pb hpbB) (hA_adj qa hqaA) (hC_adj qc hqcC)
        hw0L2 hw1L2 hne hw0pa hw0pc hw0pb hw1qa hw1qc
    · exact c8_three_port_kill hc4 hno8 h01 h012 hb0 hc0 ha0 hbc_ne hca_ne hab_ne hbc hca hab
        hBsub hCsub hAsub hBC hAB.symm hAC.symm hpbB hpcC hpaA hqbB hqcC
        (hB_adj pb hpbB) (hC_adj pc hpcC) (hA_adj pa hpaA) (hB_adj qb hqbB) (hC_adj qc hqcC)
        hw0L2 hw1L2 hne hw0pb hw0pc hw0pa hw1qb hw1qc
  have hL2_card_formula : L2.card + 2 * M3.card + M2.card = ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card := by
    rw [double_count_adj H L1 L2]
    have hpart : L2 = S1 ∪ M2 ∪ M3 := by
      have h1 : S1 ∪ M = L2 := Finset.sdiff_union_of_subset hM_sub
      rw [← h1, hM_eq_M23, Finset.union_assoc]
    have hS1M2 : Disjoint S1 M2 :=
      Finset.sdiff_disjoint.mono_right (by rw [hM_eq_M23]; exact Finset.subset_union_left)
    have hS1M2_M3 : Disjoint (S1 ∪ M2) M3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint.mono_right
        (by rw [hM_eq_M23]; exact Finset.subset_union_right), hM23_disj⟩
    have hS1_deg1 : ∀ w ∈ S1, (H.neighborFinset w ∩ L1).card = 1 := by
      intro w hw
      obtain ⟨hwL2, hnotM⟩ := mem_sdiff.mp hw
      have hb := hL2_degL1_bounds w hwL2
      have hlt : ¬ (2 ≤ (H.neighborFinset w ∩ L1).card) := fun h => hnotM (mem_filter.mpr ⟨hwL2, h⟩)
      omega
    have hcard_split : L2.card = S1.card + M2.card + M3.card := by
      rw [hpart, Finset.card_union_of_disjoint hS1M2_M3, Finset.card_union_of_disjoint hS1M2]
    have hS1_sum : ∑ w ∈ S1, (H.neighborFinset w ∩ L1).card = S1.card := by
      rw [Finset.sum_congr rfl hS1_deg1, Finset.sum_const, smul_eq_mul, mul_one]
    have hM2_sum : ∑ w ∈ M2, (H.neighborFinset w ∩ L1).card = 2 * M2.card := by
      rw [Finset.sum_congr rfl (fun w hw => (mem_filter.mp hw).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have hM3_sum : ∑ w ∈ M3, (H.neighborFinset w ∩ L1).card = 3 * M3.card := by
      rw [Finset.sum_congr rfl (fun w hw => (mem_filter.mp hw).2), Finset.sum_const, smul_eq_mul, mul_comm]
    calc L2.card + 2 * M3.card + M2.card
        = S1.card + 2 * M2.card + 3 * M3.card := by omega
      _ = ∑ w ∈ S1, (H.neighborFinset w ∩ L1).card + ∑ w ∈ M2, (H.neighborFinset w ∩ L1).card +
          ∑ w ∈ M3, (H.neighborFinset w ∩ L1).card := by rw [hS1_sum, hM2_sum, hM3_sum]
      _ = ∑ w ∈ L2, (H.neighborFinset w ∩ L1).card := by
          conv_rhs => rw [hpart]
          rw [Finset.sum_union hS1M2_M3, Finset.sum_union hS1M2]
  let M_AB : Finset W := M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y))
  let M_AC : Finset W := M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z))
  let M_BC : Finset W := M2.filter (fun w => (∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z))
  let V_AB : Finset W := (A ∪ B).filter (fun u => ∃ w ∈ M_AB, H.Adj w u)
  let V_AC : Finset W := (A ∪ C).filter (fun u => ∃ w ∈ M_AC, H.Adj w u)
  let V_BC : Finset W := (B ∪ C).filter (fun u => ∃ w ∈ M_BC, H.Adj w u)
  have hM2_split : M2 = M_AB ∪ M_AC ∪ M_BC := by
    ext w; simp only [M_AB, M_AC, M_BC, mem_union, mem_filter]
    constructor
    · intro hw2
      rcases hM_two w (by rw [hM_eq_M23]; exact mem_union_left _ hw2) with h | h | h
      · exact Or.inl (Or.inl ⟨hw2, h⟩)
      · exact Or.inl (Or.inr ⟨hw2, h⟩)
      · exact Or.inr ⟨hw2, h⟩
    · rintro ((⟨hw2, _⟩ | ⟨hw2, _⟩) | ⟨hw2, _⟩) <;> exact hw2
  have hno_all3 : ∀ w ∈ M2, ¬ ((∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)) := by
    rintro w hw2 ⟨⟨x, hxA, hwx⟩, ⟨y, hyB, hwy⟩, ⟨z, hzC, hwz⟩⟩
    have hd2 := (mem_filter.mp hw2).2; have hsp := hL1_deg_split w
    have pA := Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨(H.mem_neighborFinset w x).mpr hwx, hxA⟩⟩
    have pB := Finset.card_pos.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset w y).mpr hwy, hyB⟩⟩
    have pC := Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hzC⟩⟩
    omega
  have hM2_disj_AB_AC : Disjoint M_AB M_AC := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hno_all3 w (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
  have hM2_disj_AB_BC : Disjoint M_AB M_BC := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hno_all3 w (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
  have hM2_disj_AC_BC : Disjoint M_AC M_BC := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hno_all3 w (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1, (mem_filter.mp h1).2.2⟩
  have hM2_card_sum : M2.card = M_AB.card + M_AC.card + M_BC.card := by
    conv_lhs => rw [hM2_split]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hM2_disj_AB_BC, hM2_disj_AC_BC⟩)]
    rw [Finset.card_union_of_disjoint hM2_disj_AB_AC]
  have hV_disj_AB_AC : Disjoint V_AB V_AC := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    obtain ⟨huAB, w1, hw1, hw1u⟩ := mem_filter.mp hu1; obtain ⟨huAC, w2, hw2, hw2u⟩ := mem_filter.mp hu2
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM2_disj_AB_AC) hw1 (h ▸ hw2)
    have huA : u ∈ A := by
      rcases mem_union.mp huAB with h | h
      · exact h
      · rcases mem_union.mp huAC with hA | hC
        · exact hA
        · exact ((Finset.disjoint_left.mp hBC) h hC).elim
    obtain ⟨hw1M2, _, ⟨y, hyB, hw1y⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, _, ⟨z, hzC, hw2z⟩⟩ := mem_filter.mp hw2
    exact c8_no_pivot hno8 h01 h012 hb0 ha0 hc0 hab_ne.symm hca_ne.symm hbc_ne.symm hab.symm hca.symm
      hBsub hAsub hCsub hAB.symm hBC hAC hyB huA hzC (hB_adj y hyB) (hC_adj z hzC)
      (mem_filter.mp hw1M2).1 (mem_filter.mp hw2M2).1 hw12 hw1y hw1u hw2u hw2z
  have hV_disj_AB_BC : Disjoint V_AB V_BC := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    obtain ⟨huAB, w1, hw1, hw1u⟩ := mem_filter.mp hu1; obtain ⟨huBC, w2, hw2, hw2u⟩ := mem_filter.mp hu2
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM2_disj_AB_BC) hw1 (h ▸ hw2)
    have huB : u ∈ B := by
      rcases mem_union.mp huAB with hA | hB
      · rcases mem_union.mp huBC with hB | hC
        · exact hB
        · exact ((Finset.disjoint_left.mp hAC) hA hC).elim
      · exact hB
    obtain ⟨hw1M2, ⟨x, hxA, hw1x⟩, _⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, _, ⟨z, hzC, hw2z⟩⟩ := mem_filter.mp hw2
    exact c8_no_pivot hno8 h01 h012 ha0 hb0 hc0 hab_ne hbc_ne hca_ne hab hbc
      hAsub hBsub hCsub hAB hAC hBC hxA huB hzC (hA_adj x hxA) (hC_adj z hzC)
      (mem_filter.mp hw1M2).1 (mem_filter.mp hw2M2).1 hw12 hw1x hw1u hw2u hw2z
  have hV_disj_AC_BC : Disjoint V_AC V_BC := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    obtain ⟨huAC, w1, hw1, hw1u⟩ := mem_filter.mp hu1; obtain ⟨huBC, w2, hw2, hw2u⟩ := mem_filter.mp hu2
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM2_disj_AC_BC) hw1 (h ▸ hw2)
    have huC : u ∈ C := by
      rcases mem_union.mp huAC with hA | hC
      · rcases mem_union.mp huBC with hB | hC
        · exact ((Finset.disjoint_left.mp hAB) hA hB).elim
        · exact hC
      · exact hC
    obtain ⟨hw1M2, ⟨x, hxA, hw1x⟩, _⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, ⟨y, hyB, hw2y⟩, _⟩ := mem_filter.mp hw2
    exact c8_no_pivot hno8 h01 h012 ha0 hc0 hb0 hca_ne.symm hbc_ne.symm hab_ne.symm hca.symm hbc.symm
      hAsub hCsub hBsub hAC hAB hBC.symm hxA huC hyB (hA_adj x hxA) (hB_adj y hyB)
      (mem_filter.mp hw1M2).1 (mem_filter.mp hw2M2).1 hw12 hw1x hw1u hw2u hw2y
  have hV_sum_le6 : V_AB.card + V_AC.card + V_BC.card ≤ 6 := by
    have hsub : V_AB ∪ V_AC ∪ V_BC ⊆ L1 := Finset.union_subset (Finset.union_subset
      ((Finset.filter_subset _ _).trans (Finset.union_subset hAsub hBsub))
      ((Finset.filter_subset _ _).trans (Finset.union_subset hAsub hCsub)))
      ((Finset.filter_subset _ _).trans (Finset.union_subset hBsub hCsub))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hV_disj_AB_BC, hV_disj_AC_BC⟩)] at hc
    rw [Finset.card_union_of_disjoint hV_disj_AB_AC, hL1_card] at hc; exact hc
  have hM2_sub : M2 ⊆ L2 := Finset.filter_subset _ _
  have hAB_b := bip_twoport_bound H hc4 hno8 h01 h012 hM2_sub a b A B ha0 hb0 hab_ne hAsub hBsub hAB hA_card hB_card hA_adj hB_adj
  have hAC_b := bip_twoport_bound H hc4 hno8 h01 h012 hM2_sub a c A C ha0 hc0 hca_ne.symm hAsub hCsub hAC hA_card hC_card hA_adj hC_adj
  have hBC_b := bip_twoport_bound H hc4 hno8 h01 h012 hM2_sub b c B C hb0 hc0 hbc_ne hBsub hCsub hBC hB_card hC_card hB_adj hC_adj
  have hc1C : c1 ∈ C := by rw [hC_eq]; simp
  have hc2C : c2 ∈ C := by rw [hC_eq]; simp
  by_cases hc12 : H.Adj c1 c2
  · have hdeg_C_L2 : ∀ z ∈ C, (H.neighborFinset z ∩ L2).card = 2 := by
      intro z hz
      have hsub : ∀ z1 z2, z1 ∈ C → z2 ∈ C → z1 ≠ z2 → H.Adj z1 z2 →
          H.neighborFinset z1 ∩ (L0 ∪ L1) = {c, z2} := by
        intro z1 z2 hz1 hz2 hne_z hzz
        ext w; simp only [mem_inter, H.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hz1w, hwS⟩
          rcases mem_union.mp hwS with hwL0 | hwL1
          · simp only [L0, mem_insert, mem_singleton] at hwL0
            rcases hwL0 with rfl | rfl | rfl
            · exact ((hno_C_ab z1 hz1).1 hz1w).elim
            · exact ((hno_C_ab z1 hz1).2 hz1w).elim
            · exact Or.inl rfl
          · rcases mem_union.mp hwL1 with hwAB | hwC
            · rcases mem_union.mp hwAB with hwA | hwB
              · exact (hno_AC_edge w hwA z1 hz1 hz1w.symm).elim
              · exact (hno_BC_edge w hwB z1 hz1 hz1w.symm).elim
            · rw [hC_eq] at hwC hz1 hz2; simp only [mem_insert, mem_singleton] at hwC hz1 hz2
              rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> rcases hwC with rfl | rfl
              · exact (hne_z rfl).elim
              · exact (hne_z rfl).elim
              · exact (H.loopless.irrefl _ hz1w).elim
              · exact Or.inr rfl
              · exact Or.inr rfl
              · exact (H.loopless.irrefl _ hz1w).elim
              · exact (hne_z rfl).elim
              · exact (hne_z rfl).elim
        · rintro (rfl | rfl)
          · exact ⟨(hC_adj z1 hz1).symm, mem_union_left _ hc0⟩
          · exact ⟨hzz, mem_union_right _ (hCsub hz2)⟩
      have hL2_eq : H.neighborFinset z ∩ L2 = H.neighborFinset z \ (L0 ∪ L1) := by
        ext w; simp only [L2, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, H.mem_neighborFinset]
        exact ⟨fun ⟨hzw, hwS, _⟩ => ⟨hzw, hwS⟩, fun ⟨hzw, hwS⟩ => ⟨hzw, hwS, z, hCsub hz, hzw.symm⟩⟩
      rw [hL2_eq]
      have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset z) (L0 ∪ L1)
      rw [card_neighborFinset_eq_degree, h4 z] at hadd
      rw [hC_eq] at hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with hz | hz
      · have hne2 : c ≠ c2 := fun h => (Finset.disjoint_left.mp h01) hc0 (h ▸ hCsub hc2C)
        rw [hz] at hadd ⊢
        rw [hsub c1 c2 hc1C hc2C hc12_ne hc12, card_pair hne2] at hadd; omega
      · have hne1 : c ≠ c1 := fun h => (Finset.disjoint_left.mp h01) hc0 (h ▸ hCsub hc1C)
        rw [hz] at hadd ⊢
        rw [hsub c2 c1 hc2C hc1C hc12_ne.symm hc12.symm, card_pair hne1] at hadd; omega
    exact leaf_case_thirty_three H hc4 hno8 hab_ne hbc_ne hca_ne hab hbc hca ha0 hb0 hc0
      h01 h012 h0123 hS0123_card hAB hAC hBC hA_card hB_card hC_card hAsub hBsub hCsub rfl
      hc12_ne hC_eq hc12 hA_adj hB_adj hC_adj hdeg_A_L2 hdeg_B_L2 hdeg_C_L2 hL2_par hL2_nbrs_split
      hL1_deg_split hle1_A hle1_B hle1_C hL2_degL1_bounds rfl rfl rfl hM_eq_M23 hM_card_eq
      hL2_card_formula hM_two h3port_iso rfl rfl rfl rfl rfl rfl hM2_card_sum hM2_disj_AC_BC
      hV_disj_AB_AC hV_disj_AB_BC hAB_b hAC_b hBC_b hcross hdeg_L2_le2 hmrule_L2
  · have hdeg_C_L2 : ∀ z ∈ C, (H.neighborFinset z ∩ L2).card = 3 := by
      intro z hz
      have hno_CC : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y := by
        intro x hx y hy hxy
        rw [hC_eq] at hx hy; simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact H.loopless.irrefl _ hxy
        · exact hc12 hxy
        · exact hc12 hxy.symm
        · exact H.loopless.irrefl _ hxy
      have hsub : H.neighborFinset z ∩ (L0 ∪ L1) = {c} := by
        ext w; simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨hzw, hwS⟩
          rcases mem_union.mp hwS with hwL0 | hwL1
          · simp only [L0, mem_insert, mem_singleton] at hwL0
            rcases hwL0 with rfl | rfl | rfl
            · exact ((hno_C_ab z hz).1 hzw).elim
            · exact ((hno_C_ab z hz).2 hzw).elim
            · rfl
          · rcases mem_union.mp hwL1 with hwAB | hwC
            · rcases mem_union.mp hwAB with hwA | hwB
              · exact (hno_AC_edge w hwA z hz hzw.symm).elim
              · exact (hno_BC_edge w hwB z hz hzw.symm).elim
            · exact (hno_CC z hz w hwC hzw).elim
        · rintro rfl; exact ⟨(hC_adj z hz).symm, mem_union_left _ hc0⟩
      have hL2_eq : H.neighborFinset z ∩ L2 = H.neighborFinset z \ (L0 ∪ L1) := by
        ext w; simp only [L2, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, H.mem_neighborFinset]
        exact ⟨fun ⟨hzw, hwS, _⟩ => ⟨hzw, hwS⟩, fun ⟨hzw, hwS⟩ => ⟨hzw, hwS, z, hCsub hz, hzw.symm⟩⟩
      rw [hL2_eq]
      have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset z) (L0 ∪ L1)
      rw [hsub, card_singleton, card_neighborFinset_eq_degree, h4 z] at hadd; omega
    exact iso_case_thirty_three H hc4 hno8 hab_ne hbc_ne hca_ne hab hbc hca ha0 hb0 hc0
      h01 h012 hS0123_card hAB hAC hBC hA_card hB_card hC_card hAsub hBsub hCsub rfl
      hA_adj hB_adj hC_adj hdeg_A_L2 hdeg_B_L2 hdeg_C_L2 hL2_par hL2_nbrs_split hL2_degL1_bounds
      rfl rfl rfl rfl hM_eq_M23 hM_card_eq hL2_card_formula h3port_iso rfl rfl rfl hM2_card_sum
      hV_sum_le6 hAB_b hAC_b hBC_b hdeg_L2_le2 hmrule_L2
end W2QuarticC5TriOrder

namespace W2C5TriGlue
open SimpleGraph Finset
theorem isolated_tri_vert_of_degT2
    {W : Type*} [Fintype W] [DecidableEq W]
    (H T : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hT : ∀ u v : W, T.Adj u v ↔ H.Adj u v ∧ ∃ w : W, H.Adj u w ∧ H.Adj w v)
    {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (hdeg : T.degree a = 2) :
    ∀ u v : W, H.Adj a u → H.Adj a v → H.Adj u v → ({u, v} : Finset W) = {b, c} := by
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  have hpair_eq : T.neighborFinset a = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [T.mem_neighborFinset, hT]
      rcases hx with rfl | rfl
      · exact ⟨hab, c, hca.symm, hbc.symm⟩
      · exact ⟨hca.symm, b, hab, hbc⟩
    · rw [card_neighborFinset_eq_degree, hdeg, card_pair hbc_ne]
  intro u v hau hav huv
  have hu : u ∈ ({b, c} : Finset W) := by
    rw [← hpair_eq, T.mem_neighborFinset, hT]; exact ⟨hau, v, hav, huv.symm⟩
  have hv : v ∈ ({b, c} : Finset W) := by
    rw [← hpair_eq, T.mem_neighborFinset, hT]; exact ⟨hav, u, hau, huv⟩
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [card_pair hbc_ne, card_pair (H.ne_of_adj huv)]
theorem no_bowtie_of_degT_le2
    {W : Type*} [Fintype W] [DecidableEq W]
    (H T : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hT : ∀ u v : W, T.Adj u v ↔ H.Adj u v ∧ ∃ w : W, H.Adj u w ∧ H.Adj w v)
    (hdeg : ∀ v : W, T.degree v = 0 ∨ T.degree v = 2) :
    ∀ v a b c d : W,
      H.Adj v a → H.Adj v b → H.Adj a b →
      H.Adj v c → H.Adj v d → H.Adj c d →
      (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  intro v a b c d hva hvb hab hvc hvd hcd
  have hTva : T.Adj v a := (hT v a).mpr ⟨hva, b, hvb, hab.symm⟩
  have hdeg2 : T.degree v = 2 := by
    rcases hdeg v with h0 | h2
    · exfalso
      have hpos : 0 < T.degree v := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨a, (T.mem_neighborFinset v a).mpr hTva⟩
      omega
    · exact h2
  have hpair := isolated_tri_vert_of_degT2 H T hT hva hab hvb.symm hdeg2 c d hvc hvd hcd
  have hc_in : c ∈ ({a, b} : Finset W) := by rw [← hpair]; simp
  have hd_in : d ∈ ({a, b} : Finset W) := by rw [← hpair]; simp
  have hcd_ne : c ≠ d := H.ne_of_adj hcd
  simp only [mem_insert, mem_singleton] at hc_in hd_in
  rcases hc_in with rfl | rfl <;> rcases hd_in with rfl | rfl
  · exact (hcd_ne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hcd_ne rfl).elim
end W2C5TriGlue

namespace W2R4H1Helpers
open SimpleGraph Finset
theorem ecc_ge3_of_deg4_card18 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4) (h18 : 18 ≤ Fintype.card W) :
    ∀ u : W, ∃ v : W, ∀ p : H.Walk u v, 3 ≤ p.length := by
  classical
  intro u
  let B1 : Finset W := H.neighborFinset u
  let B2 : Finset W := B1.biUnion (fun a => (H.neighborFinset a).erase u)
  let B : Finset W := insert u (B1 ∪ B2)
  have hB1 : B1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 u]
  have hB2 : B2.card ≤ 12 := by
    calc B2.card ≤ ∑ a ∈ B1, ((H.neighborFinset a).erase u).card := card_biUnion_le
      _ = ∑ _a ∈ B1, 3 := by
        refine sum_congr rfl fun a ha => ?_
        have hau : H.Adj a u := ((H.mem_neighborFinset u a).mp ha).symm
        rw [card_erase_of_mem ((H.mem_neighborFinset a u).mpr hau),
          card_neighborFinset_eq_degree, h4 a]
      _ = 12 := by rw [sum_const, smul_eq_mul, hB1]
  have hB : B.card ≤ 17 := by
    calc B.card ≤ (B1 ∪ B2).card + 1 := card_insert_le _ _
      _ ≤ B1.card + B2.card + 1 := by have := card_union_le B1 B2; omega
      _ ≤ 17 := by omega
  have hlt : B.card < (univ : Finset W).card := by rw [card_univ]; omega
  obtain ⟨v, _, hvB⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨v, fun p => ?_⟩
  by_contra hlt3
  cases p with
  | nil => exact hvB (mem_insert_self u _)
  | cons e1 p1 =>
    cases p1 with
    | nil =>
      exact hvB (mem_insert_of_mem (mem_union_left B2 ((H.mem_neighborFinset u _).mpr e1)))
    | cons e2 p2 =>
      cases p2 with
      | nil =>
        rename_i a
        by_cases hvu : v = u
        · exact hvB (hvu ▸ mem_insert_self u _)
        · exact hvB (mem_insert_of_mem (mem_union_right B1 (mem_biUnion.mpr
            ⟨a, (H.mem_neighborFinset u a).mpr e1,
              mem_erase.mpr ⟨hvu, (H.mem_neighborFinset a v).mpr e2⟩⟩)))
      | cons e3 p3 =>
        simp only [Walk.length_cons] at hlt3
        omega
private lemma double_count_inter {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (A B : Finset W) :
    ∑ a ∈ A, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, (H.neighborFinset b ∩ A).card := by
  simp_rw [card_eq_sum_ones]
  trans ∑ a ∈ A, ∑ b ∈ B, if H.Adj a b then 1 else 0
  · refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext b
    simp only [mem_inter, mem_filter, H.mem_neighborFinset]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  · rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [mem_inter, mem_filter, H.mem_neighborFinset]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
private lemma cycle8_of_eight {W : Type*} {H : SimpleGraph W}
    {v0 v1 v2 v3 v4 v5 v6 v7 : W}
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List W).Nodup)
    (e01 : H.Adj v0 v1) (e12 : H.Adj v1 v2) (e23 : H.Adj v2 v3) (e34 : H.Adj v3 v4)
    (e45 : H.Adj v4 v5) (e56 : H.Adj v5 v6) (e67 : H.Adj v6 v7) (e70 : H.Adj v7 v0) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨v0, .cons e01 (.cons e12 (.cons e23 (.cons e34 (.cons e45 (.cons e56
    (.cons e67 (.cons e70 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨Walk.IsPath.mk' ?_, by simp⟩
  change [v1, v2, v3, v4, v5, v6, v7, v0].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false] at hnd ⊢
  obtain ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
    ⟨h12, h13, h14, h15, h16, h17⟩,
    ⟨h23, h24, h25, h26, h27⟩,
    ⟨h34, h35, h36, h37⟩,
    ⟨h45, h46, h47⟩,
    ⟨h56, h57⟩,
    h67⟩ := hnd
  refine ⟨⟨h12, h13, h14, h15, h16, h17, Ne.symm h01⟩,
    ⟨h23, h24, h25, h26, h27, Ne.symm h02⟩,
    ⟨h34, h35, h36, h37, Ne.symm h03⟩,
    ⟨h45, h46, h47, Ne.symm h04⟩,
    ⟨h56, h57, Ne.symm h05⟩,
    ⟨h67, Ne.symm h06⟩, Ne.symm h07⟩
private lemma cycle5_of_five {W : Type*} {H : SimpleGraph W}
    {v0 v1 v2 v3 v4 : W}
    (hnd : ([v0, v1, v2, v3, v4] : List W).Nodup)
    (e01 : H.Adj v0 v1) (e12 : H.Adj v1 v2) (e23 : H.Adj v2 v3)
    (e34 : H.Adj v3 v4) (e40 : H.Adj v4 v0) :
    ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5 := by
  refine ⟨v0, .cons e01 (.cons e12 (.cons e23 (.cons e34 (.cons e40 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨Walk.IsPath.mk' ?_, by simp⟩
  change [v1, v2, v3, v4, v0].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false] at hnd ⊢
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd
  exact ⟨⟨h12, h13, h14, Ne.symm h01⟩, ⟨h23, h24, Ne.symm h02⟩, ⟨h34, Ne.symm h03⟩, Ne.symm h04⟩
private lemma p4_free_bipartite_deg_sum_le26 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (L2u L2v : Finset W)
    (hd : Disjoint L2u L2v) (hcard : (L2u ∪ L2v).card = 18)
    (hind_u : ∀ z1 ∈ L2u, ∀ z2 ∈ L2u, ¬ H.Adj z1 z2)
    (hind_v : ∀ w1 ∈ L2v, ∀ w2 ∈ L2v, ¬ H.Adj w1 w2)
    (hdeg3 : ∀ a ∈ L2u ∪ L2v, (H.neighborFinset a ∩ (L2u ∪ L2v)).card ≤ 3)
    (hno_P4 : ∀ a ∈ L2u ∪ L2v, ∀ b ∈ L2u ∪ L2v, H.Adj a b →
      ¬ (2 ≤ (H.neighborFinset a ∩ (L2u ∪ L2v)).card ∧
         2 ≤ (H.neighborFinset b ∩ (L2u ∪ L2v)).card)) :
    ∑ a ∈ L2u ∪ L2v, (H.neighborFinset a ∩ (L2u ∪ L2v)).card ≤ 26 := by
  let L2 := L2u ∪ L2v
  let dB : W → ℕ := fun a => (H.neighborFinset a ∩ L2).card
  let D1 : Finset W := L2.filter (fun a => dB a = 1)
  let D2 : Finset W := L2.filter (fun a => 2 ≤ dB a)
  have hD12_disj : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hD12_le : D1.card + D2.card ≤ 18 := by
    rw [← card_union_of_disjoint hD12_disj, ← hcard]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hsum_L2 : ∑ a ∈ L2, dB a = D1.card + ∑ a ∈ D2, dB a := by
    have hsplit : ∑ a ∈ L2, dB a = ∑ a ∈ D1 ∪ D2, dB a := by
      refine (sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) ?_).symm
      intro a ha hnot
      by_contra hne0
      have h12 : dB a = 1 ∨ 2 ≤ dB a := by omega
      rcases h12 with h1 | h2
      · exact hnot (mem_union_left D2 (mem_filter.mpr ⟨ha, h1⟩))
      · exact hnot (mem_union_right D1 (mem_filter.mpr ⟨ha, h2⟩))
    rw [hsplit, sum_union hD12_disj]
    congr 1
    rw [sum_congr rfl (fun a ha => (mem_filter.mp ha).2), sum_const, smul_eq_mul, mul_one]
  have hD2_le_D1 : ∑ a ∈ D2, dB a ≤ D1.card := by
    have hsub : ∀ a ∈ D2, H.neighborFinset a ∩ L2 ⊆ H.neighborFinset a ∩ D1 := by
      intro a ha b hb
      have haL2 : a ∈ L2 := (mem_filter.mp ha).1
      have hda2 : 2 ≤ dB a := (mem_filter.mp ha).2
      have hab : H.Adj a b := (H.mem_neighborFinset a b).mp (mem_inter.mp hb).1
      have hbL2 : b ∈ L2 := (mem_inter.mp hb).2
      have hdb_pos : 1 ≤ dB b := card_pos.mpr
        ⟨a, mem_inter.mpr ⟨(H.mem_neighborFinset b a).mpr hab.symm, haL2⟩⟩
      have hdb_lt2 : ¬ 2 ≤ dB b := fun h2 => hno_P4 a haL2 b hbL2 hab ⟨hda2, h2⟩
      exact mem_inter.mpr ⟨(H.mem_neighborFinset a b).mpr hab, mem_filter.mpr ⟨hbL2, by omega⟩⟩
    have hstep1 : ∑ a ∈ D2, dB a ≤ ∑ a ∈ D2, (H.neighborFinset a ∩ D1).card :=
      sum_le_sum fun a ha => card_le_card (hsub a ha)
    have hdc := double_count_inter H D2 D1
    have hstep2 : ∑ b ∈ D1, (H.neighborFinset b ∩ D2).card ≤ D1.card := by
      calc ∑ b ∈ D1, (H.neighborFinset b ∩ D2).card
          ≤ ∑ b ∈ D1, dB b := sum_le_sum fun b _ => card_le_card
            (inter_subset_inter_left (filter_subset _ _))
        _ = D1.card := by
          rw [sum_congr rfl (fun b hb => (mem_filter.mp hb).2), sum_const, smul_eq_mul, mul_one]
    calc ∑ a ∈ D2, dB a
        ≤ ∑ a ∈ D2, (H.neighborFinset a ∩ D1).card := hstep1
      _ = ∑ b ∈ D1, (H.neighborFinset b ∩ D2).card := hdc
      _ ≤ D1.card := hstep2
  have hD2_le_3 : ∑ a ∈ D2, dB a ≤ 3 * D2.card := by
    calc ∑ a ∈ D2, dB a ≤ ∑ _a ∈ D2, 3 := sum_le_sum fun a ha => hdeg3 a (mem_filter.mp ha).1
      _ = 3 * D2.card := by rw [sum_const, smul_eq_mul]; ring
  have hS_even : Even (∑ a ∈ L2, dB a) := by
    rw [sum_union hd]
    have h2u_eq : ∑ a ∈ L2u, dB a = ∑ a ∈ L2u, (H.neighborFinset a ∩ L2v).card := by
      refine sum_congr rfl fun a ha => congrArg card ?_
      ext b; simp only [L2, mem_inter, mem_union, H.mem_neighborFinset]
      constructor
      · rintro ⟨hab, hbu | hbv⟩
        · exact (hind_u a ha b hbu hab).elim
        · exact ⟨hab, hbv⟩
      · rintro ⟨hab, hbv⟩; exact ⟨hab, Or.inr hbv⟩
    have h2v_eq : ∑ b ∈ L2v, dB b = ∑ b ∈ L2v, (H.neighborFinset b ∩ L2u).card := by
      refine sum_congr rfl fun b hb => congrArg card ?_
      ext a; simp only [L2, mem_inter, mem_union, H.mem_neighborFinset]
      constructor
      · rintro ⟨hba, hau | hav⟩
        · exact ⟨hba, hau⟩
        · exact (hind_v b hb a hav hba).elim
      · rintro ⟨hba, hau⟩; exact ⟨hba, Or.inl hau⟩
    rw [h2u_eq, h2v_eq, double_count_inter H L2u L2v]
    exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hS_even
  change ∑ a ∈ L2, dB a ≤ 26
  omega
theorem thirty_three_of_girth6_no_c8 {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno5 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5)
    (hno8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) :
    33 ≤ Fintype.card W := by
  classical
  obtain ⟨u⟩ := ‹Nonempty W›
  have hnu_pos : 0 < (H.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree, h4 u]; decide
  obtain ⟨v, hv_nb⟩ := card_pos.mp hnu_pos
  have huv : H.Adj u v := (H.mem_neighborFinset u v).mp hv_nb
  have huv_ne : u ≠ v := huv.ne
  let L0 : Finset W := {u, v}
  let L1u : Finset W := (H.neighborFinset u).erase v
  let L1v : Finset W := (H.neighborFinset v).erase u
  let L2u : Finset W := L1u.biUnion (fun x => (H.neighborFinset x).erase u)
  let L2v : Finset W := L1v.biUnion (fun y => (H.neighborFinset y).erase v)
  have hL0 : L0.card = 2 := card_pair huv_ne
  have hL1u : L1u.card = 3 := by
    rw [card_erase_of_mem ((H.mem_neighborFinset u v).mpr huv),
      card_neighborFinset_eq_degree, h4 u]
  have hL1v : L1v.card = 3 := by
    rw [card_erase_of_mem ((H.mem_neighborFinset v u).mpr huv.symm),
      card_neighborFinset_eq_degree, h4 v]
  have hL1u_prop : ∀ x ∈ L1u, H.Adj u x ∧ x ≠ u ∧ x ≠ v := by
    intro x hx
    rw [mem_erase, H.mem_neighborFinset] at hx
    exact ⟨hx.2, hx.2.ne.symm, hx.1⟩
  have hL1v_prop : ∀ y ∈ L1v, H.Adj v y ∧ y ≠ v ∧ y ≠ u := by
    intro y hy
    rw [mem_erase, H.mem_neighborFinset] at hy
    exact ⟨hy.2, hy.2.ne.symm, hy.1⟩
  have hL2u_mem : ∀ z, z ∈ L2u ↔ ∃ x ∈ L1u, z ≠ u ∧ H.Adj x z := by
    intro z; simp only [L2u, mem_biUnion, mem_erase, H.mem_neighborFinset]
  have hL2v_mem : ∀ w, w ∈ L2v ↔ ∃ y ∈ L1v, w ≠ v ∧ H.Adj y w := by
    intro w; simp only [L2v, mem_biUnion, mem_erase, H.mem_neighborFinset]
  have hL2u_card : L2u.card = 9 := by
    rw [card_biUnion]
    · have hterm : ∀ x ∈ L1u, ((H.neighborFinset x).erase u).card = 3 := by
        intro x hx
        have hux := (hL1u_prop x hx).1
        rw [card_erase_of_mem ((H.mem_neighborFinset x u).mpr hux.symm),
          card_neighborFinset_eq_degree, h4 x]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hL1u]
    · intro x1 hx1 x2 hx2 hne
      change Disjoint ((H.neighborFinset x1).erase u) ((H.neighborFinset x2).erase u)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [mem_erase, H.mem_neighborFinset] at hz1 hz2
      rcases hc4 u x1 z x2 (hL1u_prop x1 hx1).1 hz1.2 hz2.2.symm (hL1u_prop x2 hx2).1.symm with h | h
      · exact hz1.1 h.symm
      · exact hne h
  have hL2v_card : L2v.card = 9 := by
    rw [card_biUnion]
    · have hterm : ∀ y ∈ L1v, ((H.neighborFinset y).erase v).card = 3 := by
        intro y hy
        have hvy := (hL1v_prop y hy).1
        rw [card_erase_of_mem ((H.mem_neighborFinset y v).mpr hvy.symm),
          card_neighborFinset_eq_degree, h4 y]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hL1v]
    · intro y1 hy1 y2 hy2 hne
      change Disjoint ((H.neighborFinset y1).erase v) ((H.neighborFinset y2).erase v)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [mem_erase, H.mem_neighborFinset] at hw1 hw2
      rcases hc4 v y1 w y2 (hL1v_prop y1 hy1).1 hw1.2 hw2.2.symm (hL1v_prop y2 hy2).1.symm with h | h
      · exact hw1.1 h.symm
      · exact hne h
  have hd_0_1u : Disjoint L0 L1u := by
    rw [Finset.disjoint_left]; intro a ha0 ha1
    rcases mem_insert.mp ha0 with ha_u | hmem
    · exact (hL1u_prop a ha1).2.1 ha_u
    · exact (hL1u_prop a ha1).2.2 (mem_singleton.mp hmem)
  have hd_0_1v : Disjoint L0 L1v := by
    rw [Finset.disjoint_left]; intro a ha0 ha1
    rcases mem_insert.mp ha0 with ha_u | hmem
    · exact (hL1v_prop a ha1).2.2 ha_u
    · exact (hL1v_prop a ha1).2.1 (mem_singleton.mp hmem)
  have hd_1u_1v : Disjoint L1u L1v := by
    rw [Finset.disjoint_left]; intro a hau hav
    exact htri u v a huv (hL1v_prop a hav).1 (hL1u_prop a hau).1.symm
  have hd_0_2u : Disjoint L0 L2u := by
    rw [Finset.disjoint_left]; intro a ha0 ha2
    obtain ⟨x, hx, hne_u, hxa⟩ := (hL2u_mem a).mp ha2
    rcases mem_insert.mp ha0 with ha_u | hmem
    · exact hne_u ha_u
    · have ha_v : a = v := mem_singleton.mp hmem
      rw [ha_v] at hxa
      exact htri u x v (hL1u_prop x hx).1 hxa huv.symm
  have hd_1u_2u : Disjoint L1u L2u := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨x, hx, _, hxa⟩ := (hL2u_mem a).mp ha2
    exact htri u x a (hL1u_prop x hx).1 hxa (hL1u_prop a ha1).1.symm
  have hd_1v_2u : Disjoint L1v L2u := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨x, hx, _, hxa⟩ := (hL2u_mem a).mp ha2
    rcases hc4 u x a v (hL1u_prop x hx).1 hxa (hL1v_prop a ha1).1.symm huv.symm with h | h
    · exact (hL1v_prop a ha1).2.2 h.symm
    · exact (hL1u_prop x hx).2.2 h
  have hd_0_2v : Disjoint L0 L2v := by
    rw [Finset.disjoint_left]; intro a ha0 ha2
    obtain ⟨y, hy, hne_v, hya⟩ := (hL2v_mem a).mp ha2
    rcases mem_insert.mp ha0 with ha_u | hmem
    · rw [ha_u] at hya
      exact htri v y u (hL1v_prop y hy).1 hya huv
    · exact hne_v (mem_singleton.mp hmem)
  have hd_1u_2v : Disjoint L1u L2v := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨y, hy, _, hya⟩ := (hL2v_mem a).mp ha2
    rcases hc4 v y a u (hL1v_prop y hy).1 hya (hL1u_prop a ha1).1.symm huv with h | h
    · exact (hL1u_prop a ha1).2.2 h.symm
    · exact (hL1v_prop y hy).2.2 h
  have hd_1v_2v : Disjoint L1v L2v := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨y, hy, _, hya⟩ := (hL2v_mem a).mp ha2
    exact htri v y a (hL1v_prop y hy).1 hya (hL1v_prop a ha1).1.symm
  have hd_2u_2v : Disjoint L2u L2v := by
    rw [Finset.disjoint_left]; intro a hau hav
    obtain ⟨x, hx, _, hxa⟩ := (hL2u_mem a).mp hau
    obtain ⟨y, hy, _, hya⟩ := (hL2v_mem a).mp hav
    have hnd : ([u, x, a, y, v] : List W).Nodup := by
      have hux : u ≠ x := (hL1u_prop x hx).2.1.symm
      have hua : u ≠ a := fun h => Finset.disjoint_left.mp hd_0_2u (mem_insert_self u _) (h ▸ hau)
      have huy : u ≠ y := (hL1v_prop y hy).2.2.symm
      have hxa_ne : x ≠ a := hxa.ne
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd_1u_1v hx (h ▸ hy)
      have hxv : x ≠ v := (hL1u_prop x hx).2.2
      have hay : a ≠ y := hya.ne.symm
      have hav_ne : a ≠ v := fun h => Finset.disjoint_left.mp hd_0_2u
        (mem_insert_of_mem (mem_singleton_self v)) (h ▸ hau)
      have hyv : y ≠ v := (hL1v_prop y hy).2.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨hux, hua, huy, huv_ne⟩, ⟨hxa_ne, hxy, hxv⟩, ⟨hay, hav_ne⟩, hyv⟩
    exact hno5 (cycle5_of_five hnd (hL1u_prop x hx).1 hxa hya.symm (hL1v_prop y hy).1.symm huv.symm)
  have hind_2u : ∀ z1 ∈ L2u, ∀ z2 ∈ L2u, ¬ H.Adj z1 z2 := by
    intro z1 hz1 z2 hz2 hadj
    obtain ⟨x1, hx1, _, h1⟩ := (hL2u_mem z1).mp hz1
    obtain ⟨x2, hx2, _, h2⟩ := (hL2u_mem z2).mp hz2
    by_cases hxeq : x1 = x2
    · subst hxeq; exact htri x1 z1 z2 h1 hadj h2.symm
    · have hnd : ([u, x1, z1, z2, x2] : List W).Nodup := by
        have h1a : u ≠ x1 := (hL1u_prop x1 hx1).2.1.symm
        have h1b : u ≠ z1 := fun h => Finset.disjoint_left.mp hd_0_2u (mem_insert_self u _) (h ▸ hz1)
        have h1c : u ≠ z2 := fun h => Finset.disjoint_left.mp hd_0_2u (mem_insert_self u _) (h ▸ hz2)
        have h1d : u ≠ x2 := (hL1u_prop x2 hx2).2.1.symm
        have h2a : x1 ≠ z1 := h1.ne
        have h2b : x1 ≠ z2 := fun h => Finset.disjoint_left.mp hd_1u_2u hx1 (h ▸ hz2)
        have h3a : z1 ≠ z2 := hadj.ne
        have h3b : z1 ≠ x2 := fun h => Finset.disjoint_left.mp hd_1u_2u hx2 (h ▸ hz1)
        have h4a : z2 ≠ x2 := h2.ne.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨h1a, h1b, h1c, h1d⟩, ⟨h2a, h2b, hxeq⟩, ⟨h3a, h3b⟩, h4a⟩
      exact hno5 (cycle5_of_five hnd (hL1u_prop x1 hx1).1 h1 hadj h2.symm (hL1u_prop x2 hx2).1.symm)
  have hind_2v : ∀ w1 ∈ L2v, ∀ w2 ∈ L2v, ¬ H.Adj w1 w2 := by
    intro w1 hw1 w2 hw2 hadj
    obtain ⟨y1, hy1, _, h1⟩ := (hL2v_mem w1).mp hw1
    obtain ⟨y2, hy2, _, h2⟩ := (hL2v_mem w2).mp hw2
    by_cases hyeq : y1 = y2
    · subst hyeq; exact htri y1 w1 w2 h1 hadj h2.symm
    · have hnd : ([v, y1, w1, w2, y2] : List W).Nodup := by
        have h1a : v ≠ y1 := (hL1v_prop y1 hy1).2.1.symm
        have h1b : v ≠ w1 := fun h => Finset.disjoint_left.mp hd_0_2v
          (mem_insert_of_mem (mem_singleton_self v)) (h ▸ hw1)
        have h1c : v ≠ w2 := fun h => Finset.disjoint_left.mp hd_0_2v
          (mem_insert_of_mem (mem_singleton_self v)) (h ▸ hw2)
        have h1d : v ≠ y2 := (hL1v_prop y2 hy2).2.1.symm
        have h2a : y1 ≠ w1 := h1.ne
        have h2b : y1 ≠ w2 := fun h => Finset.disjoint_left.mp hd_1v_2v hy1 (h ▸ hw2)
        have h3a : w1 ≠ w2 := hadj.ne
        have h3b : w1 ≠ y2 := fun h => Finset.disjoint_left.mp hd_1v_2v hy2 (h ▸ hw1)
        have h4a : w2 ≠ y2 := h2.ne.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨h1a, h1b, h1c, h1d⟩, ⟨h2a, h2b, hyeq⟩, ⟨h3a, h3b⟩, h4a⟩
      exact hno5 (cycle5_of_five hnd (hL1v_prop y1 hy1).1 h1 hadj h2.symm (hL1v_prop y2 hy2).1.symm)
  let L01 : Finset W := L0 ∪ L1u ∪ L1v
  let L2 : Finset W := L2u ∪ L2v
  let Ball : Finset W := L01 ∪ L2
  let L3 : Finset W := univ \ Ball
  have hL2_card : L2.card = 18 := by rw [card_union_of_disjoint hd_2u_2v, hL2u_card, hL2v_card]
  have hd_01_2u : Disjoint L01 L2u :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_0_2u, hd_1u_2u⟩, hd_1v_2u⟩
  have hd_01_2v : Disjoint L01 L2v :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_0_2v, hd_1u_2v⟩, hd_1v_2v⟩
  have hd_01_2 : Disjoint L01 L2 := Finset.disjoint_union_right.mpr ⟨hd_01_2u, hd_01_2v⟩
  have hL01_card : L01.card = 8 := by
    have hd_01u_1v : Disjoint (L0 ∪ L1u) L1v := Finset.disjoint_union_left.mpr ⟨hd_0_1v, hd_1u_1v⟩
    rw [card_union_of_disjoint hd_01u_1v, card_union_of_disjoint hd_0_1u, hL0, hL1u, hL1v]
  have hBall_card : Ball.card = 26 := by
    rw [card_union_of_disjoint hd_01_2, hL01_card, hL2_card]
  have hdeg_L01 : ∀ a ∈ L2, (H.neighborFinset a ∩ L01).card = 1 := by
    intro a ha
    rcases mem_union.mp ha with hau | hav
    · obtain ⟨x, hx, _, hxa⟩ := (hL2u_mem a).mp hau
      have heq : H.neighborFinset a ∩ L01 = {x} := by
        ext t
        simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨hat, ht⟩
          rcases mem_union.mp ht with ht01 | ht1v
          · rcases mem_union.mp ht01 with ht0 | ht1u
            · rcases mem_insert.mp ht0 with ht_u | ht_v
              · rw [ht_u] at hat
                exact (Finset.disjoint_left.mp hd_1u_2u
                  (mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd_0_2u
                    (mem_insert_of_mem (mem_singleton_self v)) (h ▸ hau),
                    (H.mem_neighborFinset u a).mpr hat.symm⟩) hau).elim
              · rw [mem_singleton.mp ht_v] at hat
                exact (Finset.disjoint_left.mp hd_1v_2u
                  (mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd_0_2u
                    (mem_insert_self u _) (h ▸ hau),
                    (H.mem_neighborFinset v a).mpr hat.symm⟩) hau).elim
            · rcases hc4 u x a t (hL1u_prop x hx).1 hxa hat (hL1u_prop t ht1u).1.symm with h | h
              · exact (Finset.disjoint_left.mp hd_0_2u (mem_insert_self u _) (h ▸ hau)).elim
              · exact h.symm
          · exact (Finset.disjoint_left.mp hd_2u_2v hau ((hL2v_mem a).mpr
              ⟨t, ht1v, fun h => Finset.disjoint_left.mp hd_0_2u
                (mem_insert_of_mem (mem_singleton_self v)) (h ▸ hau), hat.symm⟩)).elim
        · rintro rfl
          exact ⟨hxa.symm, mem_union_left L1v (mem_union_right L0 hx)⟩
      rw [heq, card_singleton]
    · obtain ⟨y, hy, _, hya⟩ := (hL2v_mem a).mp hav
      have heq : H.neighborFinset a ∩ L01 = {y} := by
        ext t
        simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨hat, ht⟩
          rcases mem_union.mp ht with ht01 | ht1v
          · rcases mem_union.mp ht01 with ht0 | ht1u
            · rcases mem_insert.mp ht0 with ht_u | ht_v
              · rw [ht_u] at hat
                exact (Finset.disjoint_left.mp hd_1u_2v
                  (mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd_0_2v
                    (mem_insert_of_mem (mem_singleton_self v)) (h ▸ hav),
                    (H.mem_neighborFinset u a).mpr hat.symm⟩) hav).elim
              · rw [mem_singleton.mp ht_v] at hat
                exact (Finset.disjoint_left.mp hd_1v_2v
                  (mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd_0_2v
                    (mem_insert_self u _) (h ▸ hav),
                    (H.mem_neighborFinset v a).mpr hat.symm⟩) hav).elim
            · exact (Finset.disjoint_left.mp hd_2u_2v ((hL2u_mem a).mpr
                ⟨t, ht1u, fun h => Finset.disjoint_left.mp hd_0_2v
                  (mem_insert_self u _) (h ▸ hav), hat.symm⟩) hav).elim
          · rcases hc4 v y a t (hL1v_prop y hy).1 hya hat (hL1v_prop t ht1v).1.symm with h | h
            · exact (Finset.disjoint_left.mp hd_0_2v
                (mem_insert_of_mem (mem_singleton_self v)) (h ▸ hav)).elim
            · exact h.symm
        · rintro rfl
          exact ⟨hya.symm, mem_union_right (L0 ∪ L1u) hy⟩
      rw [heq, card_singleton]
  have hdeg_split : ∀ a ∈ L2,
      (H.neighborFinset a ∩ L2).card + (H.neighborFinset a ∩ L3).card = 3 := by
    intro a ha
    have hdisj1 : Disjoint (H.neighborFinset a ∩ L01) (H.neighborFinset a ∩ L2) :=
      Disjoint.mono inter_subset_right inter_subset_right hd_01_2
    have hdisj2 : Disjoint (H.neighborFinset a ∩ Ball) (H.neighborFinset a ∩ L3) :=
      Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff
    have hun1 : (H.neighborFinset a ∩ L01) ∪ (H.neighborFinset a ∩ L2) =
        H.neighborFinset a ∩ Ball := (inter_union_distrib_left _ _ _).symm
    have hun2 : (H.neighborFinset a ∩ Ball) ∪ (H.neighborFinset a ∩ L3) = H.neighborFinset a := by
      rw [← inter_union_distrib_left, union_sdiff_of_subset (subset_univ Ball), inter_univ]
    have hcard4 : (H.neighborFinset a).card = 4 := by rw [card_neighborFinset_eq_degree, h4 a]
    have h1 := card_union_of_disjoint hdisj1
    have h2 := card_union_of_disjoint hdisj2
    rw [hun1] at h1
    rw [hun2, hcard4] at h2
    have h01 := hdeg_L01 a ha
    omega
  have hno_P4 : ∀ a ∈ L2, ∀ b ∈ L2, H.Adj a b →
      ¬ (2 ≤ (H.neighborFinset a ∩ L2).card ∧ 2 ≤ (H.neighborFinset b ∩ L2).card) := by
    intro a ha b hb hab ⟨hda, hdb⟩
    have hcases : (a ∈ L2u ∧ b ∈ L2v) ∨ (b ∈ L2u ∧ a ∈ L2v) := by
      rcases mem_union.mp ha with hau | hav <;> rcases mem_union.mp hb with hbu | hbv
      · exact (hind_2u a hau b hbu hab).elim
      · exact Or.inl ⟨hau, hbv⟩
      · exact Or.inr ⟨hbu, hav⟩
      · exact (hind_2v a hav b hbv hab).elim
    have hcore : ∀ z ∈ L2u, ∀ w ∈ L2v, H.Adj z w →
        2 ≤ (H.neighborFinset z ∩ L2).card → 2 ≤ (H.neighborFinset w ∩ L2).card → False := by
      intro z hz w hw hzw hdz hdw
      have hwb : w ∈ H.neighborFinset z ∩ L2 :=
        mem_inter.mpr ⟨(H.mem_neighborFinset z w).mpr hzw, mem_union_right L2u hw⟩
      have hzb : z ∈ H.neighborFinset w ∩ L2 :=
        mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hzw.symm, mem_union_left L2v hz⟩
      obtain ⟨w', hw'⟩ := card_pos.mp (by rw [card_erase_of_mem hwb]; omega :
        0 < ((H.neighborFinset z ∩ L2).erase w).card)
      obtain ⟨z', hz'⟩ := card_pos.mp (by rw [card_erase_of_mem hzb]; omega :
        0 < ((H.neighborFinset w ∩ L2).erase z).card)
      have hw'_ne : w' ≠ w := (mem_erase.mp hw').1
      have hzw' : H.Adj z w' := (H.mem_neighborFinset z w').mp (mem_inter.mp (mem_erase.mp hw').2).1
      have hw'L2 : w' ∈ L2 := (mem_inter.mp (mem_erase.mp hw').2).2
      have hw'L2v : w' ∈ L2v := (mem_union.mp hw'L2).resolve_left (fun h => hind_2u z hz w' h hzw')
      have hz'_ne : z' ≠ z := (mem_erase.mp hz').1
      have hwz' : H.Adj w z' := (H.mem_neighborFinset w z').mp (mem_inter.mp (mem_erase.mp hz').2).1
      have hz'L2 : z' ∈ L2 := (mem_inter.mp (mem_erase.mp hz').2).2
      have hz'L2u : z' ∈ L2u := (mem_union.mp hz'L2).resolve_right (fun h => hind_2v w hw z' h hwz')
      obtain ⟨x', hx', _, hx'z'⟩ := (hL2u_mem z').mp hz'L2u
      obtain ⟨y', hy', _, hy'w'⟩ := (hL2v_mem w').mp hw'L2v
      have hne_0_1u : ∀ p ∈ L0, ∀ q ∈ L1u, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_0_1u hp (h ▸ hq)
      have hne_0_1v : ∀ p ∈ L0, ∀ q ∈ L1v, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_0_1v hp (h ▸ hq)
      have hne_0_2u : ∀ p ∈ L0, ∀ q ∈ L2u, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_0_2u hp (h ▸ hq)
      have hne_0_2v : ∀ p ∈ L0, ∀ q ∈ L2v, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_0_2v hp (h ▸ hq)
      have hne_1u_1v : ∀ p ∈ L1u, ∀ q ∈ L1v, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_1u_1v hp (h ▸ hq)
      have hne_1u_2u : ∀ p ∈ L1u, ∀ q ∈ L2u, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_1u_2u hp (h ▸ hq)
      have hne_1u_2v : ∀ p ∈ L1u, ∀ q ∈ L2v, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_1u_2v hp (h ▸ hq)
      have hne_1v_2u : ∀ p ∈ L1v, ∀ q ∈ L2u, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_1v_2u hp (h ▸ hq)
      have hne_1v_2v : ∀ p ∈ L1v, ∀ q ∈ L2v, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_1v_2v hp (h ▸ hq)
      have hne_2u_2v : ∀ p ∈ L2u, ∀ q ∈ L2v, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hd_2u_2v hp (h ▸ hq)
      have hu0 : u ∈ L0 := mem_insert_self u _
      have hv0 : v ∈ L0 := mem_insert_of_mem (mem_singleton_self v)
      have hnd : ([u, x', z', w, z, w', y', v] : List W).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨hne_0_1u u hu0 x' hx', hne_0_2u u hu0 z' hz'L2u, hne_0_2v u hu0 w hw,
            hne_0_2u u hu0 z hz, hne_0_2v u hu0 w' hw'L2v, hne_0_1v u hu0 y' hy', huv_ne⟩,
          ⟨hne_1u_2u x' hx' z' hz'L2u, hne_1u_2v x' hx' w hw, hne_1u_2u x' hx' z hz,
            hne_1u_2v x' hx' w' hw'L2v, hne_1u_1v x' hx' y' hy', (hne_0_1u v hv0 x' hx').symm⟩,
          ⟨hne_2u_2v z' hz'L2u w hw, hz'_ne, hne_2u_2v z' hz'L2u w' hw'L2v,
            (hne_1v_2u y' hy' z' hz'L2u).symm, (hne_0_2u v hv0 z' hz'L2u).symm⟩,
          ⟨(hne_2u_2v z hz w hw).symm, hw'_ne.symm, (hne_1v_2v y' hy' w hw).symm,
            (hne_0_2v v hv0 w hw).symm⟩,
          ⟨hne_2u_2v z hz w' hw'L2v, (hne_1v_2u y' hy' z hz).symm, (hne_0_2u v hv0 z hz).symm⟩,
          ⟨(hne_1v_2v y' hy' w' hw'L2v).symm, (hne_0_2v v hv0 w' hw'L2v).symm⟩,
          (hne_0_1v v hv0 y' hy').symm⟩
      exact hno8 (cycle8_of_eight hnd (hL1u_prop x' hx').1 hx'z' hwz'.symm hzw.symm
        hzw' hy'w'.symm (hL1v_prop y' hy').1.symm huv.symm)
    rcases hcases with ⟨hau, hbv⟩ | ⟨hbu, hav⟩
    · exact hcore a hau b hbv hab hda hdb
    · exact hcore b hbu a hav hab.symm hdb hda
  have hS_le26 : ∑ a ∈ L2, (H.neighborFinset a ∩ L2).card ≤ 26 :=
    p4_free_bipartite_deg_sum_le26 H L2u L2v hd_2u_2v hL2_card hind_2u hind_2v
      (fun a ha => by have hsp := hdeg_split a ha; change (H.neighborFinset a ∩ L2).card ≤ 3; omega) hno_P4
  have hL2_L3_ge : 28 ≤ ∑ a ∈ L2, (H.neighborFinset a ∩ L3).card := by
    have hsum3 : ∑ a ∈ L2,
        ((H.neighborFinset a ∩ L2).card + (H.neighborFinset a ∩ L3).card) = 54 := by
      rw [sum_congr rfl (fun a ha => hdeg_split a ha), sum_const, smul_eq_mul, hL2_card]
    rw [sum_add_distrib] at hsum3
    omega
  have hdc_23 := double_count_inter H L2 L3
  have hL3_ub : ∑ q ∈ L3, (H.neighborFinset q ∩ L2).card ≤ 4 * L3.card := by
    calc ∑ q ∈ L3, (H.neighborFinset q ∩ L2).card
        ≤ ∑ q ∈ L3, (H.neighborFinset q).card := sum_le_sum fun q _ => card_le_card inter_subset_left
      _ = ∑ _q ∈ L3, 4 := sum_congr rfl fun q _ => by rw [card_neighborFinset_eq_degree, h4 q]
      _ = 4 * L3.card := by rw [sum_const, smul_eq_mul]; ring
  have hL3_ge7 : 7 ≤ L3.card := by omega
  have hcard_eq : Ball.card + L3.card = Fintype.card W := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (subset_univ Ball), card_univ]
  omega
end W2R4H1Helpers

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H1_R1

open SimpleGraph Finset

/-- Girth-5 branch (`C₅` present): connected bridgeless 4-regular `C₃, C₄, C₈, C₁₆`-free graph
containing `C₅` on at least 40 vertices with diameter at least 4, lifting the target to `5 ≤ k`. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    40 ≤ Fintype.card W →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Girth `≥ 6` branch: connected bridgeless 4-regular `C₃, C₄, C₅, C₈, C₁₆`-free graph on at
least 33 vertices with every vertex of eccentricity at least 3 (`125 ≤ |W|` and every vertex of
eccentricity at least 4 when `C₆`-free, `161 ≤ |W|` when `C₆, C₇`-free), lifting target to `5 ≤ k`. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ¬ cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    33 ≤ Fintype.card W →
    (∀ u : W, ∃ v : W, ∀ p : H.Walk u v, 3 ≤ p.length) →
    ((¬ cycleGraph 6 ⊑ H) →
      125 ≤ Fintype.card W ∧ (∀ u : W, ∃ v : W, ∀ p : H.Walk u v, 4 ≤ p.length)) →
    ((¬ cycleGraph 6 ⊑ H) → (¬ cycleGraph 7 ⊑ H) → 161 ≤ Fintype.card W) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Bowtie-free mixed branch: connected bridgeless 4-regular `C₄, C₈, C₁₆`-free graph containing
both a triangle and a triangle-free vertex with `deg_T ∈ {0, 2}`, on at least 33 vertices with
every vertex of eccentricity at least 3, and a connected `{4, 6}`-regular mixed quotient `Q` on
`m ≥ 12` vertices (`3 * |deg=6| + |deg=4| = |W|`, triangle degree sum `≥ 16`, every `C₄`
containing a degree-6 vertex), lifting the target to `5 ≤ k`. -/
def H3 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, (T.degree v = 0 ∧ U.degree v = 4) ∨ (T.degree v = 2 ∧ U.degree v = 2)) →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    (∃ v : W, T.degree v = 0 ∧ U.degree v = 4) →
    33 ≤ Fintype.card W →
    (∀ u : W, ∃ v : W, ∀ p : H.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj) (q : W → Fin m),
      12 ≤ m ∧ Q.Connected ∧ (∀ v, Q.degree v = 4 ∨ Q.degree v = 6) ∧
      (∃ v, Q.degree v = 6) ∧ (∃ v, Q.degree v = 4) ∧
      3 * (univ.filter fun v => Q.degree v = 6).card + (univ.filter fun v => Q.degree v = 4).card = Fintype.card W ∧
      (∀ i, Q.degree i = 6 ↔ (univ.filter fun x : W => q x = i).card = 3) ∧
      (∀ i, Q.degree i = 4 ↔ (univ.filter fun x : W => q x = i).card = 1) ∧
      (∀ i j, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ H.Adj u v) ∧
      (∀ i1 i2 i3, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i1 → 16 ≤ Q.degree i1 + Q.degree i2 + Q.degree i3) ∧
      (∀ i1 i2 i3 i4, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i4 → Q.Adj i4 i1 → i1 ≠ i3 → i2 ≠ i4 →
        Q.degree i1 = 6 ∨ Q.degree i2 = 6 ∨ Q.degree i3 = 6 ∨ Q.degree i4 = 6)) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Bowtie-containing mixed branch: connected bridgeless 4-regular `C₄, C₈, C₁₆`-free graph
containing both a bowtie and a triangle-free vertex, where `T` is a triangular cactus with an
explicit leaf triangle, simple cactus quotient (no `U`-edge within a `T`-component and at most
one `U`-edge between distinct `T`-components), at least 33 vertices with every vertex of
eccentricity at least 3, lifting the target to `5 ≤ k`. -/
def H4 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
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
    33 ≤ Fintype.card W →
    (∀ u : W, ∃ v : W, ∀ p : H.Walk u v, 3 ≤ p.length) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4.H1 := by
  intro hH1 hH2 hH3 hH4 W H _ _ _hne h4 hc4 htf0
  classical
  obtain ⟨v0, hv0_tf⟩ := htf0
  let S : Set W := {x | H.Reachable v0 x}
  have hcomp := W2QuarticStruct.component_reduction (G := H) v0 h4 hc4 hv0_tf
  obtain ⟨hconn, h4', hc4', htf_r, hlift⟩ := hcomp
  let H' : SimpleGraph S := H.induce S
  let r : S := ⟨v0, SimpleGraph.Reachable.refl v0⟩
  have : Nonempty S := ⟨r⟩
  by_cases hpow : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H'
  · obtain ⟨k, hk2, hcyc⟩ := hpow
    exact ⟨k, hk2, hlift (2 ^ k) hcyc⟩
  · exfalso
    have hnopow : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ H' := fun k hk hcyc =>
      hpow ⟨k, hk, hcyc⟩
    have hno8 : ¬ cycleGraph 8 ⊑ H' := hnopow 3 (by omega)
    have hno16 : ¬ cycleGraph 16 ⊑ H' := hnopow 4 (by omega)
    have hno8_w : ¬ ∃ (v : S) (w : H'.Walk v v), w.IsCycle ∧ w.length = 8 := by
      rintro ⟨v, w, hcyc, hlen⟩
      exact hno8 (W2QuarticStruct.copy_of_isCycle (by decide) w hcyc hlen)
    have hbridge : ∀ ⦃u v : S⦄, H'.Adj u v → ¬ H'.IsBridge s(u, v) :=
      W2LeafTriNoC5.bridgeless_of_four_regular H' h4'
    by_cases htri : ∃ a b c : S, H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj c a
    · obtain ⟨T, U, hT, hU⟩ := W2QuarticTri.exists_tri_nontri_graphs (G := H')
      have htri_deg : ∀ v : S,
          (T.degree v = 0 ∧ U.degree v = 4) ∨
          (T.degree v = 2 ∧ U.degree v = 2) ∨
          (T.degree v = 4 ∧ U.degree v = 0) := by
        intro v
        rcases W2LeafTriNoC5.vertex_trichotomy H' T U h4' hc4' hT hU v with
          ⟨h0, h4'', _⟩ | ⟨h2, h2', _⟩ | ⟨h4'', h0, _⟩
        · exact Or.inl ⟨h0, h4''⟩
        · exact Or.inr (Or.inl ⟨h2, h2'⟩)
        · exact Or.inr (Or.inr ⟨h4'', h0⟩)
      have htfv : ∃ v : S, T.degree v = 0 ∧ U.degree v = 4 := by
        refine ⟨r, ?_⟩
        have hT0 : T.degree r = 0 := by
          rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w
          simp only [T.mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro hTrw
          obtain ⟨hrw, z, hrz, hzw⟩ := (hT r w).mp hTrw
          exact htf_r w z hrw hrz hzw.symm
        rcases htri_deg r with h04 | ⟨h2, _⟩ | ⟨h4'', _⟩
        · exact h04
        · omega
        · omega
      by_cases hbow : ∃ v : S, T.degree v = 4
      · have hcactus : ∀ (v : S) (w : T.Walk v v), w.IsCycle → w.length = 3 :=
          fun v w hw => W2LeafTriNoC5.no_cycle_ge_four_in_T_of_no_pow2 H' T hc4' hT
            (fun k hk => hnopow k (by omega)) v w hw
        have hnoU_in : ∀ u v : S, T.Reachable u v → ¬ U.Adj u v :=
          W2CactusQuotient.no_U_edge_within_T_component H' T U hT hU hc4' hnopow
        have huniqU : ∀ u1 u2 v1 v2 : S,
            ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
            U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2 :=
          W2CactusQuotient.unique_U_edge_between_T_components H' T U hT hU hc4' hnopow
        have hleaf : ∃ x y z : S, H'.Adj x y ∧ H'.Adj y z ∧ H'.Adj z x ∧
            T.degree x = 2 ∧ T.degree y = 2 ∧ T.degree z = 4 :=
          W2LeafTriNoC5.exists_leaf_triangle_of_bowtie_general H' T U h4' hc4' hT hU
            (fun k hk => hnopow k (by omega)) hbow
        obtain ⟨x, y, z, hxy, hyz, hzx, hdegx, hdegy, hdegz⟩ := hleaf
        have hiso_x := W2C5TriGlue.isolated_tri_vert_of_degT2 H' T hT hxy hyz hzx hdegx
        have hiso_y := W2C5TriGlue.isolated_tri_vert_of_degT2 H' T hT hxy.symm hzx.symm hyz.symm hdegy
        have h33 : 33 ≤ Fintype.card S :=
          W2QuarticC5TriOrder.thirty_three_of_leaf_or_isolated_triangle H' h4' hc4' hno8
            x y z hxy hyz hzx hiso_x hiso_y
        have hecc3 := W2R4H1Helpers.ecc_ge3_of_deg4_card18 H' h4' (by omega)
        obtain ⟨k, hk5, hcyc⟩ := hH4 S H' T U hconn h4' hbridge hc4' hno8 hno16
          hT hU htri_deg hcactus hnoU_in huniqU ⟨x, y, z, hxy, hyz, hzx, hdegx, hdegy, hdegz⟩
          htfv h33 hecc3
        exact hnopow k (by omega) hcyc
      · have hdeg_02 : ∀ v : S,
            (T.degree v = 0 ∧ U.degree v = 4) ∨ (T.degree v = 2 ∧ U.degree v = 2) := by
          intro v
          rcases htri_deg v with h04 | h22 | ⟨h4'', _⟩
          · exact Or.inl h04
          · exact Or.inr h22
          · exact (hbow ⟨v, h4''⟩).elim
        obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
        have hdeg2_of_tri : ∀ u v w : S, H'.Adj u v → H'.Adj v w → H'.Adj w u → T.degree u = 2 := by
          intro u v w huv hvw hwu
          have hTuv : T.Adj u v := (hT u v).mpr ⟨huv, w, hwu.symm, hvw.symm⟩
          have hpos : 0 < T.degree u := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, (T.mem_neighborFinset u v).mpr hTuv⟩
          rcases hdeg_02 u with ⟨h0, _⟩ | ⟨h2, _⟩ <;> omega
        have hiso_a := W2C5TriGlue.isolated_tri_vert_of_degT2 H' T hT hab hbc hca
          (hdeg2_of_tri a b c hab hbc hca)
        have hiso_b := W2C5TriGlue.isolated_tri_vert_of_degT2 H' T hT hab.symm hca.symm hbc.symm
          (hdeg2_of_tri b c a hbc hca hab)
        have h33 : 33 ≤ Fintype.card S :=
          W2QuarticC5TriOrder.thirty_three_of_leaf_or_isolated_triangle H' h4' hc4' hno8
            a b c hab hbc hca hiso_a hiso_b
        have hecc3 := W2R4H1Helpers.ecc_ge3_of_deg4_card18 H' h4' (by omega)
        have hno_bow := W2C5TriGlue.no_bowtie_of_degT_le2 H' T hT (fun v => by
          rcases hdeg_02 v with ⟨h0, _⟩ | ⟨h2, _⟩
          · exact Or.inl h0
          · exact Or.inr h2)
        obtain ⟨m, Q, instQ, q, hQ_conn, hQ_deg, hQ_has6, hQ_has4, hcard_mix,
            hf6, hf4, hQadj, hQtri, hQc4⟩ :=
          W2MixedC5Quotient.exists_mixed_quotient_c5 H' hconn h4' hc4' hno8 hno_bow
            ⟨a, b, c, hab, hbc, hca⟩ ⟨r, htf_r⟩
        let _ := instQ
        have hm12 : 12 ≤ m := by
          have hle6 : (univ.filter fun v : Fin m => Q.degree v = 6).card +
              (univ.filter fun v : Fin m => Q.degree v = 4).card ≤ m := by
            have hdisj : Disjoint (univ.filter fun v : Fin m => Q.degree v = 6)
                (univ.filter fun v : Fin m => Q.degree v = 4) := by
              rw [Finset.disjoint_left]; intro v h6 h4''
              have := (mem_filter.mp h6).2; have := (mem_filter.mp h4'').2; omega
            rw [← Finset.card_union_of_disjoint hdisj]
            simpa using Finset.card_le_univ ((univ.filter fun v : Fin m => Q.degree v = 6) ∪
              (univ.filter fun v : Fin m => Q.degree v = 4))
          have hpos4 : 1 ≤ (univ.filter fun v : Fin m => Q.degree v = 4).card := by
            obtain ⟨v0', hv0'⟩ := hQ_has4
            exact Finset.card_pos.mpr ⟨v0', mem_filter.mpr ⟨mem_univ v0', hv0'⟩⟩
          omega
        obtain ⟨k, hk5, hcyc⟩ := hH3 S H' T U hconn h4' hbridge hc4' hno8 hno16
          hT hU hdeg_02 ⟨a, b, c, hab, hbc, hca⟩ htfv h33 hecc3
          ⟨m, Q, instQ, q, hm12, hQ_conn, hQ_deg, hQ_has6, hQ_has4, hcard_mix,
            hf6, hf4, hQadj, hQtri, hQc4⟩
        exact hnopow k (by omega) hcyc
    · have hnotri : ∀ a b c : S, H'.Adj a b → H'.Adj b c → ¬ H'.Adj c a :=
        fun a b c e1 e2 e3 => htri ⟨a, b, c, e1, e2, e3⟩
      by_cases hc5 : cycleGraph 5 ⊑ H'
      · have ⟨h40, hdiam⟩ :=
          W2Girth5C5Bound.forty_and_diam4_of_girth5_c5_no_c8 H' h4' hnotri hc4' hno8_w hc5
        obtain ⟨k, hk5, hcyc⟩ := hH1 S H' hconn h4' hbridge hc4' hnotri hc5 hno8 hno16
          h40 hdiam
        exact hnopow k (by omega) hcyc
      · have hno5_w : ¬ ∃ (v : S) (w : H'.Walk v v), w.IsCycle ∧ w.length = 5 := by
          rintro ⟨v, w, hcyc, hlen⟩
          exact hc5 (W2QuarticStruct.copy_of_isCycle (by decide) w hcyc hlen)
        have h33 : 33 ≤ Fintype.card S :=
          W2R4H1Helpers.thirty_three_of_girth6_no_c8 H' h4' hnotri hc4' hno5_w hno8_w
        have hecc3 := W2R4H1Helpers.ecc_ge3_of_deg4_card18 H' h4' (by omega)
        have hg7 : (¬ cycleGraph 6 ⊑ H') →
            125 ≤ Fintype.card S ∧ (∀ u : S, ∃ v : S, ∀ p : H'.Walk u v, 4 ≤ p.length) := by
          intro hno6c
          have hno6_w : ¬ ∃ (v : S) (w : H'.Walk v v), w.IsCycle ∧ w.length = 6 := by
            rintro ⟨v, w, hcyc, hlen⟩
            exact hno6c (W2QuarticStruct.copy_of_isCycle (by decide) w hcyc hlen)
          exact W2Girth7Order125.one_twenty_five_and_diam4_of_girth7_no_c8
            H' h4' hnotri hc4' hno5_w hno6_w hno8_w
        have hg9 : (¬ cycleGraph 6 ⊑ H') → (¬ cycleGraph 7 ⊑ H') → 161 ≤ Fintype.card S := by
          intro hno6c hno7c
          have hno6_w : ¬ ∃ (v : S) (w : H'.Walk v v), w.IsCycle ∧ w.length = 6 := by
            rintro ⟨v, w, hcyc, hlen⟩
            exact hno6c (W2QuarticStruct.copy_of_isCycle (by decide) w hcyc hlen)
          have hno7_w : ¬ ∃ (v : S) (w : H'.Walk v v), w.IsCycle ∧ w.length = 7 := by
            rintro ⟨v, w, hcyc, hlen⟩
            exact hno7c (W2QuarticStruct.copy_of_isCycle (by decide) w hcyc hlen)
          exact W2Girth7Order125.one_sixty_one_of_girth9
            H' h4' hnotri hc4' hno5_w hno6_w hno7_w hno8_w
        obtain ⟨k, hk5, hcyc⟩ := hH2 S H' hconn h4' hbridge hc4' hnotri hc5 hno8 hno16
          h33 hecc3 hg7 hg9
        exact hnopow k (by omega) hcyc

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H1_R1
