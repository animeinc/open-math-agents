import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2
import Mathlib

/-!
# Edge-Subdivision Structural Reduction for Erdos64.erdos_64.R3.H2.R1.H1.R2.H2

Given a finite 2-connected non-bipartite graph G with minimum degree >= 3 and a marked edge b-a,
we form the edge-subdivided graph Gsub on Option V by replacing the edge b-a with a path
a - none - b through a new degree-2 vertex r = none. Every cycle of length L in Gsub lifts
exactly to either a cycle of length L in G avoiding s(b, a) or a cycle of length L - 1 in G
containing s(b, a). We prove Gsub is 2-connected, has degree 2 at r with non-adjacent neighbors
and degree >= 3 at every other vertex, lift the target to k >= 5 (excluding C4, C8, C16), and
split into three disjoint branches:
- H1: Gsub is bipartite (when G - ab is bipartite), forcing |W| >= 11;
- H2: Gsub is non-bipartite and triangle-free, forcing |W| >= 7;
- H3: Gsub is non-bipartite and contains a triangle, forcing |W| >= 7.

This is not a proof of the Erdos-Gyarfas conjecture.
-/

namespace W2SubdivEdge

open SimpleGraph Finset

private lemma mem_sym2_eq_iff {V : Type*} {x y a b : V} :
    s(x, y) = s(a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) :=
  Sym2.eq_iff

private lemma walk_to_none_decomp_aux {V : Type*} {H : SimpleGraph (Option V)}
    {u v : Option V} (p : H.Walk u v) (hv : v = none) (hp : p.IsPath) (hu : u ≠ none) :
    ∃ (y : V) (q : H.Walk u (some y)) (e : H.Adj (some y) v),
      p = q.concat e ∧ none ∉ q.support := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons u1 w v1 h1 p' ih =>
    subst hv
    cases w with
    | none =>
      have hp'_nil : p' = .nil := by
        cases p' with
        | nil => rfl
        | cons h2 p'' =>
          exfalso
          have hnd : (Walk.cons h1 (Walk.cons h2 p'')).support.Nodup := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support p'')
      subst hp'_nil
      cases u1 with
      | none => exact (hu rfl).elim
      | some y =>
        refine ⟨y, .nil, h1, rfl, ?_⟩
        simp
    | some z =>
      have hp'_path : p'.IsPath := hp.of_cons
      obtain ⟨y, q', e, rfl, hnot⟩ := ih rfl hp'_path (Option.some_ne_none z)
      refine ⟨y, .cons h1 q', e, rfl, ?_⟩
      simp only [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm hu, hnot⟩

private lemma walk_to_none_decomp {V : Type*} {H : SimpleGraph (Option V)}
    {u : Option V} (p : H.Walk u none) (hp : p.IsPath) (hu : u ≠ none) :
    ∃ (y : V) (q : H.Walk u (some y)) (e : H.Adj (some y) none),
      p = q.concat e ∧ none ∉ q.support :=
  walk_to_none_decomp_aux p rfl hp hu

private lemma unmap_walk {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Option V)} {a b : V}
    (hadj_some : ∀ x y : V, H.Adj (some x) (some y) → G.Adj x y ∧ s(x, y) ≠ s(b, a))
    {u w : Option V} (p : H.Walk u w) (hnot : none ∉ p.support) :
    ∀ {x y : V}, u = some x → w = some y →
      ∃ q : G.Walk x y, q.length = p.length ∧ q.support.map some = p.support ∧
        ∀ e ∈ q.edges, e ≠ s(b, a) := by
  induction p with
  | nil =>
    intro x y hx hy
    subst hx
    have hxy : x = y := Option.some.inj hy
    subst hxy
    exact ⟨.nil, rfl, rfl, by simp⟩
  | @cons u1 w1 w2 h1 p' ih =>
    intro x y hx hy
    cases w1 with
    | none =>
      exfalso
      apply hnot
      simp only [Walk.support_cons, List.mem_cons]
      exact Or.inr (Walk.start_mem_support p')
    | some z =>
      have hnot' : none ∉ p'.support := fun h =>
        hnot (by simp only [Walk.support_cons, List.mem_cons]; exact Or.inr h)
      obtain ⟨q', hlen', hsup', hedg'⟩ := ih hnot' rfl hy
      subst hx
      have ⟨hxz, hne_ba⟩ := hadj_some x z h1
      refine ⟨.cons hxz q', by simp [hlen'], by simp [hsup'], ?_⟩
      intro e he
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact hne_ba
      · exact hedg' e he'

private lemma order_ge7_of_nonadj_deg2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W)
    (hr2 : H.degree r = 2) (h3 : ∀ x : W, x ≠ r → 3 ≤ H.degree x)
    (hnonadj : ∀ x y : W, H.Adj r x → H.Adj r y → ¬ H.Adj x y)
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
  have hab : ¬ H.Adj a b := hnonadj a b hra hrb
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

private lemma order_ge11_of_bipartite_deg2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W)
    (hr2 : H.degree r = 2) (h3 : ∀ x : W, x ≠ r → 3 ≤ H.degree x)
    (col : W → Bool) (hcol : ∀ u v : W, H.Adj u v → col u ≠ col v)
    (hno4 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) :
    11 ≤ Fintype.card W := by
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
  have hca_ne : col a ≠ col r := (hcol r a hra).symm
  have hcb_ne : col b ≠ col r := (hcol r b hrb).symm
  let A := (H.neighborFinset a).erase r
  let B := (H.neighborFinset b).erase r
  have hA : 2 ≤ A.card := by
    rw [card_erase_of_mem ((H.mem_neighborFinset a r).mpr hra.symm), card_neighborFinset_eq_degree]
    have := h3 a har; omega
  have hB : 2 ≤ B.card := by
    rw [card_erase_of_mem ((H.mem_neighborFinset b r).mpr hrb.symm), card_neighborFinset_eq_degree]
    have := h3 b hbr; omega
  have hA_col : ∀ x ∈ A, col x = col r := by
    intro x hx
    have hax := (H.mem_neighborFinset a x).mp (mem_erase.mp hx).2
    have h1 := hcol a x hax
    cases hcr : col r <;> cases hca : col a <;> cases hcx : col x <;> simp_all
  have hB_col : ∀ x ∈ B, col x = col r := by
    intro x hx
    have hbx := (H.mem_neighborFinset b x).mp (mem_erase.mp hx).2
    have h1 := hcol b x hbx
    cases hcr : col r <;> cases hcb : col b <;> cases hcx : col x <;> simp_all
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    rw [mem_erase, H.mem_neighborFinset] at hxA hxB
    rcases hc4 r a x b hra hxA.2 hxB.2.symm hrb.symm with h | h
    · exact hxA.1 h.symm
    · exact hab_ne h
  -- Same-color class as r: {r} ∪ A ∪ B has ≥ 5 vertices
  have hd_r_AB : Disjoint ({r} : Finset W) (A ∪ B) := by
    rw [Finset.disjoint_left]; intro x hxr hxAB
    have hx_eq : x = r := mem_singleton.mp hxr
    rw [hx_eq] at hxAB
    rcases mem_union.mp hxAB with h1 | h2
    · exact (mem_erase.mp h1).1 rfl
    · exact (mem_erase.mp h2).1 rfl
  let SameR : Finset W := {r} ∪ (A ∪ B)
  have hSameR_card : 5 ≤ SameR.card := by
    rw [card_union_of_disjoint hd_r_AB, card_union_of_disjoint hdAB, card_singleton]
    omega
  have hSameR_col : ∀ x ∈ SameR, col x = col r := by
    intro x hx
    rcases mem_union.mp hx with hxr | hxAB
    · rw [mem_singleton.mp hxr]
    · rcases mem_union.mp hxAB with hxA | hxB
      · exact hA_col x hxA
      · exact hB_col x hxB
  -- Opposite-color class from r: {a, b} ∪ ⋃_{x ∈ A} (N(x) \ {a}) has ≥ 2 + 4 = 6 vertices!
  let C := A.biUnion (fun x => (H.neighborFinset x).erase a)
  have hC_card : 4 ≤ C.card := by
    rw [card_biUnion]
    · calc 4 = 2 * 2 := rfl
        _ ≤ A.card * 2 := Nat.mul_le_mul_right 2 hA
        _ = ∑ _x ∈ A, 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ A, ((H.neighborFinset x).erase a).card := sum_le_sum fun x hx => by
            have hxr : x ≠ r := (mem_erase.mp hx).1
            have hxa : H.Adj x a := ((H.mem_neighborFinset a x).mp (mem_erase.mp hx).2).symm
            rw [card_erase_of_mem ((H.mem_neighborFinset x a).mpr hxa), card_neighborFinset_eq_degree]
            have := h3 x hxr; omega
    · intro x1 hx1 x2 hx2 hne
      change Disjoint ((H.neighborFinset x1).erase a) ((H.neighborFinset x2).erase a)
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rw [mem_erase, H.mem_neighborFinset] at hz1 hz2
      rcases hc4 a x1 z x2 ((H.mem_neighborFinset a x1).mp (mem_erase.mp hx1).2) hz1.2
          hz2.2.symm ((H.mem_neighborFinset a x2).mp (mem_erase.mp hx2).2).symm with h | h
      · exact hz1.1 h.symm
      · exact hne h
  have hd_ab_C : Disjoint ({a, b} : Finset W) C := by
    rw [Finset.disjoint_left]; intro z hzab hzC
    obtain ⟨x, hxA, hxz⟩ := mem_biUnion.mp hzC
    rw [mem_erase, H.mem_neighborFinset] at hxz
    rcases mem_insert.mp hzab with rfl | hzb
    · exact hxz.1 rfl
    · have hzb_eq : z = b := mem_singleton.mp hzb
      rw [hzb_eq] at hxz
      exact Finset.disjoint_left.mp hdAB hxA
        (mem_erase.mpr ⟨(mem_erase.mp hxA).1, (H.mem_neighborFinset b x).mpr hxz.2.symm⟩)
  let OppR : Finset W := {a, b} ∪ C
  have hOppR_card : 6 ≤ OppR.card := by
    rw [card_union_of_disjoint hd_ab_C, card_pair hab_ne]
    omega
  have hOppR_col : ∀ z ∈ OppR, col z ≠ col r := by
    intro z hz
    rcases mem_union.mp hz with hzab | hzC
    · rcases mem_insert.mp hzab with rfl | hzb
      · exact hca_ne
      · rw [mem_singleton.mp hzb]; exact hcb_ne
    · obtain ⟨x, hxA, hxz⟩ := mem_biUnion.mp hzC
      have hxz_adj : H.Adj x z := (H.mem_neighborFinset x z).mp (mem_erase.mp hxz).2
      rw [← hA_col x hxA]
      exact (hcol x z hxz_adj).symm
  have hd_Same_Opp : Disjoint SameR OppR := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact hOppR_col z h2 (hSameR_col z h1)
  have hle := card_le_univ (SameR ∪ OppR)
  rw [card_union_of_disjoint hd_Same_Opp] at hle
  omega

/-- Constructs the edge-subdivided graph `Gsub` on `Option V`, proving 2-connectivity, degree
structure, non-adjacent neighbors of `none`, and exact cycle lifting to `G`. -/
theorem exists_subdiv_graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (hba : G.Adj b a)
    (hmin : 3 ≤ G.minDegree)
    (hblock : ∀ (z : V) (S : Set V), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v) :
    ∃ (H : SimpleGraph (Option V)) (_ : DecidableRel H.Adj),
      H.degree none = 2 ∧
      (∀ x : Option V, x ≠ none → 3 ≤ H.degree x) ∧
      (∀ x y : Option V, H.Adj none x → H.Adj none y → ¬ H.Adj x y) ∧
      (∀ (z : Option V) (S : Set (Option V)), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
        ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, H.Adj u v) ∧
      (∀ (L : ℕ) (v : Option V) (c : H.Walk v v), c.IsCycle → c.length = L →
        ∃ (v' : V) (c' : G.Walk v' v'), c'.IsCycle ∧
          ((c'.length = L ∧ s(b, a) ∉ c'.edges) ∨ (c'.length + 1 = L ∧ s(b, a) ∈ c'.edges))) := by
  classical
  have hab_ne : a ≠ b := hba.ne.symm
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => hmin.trans (G.minDegree_le_degree v)
  let adj : Option V → Option V → Prop
    | some u, some v => G.Adj u v ∧ s(u, v) ≠ s(b, a)
    | none, some u => u = a ∨ u = b
    | some u, none => u = a ∨ u = b
    | none, none => False
  let H : SimpleGraph (Option V) :=
    { Adj := adj
      symm := ⟨by
        rintro (_ | u) (_ | v) h
        · exact h
        · exact h
        · exact h
        · refine ⟨h.1.symm, ?_⟩; rw [Sym2.eq_swap]; exact h.2⟩
      loopless := ⟨by
        rintro (_ | u) h
        · exact h
        · exact G.loopless.irrefl u h.1⟩ }
  have hnb_none : H.neighborFinset none = {some a, some b} := by
    ext x
    cases x with
    | none => simp [H, adj]
    | some u => simp [H, adj]
  have hdeg_none : H.degree none = 2 := by
    rw [← card_neighborFinset_eq_degree, hnb_none, card_pair (by simp [hab_ne])]
  have hnonadj_none : ∀ x y : Option V, H.Adj none x → H.Adj none y → ¬ H.Adj x y := by
    rintro (_ | u) (_ | v) hx hy hxy
    · exact hx
    · exact hx
    · exact hy
    · rcases hx with hu | hu <;> rcases hy with hv | hv <;> rw [hu, hv] at hxy
      · exact G.loopless.irrefl a hxy.1
      · exact hxy.2 (by rw [Sym2.eq_swap])
      · exact hxy.2 rfl
      · exact G.loopless.irrefl b hxy.1
  have hdeg_some : ∀ x : Option V, x ≠ none → 3 ≤ H.degree x := by
    rintro (_ | u) hne
    · exact (hne rfl).elim
    · rw [← card_neighborFinset_eq_degree]
      by_cases hua : u = a
      · rw [hua]
        have hbij : (H.neighborFinset (some a)).card = (G.neighborFinset a).card := by
          refine card_bij (fun (w : Option V) _ => match w with | none => b | some z => z) ?_ ?_ ?_
          · rintro (_ | z) hw
            · exact (G.mem_neighborFinset a b).mpr hba.symm
            · exact (G.mem_neighborFinset a z).mpr ((H.mem_neighborFinset _ _).mp hw).1
          · rintro (_ | z1) hw1 (_ | z2) hw2 heq
            · rfl
            · exfalso
              have hz2 : z2 = b := heq.symm
              rw [hz2] at hw2
              exact ((H.mem_neighborFinset _ _).mp hw2).2 (by rw [Sym2.eq_swap])
            · exfalso
              have hz1 : z1 = b := heq
              rw [hz1] at hw1
              exact ((H.mem_neighborFinset _ _).mp hw1).2 (by rw [Sym2.eq_swap])
            · exact congrArg some heq
          · intro z hz
            by_cases hzb : z = b
            · rw [hzb]
              exact ⟨none, (H.mem_neighborFinset (some a) none).mpr (Or.inl rfl), rfl⟩
            · refine ⟨some z, (H.mem_neighborFinset (some a) (some z)).mpr
                ⟨(G.mem_neighborFinset a z).mp hz, ?_⟩, rfl⟩
              intro hsym
              rcases mem_sym2_eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hab_ne h1
              · exact hzb h2
        rw [hbij, card_neighborFinset_eq_degree]; exact hdeg3 a
      · by_cases hub : u = b
        · rw [hub]
          have hbij : (H.neighborFinset (some b)).card = (G.neighborFinset b).card := by
            refine card_bij (fun (w : Option V) _ => match w with | none => a | some z => z) ?_ ?_ ?_
            · rintro (_ | z) hw
              · exact (G.mem_neighborFinset b a).mpr hba
              · exact (G.mem_neighborFinset b z).mpr ((H.mem_neighborFinset _ _).mp hw).1
            · rintro (_ | z1) hw1 (_ | z2) hw2 heq
              · rfl
              · exfalso
                have hz2 : z2 = a := heq.symm
                rw [hz2] at hw2
                exact ((H.mem_neighborFinset _ _).mp hw2).2 rfl
              · exfalso
                have hz1 : z1 = a := heq
                rw [hz1] at hw1
                exact ((H.mem_neighborFinset _ _).mp hw1).2 rfl
              · exact congrArg some heq
            · intro z hz
              by_cases hza : z = a
              · rw [hza]
                exact ⟨none, (H.mem_neighborFinset (some b) none).mpr (Or.inr rfl), rfl⟩
              · refine ⟨some z, (H.mem_neighborFinset (some b) (some z)).mpr
                  ⟨(G.mem_neighborFinset b z).mp hz, ?_⟩, rfl⟩
                intro hsym
                rcases mem_sym2_eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hza h2
                · exact hab_ne h1.symm
          rw [hbij, card_neighborFinset_eq_degree]; exact hdeg3 b
        · have hbij : (H.neighborFinset (some u)).card = (G.neighborFinset u).card := by
            refine card_bij (fun (w : Option V) _ => match w with | none => u | some z => z) ?_ ?_ ?_
            · rintro (_ | z) hw
              · exfalso
                rcases (H.mem_neighborFinset (some u) none).mp hw with rfl | rfl
                · exact hua rfl
                · exact hub rfl
              · exact (G.mem_neighborFinset u z).mpr ((H.mem_neighborFinset _ _).mp hw).1
            · rintro (_ | z1) hw1 (_ | z2) hw2 heq
              · rfl
              · exfalso; rcases (H.mem_neighborFinset (some u) none).mp hw1 with rfl | rfl
                · exact hua rfl
                · exact hub rfl
              · exfalso; rcases (H.mem_neighborFinset (some u) none).mp hw2 with rfl | rfl
                · exact hua rfl
                · exact hub rfl
              · exact congrArg some heq
            · intro z hz
              refine ⟨some z, (H.mem_neighborFinset (some u) (some z)).mpr
                ⟨(G.mem_neighborFinset u z).mp hz, ?_⟩, rfl⟩
              intro hsym
              rcases mem_sym2_eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hub h1
              · exact hua h1
          rw [hbij, card_neighborFinset_eq_degree]; exact hdeg3 u
  -- 2-connectivity of H
  have hblockH : ∀ (z : Option V) (S : Set (Option V)), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, H.Adj u v := by
    intro z S hzS ⟨u0, hu0S, hu0z⟩ ⟨v0, hv0S⟩
    cases z with
    | none =>
      let S' : Set V := {x | some x ∈ S}
      cases u0 with
      | none => exact (hu0z rfl).elim
      | some x0 =>
        cases v0 with
        | none => exact (hv0S hzS).elim
        | some y0 =>
          have hx0 : x0 ∈ S' := hu0S
          have hy0 : y0 ∉ S' := hv0S
          by_cases hS' : ∃ x1 ∈ S', x1 ≠ a
          · obtain ⟨x1, hx1, hx1a⟩ := hS'
            by_cases haS' : a ∈ S'
            · obtain ⟨u, huS', hua, v, hvS', huv⟩ := hblock a S' haS' ⟨x1, hx1, hx1a⟩ ⟨y0, hy0⟩
              refine ⟨some u, huS', Option.some_ne_none u, some v, hvS', huv, ?_⟩
              intro hsym
              rcases mem_sym2_eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
              · exact hvS' haS'
              · exact hua rfl
            · by_cases hbS' : b ∈ S'
              · by_cases hx1b : x1 = b
                · have hnb : ∃ w, G.Adj b w ∧ w ≠ a := by
                    have hpos : 0 < ((G.neighborFinset b).erase a).card := by
                      rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr hba),
                        card_neighborFinset_eq_degree]
                      have := hdeg3 b; omega
                    obtain ⟨w, hw⟩ := card_pos.mp hpos
                    exact ⟨w, (G.mem_neighborFinset b w).mp (mem_erase.mp hw).2, (mem_erase.mp hw).1⟩
                  obtain ⟨w, hbw, hwa⟩ := hnb
                  by_cases hwS' : w ∈ S'
                  · obtain ⟨u, huS', hub, v, hvS', huv⟩ :=
                      hblock b S' hbS' ⟨w, hwS', hbw.ne.symm⟩ ⟨a, haS'⟩
                    refine ⟨some u, huS', Option.some_ne_none u, some v, hvS', huv, ?_⟩
                    intro hsym
                    rcases mem_sym2_eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact hub rfl
                    · exact haS' huS'
                  · refine ⟨some b, hbS', Option.some_ne_none b, some w, hwS', hbw, ?_⟩
                    intro hsym
                    rcases mem_sym2_eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨h1, _⟩
                    · exact hwa rfl
                    · exact hab_ne h1.symm
                · obtain ⟨u, huS', hub, v, hvS', huv⟩ := hblock b S' hbS' ⟨x1, hx1, hx1b⟩ ⟨a, haS'⟩
                  refine ⟨some u, huS', Option.some_ne_none u, some v, hvS', huv, ?_⟩
                  intro hsym
                  rcases mem_sym2_eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hub rfl
                  · exact haS' huS'
              · -- Neither a nor b is in S'! Any crossing edge from S' avoids s(b, a)!
                have hpos : 0 < (G.neighborFinset x1).card := by
                  rw [card_neighborFinset_eq_degree]; have := hdeg3 x1; omega
                obtain ⟨w, hw⟩ := card_pos.mp hpos
                have hx1w : G.Adj x1 w := (G.mem_neighborFinset x1 w).mp hw
                by_cases hwS' : w ∈ S'
                · obtain ⟨u, huS', _, v, hvS', huv⟩ :=
                    hblock x1 S' hx1 ⟨w, hwS', hx1w.ne.symm⟩ ⟨y0, hy0⟩
                  refine ⟨some u, huS', Option.some_ne_none u, some v, hvS', huv, ?_⟩
                  intro hsym
                  rcases mem_sym2_eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hbS' huS'
                  · exact haS' huS'
                · refine ⟨some x1, hx1, Option.some_ne_none x1, some w, hwS', hx1w, ?_⟩
                  intro hsym
                  rcases mem_sym2_eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hbS' hx1
                  · exact haS' hx1
          · -- Every element of S' equals a, so S' = {a}; pick a neighbor w of a with w ≠ b!
            have hxa : x0 = a := by
              by_contra hne; exact hS' ⟨x0, hx0, hne⟩
            have haS' : a ∈ S' := hxa ▸ hx0
            have hpos : 0 < ((G.neighborFinset a).erase b).card := by
              rw [card_erase_of_mem ((G.mem_neighborFinset a b).mpr hba.symm),
                card_neighborFinset_eq_degree]
              have := hdeg3 a; omega
            obtain ⟨w, hw⟩ := card_pos.mp hpos
            have hwb : w ≠ b := (mem_erase.mp hw).1
            have haw : G.Adj a w := (G.mem_neighborFinset a w).mp (mem_erase.mp hw).2
            have hw_notS' : w ∉ S' := fun hwS' => hS' ⟨w, hwS', haw.ne.symm⟩
            refine ⟨some a, haS', Option.some_ne_none a, some w, hw_notS', haw, ?_⟩
            intro hsym
            rcases mem_sym2_eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hab_ne h1
            · exact hwb h2
    | some z0 =>
      let S' : Set V := {x | some x ∈ S}
      by_cases hex_u : ∃ x ∈ S', x ≠ z0
      · by_cases hex_v : ∃ y, y ∉ S'
        · obtain ⟨u, huS', huz, v, hvS', huv⟩ := hblock z0 S' hzS hex_u hex_v
          by_cases hba_eq : s(u, v) = s(b, a)
          · have hu_ab : u = a ∨ u = b := by
              rcases mem_sym2_eq_iff.mp hba_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inr rfl
              · exact Or.inl rfl
            have hv_ab : v = a ∨ v = b := by
              rcases mem_sym2_eq_iff.mp hba_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            by_cases hnoneS : none ∈ S
            · exact ⟨none, hnoneS, (Option.some_ne_none z0).symm, some v, hvS', hv_ab⟩
            · exact ⟨some u, huS', fun h => huz (Option.some.inj h), none, hnoneS, hu_ab⟩
          · exact ⟨some u, huS', fun h => huz (Option.some.inj h), some v, hvS', huv, hba_eq⟩
        · -- Every some y is in S, so v0 = none ∉ S!
          have hv0_none : v0 = none := by
            cases v0 with
            | none => rfl
            | some y => exact (hex_v ⟨y, hv0S⟩).elim
          subst hv0_none
          by_cases hza : z0 = a
          · exact ⟨some b, by by_contra h; exact hex_v ⟨b, h⟩,
              fun h => hab_ne (hza.symm.trans (Option.some.inj h).symm), none, hv0S, Or.inr rfl⟩
          · exact ⟨some a, by by_contra h; exact hex_v ⟨a, h⟩,
              fun h => hza (Option.some.inj h).symm, none, hv0S, Or.inl rfl⟩
      · -- No some x ≠ some z0 is in S, so u0 = none ∈ S!
        have hu0_none : u0 = none := by
          cases u0 with
          | none => rfl
          | some x => exact (hex_u ⟨x, hu0S, fun h => hu0z (congrArg some h)⟩).elim
        subst hu0_none
        by_cases hza : z0 = a
        · exact ⟨none, hu0S, (Option.some_ne_none z0).symm, some b,
            fun h => hex_u ⟨b, h, fun heq => hab_ne (hza.symm.trans heq.symm)⟩, Or.inr rfl⟩
        · exact ⟨none, hu0S, (Option.some_ne_none z0).symm, some a,
            fun h => hex_u ⟨a, h, fun heq => hza heq.symm⟩, Or.inl rfl⟩
  -- Exact cycle lifting from H to G
  have hlift : ∀ (L : ℕ) (v : Option V) (c : H.Walk v v), c.IsCycle → c.length = L →
      ∃ (v' : V) (c' : G.Walk v' v'), c'.IsCycle ∧
        ((c'.length = L ∧ s(b, a) ∉ c'.edges) ∨ (c'.length + 1 = L ∧ s(b, a) ∈ c'.edges)) := by
    intro L v c hc hL
    have hadj_some : ∀ x y : V, H.Adj (some x) (some y) → G.Adj x y ∧ s(x, y) ≠ s(b, a) :=
      fun _ _ h => h
    by_cases hnone : none ∈ c.support
    · let c0 := c.rotate none hnone
      have hc0 : c0.IsCycle := hc.rotate hnone
      have hc0_len : c0.length = L := by rw [Walk.length_rotate, hL]
      cases hc0_eq : c0 with
      | nil => exact (hc0.ne_nil hc0_eq).elim
      | @cons _ u _ e1 p =>
        cases u with
        | none => exact (e1 : False).elim
        | some x =>
          have hp_path : p.IsPath := by
            rw [hc0_eq, Walk.isCycle_iff_isPath_tail_and_le_length] at hc0
            exact Walk.IsPath.mk' (by simpa using hc0.1.support_nodup)
          obtain ⟨y, q, e2, rfl, hq_not⟩ := walk_to_none_decomp p hp_path (Option.some_ne_none x)
          have hq_path : q.IsPath := by
            have hnd := hp_path.support_nodup
            rw [Walk.support_concat] at hnd
            exact Walk.IsPath.mk' (List.nodup_append.mp hnd).1
          have hq_len_ge1 : 1 ≤ q.length := by
            have h3 := hc0.three_le_length
            rw [hc0_eq, Walk.length_cons, Walk.length_concat] at h3
            omega
          have hxy_ne : x ≠ y := by
            intro hxy; subst hxy
            have : q = .nil := by
              cases q with
              | nil => rfl
              | cons hstep q' =>
                exfalso
                have hnd := hq_path.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (Walk.end_mem_support q')
            rw [this] at hq_len_ge1; simp at hq_len_ge1
          have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
            rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
            · exact (hxy_ne rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hxy_ne rfl).elim
          have hyx : G.Adj y x := by
            rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hba
            · exact hba.symm
          have hsym_yx : s(y, x) = s(b, a) := by
            rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · rw [Sym2.eq_swap]
          have hq_len_ge2 : 2 ≤ q.length := by
            by_contra hlt
            have hq1 : q.length = 1 := by omega
            cases q with
            | nil => simp at hq1
            | cons hstep q' =>
              cases q' with
              | nil =>
                have hbad := hstep.2
                rw [Sym2.eq_swap] at hbad
                exact hbad hsym_yx
              | cons _ _ => simp at hq1
          obtain ⟨qG, hqG_len, hqG_sup, _⟩ := unmap_walk hadj_some q hq_not rfl rfl
          let cG : G.Walk y y := .cons hyx qG
          have hcG_cyc : cG.IsCycle := by
            rw [Walk.isCycle_iff_isPath_tail_and_le_length]
            refine ⟨Walk.IsPath.mk' ?_, by simp [cG, hqG_len]; omega⟩
            have hnd : (qG.support.map some).Nodup := by
              rw [hqG_sup]; exact hq_path.support_nodup
            simpa [cG] using List.Nodup.of_map some hnd
          have hcG_len : cG.length + 1 = L := by
            rw [hc0_eq, Walk.length_cons, Walk.length_concat] at hc0_len
            simp [cG, hqG_len]; omega
          have hcG_mem : s(b, a) ∈ cG.edges := by
            simp only [cG, Walk.edges_cons, List.mem_cons]
            exact Or.inl hsym_yx.symm
          exact ⟨y, cG, hcG_cyc, Or.inr ⟨hcG_len, hcG_mem⟩⟩
    · cases v with
      | none => exact (hnone (Walk.start_mem_support c)).elim
      | some x =>
        obtain ⟨cG, hcG_len, hcG_sup, hcG_edg⟩ := unmap_walk hadj_some c hnone rfl rfl
        have hcG_cyc : cG.IsCycle := by
          rw [Walk.isCycle_iff_isPath_tail_and_le_length]
          refine ⟨Walk.IsPath.mk' ?_, by rw [hcG_len]; exact hc.three_le_length⟩
          have htail_eq : cG.tail.support = cG.support.tail := by
            cases cG with
            | nil => simp at hcG_len; have := hc.three_le_length; omega
            | cons _ _ => simp
          have hc_tail : c.support.tail.Nodup := by
            cases hc_eq : c with
            | nil => exact (hc.ne_nil hc_eq).elim
            | cons _ p' =>
              rw [hc_eq, Walk.isCycle_iff_isPath_tail_and_le_length] at hc
              simpa using hc.1.support_nodup
          have hnd : (cG.support.tail.map some).Nodup := by
            rw [List.map_tail, hcG_sup]
            exact hc_tail
          rw [htail_eq]
          exact List.Nodup.of_map some hnd
        exact ⟨x, cG, hcG_cyc, Or.inl ⟨hcG_len.trans hL, fun hm => hcG_edg _ hm rfl⟩⟩
  exact ⟨H, inferInstance, hdeg_none, hdeg_some, hnonadj_none, hblockH, hlift⟩

theorem order_ge7 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W)
    (hr2 : H.degree r = 2) (h3 : ∀ x : W, x ≠ r → 3 ≤ H.degree x)
    (hnonadj : ∀ x y : W, H.Adj r x → H.Adj r y → ¬ H.Adj x y)
    (hno4 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) :
    7 ≤ Fintype.card W :=
  order_ge7_of_nonadj_deg2 H r hr2 h3 hnonadj hno4

theorem order_ge11_bip {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W)
    (hr2 : H.degree r = 2) (h3 : ∀ x : W, x ≠ r → 3 ≤ H.degree x)
    (col : W → Bool) (hcol : ∀ u v : W, H.Adj u v → col u ≠ col v)
    (hno4 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) :
    11 ≤ Fintype.card W :=
  order_ge11_of_bipartite_deg2 H r hr2 h3 col hcol hno4

end W2SubdivEdge

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H2_R1

open SimpleGraph

/-- Bipartite subdivided branch: finite 2-connected bipartite `C₄, C₈, C₁₆`-free graph on at least
11 vertices with a degree-2 vertex `r` and every other vertex of degree at least 3, lifting the
target to `5 ≤ k`. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (r : W),
    H.degree r = 2 → (∀ x : W, x ≠ r → 3 ≤ H.degree x) →
    (∀ (z : W) (S : Set W), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, H.Adj u v) →
    (∃ col : W → Bool, ∀ u v : W, H.Adj u v → col u ≠ col v) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 16) →
    11 ≤ Fintype.card W →
    ∃ (k : ℕ) (v : W) (c : H.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Non-bipartite triangle-free subdivided branch: finite 2-connected non-bipartite
`C₃, C₄, C₈, C₁₆`-free graph on at least 7 vertices with a degree-2 vertex `r` and every other
vertex of degree at least 3, lifting the target to `5 ≤ k`. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (r : W),
    H.degree r = 2 → (∀ x : W, x ≠ r → 3 ≤ H.degree x) →
    (∀ (z : W) (S : Set W), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, H.Adj u v) →
    (¬ ∃ col : W → Bool, ∀ u v : W, H.Adj u v → col u ≠ col v) →
    (∀ x y z : W, H.Adj x y → H.Adj y z → ¬ H.Adj z x) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 16) →
    7 ≤ Fintype.card W →
    ∃ (k : ℕ) (v : W) (c : H.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Non-bipartite triangle-containing subdivided branch: finite 2-connected non-bipartite
`C₄, C₈, C₁₆`-free graph on at least 7 vertices containing a triangle, with a degree-2 vertex `r`
whose two neighbors are non-adjacent and every other vertex of degree at least 3, lifting the
target to `5 ≤ k`. -/
def H3 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (r : W),
    H.degree r = 2 → (∀ x : W, x ≠ r → 3 ≤ H.degree x) →
    (∀ x y : W, H.Adj r x → H.Adj r y → ¬ H.Adj x y) →
    (∀ (z : W) (S : Set W), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, H.Adj u v) →
    (¬ ∃ col : W → Bool, ∀ u v : W, H.Adj u v → col u ≠ col v) →
    (∃ x y z : W, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 16) →
    7 ≤ Fintype.card W →
    ∃ (k : ℕ) (v : W) (c : H.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2.H2 := by
  intro hH1 hH2 hH3 V G _ _ a b hba hmin hblock _hnonbip
  classical
  by_cases hgoal : ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧
      ((c.length = 2 ^ k ∧ s(b, a) ∉ c.edges) ∨ (c.length + 1 = 2 ^ k ∧ s(b, a) ∈ c.edges))
  · exact hgoal
  · exfalso
    obtain ⟨H, instH, hr2, h3, hnonadj, hblockH, hlift⟩ :=
      W2SubdivEdge.exists_subdiv_graph G a b hba hmin hblock
    let _ := instH
    have hnopow : ∀ (k : ℕ) (v : Option V) (c : H.Walk v v),
        2 ≤ k → c.IsCycle → c.length ≠ 2 ^ k := by
      intro k v c hk hc hlen
      obtain ⟨v', c', hc', hcase⟩ := hlift (2 ^ k) v c hc hlen
      exact hgoal ⟨k, v', c', hk, hc', hcase⟩
    have hno4 : ¬ ∃ (v : Option V) (w : H.Walk v v), w.IsCycle ∧ w.length = 4 := by
      rintro ⟨v, w, hw, hl⟩; exact hnopow 2 v w le_rfl hw hl
    have hno8 : ¬ ∃ (v : Option V) (w : H.Walk v v), w.IsCycle ∧ w.length = 8 := by
      rintro ⟨v, w, hw, hl⟩; exact hnopow 3 v w (by decide) hw hl
    have hno16 : ¬ ∃ (v : Option V) (w : H.Walk v v), w.IsCycle ∧ w.length = 16 := by
      rintro ⟨v, w, hw, hl⟩; exact hnopow 4 v w (by decide) hw hl
    by_cases hbip : ∃ col : Option V → Bool, ∀ u v : Option V, H.Adj u v → col u ≠ col v
    · obtain ⟨col, hcol⟩ := hbip
      have h11 : 11 ≤ Fintype.card (Option V) :=
        W2SubdivEdge.order_ge11_bip H none hr2 h3 col hcol hno4
      obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
        hH1 (Option V) H none hr2 h3 hblockH ⟨col, hcol⟩ hno4 hno8 hno16 h11
      exact hnopow k v c (by omega) hc hlen
    · have h7 : 7 ≤ Fintype.card (Option V) :=
        W2SubdivEdge.order_ge7 H none hr2 h3 hnonadj hno4
      by_cases htri : ∃ x y z : Option V, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x
      · obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
          hH3 (Option V) H none hr2 h3 hnonadj hblockH hbip htri hno4 hno8 hno16 h7
        exact hnopow k v c (by omega) hc hlen
      · have hnotri : ∀ x y z : Option V, H.Adj x y → H.Adj y z → ¬ H.Adj z x :=
          fun x y z e1 e2 e3 => htri ⟨x, y, z, e1, e2, e3⟩
        obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
          hH2 (Option V) H none hr2 h3 hblockH hbip hnotri hno4 hno8 hno16 h7
        exact hnopow k v c (by omega) hc hlen

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H2_R1
