import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Structural Atlas Split for Adjacent Triangles (`H1.R1`)

Splits `H1` (cubic graphs avoiding `C4, C8, C16` with two adjacent triangles have `>= 30` vertices)
into four disjoint symmetry-broken root configurations:
- `H1`: `AdjA` (9v, shared external neighbor across the two triangles)
- `H2`: `AdjB1` (13v, disjoint external neighbors sharing a second-layer neighbor on one triangle)
- `H3`: `AdjB3a` (18v, disjoint second layer with a sibling triangle edge)
- `H4`: `AdjB2`, `AdjB3b`, or `AdjB3c` (remaining disjoint-external-neighbor configurations)

Credit: @animeinc
-/

/- Symmetry-breaking root embedding lemmas for cubic C4, C8, C16-free graphs
containing a triangle. -/

namespace W3TriGlue

open SimpleGraph Finset

private def MatchesPat {V : Type*} (G : SimpleGraph V) (k : Nat)
    (edges non_edges : List (Nat × Nat)) : Prop :=
  ∃ f : Nat → V,
    (∀ ⦃i j⦄, i < k → j < k → f i = f j → i = j) ∧
    (∀ e ∈ edges, G.Adj (f e.1) (f e.2)) ∧
    (∀ e ∈ non_edges, ¬ G.Adj (f e.1) (f e.2))

/- Cycle-walk bridge: from Walk.IsCycle avoidance to List-ring avoidance -/

private theorem exists_walk_of_isChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (r : List V), (u :: r).IsChain G.Adj →
      ∃ p : G.Walk u ((u :: r).getLast (List.cons_ne_nil u r)),
        p.support = u :: r ∧ p.length = r.length
  | u, [], _ => ⟨.nil, rfl, rfl⟩
  | u, x :: xs, hch => by
    obtain ⟨hux, hrest⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨p, hsup, hlen⟩ := exists_walk_of_isChain x xs hrest
    refine ⟨.cons hux p, ?_, ?_⟩
    · simpa using hsup
    · simpa using hlen

theorem ring_of_walk_no4816 {V : Type*} {G : SimpleGraph V}
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) :
    ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False := by
  intro l hlen hnd hch hclose
  cases l with
  | nil => simp at hlen
  | cons v t =>
    cases t with
    | nil => simp at hlen
    | cons x t1 =>
      cases t1 with
      | nil => simp at hlen
      | cons y zs =>
        obtain ⟨hvx, hch'⟩ := List.isChain_cons_cons.mp hch
        obtain ⟨q, hqsup, hqlen⟩ := exists_walk_of_isChain x (y :: zs) hch'
        let w : V := (x :: y :: zs).getLast (List.cons_ne_nil x (y :: zs))
        have hwv : G.Adj w v := by
          simpa [w] using hclose (List.cons_ne_nil v (x :: y :: zs))
        let p : G.Walk v w := .cons hvx q
        have hpsup : p.support = v :: x :: y :: zs := congrArg (v :: ·) hqsup
        have hppath : p.IsPath := SimpleGraph.Walk.IsPath.mk' (hpsup ▸ hnd)
        have hprpath : p.reverse.IsPath := hppath.reverse
        have hnotmem : s(v, w) ∉ p.reverse.edges := by
          intro hmem
          have hmem' : s(v, w) ∈ p.edges := by
            simpa [SimpleGraph.Walk.edges_reverse] using hmem
          have hpedges : p.edges = s(v, x) :: q.edges := rfl
          rw [hpedges] at hmem'
          rcases List.mem_cons.mp hmem' with heq | hqmem
          · rcases Sym2.eq_iff.mp heq with ⟨_, hwx⟩ | ⟨hvx', _⟩
            · have hwmem : w ∈ y :: zs := by
                have hgl : w = (y :: zs).getLast (List.cons_ne_nil y zs) := rfl
                rw [hgl]
                exact List.getLast_mem (List.cons_ne_nil y zs)
              have hxnd : x ∉ y :: zs := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
              exact hxnd (hwx ▸ hwmem)
            · exact hvx.ne hvx'
          · have hv_in_q : v ∈ q.support :=
              SimpleGraph.Walk.fst_mem_support_of_mem_edges q hqmem
            rw [hqsup] at hv_in_q
            exact (List.nodup_cons.mp hnd).1 hv_in_q
        let c : G.Walk v v := .cons hwv.symm p.reverse
        have hc_edges : c.edges.Nodup :=
          List.nodup_cons.mpr ⟨hnotmem, hprpath.isTrail.edges_nodup⟩
        have hc_ne : c ≠ .nil := by
          intro hnil
          change SimpleGraph.Walk.cons hwv.symm p.reverse = .nil at hnil
          cases hnil
        have hc_sup : c.support.tail.Nodup := by
          simpa [c] using hprpath.support_nodup
        have hc : c.IsCycle :=
          { edges_nodup := hc_edges, ne_nil := hc_ne, support_nodup := hc_sup }
        have hclen : c.length = (v :: x :: y :: zs).length := by
          have hpl : p.length = (y :: zs).length + 1 := congrArg (· + 1) hqlen
          simp only [c, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse, hpl,
            List.length_cons]
        have hbad := hcyc v c hc
        rw [hclen] at hbad
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
        rcases hlen with h4 | h8 | h16
        · exact hbad.1 h4
        · exact hbad.2.1 h8
        · exact hbad.2.2 h16

/- Generic helpers for MatchesPat, cubic graphs, and C4 / C8 exclusion -/

private theorem mk_MatchesPat {V : Type*} {G : SimpleGraph V}
    (v0 : V) (vs : List V) (k : Nat) (edges non_edges : List (Nat × Nat))
    (hlen : vs.length = k) (hnd : vs.Nodup)
    (he : ∀ e ∈ edges, G.Adj (vs[e.1]?.getD v0) (vs[e.2]?.getD v0))
    (hx : ∀ e ∈ non_edges, ¬ G.Adj (vs[e.1]?.getD v0) (vs[e.2]?.getD v0)) :
    MatchesPat G k edges non_edges := by
  refine ⟨fun i => vs[i]?.getD v0, ?_, he, hx⟩
  intro i j hi hj eq
  dsimp only at eq
  have hi' : i < vs.length := by omega
  have hj' : j < vs.length := by omega
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at eq
  dsimp only [Option.getD_some] at eq
  exact (List.Nodup.getElem_inj_iff hnd).mp eq

private theorem no_C4 {V : Type*} {G : SimpleGraph V}
    (hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False)
    {v0 v1 v2 v3 : V}
    (hnd : ([v0, v1, v2, v3] : List V).Nodup)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h30 : G.Adj v3 v0) :
    False := by
  apply hno [v0, v1, v2, v3] (by simp) hnd
  · simp [h01, h12, h23]
  · intro _; simpa using h30

private theorem no_C8 {V : Type*} {G : SimpleGraph V}
    (hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False)
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0) :
    False := by
  apply hno [v0, v1, v2, v3, v4, v5, v6, v7] (by simp) hnd
  · simp [h01, h12, h23, h34, h45, h56, h67]
  · intro _; simpa using h70

private theorem exists_third_neighbor {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hcub : ∀ v : V, G.degree v = 3)
    {u v1 v2 : V} (h1 : G.Adj u v1) (h2 : G.Adj u v2) (hne : v1 ≠ v2) :
    ∃ w : V, G.Adj u w ∧ w ≠ v1 ∧ w ≠ v2 := by
  classical
  have hsub : ({v1, v2} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hc2 : ({v1, v2} : Finset V).card = 2 := Finset.card_pair hne
  have hcu : (G.neighborFinset u).card = 3 := by
    rw [card_neighborFinset_eq_degree, hcub u]
  have hpos : 0 < (G.neighborFinset u \ {v1, v2}).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcu, hc2]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  simp only [mem_sdiff, mem_neighborFinset, mem_insert, mem_singleton, not_or] at hw
  exact ⟨w, hw.1, hw.2.1, hw.2.2⟩

private theorem exists_two_other_neighbors {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hcub : ∀ v : V, G.degree v = 3)
    {u v1 : V} (h1 : G.Adj u v1) :
    ∃ w1 w2 : V, G.Adj u w1 ∧ G.Adj u w2 ∧ w1 ≠ v1 ∧ w2 ≠ v1 ∧ w1 ≠ w2 := by
  classical
  have hsub : ({v1} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    rw [mem_singleton.mp hx, mem_neighborFinset]
    exact h1
  have hcu : (G.neighborFinset u).card = 3 := by
    rw [card_neighborFinset_eq_degree, hcub u]
  have hpos : 0 < (G.neighborFinset u \ {v1}).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcu, Finset.card_singleton]
    omega
  obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hpos
  simp only [mem_sdiff, mem_neighborFinset, mem_singleton] at hw1
  obtain ⟨w2, hw2, h21, h22⟩ := exists_third_neighbor hcub h1 hw1.1 (Ne.symm hw1.2)
  exact ⟨w1, w2, hw1.1, hw2, hw1.2, h21, h22.symm⟩

private theorem neighbor_eq_of_three {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hcub : ∀ v : V, G.degree v = 3)
    {u v1 v2 v3 w : V}
    (h1 : G.Adj u v1) (h2 : G.Adj u v2) (h3 : G.Adj u v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hw : G.Adj u w) :
    w = v1 ∨ w = v2 ∨ w = v3 := by
  classical
  have hsub : ({v1, v2, v3} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hc3 : ({v1, v2, v3} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hcu : (G.neighborFinset u).card = 3 := by
    rw [card_neighborFinset_eq_degree, hcub u]
  have heq : ({v1, v2, v3} : Finset V) = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : w ∈ ({v1, v2, v3} : Finset V) := by
    rw [heq, mem_neighborFinset]
    exact hw
  simpa only [mem_insert, mem_singleton] using hmem

private theorem not_adj_of_three {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hcub : ∀ v : V, G.degree v = 3)
    {u v1 v2 v3 w : V}
    (h1 : G.Adj u v1) (h2 : G.Adj u v2) (h3 : G.Adj u v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hw1 : w ≠ v1) (hw2 : w ≠ v2) (hw3 : w ≠ v3) :
    ¬ G.Adj u w := by
  intro hadj
  rcases neighbor_eq_of_three hcub h1 h2 h3 h12 h13 h23 hadj with rfl | rfl | rfl
  · exact hw1 rfl
  · exact hw2 rfl
  · exact hw3 rfl

private theorem tri_ext_ne {V : Type*} {G : SimpleGraph V}
    (hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False)
    {a b c u : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hau : G.Adj a u) (hbu : G.Adj b u) (huc : u ≠ c) : False := by
  apply no_C4 hno (v0 := a) (v1 := c) (v2 := b) (v3 := u)
  · simp [hca.ne.symm, hab.ne, hau.ne, hbc.ne.symm, huc.symm, hbu.ne]
  · exact hca.symm
  · exact hbc.symm
  · exact hbu
  · exact hau.symm

private theorem tri_ext_not_adj {V : Type*} {G : SimpleGraph V}
    (hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False)
    {a b c u v : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hau : G.Adj a u) (hbv : G.Adj b v)
    (hub : u ≠ b) (huc : u ≠ c) (hva : v ≠ a) (hvc : v ≠ c) :
    u ≠ v ∧ ¬ G.Adj u v := by
  have huv : u ≠ v := by
    intro h
    subst h
    exact tri_ext_ne hno hab hbc hca hau hbv huc
  refine ⟨huv, ?_⟩
  intro hadj
  apply no_C4 hno (v0 := a) (v1 := u) (v2 := v) (v3 := b)
  · simp [hau.ne, hva.symm, hab.ne, huv, hub, hbv.ne.symm]
  · exact hau
  · exact hadj
  · exact hbv.symm
  · exact hab.symm

private theorem nodup_of_perm_count {V : Type*} {l1 l2 : List V}
    (hperm : l1.Perm l2) (hnd : l2.Nodup) : l1.Nodup :=
  hperm.nodup_iff.mpr hnd

private theorem not_mem_of_perm {V : Type*} {l1 l2 : List V} {x : V}
    (hperm : l1.Perm l2) (h : x ∉ l2) : x ∉ l1 :=
  fun hx => h (hperm.mem_iff.mp hx)

private theorem nodup_pair_of_ne {V : Type*} {x y : V} (h : x ≠ y) :
    ([x, y] : List V).Nodup := by
  simp [h]

/- Theorem 1: Adjacent triangles -/

private theorem adj_tri_no_cross_edge {V : Type*} {G : SimpleGraph V}
    (hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False)
    {a b c x y z u v : V}
    (_hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (_hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hax : G.Adj a x) (hbu : G.Adj b u) (hyv : G.Adj y v)
    (hnd : ([c, a, x, z, y, v, u, b] : List V).Nodup) :
    ¬ G.Adj u v := by
  intro huv
  exact no_C8 hno hnd hca hax hzx.symm hyz.symm hyv huv.symm hbu.symm hbc

private theorem mk_AdjA {V : Type*} {G : SimpleGraph V}
    (hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False)
    {a b c x y z p4 p5 p9 : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hax : G.Adj a x) (hb4 : G.Adj b p4) (hc5 : G.Adj c p5)
    (hy4 : G.Adj y p4) (hz9 : G.Adj z p9)
    (hnd6 : ([a, b, c, x, y, z] : List V).Nodup)
    (h4out : p4 ∉ ([a, b, c, x, y, z] : List V))
    (h5out : p5 ∉ ([a, b, c, x, y, z] : List V))
    (h9out : p9 ∉ ([a, b, c, x, y, z] : List V))
    (h45 : p4 ≠ p5) (h49 : p4 ≠ p9) :
    MatchesPat G 9
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,4),(7,8)]
      [(5,8)] := by
  have h59 : p5 ≠ p9 := by
    intro heq
    subst heq
    have hnd8 : ([a, b, p4, y, x, z, p5, c] : List V).Nodup := by
      have hnd6' : ([a, b, y, x, z, c] : List V).Nodup := by
        apply nodup_of_perm_count _ hnd6
        classical
        rw [List.perm_iff_count]
        intro v
        simp only [List.count_cons, List.count_nil]
        ring
      have hp : ([a, b, p4, y, x, z, p5, c] : List V).Perm ([p4, p5] ++ [a, b, c, x, y, z]) := by
        classical
        rw [List.perm_iff_count]
        intro v
        simp only [List.count_append, List.count_cons, List.count_nil]
        ring
      apply nodup_of_perm_count hp
      rw [List.nodup_append]
      refine ⟨nodup_pair_of_ne h45, hnd6, ?_⟩
      intro u hu w hw he
      subst he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact h4out hw
      · exact h5out hw
    exact no_C8 hno hnd8 hab hb4 hy4.symm hxy.symm hzx.symm hz9 hc5.symm hca
  have hnd9 : ([a, b, c, x, p4, p5, y, z, p9] : List V).Nodup := by
    have hp : ([a, b, c, x, p4, p5, y, z, p9] : List V).Perm ([p4, p5, p9] ++ [a, b, c, x, y, z]) := by
      classical
      rw [List.perm_iff_count]
      intro v
      simp only [List.count_append, List.count_cons, List.count_nil]
      ring
    apply nodup_of_perm_count hp
    rw [List.nodup_append]
    refine ⟨by simp [h45, h49, h59], hnd6, ?_⟩
    intro u hu w hw he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact h4out hw
    · exact h5out hw
    · exact h9out hw
  have hno59 : ¬ G.Adj p5 p9 := by
    have hnd8 : ([b, a, x, y, z, p9, p5, c] : List V).Nodup := by
      have hp : ([b, a, x, y, z, p9, p5, c] : List V).Perm ([p5, p9] ++ [a, b, c, x, y, z]) := by
        classical
        rw [List.perm_iff_count]
        intro v
        simp only [List.count_append, List.count_cons, List.count_nil]
        ring
      apply nodup_of_perm_count hp
      rw [List.nodup_append]
      refine ⟨nodup_pair_of_ne h59, hnd6, ?_⟩
      intro u hu w hw he
      subst he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact h5out hw
      · exact h9out hw
    exact adj_tri_no_cross_edge hno hca.symm hbc.symm hab.symm hzx.symm hyz.symm hxy.symm hax hc5 hz9 hnd8
  apply mk_MatchesPat a [a, b, c, x, p4, p5, y, z, p9] 9 _ _ rfl hnd9
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨hab, hbc, hca, hxy, hyz, hzx, hax, hb4, hc5, hy4, hz9⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact hno59

private structure AdjBase {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] where
  hcub : ∀ v : V, G.degree v = 3
  hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
    (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False
  a : V
  b : V
  c : V
  x : V
  y : V
  z : V
  p4 : V
  p5 : V
  p8 : V
  p9 : V
  q4a : V
  q4b : V
  q5a : V
  q5b : V
  q8a : V
  q8b : V
  q9a : V
  q9b : V
  hab : G.Adj a b
  hbc : G.Adj b c
  hca : G.Adj c a
  hxy : G.Adj x y
  hyz : G.Adj y z
  hzx : G.Adj z x
  hax : G.Adj a x
  hb4 : G.Adj b p4
  hc5 : G.Adj c p5
  hy8 : G.Adj y p8
  hz9 : G.Adj z p9
  h4a : G.Adj p4 q4a
  h4b : G.Adj p4 q4b
  h5a : G.Adj p5 q5a
  h5b : G.Adj p5 q5b
  h8a : G.Adj p8 q8a
  h8b : G.Adj p8 q8b
  h9a : G.Adj p9 q9a
  h9b : G.Adj p9 q9b
  hnd10 : ([a, b, c, x, p4, p5, y, z, p8, p9] : List V).Nodup
  hn48 : ¬ G.Adj p4 p8
  hn49 : ¬ G.Adj p4 p9
  hn58 : ¬ G.Adj p5 p8
  hn59 : ¬ G.Adj p5 p9
  hq4ne : q4a ≠ q4b
  hq5ne : q5a ≠ q5b
  hq8ne : q8a ≠ q8b
  hq9ne : q9a ≠ q9b
  hq4a_out : q4a ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V)
  hq4b_out : q4b ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V)
  hq5a_out : q5a ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V)
  hq5b_out : q5b ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V)
  hq8a_out : q8a ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V)
  hq8b_out : q8b ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V)
  hq9a_out : q9a ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V)
  hq9b_out : q9b ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V)

namespace AdjBase

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private def vs10 (B : AdjBase G) : List V :=
  [B.a, B.b, B.c, B.x, B.p4, B.p5, B.y, B.z, B.p8, B.p9]

private def swap_bc (B : AdjBase G) : AdjBase G := by
  have hp : ([B.a, B.c, B.b, B.x, B.p5, B.p4, B.y, B.z, B.p8, B.p9] : List V).Perm
      [B.a, B.b, B.c, B.x, B.p4, B.p5, B.y, B.z, B.p8, B.p9] := by
    classical
    rw [List.perm_iff_count]
    intro v
    simp only [List.count_cons, List.count_nil]
    ring
  exact {
    hcub := B.hcub, hno := B.hno
    a := B.a, b := B.c, c := B.b, x := B.x, y := B.y, z := B.z
    p4 := B.p5, p5 := B.p4, p8 := B.p8, p9 := B.p9
    q4a := B.q5a, q4b := B.q5b, q5a := B.q4a, q5b := B.q4b
    q8a := B.q8a, q8b := B.q8b, q9a := B.q9a, q9b := B.q9b
    hab := B.hca.symm, hbc := B.hbc.symm, hca := B.hab.symm
    hxy := B.hxy, hyz := B.hyz, hzx := B.hzx, hax := B.hax
    hb4 := B.hc5, hc5 := B.hb4, hy8 := B.hy8, hz9 := B.hz9
    h4a := B.h5a, h4b := B.h5b, h5a := B.h4a, h5b := B.h4b
    h8a := B.h8a, h8b := B.h8b, h9a := B.h9a, h9b := B.h9b
    hnd10 := nodup_of_perm_count hp B.hnd10
    hn48 := B.hn58, hn49 := B.hn59, hn58 := B.hn48, hn59 := B.hn49
    hq4ne := B.hq5ne, hq5ne := B.hq4ne, hq8ne := B.hq8ne, hq9ne := B.hq9ne
    hq4a_out := not_mem_of_perm hp B.hq5a_out
    hq4b_out := not_mem_of_perm hp B.hq5b_out
    hq5a_out := not_mem_of_perm hp B.hq4a_out
    hq5b_out := not_mem_of_perm hp B.hq4b_out
    hq8a_out := not_mem_of_perm hp B.hq8a_out
    hq8b_out := not_mem_of_perm hp B.hq8b_out
    hq9a_out := not_mem_of_perm hp B.hq9a_out
    hq9b_out := not_mem_of_perm hp B.hq9b_out
  }

private def swap_yz (B : AdjBase G) : AdjBase G := by
  have hp : ([B.a, B.b, B.c, B.x, B.p4, B.p5, B.z, B.y, B.p9, B.p8] : List V).Perm
      [B.a, B.b, B.c, B.x, B.p4, B.p5, B.y, B.z, B.p8, B.p9] := by
    classical
    rw [List.perm_iff_count]
    intro v
    simp only [List.count_cons, List.count_nil]
    ring
  exact {
    hcub := B.hcub, hno := B.hno
    a := B.a, b := B.b, c := B.c, x := B.x, y := B.z, z := B.y
    p4 := B.p4, p5 := B.p5, p8 := B.p9, p9 := B.p8
    q4a := B.q4a, q4b := B.q4b, q5a := B.q5a, q5b := B.q5b
    q8a := B.q9a, q8b := B.q9b, q9a := B.q8a, q9b := B.q8b
    hab := B.hab, hbc := B.hbc, hca := B.hca
    hxy := B.hzx.symm, hyz := B.hyz.symm, hzx := B.hxy.symm, hax := B.hax
    hb4 := B.hb4, hc5 := B.hc5, hy8 := B.hz9, hz9 := B.hy8
    h4a := B.h4a, h4b := B.h4b, h5a := B.h5a, h5b := B.h5b
    h8a := B.h9a, h8b := B.h9b, h9a := B.h8a, h9b := B.h8b
    hnd10 := nodup_of_perm_count hp B.hnd10
    hn48 := B.hn49, hn49 := B.hn48, hn58 := B.hn59, hn59 := B.hn58
    hq4ne := B.hq4ne, hq5ne := B.hq5ne, hq8ne := B.hq9ne, hq9ne := B.hq8ne
    hq4a_out := not_mem_of_perm hp B.hq4a_out
    hq4b_out := not_mem_of_perm hp B.hq4b_out
    hq5a_out := not_mem_of_perm hp B.hq5a_out
    hq5b_out := not_mem_of_perm hp B.hq5b_out
    hq8a_out := not_mem_of_perm hp B.hq9a_out
    hq8b_out := not_mem_of_perm hp B.hq9b_out
    hq9a_out := not_mem_of_perm hp B.hq8a_out
    hq9b_out := not_mem_of_perm hp B.hq8b_out
  }

private def swap_tri (B : AdjBase G) : AdjBase G := by
  have hp : ([B.x, B.y, B.z, B.a, B.p8, B.p9, B.b, B.c, B.p4, B.p5] : List V).Perm
      [B.a, B.b, B.c, B.x, B.p4, B.p5, B.y, B.z, B.p8, B.p9] := by
    classical
    rw [List.perm_iff_count]
    intro v
    simp only [List.count_cons, List.count_nil]
    ring
  exact {
    hcub := B.hcub, hno := B.hno
    a := B.x, b := B.y, c := B.z, x := B.a, y := B.b, z := B.c
    p4 := B.p8, p5 := B.p9, p8 := B.p4, p9 := B.p5
    q4a := B.q8a, q4b := B.q8b, q5a := B.q9a, q5b := B.q9b
    q8a := B.q4a, q8b := B.q4b, q9a := B.q5a, q9b := B.q5b
    hab := B.hxy, hbc := B.hyz, hca := B.hzx
    hxy := B.hab, hyz := B.hbc, hzx := B.hca, hax := B.hax.symm
    hb4 := B.hy8, hc5 := B.hz9, hy8 := B.hb4, hz9 := B.hc5
    h4a := B.h8a, h4b := B.h8b, h5a := B.h9a, h5b := B.h9b
    h8a := B.h4a, h8b := B.h4b, h9a := B.h5a, h9b := B.h5b
    hnd10 := nodup_of_perm_count hp B.hnd10
    hn48 := fun h => B.hn48 h.symm
    hn49 := fun h => B.hn58 h.symm
    hn58 := fun h => B.hn49 h.symm
    hn59 := fun h => B.hn59 h.symm
    hq4ne := B.hq8ne, hq5ne := B.hq9ne, hq8ne := B.hq4ne, hq9ne := B.hq5ne
    hq4a_out := not_mem_of_perm hp B.hq8a_out
    hq4b_out := not_mem_of_perm hp B.hq8b_out
    hq5a_out := not_mem_of_perm hp B.hq9a_out
    hq5b_out := not_mem_of_perm hp B.hq9b_out
    hq8a_out := not_mem_of_perm hp B.hq4a_out
    hq8b_out := not_mem_of_perm hp B.hq4b_out
    hq9a_out := not_mem_of_perm hp B.hq5a_out
    hq9b_out := not_mem_of_perm hp B.hq5b_out
  }

private def swap_q4 (B : AdjBase G) : AdjBase G :=
  { B with
    q4a := B.q4b, q4b := B.q4a
    h4a := B.h4b, h4b := B.h4a
    hq4ne := B.hq4ne.symm
    hq4a_out := B.hq4b_out, hq4b_out := B.hq4a_out }

private def swap_q5 (B : AdjBase G) : AdjBase G :=
  { B with
    q5a := B.q5b, q5b := B.q5a
    h5a := B.h5b, h5b := B.h5a
    hq5ne := B.hq5ne.symm
    hq5a_out := B.hq5b_out, hq5b_out := B.hq5a_out }

private def swap_q8 (B : AdjBase G) : AdjBase G :=
  { B with
    q8a := B.q8b, q8b := B.q8a
    h8a := B.h8b, h8b := B.h8a
    hq8ne := B.hq8ne.symm
    hq8a_out := B.hq8b_out, hq8b_out := B.hq8a_out }

private theorem p4_ne_p5 (B : AdjBase G) : B.p4 ≠ B.p5 := by
  have h := B.hnd10
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  exact h.2.2.2.2.1.1

private theorem p4_ne_p8 (B : AdjBase G) : B.p4 ≠ B.p8 := by
  have h := B.hnd10
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  exact h.2.2.2.2.1.2.2.2.1

private theorem not_adj_p5_of_ne (B : AdjBase G) {w : V}
    (hw_out : w ∉ B.vs10) (hw5a : w ≠ B.q5a) (hw5b : w ≠ B.q5b) :
    ¬ G.Adj B.p5 w := by
  have hc_ne_a : B.c ≠ B.q5a := fun he => B.hq5a_out (by simp [he])
  have hc_ne_b : B.c ≠ B.q5b := fun he => B.hq5b_out (by simp [he])
  have hw_ne_c : w ≠ B.c := fun he => hw_out (by simp [vs10, he])
  exact not_adj_of_three B.hcub B.hc5.symm B.h5a B.h5b hc_ne_a hc_ne_b B.hq5ne hw_ne_c hw5a hw5b

private theorem mk_AdjB1 (B : AdjBase G) (heq : B.q4a = B.q5a) :
    MatchesPat G 13
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,10),(5,12)]
      [(4,8),(4,9),(5,8),(5,9),(5,11)] := by
  have h5_not_4b : ¬ G.Adj B.p5 B.q4b := by
    intro hadj
    have h45 := B.p4_ne_p5
    have hp4_ne_4a : B.p4 ≠ B.q4a := fun h => B.hq4a_out (by simp [h])
    have hp4_ne_4b : B.p4 ≠ B.q4b := fun h => B.hq4b_out (by simp [h])
    have hp5_ne_4a : B.p5 ≠ B.q4a := fun h => B.hq4a_out (by simp [h])
    have hp5_ne_4b : B.p5 ≠ B.q4b := fun h => B.hq4b_out (by simp [h])
    apply no_C4 B.hno (v0 := B.p4) (v1 := B.q4a) (v2 := B.p5) (v3 := B.q4b)
    · simp [hp4_ne_4a, h45, hp4_ne_4b, hp5_ne_4a.symm, B.hq4ne, hp5_ne_4b]
    · exact B.h4a
    · exact (heq ▸ B.h5a).symm
    · exact hadj
    · exact B.h4b.symm
  have h4b_ne_5b : B.q4b ≠ B.q5b := by
    intro h
    exact h5_not_4b (h ▸ B.h5b)
  have h4a_ne_5b : B.q4a ≠ B.q5b := heq ▸ B.hq5ne
  have hnd13 : (B.vs10 ++ [B.q4a, B.q4b, B.q5b]).Nodup := by
    rw [List.nodup_append]
    refine ⟨B.hnd10, by simp [B.hq4ne, h4a_ne_5b, h4b_ne_5b], ?_⟩
    intro u hu w hw he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact B.hq4a_out hu
    · exact B.hq4b_out hu
    · exact B.hq5b_out hu
  apply mk_MatchesPat B.a (B.vs10 ++ [B.q4a, B.q4b, B.q5b]) 13 _ _ rfl hnd13
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hab, B.hbc, B.hca, B.hxy, B.hyz, B.hzx, B.hax, B.hb4, B.hc5, B.hy8, B.hz9,
      B.h4a, B.h4b, heq ▸ B.h5a, B.h5b⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hn48, B.hn49, B.hn58, B.hn59, h5_not_4b⟩

private theorem mk_AdjB2 (B : AdjBase G) (heq : B.q4a = B.q8a)
    (h4a5a : B.q4a ≠ B.q5a) (h4a5b : B.q4a ≠ B.q5b)
    (h4b5a : B.q4b ≠ B.q5a) (h4b5b : B.q4b ≠ B.q5b) :
    MatchesPat G 14
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,10)]
      [(4,8),(4,9),(5,8),(5,9),(5,10),(5,11),(8,11)] := by
  have h5_not_4a : ¬ G.Adj B.p5 B.q4a := B.not_adj_p5_of_ne B.hq4a_out h4a5a h4a5b
  have h5_not_4b : ¬ G.Adj B.p5 B.q4b := B.not_adj_p5_of_ne B.hq4b_out h4b5a h4b5b
  have h8_not_4b : ¬ G.Adj B.p8 B.q4b := by
    intro hadj
    have h48 := B.p4_ne_p8
    have hp4_ne_4a : B.p4 ≠ B.q4a := fun h => B.hq4a_out (by simp [h])
    have hp4_ne_4b : B.p4 ≠ B.q4b := fun h => B.hq4b_out (by simp [h])
    have hp8_ne_4a : B.p8 ≠ B.q4a := fun h => B.hq4a_out (by simp [h])
    have hp8_ne_4b : B.p8 ≠ B.q4b := fun h => B.hq4b_out (by simp [h])
    apply no_C4 B.hno (v0 := B.p4) (v1 := B.q4a) (v2 := B.p8) (v3 := B.q4b)
    · simp [hp4_ne_4a, h48, hp4_ne_4b, hp8_ne_4a.symm, B.hq4ne, hp8_ne_4b]
    · exact B.h4a
    · exact (heq ▸ B.h8a).symm
    · exact hadj
    · exact B.h4b.symm
  have hnd14 : (B.vs10 ++ [B.q4a, B.q4b, B.q5a, B.q5b]).Nodup := by
    rw [List.nodup_append]
    refine ⟨B.hnd10, by simp [B.hq4ne, B.hq5ne, h4a5a, h4a5b, h4b5a, h4b5b], ?_⟩
    intro u hu w hw he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact B.hq4a_out hu
    · exact B.hq4b_out hu
    · exact B.hq5a_out hu
    · exact B.hq5b_out hu
  apply mk_MatchesPat B.a (B.vs10 ++ [B.q4a, B.q4b, B.q5a, B.q5b]) 14 _ _ rfl hnd14
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hab, B.hbc, B.hca, B.hxy, B.hyz, B.hzx, B.hax, B.hb4, B.hc5, B.hy8, B.hz9,
      B.h4a, B.h4b, B.h5a, B.h5b, heq ▸ B.h8a⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hn48, B.hn49, B.hn58, B.hn59, h5_not_4a, h5_not_4b, h8_not_4b⟩

private theorem mk_AdjB3a (B : AdjBase G)
    (hndq : ([B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b] : List V).Nodup)
    (h1011 : G.Adj B.q4a B.q4b) :
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,11)]
      [(4,8),(4,9),(5,8),(5,9)] := by
  have hnd18 : (B.vs10 ++ [B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b]).Nodup := by
    rw [List.nodup_append]
    refine ⟨B.hnd10, hndq, ?_⟩
    intro u hu w hw he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact B.hq4a_out hu
    · exact B.hq4b_out hu
    · exact B.hq5a_out hu
    · exact B.hq5b_out hu
    · exact B.hq8a_out hu
    · exact B.hq8b_out hu
    · exact B.hq9a_out hu
    · exact B.hq9b_out hu
  apply mk_MatchesPat B.a (B.vs10 ++ [B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b])
    18 _ _ rfl hnd18
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hab, B.hbc, B.hca, B.hxy, B.hyz, B.hzx, B.hax, B.hb4, B.hc5, B.hy8, B.hz9,
      B.h4a, B.h4b, B.h5a, B.h5b, B.h8a, B.h8b, B.h9a, B.h9b, h1011⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hn48, B.hn49, B.hn58, B.hn59⟩

private theorem mk_AdjB3b (B : AdjBase G)
    (hndq : ([B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b] : List V).Nodup)
    (hn4 : ¬ G.Adj B.q4a B.q4b) (hn5 : ¬ G.Adj B.q5a B.q5b)
    (hn8 : ¬ G.Adj B.q8a B.q8b) (hn9 : ¬ G.Adj B.q9a B.q9b)
    (h1012 : G.Adj B.q4a B.q5a) :
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,12)]
      [(4,8),(4,9),(5,8),(5,9),(10,11),(12,13),(14,15),(16,17)] := by
  have hnd18 : (B.vs10 ++ [B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b]).Nodup := by
    rw [List.nodup_append]
    refine ⟨B.hnd10, hndq, ?_⟩
    intro u hu w hw he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact B.hq4a_out hu
    · exact B.hq4b_out hu
    · exact B.hq5a_out hu
    · exact B.hq5b_out hu
    · exact B.hq8a_out hu
    · exact B.hq8b_out hu
    · exact B.hq9a_out hu
    · exact B.hq9b_out hu
  apply mk_MatchesPat B.a (B.vs10 ++ [B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b])
    18 _ _ rfl hnd18
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hab, B.hbc, B.hca, B.hxy, B.hyz, B.hzx, B.hax, B.hb4, B.hc5, B.hy8, B.hz9,
      B.h4a, B.h4b, B.h5a, B.h5b, B.h8a, B.h8b, B.h9a, B.h9b, h1012⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hn48, B.hn49, B.hn58, B.hn59, hn4, hn5, hn8, hn9⟩

private theorem mk_AdjB3c (B : AdjBase G)
    (hndq : ([B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b] : List V).Nodup)
    (hn4 : ¬ G.Adj B.q4a B.q4b) (hn5 : ¬ G.Adj B.q5a B.q5b)
    (hn8 : ¬ G.Adj B.q8a B.q8b) (hn9 : ¬ G.Adj B.q9a B.q9b)
    (h4a5a : ¬ G.Adj B.q4a B.q5a) (h4a5b : ¬ G.Adj B.q4a B.q5b)
    (h4b5a : ¬ G.Adj B.q4b B.q5a) (h4b5b : ¬ G.Adj B.q4b B.q5b)
    (h8a9a : ¬ G.Adj B.q8a B.q9a) (h8a9b : ¬ G.Adj B.q8a B.q9b)
    (h8b9a : ¬ G.Adj B.q8b B.q9a) (h8b9b : ¬ G.Adj B.q8b B.q9b) :
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17)]
      [(4,8),(4,9),(5,8),(5,9),(10,11),(10,12),(10,13),(11,12),(11,13),(12,13),(14,15),(14,16),(14,17),(15,16),(15,17),(16,17)] := by
  have hnd18 : (B.vs10 ++ [B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b]).Nodup := by
    rw [List.nodup_append]
    refine ⟨B.hnd10, hndq, ?_⟩
    intro u hu w hw he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact B.hq4a_out hu
    · exact B.hq4b_out hu
    · exact B.hq5a_out hu
    · exact B.hq5b_out hu
    · exact B.hq8a_out hu
    · exact B.hq8b_out hu
    · exact B.hq9a_out hu
    · exact B.hq9b_out hu
  apply mk_MatchesPat B.a (B.vs10 ++ [B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b])
    18 _ _ rfl hnd18
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hab, B.hbc, B.hca, B.hxy, B.hyz, B.hzx, B.hax, B.hb4, B.hc5, B.hy8, B.hz9,
      B.h4a, B.h4b, B.h5a, B.h5b, B.h8a, B.h8b, B.h9a, B.h9b⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs10, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hn48, B.hn49, B.hn58, B.hn59,
      hn4, h4a5a, h4a5b, h4b5a, h4b5b, hn5,
      hn8, h8a9a, h8a9b, h8b9a, h8b9b, hn9⟩

private theorem solve_B1_pair (B : AdjBase G)
    (h : B.q4a = B.q5a ∨ B.q4a = B.q5b ∨ B.q4b = B.q5a ∨ B.q4b = B.q5b) :
    MatchesPat G 13
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,10),(5,12)]
      [(4,8),(4,9),(5,8),(5,9),(5,11)] := by
  rcases h with h | h | h | h
  · exact B.mk_AdjB1 h
  · exact B.swap_q5.mk_AdjB1 h
  · exact B.swap_q4.mk_AdjB1 h
  · exact B.swap_q4.swap_q5.mk_AdjB1 h

private theorem solve_B2_pair (B : AdjBase G)
    (h4a5a : B.q4a ≠ B.q5a) (h4a5b : B.q4a ≠ B.q5b)
    (h4b5a : B.q4b ≠ B.q5a) (h4b5b : B.q4b ≠ B.q5b)
    (h : B.q4a = B.q8a ∨ B.q4a = B.q8b ∨ B.q4b = B.q8a ∨ B.q4b = B.q8b) :
    MatchesPat G 14
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,10)]
      [(4,8),(4,9),(5,8),(5,9),(5,10),(5,11),(8,11)] := by
  rcases h with h | h | h | h
  · exact B.mk_AdjB2 h h4a5a h4a5b h4b5a h4b5b
  · exact B.swap_q8.mk_AdjB2 h h4a5a h4a5b h4b5a h4b5b
  · exact B.swap_q4.mk_AdjB2 h h4b5a h4b5b h4a5a h4a5b
  · exact B.swap_q4.swap_q8.mk_AdjB2 h h4b5a h4b5b h4a5a h4a5b

private theorem solve_B3b_pair (B : AdjBase G)
    (hndq : ([B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b] : List V).Nodup)
    (hn4 : ¬ G.Adj B.q4a B.q4b) (hn5 : ¬ G.Adj B.q5a B.q5b)
    (hn8 : ¬ G.Adj B.q8a B.q8b) (hn9 : ¬ G.Adj B.q9a B.q9b)
    (h : G.Adj B.q4a B.q5a ∨ G.Adj B.q4a B.q5b ∨ G.Adj B.q4b B.q5a ∨ G.Adj B.q4b B.q5b) :
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,12)]
      [(4,8),(4,9),(5,8),(5,9),(10,11),(12,13),(14,15),(16,17)] := by
  have hpq4 : ([B.q4b, B.q4a, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hpq5 : ([B.q4a, B.q4b, B.q5b, B.q5a, B.q8a, B.q8b, B.q9a, B.q9b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hpq45 : ([B.q4b, B.q4a, B.q5b, B.q5a, B.q8a, B.q8b, B.q9a, B.q9b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  rcases h with h | h | h | h
  · exact B.mk_AdjB3b hndq hn4 hn5 hn8 hn9 h
  · exact B.swap_q5.mk_AdjB3b hpq5 hn4 (fun e => hn5 e.symm) hn8 hn9 h
  · exact B.swap_q4.mk_AdjB3b hpq4 (fun e => hn4 e.symm) hn5 hn8 hn9 h
  · exact B.swap_q4.swap_q5.mk_AdjB3b hpq45 (fun e => hn4 e.symm) (fun e => hn5 e.symm) hn8 hn9 h

private theorem solve (B : AdjBase G) :
    MatchesPat G 13
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,10),(5,12)]
      [(4,8),(4,9),(5,8),(5,9),(5,11)] ∨
    MatchesPat G 14
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,10)]
      [(4,8),(4,9),(5,8),(5,9),(5,10),(5,11),(8,11)] ∨
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,11)]
      [(4,8),(4,9),(5,8),(5,9)] ∨
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,12)]
      [(4,8),(4,9),(5,8),(5,9),(10,11),(12,13),(14,15),(16,17)] ∨
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17)]
      [(4,8),(4,9),(5,8),(5,9),(10,11),(10,12),(10,13),(11,12),(11,13),(12,13),(14,15),(14,16),(14,17),(15,16),(15,17),(16,17)] := by
  by_cases h45 : B.q4a = B.q5a ∨ B.q4a = B.q5b ∨ B.q4b = B.q5a ∨ B.q4b = B.q5b
  · exact Or.inl (B.solve_B1_pair h45)
  by_cases h89 : B.q8a = B.q9a ∨ B.q8a = B.q9b ∨ B.q8b = B.q9a ∨ B.q8b = B.q9b
  · exact Or.inl (B.swap_tri.solve_B1_pair h89)
  push Not at h45 h89
  obtain ⟨h4a5a, h4a5b, h4b5a, h4b5b⟩ := h45
  obtain ⟨h8a9a, h8a9b, h8b9a, h8b9b⟩ := h89
  by_cases h48 : B.q4a = B.q8a ∨ B.q4a = B.q8b ∨ B.q4b = B.q8a ∨ B.q4b = B.q8b
  · exact Or.inr (Or.inl (B.solve_B2_pair h4a5a h4a5b h4b5a h4b5b h48))
  by_cases h49 : B.q4a = B.q9a ∨ B.q4a = B.q9b ∨ B.q4b = B.q9a ∨ B.q4b = B.q9b
  · exact Or.inr (Or.inl (B.swap_yz.solve_B2_pair h4a5a h4a5b h4b5a h4b5b h49))
  by_cases h58 : B.q5a = B.q8a ∨ B.q5a = B.q8b ∨ B.q5b = B.q8a ∨ B.q5b = B.q8b
  · exact Or.inr (Or.inl (B.swap_bc.solve_B2_pair h4a5a.symm h4b5a.symm h4a5b.symm h4b5b.symm h58))
  by_cases h59 : B.q5a = B.q9a ∨ B.q5a = B.q9b ∨ B.q5b = B.q9a ∨ B.q5b = B.q9b
  · exact Or.inr (Or.inl (B.swap_bc.swap_yz.solve_B2_pair h4a5a.symm h4b5a.symm h4a5b.symm h4b5b.symm h59))
  push Not at h48 h49 h58 h59
  obtain ⟨h4a8a, h4a8b, h4b8a, h4b8b⟩ := h48
  obtain ⟨h4a9a, h4a9b, h4b9a, h4b9b⟩ := h49
  obtain ⟨h5a8a, h5a8b, h5b8a, h5b8b⟩ := h58
  obtain ⟨h5a9a, h5a9b, h5b9a, h5b9b⟩ := h59
  have hndq : ([B.q4a, B.q4b, B.q5a, B.q5b, B.q8a, B.q8b, B.q9a, B.q9b] : List V).Nodup := by
    simp [B.hq4ne, B.hq5ne, B.hq8ne, B.hq9ne,
      h4a5a, h4a5b, h4b5a, h4b5b, h8a9a, h8a9b, h8b9a, h8b9b,
      h4a8a, h4a8b, h4b8a, h4b8b, h4a9a, h4a9b, h4b9a, h4b9b,
      h5a8a, h5a8b, h5b8a, h5b8b, h5a9a, h5a9b, h5b9a, h5b9b]
  have hndq_bc : ([B.q5a, B.q5b, B.q4a, B.q4b, B.q8a, B.q8b, B.q9a, B.q9b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hndq_tri : ([B.q8a, B.q8b, B.q9a, B.q9b, B.q4a, B.q4b, B.q5a, B.q5b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hndq_tri_bc : ([B.q9a, B.q9b, B.q8a, B.q8b, B.q4a, B.q4b, B.q5a, B.q5b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  by_cases ha4 : G.Adj B.q4a B.q4b
  · exact Or.inr (Or.inr (Or.inl (B.mk_AdjB3a hndq ha4)))
  by_cases ha5 : G.Adj B.q5a B.q5b
  · exact Or.inr (Or.inr (Or.inl (B.swap_bc.mk_AdjB3a hndq_bc ha5)))
  by_cases ha8 : G.Adj B.q8a B.q8b
  · exact Or.inr (Or.inr (Or.inl (B.swap_tri.mk_AdjB3a hndq_tri ha8)))
  by_cases ha9 : G.Adj B.q9a B.q9b
  · exact Or.inr (Or.inr (Or.inl (B.swap_tri.swap_bc.mk_AdjB3a hndq_tri_bc ha9)))
  by_cases he45 : G.Adj B.q4a B.q5a ∨ G.Adj B.q4a B.q5b ∨ G.Adj B.q4b B.q5a ∨ G.Adj B.q4b B.q5b
  · exact Or.inr (Or.inr (Or.inr (Or.inl (B.solve_B3b_pair hndq ha4 ha5 ha8 ha9 he45))))
  by_cases he89 : G.Adj B.q8a B.q9a ∨ G.Adj B.q8a B.q9b ∨ G.Adj B.q8b B.q9a ∨ G.Adj B.q8b B.q9b
  · exact Or.inr (Or.inr (Or.inr (Or.inl (B.swap_tri.solve_B3b_pair hndq_tri ha8 ha9 ha4 ha5 he89))))
  push Not at he45 he89
  exact Or.inr (Or.inr (Or.inr (Or.inr (B.mk_AdjB3c hndq ha4 ha5 ha8 ha9
    he45.1 he45.2.1 he45.2.2.1 he45.2.2.2
    he89.1 he89.2.1 he89.2.2.1 he89.2.2.2))))

end AdjBase

theorem exists_adj_tri_pattern {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hcub : ∀ v : V, G.degree v = 3)
    (hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False)
    (htri : ∃ a b c x y z : V,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
      G.Adj a x ∧ x ≠ b ∧ x ≠ c) :
    MatchesPat G 9
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,4),(7,8)]
      [(5,8)] ∨
    MatchesPat G 13
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,10),(5,12)]
      [(4,8),(4,9),(5,8),(5,9),(5,11)] ∨
    MatchesPat G 14
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,10)]
      [(4,8),(4,9),(5,8),(5,9),(5,10),(5,11),(8,11)] ∨
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,11)]
      [(4,8),(4,9),(5,8),(5,9)] ∨
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,12)]
      [(4,8),(4,9),(5,8),(5,9),(10,11),(12,13),(14,15),(16,17)] ∨
    MatchesPat G 18
      [(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17)]
      [(4,8),(4,9),(5,8),(5,9),(10,11),(10,12),(10,13),(11,12),(11,13),(12,13),(14,15),(14,16),(14,17),(15,16),(15,17),(16,17)] := by
  obtain ⟨a, b, c, x, y, z, hab, hbc, hca, hxy, hyz, hzx, hax, hxb, hxc⟩ := htri
  have hnbx : ¬ G.Adj b x := fun h => tri_ext_ne hno hab hbc hca hax h hxc
  have hncx : ¬ G.Adj c x := fun h => tri_ext_ne hno hca.symm hbc.symm hab.symm hax h hxb
  have hya : y ≠ a := by
    intro h
    subst h
    rcases neighbor_eq_of_three hcub hab hca.symm hax hbc.ne hxb.symm hxc.symm hyz with rfl | rfl | rfl
    · exact hnbx hzx
    · exact hncx hzx
    · exact hzx.ne rfl
  have hza : z ≠ a := by
    intro h
    subst h
    rcases neighbor_eq_of_three hcub hab hca.symm hax hbc.ne hxb.symm hxc.symm hyz.symm with rfl | rfl | rfl
    · exact hnbx hxy.symm
    · exact hncx hxy.symm
    · exact hxy.ne rfl
  have hyb : y ≠ b := fun h => hnbx (h ▸ hxy.symm)
  have hyc : y ≠ c := fun h => hncx (h ▸ hxy.symm)
  have hzb : z ≠ b := fun h => hnbx (h ▸ hzx)
  have hzc : z ≠ c := fun h => hncx (h ▸ hzx)
  have hnd6 : ([a, b, c, x, y, z] : List V).Nodup := by
    simp [hab.ne, hca.ne.symm, hax.ne, hya.symm, hza.symm,
      hbc.ne, hxb.symm, hyb.symm, hzb.symm,
      hxc.symm, hyc.symm, hzc.symm,
      hxy.ne, hzx.ne.symm, hyz.ne]
  obtain ⟨p4, hb4, h4a, h4c⟩ := exists_third_neighbor hcub hab.symm hbc hca.ne.symm
  obtain ⟨p5, hc5, h5a, h5b⟩ := exists_third_neighbor hcub hca hbc.symm hab.ne
  obtain ⟨p8, hy8, h8x, h8z⟩ := exists_third_neighbor hcub hxy.symm hyz hzx.ne.symm
  obtain ⟨p9, hz9, h9x, h9y⟩ := exists_third_neighbor hcub hzx hyz.symm hxy.ne
  have ⟨h45, hn45⟩ := tri_ext_not_adj hno hbc hca hab hb4 hc5 h4c h4a h5b h5a
  have ⟨hx4, hnx4⟩ := tri_ext_not_adj hno hab hbc hca hax hb4 hxb hxc h4a h4c
  have ⟨hx5, hnx5⟩ := tri_ext_not_adj hno hca.symm hbc.symm hab.symm hax hc5 hxc hxb h5a h5b
  have ⟨h89, hn89⟩ := tri_ext_not_adj hno hyz hzx hxy hy8 hz9 h8z h8x h9y h9x
  have ⟨ha8, hna8⟩ := tri_ext_not_adj hno hxy hyz hzx hax.symm hy8 hya.symm hza.symm h8x h8z
  have ⟨ha9, hna9⟩ := tri_ext_not_adj hno hzx.symm hyz.symm hxy.symm hax.symm hz9 hza.symm hya.symm h9x h9y
  have h4out : p4 ∉ ([a, b, c, x, y, z] : List V) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨h4a, hb4.ne.symm, h4c, hx4.symm, ?_, ?_⟩
    · intro h; subst h
      exact no_C4 hno (by simp [hab.ne, hyb.symm, hax.ne, hya.symm, hxb.symm, hxy.ne.symm])
        hab hb4 hxy.symm hax.symm
    · intro h; subst h
      exact no_C4 hno (by simp [hab.ne, hzb.symm, hax.ne, hza.symm, hxb.symm, hzx.ne])
        hab hb4 hzx hax.symm
  have h5out : p5 ∉ ([a, b, c, x, y, z] : List V) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨h5a, h5b, hc5.ne.symm, hx5.symm, ?_, ?_⟩
    · intro h; subst h
      exact no_C4 hno (by simp [hca.ne.symm, hyc.symm, hax.ne, hya.symm, hxc.symm, hxy.ne.symm])
        hca.symm hc5 hxy.symm hax.symm
    · intro h; subst h
      exact no_C4 hno (by simp [hca.ne.symm, hzc.symm, hax.ne, hza.symm, hxc.symm, hzx.ne])
        hca.symm hc5 hzx hax.symm
  have h8out : p8 ∉ ([a, b, c, x, y, z] : List V) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨ha8.symm, ?_, ?_, h8x, hy8.ne.symm, h8z⟩
    · intro h; subst h
      exact no_C4 hno (by simp [hab.ne, hyb.symm, hax.ne, hya.symm, hxb.symm, hxy.ne.symm])
        hab hy8.symm hxy.symm hax.symm
    · intro h; subst h
      exact no_C4 hno (by simp [hca.ne.symm, hyc.symm, hax.ne, hya.symm, hxc.symm, hxy.ne.symm])
        hca.symm hy8.symm hxy.symm hax.symm
  have h9out : p9 ∉ ([a, b, c, x, y, z] : List V) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨ha9.symm, ?_, ?_, h9x, h9y, hz9.ne.symm⟩
    · intro h; subst h
      exact no_C4 hno (by simp [hab.ne, hzb.symm, hax.ne, hza.symm, hxb.symm, hzx.ne])
        hab hz9.symm hzx hax.symm
    · intro h; subst h
      exact no_C4 hno (by simp [hca.ne.symm, hzc.symm, hax.ne, hza.symm, hxc.symm, hzx.ne])
        hca.symm hz9.symm hzx hax.symm
  have hnd6_bc : ([a, c, b, x, y, z] : List V).Nodup := by
    apply nodup_of_perm_count _ hnd6
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hnd6_yz : ([a, b, c, x, z, y] : List V).Nodup := by
    apply nodup_of_perm_count _ hnd6
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hnd6_bcyz : ([a, c, b, x, z, y] : List V).Nodup := by
    apply nodup_of_perm_count _ hnd6
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hp_bc : ([a, c, b, x, y, z] : List V).Perm [a, b, c, x, y, z] := by
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hp_yz : ([a, b, c, x, z, y] : List V).Perm [a, b, c, x, y, z] := by
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hp_bcyz : ([a, c, b, x, z, y] : List V).Perm [a, b, c, x, y, z] := by
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  by_cases h48 : p4 = p8
  · exact Or.inl (mk_AdjA hno hab hbc hca hxy hyz hzx hax hb4 hc5 (h48 ▸ hy8) hz9
      hnd6 h4out h5out h9out h45 (h48 ▸ h89))
  by_cases h49 : p4 = p9
  · exact Or.inl (mk_AdjA hno hab hbc hca hzx.symm hyz.symm hxy.symm hax hb4 hc5 (h49 ▸ hz9) hy8
      hnd6_yz (not_mem_of_perm hp_yz h4out) (not_mem_of_perm hp_yz h5out)
      (not_mem_of_perm hp_yz h8out) h45 (h49 ▸ h89.symm))
  by_cases h58 : p5 = p8
  · exact Or.inl (mk_AdjA hno hca.symm hbc.symm hab.symm hxy hyz hzx hax hc5 hb4 (h58 ▸ hy8) hz9
      hnd6_bc (not_mem_of_perm hp_bc h5out) (not_mem_of_perm hp_bc h4out)
      (not_mem_of_perm hp_bc h9out) h45.symm (h58 ▸ h89))
  by_cases h59 : p5 = p9
  · exact Or.inl (mk_AdjA hno hca.symm hbc.symm hab.symm hzx.symm hyz.symm hxy.symm hax
      hc5 hb4 (h59 ▸ hz9) hy8
      hnd6_bcyz (not_mem_of_perm hp_bcyz h5out) (not_mem_of_perm hp_bcyz h4out)
      (not_mem_of_perm hp_bcyz h8out) h45.symm (h59 ▸ h89.symm))
  have hnd10 : ([a, b, c, x, p4, p5, y, z, p8, p9] : List V).Nodup := by
    have hp : ([a, b, c, x, p4, p5, y, z, p8, p9] : List V).Perm
        ([p4, p5, p8, p9] ++ [a, b, c, x, y, z]) := by
      classical
      rw [List.perm_iff_count]; intro v; simp only [List.count_append, List.count_cons, List.count_nil]; ring
    apply nodup_of_perm_count hp
    rw [List.nodup_append]
    refine ⟨by simp [h45, h48, h49, h58, h59, h89], hnd6, ?_⟩
    intro u hu w hw he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact h4out hw
    · exact h5out hw
    · exact h8out hw
    · exact h9out hw
  have mk_nd8 : ∀ {u v : V}, u ∉ ([a, b, c, x, y, z] : List V) →
      v ∉ ([a, b, c, x, y, z] : List V) → u ≠ v →
      ([c, a, x, z, y, v, u, b] : List V).Nodup := by
    intro u v hu hv huv
    have hp : ([c, a, x, z, y, v, u, b] : List V).Perm ([u, v] ++ [a, b, c, x, y, z]) := by
      classical
      rw [List.perm_iff_count]; intro w; simp only [List.count_append, List.count_cons, List.count_nil]; ring
    apply nodup_of_perm_count hp
    rw [List.nodup_append]
    refine ⟨nodup_pair_of_ne huv, hnd6, ?_⟩
    intro r hr s hs he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hu hs
    · exact hv hs
  have hn48 : ¬ G.Adj p4 p8 :=
    adj_tri_no_cross_edge hno hab hbc hca hxy hyz hzx hax hb4 hy8 (mk_nd8 h4out h8out h48)
  have hn49 : ¬ G.Adj p4 p9 := by
    have hnd8 : ([c, a, x, y, z, p9, p4, b] : List V).Nodup := by
      have hp : ([c, a, x, y, z, p9, p4, b] : List V).Perm [c, a, x, z, y, p9, p4, b] := by
        classical
        rw [List.perm_iff_count]; intro w; simp only [List.count_cons, List.count_nil]; ring
      exact nodup_of_perm_count hp (mk_nd8 h4out h9out h49)
    exact adj_tri_no_cross_edge hno hab hbc hca hzx.symm hyz.symm hxy.symm hax hb4 hz9 hnd8
  have hn58 : ¬ G.Adj p5 p8 := by
    have hnd8 : ([b, a, x, z, y, p8, p5, c] : List V).Nodup := by
      have hp : ([b, a, x, z, y, p8, p5, c] : List V).Perm [c, a, x, z, y, p8, p5, b] := by
        classical
        rw [List.perm_iff_count]; intro w; simp only [List.count_cons, List.count_nil]; ring
      exact nodup_of_perm_count hp (mk_nd8 h5out h8out h58)
    exact adj_tri_no_cross_edge hno hca.symm hbc.symm hab.symm hxy hyz hzx hax hc5 hy8 hnd8
  have hn59 : ¬ G.Adj p5 p9 := by
    have hnd8 : ([b, a, x, y, z, p9, p5, c] : List V).Nodup := by
      have hp : ([b, a, x, y, z, p9, p5, c] : List V).Perm [c, a, x, z, y, p9, p5, b] := by
        classical
        rw [List.perm_iff_count]; intro w; simp only [List.count_cons, List.count_nil]; ring
      exact nodup_of_perm_count hp (mk_nd8 h5out h9out h59)
    exact adj_tri_no_cross_edge hno hca.symm hbc.symm hab.symm hzx.symm hyz.symm hxy.symm hax hc5 hz9 hnd8
  obtain ⟨q4a, q4b, h4a_adj, h4b_adj, hq4a_b, hq4b_b, hq4ne⟩ := exists_two_other_neighbors hcub hb4.symm
  obtain ⟨q5a, q5b, h5a_adj, h5b_adj, hq5a_c, hq5b_c, hq5ne⟩ := exists_two_other_neighbors hcub hc5.symm
  obtain ⟨q8a, q8b, h8a_adj, h8b_adj, hq8a_y, hq8b_y, hq8ne⟩ := exists_two_other_neighbors hcub hy8.symm
  obtain ⟨q9a, q9b, h9a_adj, h9b_adj, hq9a_z, hq9b_z, hq9ne⟩ := exists_two_other_neighbors hcub hz9.symm
  have not_adj_core : ∀ (u : V), u ∉ ([a, b, c, x, y, z] : List V) →
      ∀ (w : V), G.Adj u w →
        (w = a → False) ∧ (w = x → False) ∧
        (w = b → u = p4) ∧ (w = c → u = p5) ∧
        (w = y → u = p8) ∧ (w = z → u = p9) := by
    intro u hu w huw
    have hu' := hu
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu'
    obtain ⟨hua, hub, huc, hux, huy, huz⟩ := hu'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; subst h
      rcases neighbor_eq_of_three hcub hab hca.symm hax hbc.ne hxb.symm hxc.symm huw.symm with rfl | rfl | rfl
      · exact hub rfl
      · exact huc rfl
      · exact hux rfl
    · intro h; subst h
      rcases neighbor_eq_of_three hcub hxy hzx.symm hax.symm hyz.ne hya hza huw.symm with rfl | rfl | rfl
      · exact huy rfl
      · exact huz rfl
      · exact hua rfl
    · intro h; subst h
      rcases neighbor_eq_of_three hcub hab.symm hbc hb4 hca.ne.symm h4a.symm h4c.symm huw.symm with rfl | rfl | rfl
      · exact (hua rfl).elim
      · exact (huc rfl).elim
      · rfl
    · intro h; subst h
      rcases neighbor_eq_of_three hcub hca hbc.symm hc5 hab.ne h5a.symm h5b.symm huw.symm with rfl | rfl | rfl
      · exact (hua rfl).elim
      · exact (hub rfl).elim
      · rfl
    · intro h; subst h
      rcases neighbor_eq_of_three hcub hxy.symm hyz hy8 hzx.ne.symm h8x.symm h8z.symm huw.symm with rfl | rfl | rfl
      · exact (hux rfl).elim
      · exact (huz rfl).elim
      · rfl
    · intro h; subst h
      rcases neighbor_eq_of_three hcub hzx hyz.symm hz9 hxy.ne h9x.symm h9y.symm huw.symm with rfl | rfl | rfl
      · exact (hux rfl).elim
      · exact (huy rfl).elim
      · rfl
  have out_of_p4 : ∀ w, G.Adj p4 w → w ≠ b → w ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V) := by
    intro w hpw hwb
    have hcore := not_adj_core p4 h4out w hpw
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hcore.1, hwb, fun h => h45 (hcore.2.2.2.1 h), hcore.2.1, hpw.ne.symm,
      fun h => hn45 (h ▸ hpw), fun h => h48 (hcore.2.2.2.2.1 h),
      fun h => h49 (hcore.2.2.2.2.2 h), fun h => hn48 (h ▸ hpw), fun h => hn49 (h ▸ hpw)⟩
  have out_of_p5 : ∀ w, G.Adj p5 w → w ≠ c → w ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V) := by
    intro w hpw hwc
    have hcore := not_adj_core p5 h5out w hpw
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hcore.1, fun h => h45.symm (hcore.2.2.1 h), hwc, hcore.2.1,
      fun h => hn45 (h ▸ hpw.symm), hpw.ne.symm, fun h => h58 (hcore.2.2.2.2.1 h),
      fun h => h59 (hcore.2.2.2.2.2 h), fun h => hn58 (h ▸ hpw), fun h => hn59 (h ▸ hpw)⟩
  have out_of_p8 : ∀ w, G.Adj p8 w → w ≠ y → w ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V) := by
    intro w hpw hwy
    have hcore := not_adj_core p8 h8out w hpw
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hcore.1, fun h => (Ne.symm h48) (hcore.2.2.1 h), fun h => (Ne.symm h58) (hcore.2.2.2.1 h),
      hcore.2.1, fun h => hn48 (h ▸ hpw.symm), fun h => hn58 (h ▸ hpw.symm), hwy,
      fun h => h89 (hcore.2.2.2.2.2 h), hpw.ne.symm, fun h => hn89 (h ▸ hpw)⟩
  have out_of_p9 : ∀ w, G.Adj p9 w → w ≠ z → w ∉ ([a, b, c, x, p4, p5, y, z, p8, p9] : List V) := by
    intro w hpw hwz
    have hcore := not_adj_core p9 h9out w hpw
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hcore.1, fun h => (Ne.symm h49) (hcore.2.2.1 h), fun h => (Ne.symm h59) (hcore.2.2.2.1 h),
      hcore.2.1, fun h => hn49 (h ▸ hpw.symm), fun h => hn59 (h ▸ hpw.symm),
      fun h => h89.symm (hcore.2.2.2.2.1 h), hwz, fun h => hn89 (h ▸ hpw.symm), hpw.ne.symm⟩
  let B : AdjBase G := {
    hcub := hcub, hno := hno
    a := a, b := b, c := c, x := x, y := y, z := z
    p4 := p4, p5 := p5, p8 := p8, p9 := p9
    q4a := q4a, q4b := q4b, q5a := q5a, q5b := q5b
    q8a := q8a, q8b := q8b, q9a := q9a, q9b := q9b
    hab := hab, hbc := hbc, hca := hca
    hxy := hxy, hyz := hyz, hzx := hzx, hax := hax
    hb4 := hb4, hc5 := hc5, hy8 := hy8, hz9 := hz9
    h4a := h4a_adj, h4b := h4b_adj, h5a := h5a_adj, h5b := h5b_adj
    h8a := h8a_adj, h8b := h8b_adj, h9a := h9a_adj, h9b := h9b_adj
    hnd10 := hnd10
    hn48 := hn48, hn49 := hn49, hn58 := hn58, hn59 := hn59
    hq4ne := hq4ne, hq5ne := hq5ne, hq8ne := hq8ne, hq9ne := hq9ne
    hq4a_out := out_of_p4 q4a h4a_adj hq4a_b
    hq4b_out := out_of_p4 q4b h4b_adj hq4b_b
    hq5a_out := out_of_p5 q5a h5a_adj hq5a_c
    hq5b_out := out_of_p5 q5b h5b_adj hq5b_c
    hq8a_out := out_of_p8 q8a h8a_adj hq8a_y
    hq8b_out := out_of_p8 q8b h8b_adj hq8b_y
    hq9a_out := out_of_p9 q9a h9a_adj hq9a_z
    hq9b_out := out_of_p9 q9b h9b_adj hq9b_z
  }
  exact Or.inr B.solve

/- Theorem 2: Isolated triangle -/

end W3TriGlue

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 9 → j < 9 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,4),(7,8)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(5,8)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2)))) →
    30 ≤ Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,10),(5,12)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(4,8),(4,9),(5,8),(5,9),(5,11)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2)))) →
    30 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 18 → j < 18 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,11)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(4,8),(4,9),(5,8),(5,9)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2)))) →
    30 ≤ Fintype.card V

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 14 → j < 14 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,10)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(4,8),(4,9),(5,8),(5,9),(5,10),(5,11),(8,11)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2))) ∨
      (∃ f : Nat → V, (∀ ⦃i j⦄, i < 18 → j < 18 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17),(10,12)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(4,8),(4,9),(5,8),(5,9),(10,11),(12,13),(14,15),(16,17)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2))) ∨
      (∃ f : Nat → V, (∀ ⦃i j⦄, i < 18 → j < 18 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(3,6),(6,7),(7,3),(0,3),(1,4),(2,5),(6,8),(7,9),(4,10),(4,11),(5,12),(5,13),(8,14),(8,15),(9,16),(9,17)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(4,8),(4,9),(5,8),(5,9),(10,11),(10,12),(10,13),(11,12),(11,13),(12,13),(14,15),(14,16),(14,17),(15,16),(15,17),(16,17)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2)))) →
    30 ≤ Fintype.card V

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hcub hcyc htri
  have hno := W3TriGlue.ring_of_walk_no4816 hcyc
  rcases W3TriGlue.exists_adj_tri_pattern hcub hno htri with h0 | h1 | h2 | h3 | h4 | h5
  · exact hH1 V G hcub hcyc h0
  · exact hH2 V G hcub hcyc h1
  · exact hH4 V G hcub hcyc (Or.inl h2)
  · exact hH3 V G hcub hcyc h3
  · exact hH4 V G hcub hcyc (Or.inr (Or.inl h4))
  · exact hH4 V G hcub hcyc (Or.inr (Or.inr h5))

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H3_R1
