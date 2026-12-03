import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Structural Atlas Split for Isolated Triangles (`H2.R1`)

Splits `H2` (cubic graphs avoiding `C4, C8, C16` with an isolated triangle have `>= 30` vertices)
into four symmetry-broken root configurations:
- `H1`: `C1a` (9v, all three external legs share a common neighbor)
- `H2`: `C1b1` or `C1b2_hit9` (10v, two external legs share a neighbor and the third hits the local neighborhood)
- `H3`: `C1b2_miss9` (12v, two external legs share a neighbor and the third has two fresh neighbors)
- `H4`: `C2_iso_edge` or `C2_iso_indep` (12v, six pairwise distinct second-layer neighbors)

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


private structure IsoBase {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] where
  hcub : ∀ v : V, G.degree v = 3
  hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
    (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False
  a : V
  b : V
  c : V
  p3 : V
  p4 : V
  p5 : V
  q3a : V
  q3b : V
  q4a : V
  q4b : V
  q5a : V
  q5b : V
  hab : G.Adj a b
  hbc : G.Adj b c
  hca : G.Adj c a
  ha3 : G.Adj a p3
  hb4 : G.Adj b p4
  hc5 : G.Adj c p5
  h3a : G.Adj p3 q3a
  h3b : G.Adj p3 q3b
  h4a : G.Adj p4 q4a
  h4b : G.Adj p4 q4b
  h5a : G.Adj p5 q5a
  h5b : G.Adj p5 q5b
  hnd6 : ([a, b, c, p3, p4, p5] : List V).Nodup
  hq3ne : q3a ≠ q3b
  hq4ne : q4a ≠ q4b
  hq5ne : q5a ≠ q5b
  hq3a_out : q3a ∉ ([a, b, c, p3, p4, p5] : List V)
  hq3b_out : q3b ∉ ([a, b, c, p3, p4, p5] : List V)
  hq4a_out : q4a ∉ ([a, b, c, p3, p4, p5] : List V)
  hq4b_out : q4b ∉ ([a, b, c, p3, p4, p5] : List V)
  hq5a_out : q5a ∉ ([a, b, c, p3, p4, p5] : List V)
  hq5b_out : q5b ∉ ([a, b, c, p3, p4, p5] : List V)
  hn3ab : ¬ G.Adj q3a q3b
  hn4ab : ¬ G.Adj q4a q4b
  hn5ab : ¬ G.Adj q5a q5b

namespace IsoBase

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private def vs6 (B : IsoBase G) : List V := [B.a, B.b, B.c, B.p3, B.p4, B.p5]

private def swap01 (B : IsoBase G) : IsoBase G := by
  have hp : ([B.b, B.a, B.c, B.p4, B.p3, B.p5] : List V).Perm [B.a, B.b, B.c, B.p3, B.p4, B.p5] := by
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  exact {
    hcub := B.hcub, hno := B.hno
    a := B.b, b := B.a, c := B.c
    p3 := B.p4, p4 := B.p3, p5 := B.p5
    q3a := B.q4a, q3b := B.q4b, q4a := B.q3a, q4b := B.q3b, q5a := B.q5a, q5b := B.q5b
    hab := B.hab.symm, hbc := B.hca.symm, hca := B.hbc.symm
    ha3 := B.hb4, hb4 := B.ha3, hc5 := B.hc5
    h3a := B.h4a, h3b := B.h4b, h4a := B.h3a, h4b := B.h3b, h5a := B.h5a, h5b := B.h5b
    hnd6 := nodup_of_perm_count hp B.hnd6
    hq3ne := B.hq4ne, hq4ne := B.hq3ne, hq5ne := B.hq5ne
    hq3a_out := not_mem_of_perm hp B.hq4a_out
    hq3b_out := not_mem_of_perm hp B.hq4b_out
    hq4a_out := not_mem_of_perm hp B.hq3a_out
    hq4b_out := not_mem_of_perm hp B.hq3b_out
    hq5a_out := not_mem_of_perm hp B.hq5a_out
    hq5b_out := not_mem_of_perm hp B.hq5b_out
    hn3ab := B.hn4ab, hn4ab := B.hn3ab, hn5ab := B.hn5ab
  }

private def rot (B : IsoBase G) : IsoBase G := by
  have hp : ([B.b, B.c, B.a, B.p4, B.p5, B.p3] : List V).Perm [B.a, B.b, B.c, B.p3, B.p4, B.p5] := by
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  exact {
    hcub := B.hcub, hno := B.hno
    a := B.b, b := B.c, c := B.a
    p3 := B.p4, p4 := B.p5, p5 := B.p3
    q3a := B.q4a, q3b := B.q4b, q4a := B.q5a, q4b := B.q5b, q5a := B.q3a, q5b := B.q3b
    hab := B.hbc, hbc := B.hca, hca := B.hab
    ha3 := B.hb4, hb4 := B.hc5, hc5 := B.ha3
    h3a := B.h4a, h3b := B.h4b, h4a := B.h5a, h4b := B.h5b, h5a := B.h3a, h5b := B.h3b
    hnd6 := nodup_of_perm_count hp B.hnd6
    hq3ne := B.hq4ne, hq4ne := B.hq5ne, hq5ne := B.hq3ne
    hq3a_out := not_mem_of_perm hp B.hq4a_out
    hq3b_out := not_mem_of_perm hp B.hq4b_out
    hq4a_out := not_mem_of_perm hp B.hq5a_out
    hq4b_out := not_mem_of_perm hp B.hq5b_out
    hq5a_out := not_mem_of_perm hp B.hq3a_out
    hq5b_out := not_mem_of_perm hp B.hq3b_out
    hn3ab := B.hn4ab, hn4ab := B.hn5ab, hn5ab := B.hn3ab
  }

private def swap_q3 (B : IsoBase G) : IsoBase G :=
  { B with
    q3a := B.q3b, q3b := B.q3a
    h3a := B.h3b, h3b := B.h3a
    hq3ne := B.hq3ne.symm
    hq3a_out := B.hq3b_out, hq3b_out := B.hq3a_out
    hn3ab := fun h => B.hn3ab h.symm }

private def swap_q4 (B : IsoBase G) : IsoBase G :=
  { B with
    q4a := B.q4b, q4b := B.q4a
    h4a := B.h4b, h4b := B.h4a
    hq4ne := B.hq4ne.symm
    hq4a_out := B.hq4b_out, hq4b_out := B.hq4a_out
    hn4ab := fun h => B.hn4ab h.symm }

private theorem p3_ne_p4 (B : IsoBase G) : B.p3 ≠ B.p4 := by
  have h := B.hnd6
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  exact h.2.2.2.1.1

private theorem not_adj_tri_out (B : IsoBase G) {w : V} (hw : w ∉ B.vs6) :
    ¬ G.Adj B.a w ∧ ¬ G.Adj B.b w ∧ ¬ G.Adj B.c w := by
  have h := B.hnd6
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have hw' := hw
  simp only [vs6, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw'
  refine ⟨?_, ?_, ?_⟩
  · exact not_adj_of_three B.hcub B.hab B.hca.symm B.ha3 h.2.1.1 h.2.1.2.1 h.2.2.1.1
      hw'.2.1 hw'.2.2.1 hw'.2.2.2.1
  · exact not_adj_of_three B.hcub B.hab.symm B.hbc B.hb4 h.1.2.1 h.1.2.2.2.1 h.2.2.1.2.1
      hw'.1 hw'.2.2.1 hw'.2.2.2.2.1
  · exact not_adj_of_three B.hcub B.hca B.hbc.symm B.hc5 h.1.1 h.1.2.2.2.2 h.2.1.2.2.2
      hw'.1 hw'.2.1 hw'.2.2.2.2.2

private theorem not_adj_p4_of_ne (B : IsoBase G) {w : V}
    (hw : w ∉ B.vs6) (h1 : w ≠ B.q4a) (h2 : w ≠ B.q4b) : ¬ G.Adj B.p4 w := by
  have hb_ne_a : B.b ≠ B.q4a := fun h => B.hq4a_out (by simp [h])
  have hb_ne_b : B.b ≠ B.q4b := fun h => B.hq4b_out (by simp [h])
  have hw_ne_b : w ≠ B.b := fun h => hw (by simp [vs6, h])
  exact not_adj_of_three B.hcub B.hb4.symm B.h4a B.h4b hb_ne_a hb_ne_b B.hq4ne hw_ne_b h1 h2

private theorem not_adj_p5_of_ne (B : IsoBase G) {w : V}
    (hw : w ∉ B.vs6) (h1 : w ≠ B.q5a) (h2 : w ≠ B.q5b) : ¬ G.Adj B.p5 w := by
  have hc_ne_a : B.c ≠ B.q5a := fun h => B.hq5a_out (by simp [h])
  have hc_ne_b : B.c ≠ B.q5b := fun h => B.hq5b_out (by simp [h])
  have hw_ne_c : w ≠ B.c := fun h => hw (by simp [vs6, h])
  exact not_adj_of_three B.hcub B.hc5.symm B.h5a B.h5b hc_ne_a hc_ne_b B.hq5ne hw_ne_c h1 h2

private theorem mk_C1b1 (B : IsoBase G) (heq : B.q3a = B.q4a)
    (h56 : ¬ G.Adj B.p5 B.q3a) (h57 : G.Adj B.p5 B.q3b) :
    MatchesPat G 10
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,7)]
      [(6,7),(6,8),(5,6)] := by
  have h3b_ne_4b : B.q3b ≠ B.q4b := by
    intro h
    have hp34 := B.p3_ne_p4
    have hp3_ne_3a : B.p3 ≠ B.q3a := fun e => B.hq3a_out (by simp [e])
    have hp3_ne_3b : B.p3 ≠ B.q3b := fun e => B.hq3b_out (by simp [e])
    have hp4_ne_3a : B.p4 ≠ B.q3a := fun e => B.hq3a_out (by simp [e])
    have hp4_ne_3b : B.p4 ≠ B.q3b := fun e => B.hq3b_out (by simp [e])
    exact no_C4 B.hno (v0 := B.p3) (v1 := B.q3a) (v2 := B.p4) (v3 := B.q3b)
      (by simp [hp3_ne_3a, hp34, hp3_ne_3b, hp4_ne_3a.symm, B.hq3ne, hp4_ne_3b])
      B.h3a (heq ▸ B.h4a).symm (h ▸ B.h4b) B.h3b.symm
  have h3a_ne_4b : B.q3a ≠ B.q4b := heq ▸ B.hq4ne
  have hn68 : ¬ G.Adj B.q3a B.q4b := heq ▸ B.hn4ab
  obtain ⟨v9, h69, h93, h94⟩ := exists_third_neighbor B.hcub B.h3a.symm (heq ▸ B.h4a).symm B.p3_ne_p4
  have htri_out := B.not_adj_tri_out B.hq3a_out
  have hv9_out6 : v9 ∉ B.vs6 := by
    simp only [vs6, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => htri_out.1 (h ▸ h69.symm),
      fun h => htri_out.2.1 (h ▸ h69.symm),
      fun h => htri_out.2.2 (h ▸ h69.symm),
      h93, h94, fun h => h56 (h ▸ h69.symm)⟩
  have hnd10 : (B.vs6 ++ [B.q3a, B.q3b, B.q4b, v9]).Nodup := by
    rw [List.nodup_append]
    refine ⟨B.hnd6, ?_, ?_⟩
    · simp [B.hq3ne, h3a_ne_4b, h69.ne, h3b_ne_4b,
        show B.q3b ≠ v9 from fun h => B.hn3ab (h ▸ h69),
        show B.q4b ≠ v9 from fun h => hn68 (h ▸ h69)]
    · intro u hu w hw he
      subst he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact B.hq3a_out hu
      · exact B.hq3b_out hu
      · exact B.hq4b_out hu
      · exact hv9_out6 hu
  apply mk_MatchesPat B.a (B.vs6 ++ [B.q3a, B.q3b, B.q4b, v9]) 10 _ _ rfl hnd10
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs6, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hab, B.hbc, B.hca, B.ha3, B.hb4, B.hc5, B.h3a, B.h3b, heq ▸ B.h4a, B.h4b, h69, h57⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs6, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hn3ab, hn68, h56⟩

private theorem solve_C1_eq (B : IsoBase G) (heq : B.q3a = B.q4a) :
    MatchesPat G 9
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(5,6)]
      [(6,7),(6,8)] ∨
    MatchesPat G 10
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,7)]
      [(6,7),(6,8),(5,6)] ∨
    MatchesPat G 10
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,9)]
      [(6,7),(6,8),(5,6),(5,7),(5,8)] ∨
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,10),(5,11)]
      [(6,7),(6,8),(5,6),(5,7),(5,8),(5,9)] := by
  have h3b_ne_4b : B.q3b ≠ B.q4b := by
    intro h
    have hp34 := B.p3_ne_p4
    have hp3_ne_3a : B.p3 ≠ B.q3a := fun e => B.hq3a_out (by simp [e])
    have hp3_ne_3b : B.p3 ≠ B.q3b := fun e => B.hq3b_out (by simp [e])
    have hp4_ne_3a : B.p4 ≠ B.q3a := fun e => B.hq3a_out (by simp [e])
    have hp4_ne_3b : B.p4 ≠ B.q3b := fun e => B.hq3b_out (by simp [e])
    exact no_C4 B.hno (v0 := B.p3) (v1 := B.q3a) (v2 := B.p4) (v3 := B.q3b)
      (by simp [hp3_ne_3a, hp34, hp3_ne_3b, hp4_ne_3a.symm, B.hq3ne, hp4_ne_3b])
      B.h3a (heq ▸ B.h4a).symm (h ▸ B.h4b) B.h3b.symm
  have h3a_ne_4b : B.q3a ≠ B.q4b := heq ▸ B.hq4ne
  have hn68 : ¬ G.Adj B.q3a B.q4b := heq ▸ B.hn4ab
  by_cases h56 : G.Adj B.p5 B.q3a
  · left
    have hnd9 : (B.vs6 ++ [B.q3a, B.q3b, B.q4b]).Nodup := by
      rw [List.nodup_append]
      refine ⟨B.hnd6, by simp [B.hq3ne, h3a_ne_4b, h3b_ne_4b], ?_⟩
      intro u hu w hw he
      subst he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact B.hq3a_out hu
      · exact B.hq3b_out hu
      · exact B.hq4b_out hu
    apply mk_MatchesPat B.a (B.vs6 ++ [B.q3a, B.q3b, B.q4b]) 9 _ _ rfl hnd9
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [vs6, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact ⟨B.hab, B.hbc, B.hca, B.ha3, B.hb4, B.hc5, B.h3a, B.h3b, heq ▸ B.h4a, B.h4b, h56⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [vs6, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact ⟨B.hn3ab, hn68⟩
  by_cases h57 : G.Adj B.p5 B.q3b
  · exact Or.inr (Or.inl (B.mk_C1b1 heq h56 h57))
  by_cases h58 : G.Adj B.p5 B.q4b
  · exact Or.inr (Or.inl (B.swap01.mk_C1b1 heq.symm (by dsimp [swap01]; rw [← heq]; exact h56) h58))
  obtain ⟨v9, h69, h93, h94⟩ := exists_third_neighbor B.hcub B.h3a.symm (heq ▸ B.h4a).symm B.p3_ne_p4
  have htri_out := B.not_adj_tri_out B.hq3a_out
  have hv9_out6 : v9 ∉ B.vs6 := by
    simp only [vs6, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => htri_out.1 (h ▸ h69.symm),
      fun h => htri_out.2.1 (h ▸ h69.symm),
      fun h => htri_out.2.2 (h ▸ h69.symm),
      h93, h94, fun h => h56 (h ▸ h69.symm)⟩
  have hnd10 : (B.vs6 ++ [B.q3a, B.q3b, B.q4b, v9]).Nodup := by
    rw [List.nodup_append]
    refine ⟨B.hnd6, ?_, ?_⟩
    · simp [B.hq3ne, h3a_ne_4b, h69.ne, h3b_ne_4b,
        show B.q3b ≠ v9 from fun h => B.hn3ab (h ▸ h69),
        show B.q4b ≠ v9 from fun h => hn68 (h ▸ h69)]
    · intro u hu w hw he
      subst he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact B.hq3a_out hu
      · exact B.hq3b_out hu
      · exact B.hq4b_out hu
      · exact hv9_out6 hu
  by_cases h59 : G.Adj B.p5 v9
  · refine Or.inr (Or.inr (Or.inl ?_))
    apply mk_MatchesPat B.a (B.vs6 ++ [B.q3a, B.q3b, B.q4b, v9]) 10 _ _ rfl hnd10
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [vs6, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact ⟨B.hab, B.hbc, B.hca, B.ha3, B.hb4, B.hc5, B.h3a, B.h3b, heq ▸ B.h4a, B.h4b, h69, h59⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [vs6, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact ⟨B.hn3ab, hn68, h56, h57, h58⟩
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hnd12 : ((B.vs6 ++ [B.q3a, B.q3b, B.q4b, v9]) ++ [B.q5a, B.q5b]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd10, nodup_pair_of_ne B.hq5ne, ?_⟩
      intro u hu w hw he
      subst he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases List.mem_append.mp hu with hu6 | hu4
      · rcases hw with rfl | rfl
        · exact B.hq5a_out hu6
        · exact B.hq5b_out hu6
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu4
        rcases hw with rfl | rfl
        · rcases hu4 with h | h | h | h
          · exact h56 (h ▸ B.h5a)
          · exact h57 (h ▸ B.h5a)
          · exact h58 (h ▸ B.h5a)
          · exact h59 (h ▸ B.h5a)
        · rcases hu4 with h | h | h | h
          · exact h56 (h ▸ B.h5b)
          · exact h57 (h ▸ B.h5b)
          · exact h58 (h ▸ B.h5b)
          · exact h59 (h ▸ B.h5b)
    apply mk_MatchesPat B.a ((B.vs6 ++ [B.q3a, B.q3b, B.q4b, v9]) ++ [B.q5a, B.q5b]) 12 _ _ rfl hnd12
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [vs6, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact ⟨B.hab, B.hbc, B.hca, B.ha3, B.hb4, B.hc5, B.h3a, B.h3b, heq ▸ B.h4a, B.h4b,
        h69, B.h5a, B.h5b⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [vs6, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact ⟨B.hn3ab, hn68, h56, h57, h58, h59⟩

private theorem solve_C1_inter (B : IsoBase G)
    (h : B.q3a = B.q4a ∨ B.q3a = B.q4b ∨ B.q3b = B.q4a ∨ B.q3b = B.q4b) :
    MatchesPat G 9
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(5,6)]
      [(6,7),(6,8)] ∨
    MatchesPat G 10
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,7)]
      [(6,7),(6,8),(5,6)] ∨
    MatchesPat G 10
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,9)]
      [(6,7),(6,8),(5,6),(5,7),(5,8)] ∨
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,10),(5,11)]
      [(6,7),(6,8),(5,6),(5,7),(5,8),(5,9)] := by
  rcases h with h | h | h | h
  · exact B.solve_C1_eq h
  · exact B.swap_q4.solve_C1_eq h
  · exact B.swap_q3.solve_C1_eq h
  · exact B.swap_q3.swap_q4.solve_C1_eq h

private theorem mk_C2_edge (B : IsoBase G)
    (hndq : ([B.q3a, B.q3b, B.q4a, B.q4b, B.q5a, B.q5b] : List V).Nodup)
    (h68 : G.Adj B.q3a B.q4a) :
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,8)]
      [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(8,9),(10,11)] := by
  have hq := hndq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  have hn46 : ¬ G.Adj B.p4 B.q3a := B.not_adj_p4_of_ne B.hq3a_out hq.1.2.1 hq.1.2.2.1
  have hn47 : ¬ G.Adj B.p4 B.q3b := B.not_adj_p4_of_ne B.hq3b_out hq.2.1.1 hq.2.1.2.1
  have hn56 : ¬ G.Adj B.p5 B.q3a := B.not_adj_p5_of_ne B.hq3a_out hq.1.2.2.2.1 hq.1.2.2.2.2
  have hn57 : ¬ G.Adj B.p5 B.q3b := B.not_adj_p5_of_ne B.hq3b_out hq.2.1.2.2.1 hq.2.1.2.2.2
  have hn58 : ¬ G.Adj B.p5 B.q4a := B.not_adj_p5_of_ne B.hq4a_out hq.2.2.1.2.1 hq.2.2.1.2.2
  have hn59 : ¬ G.Adj B.p5 B.q4b := B.not_adj_p5_of_ne B.hq4b_out hq.2.2.2.1.1 hq.2.2.2.1.2
  have hnd12 : (B.vs6 ++ [B.q3a, B.q3b, B.q4a, B.q4b, B.q5a, B.q5b]).Nodup := by
    rw [List.nodup_append]
    refine ⟨B.hnd6, hndq, ?_⟩
    intro u hu w hw he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact B.hq3a_out hu
    · exact B.hq3b_out hu
    · exact B.hq4a_out hu
    · exact B.hq4b_out hu
    · exact B.hq5a_out hu
    · exact B.hq5b_out hu
  apply mk_MatchesPat B.a (B.vs6 ++ [B.q3a, B.q3b, B.q4a, B.q4b, B.q5a, B.q5b]) 12 _ _ rfl hnd12
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs6, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hab, B.hbc, B.hca, B.ha3, B.hb4, B.hc5,
      B.h3a, B.h3b, B.h4a, B.h4b, B.h5a, B.h5b, h68⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs6, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨hn46, hn47, hn56, hn57, hn58, hn59, B.hn3ab, B.hn4ab, B.hn5ab⟩

private theorem solve_C2_pair_edge (B : IsoBase G)
    (hndq : ([B.q3a, B.q3b, B.q4a, B.q4b, B.q5a, B.q5b] : List V).Nodup)
    (h : G.Adj B.q3a B.q4a ∨ G.Adj B.q3a B.q4b ∨ G.Adj B.q3b B.q4a ∨ G.Adj B.q3b B.q4b) :
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,8)]
      [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(8,9),(10,11)] := by
  have hp3 : ([B.q3b, B.q3a, B.q4a, B.q4b, B.q5a, B.q5b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hp4 : ([B.q3a, B.q3b, B.q4b, B.q4a, B.q5a, B.q5b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hp34 : ([B.q3b, B.q3a, B.q4b, B.q4a, B.q5a, B.q5b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  rcases h with h | h | h | h
  · exact B.mk_C2_edge hndq h
  · exact B.swap_q4.mk_C2_edge hp4 h
  · exact B.swap_q3.mk_C2_edge hp3 h
  · exact B.swap_q3.swap_q4.mk_C2_edge hp34 h

private theorem mk_C2_indep (B : IsoBase G)
    (hndq : ([B.q3a, B.q3b, B.q4a, B.q4b, B.q5a, B.q5b] : List V).Nodup)
    (h34 : ¬ G.Adj B.q3a B.q4a ∧ ¬ G.Adj B.q3a B.q4b ∧ ¬ G.Adj B.q3b B.q4a ∧ ¬ G.Adj B.q3b B.q4b)
    (h45 : ¬ G.Adj B.q4a B.q5a ∧ ¬ G.Adj B.q4a B.q5b ∧ ¬ G.Adj B.q4b B.q5a ∧ ¬ G.Adj B.q4b B.q5b)
    (h53 : ¬ G.Adj B.q5a B.q3a ∧ ¬ G.Adj B.q5a B.q3b ∧ ¬ G.Adj B.q5b B.q3a ∧ ¬ G.Adj B.q5b B.q3b) :
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11)]
      [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)] := by
  have hq := hndq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  have hn46 : ¬ G.Adj B.p4 B.q3a := B.not_adj_p4_of_ne B.hq3a_out hq.1.2.1 hq.1.2.2.1
  have hn47 : ¬ G.Adj B.p4 B.q3b := B.not_adj_p4_of_ne B.hq3b_out hq.2.1.1 hq.2.1.2.1
  have hn56 : ¬ G.Adj B.p5 B.q3a := B.not_adj_p5_of_ne B.hq3a_out hq.1.2.2.2.1 hq.1.2.2.2.2
  have hn57 : ¬ G.Adj B.p5 B.q3b := B.not_adj_p5_of_ne B.hq3b_out hq.2.1.2.2.1 hq.2.1.2.2.2
  have hn58 : ¬ G.Adj B.p5 B.q4a := B.not_adj_p5_of_ne B.hq4a_out hq.2.2.1.2.1 hq.2.2.1.2.2
  have hn59 : ¬ G.Adj B.p5 B.q4b := B.not_adj_p5_of_ne B.hq4b_out hq.2.2.2.1.1 hq.2.2.2.1.2
  have hnd12 : (B.vs6 ++ [B.q3a, B.q3b, B.q4a, B.q4b, B.q5a, B.q5b]).Nodup := by
    rw [List.nodup_append]
    refine ⟨B.hnd6, hndq, ?_⟩
    intro u hu w hw he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact B.hq3a_out hu
    · exact B.hq3b_out hu
    · exact B.hq4a_out hu
    · exact B.hq4b_out hu
    · exact B.hq5a_out hu
    · exact B.hq5b_out hu
  apply mk_MatchesPat B.a (B.vs6 ++ [B.q3a, B.q3b, B.q4a, B.q4b, B.q5a, B.q5b]) 12 _ _ rfl hnd12
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs6, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨B.hab, B.hbc, B.hca, B.ha3, B.hb4, B.hc5,
      B.h3a, B.h3b, B.h4a, B.h4b, B.h5a, B.h5b⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    dsimp only [vs6, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨hn46, hn47, hn56, hn57, hn58, hn59,
      B.hn3ab, h34.1, h34.2.1, fun h => h53.1 h.symm, fun h => h53.2.2.1 h.symm,
      h34.2.2.1, h34.2.2.2, fun h => h53.2.1 h.symm, fun h => h53.2.2.2 h.symm,
      B.hn4ab, h45.1, h45.2.1, h45.2.2.1, h45.2.2.2, B.hn5ab⟩

private theorem solve (B : IsoBase G) :
    MatchesPat G 9
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(5,6)]
      [(6,7),(6,8)] ∨
    MatchesPat G 10
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,7)]
      [(6,7),(6,8),(5,6)] ∨
    MatchesPat G 10
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,9)]
      [(6,7),(6,8),(5,6),(5,7),(5,8)] ∨
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,10),(5,11)]
      [(6,7),(6,8),(5,6),(5,7),(5,8),(5,9)] ∨
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,8)]
      [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(8,9),(10,11)] ∨
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11)]
      [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)] := by
  have liftC1 : ∀ {P1 P2 P3 P4 P5 P6 : Prop},
      P1 ∨ P2 ∨ P3 ∨ P4 → P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 := by
    rintro _ _ _ _ _ _ (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  by_cases h34 : B.q3a = B.q4a ∨ B.q3a = B.q4b ∨ B.q3b = B.q4a ∨ B.q3b = B.q4b
  · exact liftC1 (B.solve_C1_inter h34)
  by_cases h45 : B.q4a = B.q5a ∨ B.q4a = B.q5b ∨ B.q4b = B.q5a ∨ B.q4b = B.q5b
  · exact liftC1 (B.rot.solve_C1_inter h45)
  by_cases h53 : B.q5a = B.q3a ∨ B.q5a = B.q3b ∨ B.q5b = B.q3a ∨ B.q5b = B.q3b
  · exact liftC1 (B.rot.rot.solve_C1_inter h53)
  push Not at h34 h45 h53
  have hndq : ([B.q3a, B.q3b, B.q4a, B.q4b, B.q5a, B.q5b] : List V).Nodup := by
    simp [B.hq3ne, B.hq4ne, B.hq5ne,
      h34.1, h34.2.1, h34.2.2.1, h34.2.2.2,
      h45.1, h45.2.1, h45.2.2.1, h45.2.2.2,
      h53.1.symm, h53.2.1.symm, h53.2.2.1.symm, h53.2.2.2.symm]
  have hndq_r1 : ([B.q4a, B.q4b, B.q5a, B.q5b, B.q3a, B.q3b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  have hndq_r2 : ([B.q5a, B.q5b, B.q3a, B.q3b, B.q4a, B.q4b] : List V).Nodup := by
    apply nodup_of_perm_count _ hndq
    classical
    rw [List.perm_iff_count]; intro v; simp only [List.count_cons, List.count_nil]; ring
  by_cases he34 : G.Adj B.q3a B.q4a ∨ G.Adj B.q3a B.q4b ∨ G.Adj B.q3b B.q4a ∨ G.Adj B.q3b B.q4b
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (B.solve_C2_pair_edge hndq he34)))))
  by_cases he45 : G.Adj B.q4a B.q5a ∨ G.Adj B.q4a B.q5b ∨ G.Adj B.q4b B.q5a ∨ G.Adj B.q4b B.q5b
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (B.rot.solve_C2_pair_edge hndq_r1 he45)))))
  by_cases he53 : G.Adj B.q5a B.q3a ∨ G.Adj B.q5a B.q3b ∨ G.Adj B.q5b B.q3a ∨ G.Adj B.q5b B.q3b
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (B.rot.rot.solve_C2_pair_edge hndq_r2 he53)))))
  push Not at he34 he45 he53
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (B.mk_C2_indep hndq he34 he45 he53)))))

end IsoBase

theorem exists_iso_tri_pattern {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hcub : ∀ v : V, G.degree v = 3)
    (hno : ∀ l : List V, l.length ∈ ([4, 8, 16] : List ℕ) → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hiso : ∀ a b c x y z : V,
      G.Adj a b → G.Adj b c → G.Adj c a →
      G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj a x → x = b ∨ x = c) :
    MatchesPat G 9
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(5,6)]
      [(6,7),(6,8)] ∨
    MatchesPat G 10
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,7)]
      [(6,7),(6,8),(5,6)] ∨
    MatchesPat G 10
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,9)]
      [(6,7),(6,8),(5,6),(5,7),(5,8)] ∨
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,10),(5,11)]
      [(6,7),(6,8),(5,6),(5,7),(5,8),(5,9)] ∨
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,8)]
      [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(8,9),(10,11)] ∨
    MatchesPat G 12
      [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11)]
      [(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)] := by
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  obtain ⟨p3, ha3, h3b, h3c⟩ := exists_third_neighbor hcub hab hca.symm hbc.ne
  obtain ⟨p4, hb4, h4a, h4c⟩ := exists_third_neighbor hcub hab.symm hbc hca.ne.symm
  obtain ⟨p5, hc5, h5a, h5b⟩ := exists_third_neighbor hcub hca hbc.symm hab.ne
  have ⟨h34, hn34⟩ := tri_ext_not_adj hno hab hbc hca ha3 hb4 h3b h3c h4a h4c
  have ⟨h35, hn35⟩ := tri_ext_not_adj hno hca.symm hbc.symm hab.symm ha3 hc5 h3c h3b h5a h5b
  have ⟨h45, hn45⟩ := tri_ext_not_adj hno hbc hca hab hb4 hc5 h4c h4a h5b h5a
  have hnd6 : ([a, b, c, p3, p4, p5] : List V).Nodup := by
    simp [hab.ne, hca.ne.symm, ha3.ne, h4a.symm, h5a.symm,
      hbc.ne, h3b.symm, hb4.ne, h5b.symm,
      h3c.symm, h4c.symm, hc5.ne, h34, h35, h45]
  obtain ⟨q3a, q3b, h3a, h3b_adj, hq3a_a, hq3b_a, hq3ne⟩ := exists_two_other_neighbors hcub ha3.symm
  obtain ⟨q4a, q4b, h4a_adj, h4b_adj, hq4a_b, hq4b_b, hq4ne⟩ := exists_two_other_neighbors hcub hb4.symm
  obtain ⟨q5a, q5b, h5a_adj, h5b_adj, hq5a_c, hq5b_c, hq5ne⟩ := exists_two_other_neighbors hcub hc5.symm
  have not_adj_ext : ∀ w, G.Adj p3 w → w ≠ a → w ∉ ([a, b, c, p3, p4, p5] : List V) := by
    intro w hpw hwa
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨hwa, ?_, ?_, hpw.ne.symm, fun h => hn34 (h ▸ hpw), fun h => hn35 (h ▸ hpw)⟩
    · intro h; subst h
      exact tri_ext_ne hno hab hbc hca ha3 hpw.symm h3c
    · intro h; subst h
      exact tri_ext_ne hno hca.symm hbc.symm hab.symm ha3 hpw.symm h3b
  have not_adj_ext4 : ∀ w, G.Adj p4 w → w ≠ b → w ∉ ([a, b, c, p3, p4, p5] : List V) := by
    intro w hpw hwb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, hwb, ?_, fun h => hn34 (h ▸ hpw.symm), hpw.ne.symm, fun h => hn45 (h ▸ hpw)⟩
    · intro h; subst h
      exact tri_ext_ne hno hab hbc hca hpw.symm hb4 h4c
    · intro h; subst h
      exact tri_ext_ne hno hbc hca hab hb4 hpw.symm h4a
  have not_adj_ext5 : ∀ w, G.Adj p5 w → w ≠ c → w ∉ ([a, b, c, p3, p4, p5] : List V) := by
    intro w hpw hwc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, hwc, fun h => hn35 (h ▸ hpw.symm), fun h => hn45 (h ▸ hpw.symm), hpw.ne.symm⟩
    · intro h; subst h
      exact tri_ext_ne hno hca.symm hbc.symm hab.symm hpw.symm hc5 h5b
    · intro h; subst h
      exact tri_ext_ne hno hbc hca hab hpw.symm hc5 h5a
  have hn3ab : ¬ G.Adj q3a q3b := by
    intro h
    rcases hiso a b c p3 q3a q3b hab hbc hca h3a h h3b_adj.symm ha3 with h1 | h2
    · exact h3b h1
    · exact h3c h2
  have hn4ab : ¬ G.Adj q4a q4b := by
    intro h
    rcases hiso b c a p4 q4a q4b hbc hca hab h4a_adj h h4b_adj.symm hb4 with h1 | h2
    · exact h4c h1
    · exact h4a h2
  have hn5ab : ¬ G.Adj q5a q5b := by
    intro h
    rcases hiso c a b p5 q5a q5b hca hab hbc h5a_adj h h5b_adj.symm hc5 with h1 | h2
    · exact h5a h1
    · exact h5b h2
  let B : IsoBase G := {
    hcub := hcub, hno := hno
    a := a, b := b, c := c, p3 := p3, p4 := p4, p5 := p5
    q3a := q3a, q3b := q3b, q4a := q4a, q4b := q4b, q5a := q5a, q5b := q5b
    hab := hab, hbc := hbc, hca := hca
    ha3 := ha3, hb4 := hb4, hc5 := hc5
    h3a := h3a, h3b := h3b_adj, h4a := h4a_adj, h4b := h4b_adj, h5a := h5a_adj, h5b := h5b_adj
    hnd6 := hnd6
    hq3ne := hq3ne, hq4ne := hq4ne, hq5ne := hq5ne
    hq3a_out := not_adj_ext q3a h3a hq3a_a
    hq3b_out := not_adj_ext q3b h3b_adj hq3b_a
    hq4a_out := not_adj_ext4 q4a h4a_adj hq4a_b
    hq4b_out := not_adj_ext4 q4b h4b_adj hq4b_b
    hq5a_out := not_adj_ext5 q5a h5a_adj hq5a_c
    hq5b_out := not_adj_ext5 q5b h5b_adj hq5b_c
    hn3ab := hn3ab, hn4ab := hn4ab, hn5ab := hn5ab
  }
  exact B.solve

end W3TriGlue

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 9 → j < 9 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(5,6)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(6,7),(6,8)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2)))) →
    30 ≤ Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 10 → j < 10 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,7)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(6,7),(6,8),(5,6)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2))) ∨
      (∃ f : Nat → V, (∀ ⦃i j⦄, i < 10 → j < 10 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,9)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(6,7),(6,8),(5,6),(5,7),(5,8)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2)))) →
    30 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 12 → j < 12 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(6,9),(5,10),(5,11)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(6,7),(6,8),(5,6),(5,7),(5,8),(5,9)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2)))) →
    30 ≤ Fintype.card V

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 12 → j < 12 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,8)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(8,9),(10,11)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2))) ∨
      (∃ f : Nat → V, (∀ ⦃i j⦄, i < 12 → j < 12 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11)] : List (Nat × Nat)), G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)] : List (Nat × Nat)), ¬ G.Adj (f e.1) (f e.2)))) →
    30 ≤ Fintype.card V

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1.H4 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hcub hcyc htri hiso
  have hno := W3TriGlue.ring_of_walk_no4816 hcyc
  rcases W3TriGlue.exists_iso_tri_pattern hcub hno htri hiso with h0 | h1 | h2 | h3 | h4 | h5
  · exact hH1 V G hcub hcyc h0
  · exact hH2 V G hcub hcyc (Or.inl h1)
  · exact hH2 V G hcub hcyc (Or.inr h2)
  · exact hH3 V G hcub hcyc h3
  · exact hH4 V G hcub hcyc (Or.inl h4)
  · exact hH4 V G hcub hcyc (Or.inr h5)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H4_R1
