import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Symmetry-broken root pattern decomposition for non-cubic graphs with a triangle-free degree >= 4 vertex (`H1.R1.H2.R1`):
- `H1`: Cross-edge configurations `C3a1`, `C3a2`, or independent second layer `C3c`.
- `H2`: Disjoint pair of cross-edges `C3a3`.
- `H3`: Single cross-edge with remaining branches separated `C3a4`.
- `H4`: No cross-group edges with an intra-branch triangle `C3b`.

Credit: @animeinc
-/

/- Root-embedding and orbit-folding glue for non-cubic C4-free graphs of minimum degree at least 3.
Bridges any finite C4-free graph with 3 <= G.minDegree and a vertex of degree at least 4
to the 11 folded roots C1a, C1b, C2a, C2b, C2c, C3a1, C3a2, C3a3, C3a4, C3b, C3c. -/

namespace W3NonCubicGlue
open SimpleGraph Finset
open scoped Classical

private theorem walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (t : List V), (a :: t).Nodup → (a :: t).IsChain G.Adj →
      ∃ p : G.Walk a ((a :: t).getLast (List.cons_ne_nil a t)),
        p.support = a :: t ∧
        p.length = t.length ∧
        p.edges.Nodup ∧
        (∀ e ∈ p.edges, ∀ x, x ∈ e → x ∈ a :: t) ∧
        (∀ b t', t = b :: t' → ∀ x, s(a, x) ∈ p.edges → x = b)
  | a, [], _, _ => by
    refine ⟨SimpleGraph.Walk.nil, rfl, rfl, List.nodup_nil, ?_, ?_⟩
    · intro e he; cases he
    · intro b t' h; cases h
  | a, b :: t', hnd, hch => by
    have hnd1 := List.nodup_cons.mp hnd
    have ha_not : a ∉ b :: t' := hnd1.1
    have hnd' : (b :: t').Nodup := hnd1.2
    have hch1 := List.isChain_cons_cons.mp hch
    have hab : G.Adj a b := hch1.1
    have hch' : (b :: t').IsChain G.Adj := hch1.2
    obtain ⟨q, hsup, hlen, hedg, hmem, _⟩ := walk_of_chain b t' hnd' hch'
    let p : G.Walk a ((b :: t').getLast (List.cons_ne_nil b t')) := SimpleGraph.Walk.cons hab q
    have hp_sup : p.support = a :: b :: t' := by simp [p, hsup]
    have hp_len : p.length = (b :: t').length := by simp [p, hlen]
    have hp_edg : p.edges.Nodup := by
      rw [show p.edges = s(a, b) :: q.edges from SimpleGraph.Walk.edges_cons hab q, List.nodup_cons]
      refine ⟨?_, hedg⟩
      intro hcontra
      exact ha_not (hmem s(a, b) hcontra a (Sym2.mem_mk_left a b))
    have hp_mem : ∀ e ∈ p.edges, ∀ x, x ∈ e → x ∈ a :: b :: t' := by
      intro e he x hx
      rw [show p.edges = s(a, b) :: q.edges from SimpleGraph.Walk.edges_cons hab q, List.mem_cons] at he
      rcases he with rfl | heq
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a List.mem_cons_self
      · exact List.mem_cons_of_mem a (hmem e heq x hx)
    have hp_first : ∀ b1 t1, b :: t' = b1 :: t1 → ∀ x, s(a, x) ∈ p.edges → x = b1 := by
      intro b1 t1 hbt x hx
      cases hbt
      rw [show p.edges = s(a, b) :: q.edges from SimpleGraph.Walk.edges_cons hab q, List.mem_cons] at hx
      rcases hx with heq | hxq
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hab_eq, _⟩
        · rfl
        · exact absurd (hab_eq ▸ List.mem_cons_self) ha_not
      · exact absurd (hmem s(a, x) hxq a (Sym2.mem_mk_left a x)) ha_not
    exact ⟨p, hp_sup, hp_len, hp_edg, hp_mem, hp_first⟩

private theorem cycle_of_closed_chain {V : Type*} {G : SimpleGraph V}
    (l : List V) (hlen : 3 ≤ l.length) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hclose : ∀ hl : l ≠ [], G.Adj (l.getLast hl) (l.head hl)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l.length := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | a :: b :: c' :: rest =>
    have hl : (a :: b :: c' :: rest) ≠ [] := List.cons_ne_nil _ _
    let v : V := (a :: b :: c' :: rest).getLast hl
    have hcl : G.Adj v a := hclose hl
    obtain ⟨p, hsup, hplen, hedg, _, hfirst⟩ := walk_of_chain a (b :: c' :: rest) hnd hch
    refine ⟨v, SimpleGraph.Walk.cons hcl p, ?_, ?_⟩
    · have hnot : s(v, a) ∉ p.edges := by
        intro hmem
        rw [Sym2.eq_swap] at hmem
        have hvb : v = b := hfirst b (c' :: rest) rfl v hmem
        have hvmem : v ∈ c' :: rest := List.getLast_mem (List.cons_ne_nil c' rest)
        rw [hvb] at hvmem
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hvmem
      have htrail : (SimpleGraph.Walk.cons hcl p).IsTrail :=
        ⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]; exact ⟨hnot, hedg⟩⟩
      have hne : SimpleGraph.Walk.cons hcl p ≠ SimpleGraph.Walk.nil := by rintro ⟨⟩
      have hsupnd : (SimpleGraph.Walk.cons hcl p).support.tail.Nodup := by
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, hsup]
        exact hnd
      exact ⟨⟨htrail, hne⟩, hsupnd⟩
    · simp [hplen]

theorem hc4_of_no_c4_walk {V : Type*} {G : SimpleGraph V}
    (h : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4) :
    ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d := by
  intro a b c d hab hbc hcd hda
  by_contra hne
  push Not at hne
  obtain ⟨hac, hbd⟩ := hne
  have hnd : ([a, b, c, d] : List V).Nodup := by
    simp [hab.ne, hac, hda.symm.ne, hbc.ne, hbd, hcd.ne]
  have hch : ([a, b, c, d] : List V).IsChain G.Adj := by
    simp [hab, hbc, hcd]
  obtain ⟨v, w, hwcyc, hwlen⟩ :=
    cycle_of_closed_chain [a, b, c, d] (by simp) hnd hch (fun _ => hda)
  exact h v w hwcyc hwlen

theorem ring_of_walk_no4816 {V : Type*} {G : SimpleGraph V}
    (h : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) :
    ∀ l : List V, l.length ∈ [4, 8, 16] → l.Nodup → l.IsChain G.Adj →
      (∀ hl : l ≠ [], G.Adj (l.getLast hl) (l.head hl)) → False := by
  intro l hlen hnd hch hclose
  have hge3 : 3 ≤ l.length := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
    omega
  obtain ⟨v, w, hwcyc, hwlen⟩ := cycle_of_closed_chain l hge3 hnd hch hclose
  have hne := h v w hwcyc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
  omega

private theorem nbr_deg_le_one {V : Type*} {G : SimpleGraph V}
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    {v x y z : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  rcases hc4 v y x z hvy hxy.symm hxz hvz.symm with h | h
  · exact absurd h hvx.ne
  · exact h

private theorem sep_of_hc4 {V : Type*} {G : SimpleGraph V}
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    {v u1 u2 w : V} (h1 : G.Adj v u1) (h2 : G.Adj v u2) (hne : u1 ≠ u2)
    (hw1 : G.Adj u1 w) (hw2 : G.Adj u2 w) : w = v := by
  rcases hc4 v u1 w u2 h1 hw1 hw2.symm h2.symm with h | h
  · exact h.symm
  · exact absurd h hne

private theorem exists_fresh_nbr {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (u : V) (S : Finset V)
    (hS : (G.neighborFinset u ∩ S).card ≤ 2) :
    ∃ w : V, G.Adj u w ∧ w ∉ S := by
  have hdeg : 3 ≤ (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hmin.trans (G.minDegree_le_degree u)
  have hsd : 1 ≤ (G.neighborFinset u \ S).card := by
    have hpart := Finset.card_inter_add_card_sdiff (G.neighborFinset u) S
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u \ S).card)
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
  exact ⟨w, hw.1, hw.2⟩

private theorem exists_two_fresh_nbrs {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (u : V) (S : Finset V)
    (hS : (G.neighborFinset u ∩ S).card ≤ 1) :
    ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj u w1 ∧ G.Adj u w2 ∧ w1 ∉ S ∧ w2 ∉ S := by
  have hdeg : 3 ≤ (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hmin.trans (G.minDegree_le_degree u)
  have hsd : 2 ≤ (G.neighborFinset u \ S).card := by
    have hpart := Finset.card_inter_add_card_sdiff (G.neighborFinset u) S
    omega
  obtain ⟨w1, hw1, w2, hw2, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u \ S).card)
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw1 hw2
  exact ⟨w1, w2, hne, hw1.1, hw2.1, hw1.2, hw2.2⟩

private theorem exists_four_nbrs {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (v0 : V) (hdeg : 4 ≤ G.degree v0) :
    ∃ g : Fin 4 → V, (∀ i, G.Adj v0 (g i)) ∧ Function.Injective g := by
  have hcard : 4 ≤ (G.neighborFinset v0).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin 4 ≃ T := (T.equivFinOfCardEq hTcard).symm
  refine ⟨fun i => (e i).1, fun i => ?_, ?_⟩
  · exact (SimpleGraph.mem_neighborFinset G v0 (e i).1).mp (hTsub (e i).2)
  · intro i j hij
    exact e.injective (Subtype.ext hij)

theorem noncubic_split_tri_vs_notri {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (hv4 : ∃ v0 : V, 4 ≤ G.degree v0) :
    (∃ v0 : V, 4 ≤ G.degree v0 ∧ (∃ a b : V, G.Adj v0 a ∧ G.Adj v0 b ∧ G.Adj a b)) ∨
    (∃ v0 : V, 4 ≤ G.degree v0 ∧ (∀ a b : V, G.Adj v0 a → G.Adj v0 b → ¬ G.Adj a b)) := by
  have _ := hmin
  have _ := hc4
  obtain ⟨v0, hv0⟩ := hv4
  by_cases htri : ∃ a b : V, G.Adj v0 a ∧ G.Adj v0 b ∧ G.Adj a b
  · exact Or.inl ⟨v0, hv0, htri⟩
  · push Not at htri
    exact Or.inr ⟨v0, hv0, htri⟩

private theorem case1_base_ok {V : Type*} {G : SimpleGraph V}
    (v0 : V) (g1 g2 h1 h2 : Fin 2 → V)
    (hg1 : ∀ i, G.Adj v0 (g1 i)) (hg2 : ∀ i, G.Adj v0 (g2 i))
    (hg1_adj : G.Adj (g1 0) (g1 1)) (hg2_adj : G.Adj (g2 0) (g2 1))
    (hh1 : ∀ i, G.Adj (g1 i) (h1 i)) (hh2 : ∀ i, G.Adj (g2 i) (h2 i))
    (hg1_inj : Function.Injective g1) (hg2_inj : Function.Injective g2)
    (hg12 : ∀ i j, g1 i ≠ g2 j)
    (hh1_R : ∀ i, h1 i ≠ v0 ∧ (∀ j, h1 i ≠ g1 j) ∧ (∀ j, h1 i ≠ g2 j))
    (hh2_R : ∀ i, h2 i ≠ v0 ∧ (∀ j, h2 i ≠ g1 j) ∧ (∀ j, h2 i ≠ g2 j))
    (hh1_inj : Function.Injective h1) (hh2_inj : Function.Injective h2)
    (hh12 : ∀ i j, h1 i ≠ h2 j)
    (σ1 σ2 : Equiv.Perm (Fin 2)) :
    (∀ ⦃i j⦄, i < 9 → j < 9 →
      (if hA : 1 ≤ i ∧ i ≤ 2 then g1 (σ1 ⟨i - 1, by omega⟩)
       else if hB : 3 ≤ i ∧ i ≤ 4 then g2 (σ2 ⟨i - 3, by omega⟩)
       else if hC : 5 ≤ i ∧ i ≤ 6 then h1 (σ1 ⟨i - 5, by omega⟩)
       else if hD : 7 ≤ i ∧ i ≤ 8 then h2 (σ2 ⟨i - 7, by omega⟩)
       else v0) =
      (if hA : 1 ≤ j ∧ j ≤ 2 then g1 (σ1 ⟨j - 1, by omega⟩)
       else if hB : 3 ≤ j ∧ j ≤ 4 then g2 (σ2 ⟨j - 3, by omega⟩)
       else if hC : 5 ≤ j ∧ j ≤ 6 then h1 (σ1 ⟨j - 5, by omega⟩)
       else if hD : 7 ≤ j ∧ j ≤ 8 then h2 (σ2 ⟨j - 7, by omega⟩)
       else v0) → i = j) ∧
    (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4), (1, 5), (2, 6), (3, 7), (4, 8)] : List (Nat × Nat)),
      e.1 < 9 ∧ e.2 < 9 ∧
      G.Adj
        (if hA : 1 ≤ e.1 ∧ e.1 ≤ 2 then g1 (σ1 ⟨e.1 - 1, by omega⟩)
         else if hB : 3 ≤ e.1 ∧ e.1 ≤ 4 then g2 (σ2 ⟨e.1 - 3, by omega⟩)
         else if hC : 5 ≤ e.1 ∧ e.1 ≤ 6 then h1 (σ1 ⟨e.1 - 5, by omega⟩)
         else if hD : 7 ≤ e.1 ∧ e.1 ≤ 8 then h2 (σ2 ⟨e.1 - 7, by omega⟩)
         else v0)
        (if hA : 1 ≤ e.2 ∧ e.2 ≤ 2 then g1 (σ1 ⟨e.2 - 1, by omega⟩)
         else if hB : 3 ≤ e.2 ∧ e.2 ≤ 4 then g2 (σ2 ⟨e.2 - 3, by omega⟩)
         else if hC : 5 ≤ e.2 ∧ e.2 ≤ 6 then h1 (σ1 ⟨e.2 - 5, by omega⟩)
         else if hD : 7 ≤ e.2 ∧ e.2 ≤ 8 then h2 (σ2 ⟨e.2 - 7, by omega⟩)
         else v0)) := by
  have hp1i : Function.Injective (fun i => g1 (σ1 i)) := hg1_inj.comp σ1.injective
  have hp2i : Function.Injective (fun i => g2 (σ2 i)) := hg2_inj.comp σ2.injective
  have hq1i : Function.Injective (fun i => h1 (σ1 i)) := hh1_inj.comp σ1.injective
  have hq2i : Function.Injective (fun i => h2 (σ2 i)) := hh2_inj.comp σ2.injective
  have hp1_adj : G.Adj (g1 (σ1 0)) (g1 (σ1 1)) := by
    have hne : σ1 0 ≠ σ1 1 := σ1.injective.ne (by decide)
    generalize h0 : σ1 0 = a0
    generalize h1' : σ1 1 = a1
    rw [h0, h1'] at hne
    fin_cases a0 <;> fin_cases a1
    · exact absurd rfl hne
    · exact hg1_adj
    · exact hg1_adj.symm
    · exact absurd rfl hne
  have hp2_adj : G.Adj (g2 (σ2 0)) (g2 (σ2 1)) := by
    have hne : σ2 0 ≠ σ2 1 := σ2.injective.ne (by decide)
    generalize h0 : σ2 0 = a0
    generalize h1' : σ2 1 = a1
    rw [h0, h1'] at hne
    fin_cases a0 <;> fin_cases a1
    · exact absurd rfl hne
    · exact hg2_adj
    · exact hg2_adj.symm
    · exact absurd rfl hne
  refine ⟨?_, ?_⟩
  · intro i j hi hj heq
    split_ifs at heq with hi1 hi2 hi3 hi4 hj1 hj2 hj3 hj4
    all_goals first
      | omega
      | exact absurd heq (hg1 _).ne
      | exact absurd heq (hg1 _).ne.symm
      | exact absurd heq (hg2 _).ne
      | exact absurd heq (hg2 _).ne.symm
      | exact absurd heq (hg12 _ _)
      | exact absurd heq (hg12 _ _).symm
      | exact absurd heq (hh1_R _).1
      | exact absurd heq (hh1_R _).1.symm
      | exact absurd heq ((hh1_R _).2.1 _)
      | exact absurd heq ((hh1_R _).2.1 _).symm
      | exact absurd heq ((hh1_R _).2.2 _)
      | exact absurd heq ((hh1_R _).2.2 _).symm
      | exact absurd heq (hh2_R _).1
      | exact absurd heq (hh2_R _).1.symm
      | exact absurd heq ((hh2_R _).2.1 _)
      | exact absurd heq ((hh2_R _).2.1 _).symm
      | exact absurd heq ((hh2_R _).2.2 _)
      | exact absurd heq ((hh2_R _).2.2 _).symm
      | exact absurd heq (hh12 _ _)
      | exact absurd heq (hh12 _ _).symm
      | (have h := congrArg Fin.val (hp1i heq); dsimp at h; omega)
      | (have h := congrArg Fin.val (hp2i heq); dsimp at h; omega)
      | (have h := congrArg Fin.val (hq1i heq); dsimp at h; omega)
      | (have h := congrArg Fin.val (hq2i heq); dsimp at h; omega)
  · have hspec : ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4), (1, 5), (2, 6), (3, 7), (4, 8)] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧
        ((e.1 = 0 ∧ 1 ≤ e.2 ∧ e.2 ≤ 2) ∨ (e.1 = 0 ∧ 3 ≤ e.2 ∧ e.2 ≤ 4) ∨
         e = (1, 2) ∨ e = (3, 4) ∨
         (1 ≤ e.1 ∧ e.1 ≤ 2 ∧ e.2 = e.1 + 4) ∨
         (3 ≤ e.1 ∧ e.1 ≤ 4 ∧ e.2 = e.1 + 4)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | hpair | hpair | ⟨hlo, hhi, heq⟩ | ⟨hlo, hhi, heq⟩
    · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_pos ⟨hlo, hhi⟩]
      exact hg1 _
    · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega), dif_pos ⟨hlo, hhi⟩]
      exact hg2 _
    · cases hpair
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact hp1_adj
    · cases hpair
      rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
      exact hp2_adj
    · rw [dif_pos ⟨hlo, hhi⟩, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hidx : (⟨v - 5, by omega⟩ : Fin 2) = ⟨u - 1, by omega⟩ := by ext; dsimp; omega
      rw [hidx]; exact hh1 _
    · rw [dif_neg (by omega), dif_pos ⟨hlo, hhi⟩, dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega), dif_pos (by omega)]
      have hidx : (⟨v - 7, by omega⟩ : Fin 2) = ⟨u - 3, by omega⟩ := by ext; dsimp; omega
      rw [hidx]; exact hh2 _

private theorem case1_patterns {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    {v0 a b c d : V}
    (hv0a : G.Adj v0 a) (hv0b : G.Adj v0 b) (hv0c : G.Adj v0 c) (hv0d : G.Adj v0 d)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 9 → j < 9 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 7)] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 9 → j < 9 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4), (1, 5), (2, 6), (3, 7), (4, 8)] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧ ¬ G.Adj (f e.1) (f e.2))) := by
  have hnac : ¬ G.Adj a c := fun h => hbc (nbr_deg_le_one hc4 hv0a hv0b hv0c hab h)
  have hnad : ¬ G.Adj a d := fun h => hbd (nbr_deg_le_one hc4 hv0a hv0b hv0d hab h)
  have hnbc : ¬ G.Adj b c := fun h => hac (nbr_deg_le_one hc4 hv0b hv0a hv0c hab.symm h)
  have hnbd : ¬ G.Adj b d := fun h => had (nbr_deg_le_one hc4 hv0b hv0a hv0d hab.symm h)
  let R : Finset V := {v0, a, b, c, d}
  have get_ext : ∀ u ∈ ({a, b, c, d} : Finset V), ∃ w : V, G.Adj u w ∧ w ∉ R := by
    intro u hu
    apply exists_fresh_nbr hmin u R
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · refine (Finset.card_le_card (t := ({v0, b} : Finset V)) ?_).trans Finset.card_le_two
      intro x hx
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx.1 (G.loopless.irrefl _)
      · exact Or.inr rfl
      · exact absurd hx.1 hnac
      · exact absurd hx.1 hnad
    · refine (Finset.card_le_card (t := ({v0, a} : Finset V)) ?_).trans Finset.card_le_two
      intro x hx
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx.1 (G.loopless.irrefl _)
      · exact absurd hx.1 hnbc
      · exact absurd hx.1 hnbd
    · refine (Finset.card_le_card (t := ({v0, d} : Finset V)) ?_).trans Finset.card_le_two
      intro x hx
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx.1.symm hnac
      · exact absurd hx.1.symm hnbc
      · exact absurd hx.1 (G.loopless.irrefl _)
      · exact Or.inr rfl
    · refine (Finset.card_le_card (t := ({v0, c} : Finset V)) ?_).trans Finset.card_le_two
      intro x hx
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx.1.symm hnad
      · exact absurd hx.1.symm hnbd
      · exact Or.inr rfl
      · exact absurd hx.1 (G.loopless.irrefl _)
  obtain ⟨a', haa', ha'R⟩ := get_ext a (by simp)
  obtain ⟨b', hbb', hb'R⟩ := get_ext b (by simp)
  obtain ⟨c', hcc', hc'R⟩ := get_ext c (by simp)
  obtain ⟨d', hdd', hd'R⟩ := get_ext d (by simp)
  let g1 : Fin 2 → V := fun i => if i = 0 then a else b
  let g2 : Fin 2 → V := fun i => if i = 0 then c else d
  let h1 : Fin 2 → V := fun i => if i = 0 then a' else b'
  let h2 : Fin 2 → V := fun i => if i = 0 then c' else d'
  have hbase_g1 : ∀ i, G.Adj v0 (g1 i) := fun i => by fin_cases i <;> simpa [g1]
  have hbase_g2 : ∀ i, G.Adj v0 (g2 i) := fun i => by fin_cases i <;> simpa [g2]
  have hbase_g1_adj : G.Adj (g1 0) (g1 1) := hab
  have hbase_g2_adj : G.Adj (g2 0) (g2 1) := hcd
  have hbase_h1 : ∀ i, G.Adj (g1 i) (h1 i) := fun i => by fin_cases i <;> simpa [g1, h1]
  have hbase_h2 : ∀ i, G.Adj (g2 i) (h2 i) := fun i => by fin_cases i <;> simpa [g2, h2]
  have hbase_g1_inj : Function.Injective g1 := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab.ne
    · exact absurd hij hab.ne.symm
    · rfl
  have hbase_g2_inj : Function.Injective g2 := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hcd.ne
    · exact absurd hij hcd.ne.symm
    · rfl
  have hbase_g12 : ∀ i j, g1 i ≠ g2 j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [g1, g2, hac, had, hbc, hbd]
  have hbase_h1_R : ∀ i, h1 i ≠ v0 ∧ (∀ j, h1 i ≠ g1 j) ∧ (∀ j, h1 i ≠ g2 j) := by
    intro i
    have hiR : h1 i ∉ R := by fin_cases i <;> simpa [h1]
    refine ⟨fun h => hiR (by simp [R, h]), fun j h => ?_, fun j h => ?_⟩
    · fin_cases j <;> exact hiR (by simp [R, g1] at h ⊢; simp [h])
    · fin_cases j <;> exact hiR (by simp [R, g2] at h ⊢; simp [h])
  have hbase_h2_R : ∀ i, h2 i ≠ v0 ∧ (∀ j, h2 i ≠ g1 j) ∧ (∀ j, h2 i ≠ g2 j) := by
    intro i
    have hiR : h2 i ∉ R := by fin_cases i <;> simpa [h2]
    refine ⟨fun h => hiR (by simp [R, h]), fun j h => ?_, fun j h => ?_⟩
    · fin_cases j <;> exact hiR (by simp [R, g1] at h ⊢; simp [h])
    · fin_cases j <;> exact hiR (by simp [R, g2] at h ⊢; simp [h])
  have hbase_h1_inj : Function.Injective h1 := by
    intro i j hij
    by_contra hne
    have hv := sep_of_hc4 hc4 (hbase_g1 i) (hbase_g1 j) (hbase_g1_inj.ne hne)
      (hbase_h1 i) (hij ▸ hbase_h1 j)
    exact (hbase_h1_R i).1 hv
  have hbase_h2_inj : Function.Injective h2 := by
    intro i j hij
    by_contra hne
    have hv := sep_of_hc4 hc4 (hbase_g2 i) (hbase_g2 j) (hbase_g2_inj.ne hne)
      (hbase_h2 i) (hij ▸ hbase_h2 j)
    exact (hbase_h2_R i).1 hv
  have hbase_h12 : ∀ i j, h1 i ≠ h2 j := by
    intro i j hij
    have hv := sep_of_hc4 hc4 (hbase_g1 i) (hbase_g2 j) (hbase_g12 i j)
      (hbase_h1 i) (hij ▸ hbase_h2 j)
    exact (hbase_h1_R i).1 hv
  by_cases hcross : ∃ i j : Fin 2, G.Adj (h1 i) (h2 j)
  · left
    obtain ⟨i0, j0, hij0⟩ := hcross
    let σ1 : Equiv.Perm (Fin 2) := Equiv.swap 0 i0
    let σ2 : Equiv.Perm (Fin 2) := Equiv.swap 0 j0
    obtain ⟨hinj, hedge⟩ := case1_base_ok v0 g1 g2 h1 h2 hbase_g1 hbase_g2 hbase_g1_adj
      hbase_g2_adj hbase_h1 hbase_h2 hbase_g1_inj hbase_g2_inj hbase_g12
      hbase_h1_R hbase_h2_R hbase_h1_inj hbase_h2_inj hbase_h12 σ1 σ2
    refine ⟨_, hinj, ?_, fun _ he => nomatch he⟩
    intro e he
    have he' : e = (5, 7) ∨
        e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4), (1, 5), (2, 6), (3, 7), (4, 8)] : List (Nat × Nat)) := by
      revert e he; decide
    rcases he' with rfl | hmem
    · refine ⟨by decide, by decide, ?_⟩
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
          dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      change G.Adj (h1 (σ1 0)) (h2 (σ2 0))
      simpa [σ1, σ2] using hij0
    · exact hedge e hmem
  · right
    push Not at hcross
    have hn_h1 : ¬ G.Adj (h1 0) (h1 1) := by
      intro hadj
      rcases hc4 (g1 0) (g1 1) (h1 1) (h1 0) hbase_g1_adj (hbase_h1 1) hadj.symm (hbase_h1 0).symm with h | h
      · exact (hbase_h1_R 1).2.1 0 h.symm
      · exact (hbase_h1_R 0).2.1 1 h.symm
    have hn_h2 : ¬ G.Adj (h2 0) (h2 1) := by
      intro hadj
      rcases hc4 (g2 0) (g2 1) (h2 1) (h2 0) hbase_g2_adj (hbase_h2 1) hadj.symm (hbase_h2 0).symm with h | h
      · exact (hbase_h2_R 1).2.2 0 h.symm
      · exact (hbase_h2_R 0).2.2 1 h.symm
    obtain ⟨hinj, hedge⟩ := case1_base_ok v0 g1 g2 h1 h2 hbase_g1 hbase_g2 hbase_g1_adj
      hbase_g2_adj hbase_h1 hbase_h2 hbase_g1_inj hbase_g2_inj hbase_g12
      hbase_h1_R hbase_h2_R hbase_h1_inj hbase_h2_inj hbase_h12 1 1
    refine ⟨_, hinj, hedge, ?_⟩
    have hspec : ∀ e ∈ ([(5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧
        (e = (5, 6) ∨ e = (7, 8) ∨ (5 ≤ e.1 ∧ e.1 ≤ 6 ∧ 7 ≤ e.2 ∧ e.2 ≤ 8)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with hpair | hpair | ⟨h1lo, h1hi, h2lo, h2hi⟩
    · cases hpair
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
          dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      exact hn_h1
    · cases hpair
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
          dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      exact hn_h2
    · rw [dif_neg (by omega), dif_neg (by omega), dif_pos ⟨h1lo, h1hi⟩,
          dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨h2lo, h2hi⟩]
      exact hcross _ _

private theorem case2_base_ok {V : Type*} {G : SimpleGraph V}
    (v0 : V) (g1 g2 h1 : Fin 2 → V) (h2 : Fin 2 → Fin 2 → V)
    (hg1 : ∀ i, G.Adj v0 (g1 i)) (hg2 : ∀ i, G.Adj v0 (g2 i))
    (hg1_adj : G.Adj (g1 0) (g1 1)) (hg2_nadj : ¬ G.Adj (g2 0) (g2 1))
    (hh1 : ∀ i, G.Adj (g1 i) (h1 i)) (hh2 : ∀ i r, G.Adj (g2 i) (h2 i r))
    (hg1_inj : Function.Injective g1) (hg2_inj : Function.Injective g2)
    (hg12 : ∀ i j, g1 i ≠ g2 j)
    (hh1_R : ∀ i, h1 i ≠ v0 ∧ (∀ j, h1 i ≠ g1 j) ∧ (∀ j, h1 i ≠ g2 j))
    (hh2_R : ∀ i r, h2 i r ≠ v0 ∧ (∀ j, h2 i r ≠ g1 j) ∧ (∀ j, h2 i r ≠ g2 j))
    (hh1_inj : Function.Injective h1)
    (hh2_inj : ∀ i j r s, h2 i r = h2 j s → i = j ∧ r = s)
    (hh12 : ∀ i j r, h1 i ≠ h2 j r)
    (hv0_h1 : ∀ i, ¬ G.Adj v0 (h1 i))
    (hv0_h2 : ∀ i r, ¬ G.Adj v0 (h2 i r))
    (σ1 σ2 : Equiv.Perm (Fin 2)) (τ : Fin 2 → Equiv.Perm (Fin 2)) :
    (∀ ⦃i j⦄, i < 11 → j < 11 →
      (if hA : 1 ≤ i ∧ i ≤ 2 then g1 (σ1 ⟨i - 1, by omega⟩)
       else if hB : 3 ≤ i ∧ i ≤ 4 then g2 (σ2 ⟨i - 3, by omega⟩)
       else if hC : 5 ≤ i ∧ i ≤ 6 then h1 (σ1 ⟨i - 5, by omega⟩)
       else if hD : 7 ≤ i ∧ i ≤ 10 then h2 (σ2 ⟨(i - 7) / 2, by omega⟩) (τ ⟨(i - 7) / 2, by omega⟩ ⟨(i - 7) % 2, by omega⟩)
       else v0) =
      (if hA : 1 ≤ j ∧ j ≤ 2 then g1 (σ1 ⟨j - 1, by omega⟩)
       else if hB : 3 ≤ j ∧ j ≤ 4 then g2 (σ2 ⟨j - 3, by omega⟩)
       else if hC : 5 ≤ j ∧ j ≤ 6 then h1 (σ1 ⟨j - 5, by omega⟩)
       else if hD : 7 ≤ j ∧ j ≤ 10 then h2 (σ2 ⟨(j - 7) / 2, by omega⟩) (τ ⟨(j - 7) / 2, by omega⟩ ⟨(j - 7) % 2, by omega⟩)
       else v0) → i = j) ∧
    (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10)] : List (Nat × Nat)),
      e.1 < 11 ∧ e.2 < 11 ∧
      G.Adj
        (if hA : 1 ≤ e.1 ∧ e.1 ≤ 2 then g1 (σ1 ⟨e.1 - 1, by omega⟩)
         else if hB : 3 ≤ e.1 ∧ e.1 ≤ 4 then g2 (σ2 ⟨e.1 - 3, by omega⟩)
         else if hC : 5 ≤ e.1 ∧ e.1 ≤ 6 then h1 (σ1 ⟨e.1 - 5, by omega⟩)
         else if hD : 7 ≤ e.1 ∧ e.1 ≤ 10 then h2 (σ2 ⟨(e.1 - 7) / 2, by omega⟩) (τ ⟨(e.1 - 7) / 2, by omega⟩ ⟨(e.1 - 7) % 2, by omega⟩)
         else v0)
        (if hA : 1 ≤ e.2 ∧ e.2 ≤ 2 then g1 (σ1 ⟨e.2 - 1, by omega⟩)
         else if hB : 3 ≤ e.2 ∧ e.2 ≤ 4 then g2 (σ2 ⟨e.2 - 3, by omega⟩)
         else if hC : 5 ≤ e.2 ∧ e.2 ≤ 6 then h1 (σ1 ⟨e.2 - 5, by omega⟩)
         else if hD : 7 ≤ e.2 ∧ e.2 ≤ 10 then h2 (σ2 ⟨(e.2 - 7) / 2, by omega⟩) (τ ⟨(e.2 - 7) / 2, by omega⟩ ⟨(e.2 - 7) % 2, by omega⟩)
         else v0)) ∧
    (∀ e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] : List (Nat × Nat)),
      e.1 < 11 ∧ e.2 < 11 ∧
      ¬ G.Adj
        (if hA : 1 ≤ e.1 ∧ e.1 ≤ 2 then g1 (σ1 ⟨e.1 - 1, by omega⟩)
         else if hB : 3 ≤ e.1 ∧ e.1 ≤ 4 then g2 (σ2 ⟨e.1 - 3, by omega⟩)
         else if hC : 5 ≤ e.1 ∧ e.1 ≤ 6 then h1 (σ1 ⟨e.1 - 5, by omega⟩)
         else if hD : 7 ≤ e.1 ∧ e.1 ≤ 10 then h2 (σ2 ⟨(e.1 - 7) / 2, by omega⟩) (τ ⟨(e.1 - 7) / 2, by omega⟩ ⟨(e.1 - 7) % 2, by omega⟩)
         else v0)
        (if hA : 1 ≤ e.2 ∧ e.2 ≤ 2 then g1 (σ1 ⟨e.2 - 1, by omega⟩)
         else if hB : 3 ≤ e.2 ∧ e.2 ≤ 4 then g2 (σ2 ⟨e.2 - 3, by omega⟩)
         else if hC : 5 ≤ e.2 ∧ e.2 ≤ 6 then h1 (σ1 ⟨e.2 - 5, by omega⟩)
         else if hD : 7 ≤ e.2 ∧ e.2 ≤ 10 then h2 (σ2 ⟨(e.2 - 7) / 2, by omega⟩) (τ ⟨(e.2 - 7) / 2, by omega⟩ ⟨(e.2 - 7) % 2, by omega⟩)
         else v0)) := by
  have hp1i : Function.Injective (fun i => g1 (σ1 i)) := hg1_inj.comp σ1.injective
  have hp2i : Function.Injective (fun i => g2 (σ2 i)) := hg2_inj.comp σ2.injective
  have hq1i : Function.Injective (fun i => h1 (σ1 i)) := hh1_inj.comp σ1.injective
  have hq2i : ∀ i j r s, h2 (σ2 i) (τ i r) = h2 (σ2 j) (τ j s) → i = j ∧ r = s := by
    intro i j r s heq
    obtain ⟨h1', h2'⟩ := hh2_inj _ _ _ _ heq
    have hij : i = j := σ2.injective h1'
    subst hij
    exact ⟨rfl, (τ i).injective h2'⟩
  have hp1_adj : G.Adj (g1 (σ1 0)) (g1 (σ1 1)) := by
    have hne : σ1 0 ≠ σ1 1 := σ1.injective.ne (by decide)
    generalize h0 : σ1 0 = a0
    generalize h1' : σ1 1 = a1
    rw [h0, h1'] at hne
    fin_cases a0 <;> fin_cases a1
    · exact absurd rfl hne
    · exact hg1_adj
    · exact hg1_adj.symm
    · exact absurd rfl hne
  have hp2_nadj : ¬ G.Adj (g2 (σ2 0)) (g2 (σ2 1)) := by
    have hne : σ2 0 ≠ σ2 1 := σ2.injective.ne (by decide)
    generalize h0 : σ2 0 = a0
    generalize h1' : σ2 1 = a1
    rw [h0, h1'] at hne
    fin_cases a0 <;> fin_cases a1
    · exact absurd rfl hne
    · exact hg2_nadj
    · exact fun hadj => hg2_nadj hadj.symm
    · exact absurd rfl hne
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj heq
    split_ifs at heq with hi1 hi2 hi3 hi4 hj1 hj2 hj3 hj4
    all_goals first
      | omega
      | exact absurd heq (hg1 _).ne
      | exact absurd heq (hg1 _).ne.symm
      | exact absurd heq (hg2 _).ne
      | exact absurd heq (hg2 _).ne.symm
      | exact absurd heq (hg12 _ _)
      | exact absurd heq (hg12 _ _).symm
      | exact absurd heq (hh1_R _).1
      | exact absurd heq (hh1_R _).1.symm
      | exact absurd heq ((hh1_R _).2.1 _)
      | exact absurd heq ((hh1_R _).2.1 _).symm
      | exact absurd heq ((hh1_R _).2.2 _)
      | exact absurd heq ((hh1_R _).2.2 _).symm
      | exact absurd heq (hh2_R _ _).1
      | exact absurd heq (hh2_R _ _).1.symm
      | exact absurd heq ((hh2_R _ _).2.1 _)
      | exact absurd heq ((hh2_R _ _).2.1 _).symm
      | exact absurd heq ((hh2_R _ _).2.2 _)
      | exact absurd heq ((hh2_R _ _).2.2 _).symm
      | exact absurd heq (hh12 _ _ _)
      | exact absurd heq (hh12 _ _ _).symm
      | (have h := congrArg Fin.val (hp1i heq); dsimp at h; omega)
      | (have h := congrArg Fin.val (hp2i heq); dsimp at h; omega)
      | (have h := congrArg Fin.val (hq1i heq); dsimp at h; omega)
      | (obtain ⟨ha', hb'⟩ := hq2i _ _ _ _ heq
         have h1' := congrArg Fin.val ha'; have h2' := congrArg Fin.val hb'
         dsimp at h1' h2'; omega)
  · have hspec : ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧
        ((e.1 = 0 ∧ 1 ≤ e.2 ∧ e.2 ≤ 2) ∨ (e.1 = 0 ∧ 3 ≤ e.2 ∧ e.2 ≤ 4) ∨
         e = (1, 2) ∨
         (1 ≤ e.1 ∧ e.1 ≤ 2 ∧ e.2 = e.1 + 4) ∨
         (3 ≤ e.1 ∧ e.1 ≤ 4 ∧ 7 ≤ e.2 ∧ e.2 ≤ 10 ∧ (e.2 - 7) / 2 = e.1 - 3)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | hpair | ⟨hlo, hhi, heq⟩ | ⟨hlo1, hhi1, hlo2, hhi2, hdiv⟩
    · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_pos ⟨hlo, hhi⟩]
      exact hg1 _
    · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega), dif_pos ⟨hlo, hhi⟩]
      exact hg2 _
    · cases hpair
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact hp1_adj
    · rw [dif_pos ⟨hlo, hhi⟩, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hidx : (⟨v - 5, by omega⟩ : Fin 2) = ⟨u - 1, by omega⟩ := by ext; dsimp; omega
      rw [hidx]; exact hh1 _
    · rw [dif_neg (by omega), dif_pos ⟨hlo1, hhi1⟩, dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega), dif_pos ⟨hlo2, hhi2⟩]
      have hidx : (⟨(v - 7) / 2, by omega⟩ : Fin 2) = ⟨u - 3, by omega⟩ := by ext; dsimp; omega
      rw [hidx]; exact hh2 _ _
  · have hspec : ∀ e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧
        (e = (3, 4) ∨ (e.1 = 0 ∧ 5 ≤ e.2 ∧ e.2 ≤ 6) ∨ (e.1 = 0 ∧ 7 ≤ e.2 ∧ e.2 ≤ 10)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with hpair | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
    · cases hpair
      rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
      exact hp2_nadj
    · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega), dif_neg (by omega), dif_pos ⟨hlo, hhi⟩]
      exact hv0_h1 _
    · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨hlo, hhi⟩]
      exact hv0_h2 _ _

private theorem case2_patterns {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    {v0 a b : V} (hv0 : 4 ≤ G.degree v0)
    (hv0a : G.Adj v0 a) (hv0b : G.Adj v0 b) (hab : G.Adj a b)
    (huniq : ∀ x y : V, G.Adj v0 x → G.Adj v0 y → G.Adj x y → x = a ∨ x = b) :
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 7)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10), (7, 9)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (5, 7), (5, 8), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9), (6, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (5, 7), (5, 8), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9), (6, 10), (7, 9), (7, 10), (8, 9), (8, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ ¬ G.Adj (f e.1) (f e.2))) := by
  have hsd2 : 2 ≤ (G.neighborFinset v0 \ ({a, b} : Finset V)).card := by
    have hcard : 4 ≤ (G.neighborFinset v0).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv0
    have hinter : (G.neighborFinset v0 ∩ ({a, b} : Finset V)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    have hpart := Finset.card_inter_add_card_sdiff (G.neighborFinset v0) ({a, b} : Finset V)
    omega
  obtain ⟨c, hc_mem, d, hd_mem, hcd_ne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v0 \ ({a, b} : Finset V)).card)
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem hd_mem
  obtain ⟨hv0c, hca, hcb⟩ := hc_mem
  obtain ⟨hv0d, hda, hdb⟩ := hd_mem
  have hnac : ¬ G.Adj a c := fun h => by
    rcases huniq c a hv0c hv0a h.symm with rfl | rfl <;> contradiction
  have hnad : ¬ G.Adj a d := fun h => by
    rcases huniq d a hv0d hv0a h.symm with rfl | rfl <;> contradiction
  have hnbc : ¬ G.Adj b c := fun h => by
    rcases huniq c b hv0c hv0b h.symm with rfl | rfl <;> contradiction
  have hnbd : ¬ G.Adj b d := fun h => by
    rcases huniq d b hv0d hv0b h.symm with rfl | rfl <;> contradiction
  have hncd : ¬ G.Adj c d := fun h => by
    rcases huniq c d hv0c hv0d h with rfl | rfl <;> contradiction
  let R : Finset V := {v0, a, b, c, d}
  have ha_ext : ∃ w : V, G.Adj a w ∧ w ∉ R := by
    apply exists_fresh_nbr hmin a R
    refine (Finset.card_le_card (t := ({v0, b} : Finset V)) ?_).trans Finset.card_le_two
    intro x hx
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_singleton] at hx ⊢
    rcases hx.2 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx.1 (G.loopless.irrefl _)
    · exact Or.inr rfl
    · exact absurd hx.1 hnac
    · exact absurd hx.1 hnad
  have hb_ext : ∃ w : V, G.Adj b w ∧ w ∉ R := by
    apply exists_fresh_nbr hmin b R
    refine (Finset.card_le_card (t := ({v0, a} : Finset V)) ?_).trans Finset.card_le_two
    intro x hx
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_singleton] at hx ⊢
    rcases hx.2 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hx.1 (G.loopless.irrefl _)
    · exact absurd hx.1 hnbc
    · exact absurd hx.1 hnbd
  have hc_ext : ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj c w1 ∧ G.Adj c w2 ∧ w1 ∉ R ∧ w2 ∉ R := by
    apply exists_two_fresh_nbrs hmin c R
    refine (Finset.card_le_card (t := ({v0} : Finset V)) ?_).trans (by simp)
    intro x hx
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_singleton] at hx ⊢
    rcases hx.2 with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hx.1.symm hnac
    · exact absurd hx.1.symm hnbc
    · exact absurd hx.1 (G.loopless.irrefl _)
    · exact absurd hx.1 hncd
  have hd_ext : ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj d w1 ∧ G.Adj d w2 ∧ w1 ∉ R ∧ w2 ∉ R := by
    apply exists_two_fresh_nbrs hmin d R
    refine (Finset.card_le_card (t := ({v0} : Finset V)) ?_).trans (by simp)
    intro x hx
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_singleton] at hx ⊢
    rcases hx.2 with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hx.1.symm hnad
    · exact absurd hx.1.symm hnbd
    · exact absurd hx.1.symm hncd
    · exact absurd hx.1 (G.loopless.irrefl _)
  obtain ⟨a', haa', ha'R⟩ := ha_ext
  obtain ⟨b', hbb', hb'R⟩ := hb_ext
  obtain ⟨c1, c2, hc12, hcc1, hcc2, hc1R, hc2R⟩ := hc_ext
  obtain ⟨d1, d2, hd12, hdd1, hdd2, hd1R, hd2R⟩ := hd_ext
  let g1 : Fin 2 → V := fun i => if i = 0 then a else b
  let g2 : Fin 2 → V := fun i => if i = 0 then c else d
  let h1 : Fin 2 → V := fun i => if i = 0 then a' else b'
  let h2 : Fin 2 → Fin 2 → V := fun i r =>
    if i = 0 then (if r = 0 then c1 else c2) else (if r = 0 then d1 else d2)
  have hbase_g1 : ∀ i, G.Adj v0 (g1 i) := fun i => by fin_cases i <;> simpa [g1]
  have hbase_g2 : ∀ i, G.Adj v0 (g2 i) := fun i => by fin_cases i <;> simpa [g2]
  have hbase_g1_adj : G.Adj (g1 0) (g1 1) := hab
  have hbase_g2_nadj : ¬ G.Adj (g2 0) (g2 1) := hncd
  have hbase_h1 : ∀ i, G.Adj (g1 i) (h1 i) := fun i => by fin_cases i <;> simpa [g1, h1]
  have hbase_h2 : ∀ i r, G.Adj (g2 i) (h2 i r) := fun i r => by
    fin_cases i <;> fin_cases r <;> simpa [g2, h2]
  have hbase_g1_inj : Function.Injective g1 := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab.ne
    · exact absurd hij hab.ne.symm
    · rfl
  have hbase_g2_inj : Function.Injective g2 := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hcd_ne
    · exact absurd hij hcd_ne.symm
    · rfl
  have hbase_g12 : ∀ i j, g1 i ≠ g2 j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [g1, g2, Ne.symm hca, Ne.symm hda, Ne.symm hcb, Ne.symm hdb]
  have hbase_h1_R : ∀ i, h1 i ≠ v0 ∧ (∀ j, h1 i ≠ g1 j) ∧ (∀ j, h1 i ≠ g2 j) := by
    intro i
    have hiR : h1 i ∉ R := by fin_cases i <;> simpa [h1]
    refine ⟨fun h => hiR (by simp [R, h]), fun j h => ?_, fun j h => ?_⟩
    · fin_cases j <;> exact hiR (by simp [R, g1] at h ⊢; simp [h])
    · fin_cases j <;> exact hiR (by simp [R, g2] at h ⊢; simp [h])
  have hbase_h2_R : ∀ i r, h2 i r ≠ v0 ∧ (∀ j, h2 i r ≠ g1 j) ∧ (∀ j, h2 i r ≠ g2 j) := by
    intro i r
    have hiR : h2 i r ∉ R := by fin_cases i <;> fin_cases r <;> simpa [h2]
    refine ⟨fun h => hiR (by simp [R, h]), fun j h => ?_, fun j h => ?_⟩
    · fin_cases j <;> exact hiR (by simp [R, g1] at h ⊢; simp [h])
    · fin_cases j <;> exact hiR (by simp [R, g2] at h ⊢; simp [h])
  have hbase_h1_inj : Function.Injective h1 := by
    intro i j hij
    by_contra hne
    have hv := sep_of_hc4 hc4 (hbase_g1 i) (hbase_g1 j) (hbase_g1_inj.ne hne)
      (hbase_h1 i) (hij ▸ hbase_h1 j)
    exact (hbase_h1_R i).1 hv
  have hbase_h2_inj : ∀ i j r s, h2 i r = h2 j s → i = j ∧ r = s := by
    intro i j r s hij
    by_cases heq : i = j
    · subst heq
      refine ⟨rfl, ?_⟩
      fin_cases i <;> fin_cases r <;> fin_cases s
      · rfl
      · exact absurd hij hc12
      · exact absurd hij hc12.symm
      · rfl
      · rfl
      · exact absurd hij hd12
      · exact absurd hij hd12.symm
      · rfl
    · have hv := sep_of_hc4 hc4 (hbase_g2 i) (hbase_g2 j) (hbase_g2_inj.ne heq)
        (hbase_h2 i r) (hij ▸ hbase_h2 j s)
      exact absurd hv (hbase_h2_R i r).1
  have hbase_h12 : ∀ i j r, h1 i ≠ h2 j r := by
    intro i j r hij
    have hv := sep_of_hc4 hc4 (hbase_g1 i) (hbase_g2 j) (hbase_g12 i j)
      (hbase_h1 i) (hij ▸ hbase_h2 j r)
    exact (hbase_h1_R i).1 hv
  have hbase_v0_h1 : ∀ i, ¬ G.Adj v0 (h1 i) := by
    intro i hadj
    fin_cases i
    · have hEq := nbr_deg_le_one hc4 hv0a hv0b hadj hab haa'
      exact (hbase_h1_R 0).2.1 1 hEq.symm
    · have hEq := nbr_deg_le_one hc4 hv0b hv0a hadj hab.symm hbb'
      exact (hbase_h1_R 1).2.1 0 hEq.symm
  have hbase_v0_h2 : ∀ i r, ¬ G.Adj v0 (h2 i r) := by
    intro i r hadj
    rcases huniq (g2 i) (h2 i r) (hbase_g2 i) hadj (hbase_h2 i r) with h | h
    · exact hbase_g12 0 i h.symm
    · exact hbase_g12 1 i h.symm
  by_cases hc2a : ∃ i j r : Fin 2, G.Adj (h1 i) (h2 j r)
  · left
    obtain ⟨i0, j0, r0, hadj⟩ := hc2a
    let σ1 : Equiv.Perm (Fin 2) := Equiv.swap 0 i0
    let σ2 : Equiv.Perm (Fin 2) := Equiv.swap 0 j0
    let τ : Fin 2 → Equiv.Perm (Fin 2) := fun _ => Equiv.swap 0 r0
    obtain ⟨hinj, hedge, hnedge⟩ := case2_base_ok v0 g1 g2 h1 h2 hbase_g1 hbase_g2 hbase_g1_adj
      hbase_g2_nadj hbase_h1 hbase_h2 hbase_g1_inj hbase_g2_inj hbase_g12 hbase_h1_R hbase_h2_R
      hbase_h1_inj hbase_h2_inj hbase_h12 hbase_v0_h1 hbase_v0_h2 σ1 σ2 τ
    refine ⟨_, hinj, ?_, hnedge⟩
    intro e he
    have he' : e = (5, 7) ∨ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10)] : List (Nat × Nat)) := by
      revert e he; decide
    rcases he' with rfl | hmem
    · refine ⟨by decide, by decide, ?_⟩
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
          dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      change G.Adj (h1 (σ1 0)) (h2 (σ2 0) (τ 0 0))
      simpa [σ1, σ2, τ] using hadj
    · exact hedge e hmem
  · push Not at hc2a
    by_cases hc2b : ∃ r s : Fin 2, G.Adj (h2 0 r) (h2 1 s)
    · right; left
      obtain ⟨r0, s0, hadj⟩ := hc2b
      let τ : Fin 2 → Equiv.Perm (Fin 2) := fun j => if j = 0 then Equiv.swap 0 r0 else Equiv.swap 0 s0
      obtain ⟨hinj, hedge, hnedge⟩ := case2_base_ok v0 g1 g2 h1 h2 hbase_g1 hbase_g2 hbase_g1_adj
        hbase_g2_nadj hbase_h1 hbase_h2 hbase_g1_inj hbase_g2_inj hbase_g12 hbase_h1_R hbase_h2_R
        hbase_h1_inj hbase_h2_inj hbase_h12 hbase_v0_h1 hbase_v0_h2 1 1 τ
      refine ⟨_, hinj, ?_, ?_⟩
      · intro e he
        have he' : e = (7, 9) ∨ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10)] : List (Nat × Nat)) := by
          revert e he; decide
        rcases he' with rfl | hmem
        · refine ⟨by decide, by decide, ?_⟩
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
              dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          change G.Adj (h2 0 (τ 0 0)) (h2 1 (τ 1 0))
          simpa [τ] using hadj
        · exact hedge e hmem
      · intro e he
        have he' : e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] : List (Nat × Nat)) ∨
            (e.1 < 11 ∧ e.2 < 11 ∧ 5 ≤ e.1 ∧ e.1 ≤ 6 ∧ 7 ≤ e.2 ∧ e.2 ≤ 10) := by
          revert e he; decide
        rcases he' with hmem | ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩
        · exact hnedge e hmem
        · refine ⟨h1e, h2e, ?_⟩
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos ⟨h1lo, h1hi⟩,
              dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨h2lo, h2hi⟩]
          exact hc2a _ _ _
    · right; right
      push Not at hc2b
      obtain ⟨hinj, hedge, hnedge⟩ := case2_base_ok v0 g1 g2 h1 h2 hbase_g1 hbase_g2 hbase_g1_adj
        hbase_g2_nadj hbase_h1 hbase_h2 hbase_g1_inj hbase_g2_inj hbase_g12 hbase_h1_R hbase_h2_R
        hbase_h1_inj hbase_h2_inj hbase_h12 hbase_v0_h1 hbase_v0_h2 1 1 (fun _ => 1)
      refine ⟨_, hinj, hedge, ?_⟩
      intro e he
      have he' : e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] : List (Nat × Nat)) ∨
          (e.1 < 11 ∧ e.2 < 11 ∧ 5 ≤ e.1 ∧ e.1 ≤ 6 ∧ 7 ≤ e.2 ∧ e.2 ≤ 10) ∨
          (e.1 < 11 ∧ e.2 < 11 ∧ 7 ≤ e.1 ∧ e.1 ≤ 8 ∧ 9 ≤ e.2 ∧ e.2 ≤ 10) := by
        revert e he; decide
      rcases he' with hmem | ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩ | ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩
      · exact hnedge e hmem
      · refine ⟨h1e, h2e, ?_⟩
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos ⟨h1lo, h1hi⟩,
            dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨h2lo, h2hi⟩]
        exact hc2a _ _ _
      · refine ⟨h1e, h2e, ?_⟩
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
            dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hidx1 : (⟨(e.1 - 7) / 2, by omega⟩ : Fin 2) = 0 := by ext; dsimp; omega
        have hidx2 : (⟨(e.2 - 7) / 2, by omega⟩ : Fin 2) = 1 := by ext; dsimp; omega
        rw [hidx1, hidx2]
        exact hc2b _ _

theorem noncubic_case12_patterns {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (hv : ∃ v0 : V, 4 ≤ G.degree v0 ∧ (∃ a b : V, G.Adj v0 a ∧ G.Adj v0 b ∧ G.Adj a b)) :
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 9 → j < 9 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 7)] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 9 → j < 9 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4), (1, 5), (2, 6), (3, 7), (4, 8)] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] : List (Nat × Nat)),
        e.1 < 9 ∧ e.2 < 9 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 7)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10), (7, 9)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (5, 7), (5, 8), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9), (6, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (5, 7), (5, 8), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9), (6, 10), (7, 9), (7, 10), (8, 9), (8, 10)] : List (Nat × Nat)),
        e.1 < 11 ∧ e.2 < 11 ∧ ¬ G.Adj (f e.1) (f e.2))) := by
  obtain ⟨v0, hv0, a, b, hv0a, hv0b, hab⟩ := hv
  by_cases hbow : ∃ c d : V, G.Adj v0 c ∧ G.Adj v0 d ∧ G.Adj c d ∧ c ≠ a ∧ c ≠ b
  · obtain ⟨c, d, hv0c, hv0d, hcd, hca, hcb⟩ := hbow
    have hda : d ≠ a := by
      rintro rfl
      exact hcb (nbr_deg_le_one hc4 hv0a hv0b hv0c hab hcd.symm).symm
    have hdb : d ≠ b := by
      rintro rfl
      exact hca (nbr_deg_le_one hc4 hv0b hv0a hv0c hab.symm hcd.symm).symm
    rcases case1_patterns hmin hc4 hv0a hv0b hv0c hv0d hab hcd hca.symm hda.symm hcb.symm hdb.symm with h1a | h1b
    · exact Or.inl h1a
    · exact Or.inr (Or.inl h1b)
  · push Not at hbow
    have huniq : ∀ x y : V, G.Adj v0 x → G.Adj v0 y → G.Adj x y → x = a ∨ x = b := by
      intro x y hx hy hxy
      by_contra hne
      push Not at hne
      exact hne.2 (hbow x y hx hy hxy hne.1)
    rcases case2_patterns hmin hc4 hv0 hv0a hv0b hab huniq with h2a | h2b | h2c
    · exact Or.inr (Or.inr (Or.inl h2a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2b)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2c)))

private theorem case3_base_ok {V : Type*} {G : SimpleGraph V}
    (v0 : V) (g : Fin 4 → V) (h : Fin 4 → Fin 2 → V)
    (hg_adj : ∀ i, G.Adj v0 (g i))
    (hg_inj : Function.Injective g)
    (hh_adj : ∀ i r, G.Adj (g i) (h i r))
    (hh_R : ∀ i r, h i r ≠ v0 ∧ ∀ j, h i r ≠ g j)
    (hh_inj : ∀ i j r s, h i r = h j s → i = j ∧ r = s)
    (hg_nadj : ∀ i j, ¬ G.Adj (g i) (g j))
    (hv0_hnadj : ∀ i r, ¬ G.Adj v0 (h i r))
    (σ : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 2)) :
    (∀ ⦃i j⦄, i < 13 → j < 13 →
      (if hA : 1 ≤ i ∧ i ≤ 4 then g (σ ⟨i - 1, by omega⟩)
       else if hB : 5 ≤ i ∧ i ≤ 12 then h (σ ⟨(i - 5) / 2, by omega⟩) (τ ⟨(i - 5) / 2, by omega⟩ ⟨(i - 5) % 2, by omega⟩)
       else v0) =
      (if hA : 1 ≤ j ∧ j ≤ 4 then g (σ ⟨j - 1, by omega⟩)
       else if hB : 5 ≤ j ∧ j ≤ 12 then h (σ ⟨(j - 5) / 2, by omega⟩) (τ ⟨(j - 5) / 2, by omega⟩ ⟨(j - 5) % 2, by omega⟩)
       else v0) → i = j) ∧
    (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)),
      e.1 < 13 ∧ e.2 < 13 ∧
      G.Adj
        (if hA : 1 ≤ e.1 ∧ e.1 ≤ 4 then g (σ ⟨e.1 - 1, by omega⟩)
         else if hB : 5 ≤ e.1 ∧ e.1 ≤ 12 then h (σ ⟨(e.1 - 5) / 2, by omega⟩) (τ ⟨(e.1 - 5) / 2, by omega⟩ ⟨(e.1 - 5) % 2, by omega⟩)
         else v0)
        (if hA : 1 ≤ e.2 ∧ e.2 ≤ 4 then g (σ ⟨e.2 - 1, by omega⟩)
         else if hB : 5 ≤ e.2 ∧ e.2 ≤ 12 then h (σ ⟨(e.2 - 5) / 2, by omega⟩) (τ ⟨(e.2 - 5) / 2, by omega⟩ ⟨(e.2 - 5) % 2, by omega⟩)
         else v0)) ∧
    (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] : List (Nat × Nat)),
      e.1 < 13 ∧ e.2 < 13 ∧
      ¬ G.Adj
        (if hA : 1 ≤ e.1 ∧ e.1 ≤ 4 then g (σ ⟨e.1 - 1, by omega⟩)
         else if hB : 5 ≤ e.1 ∧ e.1 ≤ 12 then h (σ ⟨(e.1 - 5) / 2, by omega⟩) (τ ⟨(e.1 - 5) / 2, by omega⟩ ⟨(e.1 - 5) % 2, by omega⟩)
         else v0)
        (if hA : 1 ≤ e.2 ∧ e.2 ≤ 4 then g (σ ⟨e.2 - 1, by omega⟩)
         else if hB : 5 ≤ e.2 ∧ e.2 ≤ 12 then h (σ ⟨(e.2 - 5) / 2, by omega⟩) (τ ⟨(e.2 - 5) / 2, by omega⟩ ⟨(e.2 - 5) % 2, by omega⟩)
         else v0)) := by
  have hpi : Function.Injective (fun i => g (σ i)) := hg_inj.comp σ.injective
  have hqi : ∀ i j r s, h (σ i) (τ i r) = h (σ j) (τ j s) → i = j ∧ r = s := by
    intro i j r s heq
    obtain ⟨h1', h2'⟩ := hh_inj _ _ _ _ heq
    have hij : i = j := σ.injective h1'
    subst hij
    exact ⟨rfl, (τ i).injective h2'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj heq
    split_ifs at heq with hi1 hi2 hj1 hj2
    all_goals first
      | omega
      | exact absurd heq (hg_adj _).ne
      | exact absurd heq (hg_adj _).ne.symm
      | exact absurd heq (hh_R _ _).1
      | exact absurd heq (hh_R _ _).1.symm
      | exact absurd heq ((hh_R _ _).2 _)
      | exact absurd heq ((hh_R _ _).2 _).symm
      | (have h' := congrArg Fin.val (hpi heq); dsimp at h'; omega)
      | (obtain ⟨ha', hb'⟩ := hqi _ _ _ _ heq
         have h1' := congrArg Fin.val ha'; have h2' := congrArg Fin.val hb'
         dsimp at h1' h2'; omega)
  · have hspec : ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧
        ((e.1 = 0 ∧ 1 ≤ e.2 ∧ e.2 ≤ 4) ∨
         (1 ≤ e.1 ∧ e.1 ≤ 4 ∧ 5 ≤ e.2 ∧ e.2 ≤ 12 ∧ (e.2 - 5) / 2 = e.1 - 1)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with ⟨rfl, hlo, hhi⟩ | ⟨hlo1, hhi1, hlo2, hhi2, hdiv⟩
    · rw [dif_neg (by omega), dif_neg (by omega), dif_pos ⟨hlo, hhi⟩]
      exact hg_adj _
    · rw [dif_pos ⟨hlo1, hhi1⟩, dif_neg (by omega), dif_pos ⟨hlo2, hhi2⟩]
      have : (⟨(v - 5) / 2, by omega⟩ : Fin 4) = ⟨u - 1, by omega⟩ := by ext; dsimp; omega
      rw [this]; exact hh_adj _ _
  · have hspec : ∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧
        ((1 ≤ e.1 ∧ e.1 ≤ 4 ∧ 1 ≤ e.2 ∧ e.2 ≤ 4) ∨
         (e.1 = 0 ∧ 5 ≤ e.2 ∧ e.2 ≤ 12)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with ⟨hlo1, hhi1, hlo2, hhi2⟩ | ⟨rfl, hlo, hhi⟩
    · rw [dif_pos ⟨hlo1, hhi1⟩, dif_pos ⟨hlo2, hhi2⟩]
      exact hg_nadj _ _
    · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨hlo, hhi⟩]
      exact hv0_hnadj _ _

private theorem case3_cross_patterns {V : Type*} {G : SimpleGraph V}
    (v0 : V) (g : Fin 4 → V) (h : Fin 4 → Fin 2 → V)
    (hg_adj : ∀ i, G.Adj v0 (g i))
    (hg_inj : Function.Injective g)
    (hh_adj : ∀ i r, G.Adj (g i) (h i r))
    (hh_R : ∀ i r, h i r ≠ v0 ∧ ∀ j, h i r ≠ g j)
    (hh_inj : ∀ i j r s, h i r = h j s → i = j ∧ r = s)
    (hg_nadj : ∀ i j, ¬ G.Adj (g i) (g j))
    (hv0_hnadj : ∀ i r, ¬ G.Adj v0 (h i r))
    (h57 : G.Adj (h 0 0) (h 1 0)) :
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (5, 9)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (6, 9)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 9), (7, 9), (5, 10), (7, 10), (5, 11), (7, 11), (5, 12), (7, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (9, 11)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 9), (5, 10), (5, 11), (5, 12), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 9), (5, 10), (5, 11), (5, 12), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) := by
  by_cases hc3a1 : ∃ (b1 b2 : Bool) (s : Fin 2),
      G.Adj (h (if b1 then 1 else 0) 0) (h (if b2 then 3 else 2) s)
  · left
    obtain ⟨b1, b2, s1, hadj1⟩ := hc3a1
    let ρ1 : Equiv.Perm (Fin 4) := if b1 then Equiv.swap 0 1 else 1
    let ρ2 : Equiv.Perm (Fin 4) := if b2 then Equiv.swap 2 3 else 1
    let ρ : Equiv.Perm (Fin 4) := ρ1.trans ρ2
    let τ : Fin 4 → Equiv.Perm (Fin 2) := fun k =>
      if k = 2 then Equiv.swap 0 s1 else 1
    obtain ⟨hinj, hedge, hnedge⟩ :=
      case3_base_ok v0 g h hg_adj hg_inj hh_adj hh_R hh_inj hg_nadj hv0_hnadj ρ τ
    have hρ0 : ρ 0 = if b1 then 1 else 0 := by cases b1 <;> cases b2 <;> decide
    have hρ1 : ρ 1 = if b1 then 0 else 1 := by cases b1 <;> cases b2 <;> decide
    have hρ2 : ρ 2 = if b2 then 3 else 2 := by cases b1 <;> cases b2 <;> decide
    refine ⟨_, hinj, ?_, hnedge⟩
    intro e he
    have he' : e = (5, 7) ∨ e = (5, 9) ∨
        e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)) := by
      revert e he; decide
    rcases he' with rfl | rfl | hmem
    · refine ⟨by decide, by decide, ?_⟩
      rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
      change G.Adj (h (ρ 0) (τ 0 0)) (h (ρ 1) (τ 1 0))
      have h0 : τ 0 0 = 0 := by simp [τ]
      have h1 : τ 1 0 = 0 := by simp [τ]
      rw [h0, h1, hρ0, hρ1]
      cases b1
      · exact h57
      · exact h57.symm
    · refine ⟨by decide, by decide, ?_⟩
      rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
      change G.Adj (h (ρ 0) (τ 0 0)) (h (ρ 2) (τ 2 0))
      have h0 : τ 0 0 = 0 := by simp [τ]
      have h2 : τ 2 0 = s1 := by simp [τ]
      rw [h0, h2, hρ0, hρ2]
      exact hadj1
    · exact hedge e hmem
  · push Not at hc3a1
    by_cases hc3a2 : ∃ (b1 b2 : Bool) (s : Fin 2),
        G.Adj (h (if b1 then 1 else 0) 1) (h (if b2 then 3 else 2) s)
    · right; left
      obtain ⟨b1, b2, s1, hadj2⟩ := hc3a2
      let ρ1 : Equiv.Perm (Fin 4) := if b1 then Equiv.swap 0 1 else 1
      let ρ2 : Equiv.Perm (Fin 4) := if b2 then Equiv.swap 2 3 else 1
      let ρ : Equiv.Perm (Fin 4) := ρ1.trans ρ2
      let τ : Fin 4 → Equiv.Perm (Fin 2) := fun k =>
        if k = 2 then Equiv.swap 0 s1 else 1
      obtain ⟨hinj, hedge, hnedge⟩ :=
        case3_base_ok v0 g h hg_adj hg_inj hh_adj hh_R hh_inj hg_nadj hv0_hnadj ρ τ
      have hρ0 : ρ 0 = if b1 then 1 else 0 := by cases b1 <;> cases b2 <;> decide
      have hρ1 : ρ 1 = if b1 then 0 else 1 := by cases b1 <;> cases b2 <;> decide
      have hρ2 : ρ 2 = if b2 then 3 else 2 := by cases b1 <;> cases b2 <;> decide
      have hρ3 : ρ 3 = if b2 then 2 else 3 := by cases b1 <;> cases b2 <;> decide
      refine ⟨_, hinj, ?_, ?_⟩
      · intro e he
        have he' : e = (5, 7) ∨ e = (6, 9) ∨
            e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)) := by
          revert e he; decide
        rcases he' with rfl | rfl | hmem
        · refine ⟨by decide, by decide, ?_⟩
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          change G.Adj (h (ρ 0) (τ 0 0)) (h (ρ 1) (τ 1 0))
          have h0 : τ 0 0 = 0 := by simp [τ]
          have h1 : τ 1 0 = 0 := by simp [τ]
          rw [h0, h1, hρ0, hρ1]
          cases b1
          · exact h57
          · exact h57.symm
        · refine ⟨by decide, by decide, ?_⟩
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          change G.Adj (h (ρ 0) (τ 0 1)) (h (ρ 2) (τ 2 0))
          have h0 : τ 0 1 = 1 := by simp [τ]
          have h2 : τ 2 0 = s1 := by simp [τ]
          rw [h0, h2, hρ0, hρ2]
          exact hadj2
        · exact hedge e hmem
      · intro e he
        have he' : e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] : List (Nat × Nat)) ∨
            (e.1 < 13 ∧ e.2 < 13 ∧ (e.1 = 5 ∨ e.1 = 7) ∧ 9 ≤ e.2 ∧ e.2 ≤ 12) := by
          revert e he; decide
        rcases he' with hmem | ⟨h1e, h2e, he1, hlo2, hhi2⟩
        · exact hnedge e hmem
        · refine ⟨h1e, h2e, ?_⟩
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hmod : (⟨(e.1 - 5) % 2, by omega⟩ : Fin 2) = 0 := by ext; dsimp; omega
          have hdiv1 : (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 0 ∨ (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 1 := by
            rcases he1 with h5 | h7
            · left; ext; dsimp; omega
            · right; ext; dsimp; omega
          have hdiv2 : (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 2 ∨ (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 3 := by
            have : (e.2 - 5) / 2 = 2 ∨ (e.2 - 5) / 2 = 3 := by omega
            rcases this with h2' | h3'
            · left; ext; dsimp; exact h2'
            · right; ext; dsimp; exact h3'
          rw [hmod]
          rcases hdiv1 with hL | hL <;> rcases hdiv2 with hR | hR <;> rw [hL, hR]
          · have hA : τ 0 0 = 0 := by simp [τ]
            rw [hA, hρ0, hρ2]; exact hc3a1 b1 b2 _
          · have hA : τ 0 0 = 0 := by simp [τ]
            have hB : ρ 3 = if !b2 then 3 else 2 := by cases b2 <;> simpa using hρ3
            rw [hA, hρ0, hB]; exact hc3a1 b1 (!b2) _
          · have hA : τ 1 0 = 0 := by simp [τ]
            have hB : ρ 1 = if !b1 then 1 else 0 := by cases b1 <;> simpa using hρ1
            rw [hA, hB, hρ2]; exact hc3a1 (!b1) b2 _
          · have hA : τ 1 0 = 0 := by simp [τ]
            have hB1 : ρ 1 = if !b1 then 1 else 0 := by cases b1 <;> simpa using hρ1
            have hB2 : ρ 3 = if !b2 then 3 else 2 := by cases b2 <;> simpa using hρ3
            rw [hA, hB1, hB2]; exact hc3a1 (!b1) (!b2) _
    · push Not at hc3a2
      have hno_12_34 : ∀ (i j : Fin 4) (r s : Fin 2), (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
          ¬ G.Adj (h i r) (h j s) := by
        intro i j r s hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> fin_cases r
        · exact hc3a1 false false s
        · exact hc3a2 false false s
        · exact hc3a1 false true s
        · exact hc3a2 false true s
        · exact hc3a1 true false s
        · exact hc3a2 true false s
        · exact hc3a1 true true s
        · exact hc3a2 true true s
      by_cases hc3a3 : ∃ r s : Fin 2, G.Adj (h 2 r) (h 3 s)
      · right; right; left
        obtain ⟨r1, s1, hadj3⟩ := hc3a3
        let τ : Fin 4 → Equiv.Perm (Fin 2) := fun k =>
          if k = 2 then Equiv.swap 0 r1 else if k = 3 then Equiv.swap 0 s1 else 1
        obtain ⟨hinj, hedge, hnedge⟩ :=
          case3_base_ok v0 g h hg_adj hg_inj hh_adj hh_R hh_inj hg_nadj hv0_hnadj 1 τ
        refine ⟨_, hinj, ?_, ?_⟩
        · intro e he
          have he' : e = (5, 7) ∨ e = (9, 11) ∨
              e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)) := by
            revert e he; decide
          rcases he' with rfl | rfl | hmem
          · refine ⟨by decide, by decide, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            change G.Adj (h 0 (τ 0 0)) (h 1 (τ 1 0))
            have h0 : τ 0 0 = 0 := by simp [τ]
            have h1 : τ 1 0 = 0 := by simp [τ]
            rw [h0, h1]; exact h57
          · refine ⟨by decide, by decide, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            change G.Adj (h 2 (τ 2 0)) (h 3 (τ 3 0))
            have h2 : τ 2 0 = r1 := by simp [τ]
            have h3 : τ 3 0 = s1 := by simp [τ]
            rw [h2, h3]; exact hadj3
          · exact hedge e hmem
        · intro e he
          have he' : e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] : List (Nat × Nat)) ∨
              (e.1 < 13 ∧ e.2 < 13 ∧ 5 ≤ e.1 ∧ e.1 ≤ 8 ∧ 9 ≤ e.2 ∧ e.2 ≤ 12) := by
            revert e he; decide
          rcases he' with hmem | ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩
          · exact hnedge e hmem
          · refine ⟨h1e, h2e, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hi : (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 0 ∨ (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 1 := by
              have : (e.1 - 5) / 2 = 0 ∨ (e.1 - 5) / 2 = 1 := by omega
              rcases this with h0' | h1'
              · left; ext; dsimp; exact h0'
              · right; ext; dsimp; exact h1'
            have hj : (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 2 ∨ (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 3 := by
              have : (e.2 - 5) / 2 = 2 ∨ (e.2 - 5) / 2 = 3 := by omega
              rcases this with h2' | h3'
              · left; ext; dsimp; exact h2'
              · right; ext; dsimp; exact h3'
            exact hno_12_34 _ _ _ _ hi hj
      · right; right; right
        push Not at hc3a3
        obtain ⟨hinj, hedge, hnedge⟩ :=
          case3_base_ok v0 g h hg_adj hg_inj hh_adj hh_R hh_inj hg_nadj hv0_hnadj 1 (fun _ => 1)
        refine ⟨_, hinj, ?_, ?_⟩
        · intro e he
          have he' : e = (5, 7) ∨
              e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)) := by
            revert e he; decide
          rcases he' with rfl | hmem
          · refine ⟨by decide, by decide, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            exact h57
          · exact hedge e hmem
        · intro e he
          have he' : e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] : List (Nat × Nat)) ∨
              (e.1 < 13 ∧ e.2 < 13 ∧ 5 ≤ e.1 ∧ e.1 ≤ 8 ∧ 9 ≤ e.2 ∧ e.2 ≤ 12) ∨
              (e.1 < 13 ∧ e.2 < 13 ∧ 9 ≤ e.1 ∧ e.1 ≤ 10 ∧ 11 ≤ e.2 ∧ e.2 ≤ 12) := by
            revert e he; decide
          rcases he' with hmem | ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩ | ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩
          · exact hnedge e hmem
          · refine ⟨h1e, h2e, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hi : (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 0 ∨ (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 1 := by
              have : (e.1 - 5) / 2 = 0 ∨ (e.1 - 5) / 2 = 1 := by omega
              rcases this with h0' | h1'
              · left; ext; dsimp; exact h0'
              · right; ext; dsimp; exact h1'
            have hj : (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 2 ∨ (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 3 := by
              have : (e.2 - 5) / 2 = 2 ∨ (e.2 - 5) / 2 = 3 := by omega
              rcases this with h2' | h3'
              · left; ext; dsimp; exact h2'
              · right; ext; dsimp; exact h3'
            exact hno_12_34 _ _ _ _ hi hj
          · refine ⟨h1e, h2e, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hi : (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 2 := by ext; dsimp; omega
            have hj : (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 3 := by ext; dsimp; omega
            rw [hi, hj]
            exact hc3a3 _ _

private theorem case3_c3c_embed {V : Type*} {G : SimpleGraph V}
    (v0 : V) (g : Fin 4 → V) (h : Fin 4 → Fin 2 → V) (ext : Fin 2 → Fin 2 → V)
    (hg_adj : ∀ i, G.Adj v0 (g i))
    (hg_inj : Function.Injective g)
    (hh_adj : ∀ i r, G.Adj (g i) (h i r))
    (hh_R : ∀ i r, h i r ≠ v0 ∧ ∀ j, h i r ≠ g j)
    (hh_inj : ∀ i j r s, h i r = h j s → i = j ∧ r = s)
    (hg_nadj : ∀ i j, ¬ G.Adj (g i) (g j))
    (hv0_hnadj : ∀ i r, ¬ G.Adj v0 (h i r))
    (hindep : ∀ i j : Fin 4, ∀ r s : Fin 2, ¬ G.Adj (h i r) (h j s))
    (hext_adj : ∀ r s, G.Adj (h 0 r) (ext r s))
    (hext_ne_v0 : ∀ r s, ext r s ≠ v0)
    (hext_ne_g : ∀ r s j, ext r s ≠ g j)
    (hext_ne_h : ∀ r s i t, ext r s ≠ h i t)
    (hext_inj : ∀ r1 r2 s1 s2, ext r1 s1 = ext r2 s2 → r1 = r2 ∧ s1 = s2) :
    ∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 17 → j < 17 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 13), (5, 14), (6, 15), (6, 16)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 10), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ ¬ G.Adj (f e.1) (f e.2)) := by
  let f : Nat → V := fun n =>
    if hA : 1 ≤ n ∧ n ≤ 4 then g ⟨n - 1, by omega⟩
    else if hB : 5 ≤ n ∧ n ≤ 12 then h ⟨(n - 5) / 2, by omega⟩ ⟨(n - 5) % 2, by omega⟩
    else if hC : 13 ≤ n ∧ n ≤ 16 then ext ⟨(n - 13) / 2, by omega⟩ ⟨(n - 13) % 2, by omega⟩
    else v0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hi hj heq
    simp only [f] at heq
    split_ifs at heq with hi1 hi2 hi3 hj1 hj2 hj3
    all_goals first
      | omega
      | exact absurd heq (hg_adj _).ne
      | exact absurd heq (hg_adj _).ne.symm
      | exact absurd heq (hh_R _ _).1
      | exact absurd heq (hh_R _ _).1.symm
      | exact absurd heq ((hh_R _ _).2 _)
      | exact absurd heq ((hh_R _ _).2 _).symm
      | exact absurd heq (hext_ne_v0 _ _)
      | exact absurd heq (hext_ne_v0 _ _).symm
      | exact absurd heq (hext_ne_g _ _ _)
      | exact absurd heq (hext_ne_g _ _ _).symm
      | exact absurd heq (hext_ne_h _ _ _ _)
      | exact absurd heq (hext_ne_h _ _ _ _).symm
      | (have h' := congrArg Fin.val (hg_inj heq); dsimp at h'; omega)
      | (obtain ⟨ha', hb'⟩ := hh_inj _ _ _ _ heq
         have h1' := congrArg Fin.val ha'; have h2' := congrArg Fin.val hb'
         dsimp at h1' h2'; omega)
      | (obtain ⟨ha', hb'⟩ := hext_inj _ _ _ _ heq
         have h1' := congrArg Fin.val ha'; have h2' := congrArg Fin.val hb'
         dsimp at h1' h2'; omega)
  · have hspec : ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 13), (5, 14), (6, 15), (6, 16)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧
        ((e.1 = 0 ∧ 1 ≤ e.2 ∧ e.2 ≤ 4) ∨
         (1 ≤ e.1 ∧ e.1 ≤ 4 ∧ 5 ≤ e.2 ∧ e.2 ≤ 12 ∧ (e.2 - 5) / 2 = e.1 - 1) ∨
         (5 ≤ e.1 ∧ e.1 ≤ 6 ∧ 13 ≤ e.2 ∧ e.2 ≤ 16 ∧ (e.2 - 13) / 2 = e.1 - 5)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with ⟨rfl, hlo, hhi⟩ | ⟨hlo1, hhi1, hlo2, hhi2, hdiv⟩ | ⟨hlo1, hhi1, hlo2, hhi2, hdiv⟩
    · simp only [f]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨hlo, hhi⟩]
      exact hg_adj _
    · simp only [f]
      rw [dif_pos ⟨hlo1, hhi1⟩, dif_neg (by omega), dif_pos ⟨hlo2, hhi2⟩]
      have : (⟨(v - 5) / 2, by omega⟩ : Fin 4) = ⟨u - 1, by omega⟩ := by ext; dsimp; omega
      rw [this]; exact hh_adj _ _
    · simp only [f]
      rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_pos ⟨hlo2, hhi2⟩]
      have h0' : (⟨(u - 5) / 2, by omega⟩ : Fin 4) = 0 := by ext; dsimp; omega
      have hr' : (⟨(v - 13) / 2, by omega⟩ : Fin 2) = ⟨(u - 5) % 2, by omega⟩ := by ext; dsimp; omega
      rw [h0', hr']; exact hext_adj _ _
  · have hspec : ∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 10), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧
        ((1 ≤ e.1 ∧ e.1 ≤ 4 ∧ 1 ≤ e.2 ∧ e.2 ≤ 4) ∨
         (e.1 = 0 ∧ 5 ≤ e.2 ∧ e.2 ≤ 12) ∨
         (5 ≤ e.1 ∧ e.1 ≤ 12 ∧ 5 ≤ e.2 ∧ e.2 ≤ 12)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with ⟨hlo1, hhi1, hlo2, hhi2⟩ | ⟨rfl, hlo, hhi⟩ | ⟨hlo1, hhi1, hlo2, hhi2⟩
    · simp only [f]
      rw [dif_pos ⟨hlo1, hhi1⟩, dif_pos ⟨hlo2, hhi2⟩]
      exact hg_nadj _ _
    · simp only [f]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_pos ⟨hlo, hhi⟩]
      exact hv0_hnadj _ _
    · simp only [f]
      rw [dif_neg (by omega), dif_pos ⟨hlo1, hhi1⟩, dif_neg (by omega), dif_pos ⟨hlo2, hhi2⟩]
      exact hindep _ _ _ _

private theorem case3_c3c {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (v0 : V) (g : Fin 4 → V) (h : Fin 4 → Fin 2 → V)
    (hg_adj : ∀ i, G.Adj v0 (g i))
    (hg_inj : Function.Injective g)
    (hh_adj : ∀ i r, G.Adj (g i) (h i r))
    (hh_R : ∀ i r, h i r ≠ v0 ∧ ∀ j, h i r ≠ g j)
    (hh_inj : ∀ i j r s, h i r = h j s → i = j ∧ r = s)
    (hg_nadj : ∀ i j, ¬ G.Adj (g i) (g j))
    (hv0_hnadj : ∀ i r, ¬ G.Adj v0 (h i r))
    (hindep : ∀ i j : Fin 4, ∀ r s : Fin 2, ¬ G.Adj (h i r) (h j s)) :
    ∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 17 → j < 17 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 13), (5, 14), (6, 15), (6, 16)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 10), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ ¬ G.Adj (f e.1) (f e.2)) := by
  let S : Finset V :=
    (insert v0 (Finset.univ.image g)) ∪ Finset.univ.image (fun p : Fin 4 × Fin 2 => h p.1 p.2)
  have h56_ext : ∀ r : Fin 2, ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj (h 0 r) w1 ∧ G.Adj (h 0 r) w2 ∧ w1 ∉ S ∧ w2 ∉ S := by
    intro r
    apply exists_two_fresh_nbrs hmin (h 0 r) S
    refine (Finset.card_le_card (t := ({g 0} : Finset V)) ?_).trans (by simp)
    intro x hx
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, S, mem_union, mem_insert,
      mem_image, mem_univ, true_and, Prod.exists, mem_singleton] at hx ⊢
    rcases hx.2 with (rfl | ⟨j, rfl⟩) | ⟨j, s, rfl⟩
    · exact absurd hx.1.symm (hv0_hnadj 0 r)
    · by_cases hj0 : j = 0
      · subst hj0; rfl
      · have hv := sep_of_hc4 hc4 (hg_adj 0) (hg_adj j) (hg_inj.ne (Ne.symm hj0))
          (hh_adj 0 r) hx.1.symm
        exact absurd hv (hh_R 0 r).1
    · exact absurd hx.1 (hindep 0 j r s)
  obtain ⟨e00, e01, he0_ne, he00_adj, he01_adj, he00_S, he01_S⟩ := h56_ext 0
  obtain ⟨e10, e11, he1_ne, he10_adj, he11_adj, he10_S, he11_S⟩ := h56_ext 1
  let ext : Fin 2 → Fin 2 → V := fun r s =>
    if r = 0 then (if s = 0 then e00 else e01) else (if s = 0 then e10 else e11)
  have hext_adj : ∀ r s, G.Adj (h 0 r) (ext r s) := fun r s => by
    fin_cases r <;> fin_cases s <;> simpa [ext]
  have hext_S : ∀ r s, ext r s ∉ S := fun r s => by
    fin_cases r <;> fin_cases s <;> simpa [ext]
  have hext_ne_v0 : ∀ r s, ext r s ≠ v0 := fun r s heq =>
    hext_S r s (by
      simp only [S, mem_union, mem_insert]
      exact Or.inl (Or.inl heq))
  have hext_ne_g : ∀ r s j, ext r s ≠ g j := fun r s j heq =>
    hext_S r s (by
      simp only [S, mem_union, mem_insert, mem_image, mem_univ, true_and]
      exact Or.inl (Or.inr ⟨j, heq.symm⟩))
  have hext_ne_h : ∀ r s i t, ext r s ≠ h i t := fun r s i t heq =>
    hext_S r s (by
      simp only [S, mem_union, mem_image, mem_univ, true_and, Prod.exists]
      exact Or.inr ⟨i, t, heq.symm⟩)
  have hext_inj : ∀ r1 r2 s1 s2, ext r1 s1 = ext r2 s2 → r1 = r2 ∧ s1 = s2 := by
    intro r1 r2 s1 s2 heq
    by_cases hr : r1 = r2
    · subst hr
      refine ⟨rfl, ?_⟩
      fin_cases r1 <;> fin_cases s1 <;> fin_cases s2
      · rfl
      · exact absurd heq he0_ne
      · exact absurd heq he0_ne.symm
      · rfl
      · rfl
      · exact absurd heq he1_ne
      · exact absurd heq he1_ne.symm
      · rfl
    · have hne_h : h 0 r1 ≠ h 0 r2 := fun h' => hr (hh_inj 0 0 r1 r2 h').2
      have hg0 := sep_of_hc4 hc4 (hh_adj 0 r1) (hh_adj 0 r2) hne_h
        (hext_adj r1 s1) (heq ▸ hext_adj r2 s2)
      exact absurd hg0 (hext_ne_g r1 s1 0)
  exact case3_c3c_embed v0 g h ext hg_adj hg_inj hh_adj hh_R hh_inj hg_nadj hv0_hnadj hindep
    hext_adj hext_ne_v0 hext_ne_g hext_ne_h hext_inj

theorem noncubic_case3_patterns {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (hv : ∃ v0 : V, 4 ≤ G.degree v0 ∧ (∀ a b : V, G.Adj v0 a → G.Adj v0 b → ¬ G.Adj a b)) :
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (5, 9)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (6, 9)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 9), (7, 9), (5, 10), (7, 10), (5, 11), (7, 11), (5, 12), (7, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (9, 11)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 9), (5, 10), (5, 11), (5, 12), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 9), (5, 10), (5, 11), (5, 12), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 6)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 17 → j < 17 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 13), (5, 14), (6, 15), (6, 16)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 10), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ ¬ G.Adj (f e.1) (f e.2))) := by
  obtain ⟨v0, hv0, hnotri⟩ := hv
  obtain ⟨g, hg_adj, hg_inj⟩ := exists_four_nbrs v0 hv0
  let R : Finset V := insert v0 (Finset.univ.image g)
  have hex_nbrs : ∀ i : Fin 4, ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj (g i) w1 ∧ G.Adj (g i) w2 ∧ w1 ∉ R ∧ w2 ∉ R := by
    intro i
    apply exists_two_fresh_nbrs hmin (g i) R
    refine (Finset.card_le_card (t := ({v0} : Finset V)) ?_).trans (by simp)
    intro x hx
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_image, mem_univ,
      true_and, mem_singleton] at hx ⊢
    rcases hx.2 with rfl | ⟨j, rfl⟩
    · rfl
    · exact absurd hx.1 (hnotri (g i) (g j) (hg_adj i) (hg_adj j))
  choose h0 h1 hh_ne hh0_adj hh1_adj hh0_R hh1_R using hex_nbrs
  let h : Fin 4 → Fin 2 → V := fun i r => if r = 0 then h0 i else h1 i
  have hh_adj : ∀ i r, G.Adj (g i) (h i r) := fun i r => by
    fin_cases r <;> simpa [h] using (by first | exact hh0_adj i | exact hh1_adj i)
  have hh_R : ∀ i r, h i r ≠ v0 ∧ ∀ j, h i r ≠ g j := by
    intro i r
    have hnot : h i r ∉ R := by
      fin_cases r <;> simpa [h] using (by first | exact hh0_R i | exact hh1_R i)
    refine ⟨fun heq => hnot (by simp only [R, mem_insert]; exact Or.inl heq), fun j heq => hnot ?_⟩
    simp only [R, mem_insert, mem_image, mem_univ, true_and]
    exact Or.inr ⟨j, heq.symm⟩
  have hh_inj : ∀ i j r s, h i r = h j s → i = j ∧ r = s := by
    intro i j r s hij
    by_cases heq : i = j
    · subst heq
      refine ⟨rfl, ?_⟩
      fin_cases r <;> fin_cases s
      · rfl
      · exact absurd hij (hh_ne i)
      · exact absurd hij (hh_ne i).symm
      · rfl
    · have hv := sep_of_hc4 hc4 (hg_adj i) (hg_adj j) (hg_inj.ne heq)
        (hh_adj i r) (hij ▸ hh_adj j s)
      exact absurd hv (hh_R i r).1
  have hg_nadj : ∀ i j, ¬ G.Adj (g i) (g j) := fun i j => hnotri (g i) (g j) (hg_adj i) (hg_adj j)
  have hv0_hnadj : ∀ i r, ¬ G.Adj v0 (h i r) := fun i r hadj =>
    hnotri (g i) (h i r) (hg_adj i) hadj (hh_adj i r)
  by_cases hcross : ∃ i j : Fin 4, ∃ r s : Fin 2, i ≠ j ∧ G.Adj (h i r) (h j s)
  · obtain ⟨i0, j0, r0, s0, hij0, hadj0⟩ := hcross
    let σa : Equiv.Perm (Fin 4) := Equiv.swap 0 i0
    have hσaj_ne0 : σa j0 ≠ 0 := by
      intro heq
      have h1' : σa (σa j0) = σa 0 := congrArg σa heq
      simp only [σa, Equiv.swap_apply_self, Equiv.swap_apply_left] at h1'
      exact hij0 h1'.symm
    let σ0 : Equiv.Perm (Fin 4) := (Equiv.swap 1 (σa j0)).trans σa
    have hσ0_0 : σ0 0 = i0 := by
      simp only [σ0, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hσaj_ne0.symm]
      simp [σa]
    have hσ0_1 : σ0 1 = j0 := by
      simp only [σ0, Equiv.trans_apply, Equiv.swap_apply_left]
      simp [σa]
    let τ0 : Fin 4 → Equiv.Perm (Fin 2) := fun k =>
      if k = 0 then Equiv.swap 0 r0 else if k = 1 then Equiv.swap 0 s0 else 1
    let g' : Fin 4 → V := fun i => g (σ0 i)
    let h' : Fin 4 → Fin 2 → V := fun i r => h (σ0 i) (τ0 i r)
    have h57 : G.Adj (h' 0 0) (h' 1 0) := by
      have h00 : h' 0 0 = h i0 r0 := by simp [h', hσ0_0, τ0]
      have h10 : h' 1 0 = h j0 s0 := by simp [h', hσ0_1, τ0]
      rw [h00, h10]; exact hadj0
    have hres := case3_cross_patterns v0 g' h'
      (fun i => hg_adj (σ0 i))
      (hg_inj.comp σ0.injective)
      (fun i r => hh_adj (σ0 i) (τ0 i r))
      (fun i r => ⟨(hh_R (σ0 i) (τ0 i r)).1, fun j => (hh_R (σ0 i) (τ0 i r)).2 (σ0 j)⟩)
      (fun i j r s heq => by
        obtain ⟨h1', h2'⟩ := hh_inj _ _ _ _ heq
        have hij : i = j := σ0.injective h1'
        subst hij
        exact ⟨rfl, (τ0 i).injective h2'⟩)
      (fun i j => hg_nadj (σ0 i) (σ0 j))
      (fun i r => hv0_hnadj (σ0 i) (τ0 i r))
      h57
    rcases hres with ha1 | ha2 | ha3 | ha4
    · exact Or.inl ha1
    · exact Or.inr (Or.inl ha2)
    · exact Or.inr (Or.inr (Or.inl ha3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ha4)))
  · push Not at hcross
    by_cases hwithin : ∃ i : Fin 4, G.Adj (h i 0) (h i 1)
    · right; right; right; right; left
      obtain ⟨i0, hadj_w⟩ := hwithin
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i0
      obtain ⟨hinj, hedge, hnedge⟩ :=
        case3_base_ok v0 g h hg_adj hg_inj hh_adj hh_R hh_inj hg_nadj hv0_hnadj σ (fun _ => 1)
      refine ⟨_, hinj, ?_, ?_⟩
      · intro e he
        have he' : e = (5, 6) ∨
            e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)) := by
          revert e he; decide
        rcases he' with rfl | hmem
        · refine ⟨by decide, by decide, ?_⟩
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          change G.Adj (h (σ 0) 0) (h (σ 0) 1)
          simpa [σ] using hadj_w
        · exact hedge e hmem
      · intro e he
        have he' : e ∈ ([(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] : List (Nat × Nat)) ∨
            (e.1 < 13 ∧ e.2 < 13 ∧ 5 ≤ e.1 ∧ e.1 ≤ 12 ∧ 5 ≤ e.2 ∧ e.2 ≤ 12 ∧ (e.1 - 5) / 2 ≠ (e.2 - 5) / 2) := by
          revert e he; decide
        rcases he' with hmem | ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi, hne⟩
        · exact hnedge e hmem
        · refine ⟨h1e, h2e, ?_⟩
          rw [dif_neg (by omega), dif_pos ⟨h1lo, h1hi⟩, dif_neg (by omega), dif_pos ⟨h2lo, h2hi⟩]
          apply hcross
          intro heq
          have h1' := congrArg Fin.val (σ.injective heq)
          dsimp at h1'
          exact hne h1'
    · right; right; right; right; right
      push Not at hwithin
      have hindep : ∀ i j : Fin 4, ∀ r s : Fin 2, ¬ G.Adj (h i r) (h j s) := by
        intro i j r s
        by_cases hij : i = j
        · subst hij
          fin_cases r <;> fin_cases s
          · exact G.loopless.irrefl _
          · exact hwithin i
          · intro hadj; exact hwithin i hadj.symm
          · exact G.loopless.irrefl _
        · exact hcross i j r s hij
      exact case3_c3c hmin hc4 v0 g h hg_adj hg_inj hh_adj hh_R hh_inj hg_nadj hv0_hnadj hindep

end W3NonCubicGlue

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(5,9)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
      (∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(6,9)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,9),(7,9),(5,10),(7,10),(5,11),(7,11),(5,12),(7,12)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
      (∃ f : Nat → V, (∀ ⦃i j⦄, i < 17 → j < 17 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,13),(5,14),(6,15),(6,16)] : List (Nat × Nat)), e.1 < 17 ∧ e.2 < 17 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,8),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,10),(9,11),(9,12),(10,11),(10,12),(11,12)] : List (Nat × Nat)), e.1 < 17 ∧ e.2 < 17 ∧ ¬ G.Adj (f e.1) (f e.2)))) →
    23 ≤ Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(9,11)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,9),(5,10),(5,11),(5,12),(6,9),(6,10),(6,11),(6,12),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2)))) →
    23 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,9),(5,10),(5,11),(5,12),(6,9),(6,10),(6,11),(6,12),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,11),(9,12),(10,11),(10,12)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2)))) →
    23 ≤ Fintype.card V

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,6)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,11),(9,12),(10,11),(10,12)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2)))) →
    23 ≤ Fintype.card V

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hmin hcyc hv
  have hc4 := W3NonCubicGlue.hc4_of_no_c4_walk (fun v c hc => (hcyc v c hc).1)
  rcases W3NonCubicGlue.noncubic_case3_patterns hmin hc4 hv with h1 | h2 | h3 | h4 | h5 | h6
  · exact hH1 V G hmin hcyc (Or.inl h1)
  · exact hH1 V G hmin hcyc (Or.inr (Or.inl h2))
  · exact hH2 V G hmin hcyc h3
  · exact hH3 V G hmin hcyc h4
  · exact hH4 V G hmin hcyc h5
  · exact hH1 V G hmin hcyc (Or.inr (Or.inr h6))

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1
