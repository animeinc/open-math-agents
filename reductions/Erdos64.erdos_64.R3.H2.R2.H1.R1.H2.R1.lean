import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H1_R1
import Mathlib

/-!
# Structural and Algebraic Reduction for 2-Connected Cubic Graphs with a Triangle

We split 2-connected cubic graphs containing a triangle into four sharp, non-trivial
subproblems:
1. `H1`: Cubic graphs avoiding `C4`, `C8`, `C16` with two adjacent triangles have at least 30 vertices.
2. `H2`: Cubic graphs avoiding `C4`, `C8`, `C16` with an isolated triangle have at least 30 vertices.
3. `H3`: Claw-free cubic triangle-quotient graphs `K = G / Delta` (`|V(K)| >= 80`, sharpened to
   `>= 90` without `C5`, `>= 100` without `C5, C9`, `>= 766` at girth `>= 17`) contain a cycle `l`
   whose lifted interval `[2|l|, 3|l|]` hits a power of two `2^k` with `k >= 6`.
4. `H4`: Mixed cubic graphs (`|V| >= 30`, even, containing both a triangle and a triangle-free vertex,
   avoiding `C4, C8, C16`, diameter `>= 3`, containing an induced hole `>= 5` and an induced `P5`,
   and satisfying the adjacent-triangle no-cross-edge law) contain a `2^k`-cycle with `k >= 5`.

Credit: @animeinc
-/

namespace W3TriContract

private lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.IsChain R) (h2 : l2.IsChain R) (hne1 : l1 ≠ []) (hne2 : l2 ≠ [])
    (hbridge : R (l1.getLast hne1) (l2.head hne2)) :
    (l1 ++ l2).IsChain R := by
  induction l1 with
  | nil => exact (hne1 rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      cases l2 with
      | nil => exact (hne2 rfl).elim
      | cons b l2' =>
        simp only [List.getLast_singleton, List.head_cons] at hbridge
        exact List.IsChain.cons_cons hbridge h2
    | cons b t' =>
      have htne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hbridge' : R ((b :: t').getLast htne) (l2.head hne2) := by
        simpa [List.getLast_cons htne] using hbridge
      have hrest : ((b :: t') ++ l2).IsChain R := ih h1.of_cons htne hbridge'
      simpa [List.cons_append] using List.IsChain.cons_cons h1.rel hrest

private lemma flatMap_isChain_head_last {α β : Type*} {R : β → β → Prop}
    (f : α → List β) (hd tl : α → β) (xs : List α)
    (hne : ∀ a ∈ xs, f a ≠ [])
    (hhd : ∀ a ∈ xs, ∀ h : f a ≠ [], (f a).head h = hd a)
    (htl : ∀ a ∈ xs, ∀ h : f a ≠ [], (f a).getLast h = tl a)
    (hseg : ∀ a ∈ xs, (f a).IsChain R)
    (hlink : xs.IsChain (fun a b => R (tl a) (hd b))) :
    (xs.flatMap f).IsChain R ∧
    (∀ hx : xs ≠ [], ∃ hfx : xs.flatMap f ≠ [],
      (xs.flatMap f).head hfx = hd (xs.head hx) ∧
      (xs.flatMap f).getLast hfx = tl (xs.getLast hx)) := by
  induction xs with
  | nil =>
    exact ⟨List.IsChain.nil, fun hx => (hx rfl).elim⟩
  | cons a t ih =>
    cases t with
    | nil =>
      have hfa : f a ≠ [] := hne a (by simp)
      refine ⟨by simpa using hseg a (by simp), fun _ => ?_⟩
      refine ⟨by simpa using hfa, ?_, ?_⟩
      · simpa using hhd a (by simp) hfa
      · simpa using htl a (by simp) hfa
    | cons b t' =>
      have hne' : ∀ x ∈ b :: t', f x ≠ [] := fun x hx => hne x (List.mem_cons_of_mem a hx)
      have hhd' : ∀ x ∈ b :: t', ∀ h : f x ≠ [], (f x).head h = hd x :=
        fun x hx => hhd x (List.mem_cons_of_mem a hx)
      have htl' : ∀ x ∈ b :: t', ∀ h : f x ≠ [], (f x).getLast h = tl x :=
        fun x hx => htl x (List.mem_cons_of_mem a hx)
      have hseg' : ∀ x ∈ b :: t', (f x).IsChain R :=
        fun x hx => hseg x (List.mem_cons_of_mem a hx)
      obtain ⟨hchain_tail, htail_hl⟩ := ih hne' hhd' htl' hseg' hlink.of_cons
      obtain ⟨hftne, hft_hd, hft_tl⟩ := htail_hl (List.cons_ne_nil b t')
      have hfa : f a ≠ [] := hne a (by simp)
      have hbridge : R ((f a).getLast hfa) (((b :: t').flatMap f).head hftne) := by
        rw [htl a (by simp) hfa, hft_hd]
        simpa using hlink.rel
      have hchain_all : ((a :: b :: t').flatMap f).IsChain R := by
        simpa [List.flatMap_cons] using
          isChain_append_of_adj (hseg a (by simp)) hchain_tail hfa hftne hbridge
      refine ⟨hchain_all, fun _ => ?_⟩
      have hne_all : (a :: b :: t').flatMap f ≠ [] := by
        simp [List.flatMap_cons, hfa]
      refine ⟨hne_all, ?_, ?_⟩
      · simp only [List.flatMap_cons, List.head_append_of_ne_nil hfa, List.head_cons]
        exact hhd a (by simp) hfa
      · have h1 : ((a :: b :: t').flatMap f).getLast hne_all =
            (f a ++ (b :: t').flatMap f).getLast (by simp [hfa]) := rfl
        rw [h1, List.getLast_append_of_ne_nil _ hftne, List.getLast_cons (List.cons_ne_nil b t')]
        exact hft_tl

theorem walk_isCycle_of_ring {V : Type*} {G : SimpleGraph V} {l : List V}
    (hlen : 3 ≤ l.length) (hnodup : l.Nodup) (hchain : l.IsChain G.Adj)
    (hclose : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l.length := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | a :: b :: t =>
    have htne : t ≠ [] := by
      intro ht
      subst ht
      simp at hlen
    have hne : a :: b :: t ≠ [] := List.cons_ne_nil _ _
    have hbtne : b :: t ≠ [] := List.cons_ne_nil _ _
    let u : V := (a :: b :: t).getLast hne
    have hu_eq : u = t.getLast htne := by
      simp [u, List.getLast_cons hbtne, List.getLast_cons htne]
    have hu_mem : u ∈ t := hu_eq ▸ List.getLast_mem htne
    let p : G.Walk a u := SimpleGraph.Walk.ofSupport (a :: b :: t) hne hchain
    have hp_supp : p.support = a :: b :: t := SimpleGraph.Walk.support_ofSupport hne hchain
    have hadj_ua : G.Adj u a := by simpa [u] using hclose hne
    let c : G.Walk u u := SimpleGraph.Walk.cons hadj_ua p
    refine ⟨u, c, ?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨p.isPath_def.mpr (by rwa [hp_supp]), ?_⟩
      let q : G.Walk b u := SimpleGraph.Walk.ofSupport (b :: t) hbtne hchain.of_cons
      have hq_supp : q.support = b :: t := SimpleGraph.Walk.support_ofSupport hbtne hchain.of_cons
      have hp_eq : p = SimpleGraph.Walk.cons hchain.rel q := rfl
      rw [hp_eq, SimpleGraph.Walk.edges_cons, List.mem_cons]
      have hnodup_a : a ∉ b :: t := (List.nodup_cons.mp hnodup).1
      have hnodup_b : b ∉ t := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
      rintro (heq | hmem)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · rw [hu1] at hu_mem
          exact hnodup_a (List.mem_cons_of_mem b hu_mem)
        · rw [hu1] at hu_mem
          exact hnodup_b hu_mem
      · have ha_supp : a ∈ q.support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmem
        rw [hq_supp] at ha_supp
        exact hnodup_a ha_supp
    · change (SimpleGraph.Walk.cons hadj_ua p).length = (a :: b :: t).length
      rw [SimpleGraph.Walk.length_cons]
      have hp_len : p.length = (a :: b :: t).length - 1 :=
        SimpleGraph.Walk.length_ofSupport hne hchain
      omega

theorem ring_of_walk_isCycle {V : Type*} {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) :
    3 ≤ c.support.dropLast.length ∧
    c.support.dropLast.Nodup ∧
    c.support.dropLast.IsChain G.Adj ∧
    (∀ h : c.support.dropLast ≠ [],
      G.Adj (c.support.dropLast.getLast h) (c.support.dropLast.head h)) ∧
    c.support.dropLast.length = c.length := by
  have hlen : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support]
    omega
  refine ⟨?_, hc.nodup_dropLast_support, ?_, ?_, hlen⟩
  · rw [hlen]
    exact hc.three_le_length
  · rw [← c.support_dropLast hc.not_nil]
    exact c.dropLast.isChain_adj_support
  · intro hne
    have hsupp_eq : c.support.dropLast ++ [v] = c.support := by
      have h1 := List.dropLast_append_getLast c.support_ne_nil
      rwa [c.getLast_support] at h1
    have hhead : c.support.dropLast.head hne = v := by
      have h1 : (c.support.dropLast ++ [v]).head (by simp) = c.support.dropLast.head hne :=
        List.head_append_of_ne_nil hne
      rw [← h1]
      simp [hsupp_eq]
    rw [hhead]
    have hchain_supp : (c.support.dropLast ++ [v]).IsChain G.Adj := by
      rw [hsupp_eq]
      exact c.isChain_adj_support
    have hlen_pos : 0 < c.support.dropLast.length := List.length_pos_iff.mpr hne
    have hrel := List.isChain_iff_getElem.mp hchain_supp (c.support.dropLast.length - 1) (by
      simp; omega)
    have hleft : (c.support.dropLast ++ [v])[c.support.dropLast.length - 1]'(by simp) =
        c.support.dropLast.getLast hne := by
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
    have hright : (c.support.dropLast ++ [v])[c.support.dropLast.length - 1 + 1]'(by simp; omega) =
        v := by
      rw [List.getElem_append_right (by omega)]
      simp
    rwa [hleft, hright] at hrel

theorem connected_of_two_conn {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V]
    (hcubic : ∀ x : V, G.degree x = 3)
    (h2c : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) :
    G.Connected := by
  refine SimpleGraph.Connected.mk fun a b => ?_
  by_contra hnot
  let S : Set V := {x : V | G.Reachable a x}
  have haS : a ∈ S := SimpleGraph.Reachable.refl a
  have hdeg : 0 < (G.neighborFinset a).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hcubic a]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg
  have haw : G.Adj a w := (G.mem_neighborFinset a w).mp hw
  have hwS : w ∈ S := haw.reachable
  have hwa : w ≠ a := haw.ne'
  obtain ⟨x, hxS, _, y, hyS, hxy⟩ := h2c a S haS ⟨w, hwS, hwa⟩ ⟨b, hnot⟩
  exact hyS (hxS.trans hxy.reachable)

theorem even_card_of_cubic {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ x : V, G.degree x = 3) :
    Even (Fintype.card V) := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hcubic, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Nat.even_iff]
  omega

theorem no_common_nbr_pair_of_no_c4 {V : Type*} {G : SimpleGraph V}
    (noC4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    {x y w1 w2 : V} (hxy : x ≠ y)
    (hx1 : G.Adj x w1) (hy1 : G.Adj y w1) (hx2 : G.Adj x w2) (hy2 : G.Adj y w2) :
    w1 = w2 := by
  by_contra hne
  apply noC4
  have hnodup : ([x, w1, y, w2] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hx1.ne, hxy, hx2.ne⟩, ⟨hy1.ne', hne⟩, hy2.ne⟩
  have hchain : ([x, w1, y, w2] : List V).IsChain G.Adj := by
    exact List.IsChain.cons_cons hx1
      (List.IsChain.cons_cons hy1.symm
        (List.IsChain.cons_cons hy2 (List.IsChain.singleton w2)))
  have hclose : ∀ h : ([x, w1, y, w2] : List V) ≠ [],
      G.Adj (([x, w1, y, w2] : List V).getLast h) (([x, w1, y, w2] : List V).head h) := by
    intro _
    exact hx2.symm
  obtain ⟨v, c, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
  exact ⟨v, c, hcyc, by simpa using hlen⟩

theorem unique_triangle_of_cubic_no_c4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hcubic : ∀ x : V, G.degree x = 3)
    (noC4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    {v a b c d : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b)
    (hvc : G.Adj v c) (hvd : G.Adj v d) (hcd : G.Adj c d) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  classical
  have hoverlap : c = a ∨ c = b ∨ d = a ∨ d = b := by
    by_contra h
    push Not at h
    obtain ⟨hca, hcb, hda, hdb⟩ := h
    have hsub : ({a, b, c, d} : Finset V) ⊆ G.neighborFinset v := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [G.mem_neighborFinset]
      rcases hu with rfl | rfl | rfl | rfl
      · exact hva
      · exact hvb
      · exact hvc
      · exact hvd
    have hcard : ({a, b, c, d} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcd.ne]
      · simp [hcb.symm, hdb.symm]
      · simp [hab.ne, hca.symm, hda.symm]
    have hle := Finset.card_le_card hsub
    rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, hcubic v] at hle
    omega
  rcases hoverlap with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, (no_common_nbr_pair_of_no_c4 noC4 hva.ne hvb hab hvd hcd).symm⟩
  · exact Or.inr ⟨rfl, (no_common_nbr_pair_of_no_c4 noC4 hvb.ne hva hab.symm hvd hcd).symm⟩
  · exact Or.inr ⟨(no_common_nbr_pair_of_no_c4 noC4 hva.ne hvb hab hvc hcd.symm).symm, rfl⟩
  · exact Or.inl ⟨(no_common_nbr_pair_of_no_c4 noC4 hvb.ne hva hab.symm hvc hcd.symm).symm, rfl⟩

theorem triangles_disjoint_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ x : V, G.degree x = 3)
    (noC4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    {a b c x y z : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    Disjoint ({a, b, c} : Set V) {x, y, z} := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
  rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with rfl | rfl | rfl
  · exact hxa rfl
  · rcases unique_triangle_of_cubic_no_c4 hcubic noC4 hab hca.symm hbc hxy.symm hyz hzx.symm with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxb h1
    · exact hxc h1
  · rcases unique_triangle_of_cubic_no_c4 hcubic noC4 hab hca.symm hbc hzx hyz.symm hxy with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxb h1
    · exact hxc h1
  · exact hxb rfl
  · rcases unique_triangle_of_cubic_no_c4 hcubic noC4 hab.symm hbc hca.symm hxy.symm hyz hzx.symm with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxa h1
    · exact hxc h1
  · rcases unique_triangle_of_cubic_no_c4 hcubic noC4 hab.symm hbc hca.symm hzx hyz.symm hxy with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxa h1
    · exact hxc h1
  · exact hxc rfl
  · rcases unique_triangle_of_cubic_no_c4 hcubic noC4 hca hbc.symm hab hxy.symm hyz hzx.symm with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxa h1
    · exact hxb h1
  · rcases unique_triangle_of_cubic_no_c4 hcubic noC4 hca hbc.symm hab hzx hyz.symm hxy with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxa h1
    · exact hxb h1

private lemma exists_unique_third_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hcubic : ∀ x : V, G.degree x = 3)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) :
    ∃ x' : V, x' ≠ x ∧ x' ≠ y ∧ x' ≠ z ∧ G.Adj x x' ∧
      ∀ u : V, G.Adj x u → u = y ∨ u = z ∨ u = x' := by
  classical
  have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
  have hz_mem : z ∈ (G.neighborFinset x).erase y :=
    Finset.mem_erase.mpr ⟨hyz.symm, (G.mem_neighborFinset x z).mpr hxz⟩
  let S : Finset V := ((G.neighborFinset x).erase y).erase z
  have hcard : S.card = 1 := by
    have h1 : ((G.neighborFinset x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy_mem, SimpleGraph.card_neighborFinset_eq_degree, hcubic x]
    rw [Finset.card_erase_of_mem hz_mem, h1]
  obtain ⟨x', hx'S⟩ := Finset.card_eq_one.mp hcard
  have hx'_in : x' ∈ S := by simp [hx'S]
  have hx'z : x' ≠ z := (Finset.mem_erase.mp hx'_in).1
  have hx'_in2 : x' ∈ (G.neighborFinset x).erase y := (Finset.mem_erase.mp hx'_in).2
  have hx'y : x' ≠ y := (Finset.mem_erase.mp hx'_in2).1
  have hxx' : G.Adj x x' := (G.mem_neighborFinset x x').mp (Finset.mem_erase.mp hx'_in2).2
  refine ⟨x', hxx'.ne', hx'y, hx'z, hxx', fun u hxu => ?_⟩
  by_cases huy : u = y
  · exact Or.inl huy
  · by_cases huz : u = z
    · exact Or.inr (Or.inl huz)
    · right; right
      have huS : u ∈ S :=
        Finset.mem_erase.mpr ⟨huz, Finset.mem_erase.mpr ⟨huy, (G.mem_neighborFinset x u).mpr hxu⟩⟩
      simpa [hx'S] using huS

theorem triangle_ext_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ x : V, G.degree x = 3)
    (noC4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ a' b' c' : V,
      a' ≠ a ∧ a' ≠ b ∧ a' ≠ c ∧
      b' ≠ a ∧ b' ≠ b ∧ b' ≠ c ∧
      c' ≠ a ∧ c' ≠ b ∧ c' ≠ c ∧
      G.Adj a a' ∧ G.Adj b b' ∧ G.Adj c c' ∧
      (∀ u : V, G.Adj a u → u = b ∨ u = c ∨ u = a') ∧
      (∀ u : V, G.Adj b u → u = a ∨ u = c ∨ u = b') ∧
      (∀ u : V, G.Adj c u → u = a ∨ u = b ∨ u = c') ∧
      a' ≠ b' ∧ b' ≠ c' ∧ c' ≠ a' ∧
      ¬ G.Adj a' b' ∧ ¬ G.Adj b' c' ∧ ¬ G.Adj c' a' := by
  obtain ⟨a', ha'a, ha'b, ha'c, haa', ha_uniq⟩ :=
    exists_unique_third_nbr hcubic hab hca.symm hbc.ne
  obtain ⟨b', hb'b, hb'a, hb'c, hbb', hb_uniq⟩ :=
    exists_unique_third_nbr hcubic hab.symm hbc hca.ne'
  obtain ⟨c', hc'c, hc'a, hc'b, hcc', hc_uniq⟩ :=
    exists_unique_third_nbr hcubic hca hbc.symm hab.ne
  have ha'b' : a' ≠ b' := by
    intro heq
    subst heq
    exact ha'c (no_common_nbr_pair_of_no_c4 noC4 hab.ne haa' hbb' hca.symm hbc)
  have hb'c' : b' ≠ c' := by
    intro heq
    subst heq
    exact hb'a (no_common_nbr_pair_of_no_c4 noC4 hbc.ne hbb' hcc' hab.symm hca)
  have hc'a' : c' ≠ a' := by
    intro heq
    subst heq
    exact hc'b (no_common_nbr_pair_of_no_c4 noC4 hca.ne hcc' haa' hbc.symm hab)
  have hna'b' : ¬ G.Adj a' b' := by
    intro hadj
    apply noC4
    have hnodup : ([a, a', b', b] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨ha'a.symm, hb'a.symm, hab.ne⟩, ⟨ha'b', ha'b⟩, hb'b⟩
    have hchain : ([a, a', b', b] : List V).IsChain G.Adj :=
      List.IsChain.cons_cons haa'
        (List.IsChain.cons_cons hadj
          (List.IsChain.cons_cons hbb'.symm (List.IsChain.singleton b)))
    have hclose : ∀ h : ([a, a', b', b] : List V) ≠ [],
        G.Adj (([a, a', b', b] : List V).getLast h) (([a, a', b', b] : List V).head h) := by
      intro _
      exact hab.symm
    obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
    exact ⟨v, cyc, hcyc, by simpa using hlen⟩
  have hnb'c' : ¬ G.Adj b' c' := by
    intro hadj
    apply noC4
    have hnodup : ([b, b', c', c] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hb'b.symm, hc'b.symm, hbc.ne⟩, ⟨hb'c', hb'c⟩, hc'c⟩
    have hchain : ([b, b', c', c] : List V).IsChain G.Adj :=
      List.IsChain.cons_cons hbb'
        (List.IsChain.cons_cons hadj
          (List.IsChain.cons_cons hcc'.symm (List.IsChain.singleton c)))
    have hclose : ∀ h : ([b, b', c', c] : List V) ≠ [],
        G.Adj (([b, b', c', c] : List V).getLast h) (([b, b', c', c] : List V).head h) := by
      intro _
      exact hbc.symm
    obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
    exact ⟨v, cyc, hcyc, by simpa using hlen⟩
  have hnc'a' : ¬ G.Adj c' a' := by
    intro hadj
    apply noC4
    have hnodup : ([c, c', a', a] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hc'c.symm, ha'c.symm, hca.ne⟩, ⟨hc'a', hc'a⟩, ha'a⟩
    have hchain : ([c, c', a', a] : List V).IsChain G.Adj :=
      List.IsChain.cons_cons hcc'
        (List.IsChain.cons_cons hadj
          (List.IsChain.cons_cons haa'.symm (List.IsChain.singleton a)))
    have hclose : ∀ h : ([c, c', a', a] : List V) ≠ [],
        G.Adj (([c, c', a', a] : List V).getLast h) (([c, c', a', a] : List V).head h) := by
      intro _
      exact hca.symm
    obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
    exact ⟨v, cyc, hcyc, by simpa using hlen⟩
  exact ⟨a', b', c', ha'a, ha'b, ha'c, hb'a, hb'b, hb'c, hc'a, hc'b, hc'c,
    haa', hbb', hcc', ha_uniq, hb_uniq, hc_uniq, ha'b', hb'c', hc'a', hna'b', hnb'c', hnc'a'⟩

theorem adj_tri_no_cross_edge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ x : V, G.degree x = 3)
    (noC4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    (noC8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    {a b c x y z b' y' : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hax : G.Adj a x) (hxb : x ≠ b) (hxc : x ≠ c)
    (hb'a : b' ≠ a) (hb'c : b' ≠ c) (hbb' : G.Adj b b')
    (hy'x : y' ≠ x) (hy'z : y' ≠ z) (hyy' : G.Adj y y') :
    ¬ G.Adj b' y' := by
  intro hb'y'
  have hdisj := triangles_disjoint_of_ne hcubic noC4 hab hbc hca hxy hyz hzx hax.ne' hxb hxc
  have hne : ∀ u ∈ ({a, b, c} : Set V), ∀ w ∈ ({x, y, z} : Set V), u ≠ w := by
    intro u hu w hw heq
    subst heq
    exact Set.disjoint_left.mp hdisj hu hw
  have hax_ne : a ≠ x := hne a (by simp) x (by simp)
  have hay_ne : a ≠ y := hne a (by simp) y (by simp)
  have haz_ne : a ≠ z := hne a (by simp) z (by simp)
  have hbx_ne : b ≠ x := hne b (by simp) x (by simp)
  have hby_ne : b ≠ y := hne b (by simp) y (by simp)
  have hbz_ne : b ≠ z := hne b (by simp) z (by simp)
  have hcx_ne : c ≠ x := hne c (by simp) x (by simp)
  have hcy_ne : c ≠ y := hne c (by simp) y (by simp)
  have hcz_ne : c ≠ z := hne c (by simp) z (by simp)
  obtain ⟨a', _, _, _, _, ha_uniq⟩ := exists_unique_third_nbr hcubic hab hca.symm hbc.ne
  have ha'_eq : x = a' := by
    rcases ha_uniq x hax with h | h | h
    · exact (hxb h).elim
    · exact (hxc h).elim
    · exact h
  obtain ⟨x', _, _, _, _, hx_uniq⟩ := exists_unique_third_nbr hcubic hxy hzx.symm hyz.ne
  have hx'_eq : a = x' := by
    rcases hx_uniq a hax.symm with h | h | h
    · exact (hay_ne h).elim
    · exact (haz_ne h).elim
    · exact h
  have hb'x : b' ≠ x := by
    intro heq
    rw [heq] at hbb'
    rcases hx_uniq b hbb'.symm with h | h | h
    · exact hby_ne h
    · exact hbz_ne h
    · exact hab.ne' (h.trans hx'_eq.symm)
  have hb'y : b' ≠ y := by
    intro heq
    rw [heq] at hbb'
    apply noC4
    have hnodup : ([a, b, y, x] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hab.ne, hay_ne, hax_ne⟩, ⟨hby_ne, hbx_ne⟩, hxy.ne'⟩
    have hchain : ([a, b, y, x] : List V).IsChain G.Adj :=
      List.IsChain.cons_cons hab
        (List.IsChain.cons_cons hbb'
          (List.IsChain.cons_cons hxy.symm (List.IsChain.singleton x)))
    have hclose : ∀ h : ([a, b, y, x] : List V) ≠ [],
        G.Adj (([a, b, y, x] : List V).getLast h) (([a, b, y, x] : List V).head h) := by
      intro _
      exact hax.symm
    obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
    exact ⟨v, cyc, hcyc, by simpa using hlen⟩
  have hb'z : b' ≠ z := by
    intro heq
    rw [heq] at hbb'
    apply noC4
    have hnodup : ([a, b, z, x] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hab.ne, haz_ne, hax_ne⟩, ⟨hbz_ne, hbx_ne⟩, hzx.ne⟩
    have hchain : ([a, b, z, x] : List V).IsChain G.Adj :=
      List.IsChain.cons_cons hab
        (List.IsChain.cons_cons hbb'
          (List.IsChain.cons_cons hzx (List.IsChain.singleton x)))
    have hclose : ∀ h : ([a, b, z, x] : List V) ≠ [],
        G.Adj (([a, b, z, x] : List V).getLast h) (([a, b, z, x] : List V).head h) := by
      intro _
      exact hax.symm
    obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
    exact ⟨v, cyc, hcyc, by simpa using hlen⟩
  have hy'a : y' ≠ a := by
    intro heq
    rw [heq] at hyy'
    rcases ha_uniq y hyy'.symm with h | h | h
    · exact hby_ne h.symm
    · exact hcy_ne h.symm
    · exact hxy.ne' (h.trans ha'_eq.symm)
  have hy'b : y' ≠ b := by
    intro heq
    rw [heq] at hyy'
    apply noC4
    have hnodup : ([a, b, y, x] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hab.ne, hay_ne, hax_ne⟩, ⟨hby_ne, hbx_ne⟩, hxy.ne'⟩
    have hchain : ([a, b, y, x] : List V).IsChain G.Adj :=
      List.IsChain.cons_cons hab
        (List.IsChain.cons_cons hyy'.symm
          (List.IsChain.cons_cons hxy.symm (List.IsChain.singleton x)))
    have hclose : ∀ h : ([a, b, y, x] : List V) ≠ [],
        G.Adj (([a, b, y, x] : List V).getLast h) (([a, b, y, x] : List V).head h) := by
      intro _
      exact hax.symm
    obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
    exact ⟨v, cyc, hcyc, by simpa using hlen⟩
  have hy'c : y' ≠ c := by
    intro heq
    rw [heq] at hyy'
    apply noC4
    have hnodup : ([a, c, y, x] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hca.ne', hay_ne, hax_ne⟩, ⟨hcy_ne, hcx_ne⟩, hxy.ne'⟩
    have hchain : ([a, c, y, x] : List V).IsChain G.Adj :=
      List.IsChain.cons_cons hca.symm
        (List.IsChain.cons_cons hyy'.symm
          (List.IsChain.cons_cons hxy.symm (List.IsChain.singleton x)))
    have hclose : ∀ h : ([a, c, y, x] : List V) ≠ [],
        G.Adj (([a, c, y, x] : List V).getLast h) (([a, c, y, x] : List V).head h) := by
      intro _
      exact hax.symm
    obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
    exact ⟨v, cyc, hcyc, by simpa using hlen⟩
  apply noC8
  have hnodup : ([a, c, b, b', y', y, z, x] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hca.ne', hab.ne, hb'a.symm, hy'a.symm, hay_ne, haz_ne, hax_ne⟩,
      ⟨hbc.ne', hb'c.symm, hy'c.symm, hcy_ne, hcz_ne, hcx_ne⟩,
      ⟨hbb'.ne, hy'b.symm, hby_ne, hbz_ne, hbx_ne⟩,
      ⟨hb'y'.ne, hb'y, hb'z, hb'x⟩,
      ⟨hyy'.ne', hy'z, hy'x⟩,
      ⟨hyz.ne, hxy.ne'⟩,
      hzx.ne⟩
  have hchain : ([a, c, b, b', y', y, z, x] : List V).IsChain G.Adj :=
    List.IsChain.cons_cons hca.symm
      (List.IsChain.cons_cons hbc.symm
        (List.IsChain.cons_cons hbb'
          (List.IsChain.cons_cons hb'y'
            (List.IsChain.cons_cons hyy'.symm
              (List.IsChain.cons_cons hyz
                (List.IsChain.cons_cons hzx (List.IsChain.singleton x)))))))
  have hclose : ∀ h : ([a, c, b, b', y', y, z, x] : List V) ≠ [],
      G.Adj (([a, c, b, b', y', y, z, x] : List V).getLast h)
        (([a, c, b, b', y', y, z, x] : List V).head h) := by
    intro _
    exact hax.symm
  obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
  exact ⟨v, cyc, hcyc, by simpa using hlen⟩

theorem adj_tri_not_both_shared {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ x : V, G.degree x = 3)
    (noC4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    (noC8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    {a b c x y z b' c' y' z' : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hax : G.Adj a x) (hxb : x ≠ b) (hxc : x ≠ c)
    (hb'a : b' ≠ a) (hb'c : b' ≠ c) (hbb' : G.Adj b b')
    (hc'a : c' ≠ a) (hc'b : c' ≠ b) (hcc' : G.Adj c c')
    (hy'x : y' ≠ x) (hy'z : y' ≠ z) (hyy' : G.Adj y y')
    (hz'x : z' ≠ x) (hz'y : z' ≠ y) (hzz' : G.Adj z z') :
    ¬ (b' = y' ∧ c' = z') := by
  rintro ⟨rfl, rfl⟩
  have hdisj := triangles_disjoint_of_ne hcubic noC4 hab hbc hca hxy hyz hzx hax.ne' hxb hxc
  have hne : ∀ u ∈ ({a, b, c} : Set V), ∀ w ∈ ({x, y, z} : Set V), u ≠ w := by
    intro u hu w hw heq
    subst heq
    exact Set.disjoint_left.mp hdisj hu hw
  have hax_ne : a ≠ x := hne a (by simp) x (by simp)
  have hay_ne : a ≠ y := hne a (by simp) y (by simp)
  have haz_ne : a ≠ z := hne a (by simp) z (by simp)
  have hbx_ne : b ≠ x := hne b (by simp) x (by simp)
  have hby_ne : b ≠ y := hne b (by simp) y (by simp)
  have hbz_ne : b ≠ z := hne b (by simp) z (by simp)
  have hcx_ne : c ≠ x := hne c (by simp) x (by simp)
  have hcy_ne : c ≠ y := hne c (by simp) y (by simp)
  have hcz_ne : c ≠ z := hne c (by simp) z (by simp)
  have hb'c' : b' ≠ c' := by
    intro heq
    subst heq
    exact hb'a (no_common_nbr_pair_of_no_c4 noC4 hbc.ne hbb' hcc' hab.symm hca)
  apply noC8
  have hnodup : ([a, b, b', y, x, z, c', c] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hab.ne, hb'a.symm, hay_ne, hax_ne, haz_ne, hc'a.symm, hca.ne'⟩,
      ⟨hbb'.ne, hby_ne, hbx_ne, hbz_ne, hc'b.symm, hbc.ne⟩,
      ⟨hyy'.ne', hy'x, hy'z, hb'c', hb'c⟩,
      ⟨hxy.ne', hyz.ne, hz'y.symm, hcy_ne.symm⟩,
      ⟨hzx.ne', hz'x.symm, hcx_ne.symm⟩,
      ⟨hzz'.ne, hcz_ne.symm⟩,
      hcc'.ne'⟩
  have hchain : ([a, b, b', y, x, z, c', c] : List V).IsChain G.Adj :=
    List.IsChain.cons_cons hab
      (List.IsChain.cons_cons hbb'
        (List.IsChain.cons_cons hyy'.symm
          (List.IsChain.cons_cons hxy.symm
            (List.IsChain.cons_cons hzx.symm
              (List.IsChain.cons_cons hzz'
                (List.IsChain.cons_cons hcc'.symm (List.IsChain.singleton c)))))))
  have hclose : ∀ h : ([a, b, b', y, x, z, c', c] : List V) ≠ [],
      G.Adj (([a, b, b', y, x, z, c', c] : List V).getLast h)
        (([a, b, b', y, x, z, c', c] : List V).head h) := by
    intro _
    exact hca
  obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
  exact ⟨v, cyc, hcyc, by simpa using hlen⟩

theorem no_tri_k3 {V : Type*} {G : SimpleGraph V}
    (noC8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    {a1 b1 c1 a2 b2 c2 a3 b3 c3 : V}
    (h1ab : G.Adj a1 b1) (h1bc : G.Adj b1 c1) (h1ca : G.Adj c1 a1)
    (h2ab : G.Adj a2 b2) (h2bc : G.Adj b2 c2) (h2ca : G.Adj c2 a2)
    (h3ab : G.Adj a3 b3) (_h3bc : G.Adj b3 c3) (_h3ca : G.Adj c3 a3)
    (h12 : Disjoint ({a1, b1, c1} : Set V) {a2, b2, c2})
    (h23 : Disjoint ({a2, b2, c2} : Set V) {a3, b3, c3})
    (h31 : Disjoint ({a3, b3, c3} : Set V) {a1, b1, c1})
    (he12 : G.Adj a1 a2) (he23 : G.Adj b2 a3) (he13 : G.Adj b1 b3) :
    False := by
  have d12 : ∀ u ∈ ({a1, b1, c1} : Set V), ∀ w ∈ ({a2, b2, c2} : Set V), u ≠ w := by
    intro u hu w hw heq; subst heq; exact Set.disjoint_left.mp h12 hu hw
  have d23 : ∀ u ∈ ({a2, b2, c2} : Set V), ∀ w ∈ ({a3, b3, c3} : Set V), u ≠ w := by
    intro u hu w hw heq; subst heq; exact Set.disjoint_left.mp h23 hu hw
  have d31 : ∀ u ∈ ({a3, b3, c3} : Set V), ∀ w ∈ ({a1, b1, c1} : Set V), u ≠ w := by
    intro u hu w hw heq; subst heq; exact Set.disjoint_left.mp h31 hu hw
  apply noC8
  have hnodup : ([a1, c1, b1, b3, a3, b2, c2, a2] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h1ca.ne', h1ab.ne, (d31 b3 (by simp) a1 (by simp)).symm,
        (d31 a3 (by simp) a1 (by simp)).symm, d12 a1 (by simp) b2 (by simp),
        d12 a1 (by simp) c2 (by simp), d12 a1 (by simp) a2 (by simp)⟩,
      ⟨h1bc.ne', (d31 b3 (by simp) c1 (by simp)).symm, (d31 a3 (by simp) c1 (by simp)).symm,
        d12 c1 (by simp) b2 (by simp), d12 c1 (by simp) c2 (by simp),
        d12 c1 (by simp) a2 (by simp)⟩,
      ⟨(d31 b3 (by simp) b1 (by simp)).symm, (d31 a3 (by simp) b1 (by simp)).symm,
        d12 b1 (by simp) b2 (by simp), d12 b1 (by simp) c2 (by simp),
        d12 b1 (by simp) a2 (by simp)⟩,
      ⟨h3ab.ne', (d23 b2 (by simp) b3 (by simp)).symm, (d23 c2 (by simp) b3 (by simp)).symm,
        (d23 a2 (by simp) b3 (by simp)).symm⟩,
      ⟨(d23 b2 (by simp) a3 (by simp)).symm, (d23 c2 (by simp) a3 (by simp)).symm,
        (d23 a2 (by simp) a3 (by simp)).symm⟩,
      ⟨h2bc.ne, h2ab.ne'⟩,
      h2ca.ne⟩
  have hchain : ([a1, c1, b1, b3, a3, b2, c2, a2] : List V).IsChain G.Adj :=
    List.IsChain.cons_cons h1ca.symm
      (List.IsChain.cons_cons h1bc.symm
        (List.IsChain.cons_cons he13
          (List.IsChain.cons_cons h3ab.symm
            (List.IsChain.cons_cons he23.symm
              (List.IsChain.cons_cons h2bc
                (List.IsChain.cons_cons h2ca (List.IsChain.singleton a2)))))))
  have hclose : ∀ h : ([a1, c1, b1, b3, a3, b2, c2, a2] : List V) ≠ [],
      G.Adj (([a1, c1, b1, b3, a3, b2, c2, a2] : List V).getLast h)
        (([a1, c1, b1, b3, a3, b2, c2, a2] : List V).head h) := by
    intro _
    exact he12.symm
  obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
  exact ⟨v, cyc, hcyc, by simpa using hlen⟩

theorem no_tri_c4 {V : Type*} {G : SimpleGraph V}
    (noC8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    {a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 : V}
    (h1ab : G.Adj a1 b1) (_h1bc : G.Adj b1 c1) (_h1ca : G.Adj c1 a1)
    (h2ab : G.Adj a2 b2) (_h2bc : G.Adj b2 c2) (_h2ca : G.Adj c2 a2)
    (h3ab : G.Adj a3 b3) (_h3bc : G.Adj b3 c3) (_h3ca : G.Adj c3 a3)
    (h4ab : G.Adj a4 b4) (_h4bc : G.Adj b4 c4) (_h4ca : G.Adj c4 a4)
    (h12 : Disjoint ({a1, b1, c1} : Set V) {a2, b2, c2})
    (h13 : Disjoint ({a1, b1, c1} : Set V) {a3, b3, c3})
    (h14 : Disjoint ({a1, b1, c1} : Set V) {a4, b4, c4})
    (h23 : Disjoint ({a2, b2, c2} : Set V) {a3, b3, c3})
    (h24 : Disjoint ({a2, b2, c2} : Set V) {a4, b4, c4})
    (h34 : Disjoint ({a3, b3, c3} : Set V) {a4, b4, c4})
    (he12 : G.Adj a1 a2) (he23 : G.Adj b2 a3) (he34 : G.Adj b3 a4) (he41 : G.Adj b4 b1) :
    False := by
  have d12 : ∀ u ∈ ({a1, b1, c1} : Set V), ∀ w ∈ ({a2, b2, c2} : Set V), u ≠ w := by
    intro u hu w hw heq; subst heq; exact Set.disjoint_left.mp h12 hu hw
  have d13 : ∀ u ∈ ({a1, b1, c1} : Set V), ∀ w ∈ ({a3, b3, c3} : Set V), u ≠ w := by
    intro u hu w hw heq; subst heq; exact Set.disjoint_left.mp h13 hu hw
  have d14 : ∀ u ∈ ({a1, b1, c1} : Set V), ∀ w ∈ ({a4, b4, c4} : Set V), u ≠ w := by
    intro u hu w hw heq; subst heq; exact Set.disjoint_left.mp h14 hu hw
  have d23 : ∀ u ∈ ({a2, b2, c2} : Set V), ∀ w ∈ ({a3, b3, c3} : Set V), u ≠ w := by
    intro u hu w hw heq; subst heq; exact Set.disjoint_left.mp h23 hu hw
  have d24 : ∀ u ∈ ({a2, b2, c2} : Set V), ∀ w ∈ ({a4, b4, c4} : Set V), u ≠ w := by
    intro u hu w hw heq; subst heq; exact Set.disjoint_left.mp h24 hu hw
  have d34 : ∀ u ∈ ({a3, b3, c3} : Set V), ∀ w ∈ ({a4, b4, c4} : Set V), u ≠ w := by
    intro u hu w hw heq; subst heq; exact Set.disjoint_left.mp h34 hu hw
  apply noC8
  have hnodup : ([a1, a2, b2, a3, b3, a4, b4, b1] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨d12 a1 (by simp) a2 (by simp), d12 a1 (by simp) b2 (by simp),
        d13 a1 (by simp) a3 (by simp), d13 a1 (by simp) b3 (by simp),
        d14 a1 (by simp) a4 (by simp), d14 a1 (by simp) b4 (by simp), h1ab.ne⟩,
      ⟨h2ab.ne, d23 a2 (by simp) a3 (by simp), d23 a2 (by simp) b3 (by simp),
        d24 a2 (by simp) a4 (by simp), d24 a2 (by simp) b4 (by simp),
        (d12 b1 (by simp) a2 (by simp)).symm⟩,
      ⟨d23 b2 (by simp) a3 (by simp), d23 b2 (by simp) b3 (by simp),
        d24 b2 (by simp) a4 (by simp), d24 b2 (by simp) b4 (by simp),
        (d12 b1 (by simp) b2 (by simp)).symm⟩,
      ⟨h3ab.ne, d34 a3 (by simp) a4 (by simp), d34 a3 (by simp) b4 (by simp),
        (d13 b1 (by simp) a3 (by simp)).symm⟩,
      ⟨d34 b3 (by simp) a4 (by simp), d34 b3 (by simp) b4 (by simp),
        (d13 b1 (by simp) b3 (by simp)).symm⟩,
      ⟨h4ab.ne, (d14 b1 (by simp) a4 (by simp)).symm⟩,
      (d14 b1 (by simp) b4 (by simp)).symm⟩
  have hchain : ([a1, a2, b2, a3, b3, a4, b4, b1] : List V).IsChain G.Adj :=
    List.IsChain.cons_cons he12
      (List.IsChain.cons_cons h2ab
        (List.IsChain.cons_cons he23
          (List.IsChain.cons_cons h3ab
            (List.IsChain.cons_cons he34
              (List.IsChain.cons_cons h4ab
                (List.IsChain.cons_cons he41 (List.IsChain.singleton b1)))))))
  have hclose : ∀ h : ([a1, a2, b2, a3, b3, a4, b4, b1] : List V) ≠ [],
      G.Adj (([a1, a2, b2, a3, b3, a4, b4, b1] : List V).getLast h)
        (([a1, a2, b2, a3, b3, a4, b4, b1] : List V).head h) := by
    intro _
    exact h1ab.symm
  obtain ⟨v, cyc, hcyc, hlen⟩ := walk_isCycle_of_ring (by simp) hnodup hchain hclose
  exact ⟨v, cyc, hcyc, by simpa using hlen⟩

theorem clawfree_contraction {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V]
    (hcubic : ∀ x : V, G.degree x = 3)
    (h2c : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y)
    (noC4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    (hclawfree : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) :
    ∃ (W : Type) (_ : Fintype W) (K : SimpleGraph W) (_ : DecidableRel K.Adj),
      Nonempty W ∧
      3 * Fintype.card W = Fintype.card V ∧
      (∀ q : W, K.degree q = 3) ∧
      (∀ (a : W) (S : Set W), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : W, y ∉ S) →
        ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, K.Adj x y) ∧
      (∀ (l : List W), 3 ≤ l.length → l.Nodup → l.IsChain K.Adj →
        (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) →
        ∀ M : ℕ, 2 * l.length ≤ M → M ≤ 3 * l.length →
          ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = M) := by
  classical
  let r : V → V → Prop := fun u v => u = v ∨ (G.Adj u v ∧ ∃ w : V, G.Adj u w ∧ G.Adj v w)
  have hr_equiv : Equivalence r := by
    refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
    · rintro u v (rfl | ⟨huv, w, huw, hvw⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨huv.symm, w, hvw, huw⟩
    · rintro u v x (rfl | ⟨huv, w1, huw1, hvw1⟩) h2
      · exact h2
      · rcases h2 with rfl | ⟨hvx, w2, hvw2, hxw2⟩
        · exact Or.inr ⟨huv, w1, huw1, hvw1⟩
        · rcases unique_triangle_of_cubic_no_c4 hcubic noC4 huv.symm hvw1 huw1 hvx hvw2 hxw2 with
            ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huw1, v, huv, hvw1.symm⟩
  let s : Setoid V := ⟨r, hr_equiv⟩
  let W : Type := Quotient s
  let hfinW : Fintype W := inferInstance
  let K : SimpleGraph W :=
    { Adj := fun q1 q2 => q1 ≠ q2 ∧ ∃ u v : V, Quotient.mk s u = q1 ∧ Quotient.mk s v = q2 ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ => ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let hdecK : DecidableRel K.Adj := inferInstance
  have hmk_eq : ∀ u v : V, Quotient.mk s u = Quotient.mk s v ↔ r u v :=
    fun u v => Quotient.eq
  have hadj_of_mk_eq : ∀ u v : V, Quotient.mk s u = Quotient.mk s v → u ≠ v → G.Adj u v := by
    intro u v heq hne
    rcases (hmk_eq u v).mp heq with rfl | ⟨hadj, _⟩
    · exact (hne rfl).elim
    · exact hadj
  have hfib_tri : ∀ q : W, ∃ a b c : V,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      Finset.univ.filter (fun u : V => Quotient.mk s u = q) = {a, b, c} := by
    intro q
    let a : V := Quotient.out q
    have haq : Quotient.mk s a = q := Quotient.out_eq q
    obtain ⟨b, c, hab, hac, hbc⟩ := hclawfree a
    refine ⟨a, b, c, hab, hbc, hac.symm, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro huq
      have hru : r a u := (hmk_eq a u).mp (haq.trans huq.symm)
      rcases hru with rfl | ⟨hau, w, haw, huw⟩
      · exact Or.inl rfl
      · rcases unique_triangle_of_cubic_no_c4 hcubic noC4 hab hac hbc hau haw huw with
          ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (hu | hu | hu)
      · rw [hu]; exact haq
      · rw [hu]; exact ((hmk_eq b a).mpr (Or.inr ⟨hab.symm, c, hbc, hac⟩)).trans haq
      · rw [hu]; exact ((hmk_eq c a).mpr (Or.inr ⟨hac.symm, b, hbc.symm, hab⟩)).trans haq
  have hfib_card : ∀ q : W, (Finset.univ.filter (fun u : V => Quotient.mk s u = q)).card = 3 := by
    intro q
    obtain ⟨a, b, c, hab, hbc, hca, hfib⟩ := hfib_tri q
    rw [hfib, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc.ne]
    · simp [hab.ne, hca.ne']
  have hneW : Nonempty W := Nonempty.map (Quotient.mk s) inferInstance
  have hcardW : 3 * Fintype.card W = Fintype.card V := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun u : V => (Quotient.mk s u : W))
      (s := Finset.univ) (t := (Finset.univ : Finset W)) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at h1
    rw [h1]
    have h2 : ∑ b : W, (Finset.univ.filter (fun u : V => (Quotient.mk s u : W) = b)).card =
        ∑ _b : W, 3 :=
      Finset.sum_congr rfl fun q _ => by convert hfib_card q
    rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  have hK_nbrs : ∀ q : W, ∃ a b c a' b' c' : V,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      (∀ u : V, Quotient.mk s u = q ↔ u = a ∨ u = b ∨ u = c) ∧
      G.Adj a a' ∧ G.Adj b b' ∧ G.Adj c c' ∧
      (∀ u : V, G.Adj a u → u = b ∨ u = c ∨ u = a') ∧
      (∀ u : V, G.Adj b u → u = a ∨ u = c ∨ u = b') ∧
      (∀ u : V, G.Adj c u → u = a ∨ u = b ∨ u = c') ∧
      Quotient.mk s a' ≠ q ∧ Quotient.mk s b' ≠ q ∧ Quotient.mk s c' ≠ q ∧
      Quotient.mk s a' ≠ Quotient.mk s b' ∧
      Quotient.mk s b' ≠ Quotient.mk s c' ∧
      Quotient.mk s c' ≠ Quotient.mk s a' ∧
      K.neighborFinset q = {Quotient.mk s a', Quotient.mk s b', Quotient.mk s c'} := by
    intro q
    obtain ⟨a, b, c, hab, hbc, hca, hfib⟩ := hfib_tri q
    have hmem_fib : ∀ u : V, Quotient.mk s u = q ↔ u = a ∨ u = b ∨ u = c := by
      intro u
      have := Finset.ext_iff.mp hfib u
      simpa using this
    obtain ⟨a', b', c', ha'a, ha'b, ha'c, hb'a, hb'b, hb'c, hc'a, hc'b, hc'c,
      haa', hbb', hcc', ha_uniq, hb_uniq, hc_uniq, ha'b', hb'c', hc'a',
      hna'b', hnb'c', hnc'a'⟩ := triangle_ext_nbrs hcubic noC4 hab hbc hca
    have hqa' : Quotient.mk s a' ≠ q := by
      intro h
      rcases (hmem_fib a').mp h with rfl | rfl | rfl
      · exact ha'a rfl
      · exact ha'b rfl
      · exact ha'c rfl
    have hqb' : Quotient.mk s b' ≠ q := by
      intro h
      rcases (hmem_fib b').mp h with rfl | rfl | rfl
      · exact hb'a rfl
      · exact hb'b rfl
      · exact hb'c rfl
    have hqc' : Quotient.mk s c' ≠ q := by
      intro h
      rcases (hmem_fib c').mp h with rfl | rfl | rfl
      · exact hc'a rfl
      · exact hc'b rfl
      · exact hc'c rfl
    have hqab : Quotient.mk s a' ≠ Quotient.mk s b' := by
      intro h
      exact hna'b' (hadj_of_mk_eq a' b' h ha'b')
    have hqbc : Quotient.mk s b' ≠ Quotient.mk s c' := by
      intro h
      exact hnb'c' (hadj_of_mk_eq b' c' h hb'c')
    have hqca : Quotient.mk s c' ≠ Quotient.mk s a' := by
      intro h
      exact hnc'a' (hadj_of_mk_eq c' a' h hc'a')
    have hnf : K.neighborFinset q = {Quotient.mk s a', Quotient.mk s b', Quotient.mk s c'} := by
      ext q'
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, u, v, huq, hvq', huv⟩
        have hv_not : Quotient.mk s v ≠ q := hvq' ▸ hne.symm
        rcases (hmem_fib u).mp huq with hu | hu | hu
        · rw [hu] at huv
          rcases ha_uniq v huv with hv | hv | hv
          · exact (hv_not (hv ▸ (hmem_fib b).mpr (Or.inr (Or.inl rfl)))).elim
          · exact (hv_not (hv ▸ (hmem_fib c).mpr (Or.inr (Or.inr rfl)))).elim
          · exact Or.inl (hv ▸ hvq'.symm)
        · rw [hu] at huv
          rcases hb_uniq v huv with hv | hv | hv
          · exact (hv_not (hv ▸ (hmem_fib a).mpr (Or.inl rfl))).elim
          · exact (hv_not (hv ▸ (hmem_fib c).mpr (Or.inr (Or.inr rfl)))).elim
          · exact Or.inr (Or.inl (hv ▸ hvq'.symm))
        · rw [hu] at huv
          rcases hc_uniq v huv with hv | hv | hv
          · exact (hv_not (hv ▸ (hmem_fib a).mpr (Or.inl rfl))).elim
          · exact (hv_not (hv ▸ (hmem_fib b).mpr (Or.inr (Or.inl rfl)))).elim
          · exact Or.inr (Or.inr (hv ▸ hvq'.symm))
      · rintro (rfl | rfl | rfl)
        · exact ⟨hqa'.symm, a, a', (hmem_fib a).mpr (Or.inl rfl), rfl, haa'⟩
        · exact ⟨hqb'.symm, b, b', (hmem_fib b).mpr (Or.inr (Or.inl rfl)), rfl, hbb'⟩
        · exact ⟨hqc'.symm, c, c', (hmem_fib c).mpr (Or.inr (Or.inr rfl)), rfl, hcc'⟩
    exact ⟨a, b, c, a', b', c', hab, hbc, hca, hmem_fib, haa', hbb', hcc',
      ha_uniq, hb_uniq, hc_uniq, hqa', hqb', hqc', hqab, hqbc, hqca, hnf⟩
  have hK_deg : ∀ q : W, K.degree q = 3 := by
    intro q
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hqab, hqbc, hqca, hnf⟩ :=
      hK_nbrs q
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqbc]
    · simp [hqab, hqca.symm]
  have hK_2c : ∀ (a : W) (S : Set W), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : W, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, K.Adj x y := by
    intro q S hqS ⟨x0, hx0S, hx0ne⟩ ⟨y0, hy0S⟩
    obtain ⟨u1, u2, u3, u1', u2', u3', h12, h23, h31, hmem_fib, h1e, h2e, h3e,
      h1_uniq, h2_uniq, h3_uniq, _, _, _, _, _, _, _⟩ := hK_nbrs q
    have hcase_two_in : ∀ (v1 v2 v3 v1' v2' : V),
        v1 ≠ v3 →
        (∀ u : V, Quotient.mk s u = q ↔ u = v1 ∨ u = v2 ∨ u = v3) →
        (∀ u : V, G.Adj v1 u → u = v2 ∨ u = v3 ∨ u = v1') →
        (∀ u : V, G.Adj v2 u → u = v1 ∨ u = v3 ∨ u = v2') →
        Quotient.mk s v1' ∈ S → Quotient.mk s v2' ∈ S →
        ∃ x ∈ S, x ≠ q ∧ ∃ y ∉ S, K.Adj x y := by
      intro v1 v2 v3 v1' v2' hv13 hmf hv1u hv2u h1in h2in
      let T : Set V := {u : V | Quotient.mk s u ∈ S}
      have hv3T : v3 ∈ T := by
        show Quotient.mk s v3 ∈ S
        rw [(hmf v3).mpr (Or.inr (Or.inr rfl))]
        exact hqS
      have hv1T : v1 ∈ T := by
        show Quotient.mk s v1 ∈ S
        rw [(hmf v1).mpr (Or.inl rfl)]
        exact hqS
      have hw0T : Quotient.out y0 ∉ T := by
        show Quotient.mk s (Quotient.out y0) ∉ S
        rwa [Quotient.out_eq y0]
      obtain ⟨u, huT, huv3, w, hwT, huw⟩ := h2c v3 T hv3T ⟨v1, hv1T, hv13⟩ ⟨Quotient.out y0, hw0T⟩
      have hquS : Quotient.mk s u ∈ S := huT
      have hqwS : Quotient.mk s w ∉ S := hwT
      have hquqw : Quotient.mk s u ≠ Quotient.mk s w := fun h => hqwS (h ▸ hquS)
      have hKuw : K.Adj (Quotient.mk s u) (Quotient.mk s w) := ⟨hquqw, u, w, rfl, rfl, huw⟩
      by_cases hquq : Quotient.mk s u = q
      · exfalso
        rcases (hmf u).mp hquq with hu | hu | hu
        · rw [hu] at huw
          rcases hv1u w huw with hw | hw | hw
          · exact hqwS (hw ▸ (hmf v2).mpr (Or.inr (Or.inl rfl)) ▸ hqS)
          · exact hqwS (hw ▸ (hmf v3).mpr (Or.inr (Or.inr rfl)) ▸ hqS)
          · exact hqwS (hw ▸ h1in)
        · rw [hu] at huw
          rcases hv2u w huw with hw | hw | hw
          · exact hqwS (hw ▸ (hmf v1).mpr (Or.inl rfl) ▸ hqS)
          · exact hqwS (hw ▸ (hmf v3).mpr (Or.inr (Or.inr rfl)) ▸ hqS)
          · exact hqwS (hw ▸ h2in)
        · exact huv3 hu
      · exact ⟨Quotient.mk s u, hquS, hquq, Quotient.mk s w, hqwS, hKuw⟩
    have hcase_two_out : ∀ (v1 v2 v3 v2' v3' : V),
        v2 ≠ v1 →
        (∀ u : V, Quotient.mk s u = q ↔ u = v1 ∨ u = v2 ∨ u = v3) →
        (∀ u : V, G.Adj v2 u → u = v1 ∨ u = v3 ∨ u = v2') →
        (∀ u : V, G.Adj v3 u → u = v1 ∨ u = v2 ∨ u = v3') →
        Quotient.mk s v2' ∉ S → Quotient.mk s v3' ∉ S →
        ∃ x ∈ S, x ≠ q ∧ ∃ y ∉ S, K.Adj x y := by
      intro v1 v2 v3 v2' v3' hv21 hmf hv2u hv3u h2out h3out
      let T : Set V := {u : V | (Quotient.mk s u ∈ S ∧ Quotient.mk s u ≠ q) ∨ u = v1}
      have hv1T : v1 ∈ T := Or.inr rfl
      have hx0T : Quotient.out x0 ∈ T :=
        Or.inl ⟨by rwa [Quotient.out_eq x0], by rwa [Quotient.out_eq x0]⟩
      have hx0ne_v1 : Quotient.out x0 ≠ v1 := by
        intro h
        have h1 : Quotient.mk s (Quotient.out x0) = Quotient.mk s v1 := congrArg (Quotient.mk s) h
        rw [Quotient.out_eq x0, (hmf v1).mpr (Or.inl rfl)] at h1
        exact hx0ne h1
      have hv2nT : v2 ∉ T := by
        rintro (⟨_, hne⟩ | heq)
        · exact hne ((hmf v2).mpr (Or.inr (Or.inl rfl)))
        · exact hv21 heq
      obtain ⟨u, huT, huv1, w, hwT, huw⟩ := h2c v1 T hv1T ⟨Quotient.out x0, hx0T, hx0ne_v1⟩ ⟨v2, hv2nT⟩
      have hu_in : Quotient.mk s u ∈ S ∧ Quotient.mk s u ≠ q := huT.resolve_right huv1
      have hquqw : Quotient.mk s u ≠ Quotient.mk s w := by
        intro h
        exact hwT (Or.inl ⟨h ▸ hu_in.1, h ▸ hu_in.2⟩)
      have hKuw : K.Adj (Quotient.mk s u) (Quotient.mk s w) := ⟨hquqw, u, w, rfl, rfl, huw⟩
      by_cases hqwS : Quotient.mk s w ∈ S
      · exfalso
        have hqwq : Quotient.mk s w = q := by
          by_contra hne
          exact hwT (Or.inl ⟨hqwS, hne⟩)
        have hwv1 : w ≠ v1 := fun h => hwT (Or.inr h)
        rcases (hmf w).mp hqwq with hw | hw | hw
        · exact hwv1 hw
        · rw [hw] at huw
          rcases hv2u u huw.symm with hu | hu | hu
          · exact hu_in.2 (hu ▸ (hmf v1).mpr (Or.inl rfl))
          · exact hu_in.2 (hu ▸ (hmf v3).mpr (Or.inr (Or.inr rfl)))
          · exact h2out (hu ▸ hu_in.1)
        · rw [hw] at huw
          rcases hv3u u huw.symm with hu | hu | hu
          · exact hu_in.2 (hu ▸ (hmf v1).mpr (Or.inl rfl))
          · exact hu_in.2 (hu ▸ (hmf v2).mpr (Or.inr (Or.inl rfl)))
          · exact h3out (hu ▸ hu_in.1)
      · exact ⟨Quotient.mk s u, hu_in.1, hu_in.2, Quotient.mk s w, hqwS, hKuw⟩
    by_cases h1in : Quotient.mk s u1' ∈ S
    · by_cases h2in : Quotient.mk s u2' ∈ S
      · exact hcase_two_in u1 u2 u3 u1' u2' h31.ne' hmem_fib h1_uniq h2_uniq h1in h2in
      · by_cases h3in : Quotient.mk s u3' ∈ S
        · exact hcase_two_in u1 u3 u2 u1' u3' h12.ne
            (fun u => by rw [hmem_fib u]; tauto)
            (fun u hu => by rcases h1_uniq u hu with h | h | h <;> tauto)
            (fun u hu => by rcases h3_uniq u hu with h | h | h <;> tauto)
            h1in h3in
        · exact hcase_two_out u1 u2 u3 u2' u3' h12.ne' hmem_fib h2_uniq h3_uniq h2in h3in
    · by_cases h2in : Quotient.mk s u2' ∈ S
      · by_cases h3in : Quotient.mk s u3' ∈ S
        · exact hcase_two_in u2 u3 u1 u2' u3' h12.ne'
            (fun u => by rw [hmem_fib u]; tauto)
            (fun u hu => by rcases h2_uniq u hu with h | h | h <;> tauto)
            (fun u hu => by rcases h3_uniq u hu with h | h | h <;> tauto)
            h2in h3in
        · exact hcase_two_out u2 u1 u3 u1' u3' h12.ne
            (fun u => by rw [hmem_fib u]; tauto)
            (fun u hu => by rcases h1_uniq u hu with h | h | h <;> tauto)
            (fun u hu => by rcases h3_uniq u hu with h | h | h <;> tauto)
            h1in h3in
      · exact hcase_two_out u3 u1 u2 u1' u2' h31.ne'
          (fun u => by rw [hmem_fib u]; tauto)
          (fun u hu => by rcases h1_uniq u hu with h | h | h <;> tauto)
          (fun u hu => by rcases h2_uniq u hu with h | h | h <;> tauto)
          h1in h2in
  have huniq_ext : ∀ u v1 v2 : V,
      Quotient.mk s v1 ≠ Quotient.mk s u → Quotient.mk s v2 ≠ Quotient.mk s u →
      G.Adj u v1 → G.Adj u v2 → v1 = v2 := by
    intro u v1 v2 hv1 hv2 huv1 huv2
    obtain ⟨a, b, c, a', b', c', _, _, _, hmf, _, _, _, ha_u, hb_u, hc_u, _, _, _, _, _, _, _⟩ :=
      hK_nbrs (Quotient.mk s u)
    rcases (hmf u).mp rfl with hu | hu | hu
    · rw [hu] at huv1 huv2
      have h1 : v1 = a' := by
        rcases ha_u v1 huv1 with h | h | h
        · exact (hv1 (h ▸ (hmf b).mpr (Or.inr (Or.inl rfl)))).elim
        · exact (hv1 (h ▸ (hmf c).mpr (Or.inr (Or.inr rfl)))).elim
        · exact h
      have h2 : v2 = a' := by
        rcases ha_u v2 huv2 with h | h | h
        · exact (hv2 (h ▸ (hmf b).mpr (Or.inr (Or.inl rfl)))).elim
        · exact (hv2 (h ▸ (hmf c).mpr (Or.inr (Or.inr rfl)))).elim
        · exact h
      exact h1.trans h2.symm
    · rw [hu] at huv1 huv2
      have h1 : v1 = b' := by
        rcases hb_u v1 huv1 with h | h | h
        · exact (hv1 (h ▸ (hmf a).mpr (Or.inl rfl))).elim
        · exact (hv1 (h ▸ (hmf c).mpr (Or.inr (Or.inr rfl)))).elim
        · exact h
      have h2 : v2 = b' := by
        rcases hb_u v2 huv2 with h | h | h
        · exact (hv2 (h ▸ (hmf a).mpr (Or.inl rfl))).elim
        · exact (hv2 (h ▸ (hmf c).mpr (Or.inr (Or.inr rfl)))).elim
        · exact h
      exact h1.trans h2.symm
    · rw [hu] at huv1 huv2
      have h1 : v1 = c' := by
        rcases hc_u v1 huv1 with h | h | h
        · exact (hv1 (h ▸ (hmf a).mpr (Or.inl rfl))).elim
        · exact (hv1 (h ▸ (hmf b).mpr (Or.inr (Or.inl rfl)))).elim
        · exact h
      have h2 : v2 = c' := by
        rcases hc_u v2 huv2 with h | h | h
        · exact (hv2 (h ▸ (hmf a).mpr (Or.inl rfl))).elim
        · exact (hv2 (h ▸ (hmf b).mpr (Or.inr (Or.inl rfl)))).elim
        · exact h
      exact h1.trans h2.symm
  have hK_lift : ∀ (l : List W), 3 ≤ l.length → l.Nodup → l.IsChain K.Adj →
      (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) →
      ∀ M : ℕ, 2 * l.length ≤ M → M ≤ 3 * l.length →
        ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = M := by
    intro l hlen hnodup hchain hclose M hMlo hMhi
    let L : ℕ := l.length
    have hL3 : 3 ≤ L := hlen
    have hLpos : 0 < L := by omega
    let sNum : ℕ := M - 2 * L
    have hsLe : sNum ≤ L := by omega
    let next : Fin L → Fin L := fun i => ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩
    let prev : Fin L → Fin L := fun i => ⟨(i.val + L - 1) % L, Nat.mod_lt _ hLpos⟩
    have hnext_prev : ∀ i : Fin L, next (prev i) = i := by
      intro i
      apply Fin.ext
      dsimp [next, prev]
      have h1 : ((i.val + L - 1) % L + 1) % L = (i.val + L - 1 + 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show i.val + L - 1 + 1 = i.val + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
    have hprev_next : ∀ i : Fin L, prev (next i) = i := by
      intro i
      apply Fin.ext
      dsimp [next, prev]
      by_cases hi : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + L - 1 = i.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · have hi_eq : i.val + 1 = L := by omega
        rw [hi_eq, Nat.mod_self, show 0 + L - 1 = L - 1 by omega,
          Nat.mod_eq_of_lt (by omega : L - 1 < L)]
        omega
    have hnext_ne_prev : ∀ i : Fin L, next i ≠ prev i := by
      intro i heq
      have hval : (i.val + 1) % L = (i.val + L - 1) % L := congrArg Fin.val heq
      by_cases h0 : i.val = 0
      · rw [h0] at hval
        rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < L),
          Nat.mod_eq_of_lt (by omega : 0 + L - 1 < L)] at hval
        omega
      · by_cases hlast : i.val + 1 = L
        · rw [hlast, Nat.mod_self] at hval
          have h2 : i.val + L - 1 = L + (i.val - 1) := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < L)] at hval
          omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L)] at hval
          have h2 : i.val + L - 1 = L + (i.val - 1) := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < L)] at hval
          omega
    have hK_step : ∀ i : Fin L, K.Adj (l[i.val]'i.isLt) (l[(next i).val]'(next i).isLt) := by
      intro i
      by_cases hi : i.val + 1 < L
      · have hidx : (next i).val = i.val + 1 := Nat.mod_eq_of_lt hi
        simpa [hidx] using List.isChain_iff_getElem.mp hchain i.val hi
      · have hi_eq : i.val = L - 1 := by omega
        have hidx : (next i).val = 0 := by
          dsimp [next]
          rw [show i.val + 1 = L by omega, Nat.mod_self]
        have hlne : l ≠ [] := List.ne_nil_of_length_pos hLpos
        have hgl : l[i.val]'i.isLt = l.getLast hlne := by
          rw [List.getLast_eq_getElem]
          congr 1
        have hhd : l[(next i).val]'(next i).isLt = l.head hlne := by
          rw [List.head_eq_getElem_zero]
          congr 1
        rw [hgl, hhd]
        exact hclose hlne
    have hstep_exists : ∀ i : Fin L, ∃ p : V × V,
        Quotient.mk s p.1 = l[i.val]'i.isLt ∧
        Quotient.mk s p.2 = l[(next i).val]'(next i).isLt ∧
        G.Adj p.1 p.2 := by
      intro i
      obtain ⟨_, u, v, hu, hv, huv⟩ := hK_step i
      exact ⟨(u, v), hu, hv, huv⟩
    let stepPair : Fin L → V × V := fun i => Classical.choose (hstep_exists i)
    have hstep_spec : ∀ i : Fin L,
        Quotient.mk s (stepPair i).1 = l[i.val]'i.isLt ∧
        Quotient.mk s (stepPair i).2 = l[(next i).val]'(next i).isLt ∧
        G.Adj (stepPair i).1 (stepPair i).2 :=
      fun i => Classical.choose_spec (hstep_exists i)
    let exitV : Fin L → V := fun i => (stepPair i).1
    let entryV : Fin L → V := fun i => (stepPair (prev i)).2
    have hexit_mk : ∀ i : Fin L, Quotient.mk s (exitV i) = l[i.val]'i.isLt :=
      fun i => (hstep_spec i).1
    have hentry_mk : ∀ i : Fin L, Quotient.mk s (entryV i) = l[i.val]'i.isLt := by
      intro i
      have h1 := (hstep_spec (prev i)).2.1
      rw [hnext_prev i] at h1
      exact h1
    have hbridge : ∀ i : Fin L, G.Adj (exitV i) (entryV (next i)) := by
      intro i
      dsimp [exitV, entryV]
      rw [hprev_next i]
      exact (hstep_spec i).2.2
    have hentry_ne_exit : ∀ i : Fin L, entryV i ≠ exitV i := by
      intro i heq
      have h1 : G.Adj (exitV i) (stepPair i).2 := (hstep_spec i).2.2
      have h2 : G.Adj (exitV i) (exitV (prev i)) := by
        rw [← heq]
        exact (hstep_spec (prev i)).2.2.symm
      have hne1 : Quotient.mk s (stepPair i).2 ≠ Quotient.mk s (exitV i) := by
        rw [(hstep_spec i).2.1, hexit_mk i]
        exact (hK_step i).1.symm
      have hne2 : Quotient.mk s (exitV (prev i)) ≠ Quotient.mk s (exitV i) := by
        rw [hexit_mk (prev i), hexit_mk i]
        have hk := hK_step (prev i)
        rw [hnext_prev i] at hk
        exact hk.1
      have hsame := huniq_ext (exitV i) (stepPair i).2 (exitV (prev i)) hne1 hne2 h1 h2
      have hqeq : l[(next i).val]'(next i).isLt = l[(prev i).val]'(prev i).isLt := by
        rw [← (hstep_spec i).2.1, ← hexit_mk (prev i), hsame]
      have hidx_eq := (List.Nodup.getElem_inj_iff hnodup).mp hqeq
      exact hnext_ne_prev i (Fin.ext hidx_eq)
    have hmid_exists : ∀ i : Fin L, ∃ w : V,
        Quotient.mk s w = l[i.val]'i.isLt ∧ w ≠ entryV i ∧ w ≠ exitV i := by
      intro i
      let fib : Finset V := Finset.univ.filter (fun u : V => Quotient.mk s u = l[i.val]'i.isLt)
      have he_mem : entryV i ∈ fib := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hentry_mk i⟩
      have hx_mem : exitV i ∈ fib.erase (entryV i) :=
        Finset.mem_erase.mpr ⟨(hentry_ne_exit i).symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexit_mk i⟩⟩
      have hcard_rem : ((fib.erase (entryV i)).erase (exitV i)).card = 1 := by
        rw [Finset.card_erase_of_mem hx_mem, Finset.card_erase_of_mem he_mem, hfib_card]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((fib.erase (entryV i)).erase (exitV i)).card)
      have hwx : w ≠ exitV i := (Finset.mem_erase.mp hw).1
      have hw2 := (Finset.mem_erase.mp hw).2
      have hwe : w ≠ entryV i := (Finset.mem_erase.mp hw2).1
      have hwf : Quotient.mk s w = l[i.val]'i.isLt :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hw2).2).2
      exact ⟨w, hwf, hwe, hwx⟩
    let midV : Fin L → V := fun i => Classical.choose (hmid_exists i)
    have hmid_spec : ∀ i : Fin L,
        Quotient.mk s (midV i) = l[i.val]'i.isLt ∧ midV i ≠ entryV i ∧ midV i ≠ exitV i :=
      fun i => Classical.choose_spec (hmid_exists i)
    let seg : Fin L → List V := fun i =>
      if i.val < sNum then [entryV i, midV i, exitV i] else [entryV i, exitV i]
    let ring : List V := (List.finRange L).flatMap seg
    have hseg_ne : ∀ i : Fin L, seg i ≠ [] := by
      intro i
      dsimp [seg]
      split_ifs <;> simp
    have hseg_hd : ∀ i : Fin L, ∀ h : seg i ≠ [], (seg i).head h = entryV i := by
      intro i h
      dsimp [seg]
      split_ifs <;> rfl
    have hseg_tl : ∀ i : Fin L, ∀ h : seg i ≠ [], (seg i).getLast h = exitV i := by
      intro i h
      dsimp [seg]
      split_ifs <;> rfl
    have hseg_chain : ∀ i : Fin L, (seg i).IsChain G.Adj := by
      intro i
      dsimp [seg]
      split_ifs
      · exact List.IsChain.cons_cons
          (hadj_of_mk_eq _ _ ((hentry_mk i).trans (hmid_spec i).1.symm) (hmid_spec i).2.1.symm)
          (List.IsChain.cons_cons
            (hadj_of_mk_eq _ _ ((hmid_spec i).1.trans (hexit_mk i).symm) (hmid_spec i).2.2)
            (List.IsChain.singleton _))
      · exact List.IsChain.cons_cons
          (hadj_of_mk_eq _ _ ((hentry_mk i).trans (hexit_mk i).symm) (hentry_ne_exit i))
          (List.IsChain.singleton _)
    have hseg_nodup : ∀ i : Fin L, (seg i).Nodup := by
      intro i
      dsimp [seg]
      split_ifs
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨(hmid_spec i).2.1.symm, hentry_ne_exit i⟩, (hmid_spec i).2.2⟩
      · simp [hentry_ne_exit i]
    have hseg_mk : ∀ i : Fin L, ∀ v ∈ seg i, Quotient.mk s v = l[i.val]'i.isLt := by
      intro i v hv
      dsimp [seg] at hv
      split_ifs at hv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact hentry_mk i
        · exact (hmid_spec i).1
        · exact hexit_mk i
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hentry_mk i
        · exact hexit_mk i
    have hfin_link : (List.finRange L).IsChain (fun i j => G.Adj (exitV i) (entryV j)) := by
      rw [List.isChain_iff_getElem]
      intro k hk
      simp only [List.length_finRange] at hk
      simp only [List.getElem_finRange, Fin.cast_mk]
      have hnext_k : next ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      rw [← hnext_k]
      exact hbridge ⟨k, by omega⟩
    obtain ⟨hring_chain, hring_hl⟩ := flatMap_isChain_head_last seg entryV exitV (List.finRange L)
      (fun i _ => hseg_ne i) (fun i _ => hseg_hd i) (fun i _ => hseg_tl i)
      (fun i _ => hseg_chain i) hfin_link
    have hring_nodup : ring.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => hseg_nodup i, ?_⟩
      refine (List.nodup_finRange L).pairwise_of_forall_ne (fun i _ j _ hij => ?_)
      change (seg i).Disjoint (seg j)
      rw [List.disjoint_left]
      intro v hvi hvj
      have hqeq : l[i.val]'i.isLt = l[j.val]'j.isLt :=
        (hseg_mk i v hvi).symm.trans (hseg_mk j v hvj)
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hqeq
      exact hij (Fin.ext hidx)
    have hring_len : ring.length = M := by
      have h1 : ring.length = ((List.finRange L).map (fun i => (seg i).length)).sum :=
        List.length_flatMap
      have h2 : ((List.finRange L).map (fun i => (seg i).length)).sum =
          ∑ i : Fin L, (seg i).length := by
        rw [← Finset.sum_coe_sort (s := (Finset.univ : Finset (Fin L)))]
        simp [Fin.sum_univ_def]
      rw [h1, h2]
      have hseg_len : ∀ i : Fin L, (seg i).length = 2 + if i.val < sNum then 1 else 0 := by
        intro i
        dsimp [seg]
        split_ifs <;> rfl
      simp_rw [hseg_len, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
      have hcard_lt : (Finset.univ.filter (fun i : Fin L => i.val < sNum)).card = sNum := by
        have hbij : Finset.card (Finset.univ.filter (fun i : Fin L => i.val < sNum)) =
            Finset.card (Finset.univ : Finset (Fin sNum)) := by
          refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hsLe⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        simpa using hbij
      rw [hcard_lt]
      omega
    have hring_close : ∀ h : ring ≠ [], G.Adj (ring.getLast h) (ring.head h) := by
      intro h
      have hfr_ne : List.finRange L ≠ [] := by
        intro heq
        have := congrArg List.length heq
        simp at this
        omega
      obtain ⟨hfx, hhd_eq, htl_eq⟩ := hring_hl hfr_ne
      rw [show ring.getLast h = ring.getLast hfx from rfl,
        show ring.head h = ring.head hfx from rfl, hhd_eq, htl_eq]
      have hfr_hd : (List.finRange L).head hfr_ne = ⟨0, hLpos⟩ := by
        rw [List.head_eq_getElem_zero]
        simp
      have hfr_tl : (List.finRange L).getLast hfr_ne = ⟨L - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem]
        simp
      rw [hfr_hd, hfr_tl]
      have hnext_last : next ⟨L - 1, by omega⟩ = ⟨0, hLpos⟩ := by
        apply Fin.ext
        dsimp [next]
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      rw [← hnext_last]
      exact hbridge ⟨L - 1, by omega⟩
    obtain ⟨v, c, hcyc, hclen⟩ := walk_isCycle_of_ring (by omega) hring_nodup hring_chain hring_close
    exact ⟨v, c, hcyc, hclen.trans hring_len⟩
  exact ⟨W, hfinW, K, hdecK, hneW, hcardW, hK_deg, hK_2c, hK_lift⟩

end W3TriContract

-- Algebraic lower bounds on claw-free cubic graphs avoiding cycle lengths in
-- [3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16].

namespace W3ClawFree

open SimpleGraph Finset

-- Cycle and neighbor helper lemmas

private theorem fin_ofNat_succ {m : ℕ} [NeZero m] (t : ℕ) :
    Fin.ofNat m (t + 1) = Fin.ofNat m t + 1 := by
  apply Fin.ext
  change (t + 1) % m = (t % m + 1 % m) % m
  rw [Nat.add_mod]

private theorem fin_ofNat_val_eq {m : ℕ} [NeZero m] (x : Fin m) :
    Fin.ofNat m x.val = x := by
  apply Fin.ext
  change x.val % m = x.val
  exact Nat.mod_eq_of_lt x.isLt

private theorem fin_ofNat_sub_add {m : ℕ} [NeZero m] (x : Fin m) :
    Fin.ofNat m (m - x.val) + x = 0 := by
  apply Fin.ext
  have hx : x.val ≤ m := Nat.le_of_lt x.isLt
  change ((m - x.val) % m + x.val) % m = 0
  rw [Nat.mod_add_mod, Nat.sub_add_cancel hx, Nat.mod_self]

private theorem ring_to_fin {W : Type*} {K : SimpleGraph W} {m : ℕ} [NeZero m]
    (l : List W) (hlen : l.length = m) (hnd : l.Nodup) (hch : l.IsChain K.Adj)
    (hcl : ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) :
    ∃ c : Fin m → W, Function.Injective c ∧ ∀ i : Fin m, K.Adj (c i) (c (i + 1)) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨fun i => l[i.val]'(by omega), ?_, ?_⟩
  · intro i j hij
    have hval : i.val = j.val :=
      (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext hval
  · intro i
    dsimp only
    by_cases hi : i.val + 1 < m
    · have hnext : (i + 1).val = i.val + 1 := by
        change (i.val + 1 % m) % m = i.val + 1
        by_cases hm1 : m = 1
        · omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hi]
      have hadj := (List.isChain_iff_getElem.mp hch) i.val (by omega)
      simpa only [hnext] using hadj
    · have hi_eq : i.val = m - 1 := by omega
      have hnext : (i + 1).val = 0 := by
        change (i.val + 1 % m) % m = 0
        by_cases hm1 : m = 1
        · subst hm1; omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < m), hi_eq, Nat.sub_add_cancel hm_pos, Nat.mod_self]
      have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlast : l[i.val]'(by omega) = l.getLast hne := by
        rw [List.getLast_eq_getElem]
        congr 1; omega
      have hhead : l[(i + 1).val]'(by omega) = l.head hne := by
        rw [List.head_eq_getElem_zero]
        congr 1
      rw [hlast, hhead]
      exact hcl hne

private theorem exists_arc {W : Type*} {K : SimpleGraph W} {m : ℕ} [NeZero m]
    {c : Fin m → W} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin m, K.Adj (c i) (c (i + 1)))
    (i : Fin m) (k : ℕ) (hk : k < m) :
    ∃ a : List W, a.length = k + 1 ∧ a.Nodup ∧ a.IsChain K.Adj ∧
      (∀ v ∈ a, v ∈ Set.range c) ∧
      (∀ h : a ≠ [], a.head h = c i) ∧
      (∀ h : a ≠ [], a.getLast h = c (i + Fin.ofNat m k)) := by
  let a : List W := (List.range (k + 1)).map (fun t : ℕ => c (i + Fin.ofNat m t))
  refine ⟨a, by simp [a], ?_, ?_, ?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro t1 ht1 t2 ht2 heq
    rw [List.mem_range] at ht1 ht2
    have h1 : Fin.ofNat m t1 = Fin.ofNat m t2 := add_left_cancel (hc_inj heq)
    have h2 : t1 % m = t2 % m := congrArg Fin.val h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    exact h2
  · rw [List.isChain_iff_getElem]
    intro t ht
    have ht' : t + 1 < k + 1 := by simpa [a] using ht
    simp only [a, List.getElem_map, List.getElem_range]
    rw [fin_ofNat_succ, ← add_assoc]
    exact hc_adj (i + Fin.ofNat m t)
  · intro v hv
    simp only [a, List.mem_map, List.mem_range] at hv
    obtain ⟨t, _, rfl⟩ := hv
    exact ⟨i + Fin.ofNat m t, rfl⟩
  · intro h
    rw [List.head_eq_getElem_zero]
    simp [a]
  · intro h
    rw [List.getLast_eq_getElem]
    simp [a]

private theorem ring_of_path_on_cycle_one {W : Type*} {K : SimpleGraph W} {m : ℕ} [NeZero m]
    {c : Fin m → W} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin m, K.Adj (c i) (c (i + 1)))
    {i j : Fin m} (hij : i ≠ j)
    (p : List W) (hp : p ≠ []) (hp_nd : p.Nodup) (hp_ch : p.IsChain K.Adj)
    (hp_disj : ∀ v ∈ p, v ∉ Set.range c)
    (hadj1 : K.Adj (c i) (p.head hp))
    (hadj2 : K.Adj (p.getLast hp) (c j)) :
    ∃ l : List W, l.length = p.length + 1 + (m - (j - i).val) ∧
      l.Nodup ∧ l.IsChain K.Adj ∧ (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) := by
  have hd_pos : 0 < (j - i).val := by
    have hne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
  have hd_lt : (j - i).val < m := (j - i).isLt
  have hk_lt : m - (j - i).val < m := by omega
  obtain ⟨a, ha_len, ha_nd, ha_ch, ha_ran, ha_hd, ha_lt⟩ :=
    exists_arc hc_inj hc_adj j (m - (j - i).val) hk_lt
  have ha_ne : a ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hj_end : j + Fin.ofNat m (m - (j - i).val) = i := by
    calc j + Fin.ofNat m (m - (j - i).val)
        = i + (Fin.ofNat m (m - (j - i).val) + (j - i)) := by abel
      _ = i + 0 := by rw [fin_ofNat_sub_add (j - i)]
      _ = i := add_zero i
  refine ⟨p ++ a, by simp [ha_len]; omega, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hp_nd, ha_nd, ?_⟩
    intro u hu v hv heq
    subst heq
    exact hp_disj u hu (ha_ran u hv)
  · refine List.IsChain.append hp_ch ha_ch ?_
    intro u hu v hv
    have hu' : u = p.getLast hp := by
      rw [List.getLast?_eq_some_getLast hp] at hu
      exact Option.some.inj hu.symm
    have hv' : v = a.head ha_ne := by
      rw [List.head?_eq_some_head ha_ne] at hv
      exact Option.some.inj hv.symm
    rw [hu', hv', ha_hd ha_ne]
    exact hadj2
  · intro h
    rw [List.getLast_append_of_ne_nil _ ha_ne, List.head_append_of_ne_nil hp,
      ha_lt ha_ne, hj_end]
    exact hadj1

private theorem ring_of_path_on_cycle {W : Type*} {K : SimpleGraph W} {m : ℕ} [NeZero m]
    {c : Fin m → W} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin m, K.Adj (c i) (c (i + 1)))
    {i j : Fin m} (hij : i ≠ j)
    (p : List W) (hp : p ≠ []) (hp_nd : p.Nodup) (hp_ch : p.IsChain K.Adj)
    (hp_disj : ∀ v ∈ p, v ∉ Set.range c)
    (hadj1 : K.Adj (c i) (p.head hp))
    (hadj2 : K.Adj (p.getLast hp) (c j)) :
    (∃ l : List W, l.length = p.length + 1 + (j - i).val ∧
      l.Nodup ∧ l.IsChain K.Adj ∧ (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h))) ∧
    (∃ l : List W, l.length = p.length + 1 + (m - (j - i).val) ∧
      l.Nodup ∧ l.IsChain K.Adj ∧ (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h))) := by
  refine ⟨?_, ring_of_path_on_cycle_one hc_inj hc_adj hij p hp hp_nd hp_ch hp_disj hadj1 hadj2⟩
  have hpr_ne : p.reverse ≠ [] := by simp [hp]
  have hpr_nd : p.reverse.Nodup := List.nodup_reverse.mpr hp_nd
  have hpr_ch : p.reverse.IsChain K.Adj :=
    List.isChain_reverse.mpr (hp_ch.imp fun _ _ h => h.symm)
  have hpr_disj : ∀ v ∈ p.reverse, v ∉ Set.range c := by
    intro v hv; exact hp_disj v (List.mem_reverse.mp hv)
  have hpr_adj1 : K.Adj (c j) (p.reverse.head hpr_ne) := by
    rw [List.head_reverse]; exact hadj2.symm
  have hpr_adj2 : K.Adj (p.reverse.getLast hpr_ne) (c i) := by
    rw [List.getLast_reverse]; exact hadj1.symm
  obtain ⟨l, hlen, hnd, hch, hcl⟩ :=
    ring_of_path_on_cycle_one hc_inj hc_adj hij.symm p.reverse hpr_ne hpr_nd hpr_ch hpr_disj
      hpr_adj1 hpr_adj2
  have hsub : m - (i - j).val = (j - i).val := by
    have hd_pos : 0 < (j - i).val := by
      have hne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
      exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
    have hval : (i - j).val = m - (j - i).val := by
      have hneg : i - j = -(j - i) := by abel
      rw [hneg, Fin.val_neg']
      rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨l, ?_, hnd, hch, hcl⟩
  simpa [hsub] using hlen

private theorem ring_of_chord {W : Type*} {K : SimpleGraph W} {m : ℕ} [NeZero m]
    {c : Fin m → W} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin m, K.Adj (c i) (c (i + 1)))
    {i j : Fin m} (hij : i ≠ j) (hadj : K.Adj (c i) (c j)) :
    (∃ l : List W, l.length = (j - i).val + 1 ∧
      l.Nodup ∧ l.IsChain K.Adj ∧ (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h))) ∧
    (∃ l : List W, l.length = m - (j - i).val + 1 ∧
      l.Nodup ∧ l.IsChain K.Adj ∧ (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h))) := by
  have hd_pos : 0 < (j - i).val := by
    have hne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
  have hd_lt : (j - i).val < m := (j - i).isLt
  constructor
  · obtain ⟨a, ha_len, ha_nd, ha_ch, _, ha_hd, ha_lt⟩ := exists_arc hc_inj hc_adj i (j - i).val hd_lt
    refine ⟨a, ha_len, ha_nd, ha_ch, fun h => ?_⟩
    rw [ha_lt h, ha_hd h, fin_ofNat_val_eq]
    have h1 : i + (j - i) = j := by abel
    rw [h1]
    exact hadj.symm
  · obtain ⟨a, ha_len, ha_nd, ha_ch, _, ha_hd, ha_lt⟩ :=
      exists_arc hc_inj hc_adj j (m - (j - i).val) (by omega)
    have hj_end : j + Fin.ofNat m (m - (j - i).val) = i := by
      calc j + Fin.ofNat m (m - (j - i).val)
          = i + (Fin.ofNat m (m - (j - i).val) + (j - i)) := by abel
        _ = i + 0 := by rw [fin_ofNat_sub_add (j - i)]
        _ = i := add_zero i
    refine ⟨a, ha_len, ha_nd, ha_ch, fun h => ?_⟩
    rw [ha_lt h, ha_hd h, hj_end]
    exact hadj

private theorem ring3 {W : Type*} {K : SimpleGraph W} {a b c : W}
    (hab : K.Adj a b) (hbc : K.Adj b c) (hca : K.Adj c a) :
    ∃ l : List W, l.length = 3 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
      (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) := by
  refine ⟨[a, b, c], rfl, ?_, ?_, ?_⟩
  · simp [K.ne_of_adj hab, K.ne_of_adj hbc, (K.ne_of_adj hca).symm]
  · simp [hab, hbc]
  · intro _; simpa using hca

private theorem ring4 {W : Type*} {K : SimpleGraph W} {a b c d : W}
    (hab : K.Adj a b) (hbc : K.Adj b c) (hcd : K.Adj c d) (hda : K.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ l : List W, l.length = 4 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
      (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) := by
  refine ⟨[a, b, c, d], rfl, ?_, ?_, ?_⟩
  · simp [K.ne_of_adj hab, K.ne_of_adj hbc, K.ne_of_adj hcd, (K.ne_of_adj hda).symm, hac, hbd]
  · simp [hab, hbc, hcd]
  · intro _; simpa using hda

private theorem exists_unique_third_neighbor {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] {v a b : W} (hdeg : K.degree v = 3)
    (hva : K.Adj v a) (hvb : K.Adj v b) (hab : a ≠ b) :
    ∃ w : W, K.Adj v w ∧ w ≠ a ∧ w ≠ b ∧ ∀ x : W, K.Adj v x → x = a ∨ x = b ∨ x = w := by
  classical
  have ha : a ∈ K.neighborFinset v := (K.mem_neighborFinset v a).mpr hva
  have hb : b ∈ (K.neighborFinset v).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (K.mem_neighborFinset v b).mpr hvb⟩
  have hcard : (((K.neighborFinset v).erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
      K.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hw_mem : w ∈ ((K.neighborFinset v).erase a).erase b := by rw [hw]; simp
  obtain ⟨hwb, hw1⟩ := Finset.mem_erase.mp hw_mem
  obtain ⟨hwa, hw2⟩ := Finset.mem_erase.mp hw1
  refine ⟨w, (K.mem_neighborFinset v w).mp hw2, hwa, hwb, ?_⟩
  intro x hvx
  by_cases hxa : x = a
  · exact Or.inl hxa
  · by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    · right; right
      have hx_mem : x ∈ ((K.neighborFinset v).erase a).erase b :=
        Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, (K.mem_neighborFinset v x).mpr hvx⟩⟩
      rw [hw, Finset.mem_singleton] at hx_mem
      exact hx_mem

private theorem exists_two_other_neighbors {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] {v a : W} (hdeg : K.degree v = 3) (hva : K.Adj v a) :
    ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ b : Fin 2, K.Adj v (f b) ∧ f b ≠ a) ∧
      (∀ x : W, K.Adj v x → x = a ∨ ∃ b : Fin 2, x = f b) := by
  classical
  have ha : a ∈ K.neighborFinset v := (K.mem_neighborFinset v a).mpr hva
  have hcard : ((K.neighborFinset v).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, K.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨u0, u1, hne, hu⟩ := Finset.card_eq_two.mp hcard
  have hu0 : u0 ∈ (K.neighborFinset v).erase a := by rw [hu]; simp
  have hu1 : u1 ∈ (K.neighborFinset v).erase a := by rw [hu]; simp
  obtain ⟨hu0a, hu0v⟩ := Finset.mem_erase.mp hu0
  obtain ⟨hu1a, hu1v⟩ := Finset.mem_erase.mp hu1
  let f : Fin 2 → W := fun b => if b = 0 then u0 else u1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro b1 b2 h
    fin_cases b1 <;> fin_cases b2
    · rfl
    · have : u0 = u1 := by simpa [f] using h
      exact (hne this).elim
    · have : u1 = u0 := by simpa [f] using h
      exact (hne this.symm).elim
    · rfl
  · intro b
    fin_cases b
    · exact ⟨(K.mem_neighborFinset v u0).mp hu0v, hu0a⟩
    · exact ⟨(K.mem_neighborFinset v u1).mp hu1v, hu1a⟩
  · intro x hvx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      have hx : x ∈ (K.neighborFinset v).erase a :=
        Finset.mem_erase.mpr ⟨hxa, (K.mem_neighborFinset v x).mpr hvx⟩
      rw [hu, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩

private theorem exists_neighbor_outside {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] {v : W} (hdeg : K.degree v = 3) (S : Set W)
    (hle : ∃ a b : W, ∀ x : W, K.Adj v x → x ∈ S → x = a ∨ x = b) :
    ∃ y : W, K.Adj v y ∧ y ∉ S := by
  classical
  obtain ⟨a, b, hab⟩ := hle
  by_contra hno
  push Not at hno
  have hsub : K.neighborFinset v ⊆ ({a, b} : Finset W) := by
    intro x hx
    have hvx : K.Adj v x := (K.mem_neighborFinset v x).mp hx
    rcases hab x hvx (hno x hvx) with rfl | rfl <;> simp
  have hc1 : (K.neighborFinset v).card ≤ ({a, b} : Finset W).card := Finset.card_le_card hsub
  have hc2 : ({a, b} : Finset W).card ≤ 2 := Finset.card_le_two
  rw [K.card_neighborFinset_eq_degree, hdeg] at hc1
  omega

-- Theorem 1: C5 implies at least 80 vertices

theorem clawfree_K_c5_ge_80 {W : Type*} [Fintype W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hcubic : ∀ v : W, K.degree v = 3)
    (hforb : ∀ l : List W, l.length ∈ ([3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16] : List ℕ) →
      l.Nodup → l.IsChain K.Adj → (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False)
    (hc5 : ∃ c : List W, c.length = 5 ∧ c.Nodup ∧ c.IsChain K.Adj ∧
      (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h))) :
    80 ≤ Fintype.card W := by
  classical
  obtain ⟨cl, hcl_len, hcl_nd, hcl_ch, hcl_cl⟩ := hc5
  obtain ⟨c, hc_inj, hc_adj⟩ := ring_to_fin cl hcl_len hcl_nd hcl_ch hcl_cl
  have hc_adj_prev : ∀ i : Fin 5, K.Adj (c i) (c (i - 1)) := by
    intro i
    have h := hc_adj (i - 1)
    have h1 : i - 1 + 1 = i := by abel
    rw [h1] at h
    exact h.symm
  -- No chords on C5
  have hc_nochord : ∀ i j : Fin 5, K.Adj (c i) (c j) → j = i - 1 ∨ j = i + 1 := by
    intro i j hadj
    have hij : i ≠ j := fun h => K.irrefl (h ▸ hadj)
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
      ring_of_chord hc_inj hc_adj hij hadj
    have hd1 : (j - i).val ≠ 0 := fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm
    have hd2 : (j - i).val ≠ 1 := by
      intro h
      have hjeq : j - i = 1 := Fin.ext h
      exact hnot.2 (by calc j = i + (j - i) := by abel
        _ = i + 1 := by rw [hjeq])
    have hd4 : (j - i).val ≠ 4 := by
      intro h
      have hjeq : j - i = 4 := Fin.ext h
      have h4 : (4 : Fin 5) = -1 := by decide
      rw [h4] at hjeq
      exact hnot.1 (by calc j = i + (j - i) := by abel
        _ = i + (-1) := by rw [hjeq]
        _ = i - 1 := by abel)
    have hd_lt : (j - i).val < 5 := (j - i).isLt
    have hcases : (j - i).val = 2 ∨ (j - i).val = 3 := by omega
    rcases hcases with h2 | h3
    · exact hforb l1 (by rw [hl1, h2]; decide) nd1 ch1 cl1
    · exact hforb l2 (by rw [hl2, h3]; decide) nd2 ch2 cl2
  -- Layer 1: unique external neighbor w i of c i
  have hw_ex : ∀ i : Fin 5, ∃ w : W, K.Adj (c i) w ∧ w ∉ Set.range c ∧
      ∀ x : W, K.Adj (c i) x → x = c (i - 1) ∨ x = c (i + 1) ∨ x = w := by
    intro i
    have hne : c (i - 1) ≠ c (i + 1) := by
      intro h
      have h1 : i - 1 = i + 1 := hc_inj h
      have h2 : (2 : Fin 5) = 0 := by
        calc (2 : Fin 5) = (i + 1) - (i - 1) := by abel
          _ = (i + 1) - (i + 1) := by rw [h1]
          _ = 0 := sub_self _
      exact absurd h2 (by decide)
    obtain ⟨w, hw_adj, hwm, hwp, hwall⟩ :=
      exists_unique_third_neighbor (hcubic (c i)) (hc_adj_prev i) (hc_adj i) hne
    refine ⟨w, hw_adj, ?_, hwall⟩
    rintro ⟨j, rfl⟩
    rcases hc_nochord i j hw_adj with rfl | rfl
    · exact hwm rfl
    · exact hwp rfl
  let w : Fin 5 → W := fun i => (hw_ex i).choose
  have hw_adj : ∀ i, K.Adj (c i) (w i) := fun i => (hw_ex i).choose_spec.1
  have hw_n0 : ∀ i, w i ∉ Set.range c := fun i => (hw_ex i).choose_spec.2.1
  have hc_full : ∀ i x, K.Adj (c i) x → x = c (i - 1) ∨ x = c (i + 1) ∨ x = w i :=
    fun i => (hw_ex i).choose_spec.2.2
  -- w is injective
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have hp : ([w i] : List W) ≠ [] := by simp
    obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
      ring_of_path_on_cycle hc_inj hc_adj hne [w i] hp (by simp) (by simp)
        (by intro v hv; simp at hv; subst hv; exact hw_n0 i)
        (by simpa using hw_adj i) (by simpa [hij] using (hw_adj j).symm)
    have hd_pos : 0 < (j - i).val :=
      Nat.pos_of_ne_zero (fun h => hne (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd_lt : (j - i).val < 5 := (j - i).isLt
    have hcases : (j - i).val = 1 ∨ (j - i).val = 2 ∨ (j - i).val = 3 ∨ (j - i).val = 4 := by omega
    rcases hcases with h | h | h | h
    · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
    · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
    · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
    · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
  -- No edges within L1
  have hw_noedge : ∀ i j : Fin 5, ¬ K.Adj (w i) (w j) := by
    intro i j hadj
    have hne : i ≠ j := fun h => K.irrefl (h ▸ hadj)
    have hp : ([w i, w j] : List W) ≠ [] := by simp
    obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
      ring_of_path_on_cycle hc_inj hc_adj hne [w i, w j] hp
        (by simp [K.ne_of_adj hadj]) (by simp [hadj])
        (by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hw_n0 i; exact hw_n0 j)
        (by simpa using hw_adj i) (by simpa using (hw_adj j).symm)
    have hd_pos : 0 < (j - i).val :=
      Nat.pos_of_ne_zero (fun h => hne (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd_lt : (j - i).val < 5 := (j - i).isLt
    have hcases : (j - i).val = 1 ∨ (j - i).val = 2 ∨ (j - i).val = 3 ∨ (j - i).val = 4 := by omega
    rcases hcases with h | h | h | h
    · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
    · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
    · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
    · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
  -- Layer 2: two neighbors u i 0, u i 1 of w i outside L0 ∪ L1
  have hu_ex : ∀ i : Fin 5, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ a : Fin 2, K.Adj (w i) (f a) ∧ f a ∉ Set.range c ∧ f a ∉ Set.range w) ∧
      (∀ x : W, K.Adj (w i) x → x = c i ∨ ∃ a : Fin 2, x = f a) := by
    intro i
    obtain ⟨f, hf_inj, hf_adj, hf_full⟩ :=
      exists_two_other_neighbors (hcubic (w i)) (hw_adj i).symm
    refine ⟨f, hf_inj, fun a => ⟨(hf_adj a).1, ?_, ?_⟩, hf_full⟩
    · rintro ⟨j, hj⟩
      have hcj : K.Adj (c j) (w i) := hj ▸ (hf_adj a).1.symm
      rcases hc_full j (w i) hcj with h1 | h1 | h1
      · exact hw_n0 i ⟨j - 1, h1.symm⟩
      · exact hw_n0 i ⟨j + 1, h1.symm⟩
      · have hij : i = j := hw_inj h1
        exact (hf_adj a).2 (by rw [← hj, hij])
    · rintro ⟨j, hj⟩
      exact hw_noedge i j (hj ▸ (hf_adj a).1)
  let u : Fin 5 → Fin 2 → W := fun i => (hu_ex i).choose
  have hu_inj_local : ∀ i, Function.Injective (u i) := fun i => (hu_ex i).choose_spec.1
  have hu_adj : ∀ i a, K.Adj (w i) (u i a) := fun i a => ((hu_ex i).choose_spec.2.1 a).1
  have hu_n0 : ∀ i a, u i a ∉ Set.range c := fun i a => ((hu_ex i).choose_spec.2.1 a).2.1
  have hu_n1 : ∀ i a, u i a ∉ Set.range w := fun i a => ((hu_ex i).choose_spec.2.1 a).2.2
  have hw_full : ∀ i x, K.Adj (w i) x → x = c i ∨ ∃ a : Fin 2, x = u i a :=
    fun i => (hu_ex i).choose_spec.2.2
  have hw_ne_u : ∀ i j a, w i ≠ u j a := fun i j a h => hu_n1 j a ⟨i, h⟩
  have hu_ne_w : ∀ j a i, u j a ≠ w i := fun j a i h => hw_ne_u i j a h.symm
  -- u is injective
  have hu_inj : ∀ {i a j b}, u i a = u j b → i = j ∧ a = b := by
    intro i a j b heq
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, hu_inj_local i heq⟩
    · exfalso
      have hp : ([w i, u i a, w j] : List W) ≠ [] := by simp
      have hwn : w i ≠ w j := fun h => hij (hw_inj h)
      have hnd : ([w i, u i a, w j] : List W).Nodup := by
        simp [hw_ne_u, hu_ne_w, hwn]
      have hch : ([w i, u i a, w j] : List W).IsChain K.Adj := by
        simp [hu_adj i a, heq ▸ (hu_adj j b).symm]
      obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
        ring_of_path_on_cycle hc_inj hc_adj hij [w i, u i a, w j] hp hnd hch
          (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl
              · exact hw_n0 i
              · exact hu_n0 i a
              · exact hw_n0 j)
          (by simpa using hw_adj i) (by simpa using (hw_adj j).symm)
      have hd_pos : 0 < (j - i).val :=
        Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd_lt : (j - i).val < 5 := (j - i).isLt
      have hcases : (j - i).val = 1 ∨ (j - i).val = 2 ∨ (j - i).val = 3 ∨ (j - i).val = 4 := by omega
      rcases hcases with h | h | h | h
      · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
  -- No edges within L2
  have hu_noedge : ∀ i a j b, ¬ K.Adj (u i a) (u j b) := by
    intro i a j b hadj
    by_cases hij : i = j
    · subst hij
      obtain ⟨l, hl, nd, ch, cl⟩ := ring3 (hu_adj i a) hadj (hu_adj i b).symm
      exact hforb l (by rw [hl]; decide) nd ch cl
    · have hp : ([w i, u i a, u j b, w j] : List W) ≠ [] := by simp
      have hne_u : u i a ≠ u j b := K.ne_of_adj hadj
      have hwn : w i ≠ w j := fun h => hij (hw_inj h)
      have hnd : ([w i, u i a, u j b, w j] : List W).Nodup := by
        simp [hw_ne_u, hu_ne_w, hwn, hne_u]
      have hch : ([w i, u i a, u j b, w j] : List W).IsChain K.Adj := by
        simp [hu_adj i a, hadj, (hu_adj j b).symm]
      obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
        ring_of_path_on_cycle hc_inj hc_adj hij [w i, u i a, u j b, w j] hp hnd hch
          (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl
              · exact hw_n0 i
              · exact hu_n0 i a
              · exact hu_n0 j b
              · exact hw_n0 j)
          (by simpa using hw_adj i) (by simpa using (hw_adj j).symm)
      have hd_pos : 0 < (j - i).val :=
        Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd_lt : (j - i).val < 5 := (j - i).isLt
      have hcases : (j - i).val = 1 ∨ (j - i).val = 2 ∨ (j - i).val = 3 ∨ (j - i).val = 4 := by omega
      rcases hcases with h | h | h | h
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
  -- Layer 3: two neighbors z i a 0, z i a 1 of u i a outside L0 ∪ L1 ∪ L2
  let S2 : Set W := Set.range c ∪ Set.range w ∪ Set.range (fun p : Fin 5 × Fin 2 => u p.1 p.2)
  have hz_ex : ∀ i : Fin 5, ∀ a : Fin 2, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ b : Fin 2, K.Adj (u i a) (f b) ∧ f b ∉ S2) ∧
      (∀ x : W, K.Adj (u i a) x → x = w i ∨ ∃ b : Fin 2, x = f b) := by
    intro i a
    obtain ⟨f, hf_inj, hf_adj, hf_full⟩ :=
      exists_two_other_neighbors (hcubic (u i a)) (hu_adj i a).symm
    refine ⟨f, hf_inj, fun b => ⟨(hf_adj b).1, ?_⟩, hf_full⟩
    rintro ((⟨j, hj⟩ | ⟨j, hj⟩) | ⟨⟨j, a'⟩, hj⟩)
    · have hcj : K.Adj (c j) (u i a) := hj ▸ (hf_adj b).1.symm
      rcases hc_full j (u i a) hcj with h1 | h1 | h1
      · exact hu_n0 i a ⟨j - 1, h1.symm⟩
      · exact hu_n0 i a ⟨j + 1, h1.symm⟩
      · exact hu_n1 i a ⟨j, h1.symm⟩
    · have hwj : K.Adj (w j) (u i a) := hj ▸ (hf_adj b).1.symm
      rcases hw_full j (u i a) hwj with h1 | ⟨a', h1⟩
      · exact hu_n0 i a ⟨j, h1.symm⟩
      · have hij : i = j := (hu_inj h1).1
        exact (hf_adj b).2 (by rw [← hj, hij])
    · dsimp only at hj
      exact hu_noedge i a j a' (hj ▸ (hf_adj b).1)
  let z : Fin 5 → Fin 2 → Fin 2 → W := fun i a => (hz_ex i a).choose
  have hz_inj_local : ∀ i a, Function.Injective (z i a) := fun i a => (hz_ex i a).choose_spec.1
  have hz_adj : ∀ i a b, K.Adj (u i a) (z i a b) := fun i a b => ((hz_ex i a).choose_spec.2.1 b).1
  have hz_nS2 : ∀ i a b, z i a b ∉ S2 := fun i a b => ((hz_ex i a).choose_spec.2.1 b).2
  have hu_full : ∀ i a x, K.Adj (u i a) x → x = w i ∨ ∃ b : Fin 2, x = z i a b :=
    fun i a => (hz_ex i a).choose_spec.2.2
  have hw_ne_z : ∀ i j a b, w i ≠ z j a b := fun i j a b h => hz_nS2 j a b (Or.inl (Or.inr ⟨i, h⟩))
  have hz_ne_w : ∀ j a b i, z j a b ≠ w i := fun j a b i h => hw_ne_z i j a b h.symm
  have hu_ne_z : ∀ i a j a' b, u i a ≠ z j a' b := fun i a j a' b h => hz_nS2 j a' b (Or.inr ⟨(i, a), h⟩)
  have hz_ne_u : ∀ j a' b i a, z j a' b ≠ u i a := fun j a' b i a h => hu_ne_z i a j a' b h.symm
  -- z is injective
  have hz_inj : ∀ {i a b j a' b'}, z i a b = z j a' b' → i = j ∧ a = a' ∧ b = b' := by
    intro i a b j a' b' heq
    by_cases hij : i = j
    · subst hij
      by_cases haa : a = a'
      · subst haa
        exact ⟨rfl, rfl, hz_inj_local i a heq⟩
      · exfalso
        have hu_ne : u i a ≠ u i a' := fun h => haa (hu_inj_local i h)
        obtain ⟨l, hl, nd, ch, cl⟩ :=
          ring4 (hu_adj i a) (hz_adj i a b) (heq ▸ (hz_adj i a' b').symm) (hu_adj i a').symm
            (hw_ne_z i i a b) hu_ne
        exact hforb l (by rw [hl]; decide) nd ch cl
    · exfalso
      have hp : ([w i, u i a, z i a b, u j a', w j] : List W) ≠ [] := by simp
      have hwn : w i ≠ w j := fun h => hij (hw_inj h)
      have hun : u i a ≠ u j a' := fun h => hij (hu_inj h).1
      have hnd : ([w i, u i a, z i a b, u j a', w j] : List W).Nodup := by
        simp [hw_ne_u, hu_ne_w, hw_ne_z, hz_ne_w, hu_ne_z, hz_ne_u, hwn, hun]
      have hch : ([w i, u i a, z i a b, u j a', w j] : List W).IsChain K.Adj := by
        simp [hu_adj i a, hz_adj i a b, heq ▸ (hz_adj j a' b').symm, (hu_adj j a').symm]
      obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
        ring_of_path_on_cycle hc_inj hc_adj hij [w i, u i a, z i a b, u j a', w j] hp hnd hch
          (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact hw_n0 i
              · exact hu_n0 i a
              · exact fun h => hz_nS2 i a b (Or.inl (Or.inl h))
              · exact hu_n0 j a'
              · exact hw_n0 j)
          (by simpa using hw_adj i) (by simpa using (hw_adj j).symm)
      have hd_pos : 0 < (j - i).val :=
        Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd_lt : (j - i).val < 5 := (j - i).isLt
      have hcases : (j - i).val = 1 ∨ (j - i).val = 2 ∨ (j - i).val = 3 ∨ (j - i).val = 4 := by omega
      rcases hcases with h | h | h | h
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
      · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
  -- Key e = 2 lemma: no vertex outside S2 is adjacent to two distinct L3 vertices
  have hno_comm_L3 : ∀ (p1 p2 : Fin 5 × Fin 2 × Fin 2) (v : W),
      p1 ≠ p2 → v ∉ S2 → K.Adj (z p1.1 p1.2.1 p1.2.2) v → K.Adj v (z p2.1 p2.2.1 p2.2.2) → False := by
    rintro ⟨i1, a1, b1⟩ ⟨i2, a2, b2⟩ v hne hv hadj1 hadj2
    have hw_ne_v : ∀ i, w i ≠ v := fun i h => hv (Or.inl (Or.inr ⟨i, h⟩))
    have hv_ne_w : ∀ i, v ≠ w i := fun i h => hw_ne_v i h.symm
    have hu_ne_v : ∀ i a, u i a ≠ v := fun i a h => hv (Or.inr ⟨(i, a), h⟩)
    have hv_ne_u : ∀ i a, v ≠ u i a := fun i a h => hu_ne_v i a h.symm
    by_cases hij : i1 = i2
    · subst hij
      by_cases haa : a1 = a2
      · subst haa
        have hbb : b1 ≠ b2 := fun h => hne (by rw [h])
        have hzne : z i1 a1 b1 ≠ z i1 a1 b2 := fun h => hbb (hz_inj_local i1 a1 h)
        obtain ⟨l, hl, nd, ch, cl⟩ :=
          ring4 (hz_adj i1 a1 b1) hadj1 hadj2 (hz_adj i1 a1 b2).symm (hu_ne_v i1 a1) hzne
        exact hforb l (by rw [hl]; decide) nd ch cl
      · have hzne : z i1 a1 b1 ≠ z i1 a2 b2 := fun h => haa (hz_inj h).2.1
        have hune : u i1 a1 ≠ u i1 a2 := fun h => haa (hu_inj_local i1 h)
        have hnd : ([w i1, u i1 a1, z i1 a1 b1, v, z i1 a2 b2, u i1 a2] : List W).Nodup := by
          simp [hw_ne_u, hw_ne_z, hu_ne_z, hz_ne_u,
            hw_ne_v, hu_ne_v, hv_ne_u,
            K.ne_of_adj hadj1, K.ne_of_adj hadj2, hzne, hune]
        have hch : ([w i1, u i1 a1, z i1 a1 b1, v, z i1 a2 b2, u i1 a2] : List W).IsChain K.Adj := by
          simp [hu_adj i1 a1, hz_adj i1 a1 b1, hadj1, hadj2, (hz_adj i1 a2 b2).symm]
        exact hforb [w i1, u i1 a1, z i1 a1 b1, v, z i1 a2 b2, u i1 a2]
          (by simp) hnd hch (fun _ => by simpa using (hu_adj i1 a2).symm)
    · have hp : ([w i1, u i1 a1, z i1 a1 b1, v, z i2 a2 b2, u i2 a2, w i2] : List W) ≠ [] := by simp
      have hwn : w i1 ≠ w i2 := fun h => hij (hw_inj h)
      have hun : u i1 a1 ≠ u i2 a2 := fun h => hij (hu_inj h).1
      have hzne : z i1 a1 b1 ≠ z i2 a2 b2 := fun h => hij (hz_inj h).1
      have hnd : ([w i1, u i1 a1, z i1 a1 b1, v, z i2 a2 b2, u i2 a2, w i2] : List W).Nodup := by
        simp [hw_ne_u, hu_ne_w, hw_ne_z, hz_ne_w, hu_ne_z, hz_ne_u,
          hw_ne_v, hv_ne_w, hu_ne_v, hv_ne_u,
          K.ne_of_adj hadj1, K.ne_of_adj hadj2, hwn, hun, hzne]
      have hch : ([w i1, u i1 a1, z i1 a1 b1, v, z i2 a2 b2, u i2 a2, w i2] : List W).IsChain K.Adj := by
        simp [hu_adj i1 a1, hz_adj i1 a1 b1, hadj1, hadj2, (hz_adj i2 a2 b2).symm, (hu_adj i2 a2).symm]
      obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
        ring_of_path_on_cycle hc_inj hc_adj hij
          [w i1, u i1 a1, z i1 a1 b1, v, z i2 a2 b2, u i2 a2, w i2] hp hnd hch
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hw_n0 i1
              · exact hu_n0 i1 a1
              · exact fun h => hz_nS2 i1 a1 b1 (Or.inl (Or.inl h))
              · exact fun h => hv (Or.inl (Or.inl h))
              · exact fun h => hz_nS2 i2 a2 b2 (Or.inl (Or.inl h))
              · exact hu_n0 i2 a2
              · exact hw_n0 i2)
          (by simpa using hw_adj i1) (by simpa using (hw_adj i2).symm)
      have hd_pos : 0 < (i2 - i1).val :=
        Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd_lt : (i2 - i1).val < 5 := (i2 - i1).isLt
      have hcases : (i2 - i1).val = 1 ∨ (i2 - i1).val = 2 ∨ (i2 - i1).val = 3 ∨ (i2 - i1).val = 4 := by omega
      rcases hcases with h | h | h | h
      · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
      · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
  -- Layer 4: for each z p, pick a neighbor y p outside S3 = S2 ∪ L3
  let L3 : Set W := Set.range (fun p : Fin 5 × Fin 2 × Fin 2 => z p.1 p.2.1 p.2.2)
  let S3 : Set W := S2 ∪ L3
  have hS2_closed : ∀ v : W, v ∉ S2 → ∀ x : W, K.Adj v x → x ∈ S2 →
      ∃ i a, x = u i a := by
    intro v hv x hvx hx
    rcases hx with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨⟨i, a⟩, rfl⟩)
    · rcases hc_full i v hvx.symm with rfl | rfl | rfl
      · exact (hv (Or.inl (Or.inl ⟨i - 1, rfl⟩))).elim
      · exact (hv (Or.inl (Or.inl ⟨i + 1, rfl⟩))).elim
      · exact (hv (Or.inl (Or.inr ⟨i, rfl⟩))).elim
    · rcases hw_full i v hvx.symm with rfl | ⟨a, rfl⟩
      · exact (hv (Or.inl (Or.inl ⟨i, rfl⟩))).elim
      · exact (hv (Or.inr ⟨(i, a), rfl⟩)).elim
    · exact ⟨i, a, rfl⟩
  have hy_ex : ∀ p : Fin 5 × Fin 2 × Fin 2, ∃ y : W, K.Adj (z p.1 p.2.1 p.2.2) y ∧ y ∉ S3 := by
    intro p
    refine exists_neighbor_outside (hcubic (z p.1 p.2.1 p.2.2)) S3 ?_
    have huniq_L3 : ∀ x1 x2 : W, K.Adj (z p.1 p.2.1 p.2.2) x1 → x1 ∈ L3 →
        K.Adj (z p.1 p.2.1 p.2.2) x2 → x2 ∈ L3 → x1 = x2 := by
      rintro x1 x2 h1 ⟨q1, rfl⟩ h2 ⟨q2, rfl⟩
      by_contra hne
      exact hno_comm_L3 q1 q2 (z p.1 p.2.1 p.2.2) (fun h => hne (by rw [h]))
        (hz_nS2 p.1 p.2.1 p.2.2) h1.symm h2
    have huniq_S2 : ∀ x : W, K.Adj (z p.1 p.2.1 p.2.2) x → x ∈ S2 → x = u p.1 p.2.1 := by
      intro x hx hxS2
      obtain ⟨j, a', rfl⟩ := hS2_closed (z p.1 p.2.1 p.2.2) (hz_nS2 p.1 p.2.1 p.2.2) x hx hxS2
      rcases hu_full j a' (z p.1 p.2.1 p.2.2) hx.symm with h1 | ⟨b', h1⟩
      · exact (hz_nS2 p.1 p.2.1 p.2.2 (Or.inl (Or.inr ⟨j, h1.symm⟩))).elim
      · have hpq := hz_inj h1
        rw [hpq.1, hpq.2.1]
    by_cases hex : ∃ b : W, K.Adj (z p.1 p.2.1 p.2.2) b ∧ b ∈ L3
    · obtain ⟨b, hzb, hbL3⟩ := hex
      refine ⟨u p.1 p.2.1, b, fun x hx hxS3 => ?_⟩
      rcases hxS3 with hxS2 | hxL3
      · exact Or.inl (huniq_S2 x hx hxS2)
      · exact Or.inr (huniq_L3 x b hx hxL3 hzb hbL3)
    · push Not at hex
      refine ⟨u p.1 p.2.1, u p.1 p.2.1, fun x hx hxS3 => ?_⟩
      rcases hxS3 with hxS2 | hxL3
      · exact Or.inl (huniq_S2 x hx hxS2)
      · exact (hex x hx hxL3).elim
  let y : Fin 5 × Fin 2 × Fin 2 → W := fun p => (hy_ex p).choose
  have hy_adj : ∀ p, K.Adj (z p.1 p.2.1 p.2.2) (y p) := fun p => (hy_ex p).choose_spec.1
  have hy_nS3 : ∀ p, y p ∉ S3 := fun p => (hy_ex p).choose_spec.2
  have hy_inj : Function.Injective y := by
    intro p1 p2 heq
    by_contra hne
    exact hno_comm_L3 p1 p2 (y p1) hne (fun h => hy_nS3 p1 (Or.inl h))
      (hy_adj p1) (heq ▸ (hy_adj p2).symm)
  -- Key e = 3 lemma: edge between two vertices outside S3 attached to L3 forces sibling pair
  have hno_e3 : ∀ (p1 p2 : Fin 5 × Fin 2 × Fin 2) (v1 v2 : W),
      v1 ∉ S3 → v2 ∉ S3 →
      K.Adj (z p1.1 p1.2.1 p1.2.2) v1 → K.Adj v1 v2 → K.Adj v2 (z p2.1 p2.2.1 p2.2.2) →
      p2 = (p1.1, p1.2.1, p1.2.2 + 1) := by
    rintro ⟨i1, a1, b1⟩ ⟨i2, a2, b2⟩ v1 v2 hv1 hv2 hadj1 hadj12 hadj2
    have hw_ne_v1 : ∀ i, w i ≠ v1 := fun i h => hv1 (Or.inl (Or.inl (Or.inr ⟨i, h⟩)))
    have hv1_ne_w : ∀ i, v1 ≠ w i := fun i h => hw_ne_v1 i h.symm
    have hu_ne_v1 : ∀ i a, u i a ≠ v1 := fun i a h => hv1 (Or.inl (Or.inr ⟨(i, a), h⟩))
    have hv1_ne_u : ∀ i a, v1 ≠ u i a := fun i a h => hu_ne_v1 i a h.symm
    have hz_ne_v1 : ∀ i a b, z i a b ≠ v1 := fun i a b h => hv1 (Or.inr ⟨(i, a, b), h⟩)
    have hv1_ne_z : ∀ i a b, v1 ≠ z i a b := fun i a b h => hz_ne_v1 i a b h.symm
    have hw_ne_v2 : ∀ i, w i ≠ v2 := fun i h => hv2 (Or.inl (Or.inl (Or.inr ⟨i, h⟩)))
    have hv2_ne_w : ∀ i, v2 ≠ w i := fun i h => hw_ne_v2 i h.symm
    have hu_ne_v2 : ∀ i a, u i a ≠ v2 := fun i a h => hv2 (Or.inl (Or.inr ⟨(i, a), h⟩))
    have hv2_ne_u : ∀ i a, v2 ≠ u i a := fun i a h => hu_ne_v2 i a h.symm
    have hz_ne_v2 : ∀ i a b, z i a b ≠ v2 := fun i a b h => hv2 (Or.inr ⟨(i, a, b), h⟩)
    have hv2_ne_z : ∀ i a b, v2 ≠ z i a b := fun i a b h => hz_ne_v2 i a b h.symm
    by_cases hij : i1 = i2
    · subst hij
      by_cases haa : a1 = a2
      · subst haa
        by_cases hbb : b1 = b2
        · subst hbb
          exfalso
          obtain ⟨l, hl, nd, ch, cl⟩ := ring3 hadj1 hadj12 hadj2
          exact hforb l (by rw [hl]; decide) nd ch cl
        · refine Prod.ext rfl (Prod.ext rfl ?_)
          fin_cases b1 <;> fin_cases b2 <;> first | exact (hbb rfl).elim | rfl
      · exfalso
        have hzne : z i1 a1 b1 ≠ z i1 a2 b2 := fun h => haa (hz_inj h).2.1
        have hune : u i1 a1 ≠ u i1 a2 := fun h => haa (hu_inj_local i1 h)
        have hnd : ([w i1, u i1 a1, z i1 a1 b1, v1, v2, z i1 a2 b2, u i1 a2] : List W).Nodup := by
          simp [hw_ne_u, hw_ne_z, hu_ne_z, hz_ne_u,
            hw_ne_v1, hu_ne_v1, hv1_ne_u, hz_ne_v1, hv1_ne_z,
            hw_ne_v2, hu_ne_v2, hv2_ne_u, hz_ne_v2, hv2_ne_z,
            K.ne_of_adj hadj12, hzne, hune]
        have hch : ([w i1, u i1 a1, z i1 a1 b1, v1, v2, z i1 a2 b2, u i1 a2] : List W).IsChain K.Adj := by
          simp [hu_adj i1 a1, hz_adj i1 a1 b1, hadj1, hadj12, hadj2, (hz_adj i1 a2 b2).symm]
        exact hforb [w i1, u i1 a1, z i1 a1 b1, v1, v2, z i1 a2 b2, u i1 a2]
          (by simp) hnd hch (fun _ => by simpa using (hu_adj i1 a2).symm)
    · exfalso
      have hp : ([w i1, u i1 a1, z i1 a1 b1, v1, v2, z i2 a2 b2, u i2 a2, w i2] : List W) ≠ [] := by simp
      have hwn : w i1 ≠ w i2 := fun h => hij (hw_inj h)
      have hun : u i1 a1 ≠ u i2 a2 := fun h => hij (hu_inj h).1
      have hzne : z i1 a1 b1 ≠ z i2 a2 b2 := fun h => hij (hz_inj h).1
      have hnd : ([w i1, u i1 a1, z i1 a1 b1, v1, v2, z i2 a2 b2, u i2 a2, w i2] : List W).Nodup := by
        simp [hw_ne_u, hu_ne_w, hw_ne_z, hz_ne_w, hu_ne_z, hz_ne_u,
          hw_ne_v1, hv1_ne_w, hu_ne_v1, hv1_ne_u, hz_ne_v1, hv1_ne_z,
          hw_ne_v2, hv2_ne_w, hu_ne_v2, hv2_ne_u, hz_ne_v2, hv2_ne_z,
          K.ne_of_adj hadj12, hwn, hun, hzne]
      have hch : ([w i1, u i1 a1, z i1 a1 b1, v1, v2, z i2 a2 b2, u i2 a2, w i2] : List W).IsChain K.Adj := by
        simp [hu_adj i1 a1, hz_adj i1 a1 b1, hadj1, hadj12, hadj2,
          (hz_adj i2 a2 b2).symm, (hu_adj i2 a2).symm]
      obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
        ring_of_path_on_cycle hc_inj hc_adj hij
          [w i1, u i1 a1, z i1 a1 b1, v1, v2, z i2 a2 b2, u i2 a2, w i2] hp hnd hch
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hw_n0 i1
              · exact hu_n0 i1 a1
              · exact fun h => hz_nS2 i1 a1 b1 (Or.inl (Or.inl h))
              · exact fun h => hv1 (Or.inl (Or.inl (Or.inl h)))
              · exact fun h => hv2 (Or.inl (Or.inl (Or.inl h)))
              · exact fun h => hz_nS2 i2 a2 b2 (Or.inl (Or.inl h))
              · exact hu_n0 i2 a2
              · exact hw_n0 i2)
          (by simpa using hw_adj i1) (by simpa using (hw_adj i2).symm)
      have hd_pos : 0 < (i2 - i1).val :=
        Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd_lt : (i2 - i1).val < 5 := (i2 - i1).isLt
      have hcases : (i2 - i1).val = 1 ∨ (i2 - i1).val = 2 ∨ (i2 - i1).val = 3 ∨ (i2 - i1).val = 4 := by omega
      rcases hcases with h | h | h | h
      · exact hforb l2 (by simp [hl2, h]) nd2 ch2 cl2
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
  -- Layer 5: L4_full and external neighbor x p of y p
  let L4_full : Set W := {v : W | v ∉ S3 ∧ ∃ q : Fin 5 × Fin 2 × Fin 2, K.Adj (z q.1 q.2.1 q.2.2) v}
  let S4 : Set W := S3 ∪ L4_full
  have hy_in_L4 : ∀ p, y p ∈ L4_full := fun p => ⟨hy_nS3 p, p, hy_adj p⟩
  have hx_ex : ∀ p : Fin 5 × Fin 2 × Fin 2, ∃ x : W, K.Adj (y p) x ∧ x ∉ S4 := by
    intro p
    refine exists_neighbor_outside (hcubic (y p)) S4 ?_
    have hy_noS2 : ∀ v : W, K.Adj (y p) v → v ∉ S2 := by
      intro v hv hvS2
      obtain ⟨j, a', rfl⟩ := hS2_closed (y p) (fun h => hy_nS3 p (Or.inl h)) v hv hvS2
      rcases hu_full j a' (y p) hv.symm with h1 | ⟨b', h1⟩
      · exact hy_nS3 p (Or.inl (Or.inl (Or.inr ⟨j, h1.symm⟩)))
      · exact hy_nS3 p (Or.inr ⟨(j, a', b'), h1.symm⟩)
    have hy_uniq_L3 : ∀ v : W, K.Adj (y p) v → v ∈ L3 → v = z p.1 p.2.1 p.2.2 := by
      rintro v hv ⟨q, rfl⟩
      by_contra hne
      exact hno_comm_L3 p q (y p) (fun h => hne (by rw [h]))
        (fun h => hy_nS3 p (Or.inl h)) (hy_adj p) hv
    have hy_uniq_L4 : ∀ v1 v2 : W, K.Adj (y p) v1 → v1 ∈ L4_full →
        K.Adj (y p) v2 → v2 ∈ L4_full → v1 = v2 := by
      rintro v1 v2 h1 ⟨hv1_nS3, q1, hq1⟩ h2 ⟨hv2_nS3, q2, hq2⟩
      by_contra hne
      have hq1_eq : q1 = (p.1, p.2.1, p.2.2 + 1) :=
        hno_e3 p q1 (y p) v1 (hy_nS3 p) hv1_nS3 (hy_adj p) h1 hq1.symm
      have hq2_eq : q2 = (p.1, p.2.1, p.2.2 + 1) :=
        hno_e3 p q2 (y p) v2 (hy_nS3 p) hv2_nS3 (hy_adj p) h2 hq2.symm
      subst hq1_eq; subst hq2_eq
      have hzy : z p.1 p.2.1 (p.2.2 + 1) ≠ y p :=
        fun h => hy_nS3 p (Or.inr ⟨(p.1, p.2.1, p.2.2 + 1), h⟩)
      obtain ⟨l, hl, nd, ch, cl⟩ := ring4 hq1 h1.symm h2 hq2.symm hzy hne
      exact hforb l (by rw [hl]; decide) nd ch cl
    by_cases hex : ∃ b : W, K.Adj (y p) b ∧ b ∈ L4_full
    · obtain ⟨b, hyb, hbL4⟩ := hex
      refine ⟨z p.1 p.2.1 p.2.2, b, fun v hv hvS4 => ?_⟩
      rcases hvS4 with (hvS2 | hvL3) | hvL4
      · exact (hy_noS2 v hv hvS2).elim
      · exact Or.inl (hy_uniq_L3 v hv hvL3)
      · exact Or.inr (hy_uniq_L4 v b hv hvL4 hyb hbL4)
    · push Not at hex
      refine ⟨z p.1 p.2.1 p.2.2, z p.1 p.2.1 p.2.2, fun v hv hvS4 => ?_⟩
      rcases hvS4 with (hvS2 | hvL3) | hvL4
      · exact (hy_noS2 v hv hvS2).elim
      · exact Or.inl (hy_uniq_L3 v hv hvL3)
      · exact (hex v hv hvL4).elim
  let x : Fin 5 × Fin 2 × Fin 2 → W := fun p => (hx_ex p).choose
  have hx_adj : ∀ p, K.Adj (y p) (x p) := fun p => (hx_ex p).choose_spec.1
  have hx_nS4 : ∀ p, x p ∉ S4 := fun p => (hx_ex p).choose_spec.2
  have hw_ne_y : ∀ i p, w i ≠ y p := fun i p h => hy_nS3 p (Or.inl (Or.inl (Or.inr ⟨i, h⟩)))
  have hy_ne_w : ∀ p i, y p ≠ w i := fun p i h => hw_ne_y i p h.symm
  have hu_ne_y : ∀ i a p, u i a ≠ y p := fun i a p h => hy_nS3 p (Or.inl (Or.inr ⟨(i, a), h⟩))
  have hy_ne_u : ∀ p i a, y p ≠ u i a := fun p i a h => hu_ne_y i a p h.symm
  have hz_ne_y : ∀ i a b p, z i a b ≠ y p := fun i a b p h => hy_nS3 p (Or.inr ⟨(i, a, b), h⟩)
  have hy_ne_z : ∀ p i a b, y p ≠ z i a b := fun p i a b h => hz_ne_y i a b p h.symm
  have hw_ne_x : ∀ i p, w i ≠ x p := fun i p h => hx_nS4 p (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, h⟩))))
  have hx_ne_w : ∀ p i, x p ≠ w i := fun p i h => hw_ne_x i p h.symm
  have hu_ne_x : ∀ i a p, u i a ≠ x p := fun i a p h => hx_nS4 p (Or.inl (Or.inl (Or.inr ⟨(i, a), h⟩)))
  have hx_ne_u : ∀ p i a, x p ≠ u i a := fun p i a h => hu_ne_x i a p h.symm
  have hz_ne_x : ∀ i a b p, z i a b ≠ x p := fun i a b p h => hx_nS4 p (Or.inl (Or.inr ⟨(i, a, b), h⟩))
  have hx_ne_z : ∀ p i a b, x p ≠ z i a b := fun p i a b h => hz_ne_x i a b p h.symm
  have hy_ne_x : ∀ p q, y p ≠ x q := fun p q h => hx_nS4 q (Or.inr (h ▸ hy_in_L4 p))
  have hx_ne_y : ∀ q p, x q ≠ y p := fun q p h => hy_ne_x p q h.symm
  -- x is injective (e = 4)
  have hx_inj : Function.Injective x := by
    rintro ⟨i1, a1, b1⟩ ⟨i2, a2, b2⟩ heq
    by_contra hne
    have hyne : y (i1, a1, b1) ≠ y (i2, a2, b2) := fun h => hne (hy_inj h)
    by_cases hij : i1 = i2
    · subst hij
      by_cases haa : a1 = a2
      · subst haa
        have hbb : b1 ≠ b2 := fun h => hne (by rw [h])
        have hzne : z i1 a1 b1 ≠ z i1 a1 b2 := fun h => hbb (hz_inj_local i1 a1 h)
        have hnd : ([u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
            y (i1, a1, b2), z i1 a1 b2] : List W).Nodup := by
          simp [hu_ne_z, hu_ne_y, hz_ne_y, hy_ne_z,
            hu_ne_x, hz_ne_x, hx_ne_z, hy_ne_x, hx_ne_y, hzne, hyne]
        have hch : ([u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
            y (i1, a1, b2), z i1 a1 b2] : List W).IsChain K.Adj := by
          simp [hz_adj i1 a1 b1, hy_adj (i1, a1, b1), hx_adj (i1, a1, b1),
            heq ▸ (hx_adj (i1, a1, b2)).symm, (hy_adj (i1, a1, b2)).symm]
        exact hforb [u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
            y (i1, a1, b2), z i1 a1 b2]
          (by simp) hnd hch (fun _ => by simpa using (hz_adj i1 a1 b2).symm)
      · have hzne : z i1 a1 b1 ≠ z i1 a2 b2 := fun h => haa (hz_inj h).2.1
        have hune : u i1 a1 ≠ u i1 a2 := fun h => haa (hu_inj_local i1 h)
        have hnd : ([w i1, u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
            y (i1, a2, b2), z i1 a2 b2, u i1 a2] : List W).Nodup := by
          simp [hw_ne_u, hw_ne_z, hu_ne_z, hz_ne_u,
            hw_ne_y, hu_ne_y, hy_ne_u, hz_ne_y, hy_ne_z,
            hw_ne_x, hu_ne_x, hx_ne_u, hz_ne_x, hx_ne_z,
            hy_ne_x, hx_ne_y, hune, hzne, hyne]
        have hch : ([w i1, u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
            y (i1, a2, b2), z i1 a2 b2, u i1 a2] : List W).IsChain K.Adj := by
          simp [hu_adj i1 a1, hz_adj i1 a1 b1, hy_adj (i1, a1, b1), hx_adj (i1, a1, b1),
            heq ▸ (hx_adj (i1, a2, b2)).symm, (hy_adj (i1, a2, b2)).symm, (hz_adj i1 a2 b2).symm]
        exact hforb [w i1, u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
            y (i1, a2, b2), z i1 a2 b2, u i1 a2]
          (by simp) hnd hch (fun _ => by simpa using (hu_adj i1 a2).symm)
    · have hp : ([w i1, u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
          y (i2, a2, b2), z i2 a2 b2, u i2 a2, w i2] : List W) ≠ [] := by simp
      have hwn : w i1 ≠ w i2 := fun h => hij (hw_inj h)
      have hun : u i1 a1 ≠ u i2 a2 := fun h => hij (hu_inj h).1
      have hzne : z i1 a1 b1 ≠ z i2 a2 b2 := fun h => hij (hz_inj h).1
      have hnd : ([w i1, u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
          y (i2, a2, b2), z i2 a2 b2, u i2 a2, w i2] : List W).Nodup := by
        simp [hw_ne_u, hu_ne_w, hw_ne_z, hz_ne_w, hu_ne_z, hz_ne_u,
          hw_ne_y, hy_ne_w, hu_ne_y, hy_ne_u, hz_ne_y, hy_ne_z,
          hw_ne_x, hx_ne_w, hu_ne_x, hx_ne_u, hz_ne_x, hx_ne_z,
          hy_ne_x, hx_ne_y, hwn, hun, hzne, hyne]
      have hch : ([w i1, u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
          y (i2, a2, b2), z i2 a2 b2, u i2 a2, w i2] : List W).IsChain K.Adj := by
        simp [hu_adj i1 a1, hz_adj i1 a1 b1, hy_adj (i1, a1, b1), hx_adj (i1, a1, b1),
          heq ▸ (hx_adj (i2, a2, b2)).symm, (hy_adj (i2, a2, b2)).symm,
          (hz_adj i2 a2 b2).symm, (hu_adj i2 a2).symm]
      obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
        ring_of_path_on_cycle hc_inj hc_adj hij
          [w i1, u i1 a1, z i1 a1 b1, y (i1, a1, b1), x (i1, a1, b1),
            y (i2, a2, b2), z i2 a2 b2, u i2 a2, w i2] hp hnd hch
          (by intro v hv; simp at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hw_n0 i1
              · exact hu_n0 i1 a1
              · exact fun h => hz_nS2 i1 a1 b1 (Or.inl (Or.inl h))
              · exact fun h => hy_nS3 (i1, a1, b1) (Or.inl (Or.inl (Or.inl h)))
              · exact fun h => hx_nS4 (i1, a1, b1) (Or.inl (Or.inl (Or.inl (Or.inl h))))
              · exact fun h => hy_nS3 (i2, a2, b2) (Or.inl (Or.inl (Or.inl h)))
              · exact fun h => hz_nS2 i2 a2 b2 (Or.inl (Or.inl h))
              · exact hu_n0 i2 a2
              · exact hw_n0 i2)
          (by simpa using hw_adj i1) (by simpa using (hw_adj i2).symm)
      have hd_pos : 0 < (i2 - i1).val :=
        Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd_lt : (i2 - i1).val < 5 := (i2 - i1).isLt
      have hcases : (i2 - i1).val = 1 ∨ (i2 - i1).val = 2 ∨ (i2 - i1).val = 3 ∨ (i2 - i1).val = 4 := by omega
      rcases hcases with h | h | h | h
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
      · exact hforb l1 (by simp [hl1, h]) nd1 ch1 cl1
  -- Assemble the 80-element injection into W
  let emb : Fin 5 ⊕ Fin 5 ⊕ (Fin 5 × Fin 2) ⊕ (Fin 5 × Fin 2 × Fin 2) ⊕
      (Fin 5 × Fin 2 × Fin 2) ⊕ (Fin 5 × Fin 2 × Fin 2) → W
    | Sum.inl i => c i
    | Sum.inr (Sum.inl i) => w i
    | Sum.inr (Sum.inr (Sum.inl p)) => u p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => z p.1 p.2.1 p.2.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => y p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) => x p
  have hemb_inj : Function.Injective emb := by
    intro s1 s2 heq
    rcases s1 with i1 | i1 | p1 | p1 | p1 | p1 <;>
    rcases s2 with i2 | i2 | p2 | p2 | p2 | p2 <;>
    simp only [emb] at heq
    · exact congrArg Sum.inl (hc_inj heq)
    · exact (hw_n0 i2 ⟨i1, heq⟩).elim
    · exact (hu_n0 p2.1 p2.2 ⟨i1, heq⟩).elim
    · exact (hz_nS2 p2.1 p2.2.1 p2.2.2 (Or.inl (Or.inl ⟨i1, heq⟩))).elim
    · exact (hy_nS3 p2 (Or.inl (Or.inl (Or.inl ⟨i1, heq⟩)))).elim
    · exact (hx_nS4 p2 (Or.inl (Or.inl (Or.inl (Or.inl ⟨i1, heq⟩))))).elim
    · exact (hw_n0 i1 ⟨i2, heq.symm⟩).elim
    · exact congrArg (fun t => Sum.inr (Sum.inl t)) (hw_inj heq)
    · exact (hw_ne_u i1 p2.1 p2.2 heq).elim
    · exact (hw_ne_z i1 p2.1 p2.2.1 p2.2.2 heq).elim
    · exact (hw_ne_y i1 p2 heq).elim
    · exact (hw_ne_x i1 p2 heq).elim
    · exact (hu_n0 p1.1 p1.2 ⟨i2, heq.symm⟩).elim
    · exact (hu_ne_w p1.1 p1.2 i2 heq).elim
    · have h := hu_inj heq
      exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inl t))) (Prod.ext h.1 h.2)
    · exact (hu_ne_z p1.1 p1.2 p2.1 p2.2.1 p2.2.2 heq).elim
    · exact (hu_ne_y p1.1 p1.2 p2 heq).elim
    · exact (hu_ne_x p1.1 p1.2 p2 heq).elim
    · exact (hz_nS2 p1.1 p1.2.1 p1.2.2 (Or.inl (Or.inl ⟨i2, heq.symm⟩))).elim
    · exact (hz_ne_w p1.1 p1.2.1 p1.2.2 i2 heq).elim
    · exact (hz_ne_u p1.1 p1.2.1 p1.2.2 p2.1 p2.2 heq).elim
    · have h := hz_inj heq
      exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
        (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    · exact (hz_ne_y p1.1 p1.2.1 p1.2.2 p2 heq).elim
    · exact (hz_ne_x p1.1 p1.2.1 p1.2.2 p2 heq).elim
    · exact (hy_nS3 p1 (Or.inl (Or.inl (Or.inl ⟨i2, heq.symm⟩)))).elim
    · exact (hy_ne_w p1 i2 heq).elim
    · exact (hy_ne_u p1 p2.1 p2.2 heq).elim
    · exact (hy_ne_z p1 p2.1 p2.2.1 p2.2.2 heq).elim
    · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) (hy_inj heq)
    · exact (hy_ne_x p1 p2 heq).elim
    · exact (hx_nS4 p1 (Or.inl (Or.inl (Or.inl (Or.inl ⟨i2, heq.symm⟩))))).elim
    · exact (hx_ne_w p1 i2 heq).elim
    · exact (hx_ne_u p1 p2.1 p2.2 heq).elim
    · exact (hx_ne_z p1 p2.1 p2.2.1 p2.2.2 heq).elim
    · exact (hx_ne_y p1 p2 heq).elim
    · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))) (hx_inj heq)
  have hle := Fintype.card_le_of_injective emb hemb_inj
  simp at hle
  omega

-- Unified helper for Theorems 2 and 3 (C9 and C10)

private theorem clawfree_K_cm_ge_10m {W : Type*} [Fintype W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    {m : ℕ} [NeZero m] (hm : m = 9 ∨ m = 10)
    (hcubic : ∀ v : W, K.degree v = 3)
    (hforb' : ∀ l : List W, 3 ≤ l.length → l.length ≤ 16 → l.length ≠ 10 →
      (m = 10 ∨ l.length ≠ 9) →
      l.Nodup → l.IsChain K.Adj → (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False)
    (hcm : ∃ c : List W, c.length = m ∧ c.Nodup ∧ c.IsChain K.Adj ∧
      (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h))) :
    10 * m ≤ Fintype.card W := by
  classical
  obtain ⟨cl, hcl_len, hcl_nd, hcl_ch, hcl_cl⟩ := hcm
  obtain ⟨c, hc_inj, hc_adj⟩ := ring_to_fin cl hcl_len hcl_nd hcl_ch hcl_cl
  have hc_adj_prev : ∀ i : Fin m, K.Adj (c i) (c (i - 1)) := by
    intro i
    have h := hc_adj (i - 1)
    have h1 : i - 1 + 1 = i := by abel
    rw [h1] at h
    exact h.symm
  -- No chords on C_m
  have hc_nochord : ∀ i j : Fin m, K.Adj (c i) (c j) → j = i - 1 ∨ j = i + 1 := by
    intro i j hadj
    have hij : i ≠ j := fun h => K.irrefl (h ▸ hadj)
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
      ring_of_chord hc_inj hc_adj hij hadj
    have hd_pos : 0 < (j - i).val :=
      Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
    have h1val : (1 : Fin m).val = 1 := by
      change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
    have hd_ne1 : (j - i).val ≠ 1 := by
      intro h
      have hjeq : j - i = 1 := Fin.ext (by rw [h, h1val])
      exact hnot.2 (by calc j = i + (j - i) := by abel
        _ = i + 1 := by rw [hjeq])
    have hd_nem1 : (j - i).val ≠ m - 1 := by
      intro h
      have hjeq : j - i = -1 := by
        apply Fin.ext
        rw [h, Fin.val_neg', h1val, Nat.mod_eq_of_lt (by omega)]
      exact hnot.1 (by calc j = i + (j - i) := by abel
        _ = i + (-1) := by rw [hjeq]
        _ = i - 1 := by abel)
    have hd_lt : (j - i).val < m := (j - i).isLt
    by_cases hle : (j - i).val ≤ 4
    · exact hforb' l1 (by omega) (by omega) (by omega) (by omega) nd1 ch1 cl1
    · exact hforb' l2 (by omega) (by omega) (by omega) (by omega) nd2 ch2 cl2
  -- Layer 1: unique external neighbor w i of c i
  have hw_ex : ∀ i : Fin m, ∃ w : W, K.Adj (c i) w ∧ w ∉ Set.range c ∧
      ∀ x : W, K.Adj (c i) x → x = c (i - 1) ∨ x = c (i + 1) ∨ x = w := by
    intro i
    have hne : c (i - 1) ≠ c (i + 1) := by
      intro h
      have h1 : i - 1 = i + 1 := hc_inj h
      have h2 : (1 : Fin m) + 1 = 0 := by
        calc (1 : Fin m) + 1 = (i + 1) - (i - 1) := by abel
          _ = (i + 1) - (i + 1) := by rw [h1]
          _ = 0 := sub_self _
      have h3 : ((1 : Fin m) + 1).val = (0 : Fin m).val := congrArg Fin.val h2
      have h4 : ((1 : Fin m) + 1).val = 2 := by
        change (1 % m + 1 % m) % m = 2
        rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 1 + 1 < m)]
      have h5 : (0 : Fin m).val = 0 := rfl
      omega
    obtain ⟨w, hw_adj, hwm, hwp, hwall⟩ :=
      exists_unique_third_neighbor (hcubic (c i)) (hc_adj_prev i) (hc_adj i) hne
    refine ⟨w, hw_adj, ?_, hwall⟩
    rintro ⟨j, rfl⟩
    rcases hc_nochord i j hw_adj with rfl | rfl
    · exact hwm rfl
    · exact hwp rfl
  let w : Fin m → W := fun i => (hw_ex i).choose
  have hw_adj : ∀ i, K.Adj (c i) (w i) := fun i => (hw_ex i).choose_spec.1
  have hw_n0 : ∀ i, w i ∉ Set.range c := fun i => (hw_ex i).choose_spec.2.1
  have hc_full : ∀ i x, K.Adj (c i) x → x = c (i - 1) ∨ x = c (i + 1) ∨ x = w i :=
    fun i => (hw_ex i).choose_spec.2.2
  -- w is injective
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have hp : ([w i] : List W) ≠ [] := by simp
    obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
      ring_of_path_on_cycle hc_inj hc_adj hne [w i] hp (by simp) (by simp)
        (by intro v hv; simp at hv; subst hv; exact hw_n0 i)
        (by simpa using hw_adj i) (by simpa [hij] using (hw_adj j).symm)
    have hd_pos : 0 < (j - i).val :=
      Nat.pos_of_ne_zero (fun h => hne (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd_lt : (j - i).val < m := (j - i).isLt
    simp only [List.length_singleton] at hl1 hl2
    by_cases hle : (j - i).val ≤ 4
    · exact hforb' l1 (by omega) (by omega) (by omega) (by omega) nd1 ch1 cl1
    · exact hforb' l2 (by omega) (by omega) (by omega) (by omega) nd2 ch2 cl2
  -- No edges within L1
  have hw_noedge : ∀ i j : Fin m, ¬ K.Adj (w i) (w j) := by
    intro i j hadj
    have hne : i ≠ j := fun h => K.irrefl (h ▸ hadj)
    have hp : ([w i, w j] : List W) ≠ [] := by simp
    obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
      ring_of_path_on_cycle hc_inj hc_adj hne [w i, w j] hp
        (by simp [K.ne_of_adj hadj]) (by simp [hadj])
        (by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hw_n0 i; exact hw_n0 j)
        (by simpa using hw_adj i) (by simpa using (hw_adj j).symm)
    have hd_pos : 0 < (j - i).val :=
      Nat.pos_of_ne_zero (fun h => hne (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd_lt : (j - i).val < m := (j - i).isLt
    simp only [List.length_cons, List.length_nil] at hl1 hl2
    by_cases hle : (j - i).val ≤ 4
    · exact hforb' l1 (by omega) (by omega) (by omega) (by omega) nd1 ch1 cl1
    · exact hforb' l2 (by omega) (by omega) (by omega) (by omega) nd2 ch2 cl2
  -- Layer 2: two neighbors u i 0, u i 1 of w i outside L0 ∪ L1
  have hu_ex : ∀ i : Fin m, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ a : Fin 2, K.Adj (w i) (f a) ∧ f a ∉ Set.range c ∧ f a ∉ Set.range w) ∧
      (∀ x : W, K.Adj (w i) x → x = c i ∨ ∃ a : Fin 2, x = f a) := by
    intro i
    obtain ⟨f, hf_inj, hf_adj, hf_full⟩ :=
      exists_two_other_neighbors (hcubic (w i)) (hw_adj i).symm
    refine ⟨f, hf_inj, fun a => ⟨(hf_adj a).1, ?_, ?_⟩, hf_full⟩
    · rintro ⟨j, hj⟩
      have hcj : K.Adj (c j) (w i) := hj ▸ (hf_adj a).1.symm
      rcases hc_full j (w i) hcj with h1 | h1 | h1
      · exact hw_n0 i ⟨j - 1, h1.symm⟩
      · exact hw_n0 i ⟨j + 1, h1.symm⟩
      · have hij : i = j := hw_inj h1
        exact (hf_adj a).2 (by rw [← hj, hij])
    · rintro ⟨j, hj⟩
      exact hw_noedge i j (hj ▸ (hf_adj a).1)
  let u : Fin m → Fin 2 → W := fun i => (hu_ex i).choose
  have hu_inj_local : ∀ i, Function.Injective (u i) := fun i => (hu_ex i).choose_spec.1
  have hu_adj : ∀ i a, K.Adj (w i) (u i a) := fun i a => ((hu_ex i).choose_spec.2.1 a).1
  have hu_n0 : ∀ i a, u i a ∉ Set.range c := fun i a => ((hu_ex i).choose_spec.2.1 a).2.1
  have hu_n1 : ∀ i a, u i a ∉ Set.range w := fun i a => ((hu_ex i).choose_spec.2.1 a).2.2
  have hw_full : ∀ i x, K.Adj (w i) x → x = c i ∨ ∃ a : Fin 2, x = u i a :=
    fun i => (hu_ex i).choose_spec.2.2
  have hw_ne_u : ∀ i j a, w i ≠ u j a := fun i j a h => hu_n1 j a ⟨i, h⟩
  have hu_ne_w : ∀ j a i, u j a ≠ w i := fun j a i h => hw_ne_u i j a h.symm
  -- u is injective
  have hu_inj : ∀ {i a j b}, u i a = u j b → i = j ∧ a = b := by
    intro i a j b heq
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, hu_inj_local i heq⟩
    · exfalso
      have hp : ([w i, u i a, w j] : List W) ≠ [] := by simp
      have hwn : w i ≠ w j := fun h => hij (hw_inj h)
      have hnd : ([w i, u i a, w j] : List W).Nodup := by
        simp [hw_ne_u, hu_ne_w, hwn]
      have hch : ([w i, u i a, w j] : List W).IsChain K.Adj := by
        simp [hu_adj i a, heq ▸ (hu_adj j b).symm]
      obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
        ring_of_path_on_cycle hc_inj hc_adj hij [w i, u i a, w j] hp hnd hch
          (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl
              · exact hw_n0 i
              · exact hu_n0 i a
              · exact hw_n0 j)
          (by simpa using hw_adj i) (by simpa using (hw_adj j).symm)
      have hd_pos : 0 < (j - i).val :=
        Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd_lt : (j - i).val < m := (j - i).isLt
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      by_cases hle : (j - i).val ≤ 4
      · exact hforb' l1 (by omega) (by omega) (by omega) (by omega) nd1 ch1 cl1
      · exact hforb' l2 (by omega) (by omega) (by omega) (by omega) nd2 ch2 cl2
  -- Key e = 2 lemma: no vertex outside S1 = L0 ∪ L1 is adjacent to two distinct L2 vertices
  let S1 : Set W := Set.range c ∪ Set.range w
  have hno_comm_L2 : ∀ (p1 p2 : Fin m × Fin 2) (v : W),
      p1 ≠ p2 → v ∉ S1 → K.Adj (u p1.1 p1.2) v → K.Adj v (u p2.1 p2.2) → False := by
    rintro ⟨i1, a1⟩ ⟨i2, a2⟩ v hne hv hadj1 hadj2
    have hw_ne_v : ∀ i, w i ≠ v := fun i h => hv (Or.inr ⟨i, h⟩)
    have hv_ne_w : ∀ i, v ≠ w i := fun i h => hw_ne_v i h.symm
    by_cases hij : i1 = i2
    · subst hij
      have haa : a1 ≠ a2 := fun h => hne (by rw [h])
      have hune : u i1 a1 ≠ u i1 a2 := fun h => haa (hu_inj_local i1 h)
      obtain ⟨l, hl, nd, ch, cl⟩ :=
        ring4 (hu_adj i1 a1) hadj1 hadj2 (hu_adj i1 a2).symm (hw_ne_v i1) hune
      exact hforb' l (by omega) (by omega) (by omega) (by omega) nd ch cl
    · have hp : ([w i1, u i1 a1, v, u i2 a2, w i2] : List W) ≠ [] := by simp
      have hwn : w i1 ≠ w i2 := fun h => hij (hw_inj h)
      have hune : u i1 a1 ≠ u i2 a2 := fun h => hij (hu_inj h).1
      have hnd : ([w i1, u i1 a1, v, u i2 a2, w i2] : List W).Nodup := by
        simp [hw_ne_u, hu_ne_w, hw_ne_v, hv_ne_w,
          K.ne_of_adj hadj1, K.ne_of_adj hadj2, hwn, hune]
      have hch : ([w i1, u i1 a1, v, u i2 a2, w i2] : List W).IsChain K.Adj := by
        simp [hu_adj i1 a1, hadj1, hadj2, (hu_adj i2 a2).symm]
      obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
        ring_of_path_on_cycle hc_inj hc_adj hij [w i1, u i1 a1, v, u i2 a2, w i2] hp hnd hch
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact hw_n0 i1
              · exact hu_n0 i1 a1
              · exact fun h => hv (Or.inl h)
              · exact hu_n0 i2 a2
              · exact hw_n0 i2)
          (by simpa using hw_adj i1) (by simpa using (hw_adj i2).symm)
      have hd_pos : 0 < (i2 - i1).val :=
        Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd_lt : (i2 - i1).val < m := (i2 - i1).isLt
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      by_cases h1 : (i2 - i1).val ≤ 2 ∨ 5 ≤ (i2 - i1).val
      · exact hforb' l1 (by omega) (by omega) (by omega) (by omega) nd1 ch1 cl1
      · exact hforb' l2 (by omega) (by omega) (by omega) (by omega) nd2 ch2 cl2
  -- Layer 3: for each u p, pick a neighbor y p outside S2 = S1 ∪ L2
  let L2 : Set W := Set.range (fun p : Fin m × Fin 2 => u p.1 p.2)
  let S2 : Set W := S1 ∪ L2
  have hS1_closed : ∀ v : W, v ∉ S1 → ∀ x : W, K.Adj v x → x ∈ S1 →
      ∃ i, x = w i := by
    intro v hv x hvx hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases hc_full i v hvx.symm with rfl | rfl | rfl
      · exact (hv (Or.inl ⟨i - 1, rfl⟩)).elim
      · exact (hv (Or.inl ⟨i + 1, rfl⟩)).elim
      · exact (hv (Or.inr ⟨i, rfl⟩)).elim
    · exact ⟨i, rfl⟩
  have hu_nS1 : ∀ p : Fin m × Fin 2, u p.1 p.2 ∉ S1 := by
    intro p; rintro (h | h); exact hu_n0 p.1 p.2 h; exact hu_n1 p.1 p.2 h
  have hy_ex : ∀ p : Fin m × Fin 2, ∃ y : W, K.Adj (u p.1 p.2) y ∧ y ∉ S2 := by
    intro p
    refine exists_neighbor_outside (hcubic (u p.1 p.2)) S2 ?_
    have huniq_L2 : ∀ x1 x2 : W, K.Adj (u p.1 p.2) x1 → x1 ∈ L2 →
        K.Adj (u p.1 p.2) x2 → x2 ∈ L2 → x1 = x2 := by
      rintro x1 x2 h1 ⟨q1, rfl⟩ h2 ⟨q2, rfl⟩
      by_contra hne
      exact hno_comm_L2 q1 q2 (u p.1 p.2) (fun h => hne (by rw [h])) (hu_nS1 p) h1.symm h2
    have huniq_S1 : ∀ x : W, K.Adj (u p.1 p.2) x → x ∈ S1 → x = w p.1 := by
      intro x hx hxS1
      obtain ⟨j, rfl⟩ := hS1_closed (u p.1 p.2) (hu_nS1 p) x hx hxS1
      rcases hw_full j (u p.1 p.2) hx.symm with h1 | ⟨a', h1⟩
      · exact (hu_n0 p.1 p.2 ⟨j, h1.symm⟩).elim
      · rw [(hu_inj h1).1]
    by_cases hex : ∃ b : W, K.Adj (u p.1 p.2) b ∧ b ∈ L2
    · obtain ⟨b, hub, hbL2⟩ := hex
      refine ⟨w p.1, b, fun x hx hxS2 => ?_⟩
      rcases hxS2 with hxS1 | hxL2
      · exact Or.inl (huniq_S1 x hx hxS1)
      · exact Or.inr (huniq_L2 x b hx hxL2 hub hbL2)
    · push Not at hex
      refine ⟨w p.1, w p.1, fun x hx hxS2 => ?_⟩
      rcases hxS2 with hxS1 | hxL2
      · exact Or.inl (huniq_S1 x hx hxS1)
      · exact (hex x hx hxL2).elim
  let y : Fin m × Fin 2 → W := fun p => (hy_ex p).choose
  have hy_adj : ∀ p, K.Adj (u p.1 p.2) (y p) := fun p => (hy_ex p).choose_spec.1
  have hy_nS2 : ∀ p, y p ∉ S2 := fun p => (hy_ex p).choose_spec.2
  have hy_inj : Function.Injective y := by
    intro p1 p2 heq
    by_contra hne
    exact hno_comm_L2 p1 p2 (y p1) hne (fun h => hy_nS2 p1 (Or.inl h))
      (hy_adj p1) (heq ▸ (hy_adj p2).symm)
  -- Key e = 3 lemma: no edge between two vertices outside S2 both adjacent to L2
  have hno_e3 : ∀ (p1 p2 : Fin m × Fin 2) (v1 v2 : W),
      v1 ∉ S2 → v2 ∉ S2 →
      K.Adj (u p1.1 p1.2) v1 → K.Adj v1 v2 → K.Adj v2 (u p2.1 p2.2) → False := by
    rintro ⟨i1, a1⟩ ⟨i2, a2⟩ v1 v2 hv1 hv2 hadj1 hadj12 hadj2
    have hw_ne_v1 : ∀ i, w i ≠ v1 := fun i h => hv1 (Or.inl (Or.inr ⟨i, h⟩))
    have hv1_ne_w : ∀ i, v1 ≠ w i := fun i h => hw_ne_v1 i h.symm
    have hu_ne_v1 : ∀ i a, u i a ≠ v1 := fun i a h => hv1 (Or.inr ⟨(i, a), h⟩)
    have hv1_ne_u : ∀ i a, v1 ≠ u i a := fun i a h => hu_ne_v1 i a h.symm
    have hw_ne_v2 : ∀ i, w i ≠ v2 := fun i h => hv2 (Or.inl (Or.inr ⟨i, h⟩))
    have hv2_ne_w : ∀ i, v2 ≠ w i := fun i h => hw_ne_v2 i h.symm
    have hu_ne_v2 : ∀ i a, u i a ≠ v2 := fun i a h => hv2 (Or.inr ⟨(i, a), h⟩)
    have hv2_ne_u : ∀ i a, v2 ≠ u i a := fun i a h => hu_ne_v2 i a h.symm
    by_cases hij : i1 = i2
    · subst hij
      by_cases haa : a1 = a2
      · subst haa
        obtain ⟨l, hl, nd, ch, cl⟩ := ring3 hadj1 hadj12 hadj2
        exact hforb' l (by omega) (by omega) (by omega) (by omega) nd ch cl
      · have hune : u i1 a1 ≠ u i1 a2 := fun h => haa (hu_inj_local i1 h)
        have hnd : ([w i1, u i1 a1, v1, v2, u i1 a2] : List W).Nodup := by
          simp [hw_ne_u, hw_ne_v1, hu_ne_v1, hv1_ne_u,
            hw_ne_v2, hu_ne_v2, hv2_ne_u, K.ne_of_adj hadj12, hune]
        have hch : ([w i1, u i1 a1, v1, v2, u i1 a2] : List W).IsChain K.Adj := by
          simp [hu_adj i1 a1, hadj1, hadj12, hadj2]
        exact hforb' [w i1, u i1 a1, v1, v2, u i1 a2] (by simp) (by simp)
          (by simp) (by right; simp) hnd hch (fun _ => by simpa using (hu_adj i1 a2).symm)
    · have hp : ([w i1, u i1 a1, v1, v2, u i2 a2, w i2] : List W) ≠ [] := by simp
      have hwn : w i1 ≠ w i2 := fun h => hij (hw_inj h)
      have hune : u i1 a1 ≠ u i2 a2 := fun h => hij (hu_inj h).1
      have hnd : ([w i1, u i1 a1, v1, v2, u i2 a2, w i2] : List W).Nodup := by
        simp [hw_ne_u, hu_ne_w, hw_ne_v1, hv1_ne_w, hu_ne_v1, hv1_ne_u,
          hw_ne_v2, hv2_ne_w, hu_ne_v2, hv2_ne_u, K.ne_of_adj hadj12, hwn, hune]
      have hch : ([w i1, u i1 a1, v1, v2, u i2 a2, w i2] : List W).IsChain K.Adj := by
        simp [hu_adj i1 a1, hadj1, hadj12, hadj2, (hu_adj i2 a2).symm]
      obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
        ring_of_path_on_cycle hc_inj hc_adj hij [w i1, u i1 a1, v1, v2, u i2 a2, w i2] hp hnd hch
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hw_n0 i1
              · exact hu_n0 i1 a1
              · exact fun h => hv1 (Or.inl (Or.inl h))
              · exact fun h => hv2 (Or.inl (Or.inl h))
              · exact hu_n0 i2 a2
              · exact hw_n0 i2)
          (by simpa using hw_adj i1) (by simpa using (hw_adj i2).symm)
      have hd_pos : 0 < (i2 - i1).val :=
        Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd_lt : (i2 - i1).val < m := (i2 - i1).isLt
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      by_cases h1 : (i2 - i1).val = 1 ∨ 4 ≤ (i2 - i1).val
      · exact hforb' l1 (by omega) (by omega) (by omega) (by omega) nd1 ch1 cl1
      · exact hforb' l2 (by omega) (by omega) (by omega) (by omega) nd2 ch2 cl2
  -- Layer 4: each y p has TWO neighbors x p 0, x p 1 outside S2 ∪ L3_full
  let L3_full : Set W := {v : W | v ∉ S2 ∧ ∃ q : Fin m × Fin 2, K.Adj (u q.1 q.2) v}
  let S3 : Set W := S2 ∪ L3_full
  have hy_in_L3 : ∀ p, y p ∈ L3_full := fun p => ⟨hy_nS2 p, p, hy_adj p⟩
  have hx_ex : ∀ p : Fin m × Fin 2, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ b : Fin 2, K.Adj (y p) (f b) ∧ f b ∉ S3) := by
    intro p
    obtain ⟨f, hf_inj, hf_adj, _⟩ := exists_two_other_neighbors (hcubic (y p)) (hy_adj p).symm
    refine ⟨f, hf_inj, fun b => ⟨(hf_adj b).1, ?_⟩⟩
    rintro ((hS1 | ⟨q, hq⟩) | ⟨hvnS2, q, hq⟩)
    · obtain ⟨j, hj⟩ := hS1_closed (y p) (fun h => hy_nS2 p (Or.inl h)) (f b) (hf_adj b).1 hS1
      have hwj : K.Adj (w j) (y p) := hj ▸ (hf_adj b).1.symm
      rcases hw_full j (y p) hwj with h1 | ⟨a', h1⟩
      · exact hy_nS2 p (Or.inl (Or.inl ⟨j, h1.symm⟩))
      · exact hy_nS2 p (Or.inr ⟨(j, a'), h1.symm⟩)
    · dsimp only at hq
      by_cases hpq : p = q
      · exact (hf_adj b).2 (by rw [← hq, hpq])
      · exact hno_comm_L2 p q (y p) hpq (fun h => hy_nS2 p (Or.inl h))
          (hy_adj p) (hq ▸ (hf_adj b).1)
    · exact hno_e3 p q (y p) (f b) (hy_nS2 p) hvnS2 (hy_adj p) (hf_adj b).1 hq.symm
  let x : Fin m × Fin 2 → Fin 2 → W := fun p => (hx_ex p).choose
  have hx_inj_local : ∀ p, Function.Injective (x p) := fun p => (hx_ex p).choose_spec.1
  have hx_adj : ∀ p b, K.Adj (y p) (x p b) := fun p b => ((hx_ex p).choose_spec.2 b).1
  have hx_nS3 : ∀ p b, x p b ∉ S3 := fun p b => ((hx_ex p).choose_spec.2 b).2
  have hw_ne_y : ∀ i p, w i ≠ y p := fun i p h => hy_nS2 p (Or.inl (Or.inr ⟨i, h⟩))
  have hy_ne_w : ∀ p i, y p ≠ w i := fun p i h => hw_ne_y i p h.symm
  have hu_ne_y : ∀ i a p, u i a ≠ y p := fun i a p h => hy_nS2 p (Or.inr ⟨(i, a), h⟩)
  have hy_ne_u : ∀ p i a, y p ≠ u i a := fun p i a h => hu_ne_y i a p h.symm
  have hw_ne_x : ∀ i p b, w i ≠ x p b := fun i p b h => hx_nS3 p b (Or.inl (Or.inl (Or.inr ⟨i, h⟩)))
  have hx_ne_w : ∀ p b i, x p b ≠ w i := fun p b i h => hw_ne_x i p b h.symm
  have hu_ne_x : ∀ i a p b, u i a ≠ x p b := fun i a p b h => hx_nS3 p b (Or.inl (Or.inr ⟨(i, a), h⟩))
  have hx_ne_u : ∀ p b i a, x p b ≠ u i a := fun p b i a h => hu_ne_x i a p b h.symm
  have hy_ne_x : ∀ p q b, y p ≠ x q b := fun p q b h => hx_nS3 q b (Or.inr (h ▸ hy_in_L3 p))
  have hx_ne_y : ∀ q b p, x q b ≠ y p := fun q b p h => hy_ne_x p q b h.symm
  -- x is injective (e = 4)
  have hx_inj : ∀ {p1 b1 p2 b2}, x p1 b1 = x p2 b2 → p1 = p2 ∧ b1 = b2 := by
    rintro ⟨i1, a1⟩ b1 ⟨i2, a2⟩ b2 heq
    by_cases hp : (i1, a1) = (i2, a2)
    · cases hp
      exact ⟨rfl, hx_inj_local (i1, a1) heq⟩
    · exfalso
      have hyne : y (i1, a1) ≠ y (i2, a2) := fun h => hp (hy_inj h)
      by_cases hij : i1 = i2
      · subst hij
        have haa : a1 ≠ a2 := fun h => hp (by rw [h])
        have hune : u i1 a1 ≠ u i1 a2 := fun h => haa (hu_inj_local i1 h)
        have hnd : ([w i1, u i1 a1, y (i1, a1), x (i1, a1) b1, y (i1, a2), u i1 a2] : List W).Nodup := by
          simp [hw_ne_u, hw_ne_y, hu_ne_y, hy_ne_u,
            hw_ne_x, hu_ne_x, hx_ne_u, hy_ne_x, hx_ne_y, hune, hyne]
        have hch : ([w i1, u i1 a1, y (i1, a1), x (i1, a1) b1, y (i1, a2), u i1 a2] : List W).IsChain K.Adj := by
          simp [hu_adj i1 a1, hy_adj (i1, a1), hx_adj (i1, a1) b1,
            heq ▸ (hx_adj (i1, a2) b2).symm, (hy_adj (i1, a2)).symm]
        exact hforb' [w i1, u i1 a1, y (i1, a1), x (i1, a1) b1, y (i1, a2), u i1 a2]
          (by simp) (by simp) (by simp) (by right; simp) hnd hch
          (fun _ => by simpa using (hu_adj i1 a2).symm)
      · have hlist_ne : ([w i1, u i1 a1, y (i1, a1), x (i1, a1) b1, y (i2, a2), u i2 a2, w i2] : List W) ≠ [] := by simp
        have hwn : w i1 ≠ w i2 := fun h => hij (hw_inj h)
        have hune : u i1 a1 ≠ u i2 a2 := fun h => hij (hu_inj h).1
        have hnd : ([w i1, u i1 a1, y (i1, a1), x (i1, a1) b1, y (i2, a2), u i2 a2, w i2] : List W).Nodup := by
          simp [hw_ne_u, hu_ne_w, hw_ne_y, hy_ne_w, hu_ne_y, hy_ne_u,
            hw_ne_x, hx_ne_w, hu_ne_x, hx_ne_u, hy_ne_x, hx_ne_y, hwn, hune, hyne]
        have hch : ([w i1, u i1 a1, y (i1, a1), x (i1, a1) b1, y (i2, a2), u i2 a2, w i2] : List W).IsChain K.Adj := by
          simp [hu_adj i1 a1, hy_adj (i1, a1), hx_adj (i1, a1) b1,
            heq ▸ (hx_adj (i2, a2) b2).symm, (hy_adj (i2, a2)).symm, (hu_adj i2 a2).symm]
        obtain ⟨⟨l1, hl1, nd1, ch1, cl1⟩, ⟨l2, hl2, nd2, ch2, cl2⟩⟩ :=
          ring_of_path_on_cycle hc_inj hc_adj hij
            [w i1, u i1 a1, y (i1, a1), x (i1, a1) b1, y (i2, a2), u i2 a2, w i2] hlist_ne hnd hch
            (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hw_n0 i1
                · exact hu_n0 i1 a1
                · exact fun h => hy_nS2 (i1, a1) (Or.inl (Or.inl h))
                · exact fun h => hx_nS3 (i1, a1) b1 (Or.inl (Or.inl (Or.inl h)))
                · exact fun h => hy_nS2 (i2, a2) (Or.inl (Or.inl h))
                · exact hu_n0 i2 a2
                · exact hw_n0 i2)
            (by simpa using hw_adj i1) (by simpa using (hw_adj i2).symm)
        have hd_pos : 0 < (i2 - i1).val :=
          Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
        have hd_lt : (i2 - i1).val < m := (i2 - i1).isLt
        simp only [List.length_cons, List.length_nil] at hl1 hl2
        by_cases h1 : (i2 - i1).val ≥ 3 ∧ (i2 - i1).val ≤ 8
        · exact hforb' l1 (by omega) (by omega) (by omega) (by omega) nd1 ch1 cl1
        · by_cases h2 : (i2 - i1).val = 1 ∧ m = 10
          · exact hforb' l1 (by omega) (by omega) (by omega) (by omega) nd1 ch1 cl1
          · exact hforb' l2 (by omega) (by omega) (by omega) (by omega) nd2 ch2 cl2
  -- Assemble the 10 * m injection into W
  let emb : Fin m ⊕ Fin m ⊕ (Fin m × Fin 2) ⊕ (Fin m × Fin 2) ⊕ ((Fin m × Fin 2) × Fin 2) → W
    | Sum.inl i => c i
    | Sum.inr (Sum.inl i) => w i
    | Sum.inr (Sum.inr (Sum.inl p)) => u p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => y p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => x q.1 q.2
  have hemb_inj : Function.Injective emb := by
    intro s1 s2 heq
    rcases s1 with i1 | i1 | p1 | p1 | q1 <;>
    rcases s2 with i2 | i2 | p2 | p2 | q2 <;>
    simp only [emb] at heq
    · exact congrArg Sum.inl (hc_inj heq)
    · exact (hw_n0 i2 ⟨i1, heq⟩).elim
    · exact (hu_n0 p2.1 p2.2 ⟨i1, heq⟩).elim
    · exact (hy_nS2 p2 (Or.inl (Or.inl ⟨i1, heq⟩))).elim
    · exact (hx_nS3 q2.1 q2.2 (Or.inl (Or.inl (Or.inl ⟨i1, heq⟩)))).elim
    · exact (hw_n0 i1 ⟨i2, heq.symm⟩).elim
    · exact congrArg (fun t => Sum.inr (Sum.inl t)) (hw_inj heq)
    · exact (hw_ne_u i1 p2.1 p2.2 heq).elim
    · exact (hw_ne_y i1 p2 heq).elim
    · exact (hw_ne_x i1 q2.1 q2.2 heq).elim
    · exact (hu_n0 p1.1 p1.2 ⟨i2, heq.symm⟩).elim
    · exact (hu_ne_w p1.1 p1.2 i2 heq).elim
    · have h := hu_inj heq
      exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inl t))) (Prod.ext h.1 h.2)
    · exact (hu_ne_y p1.1 p1.2 p2 heq).elim
    · exact (hu_ne_x p1.1 p1.2 q2.1 q2.2 heq).elim
    · exact (hy_nS2 p1 (Or.inl (Or.inl ⟨i2, heq.symm⟩))).elim
    · exact (hy_ne_w p1 i2 heq).elim
    · exact (hy_ne_u p1 p2.1 p2.2 heq).elim
    · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) (hy_inj heq)
    · exact (hy_ne_x p1 q2.1 q2.2 heq).elim
    · exact (hx_nS3 q1.1 q1.2 (Or.inl (Or.inl (Or.inl ⟨i2, heq.symm⟩)))).elim
    · exact (hx_ne_w q1.1 q1.2 i2 heq).elim
    · exact (hx_ne_u q1.1 q1.2 p2.1 p2.2 heq).elim
    · exact (hx_ne_y q1.1 q1.2 p2 heq).elim
    · have h := hx_inj heq
      exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))) (Prod.ext h.1 h.2)
  have hle := Fintype.card_le_of_injective emb hemb_inj
  simp at hle
  omega

-- Theorem 2: C9 (without C5) implies at least 90 vertices

theorem clawfree_K_c9_ge_90 {W : Type*} [Fintype W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hcubic : ∀ v : W, K.degree v = 3)
    (hforb : ∀ l : List W, l.length ∈ ([3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16] : List ℕ) →
      l.Nodup → l.IsChain K.Adj → (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False)
    (hno5 : ¬ ∃ c : List W, c.length = 5 ∧ c.Nodup ∧ c.IsChain K.Adj ∧
      (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h)))
    (hc9 : ∃ c : List W, c.length = 9 ∧ c.Nodup ∧ c.IsChain K.Adj ∧
      (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h))) :
    90 ≤ Fintype.card W := by
  have hforb' : ∀ l : List W, 3 ≤ l.length → l.length ≤ 16 → l.length ≠ 10 →
      (9 = 10 ∨ l.length ≠ 9) →
      l.Nodup → l.IsChain K.Adj → (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False := by
    intro l hlo hhi hne10 hne9 hnd hch hcl
    by_cases h5 : l.length = 5
    · exact hno5 ⟨l, h5, hnd, hch, hcl⟩
    · have hmem : l.length ∈ ([3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      exact hforb l hmem hnd hch hcl
  exact clawfree_K_cm_ge_10m K (Or.inl rfl) hcubic hforb' hc9

-- Theorem 3: C10 (without C5, C9) implies at least 100 vertices

theorem clawfree_K_c10_ge_100 {W : Type*} [Fintype W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hcubic : ∀ v : W, K.degree v = 3)
    (hforb : ∀ l : List W, l.length ∈ ([3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16] : List ℕ) →
      l.Nodup → l.IsChain K.Adj → (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False)
    (hno5 : ¬ ∃ c : List W, c.length = 5 ∧ c.Nodup ∧ c.IsChain K.Adj ∧
      (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h)))
    (hno9 : ¬ ∃ c : List W, c.length = 9 ∧ c.Nodup ∧ c.IsChain K.Adj ∧
      (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h)))
    (hc10 : ∃ c : List W, c.length = 10 ∧ c.Nodup ∧ c.IsChain K.Adj ∧
      (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h))) :
    100 ≤ Fintype.card W := by
  have hforb' : ∀ l : List W, 3 ≤ l.length → l.length ≤ 16 → l.length ≠ 10 →
      (10 = 10 ∨ l.length ≠ 9) →
      l.Nodup → l.IsChain K.Adj → (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False := by
    intro l hlo hhi hne10 _ hnd hch hcl
    by_cases h5 : l.length = 5
    · exact hno5 ⟨l, h5, hnd, hch, hcl⟩
    · by_cases h9 : l.length = 9
      · exact hno9 ⟨l, h9, hnd, hch, hcl⟩
      · have hmem : l.length ∈ ([3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
        exact hforb l hmem hnd hch hcl
  exact clawfree_K_cm_ge_10m K (Or.inr rfl) hcubic hforb' hc10

-- Theorem 4: Moore depth-8 lower bound (girth >= 17 implies >= 766 vertices)

private theorem no_backtrack_nodup {V : Type*} {G : SimpleGraph V}
    (noShort : ∀ l : List V, 3 ≤ l.length → l.length ≤ 16 → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False) :
    ∀ (l : List V), l.length ≤ 9 → l.IsChain G.Adj →
      (∀ (a b c : V) (pre suf : List V), l = pre ++ a :: b :: c :: suf → a ≠ c) →
      l.Nodup
  | [] => fun _ _ _ => List.nodup_nil
  | x :: xs => fun hlen hch hnb => by
      have hxs_ch : xs.IsChain G.Adj := List.IsChain.tail hch
      have hxs_nb : ∀ (a b c : V) (pre suf : List V), xs = pre ++ a :: b :: c :: suf → a ≠ c :=
        fun a b c pre suf heq => hnb a b c (x :: pre) suf (by simp [heq])
      have hxs_nd : xs.Nodup := no_backtrack_nodup noShort xs (by simp at hlen; omega) hxs_ch hxs_nb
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
          have hcyc_len2 : cyc.length ≤ 16 := by simp [cyc] at *; omega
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

private theorem first_hit {V : Type*} [DecidableEq V] :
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

private theorem two_paths_contradiction {V : Type*} {G : SimpleGraph V}
    (noShort : ∀ l : List V, 3 ≤ l.length → l.length ≤ 16 → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False) :
    ∀ (n : ℕ) (p q : List V), p.length + q.length ≤ n →
      (hp : p ≠ []) → (hq : q ≠ []) →
      p.length ≤ 9 → q.length ≤ 9 →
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
                exact two_paths_contradiction noShort n (x :: pss) (x :: qss)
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
                have hseg1_sub : seg1 <+: a :: x :: pss := by
                  refine ⟨w :: suf1, ?_⟩
                  simp [seg1, hp_eq]
                have hseg2_sub : seg2 <+: y :: qss := by
                  refine ⟨suf2, ?_⟩
                  simp [seg2, hq_eq]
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
                have hseg1_len : seg1.length ≤ 8 := by
                  have h1 : (a :: (pre1 ++ w :: suf1)).length = (a :: x :: pss).length :=
                    congrArg List.length (congrArg (a :: ·) hp_eq.symm)
                  simp [seg1] at h1 hpl ⊢; omega
                have hseg2_len : seg2.length ≤ 8 := by
                  have h2 : (pre2 ++ w :: suf2).length = (y :: qss).length := by rw [← hq_eq]
                  simp [seg2] at h2 hql ⊢; omega
                have hcyc_len_hi : cyc.length ≤ 16 := by simp [cyc]; omega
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
                have hlink : G.Adj (seg1.getLast (by simp [seg1])) (seg2.reverse.head (by simp [seg2])) := by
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
                    rw [List.getLast_append_of_ne_nil _ (by simp [seg2])]
                    rw [List.getLast_reverse]
                    have : seg2.head (by simp [seg2]) = y := by
                      cases pre2 with
                      | nil => simp only [List.nil_append] at hq_eq; simp [seg2, (List.cons.inj hq_eq).1]
                      | cons z zs => simp only [List.cons_append] at hq_eq; simp [seg2, (List.cons.inj hq_eq).1]
                    exact this
                  rw [hcy_hd, hcy_lt]
                  exact (List.isChain_cons_cons.mp hqch).1.symm
                exact noShort cyc hcyc_len_lo hcyc_len_hi hcyc_nd hcyc_ch hcyc_close

private theorem exists_nbPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 : V) (cub : ∀ v, G.degree v = 3) :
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
      obtain ⟨Sprev, hspec, hcard⟩ := exists_nbPaths G v0 cub (n + 1)
      let step : List V → Finset (List V) := fun l =>
        match l with
        | u :: prev :: rest => ((G.neighborFinset u).erase prev).image (fun x => x :: u :: prev :: rest)
        | _ => ∅
      have hdisj : (Sprev : Set (List V)).PairwiseDisjoint step := by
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
      refine ⟨Sprev.biUnion step, fun l hl => ?_, ?_⟩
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
        have heach : ∀ base ∈ Sprev, (step base).card = 2 := by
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

theorem clawfree_K_girth17_ge_766 {W : Type*} [Fintype W] [Nonempty W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hcubic : ∀ v : W, K.degree v = 3)
    (hgirth : ∀ l : List W, 3 ≤ l.length → l.length ≤ 16 → l.Nodup → l.IsChain K.Adj →
      (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False) :
    766 ≤ Fintype.card W := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty W›
  let P : ℕ → Finset (List W) := fun d => (exists_nbPaths K v0 hcubic d).choose
  have hP_spec : ∀ d, (∀ l ∈ P d,
      l.length = d + 1 ∧ l.IsChain K.Adj ∧
      (∀ h : l ≠ [], l.getLast h = v0) ∧
      (∀ (a b c : W) (pre suf : List W), l = pre ++ a :: b :: c :: suf → a ≠ c)) :=
    fun d => (exists_nbPaths K v0 hcubic d).choose_spec.1
  have hP_card : ∀ d, (P d).card = if d = 0 then 1 else 3 * 2 ^ (d - 1) :=
    fun d => (exists_nbPaths K v0 hcubic d).choose_spec.2
  let S := (Finset.range 9).biUnion P
  have hdisj : ((Finset.range 9) : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hneij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    have h1 := (hP_spec i l hl1).1
    have h2 := (hP_spec j l hl2).1
    omega
  have hScard : S.card = 766 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ d ∈ Finset.range 9, (P d).card =
        ∑ d ∈ Finset.range 9, (if d = 0 then 1 else 3 * 2 ^ (d - 1)) :=
      sum_congr rfl fun d _ => hP_card d
    rw [hsum]
    decide
  have hinj : Set.InjOn (fun l : List W => l.headD v0) (S : Set (List W)) := by
    intro p hp q hq heq
    by_contra hne_pq
    obtain ⟨dp, hdp, hp'⟩ := mem_biUnion.mp hp
    obtain ⟨dq, hdq, hq'⟩ := mem_biUnion.mp hq
    obtain ⟨plen, pch, plast, pnb⟩ := hP_spec dp p hp'
    obtain ⟨qlen, qch, qlast, qnb⟩ := hP_spec dq q hq'
    have hdp9 : dp < 9 := mem_range.mp hdp
    have hdq9 : dq < 9 := mem_range.mp hdq
    have hp_ne : p ≠ [] := List.length_pos_iff.mp (by omega)
    have hq_ne : q ≠ [] := List.length_pos_iff.mp (by omega)
    have hpnd : p.Nodup := no_backtrack_nodup hgirth p (by omega) pch pnb
    have hqnd : q.Nodup := no_backtrack_nodup hgirth q (by omega) qch qnb
    have hpr_ch : p.reverse.IsChain K.Adj := List.isChain_reverse.mpr (pch.imp fun _ _ h => h.symm)
    have hqr_ch : q.reverse.IsChain K.Adj := List.isChain_reverse.mpr (qch.imp fun _ _ h => h.symm)
    have hpr_hd : p.reverse.head (by simp [hp_ne]) = v0 := by
      rw [List.head_reverse]; exact plast hp_ne
    have hqr_hd : q.reverse.head (by simp [hq_ne]) = v0 := by
      rw [List.head_reverse]; exact qlast hq_ne
    have hpr_lt : p.reverse.getLast (by simp [hp_ne]) = p.headD v0 := by
      rw [List.getLast_reverse]
      cases p with | nil => exact (hp_ne rfl).elim | cons a as => rfl
    have hqr_lt : q.reverse.getLast (by simp [hq_ne]) = q.headD v0 := by
      rw [List.getLast_reverse]
      cases q with | nil => exact (hq_ne rfl).elim | cons a as => rfl
    exact two_paths_contradiction hgirth 18 p.reverse q.reverse
      (by simp [plen, qlen]; omega) (by simp [hp_ne]) (by simp [hq_ne])
      (by simp [plen]; omega) (by simp [qlen]; omega)
      (List.nodup_reverse.mpr hpnd) (List.nodup_reverse.mpr hqnd)
      hpr_ch hqr_ch (hpr_hd.trans hqr_hd.symm) (hpr_lt.trans (heq.trans hqr_lt.symm))
      (fun h => hne_pq (List.reverse_injective h))
  have hle := Finset.card_le_univ (S.image (fun l => l.headD v0))
  rw [Finset.card_image_of_injOn hinj, hScard] at hle
  exact hle

-- Theorem 5: Combined bound (>= 80 vertices)

theorem clawfree_K_ge_80 {W : Type*} [Fintype W] [Nonempty W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hcubic : ∀ v : W, K.degree v = 3)
    (hforb : ∀ l : List W, l.length ∈ ([3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16] : List ℕ) →
      l.Nodup → l.IsChain K.Adj → (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False) :
    80 ≤ Fintype.card W := by
  by_cases hc5 : ∃ c : List W, c.length = 5 ∧ c.Nodup ∧ c.IsChain K.Adj ∧
      (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h))
  · exact clawfree_K_c5_ge_80 K hcubic hforb hc5
  · by_cases hc9 : ∃ c : List W, c.length = 9 ∧ c.Nodup ∧ c.IsChain K.Adj ∧
        (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h))
    · have h90 := clawfree_K_c9_ge_90 K hcubic hforb hc5 hc9
      omega
    · by_cases hc10 : ∃ c : List W, c.length = 10 ∧ c.Nodup ∧ c.IsChain K.Adj ∧
          (∀ h : c ≠ [], K.Adj (c.getLast h) (c.head h))
      · have h100 := clawfree_K_c10_ge_100 K hcubic hforb hc5 hc9 hc10
        omega
      · have hgirth : ∀ l : List W, 3 ≤ l.length → l.length ≤ 16 → l.Nodup → l.IsChain K.Adj →
            (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False := by
          intro l hlo hhi hnd hch hcl
          by_cases h5 : l.length = 5
          · exact hc5 ⟨l, h5, hnd, hch, hcl⟩
          · by_cases h9 : l.length = 9
            · exact hc9 ⟨l, h9, hnd, hch, hcl⟩
            · by_cases h10 : l.length = 10
              · exact hc10 ⟨l, h10, hnd, hch, hcl⟩
              · have hmem : l.length ∈ ([3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16] : List ℕ) := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  omega
                exact hforb l hmem hnd hch hcl
        have h766 := clawfree_K_girth17_ge_766 K hcubic hgirth
        omega

end W3ClawFree

namespace W2DiamTwo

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
      not_or, and_true, or_false]
    repeat' apply And.intro
    all_goals grind
  · simp

private theorem cycle8 {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : [v1, v2, v3, v4, v5, v6, v7, v0].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3
    (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma common_unique (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y p q : V} (hxy : x ≠ y)
    (hxp : G.Adj x p) (hyp : G.Adj y p) (hxq : G.Adj x q) (hyq : G.Adj y q) : p = q := by
  by_contra hpq
  exact no4 (cycle4 hxp.ne hxy hxq.ne hyp.ne.symm hpq hyq.ne hxp hyp.symm hyq hxq.symm)

private lemma exists_common_of_diam2 (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) : ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  obtain ⟨p, hp⟩ := diam2 u v
  cases p with
  | nil => exact (huv rfl).elim
  | cons h1 p1 =>
    cases p1 with
    | nil => exact (hnadj h1).elim
    | cons h2 p2 =>
      cases p2 with
      | nil => exact ⟨_, h1, h2.symm⟩
      | cons _ _ =>
        simp only [Walk.length_cons] at hp
        omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The second-neighbourhood branch of `y ∈ N(x)` away from `{x} ∪ N(x)`. -/
private def branch (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (G.neighborFinset y).filter fun u => u ≠ x ∧ ¬ G.Adj x u

private lemma mem_branch {x y u : V} :
    u ∈ branch G x y ↔ G.Adj y u ∧ u ≠ x ∧ ¬ G.Adj x u := by
  simp [branch, G.mem_neighborFinset]

private lemma branch_disjoint (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y1 y2 u : V} (h1 : G.Adj x y1) (h2 : G.Adj x y2) (hne : y1 ≠ y2)
    (hu1 : u ∈ branch G x y1) (hu2 : u ∈ branch G x y2) : False := by
  rw [mem_branch] at hu1 hu2
  exact hne (common_unique no4 hu1.2.1.symm h1 hu1.1.symm h2 hu2.1.symm)

private lemma branch_ne (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y1 y2 u1 u2 : V} (h1 : G.Adj x y1) (h2 : G.Adj x y2) (hne : y1 ≠ y2)
    (hu1 : u1 ∈ branch G x y1) (hu2 : u2 ∈ branch G x y2) : u1 ≠ u2 :=
  fun eq => branch_disjoint no4 h1 h2 hne hu1 (eq ▸ hu2)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma nbr_in_N_unique (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y z1 z2 : V} (hxy : G.Adj x y) (hz1 : G.Adj x z1) (hy1 : G.Adj y z1)
    (hz2 : G.Adj x z2) (hy2 : G.Adj y z2) : z1 = z2 :=
  common_unique no4 hxy.ne hz1 hy1 hz2 hy2

private lemma card_branch_of_no_tri {x y : V} (hxy : G.Adj x y)
    (hno : ∀ z, G.Adj x z → ¬ G.Adj y z) :
    (branch G x y).card = G.degree y - 1 := by
  have heq : branch G x y = (G.neighborFinset y).erase x := by
    ext u
    simp only [mem_branch, mem_erase, G.mem_neighborFinset]
    constructor
    · rintro ⟨hyu, hux, _⟩; exact ⟨hux, hyu⟩
    · rintro ⟨hux, hyu⟩; exact ⟨hyu, hux, fun hxu => hno u hxu hyu⟩
  rw [heq, card_erase_of_mem ((G.mem_neighborFinset _ _).2 hxy.symm), card_neighborFinset_eq_degree]

private lemma card_branch_of_tri (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y y' : V} (hxy : G.Adj x y) (hxy' : G.Adj x y') (hyy' : G.Adj y y') :
    (branch G x y).card = G.degree y - 2 := by
  have heq : branch G x y = ((G.neighborFinset y).erase x).erase y' := by
    ext u
    simp only [mem_branch, mem_erase, G.mem_neighborFinset]
    constructor
    · rintro ⟨hyu, hux, hnxu⟩
      exact ⟨fun eq => hnxu (eq ▸ hxy'), hux, hyu⟩
    · rintro ⟨huy', hux, hyu⟩
      exact ⟨hyu, hux, fun hxu => huy' (nbr_in_N_unique no4 hxy hxu hyu hxy' hyy')⟩
  have hmem1 : x ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).2 hxy.symm
  have hmem2 : y' ∈ (G.neighborFinset y).erase x :=
    mem_erase.mpr ⟨hxy'.ne.symm, (G.mem_neighborFinset _ _).2 hyy'⟩
  rw [heq, card_erase_of_mem hmem2, card_erase_of_mem hmem1, card_neighborFinset_eq_degree]
  omega

private lemma card_branch_ge (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y : V} (hxy : G.Adj x y) :
    G.degree y - 2 ≤ (branch G x y).card := by
  by_cases htri : ∃ y', G.Adj x y' ∧ G.Adj y y'
  · obtain ⟨y', hxy', hyy'⟩ := htri
    rw [card_branch_of_tri no4 hxy hxy' hyy']
  · push Not at htri
    rw [card_branch_of_no_tri hxy htri]
    omega

private lemma matching_exists_unique (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {x y1 y2 u : V} (h1 : G.Adj x y1) (h2 : G.Adj x y2) (hne : y1 ≠ y2) (hnadj : ¬ G.Adj y1 y2)
    (hu : u ∈ branch G x y1) :
    ∃! v : V, v ∈ branch G x y2 ∧ G.Adj u v := by
  have hu' := mem_branch.mp hu
  have huy2 : u ≠ y2 := fun eq => hu'.2.2 (eq ▸ h2)
  have hnuy2 : ¬ G.Adj u y2 := fun e =>
    branch_disjoint no4 h1 h2 hne hu (mem_branch.mpr ⟨e.symm, hu'.2.1, hu'.2.2⟩)
  obtain ⟨v, huv, hy2v⟩ := exists_common_of_diam2 diam2 huy2 hnuy2
  have hv_mem : v ∈ branch G x y2 := by
    rw [mem_branch]
    refine ⟨hy2v, fun eq => hu'.2.2 (eq ▸ huv).symm, ?_⟩
    intro hxv
    by_cases hvy1 : v = y1
    · exact hnadj (hvy1 ▸ hy2v.symm)
    · exact hvy1 (common_unique no4 hu'.2.1.symm hxv huv h1 hu'.1.symm)
  refine ⟨v, ⟨hv_mem, huv⟩, ?_⟩
  rintro w ⟨hw_mem, huw⟩
  exact common_unique no4 huy2 huw (mem_branch.mp hw_mem).1 huv hy2v

private lemma card_branch_eq (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {x y1 y2 : V} (h1 : G.Adj x y1) (h2 : G.Adj x y2) (hne : y1 ≠ y2) (hnadj : ¬ G.Adj y1 y2) :
    (branch G x y1).card = (branch G x y2).card := by
  have hle : ∀ {p q : V}, G.Adj x p → G.Adj x q → p ≠ q → ¬ G.Adj p q →
      (branch G x p).card ≤ (branch G x q).card := by
    intro p q hp hq hpq hnpq
    classical
    let f : V → V := fun u =>
      if h : u ∈ branch G x p then
        (matching_exists_unique no4 diam2 hp hq hpq hnpq h).choose
      else u
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      have hu' : u ∈ branch G x p := hu
      simp only [f, dif_pos hu', mem_coe]
      exact (matching_exists_unique no4 diam2 hp hq hpq hnpq hu').choose_spec.1.1
    · intro u1 hu1 u2 hu2 heq
      have h1' : u1 ∈ branch G x p := hu1
      have h2' : u2 ∈ branch G x p := hu2
      have s1 := (matching_exists_unique no4 diam2 hp hq hpq hnpq h1').choose_spec.1
      have s2 := (matching_exists_unique no4 diam2 hp hq hpq hnpq h2').choose_spec.1
      simp only [f, dif_pos h1', dif_pos h2'] at heq
      have hrev := matching_exists_unique no4 diam2 hq hp hpq.symm (fun e => hnpq e.symm) s1.1
      have e1 : u1 = hrev.choose := hrev.choose_spec.2 u1 ⟨h1', s1.2.symm⟩
      have e2 : u2 = hrev.choose := hrev.choose_spec.2 u2 ⟨h2', (heq ▸ s2.2).symm⟩
      exact e1.trans e2.symm
  exact le_antisymm (hle h1 h2 hne hnadj) (hle h2 h1 hne.symm (fun e => hnadj e.symm))

private lemma c8_of_three_indep (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {x a b c : V} (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hnab : ¬ G.Adj a b) (hnbc : ¬ G.Adj b c) (hnac : ¬ G.Adj a c)
    (hdeg : ∀ y, G.Adj x y → 3 ≤ G.degree y) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  have hge1 : 1 ≤ (branch G x a).card := by
    have := card_branch_ge no4 ha; have := hdeg a ha; omega
  have hge2 : 2 ≤ (branch G x a).card := by
    by_contra hlt
    have h1 : (branch G x a).card = 1 := by omega
    have htri : ∃ a', G.Adj x a' ∧ G.Adj a a' := by
      by_contra hno
      push Not at hno
      have := card_branch_of_no_tri ha hno
      have := hdeg a ha
      omega
    obtain ⟨a', ha', haa'⟩ := htri
    have haa'_ne : a ≠ a' := haa'.ne
    have ha'b : a' ≠ b := fun eq => hnab (eq ▸ haa')
    have ha'c : a' ≠ c := fun eq => hnac (eq ▸ haa')
    have hna'b : ¬ G.Adj a' b := fun e => hab (nbr_in_N_unique no4 ha' ha haa'.symm hb e)
    have hna'c : ¬ G.Adj a' c := fun e => hac (nbr_in_N_unique no4 ha' ha haa'.symm hc e)
    have cb : (branch G x b).card = 1 :=
      (card_branch_eq no4 diam2 ha hb hab hnab).symm.trans h1
    have cc : (branch G x c).card = 1 :=
      (card_branch_eq no4 diam2 ha hc hac hnac).symm.trans h1
    have ca' : (branch G x a').card = 1 :=
      (card_branch_eq no4 diam2 ha' hb ha'b hna'b).trans cb
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    obtain ⟨p', hp'⟩ := Finset.card_eq_one.mp ca'
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp cb
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp cc
    have mp : p ∈ branch G x a := by rw [hp]; simp
    have mp' : p' ∈ branch G x a' := by rw [hp']; simp
    have mq : q ∈ branch G x b := by rw [hq]; simp
    have mr : r ∈ branch G x c := by rw [hr]; simp
    have adj_of_one : ∀ {y1 y2 u v : V}, G.Adj x y1 → G.Adj x y2 → y1 ≠ y2 → ¬ G.Adj y1 y2 →
        u ∈ branch G x y1 → branch G x y2 = {v} → G.Adj u v := by
      intro y1 y2 u v hy1 hy2 hy12 hny12 hu hsing
      obtain ⟨w, ⟨hwm, huw⟩, _⟩ := matching_exists_unique no4 diam2 hy1 hy2 hy12 hny12 hu
      have hwv : w = v := by simpa [hsing] using hwm
      exact hwv ▸ huw
    have pq : G.Adj p q := adj_of_one ha hb hab hnab mp hq
    have qp' : G.Adj q p' := adj_of_one hb ha' ha'b.symm (fun e => hna'b e.symm) mq hp'
    have p'r : G.Adj p' r := adj_of_one ha' hc ha'c hna'c mp' hr
    have rp : G.Adj r p := adj_of_one hc ha hac.symm (fun e => hnac e.symm) mr hp
    have d_pq := branch_ne no4 ha hb hab mp mq
    have d_pp' := branch_ne no4 ha ha' haa'_ne mp mp'
    have d_pr := branch_ne no4 ha hc hac mp mr
    have d_qp' := branch_ne no4 hb ha' ha'b.symm mq mp'
    have d_qr := branch_ne no4 hb hc hbc mq mr
    have d_p'r := branch_ne no4 ha' hc ha'c mp' mr
    exact (no4 (cycle4 d_pq d_pp' d_pr d_qp' d_qr d_p'r pq qp' p'r rp)).elim
  obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (branch G x a).card)
  obtain ⟨b1, ⟨hb1, ha1b1⟩, ub1⟩ := matching_exists_unique no4 diam2 ha hb hab hnab ha1
  obtain ⟨b2, ⟨hb2, ha2b2⟩, ub2⟩ := matching_exists_unique no4 diam2 ha hb hab hnab ha2
  have hb12 : b1 ≠ b2 := by
    intro eq
    subst eq
    have hrev := matching_exists_unique no4 diam2 hb ha hab.symm (fun e => hnab e.symm) hb1
    exact ha12 ((hrev.choose_spec.2 a1 ⟨ha1, ha1b1.symm⟩).trans (hrev.choose_spec.2 a2 ⟨ha2, ha2b2.symm⟩).symm)
  obtain ⟨c1, ⟨hc1, hb1c1⟩, _⟩ := matching_exists_unique no4 diam2 hb hc hbc hnbc hb1
  obtain ⟨c2, ⟨hc2, ha2c2⟩, _⟩ := matching_exists_unique no4 diam2 ha hc hac hnac ha2
  have sep_x : ∀ {y u : V}, u ∈ branch G x y → u ≠ x := fun h => (mem_branch.mp h).2.1
  have sep_N : ∀ {y z u : V}, G.Adj x z → u ∈ branch G x y → u ≠ z :=
    fun hz hu eq => (mem_branch.mp hu).2.2 (eq ▸ hz)
  by_cases hc12 : c1 ≠ c2
  · have hnd : [a, a2, c2, c, c1, b1, b, x].Nodup := by
      have := ha.ne; have := hb.ne; have := hc.ne
      have := sep_x ha2; have := sep_x hc2; have := sep_x hc1; have := sep_x hb1
      have := sep_N ha ha2; have := sep_N hb ha2; have := sep_N hc ha2
      have := sep_N ha hc2; have := sep_N hb hc2; have := sep_N hc hc2
      have := sep_N ha hc1; have := sep_N hb hc1; have := sep_N hc hc1
      have := sep_N ha hb1; have := sep_N hb hb1; have := sep_N hc hb1
      have := branch_ne no4 ha hc hac ha2 hc2
      have := branch_ne no4 ha hc hac ha2 hc1
      have := branch_ne no4 ha hb hab ha2 hb1
      have := branch_ne no4 hc hb hbc.symm hc2 hb1
      have := branch_ne no4 hc hb hbc.symm hc1 hb1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, and_true, or_false]
      repeat' apply And.intro
      all_goals grind
    exact cycle8 hnd ha (mem_branch.mp ha2).1 ha2c2 (mem_branch.mp hc2).1.symm
      (mem_branch.mp hc1).1 hb1c1.symm (mem_branch.mp hb1).1.symm hb.symm
  · push Not at hc12
    obtain ⟨c', ⟨hc', ha1c'⟩, _⟩ := matching_exists_unique no4 diam2 ha hc hac hnac ha1
    obtain ⟨c'', ⟨hc'', hb2c''⟩, _⟩ := matching_exists_unique no4 diam2 hb hc hbc hnbc hb2
    have hc'1 : c' ≠ c1 := by
      intro eq
      have hrev := matching_exists_unique no4 diam2 hc ha hac.symm (fun e => hnac e.symm) hc1
      exact ha12 ((hrev.choose_spec.2 a1 ⟨ha1, (eq ▸ ha1c').symm⟩).trans
        (hrev.choose_spec.2 a2 ⟨ha2, (hc12 ▸ ha2c2).symm⟩).symm)
    have hc''1 : c'' ≠ c1 := by
      intro eq
      have hrev := matching_exists_unique no4 diam2 hc hb hbc.symm (fun e => hnbc e.symm) hc1
      exact hb12 ((hrev.choose_spec.2 b1 ⟨hb1, hb1c1.symm⟩).trans
        (hrev.choose_spec.2 b2 ⟨hb2, (eq ▸ hb2c'').symm⟩).symm)
    by_cases hcc : c' ≠ c''
    · have hnd : [a, a1, c', c, c'', b2, b, x].Nodup := by
        have := ha.ne; have := hb.ne; have := hc.ne
        have := sep_x ha1; have := sep_x hc'; have := sep_x hc''; have := sep_x hb2
        have := sep_N ha ha1; have := sep_N hb ha1; have := sep_N hc ha1
        have := sep_N ha hc'; have := sep_N hb hc'; have := sep_N hc hc'
        have := sep_N ha hc''; have := sep_N hb hc''; have := sep_N hc hc''
        have := sep_N ha hb2; have := sep_N hb hb2; have := sep_N hc hb2
        have := branch_ne no4 ha hc hac ha1 hc'
        have := branch_ne no4 ha hc hac ha1 hc''
        have := branch_ne no4 ha hb hab ha1 hb2
        have := branch_ne no4 hc hb hbc.symm hc' hb2
        have := branch_ne no4 hc hb hbc.symm hc'' hb2
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, and_true, or_false]
        repeat' apply And.intro
        all_goals grind
      exact cycle8 hnd ha (mem_branch.mp ha1).1 ha1c' (mem_branch.mp hc').1.symm
        (mem_branch.mp hc'').1 hb2c''.symm (mem_branch.mp hb2).1.symm hb.symm
    · push Not at hcc
      have hb2c' : G.Adj b2 c' := hcc ▸ hb2c''
      have hnd : [a1, b1, c1, c, c', b2, a2, a].Nodup := by
        have := sep_N ha ha1; have := sep_N hc ha1
        have := sep_N ha hb1; have := sep_N hc hb1
        have := sep_N ha hc1; have := sep_N hc hc1
        have := sep_N ha hc'; have := sep_N hc hc'
        have := sep_N ha hb2; have := sep_N hc hb2
        have := sep_N ha ha2; have := sep_N hc ha2
        have := branch_ne no4 ha hb hab ha1 hb1
        have := branch_ne no4 ha hc hac ha1 hc1
        have := branch_ne no4 ha hc hac ha1 hc'
        have := branch_ne no4 ha hb hab ha1 hb2
        have := branch_ne no4 hb hc hbc hb1 hc1
        have := branch_ne no4 hb hc hbc hb1 hc'
        have := branch_ne no4 ha hb hab ha2 hb1
        have := branch_ne no4 ha hc hac ha2 hc1
        have := branch_ne no4 ha hc hac ha2 hc'
        have := branch_ne no4 ha hb hab ha2 hb2
        have := branch_ne no4 hb hc hbc hb2 hc1
        have := branch_ne no4 hb hc hbc hb2 hc'
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, and_true, or_false]
        repeat' apply And.intro
        all_goals grind
      exact cycle8 hnd (mem_branch.mp ha1).1 ha1b1 hb1c1 (mem_branch.mp hc1).1.symm
        (mem_branch.mp hc').1 hb2c'.symm ha2b2.symm (mem_branch.mp ha2).1.symm

private lemma exists_three_indep_of_deg_ge_five
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x : V} (hd : 5 ≤ G.degree x) :
    ∃ a b c : V, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c := by
  let N := G.neighborFinset x
  have cN : 5 ≤ N.card := by rw [card_neighborFinset_eq_degree]; exact hd
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  have hxa := (G.mem_neighborFinset _ _).1 ha
  let S1 := N.filter fun y => y ≠ a ∧ ¬ G.Adj a y
  have hdrop1 : (N \ S1).card ≤ 2 := by
    have hsub : N \ S1 ⊆ insert a ((G.neighborFinset a) ∩ N) := by
      intro y hy
      obtain ⟨hyN, hynS⟩ := mem_sdiff.mp hy
      simp only [S1, mem_filter, hyN, true_and, not_and, Classical.not_not] at hynS
      by_cases hya : y = a
      · rw [hya]; exact mem_insert_self a _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).2 (hynS hya), hyN⟩)
    have hle1 : ((G.neighborFinset a) ∩ N).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z1 hz1 z2 hz2
      exact nbr_in_N_unique no4 hxa ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).1)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).2)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).1)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  have cS1 : 3 ≤ S1.card := by
    have := card_sdiff_add_card_eq_card (show S1 ⊆ N from filter_subset _ _)
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
  obtain ⟨hbN, hba, hnab⟩ := mem_filter.mp hb
  have hxb := (G.mem_neighborFinset _ _).1 hbN
  let S2 := S1.filter fun y => y ≠ b ∧ ¬ G.Adj b y
  have hdrop2 : (S1 \ S2).card ≤ 2 := by
    have hsub : S1 \ S2 ⊆ insert b ((G.neighborFinset b) ∩ N) := by
      intro y hy
      obtain ⟨hyS1, hynS2⟩ := mem_sdiff.mp hy
      simp only [S2, mem_filter, hyS1, true_and, not_and, Classical.not_not] at hynS2
      by_cases hyb : y = b
      · rw [hyb]; exact mem_insert_self b _
      · exact mem_insert_of_mem (mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).2 (hynS2 hyb), (mem_filter.mp hyS1).1⟩)
    have hle1 : ((G.neighborFinset b) ∩ N).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z1 hz1 z2 hz2
      exact nbr_in_N_unique no4 hxb ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).1)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).2)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).1)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  have cS2 : 1 ≤ S2.card := by
    have := card_sdiff_add_card_eq_card (show S2 ⊆ S1 from filter_subset _ _)
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
  obtain ⟨hcS1, hcb, hnbc⟩ := mem_filter.mp hc
  obtain ⟨hcN, hca, hnac⟩ := mem_filter.mp hcS1
  exact ⟨a, b, c, hxa, hxb, (G.mem_neighborFinset _ _).1 hcN, hba.symm, hcb.symm, hca.symm,
    hnab, hnbc, hnac⟩

private lemma c8_of_deg4_two_tri (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {x a a' b b' : V} (ha : G.Adj x a) (ha' : G.Adj x a') (hb : G.Adj x b) (hb' : G.Adj x b')
    (haa' : G.Adj a a') (hbb' : G.Adj b b')
    (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b')
    (hmin : ∀ y ∈ ({a, a', b, b'} : Finset V), 3 ≤ G.degree y)
    (hmax : ∀ y ∈ ({a, a', b, b'} : Finset V), G.degree y ≤ 4) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  have hnab : ¬ G.Adj a b := fun e => hab'.symm (by
    have := nbr_in_N_unique no4 ha ha' haa' hb e
    exact (ha'b this).elim)
  have hnab' : ¬ G.Adj a b' := fun e => ha'b' (nbr_in_N_unique no4 ha ha' haa' hb' e)
  have hna'b : ¬ G.Adj a' b := fun e => hab (nbr_in_N_unique no4 ha' ha haa'.symm hb e)
  have hna'b' : ¬ G.Adj a' b' := fun e => hab' (nbr_in_N_unique no4 ha' ha haa'.symm hb' e)
  have ca : (branch G x a).card = G.degree a - 2 := card_branch_of_tri no4 ha ha' haa'
  have ca' : (branch G x a').card = (branch G x b).card := card_branch_eq no4 diam2 ha' hb ha'b hna'b
  have cb : (branch G x b).card = (branch G x a).card := card_branch_eq no4 diam2 hb ha hab.symm (fun e => hnab e.symm)
  have cb' : (branch G x b').card = (branch G x a).card := card_branch_eq no4 diam2 hb' ha hab'.symm (fun e => hnab' e.symm)
  have hda3 := hmin a (by simp)
  have hda4 := hmax a (by simp)
  by_cases hm1 : (branch G x a).card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hm1
    obtain ⟨p', hp'⟩ := Finset.card_eq_one.mp (ca'.trans (cb.trans hm1))
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (cb.trans hm1)
    obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp (cb'.trans hm1)
    have mp : p ∈ branch G x a := by rw [hp]; simp
    have mp' : p' ∈ branch G x a' := by rw [hp']; simp
    have mq : q ∈ branch G x b := by rw [hq]; simp
    have mq' : q' ∈ branch G x b' := by rw [hq']; simp
    have adj_of_one : ∀ {y1 y2 u v : V}, G.Adj x y1 → G.Adj x y2 → y1 ≠ y2 → ¬ G.Adj y1 y2 →
        u ∈ branch G x y1 → branch G x y2 = {v} → G.Adj u v := by
      intro y1 y2 u v hy1 hy2 hy12 hny12 hu hsing
      obtain ⟨w, ⟨hwm, huw⟩, _⟩ := matching_exists_unique no4 diam2 hy1 hy2 hy12 hny12 hu
      have hwv : w = v := by simpa [hsing] using hwm
      exact hwv ▸ huw
    have pq := adj_of_one ha hb hab hnab mp hq
    have qp' := adj_of_one hb ha' ha'b.symm (fun e => hna'b e.symm) mq hp'
    have p'q' := adj_of_one ha' hb' ha'b' hna'b' mp' hq'
    have q'p := adj_of_one hb' ha hab'.symm (fun e => hnab' e.symm) mq' hp
    have d1 := branch_ne no4 ha hb hab mp mq
    have d2 := branch_ne no4 ha ha' haa'.ne mp mp'
    have d3 := branch_ne no4 ha hb' hab' mp mq'
    have d4 := branch_ne no4 hb ha' ha'b.symm mq mp'
    have d5 := branch_ne no4 hb hb' hbb'.ne mq mq'
    have d6 := branch_ne no4 ha' hb' ha'b' mp' mq'
    exact (no4 (cycle4 d1 d2 d3 d4 d5 d6 pq qp' p'q' q'p)).elim
  · have hm2 : (branch G x a).card = 2 := by omega
    obtain ⟨a1, a2, ha12, hAa⟩ := Finset.card_eq_two.mp hm2
    have ma1 : a1 ∈ branch G x a := by rw [hAa]; simp
    have ma2 : a2 ∈ branch G x a := by rw [hAa]; simp
    obtain ⟨b1, ⟨mb1, ha1b1⟩, _⟩ := matching_exists_unique no4 diam2 ha hb hab hnab ma1
    obtain ⟨b2, ⟨mb2, ha2b2⟩, _⟩ := matching_exists_unique no4 diam2 ha hb hab hnab ma2
    have hb12 : b1 ≠ b2 := by
      intro eq; subst eq
      have hrev := matching_exists_unique no4 diam2 hb ha hab.symm (fun e => hnab e.symm) mb1
      exact ha12 ((hrev.choose_spec.2 a1 ⟨ma1, ha1b1.symm⟩).trans (hrev.choose_spec.2 a2 ⟨ma2, ha2b2.symm⟩).symm)
    obtain ⟨a1', ⟨ma1', hb1a1'⟩, _⟩ := matching_exists_unique no4 diam2 hb ha' ha'b.symm (fun e => hna'b e.symm) mb1
    obtain ⟨a2', ⟨ma2', hb2a2'⟩, _⟩ := matching_exists_unique no4 diam2 hb ha' ha'b.symm (fun e => hna'b e.symm) mb2
    have ha'12 : a1' ≠ a2' := by
      intro eq; subst eq
      have hrev := matching_exists_unique no4 diam2 ha' hb ha'b hna'b ma1'
      exact hb12 ((hrev.choose_spec.2 b1 ⟨mb1, hb1a1'.symm⟩).trans (hrev.choose_spec.2 b2 ⟨mb2, hb2a2'.symm⟩).symm)
    obtain ⟨b1', ⟨mb1', ha1b1'⟩, _⟩ := matching_exists_unique no4 diam2 ha hb' hab' hnab' ma1
    obtain ⟨b2', ⟨mb2', ha2b2'⟩, _⟩ := matching_exists_unique no4 diam2 ha hb' hab' hnab' ma2
    have hb'12 : b1' ≠ b2' := by
      intro eq; subst eq
      have hrev := matching_exists_unique no4 diam2 hb' ha hab'.symm (fun e => hnab' e.symm) mb1'
      exact ha12 ((hrev.choose_spec.2 a1 ⟨ma1, ha1b1'.symm⟩).trans (hrev.choose_spec.2 a2 ⟨ma2, ha2b2'.symm⟩).symm)
    have hAb' : branch G x b' = {b1', b2'} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton]
        by_contra h
        push Not at h
        have h3 : 3 ≤ (branch G x b').card := by
          have : ({z, b1', b2'} : Finset V) ⊆ branch G x b' := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hcard := card_le_card this
          rw [card_insert_of_notMem (by simp [h.1, h.2]), card_insert_of_notMem (by simp [hb'12]),
              card_singleton] at hcard
          exact hcard
        omega
      · rw [cb', hm2, card_insert_of_notMem (by simp [hb'12]), card_singleton]
    obtain ⟨w1, ⟨mw1, ha1'w1⟩, _⟩ := matching_exists_unique no4 diam2 ha' hb' ha'b' hna'b' ma1'
    have hw1_ne : w1 ≠ b1' := by
      intro eq; subst eq
      have d1 := branch_ne no4 ha hb hab ma1 mb1
      have d2 := branch_ne no4 ha ha' haa'.ne ma1 ma1'
      have d3 := branch_ne no4 ha hb' hab' ma1 mb1'
      have d4 := branch_ne no4 hb ha' ha'b.symm mb1 ma1'
      have d5 := branch_ne no4 hb hb' hbb'.ne mb1 mb1'
      have d6 := branch_ne no4 ha' hb' ha'b' ma1' mb1'
      exact no4 (cycle4 d1 d2 d3 d4 d5 d6 ha1b1 hb1a1' ha1'w1 ha1b1'.symm)
    have hw1_eq : w1 = b2' := by
      rw [hAb'] at mw1; simp only [mem_insert, mem_singleton] at mw1
      exact mw1.resolve_left hw1_ne
    have ha1'b2' : G.Adj a1' b2' := hw1_eq ▸ ha1'w1
    obtain ⟨w2, ⟨mw2, ha2'w2⟩, _⟩ := matching_exists_unique no4 diam2 ha' hb' ha'b' hna'b' ma2'
    have hw2_ne : w2 ≠ b2' := by
      intro eq; subst eq
      have hrev := matching_exists_unique no4 diam2 hb' ha' ha'b'.symm (fun e => hna'b' e.symm) mb2'
      exact ha'12 ((hrev.choose_spec.2 a1' ⟨ma1', ha1'b2'.symm⟩).trans (hrev.choose_spec.2 a2' ⟨ma2', ha2'w2.symm⟩).symm)
    have hw2_eq : w2 = b1' := by
      rw [hAb'] at mw2; simp only [mem_insert, mem_singleton] at mw2
      exact mw2.resolve_right hw2_ne
    have ha2'b1' : G.Adj a2' b1' := hw2_eq ▸ ha2'w2
    have hnd : [b1, a1', b2', a2, b2, a2', b1', a1].Nodup := by
      have := branch_ne no4 ha hb hab ma1 mb1
      have := branch_ne no4 ha ha' haa'.ne ma1 ma1'
      have := branch_ne no4 ha hb' hab' ma1 mb2'
      have := branch_ne no4 ha hb hab ma1 mb2
      have := branch_ne no4 ha ha' haa'.ne ma1 ma2'
      have := branch_ne no4 ha hb' hab' ma1 mb1'
      have := branch_ne no4 ha hb hab ma2 mb1
      have := branch_ne no4 ha ha' haa'.ne ma2 ma1'
      have := branch_ne no4 ha hb' hab' ma2 mb2'
      have := branch_ne no4 ha hb hab ma2 mb2
      have := branch_ne no4 ha ha' haa'.ne ma2 ma2'
      have := branch_ne no4 ha hb' hab' ma2 mb1'
      have := branch_ne no4 hb ha' ha'b.symm mb1 ma1'
      have := branch_ne no4 hb hb' hbb'.ne mb1 mb2'
      have := branch_ne no4 hb ha' ha'b.symm mb1 ma2'
      have := branch_ne no4 hb hb' hbb'.ne mb1 mb1'
      have := branch_ne no4 hb ha' ha'b.symm mb2 ma1'
      have := branch_ne no4 hb hb' hbb'.ne mb2 mb2'
      have := branch_ne no4 hb ha' ha'b.symm mb2 ma2'
      have := branch_ne no4 hb hb' hbb'.ne mb2 mb1'
      have := branch_ne no4 ha' hb' ha'b' ma1' mb2'
      have := branch_ne no4 ha' hb' ha'b' ma1' mb1'
      have := branch_ne no4 ha' hb' ha'b' ma2' mb2'
      have := branch_ne no4 ha' hb' ha'b' ma2' mb1'
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, and_true, or_false]
      repeat' apply And.intro
      all_goals grind
    exact cycle8 hnd ha1b1 hb1a1' ha1'b2' ha2b2'.symm ha2b2 hb2a2' ha2'b1' ha1b1'.symm

/-- For a graph with minimum degree at least 3 and diameter at most 2, either a
4-cycle or an 8-cycle exists (Avery Carr 2025, elementary direct proof). -/
theorem diam_two_c4_or_c8 (hmin : 3 ≤ G.minDegree)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases h4 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4
  · obtain ⟨v, w, hw, hl⟩ := h4
    exact ⟨2, v, w, by decide, hw, hl⟩
  have hdeg (v : V) : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
  have hne : Nonempty V := by
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    have := G.minDegree_of_subsingleton
    omega
  by_cases h3ind : ∃ x a b c : V, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c
  · obtain ⟨x, a, b, c, ha, hb, hc, hab, hbc, hac, hnab, hnbc, hnac⟩ := h3ind
    obtain ⟨v, w, hw, hl⟩ :=
      c8_of_three_indep h4 diam2 ha hb hc hab hbc hac hnab hnbc hnac (fun y _ => hdeg y)
    exact ⟨3, v, w, by decide, hw, hl⟩
  have hmax (v : V) : G.degree v ≤ 4 := by
    by_contra hgt
    exact h3ind ⟨v, exists_three_indep_of_deg_ge_five h4 (by omega)⟩
  have hex4 : ∃ w : V, G.degree w = 4 := by
    obtain ⟨x⟩ := hne
    by_cases hx4 : G.degree x = 4
    · exact ⟨x, hx4⟩
    have hx3 : G.degree x = 3 := by have := hdeg x; have := hmax x; omega
    obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Finset.card_eq_three.mp
      ((G.card_neighborFinset_eq_degree x).trans hx3)
    have hxa : G.Adj x a := (G.mem_neighborFinset _ _).1 (by rw [hN]; simp)
    have hxb : G.Adj x b := (G.mem_neighborFinset _ _).1 (by rw [hN]; simp)
    have hxc : G.Adj x c := (G.mem_neighborFinset _ _).1 (by rw [hN]; simp)
    have hedge : G.Adj a b ∨ G.Adj b c ∨ G.Adj a c := by
      by_contra hnone; push Not at hnone
      exact h3ind ⟨x, a, b, c, hxa, hxb, hxc, hab, hbc, hac, hnone.1, hnone.2.1, hnone.2.2⟩
    have from_pair : ∀ {u u' s : V}, G.Adj x u → G.Adj x u' → G.Adj x s →
        u ≠ u' → u ≠ s → u' ≠ s → G.Adj u u' → ∃ w : V, G.degree w = 4 := by
      intro u u' s hxu hxu' hxs huu' hus hu's htri
      have hnus : ¬ G.Adj u s := fun e => hu's (nbr_in_N_unique h4 hxu hxu' htri hxs e)
      have hnu's : ¬ G.Adj u' s := fun e => hus (nbr_in_N_unique h4 hxu' hxu htri.symm hxs e)
      have hs_no : ∀ z, G.Adj x z → ¬ G.Adj s z := by
        intro z hxz hsz
        have hzN : z ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxz
        have huN : u ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxu
        have hu'N : u' ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxu'
        have hsN : s ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxs
        have hsub3 : ({u, u', s} : Finset V) ⊆ G.neighborFinset x := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        have hcard3 : ({u, u', s} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [huu', hus]),
              card_insert_of_notMem (by simp [hu's]), card_singleton]
        have hN' : ({u, u', s} : Finset V) = G.neighborFinset x :=
          Finset.eq_of_subset_of_card_le hsub3 (by rw [card_neighborFinset_eq_degree, hx3, hcard3])
        rw [← hN'] at hzN; simp only [mem_insert, mem_singleton] at hzN
        rcases hzN with rfl | rfl | rfl
        · exact hnus hsz.symm
        · exact hnu's hsz.symm
        · exact hsz.ne rfl
      have cu := card_branch_of_tri h4 hxu hxu' htri
      have cs := card_branch_of_no_tri hxs hs_no
      have ceq := card_branch_eq h4 diam2 hxu hxs hus hnus
      have hdu := hmax u
      have hds := hdeg s
      exact ⟨u, by omega⟩
    rcases hedge with h | h | h
    · exact from_pair hxa hxb hxc hab hac hbc h
    · exact from_pair hxb hxc hxa hbc hab.symm hac.symm h
    · exact from_pair hxa hxc hxb hac hab hbc.symm h
  obtain ⟨w, hw4⟩ := hex4
  have hwN4 : (G.neighborFinset w).card = 4 := by rw [card_neighborFinset_eq_degree, hw4]
  obtain ⟨a, haN⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w).card)
  have hwa := (G.mem_neighborFinset _ _).1 haN
  have htri_a : ∃ a', G.Adj w a' ∧ G.Adj a a' := by
    by_contra hno; push Not at hno
    -- If a has no neighbor in N(w), then the remaining 3 vertices of N(w) contain two nonadjacent ones!
    let R := (G.neighborFinset w).erase a
    have cR : R.card = 3 := by rw [card_erase_of_mem haN, hwN4]
    obtain ⟨b, c, d, hbc, hbd, hcd, hR⟩ := Finset.card_eq_three.mp cR
    have hmb : b ∈ R := by rw [hR]; simp
    have hmc : c ∈ R := by rw [hR]; simp
    have hmd : d ∈ R := by rw [hR]; simp
    have hwb := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmb)
    have hwc := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmc)
    have hwd := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmd)
    have hab : a ≠ b := (mem_erase.mp hmb).1.symm
    have hac : a ≠ c := (mem_erase.mp hmc).1.symm
    have had : a ≠ d := (mem_erase.mp hmd).1.symm
    by_cases ebc : G.Adj b c
    · have hnbd : ¬ G.Adj b d := fun e => hcd (nbr_in_N_unique h4 hwb hwc ebc hwd e)
      exact h3ind ⟨w, a, b, d, hwa, hwb, hwd, hab, hbd, had, hno b hwb, hnbd, hno d hwd⟩
    · exact h3ind ⟨w, a, b, c, hwa, hwb, hwc, hab, hbc, hac, hno b hwb, ebc, hno c hwc⟩
  obtain ⟨a', hwa', haa'⟩ := htri_a
  have ha'N : a' ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).2 hwa'
  let R := ((G.neighborFinset w).erase a).erase a'
  have cR : R.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨haa'.ne.symm, ha'N⟩), card_erase_of_mem haN, hwN4]
  obtain ⟨b, b', hbb'_ne, hR⟩ := Finset.card_eq_two.mp cR
  have hmb : b ∈ R := by rw [hR]; simp
  have hmb' : b' ∈ R := by rw [hR]; simp
  have hwb := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hmb))
  have hwb' := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hmb'))
  have hab : a ≠ b := (mem_erase.mp (mem_of_mem_erase hmb)).1.symm
  have hab' : a ≠ b' := (mem_erase.mp (mem_of_mem_erase hmb')).1.symm
  have ha'b : a' ≠ b := (mem_erase.mp hmb).1.symm
  have ha'b' : a' ≠ b' := (mem_erase.mp hmb').1.symm
  have hbb' : G.Adj b b' := by
    by_contra hnbb'
    have hnab : ¬ G.Adj a b := fun e => ha'b (nbr_in_N_unique h4 hwa hwa' haa' hwb e)
    have hnab' : ¬ G.Adj a b' := fun e => ha'b' (nbr_in_N_unique h4 hwa hwa' haa' hwb' e)
    exact h3ind ⟨w, a, b, b', hwa, hwb, hwb', hab, hbb'_ne, hab', hnab, hnbb', hnab'⟩
  obtain ⟨v, c, hc, hl⟩ :=
    c8_of_deg4_two_tri h4 diam2 hwa hwa' hwb hwb' haa' hbb' hab hab' ha'b ha'b'
      (fun y _ => hdeg y) (fun y _ => hmax y)
  exact ⟨3, v, c, by decide, hc, hl⟩

/-- Specialized version for graphs containing a high-degree vertex `x` (`deg x ≥ 4`)
whose neighbours all have degree 3 (even if some other vertex `r` has degree 2,
as in `Erdos64.erdos_64.R3.H2.R2.H2.R1.H2`). -/
theorem diam_two_of_high_cubic_nbrs {x : V} (hx : 4 ≤ G.degree x)
    (hnbr : ∀ y, G.Adj x y → G.degree y = 3)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases h4 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4
  · obtain ⟨v, w, hw, hl⟩ := h4
    exact ⟨2, v, w, by decide, hw, hl⟩
  by_cases h3ind : ∃ a b c : V, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c
  · obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac, hnab, hnbc, hnac⟩ := h3ind
    obtain ⟨v, w, hw, hl⟩ :=
      c8_of_three_indep h4 diam2 ha hb hc hab hbc hac hnab hnbc hnac (fun y hy => (hnbr y hy).ge)
    exact ⟨3, v, w, by decide, hw, hl⟩
  have hx4 : G.degree x = 4 := by
    by_contra hne4
    exact h3ind (exists_three_indep_of_deg_ge_five h4 (by omega))
  have hxN4 : (G.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, hx4]
  obtain ⟨a, haN⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
  have hxa := (G.mem_neighborFinset _ _).1 haN
  have htri_a : ∃ a', G.Adj x a' ∧ G.Adj a a' := by
    by_contra hno; push Not at hno
    let R := (G.neighborFinset x).erase a
    have cR : R.card = 3 := by rw [card_erase_of_mem haN, hxN4]
    obtain ⟨b, c, d, hbc, hbd, hcd, hR⟩ := Finset.card_eq_three.mp cR
    have hmb : b ∈ R := by rw [hR]; simp
    have hmc : c ∈ R := by rw [hR]; simp
    have hmd : d ∈ R := by rw [hR]; simp
    have hxb := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmb)
    have hxc := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmc)
    have hxd := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmd)
    have hab : a ≠ b := (mem_erase.mp hmb).1.symm
    have hac : a ≠ c := (mem_erase.mp hmc).1.symm
    have had : a ≠ d := (mem_erase.mp hmd).1.symm
    by_cases ebc : G.Adj b c
    · have hnbd : ¬ G.Adj b d := fun e => hcd (nbr_in_N_unique h4 hxb hxc ebc hxd e)
      exact h3ind ⟨a, b, d, hxa, hxb, hxd, hab, hbd, had, hno b hxb, hnbd, hno d hxd⟩
    · exact h3ind ⟨a, b, c, hxa, hxb, hxc, hab, hbc, hac, hno b hxb, ebc, hno c hxc⟩
  obtain ⟨a', hxa', haa'⟩ := htri_a
  have ha'N : a' ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxa'
  let R := ((G.neighborFinset x).erase a).erase a'
  have cR : R.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨haa'.ne.symm, ha'N⟩), card_erase_of_mem haN, hxN4]
  obtain ⟨b, b', hbb'_ne, hR⟩ := Finset.card_eq_two.mp cR
  have hmb : b ∈ R := by rw [hR]; simp
  have hmb' : b' ∈ R := by rw [hR]; simp
  have hxb := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hmb))
  have hxb' := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hmb'))
  have hab : a ≠ b := (mem_erase.mp (mem_of_mem_erase hmb)).1.symm
  have hab' : a ≠ b' := (mem_erase.mp (mem_of_mem_erase hmb')).1.symm
  have ha'b : a' ≠ b := (mem_erase.mp hmb).1.symm
  have ha'b' : a' ≠ b' := (mem_erase.mp hmb').1.symm
  have hbb' : G.Adj b b' := by
    by_contra hnbb'
    have hnab : ¬ G.Adj a b := fun e => ha'b (nbr_in_N_unique h4 hxa hxa' haa' hxb e)
    have hnab' : ¬ G.Adj a b' := fun e => ha'b' (nbr_in_N_unique h4 hxa hxa' haa' hxb' e)
    exact h3ind ⟨a, b, b', hxa, hxb, hxb', hab, hbb'_ne, hab', hnab, hnbb', hnab'⟩
  have hmem_adj : ∀ y ∈ ({a, a', b, b'} : Finset V), G.Adj x y := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨v, c, hc, hl⟩ :=
    c8_of_deg4_two_tri h4 diam2 hxa hxa' hxb hxb' haa' hbb' hab hab' ha'b ha'b'
      (fun y hy => (hnbr y (hmem_adj y hy)).ge)
      (fun y hy => by have := hnbr y (hmem_adj y hy); omega)
  exact ⟨3, v, c, by decide, hc, hl⟩

end W2DiamTwo

namespace W2HoleP5

open SimpleGraph Finset

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- An explicit induced cycle (hole) of length at least `m`. -/
private def HasHoleGe (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (f : Fin k → V),
    m ≤ k ∧
    Function.Injective f ∧
    ∀ i j : Fin k, G.Adj (f i) (f j) ↔
      (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val

/-- An explicit induced `P₅` (five distinct vertices forming an induced path of length 4). -/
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

/-- A nonempty list of vertices inside `D` forming a walk whose endpoints are adjacent to `x` and `y`. -/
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

/-- Any shortest `GoodPath` has no chords, and `x` (resp. `y`) is adjacent only to its first (resp. last) vertex. -/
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
  -- Helper: no shortcut from x to L[i] for i > 0.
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
  -- Helper: no shortcut from L[i] to y for i + 1 < L.length.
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
  -- Helper: no forward chord L[i] ~ L[j] with i + 1 < j.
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
  -- Helper: L is Nodup (if L[i] = L[j] with i < j, splice out (i, j]).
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
    -- L[i] = L[j] and L[i] ~ L[i+1], wait: L[j-1] ~ L[j] = L[i], so L[i] ~ L[j-1]!
    -- Even simpler: splice L.take (i+1) ++ L.drop (j+1)!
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

/-- Dirac's theorem (1961): every finite chordal graph (containing no induced cycle of length ≥ 4)
is either complete or has two non-adjacent simplicial vertices. -/
private theorem dirac_simplicial [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hchordal : ¬ HasHoleGe G 4) :
    (∀ u v : V, u ≠ v → G.Adj u v) ∨
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      (∀ a b, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b) ∧
      (∀ a b, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) := by
  classical
  -- Strong induction on n = Fintype.card V.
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
    -- Claim 1: Every x ∈ S has a neighbour in A and a neighbour in B.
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
    -- Claim 2: S is a clique!
    have hS_clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y := by
      intro x hxS y hyS hxy
      by_contra hnxy
      obtain ⟨⟨ax, ⟨haxR, hrax⟩, hxax⟩, ⟨bx, ⟨hbxR, hrbx⟩, hxbx⟩⟩ := hS_nbrs x hxS
      obtain ⟨⟨ay, ⟨hayR, hray⟩, hyay⟩, ⟨by_, ⟨hbyR, hrby⟩, hyby⟩⟩ := hS_nbrs y hyS
      -- Build a walk in H.induce A from ax to ay, and in H.induce B from by_ to bx.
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
      -- Assemble the induced cycle C = x :: (LA ++ (y :: LB)) of length ≥ 4!
      let C : List W := x :: (LA ++ (y :: LB))
      have hLA_pos : 0 < LA.length := List.length_pos_of_ne_nil hLA_ne
      have hLB_pos : 0 < LB.length := List.length_pos_of_ne_nil hLB_ne
      have hClen : C.length = 2 + LA.length + LB.length := by
        simp [C]; omega
      have hCge4 : 4 ≤ C.length := by omega
      -- Show C is Nodup.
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
      -- Build the Fin C.length → W map and verify the exact adjacency iff!
      let f : Fin C.length → W := fun i => C[i.val]
      have hf_inj : Function.Injective f := List.nodup_iff_injective_getElem.mp hC_nd
      -- Explicit lookup helpers for C[i].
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
      -- Check adjacency between f i and f j.
      apply hch
      refine ⟨C.length, f, hCge4, hf_inj, ?_⟩
      -- Helper for forward direction: consecutive indices are adjacent.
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
      -- Now prove both directions of the iff.
      intro i j
      constructor
      · intro hadj
        -- WLOG i < j (since both sides are symmetric and hadj implies i ≠ j).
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
    -- Claim 3: Apply IH to H.induce (A ∪ S) and H.induce (B ∪ S).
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

/-- Salehi Nowbandegani et al. (2011) / Gao–Shan (2022) Lemma 3.1:
every finite nonempty `C₄`-free graph with minimum degree at least 3 contains an induced cycle
(hole) of length at least 5. -/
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

/-- Gao & Shan (2022), Theorem 1.1:
every finite nonempty `P₅`-free graph with minimum degree at least 3 contains a 4-cycle. -/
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
  · -- Any hole of length ≥ 6 immediately yields an induced P₅ on f 0, f 1, f 2, f 3, f 4!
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
  · -- k = 5: pick an external neighbour w of f 0 (exists since deg(f 0) ≥ 3).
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

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ a b c x y z : V,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
      G.Adj a x ∧ x ≠ b ∧ x ≠ c) →
    30 ≤ Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b c x y z : V,
      G.Adj a b → G.Adj b c → G.Adj c a →
      G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj a x → x = b ∨ x = c) →
    30 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj],
    Nonempty W → (∀ q, K.degree q = 3) →
    (∀ (a : W) (S : Set W), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : W, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, K.Adj x y) →
    Even (Fintype.card W) →
    80 ≤ Fintype.card W →
    (∀ l : List W, l.length ∈ ([3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16] : List ℕ) →
      l.Nodup → l.IsChain K.Adj → (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False) →
    ((¬ ∃ l : List W, l.length = 5 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
        ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → 90 ≤ Fintype.card W) →
    ((¬ ∃ l : List W, l.length ∈ ([5, 9] : List ℕ) ∧ l.Nodup ∧ l.IsChain K.Adj ∧
        ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → 100 ≤ Fintype.card W) →
    ((¬ ∃ l : List W, 3 ≤ l.length ∧ l.length ≤ 16 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
        ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → 766 ≤ Fintype.card W) →
    ∃ (k : ℕ) (l : List W), 6 ≤ k ∧ 3 ≤ l.length ∧ 2 * l.length ≤ 2 ^ k ∧ 2 ^ k ≤ 3 * l.length ∧
      l.Nodup ∧ l.IsChain K.Adj ∧ ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ x, G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    Even (Fintype.card V) → 30 ≤ Fintype.card V →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∃ v : V, ∀ a b : V, G.Adj v a → G.Adj v b → ¬ G.Adj a b) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    (∀ a b c x y z p q : V,
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj a x → x ≠ b → x ≠ c → G.Adj b p → p ≠ a → p ≠ c → G.Adj y q → q ≠ x → q ≠ z →
      ¬ G.Adj p q) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1.H2 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hne hdeg hcut htri _
  classical
  have : Nonempty V := hne
  by_cases hc4 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4
  · obtain ⟨v, c, hc, hl⟩ := hc4
    exact ⟨2, v, c, by omega, hc, hl⟩
  by_cases hc8 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8
  · obtain ⟨v, c, hc, hl⟩ := hc8
    exact ⟨3, v, c, by omega, hc, hl⟩
  by_cases hc16 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 16
  · obtain ⟨v, c, hc, hl⟩ := hc16
    exact ⟨4, v, c, by omega, hc, hl⟩
  have hno4816 : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16 := by
    intro v c hc
    exact ⟨fun h => hc4 ⟨v, c, hc, h⟩, fun h => hc8 ⟨v, c, hc, h⟩, fun h => hc16 ⟨v, c, hc, h⟩⟩
  by_cases hcf : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
  · by_cases hc32 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 32
    · obtain ⟨v, c, hc, hl⟩ := hc32
      exact ⟨5, v, c, by omega, hc, hl⟩
    obtain ⟨W, hfinW, K, hdecK, hneW, hcard3, hdegK, hcutK, hlift⟩ :=
      W3TriContract.clawfree_contraction G hdeg hcut hc4 hcf
    let _ : Fintype W := hfinW
    let _ : DecidableRel K.Adj := hdecK
    have : Nonempty W := hneW
    have hevenW : Even (Fintype.card W) := W3TriContract.even_card_of_cubic hdegK
    have hforb : ∀ l : List W, l.length ∈ ([3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16] : List ℕ) →
        l.Nodup → l.IsChain K.Adj → (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False := by
      intro l hmem hnd hch hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h3 | h4 | h6 | h7 | h8 | h11 | h12 | h13 | h14 | h15 | h16
      · exact hc8 (hlift l (by omega) hnd hch hcl 8 (by omega) (by omega))
      · exact hc8 (hlift l (by omega) hnd hch hcl 8 (by omega) (by omega))
      · exact hc16 (hlift l (by omega) hnd hch hcl 16 (by omega) (by omega))
      · exact hc16 (hlift l (by omega) hnd hch hcl 16 (by omega) (by omega))
      · exact hc16 (hlift l (by omega) hnd hch hcl 16 (by omega) (by omega))
      · exact hc32 (hlift l (by omega) hnd hch hcl 32 (by omega) (by omega))
      · exact hc32 (hlift l (by omega) hnd hch hcl 32 (by omega) (by omega))
      · exact hc32 (hlift l (by omega) hnd hch hcl 32 (by omega) (by omega))
      · exact hc32 (hlift l (by omega) hnd hch hcl 32 (by omega) (by omega))
      · exact hc32 (hlift l (by omega) hnd hch hcl 32 (by omega) (by omega))
      · exact hc32 (hlift l (by omega) hnd hch hcl 32 (by omega) (by omega))
    have h80 : 80 ≤ Fintype.card W := W3ClawFree.clawfree_K_ge_80 K hdegK hforb
    have h90 : (¬ ∃ l : List W, l.length = 5 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
        ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → 90 ≤ Fintype.card W := by
      intro hno5
      by_cases hc9 : ∃ l : List W, l.length = 9 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
          ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)
      · exact W3ClawFree.clawfree_K_c9_ge_90 K hdegK hforb hno5 hc9
      · by_cases hc10 : ∃ l : List W, l.length = 10 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
            ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)
        · have := W3ClawFree.clawfree_K_c10_ge_100 K hdegK hforb hno5 hc9 hc10
          omega
        · have hg17 : ∀ l : List W, 3 ≤ l.length → l.length ≤ 16 → l.Nodup → l.IsChain K.Adj →
              (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False := by
            intro l hlo hhi hnd hch hcl
            by_cases h5 : l.length = 5
            · exact hno5 ⟨l, h5, hnd, hch, hcl⟩
            · by_cases h9 : l.length = 9
              · exact hc9 ⟨l, h9, hnd, hch, hcl⟩
              · by_cases h10 : l.length = 10
                · exact hc10 ⟨l, h10, hnd, hch, hcl⟩
                · exact hforb l (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hnd hch hcl
          have := W3ClawFree.clawfree_K_girth17_ge_766 K hdegK hg17
          omega
    have h100 : (¬ ∃ l : List W, l.length ∈ ([5, 9] : List ℕ) ∧ l.Nodup ∧ l.IsChain K.Adj ∧
        ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → 100 ≤ Fintype.card W := by
      intro hno59
      have hno5 : ¬ ∃ l : List W, l.length = 5 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
          ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h) := by
        rintro ⟨l, hl, hnd, hch, hcl⟩
        exact hno59 ⟨l, by simp [hl], hnd, hch, hcl⟩
      have hno9 : ¬ ∃ l : List W, l.length = 9 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
          ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h) := by
        rintro ⟨l, hl, hnd, hch, hcl⟩
        exact hno59 ⟨l, by simp [hl], hnd, hch, hcl⟩
      by_cases hc10 : ∃ l : List W, l.length = 10 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
          ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)
      · exact W3ClawFree.clawfree_K_c10_ge_100 K hdegK hforb hno5 hno9 hc10
      · have hg17 : ∀ l : List W, 3 ≤ l.length → l.length ≤ 16 → l.Nodup → l.IsChain K.Adj →
            (∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → False := by
          intro l hlo hhi hnd hch hcl
          by_cases h5 : l.length = 5
          · exact hno5 ⟨l, h5, hnd, hch, hcl⟩
          · by_cases h9 : l.length = 9
            · exact hno9 ⟨l, h9, hnd, hch, hcl⟩
            · by_cases h10 : l.length = 10
              · exact hc10 ⟨l, h10, hnd, hch, hcl⟩
              · exact hforb l (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hnd hch hcl
        have := W3ClawFree.clawfree_K_girth17_ge_766 K hdegK hg17
        omega
    have h766 : (¬ ∃ l : List W, 3 ≤ l.length ∧ l.length ≤ 16 ∧ l.Nodup ∧ l.IsChain K.Adj ∧
        ∀ h : l ≠ [], K.Adj (l.getLast h) (l.head h)) → 766 ≤ Fintype.card W := by
      intro hnog
      exact W3ClawFree.clawfree_K_girth17_ge_766 K hdegK (fun l hlo hhi hnd hch hcl =>
        hnog ⟨l, hlo, hhi, hnd, hch, hcl⟩)
    obtain ⟨k, l, hk6, hl3, hlo, hhi, hnd, hch, hcl⟩ :=
      hH3 W K hneW hdegK hcutK hevenW h80 hforb h90 h100 h766
    obtain ⟨v, c, hc, hlen⟩ := hlift l hl3 hnd hch hcl (2 ^ k) hlo hhi
    exact ⟨k, v, c, by omega, hc, hlen⟩
  · have htrifree : ∃ v : V, ∀ a b : V, G.Adj v a → G.Adj v b → ¬ G.Adj a b := by
      push Not at hcf
      exact hcf
    have heven : Even (Fintype.card V) := W3TriContract.even_card_of_cubic hdeg
    have h30 : 30 ≤ Fintype.card V := by
      by_cases hadj : ∃ a b c x y z : V,
          G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
          G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
          G.Adj a x ∧ x ≠ b ∧ x ≠ c
      · exact hH1 V G hdeg hno4816 hadj
      · refine hH2 V G hdeg hno4816 htri ?_
        intro a b c x y z hab hbc hca hxy hyz hzx hax
        by_contra hnot
        push Not at hnot
        exact hadj ⟨a, b, c, x, y, z, hab, hbc, hca, hxy, hyz, hzx, hax, hnot.1, hnot.2⟩
    have hmin : 3 ≤ G.minDegree := by
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [hv, hdeg v]
    by_cases hd2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2
    · exact W2DiamTwo.diam_two_c4_or_c8 hmin hd2
    have hdiam3 : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length := by
      push Not at hd2
      obtain ⟨u, v, huv⟩ := hd2
      exact ⟨u, v, fun p => by have := huv p; omega⟩
    have hhole : ∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
        ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val :=
      W2HoleP5.exists_hole_ge_five (G := G) (fun v => by rw [hdeg v]) hc4
    have hp5 : ∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
        G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
        ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
        ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4 := by
      by_contra hnop5
      exact hc4 (W2HoleP5.c4_of_p5_free (G := G) (fun v => by rw [hdeg v]) hnop5)
    have hnocross : ∀ a b c x y z p q : V,
        G.Adj a b → G.Adj b c → G.Adj c a → G.Adj x y → G.Adj y z → G.Adj z x →
        G.Adj a x → x ≠ b → x ≠ c → G.Adj b p → p ≠ a → p ≠ c → G.Adj y q → q ≠ x → q ≠ z →
        ¬ G.Adj p q := by
      intro a b c x y z p q hab hbc hca hxy hyz hzx hax hxb hxc hbp hpa hpc hyq hqx hqz
      exact W3TriContract.adj_tri_no_cross_edge hdeg hc4 hc8 hab hbc hca hxy hyz hzx hax hxb hxc hpa hpc hbp hqx hqz hyq
    obtain ⟨k, v, c, hk5, hc, hl⟩ :=
      hH4 V G hne hdeg hcut heven h30 htri htrifree hno4816 hdiam3 hhole hp5 hnocross
    exact ⟨k, v, c, by omega, hc, hl⟩

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H2_R1
