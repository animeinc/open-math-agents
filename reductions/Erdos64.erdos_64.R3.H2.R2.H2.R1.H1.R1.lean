import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1

import Mathlib


/-!
# Removing the unique degree-two vertex

For the two neighbors of the marked vertex, adjacency allows us to remove
the whole triangle. A path in the smaller graph lifts in two ways. Otherwise
only the marked vertex is removed. In the bipartite remainder a degree-sum
identity places the two terminals in opposite color classes, so the simple
cycles through the removed vertex are precisely of odd parity whenever they
exist. In this case even cycles survive in the smaller graph with their
lengths unchanged. Two intersecting triples of points in its incidence
geometry give a square or an octagon unless some pair has distance four.
The nonbipartite remainder retains the alternative of closing a terminal path.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1

open SimpleGraph Finset

/-- Removing a triangle at the marked vertex leaves two new terminals.
When the remainder is bipartite, it is handled by H2. Otherwise the remainder
is nonbipartite, satisfies the terminal cut condition, avoids squares and
octagons, and going around the short or long side of the triangle adds three
or four to a terminal path. -/
def H1 : Prop :=
  ∀ (W : Type) (L : SimpleGraph W) [Fintype W] [DecidableRel L.Adj] (u v : W),
    L.Connected → u ≠ v → ¬ L.Adj u v → L.degree u = 2 → L.degree v = 2 →
    (∀ z, z ≠ u → z ≠ v → L.degree z = 3) →
    (∀ (z : W) (T : Set W), z ∈ T → (∃ x ∈ T, x ≠ z) → (u ∈ T → u = z) →
      (v ∈ T → v = z) → ∃ x ∈ T, x ≠ z ∧ ∃ y ∉ T, L.Adj x y) →
    ¬ L.IsBipartite →
    (¬ ∃ (z : W) (w : L.Walk z z), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    (∃ (k : ℕ) (z : W) (w : L.Walk z z), 4 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k) ∨
      ∃ (k : ℕ) (p : L.Walk u v), 3 ≤ k ∧ p.IsPath ∧ (p.length + 3 = 2 ^ k ∨ p.length + 4 = 2 ^ k)

/-- Suppression of the marked vertex (or removal of its triangle when the
remainder is bipartite) produces a cubic bridgeless bipartite graph with a
distinguished edge. A cycle must avoid that edge to lift unchanged. -/
def H2 : Prop :=
  ∀ (W : Type) (F : SimpleGraph W) [Fintype W] [DecidableRel F.Adj] (a b : W)
    (c : W → Fin 2), F.Connected → F.Adj a b → (∀ v, F.degree v = 3) →
    (∀ ⦃x y⦄, F.Adj x y → ¬ F.IsBridge s(x,y)) →
    (∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) →
    (univ.filter (fun v => c v = 0)).card = (univ.filter (fun v => c v = 1)).card →
    (∀ i : Fin 2, 13 ≤ (univ.filter (fun v => c v = i)).card) →
    let K := F.deleteEdges {s(a,b)}
    K.Connected →
    (¬ ∃ (v : W) (w : K.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    (∀ i : Fin 2, ∃ x y, c x = i ∧ c y = i ∧ x ≠ y ∧
      (∀ t, K.Adj x t → ¬ K.Adj y t) ∧ K.dist x y = 4) →
    (∃ y : W, c y ≠ c a ∧ 5 ≤ K.dist a y) →
    (∃ x : W, c x ≠ c b ∧ 5 ≤ K.dist b x) →
    ((¬ ∃ (v : W) (w : K.Walk v v), w.IsCycle ∧ w.length = 6) →
      ∀ i : Fin 2, 31 ≤ (univ.filter (fun v => c v = i)).card) →
    ∃ (k : ℕ) (v : W) (w : F.Walk v v),
      4 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k ∧ s(a,b) ∉ w.edges

/-- Nonbipartite remainder after deleting the marked vertex. The terminals have
no common neighbor, the graph avoids squares and octagons, and a terminal path
with the indicated length closes through the deleted root. -/
def H3 : Prop :=
  ∀ (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj] (a b : W),
    K.Connected → a ≠ b → ¬ K.Adj a b → (∀ t, K.Adj a t → ¬ K.Adj b t) →
    K.degree a = 2 → K.degree b = 2 → (∀ v, v ≠ a → v ≠ b → K.degree v = 3) →
    (∀ (z : W) (T : Set W), z ∈ T → (∃ x ∈ T, x ≠ z) → (a ∈ T → a = z) →
      (b ∈ T → b = z) → ∃ x ∈ T, x ≠ z ∧ ∃ y ∉ T, K.Adj x y) →
    ¬ K.IsBipartite →
    (¬ ∃ (v : W) (w : K.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    (∃ (k : ℕ) (v : W) (w : K.Walk v v), 4 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k) ∨
      ∃ (k : ℕ) (p : K.Walk a b), 3 ≤ k ∧ p.IsPath ∧ p.length + 2 = 2 ^ k



namespace W2Delete

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

theorem connected_delete {r a : V} (ha : a ≠ r)
    (cut : ∀ (S : Set V), r ∈ S → (∃ x ∈ S, x ≠ r) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ r ∧ ∃ y ∉ S, G.Adj x y) :
    (G.induce {v | v ≠ r}).Connected := by
  let W := {v : V | v ≠ r}
  let K := G.induce W
  let u : W := ⟨a, ha⟩
  refine (connected_iff_exists_forall_reachable K).2 ⟨u, ?_⟩
  intro w
  by_contra no
  let S : Set V := {v | v = r ∨ ∃ z : W, z.val = v ∧ K.Reachable u z}
  have hr : r ∈ S := Or.inl rfl
  have hx : a ∈ S := Or.inr ⟨u, rfl, Reachable.refl u⟩
  have hw : w.val ∉ S := by
    rintro (eq | ⟨z, eq, reach⟩)
    · exact w.property eq
    · exact no (Subtype.ext eq ▸ reach)
  obtain ⟨v, hv, vr, y, hy, vy⟩ := cut S hr ⟨a, hx, ha⟩ ⟨w.val, hw⟩
  obtain ⟨z, rfl, reach⟩ := hv.resolve_left vr
  have yr : y ≠ r := fun eq => hy (Or.inl eq)
  let t : W := ⟨y, yr⟩
  have edge : K.Adj z t := vy
  exact hy (Or.inr ⟨t, rfl, reach.trans edge.reachable⟩)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem two_neighbors {r : V} (deg : G.degree r = 2) :
    ∃ a b : V, a ≠ b ∧ (∀ v, G.Adj r v ↔ v = a ∨ v = b) := by
  classical
  obtain ⟨a, b, ne, pair⟩ := Finset.card_eq_two.mp
    ((G.card_neighborFinset_eq_degree r).trans deg)
  exact ⟨a, b, ne, fun v => by
    rw [← G.mem_neighborFinset, pair]
    simp⟩

theorem degree_delete {r : V} (v : {x : V | x ≠ r}) :
    (G.induce {x : V | x ≠ r}).degree v =
      G.degree v.val - (if G.Adj v.val r then 1 else 0) := by
  classical
  let W := {x : V | x ≠ r}
  have core := G.map_neighborFinset_induce (s := W) v
  have erase : G.neighborFinset v.val ∩ W.toFinset = (G.neighborFinset v.val).erase r := by
    ext x
    simp [W, and_comm]
  have count := congrArg Finset.card (core.trans erase)
  rw [Finset.card_map] at count
  change ((G.induce W).neighborFinset v).card = _
  rw [count, Finset.card_erase_eq_ite]
  simp only [G.card_neighborFinset_eq_degree, G.mem_neighborFinset]
  split_ifs <;> simp

theorem degrees_after_delete {r a b : V}
    (cubic : ∀ v, v ≠ r → G.degree v = 3)
    (neighbors : ∀ v, G.Adj r v ↔ v = a ∨ v = b)
    (v : {x : V | x ≠ r}) :
    (G.induce {x : V | x ≠ r}).degree v = if v.val = a ∨ v.val = b then 2 else 3 := by
  rw [degree_delete, cubic v.val v.property]
  by_cases h : v.val = a ∨ v.val = b
  · simp [h, ((neighbors v.val).2 h).symm]
  · have non : ¬ G.Adj v.val r := fun edge => h ((neighbors v.val).1 edge.symm)
    simp [h, non]

end W2Delete


open SimpleGraph Finset

namespace W2Balance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma bipartite_deficit_balance (D : Finset V)
    (hdeg : ∀ v, G.degree v + (if v ∈ D then 1 else 0) = 3)
    (c : V → Fin 2) (hc : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y) :
    let S : Finset V := univ.filter fun v => c v = 0
    let T : Finset V := univ.filter fun v => c v = 1
    3 * S.card + (T ∩ D).card = 3 * T.card + (S ∩ D).card ∧
    (S ∩ D).card + (T ∩ D).card = D.card := by
  classical
  let S : Finset V := univ.filter fun v => c v = 0
  let T : Finset V := univ.filter fun v => c v = 1
  change 3 * S.card + (T ∩ D).card = 3 * T.card + (S ∩ D).card ∧
    (S ∩ D).card + (T ∩ D).card = D.card
  have hb : G.IsBipartiteWith (↑S) (↑T) := by
    constructor
    · rw [Set.disjoint_left]
      simp [S, T]
      omega
    · intro x y h
      have hn := hc h
      simp [S, T]
      omega
  have hsum (A : Finset V) :
      (∑ v ∈ A, G.degree v) + (A ∩ D).card = 3 * A.card := by
    have hcard : (∑ v ∈ A, if v ∈ D then 1 else 0) = (A ∩ D).card := by
      simp
    rw [← hcard, ← Finset.sum_add_distrib]
    simp_rw [hdeg]
    simp [Nat.mul_comm]
  have heq := SimpleGraph.isBipartiteWith_sum_degrees_eq hb
  constructor
  · have hs := hsum S
    have ht := hsum T
    omega
  · have hU : (S ∩ D) ∪ (T ∩ D) = D := by
      ext v
      have hv : c v = 0 ∨ c v = 1 := by omega
      rcases hv with hv | hv <;> simp [S, T, hv]
    have hd : Disjoint (S ∩ D) (T ∩ D) := by
      rw [Finset.disjoint_left]
      simp [S, T]
      omega
    rw [← Finset.card_union_of_disjoint hd, hU]

lemma not_bipartite_one_defect (r : V) (hr : G.degree r = 2)
    (hd : ∀ v ≠ r, G.degree v = 3) : ¬ G.IsBipartite := by
  classical
  rintro ⟨c, hc⟩
  have hdeg (v : V) : G.degree v + (if v ∈ ({r} : Finset V) then 1 else 0) = 3 := by
    by_cases h : v = r
    · subst v
      simp [hr]
    · simp [h, hd v h]
  obtain ⟨heq, hcard⟩ := bipartite_deficit_balance G {r} hdeg c (fun _ _ e => hc e)
  simp only [Finset.card_singleton] at hcard
  omega

lemma delete_root_balance (r : V) (hr : G.degree r = 2)
    (hd : ∀ v ≠ r, G.degree v = 3)
    (c : {v : V // v ≠ r} → Fin 2)
    (hc : ∀ ⦃x y : {v : V // v ≠ r}⦄, G.Adj x.val y.val → c x ≠ c y) :
    let S := univ.filter fun v => c v = 0
    let T := univ.filter fun v => c v = 1
    let D := univ.filter fun v : {v : V // v ≠ r} => G.Adj r v.val
    S.card = T.card ∧ (S ∩ D).card = 1 ∧ (T ∩ D).card = 1 := by
  classical
  let R : Set V := {v | v ≠ r}
  let H := G.induce R
  let D := univ.filter fun v : R => G.Adj r v.val
  have hDmap : D.map (Function.Embedding.subtype (· ∈ R)) = G.neighborFinset r := by
    ext v
    simp only [D, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro he
      exact ⟨⟨v, he.ne.symm⟩, he, rfl⟩
  have hD : D.card = 2 := by
    rw [← card_map (Function.Embedding.subtype (· ∈ R)), hDmap,
      SimpleGraph.card_neighborFinset_eq_degree, hr]
  have hdeg (v : R) : H.degree v + (if v ∈ D then 1 else 0) = 3 := by
    have hm := G.map_neighborFinset_induce v
    have her : G.neighborFinset v.val ∩ R.toFinset = (G.neighborFinset v.val).erase r := by
      ext z
      simp [R, and_comm]
    rw [her] at hm
    have hcard := congrArg Finset.card hm
    simp only [card_map, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    change H.degree v = _ at hcard
    have hdv := hd v.val v.property
    by_cases hv : G.Adj r v.val
    · have hm' : r ∈ G.neighborFinset v.val := by simpa using hv.symm
      rw [card_erase_of_mem hm', SimpleGraph.card_neighborFinset_eq_degree, hdv] at hcard
      simp [D, hv, hcard]
    · have hm' : r ∉ G.neighborFinset v.val := by simpa [SimpleGraph.adj_comm] using hv
      rw [erase_eq_of_notMem hm', SimpleGraph.card_neighborFinset_eq_degree, hdv] at hcard
      simp [D, hv, hcard]
  obtain ⟨he, hcnt⟩ := bipartite_deficit_balance H D hdeg c (fun _ _ e => hc e)
  let S := univ.filter fun v => c v = 0
  let T := univ.filter fun v => c v = 1
  change 3 * S.card + (T ∩ D).card = 3 * T.card + (S ∩ D).card at he
  change (S ∩ D).card + (T ∩ D).card = D.card at hcnt
  change S.card = T.card ∧ (S ∩ D).card = 1 ∧ (T ∩ D).card = 1
  omega

lemma delete_root_neighbors_different (r : V) (hr : G.degree r = 2)
    (hd : ∀ v ≠ r, G.degree v = 3)
    (c : {v : V // v ≠ r} → Fin 2)
    (hc : ∀ ⦃x y : {v : V // v ≠ r}⦄, G.Adj x.val y.val → c x ≠ c y)
    {x y : {v : V // v ≠ r}} (hx : G.Adj r x.val) (hy : G.Adj r y.val)
    (hxy : x ≠ y) : c x ≠ c y := by
  classical
  obtain ⟨_, hzero, hone⟩ := delete_root_balance G r hr hd c hc
  intro heq
  let D := univ.filter fun v : {v : V // v ≠ r} => G.Adj r v.val
  have htwo (i : Fin 2) (hi : c x = i) :
      1 < ((univ.filter fun v => c v = i) ∩ D).card := by
    apply Finset.one_lt_card.mpr
    exact ⟨x, by simp [D, hi, hx], y, by simp [D, ← heq, hi, hy], hxy⟩
  have hz : c x = 0 ∨ c x = 1 := by omega
  rcases hz with h | h
  · exact (Nat.ne_of_gt (htwo 0 h)) hzero
  · exact (Nat.ne_of_gt (htwo 1 h)) hone

end W2Balance


namespace W2TriangleDelete

open SimpleGraph

variable {V : Type*} (K : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel K.Adj]

/-- Describe the other neighbour of a degree-two vertex with a specified neighbour. -/
theorem other_neighbor {a b : V} (edge : K.Adj a b) (da : K.degree a = 2) :
    ∃ u, u ≠ a ∧ u ≠ b ∧ (∀ x, K.Adj a x ↔ x = b ∨ x = u) := by
  obtain ⟨i, j, ij, pair⟩ := Finset.card_eq_two.mp ((K.card_neighborFinset_eq_degree a).trans da)
  have adj (x : V) : K.Adj a x ↔ x = i ∨ x = j := by
    rw [← K.mem_neighborFinset, pair]
    simp
  rcases (adj b).mp edge with rfl | rfl
  · exact ⟨j, ((adj j).mpr (Or.inr rfl)).ne.symm, ij.symm, adj⟩
  · exact ⟨i, ((adj i).mpr (Or.inl rfl)).ne.symm, ij, fun x => (adj x).trans or_comm⟩

/-- Deleting adjacent degree-two ends leaves exactly their two distinct exterior
neighbours with degree two, provided all other vertices had degree three. -/
theorem degrees {a b u v : V} (uv : u ≠ v)
    (left : ∀ x, K.Adj a x ↔ x = b ∨ x = u)
    (right : ∀ x, K.Adj b x ↔ x = a ∨ x = v)
    (cubic : ∀ x, x ≠ a → x ≠ b → K.degree x = 3)
    (x : {y : V | y ≠ a ∧ y ≠ b}) :
    (K.induce {y : V | y ≠ a ∧ y ≠ b}).degree x =
      if x.val = u ∨ x.val = v then 2 else 3 := by
  classical
  let W := {y : V | y ≠ a ∧ y ≠ b}
  have erase : K.neighborFinset x.val ∩ W.toFinset = ((K.neighborFinset x.val).erase a).erase b := by
    ext y
    simp [W, and_comm, and_left_comm, and_assoc]
  have count := congrArg Finset.card ((K.map_neighborFinset_induce (s := W) x).trans erase)
  rw [Finset.card_map] at count
  change ((K.induce W).neighborFinset x).card = _
  have ab : a ≠ b := ((left b).2 (Or.inl rfl)).ne
  have xa : K.Adj x.val a ↔ x.val = u := by
    rw [adj_comm, left, or_iff_right x.property.2]
  have xb : K.Adj x.val b ↔ x.val = v := by
    rw [adj_comm, right, or_iff_right x.property.1]
  rw [count, Finset.card_erase_eq_ite, Finset.card_erase_eq_ite]
  simp only [Finset.mem_erase, ab.symm, ne_eq, not_false_eq_true, true_and,
    K.mem_neighborFinset, K.card_neighborFinset_eq_degree, cubic _ x.property.1 x.property.2, xa, xb]
  split_ifs <;> grind

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj]

/-- A degree-two root can be put on the same side of any cut as its second
neighbour. Thus its deletion preserves the no-cut-vertex condition at the first. -/
theorem cut_after_root {r : V} {a b : {z : V | z ≠ r}}
    (root : ∀ x, K.Adj r x → x = a.val ∨ x = b.val)
    (cut : ∀ S : Set V, a.val ∈ S → (∃ x ∈ S, x ≠ a.val) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a.val ∧ ∃ y ∉ S, K.Adj x y)
    (T : Set {z : V | z ≠ r}) (atT : a ∈ T)
    (inside : ∃ x ∈ T, x ≠ a) (outside : ∃ y, y ∉ T) :
    ∃ x ∈ T, x ≠ a ∧ ∃ y ∉ T, (K.induce {z : V | z ≠ r}).Adj x y := by
  let S : Set V := {w | (w = r ∧ b ∈ T) ∨ ∃ z ∈ T, z.val = w}
  have inS {w : {z : V | z ≠ r}} : w.val ∈ S ↔ w ∈ T := by
    constructor
    · rintro (⟨eq, _⟩ | ⟨z, hz, eq⟩)
      · exact (w.property eq).elim
      · exact Subtype.ext eq ▸ hz
    · exact fun h => Or.inr ⟨w, h, rfl⟩
  obtain ⟨i, hi, ia⟩ := inside
  obtain ⟨o, ho⟩ := outside
  obtain ⟨x, hx, xa, y, hy, xy⟩ := cut S (inS.mpr atT)
    ⟨i.val, inS.mpr hi, fun eq => ia (Subtype.ext eq)⟩ ⟨o.val, fun h => ho (inS.mp h)⟩
  have xr : x ≠ r := by
    rintro rfl
    have hb : b ∈ T := by
      rcases hx with h | ⟨z, _, eq⟩
      · exact h.2
      · exact (z.property eq).elim
    rcases root y xy with rfl | rfl
    · exact hy (inS.mpr atT)
    · exact hy (inS.mpr hb)
  have yr : y ≠ r := by
    rintro rfl
    rcases root x xy.symm with eq | eq
    · exact xa eq
    · have hb : b ∈ T := inS.mp (eq ▸ hx)
      exact hy (Or.inl ⟨rfl, hb⟩)
  let x' : {z : V | z ≠ r} := ⟨x,xr⟩
  let y' : {z : V | z ≠ r} := ⟨y,yr⟩
  exact ⟨x', inS.mp hx, fun eq => xa (congrArg Subtype.val eq), y',
    fun h => hy (inS.mpr h), xy⟩

/-- After deleting a and b, every remaining vertex is reachable from b's
unique exterior neighbour. The only cut condition used is the one at a. -/
theorem connected {a b v : V} (va : v ≠ a) (vb : v ≠ b)
    (right : ∀ x, K.Adj b x → x = a ∨ x = v)
    (cut : ∀ S : Set V, a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, K.Adj x y) :
    (K.induce {y : V | y ≠ a ∧ y ≠ b}).Connected := by
  let W := {y : V | y ≠ a ∧ y ≠ b}
  let L := K.induce W
  let u : W := ⟨v, va, vb⟩
  refine (connected_iff_exists_forall_reachable L).2 ⟨u, ?_⟩
  intro w
  by_contra no
  let S : Set V := {x | x = a ∨ x = b ∨ ∃ z : W, z.val = x ∧ L.Reachable u z}
  have ha : a ∈ S := Or.inl rfl
  have hb : b ∈ S := Or.inr (Or.inl rfl)
  have hv : v ∈ S := Or.inr (Or.inr ⟨u, rfl, Reachable.refl u⟩)
  have hw : w.val ∉ S := by
    rintro (eq | eq | ⟨z, eq, reach⟩)
    · exact w.property.1 eq
    · exact w.property.2 eq
    · exact no (Subtype.ext eq ▸ reach)
  obtain ⟨x, hx, xa, y, hy, xy⟩ := cut S ha ⟨v, hv, va⟩ ⟨w.val, hw⟩
  rcases (hx.resolve_left xa) with rfl | ⟨z, rfl, reach⟩
  · rcases right y xy with rfl | rfl
    · exact hy ha
    · exact hy hv
  · let t : W := ⟨y, fun eq => hy (eq ▸ ha), fun eq => hy (eq ▸ hb)⟩
    have edge : L.Adj z t := xy
    exact hy (Or.inr (Or.inr ⟨t, rfl, reach.trans edge.reachable⟩))

end W2TriangleDelete


namespace W2Triangle

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a b r u v : V}

/-- A path outside a triangle, attached at its two ends, gives two consecutive
cycle lengths. This also applies to a trivial path at a common neighbor. -/
theorem two_detours (p : G.Walk u v) (hp : p.IsPath)
    (ha : a ∉ p.support) (hb : b ∉ p.support) (hr : r ∉ p.support)
    (hau : G.Adj a u) (hvb : G.Adj v b)
    (hab : G.Adj a b) (har : G.Adj a r) (hrb : G.Adj r b) :
    (∃ c : G.Walk b b, c.IsCycle ∧ c.length = p.length + 3) ∧
    (∃ c : G.Walk b b, c.IsCycle ∧ c.length = p.length + 4) := by
  let q := Walk.cons hau (p.concat hvb)
  have hq : q.IsPath := by
    apply (Walk.cons_isPath_iff ..).2
    exact ⟨(Walk.concat_isPath_iff hvb).2 ⟨hp, hb⟩, by
      simp [Walk.support_concat, ha, hab.ne]⟩
  have hrq : r ∉ q.support := by
    simp [q, Walk.support_cons, Walk.support_concat, hr, har.ne.symm, hrb.ne]
  constructor
  · refine ⟨.cons hab.symm q, ?_, ?_⟩
    · apply Walk.isCycle_iff_isPath_tail_and_le_length.2
      exact ⟨by simpa [Walk.tail_cons] using hq, by simp [q, Walk.length_concat]⟩
    · simp [q, Walk.length_concat]
  · refine ⟨.cons hrb.symm (.cons har.symm q), ?_, ?_⟩
    · apply Walk.isCycle_iff_isPath_tail_and_le_length.2
      exact ⟨by simpa [Walk.tail_cons] using
        (Walk.cons_isPath_iff har.symm q).2 ⟨hq, hrq⟩, by simp [q, Walk.length_concat]⟩
    · simp [q, Walk.length_concat]

/-- A common external neighbor closes a square through the degree-two root. -/
theorem square_of_common (har : G.Adj a r) (hrb : G.Adj r b)
    (hab : G.Adj a b) {s : V} (has : G.Adj a s) (hsb : G.Adj s b)
    (hsr : s ≠ r) : ∃ c : G.Walk b b, c.IsCycle ∧ c.length = 4 := by
  simpa using (two_detours (G := G) (.nil : G.Walk s s) (by simp)
    (by simpa using has.ne) (by simpa using hsb.ne.symm) (by simpa using hsr.symm)
    has hsb hab har hrb).2

/-- Transport a path in any induced subgraph disjoint from the triangle. -/
theorem induced_two_detours (S : Set V) {u v : S} (p : (G.induce S).Walk u v)
    (hp : p.IsPath) (ha : a ∉ S) (hb : b ∉ S) (hr : r ∉ S)
    (hau : G.Adj a u) (hvb : G.Adj v b)
    (hab : G.Adj a b) (har : G.Adj a r) (hrb : G.Adj r b) :
    (∃ c : G.Walk b b, c.IsCycle ∧ c.length = p.length + 3) ∧
    (∃ c : G.Walk b b, c.IsCycle ∧ c.length = p.length + 4) := by
  let f : G.induce S ↪g G := Embedding.induce S
  have havoid (x : V) (hx : x ∉ S) : x ∉ (p.map f.toHom).support := by
    rw [Walk.support_map]
    intro h
    obtain ⟨y, _, hy⟩ := List.mem_map.mp h
    exact hx (hy ▸ y.property)
  simpa using two_detours (p.map f.toHom) (hp.map f.injective)
    (havoid a ha) (havoid b hb) (havoid r hr) hau hvb hab har hrb

end W2Triangle


open SimpleGraph

namespace W2Lift

variable {V : Type*} {G : SimpleGraph V}

lemma cycle_induce {S : Set V}
    (witness : ∃ (k : ℕ) (v : S) (c : (G.induce S).Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  obtain ⟨k, v, c, hk, hc, hl⟩ := witness
  let f : (G.induce S) ↪g G := Embedding.induce S
  exact ⟨k, v.val, c.map f.toHom, hk, hc.map f.injective, (c.length_map _).trans hl⟩

lemma close_avoiding_path {r a b : V} (ha : G.Adj r a) (hb : G.Adj r b)
    (hne : a ≠ b) (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support) :
    ∃ c : G.Walk r r, c.IsCycle ∧ c.length = p.length + 2 := by
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero (fun h => hne (p.eq_of_length_eq_zero h))
  refine ⟨.cons ha (p.concat hb.symm), ?_, ?_⟩
  · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · simpa [Walk.tail_cons] using (Walk.concat_isPath_iff hb.symm).mpr ⟨hp, hr⟩
    · simp only [Walk.length_cons, Walk.length_concat]
      omega
  · simp [Walk.length_concat]

lemma close_terminal_path {r : V} {a b : {v : V | v ≠ r}}
    (ha : G.Adj r a) (hb : G.Adj r b) (hne : a ≠ b)
    (p : (G.induce {v | v ≠ r}).Walk a b) (hp : p.IsPath) :
    ∃ c : G.Walk r r, c.IsCycle ∧ c.length = p.length + 2 := by
  let f : (G.induce {v | v ≠ r}) ↪g G := Embedding.induce _
  have havoid : r ∉ (p.map f.toHom).support := by
    rw [Walk.support_map]
    intro h
    obtain ⟨w, _, hw⟩ := List.mem_map.mp h
    exact w.property hw
  obtain ⟨w, hw, hl⟩ := close_avoiding_path ha hb (fun h => hne (Subtype.ext h))
    (p.map f.toHom) (hp.map f.injective) havoid
  exact ⟨w, hw, hl.trans (congrArg (· + 2) (p.length_map f.toHom))⟩

end W2Lift


namespace W2Boundary

open SimpleGraph

/-- Any component cut off from both terminals by removing one vertex of the
two-terminal graph would give the same vertex cut in the original graph. -/
lemma terminal_boundary {V : Type*} (G : SimpleGraph V) (r : V)
    (a b : {v : V | v ≠ r})
    (neighbors : ∀ x, G.Adj r x → x = a.val ∨ x = b.val)
    (cut : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    (z : {v : V | v ≠ r}) (T : Set {v : V | v ≠ r}) (zt : z ∈ T)
    (inside : ∃ x ∈ T, x ≠ z) (ha : a ∈ T → a = z) (hb : b ∈ T → b = z) :
    ∃ x ∈ T, x ≠ z ∧ ∃ y ∉ T, (G.induce {v | v ≠ r}).Adj x y := by
  let S : Set V := Subtype.val '' T
  have hout : r ∉ S := by
    rintro ⟨w, _, h⟩
    exact w.property h
  obtain ⟨u, hu, huz⟩ := inside
  obtain ⟨_, ⟨x, hx, rfl⟩, hxz, y, hy, e⟩ := cut z.val S ⟨z, zt, rfl⟩
    ⟨u.val, ⟨u, hu, rfl⟩, fun h => huz (Subtype.ext h)⟩ ⟨r, hout⟩
  have yr : y ≠ r := by
    rintro rfl
    rcases neighbors x e.symm with h | h
    · have eq : x = a := Subtype.ext h
      exact hxz (congrArg Subtype.val (eq.trans (ha (eq ▸ hx))))
    · have eq : x = b := Subtype.ext h
      exact hxz (congrArg Subtype.val (eq.trans (hb (eq ▸ hx))))
  let v : {v : V | v ≠ r} := ⟨y, yr⟩
  exact ⟨x, hx, fun h => hxz (congrArg Subtype.val h), v, fun h => hy ⟨v, h, rfl⟩, e⟩

end W2Boundary


namespace W2BipartShort

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If two points have two distinct common neighbors, the four vertices yield a square. -/
theorem square {x y j k : V} (hxy : x ≠ y) (hjk : j ≠ k)
    (hxj : G.Adj x j) (hyj : G.Adj y j) (hxk : G.Adj x k) (hyk : G.Adj y k) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  refine ⟨x, .cons hxj (.cons hyj.symm (.cons hyk (.cons hxk.symm .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨by simp [Walk.tail_cons, Walk.support_cons, hxj.ne.symm, hyj.ne.symm,
    hxy.symm, hjk, hyk.ne, hxk.ne.symm], by simp⟩

private theorem octagon {a b c d l n m k : V} {s : V → Bool}
    (ha : s a = true) (hb : s b = true) (hc : s c = true) (hd : s d = true)
    (hl : s l = false) (hn : s n = false) (hm : s m = false) (hk : s k = false)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hln : l ≠ n) (hlm : l ≠ m) (hlk : l ≠ k) (hnm : n ≠ m) (hnk : n ≠ k) (hmk : m ≠ k)
    (al : G.Adj a l) (bl : G.Adj b l) (bn : G.Adj b n) (cn : G.Adj c n)
    (cm : G.Adj c m) (dm : G.Adj d m) (dk : G.Adj d k) (ak : G.Adj a k) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨a, .cons al (.cons bl.symm (.cons bn (.cons cn.symm
    (.cons cm (.cons dm.symm (.cons dk (.cons ak.symm .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · apply Walk.IsPath.mk'
    change [l,b,n,c,m,d,k,a].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false]
    repeat' apply And.intro
    all_goals grind
  · simp

private theorem two_other [Fintype V] [DecidableRel G.Adj]
    {l o : V} (h : 3 ≤ G.degree l) (hlo : G.Adj l o) :
    ∃ a b, G.Adj a l ∧ G.Adj b l ∧ a ≠ o ∧ b ≠ o ∧ a ≠ b := by
  classical
  have ho : o ∈ G.neighborFinset l := (G.mem_neighborFinset _ _).2 hlo
  have hcard : 1 < ((G.neighborFinset l).erase o).card := by
    rw [Finset.card_erase_of_mem ho, card_neighborFinset_eq_degree]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hao, ha'⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbo, hb'⟩ := Finset.mem_erase.mp hb
  exact ⟨a, b, ((G.mem_neighborFinset _ _).1 ha').symm,
    ((G.mem_neighborFinset _ _).1 hb').symm, hao, hbo, hab⟩

/-- An incidence geometry with a full point-pair intersection property contains a square
or an octagon as soon as two lines through one point each carry three points. -/
theorem square_or_octagon_cross [Fintype V] [DecidableRel G.Adj]
    {o l m : V} (s : V → Bool)
    (hcolor : ∀ x y, G.Adj x y → s x ≠ s y)
    (hol : G.Adj o l) (hom : G.Adj o m) (hlm : l ≠ m)
    (hdegL : 3 ≤ G.degree l) (hdegM : 3 ≤ G.degree m)
    (hjoin : ∀ x y, G.Adj x l → G.Adj y m → x ≠ o → y ≠ o → x ≠ y →
      ∃ t, G.Adj x t ∧ G.Adj y t) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  classical
  by_cases sq : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4
  · obtain ⟨v, w, hw, n⟩ := sq
    exact ⟨v, w, hw, Or.inl n⟩
  have unique {x y j k : V} (hxy : x ≠ y)
      (hxj : G.Adj x j) (hyj : G.Adj y j) (hxk : G.Adj x k) (hyk : G.Adj y k) : j = k := by
    by_contra hjk
    exact sq (square hxy hjk hxj hyj hxk hyk)
  obtain ⟨a, b, al, bl, hao, hbo, hab⟩ := two_other hdegL hol.symm
  obtain ⟨c, d, cm, dm, hco, hdo, hcd⟩ := two_other hdegM hom.symm
  have cross {x : V} (hxo : x ≠ o) (xl : G.Adj x l) : ¬ G.Adj x m :=
    fun xm => hlm (unique hxo xl hol xm hom)
  have am := cross hao al
  have bm := cross hbo bl
  have cl : ¬ G.Adj c l := fun h => cross hco h cm
  have dl : ¬ G.Adj d l := fun h => cross hdo h dm
  have hac : a ≠ c := fun h => am (h ▸ cm)
  have had : a ≠ d := fun h => am (h ▸ dm)
  have hbc : b ≠ c := fun h => bm (h ▸ cm)
  have hbd : b ≠ d := fun h => bm (h ▸ dm)
  have same {x i : V} (xi : G.Adj x i) (oi : G.Adj o i) : s x = s o := by
    have hx := hcolor _ _ xi
    have ho := hcolor _ _ oi
    exact (show ∀ x y z : Bool, x ≠ z → y ≠ z → x = y from by decide) _ _ _ hx ho
  obtain ⟨n, bn, cn⟩ := hjoin b c bl cm hbo hco hbc
  obtain ⟨k, ak, dk⟩ := hjoin a d al dm hao hdo had
  have hln : l ≠ n := fun h => cl (h ▸ cn)
  have hlk : l ≠ k := fun h => dl (h ▸ dk)
  have hnm : n ≠ m := fun h => bm (h ▸ bn)
  have hmk : m ≠ k := fun h => am (h ▸ ak)
  have hnk : n ≠ k := fun h => hln (unique hab al bl (h ▸ ak) bn)
  let flag (x : V) : Bool := decide (s x = s o)
  have hn : s n ≠ s o := by
    rw [← same bl hol]
    exact (hcolor _ _ bn).symm
  have hk : s k ≠ s o := by
    rw [← same al hol]
    exact (hcolor _ _ ak).symm
  obtain ⟨v, w, hw, len⟩ := octagon (s := flag)
    (by simp [flag, same al hol]) (by simp [flag, same bl hol])
    (by simp [flag, same cm hom]) (by simp [flag, same dm hom])
    (by simp [flag, (hcolor _ _ hol).symm]) (by simp [flag, hn])
    (by simp [flag, (hcolor _ _ hom).symm]) (by simp [flag, hk])
    hab hac had hbc hbd hcd hln hlm hlk hnm hnk hmk al bl bn cn cm dm dk ak
  exact ⟨v, w, hw, Or.inr len⟩

/-- The common-neighbor property on the color class of one point suffices. -/
theorem square_or_octagon [Fintype V] [DecidableRel G.Adj]
    {o l m : V} (s : V → Bool) (hcolor : ∀ x y, G.Adj x y → s x ≠ s y)
    (hol : G.Adj o l) (hom : G.Adj o m) (hlm : l ≠ m)
    (hdegL : 3 ≤ G.degree l) (hdegM : 3 ≤ G.degree m)
    (hjoin : ∀ x y, s x = s o → s y = s o → x ≠ y → ∃ t, G.Adj x t ∧ G.Adj y t) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  apply square_or_octagon_cross s hcolor hol hom hlm hdegL hdegM
  intro x y xl ym _ _ hxy
  have same : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
  exact hjoin x y (same _ _ _ (hcolor _ _ xl) (hcolor _ _ hol))
    (same _ _ _ (hcolor _ _ ym) (hcolor _ _ hom)) hxy

/-- Two vertices of the same color linked by a short walk have a common neighbor. -/
theorem common_of_short {x y : V} (s : V → Bool)
    (sc : ∀ x y, G.Adj x y → s x ≠ s y)
    (hxy : x ≠ y) (hs : s x = s y) (p : G.Walk x y) (hp : p.length ≤ 3) :
    ∃ i, G.Adj x i ∧ G.Adj y i := by
  cases p with
  | nil => exact (hxy rfl).elim
  | cons h p =>
    cases p with
    | nil => exact (sc _ _ h hs).elim
    | cons j p =>
      cases p with
      | nil => exact ⟨_, h, j.symm⟩
      | cons k p =>
        cases p with
        | nil =>
          have odd : ∀ a b c d : Bool, a ≠ b → b ≠ c → c ≠ d → a ≠ d := by decide
          exact (odd _ _ _ _ (sc _ _ h) (sc _ _ j) (sc _ _ k) hs).elim
        | cons edge p =>
          simp only [Walk.length_cons] at hp
          omega

/-- Diameter at most three gives the single-color common-neighbor condition. -/
theorem bipartite_diameter_three [Fintype V] [DecidableRel G.Adj]
    {o l m : V} (hb : G.IsBipartite) (hol : G.Adj o l) (hom : G.Adj o m) (hlm : l ≠ m)
    (hdegL : 3 ≤ G.degree l) (hdegM : 3 ≤ G.degree m)
    (short : ∀ x y, ∃ p : G.Walk x y, p.length ≤ 3) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  obtain ⟨color⟩ := hb
  let s (z : V) := decide (color z = 0)
  have hcolor (x y : V) (h : G.Adj x y) : s x ≠ s y := by
    have faithful : ∀ i j : Fin 2, i ≠ j → decide (i = 0) ≠ decide (j = 0) := by decide
    exact faithful _ _ (color.valid h)
  apply square_or_octagon s hcolor hol hom hlm hdegL hdegM
  intro x y hx hy hxy
  obtain ⟨p, hp⟩ := short x y
  exact common_of_short s hcolor hxy (hx.trans hy.symm) p hp

/-- In the two-terminal case, both neighbors of a deficient terminal are cubic. -/
theorem two_terminal_diameter_three [Fintype V] [DecidableRel G.Adj]
    {a b : V} (hbip : G.IsBipartite) (hdeg : 2 ≤ G.degree a) (hab : ¬ G.Adj a b)
    (hrest : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (short : ∀ x y, ∃ p : G.Walk x y, p.length ≤ 3) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
  have two : 1 < (G.neighborFinset a).card := by
    rw [card_neighborFinset_eq_degree]
    exact hdeg
  obtain ⟨l, hl, m, hm, hlm⟩ := Finset.one_lt_card.mp two
  have al := (G.mem_neighborFinset _ _).1 hl
  have am := (G.mem_neighborFinset _ _).1 hm
  exact bipartite_diameter_three hbip al am hlm
    (hrest l al.ne.symm (fun h => hab (h ▸ al)))
    (hrest m am.ne.symm (fun h => hab (h ▸ am))) short

/-- Each terminal color contains two vertices at distance exactly four, with no common
neighbor. The spanning four-walk can be taken through the terminal of that color. -/
theorem both_colors_distance_four [Fintype V] [DecidableRel G.Adj]
    {a b : V} (c : V → Fin 2) (proper : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y)
    (colors : c a ≠ c b) (ha : 2 ≤ G.degree a) (hb : 2 ≤ G.degree b)
    (hab : ¬ G.Adj a b) (hcubic : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (free : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) :
    ∀ i : Fin 2, ∃ x y, c x = i ∧ c y = i ∧ x ≠ y ∧
      (∀ t, G.Adj x t → ¬ G.Adj y t) ∧ G.dist x y = 4 := by
  classical
  let s (x : V) := decide (c x = 0)
  have sc (x y : V) (h : G.Adj x y) : s x ≠ s y := by
    have f : ∀ i j : Fin 2, i ≠ j → decide (i = 0) ≠ decide (j = 0) := by decide
    exact f _ _ (proper h)
  have fork (o : V) (ho : 2 ≤ G.degree o) (hn : ∀ z, G.Adj o z → 3 ≤ G.degree z) :
      ∃ x y, c x = c o ∧ c y = c o ∧ x ≠ y ∧
        (∀ t, G.Adj x t → ¬ G.Adj y t) ∧ G.dist x y = 4 := by
    have two : 1 < (G.neighborFinset o).card := by rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨l, hl, m, hm, hlm⟩ := Finset.one_lt_card.mp two
    have ol := (G.mem_neighborFinset _ _).1 hl
    have om := (G.mem_neighborFinset _ _).1 hm
    have miss : ¬ ∀ x y, G.Adj x l → G.Adj y m → x ≠ o → y ≠ o → x ≠ y →
        ∃ t, G.Adj x t ∧ G.Adj y t :=
      fun h => free (square_or_octagon_cross s sc ol om hlm (hn _ ol) (hn _ om) h)
    push Not at miss
    obtain ⟨x, y, xl, ym, _, _, hxy, none⟩ := miss
    have same : ∀ i j k : Fin 2, i ≠ k → j ≠ k → i = j := by decide
    have hx := same _ _ _ (proper xl) (proper ol)
    have hy := same _ _ _ (proper ym) (proper om)
    let w : G.Walk x y := .cons xl (.cons ol.symm (.cons om (.cons ym.symm .nil)))
    have upper : G.dist x y ≤ 4 := G.dist_le w
    refine ⟨x, y, hx, hy, hxy, none, upper.antisymm ?_⟩
    by_contra! low
    obtain ⟨p, hp⟩ := w.reachable.exists_walk_length_eq_dist
    have cs : s x = s y := by simp only [s, hx, hy]
    obtain ⟨z, xz, yz⟩ := common_of_short s sc hxy cs p (by omega)
    exact none z xz yz
  intro i
  have dichotomy : ∀ u v i : Fin 2, u ≠ v → u = i ∨ v = i := by decide
  rcases dichotomy _ _ i colors with hi | hi
  · rw [← hi]
    exact fork a ha (fun z az => hcubic z az.ne.symm (fun e => hab (e ▸ az)))
  · rw [← hi]
    exact fork b hb (fun z bz => hcubic z (fun e => hab (e ▸ bz.symm)) bz.ne.symm)

end W2BipartShort


namespace W2Bridge

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem color_partition (c : V → Fin 2)
    (hc : ∀ ⦃z t⦄, G.Adj z t → c z ≠ c t) :
    G.IsBipartiteWith ((univ.filter (fun z => c z = 0) : Finset V) : Set V)
      ((univ.filter (fun z => c z = 1) : Finset V) : Set V) := by
  constructor
  · rw [Set.disjoint_left]
    simp
    omega
  · intro z t zt
    have h := hc zt
    simp
    omega

/-- In a bipartite graph with two units of deficiency from degree three, the
two units lie in opposite colors and the two sides have equal order. The
hypothesis permits both deficiencies to be at a single vertex. -/
theorem two_units {a x : V} (c : V → Fin 2)
    (hc : ∀ ⦃z t⦄, G.Adj z t → c z ≠ c t)
    (deg : ∀ z, G.degree z + (if z = a then 1 else 0) + (if z = x then 1 else 0) = 3) :
    (univ.filter (fun z => c z = 0)).card = (univ.filter (fun z => c z = 1)).card ∧
      c x ≠ c a := by
  classical
  let U := univ.filter (fun z => c z = 0)
  let T := univ.filter (fun z => c z = 1)
  have bip : G.IsBipartiteWith (↑U) (↑T) := color_partition G c hc
  have count (F : Finset V) :
      (∑ z ∈ F, G.degree z) + (if a ∈ F then 1 else 0) + (if x ∈ F then 1 else 0) =
        3 * F.card := by
    have h := congrArg (fun f : V → ℕ => ∑ z ∈ F, f z) (funext deg)
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using h
  have hU := count U
  have hT := count T
  have eqdeg := SimpleGraph.isBipartiteWith_sum_degrees_eq bip
  rw [eqdeg] at hU
  change U.card = T.card ∧ c x ≠ c a
  have hu (v : V) : v ∈ U ↔ c v = 0 := by simp [U]
  have ht (v : V) : v ∈ T ↔ c v = 1 := by simp [T]
  simp only [hu, ht] at hU hT
  have ca : c a = 0 ∨ c a = 1 := by omega
  have cx : c x = 0 ∨ c x = 1 := by omega
  rcases ca with ca | ca <;> rcases cx with cx | cx <;>
    simp [ca, cx] at hU hT ⊢ <;> omega

/-- In the shore with a unique exiting edge, a vertex loses exactly one
neighbor precisely when it is the internal end of that edge. -/
theorem sole_crossing_degree (S : Set V) [DecidablePred (· ∈ S)] {x y : V}
    (_hx : x ∈ S) (hy : y ∉ S) (edge : G.Adj x y)
    (only : ∀ z ∈ S, ∀ t ∉ S, G.Adj z t → z = x ∧ t = y) (z : S) :
    (G.induce S).degree z + (if z.val = x then 1 else 0) = G.degree z.val := by
  classical
  by_cases hzx : z.val = x
  · have hmap := G.map_neighborFinset_induce z
    have hinter : G.neighborFinset z.val ∩ S.toFinset = (G.neighborFinset z.val).erase y := by
      ext t
      simp only [mem_inter, G.mem_neighborFinset, Set.mem_toFinset, mem_erase]
      constructor
      · rintro ⟨zt, ts⟩
        exact ⟨fun h => hy (h ▸ ts), zt⟩
      · rintro ⟨hty, zt⟩
        exact ⟨zt, by by_contra h; exact hty (only z z.property t h zt).2⟩
    have hm : y ∈ G.neighborFinset z.val := (G.mem_neighborFinset _ _).2 (hzx ▸ edge)
    rw [hinter] at hmap
    have h := congrArg Finset.card hmap
    simp only [card_map, card_erase_of_mem hm, card_neighborFinset_eq_degree] at h
    have hpos : 0 < G.degree z.val := (G.degree_pos_iff_exists_adj _).2 ⟨y, hzx ▸ edge⟩
    simp [hzx] at hpos h ⊢
    omega
  · have hsub : G.neighborSet z.val ⊆ S := by
      intro t zt
      by_contra h
      exact hzx (only z z.property t h zt).1
    simp [hzx, degree_induce_of_neighborSet_subset hsub]


end W2Bridge


open SimpleGraph

namespace W2Regular

/-- Deleting a bridge from a cubic bipartite graph would leave exactly one
unit of degree deficiency on either shore, impossible in a bipartite graph. -/
lemma bridgeless {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (c : V → Fin 2) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (reg : ∀ z, F.degree z = 3) {a b : V} (ab : F.Adj a b) : ¬ F.IsBridge s(a,b) := by
  classical
  intro bridge
  let Q := F.deleteEdges {s(a,b)}
  let S : Set V := {v | Q.Reachable a v}
  have ha : a ∈ S := Reachable.refl a
  have hb : b ∉ S := isBridge_iff.mp bridge
  have only (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) (e : F.Adj x y) : x = a ∧ y = b := by
    have eq : s(x,y) = s(a,b) := by
      by_contra h
      have edge : Q.Adj x y := (deleteEdges_adj).mpr ⟨e, fun hm => h hm⟩
      exact hy (Reachable.trans hx edge.reachable)
    rcases Sym2.eq_iff.mp eq with h | ⟨h, _⟩
    · exact h
    · exact (hb (h ▸ hx)).elim
  let A : S := ⟨a, ha⟩
  have degrees (x : S) := W2Bridge.sole_crossing_degree F S ha hb ab only x
  have one : (F.induce S).degree A = 2 := by
    have h := degrees A
    simp [A, reg] at h
    omega
  have rest (x : S) (hne : x ≠ A) : (F.induce S).degree x = 3 := by
    have h := degrees x
    simpa [show x.val ≠ a from fun eq => hne (Subtype.ext eq), reg] using h
  apply W2Balance.not_bipartite_one_defect (F.induce S) A one rest
  exact ⟨⟨fun x => c x.val, fun e => hc e⟩⟩

end W2Regular


namespace W2Bounds

open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V}

/-- If two points have two distinct common neighbors, the four vertices yield a square. -/
private theorem square {x y j k : V} (hxy : x ≠ y) (hjk : j ≠ k)
    (hxj : G.Adj x j) (hyj : G.Adj y j) (hxk : G.Adj x k) (hyk : G.Adj y k) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  refine ⟨x, .cons hxj (.cons hyj.symm (.cons hyk (.cons hxk.symm .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨by simp [Walk.tail_cons, Walk.support_cons, hxj.ne.symm, hyj.ne.symm,
    hxy.symm, hjk, hyk.ne, hxk.ne.symm], by simp⟩

private theorem octagon {a b c d l n m k : V} {s : V → Fin 2}
    (hb : s b = s a) (hc : s c = s a) (hd : s d = s a)
    (hl : s l ≠ s a) (hn : s n ≠ s a) (hm : s m ≠ s a) (hk : s k ≠ s a)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hln : l ≠ n) (hlm : l ≠ m) (hlk : l ≠ k) (hnm : n ≠ m) (hnk : n ≠ k) (hmk : m ≠ k)
    (al : G.Adj a l) (bl : G.Adj b l) (bn : G.Adj b n) (cn : G.Adj c n)
    (cm : G.Adj c m) (dm : G.Adj d m) (dk : G.Adj d k) (ak : G.Adj a k) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨a, .cons al (.cons bl.symm (.cons bn (.cons cn.symm
    (.cons cm (.cons dm.symm (.cons dk (.cons ak.symm .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · apply Walk.IsPath.mk'
    change [l,b,n,c,m,d,k,a].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false]
    repeat' apply And.intro
    all_goals grind
  · simp


variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem fields {x y i j : V}
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (xy : x ≠ y) (xi : G.Adj x i) (yi : G.Adj y i) (xj : G.Adj x j) (yj : G.Adj y j) :
    i = j := by
  by_contra ij
  exact no4 (square xy ij xi yi xj yj)

/-- At most two interior points can serve as the middle of a simple four-step
path between fixed endpoints in a subcubic bipartite graph avoiding squares
and octagons. In the incidence grid all choices lie in one row or one column. -/
theorem four_step_mids {a z : V} (az : a ≠ z) (S : Finset V)
    (s : V → Fin 2) (color : ∀ ⦃a b⦄, G.Adj a b → s a ≠ s b)
    (maxDeg : ∀ x, G.degree x ≤ 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (no8 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8)
    (mid : ∀ x ∈ S, a ≠ x ∧ z ≠ x ∧ ∃ l m, l ≠ m ∧ G.Adj a l ∧ G.Adj x l ∧
      G.Adj x m ∧ G.Adj z m) : S.card ≤ 2 := by
  classical
  by_cases empty : S = ∅
  · simp [empty]
  have live : S.Nonempty := nonempty_iff_ne_empty.mpr empty
  obtain ⟨o, ho⟩ := live
  choose ax zx l m lm al xl xm zm using mid
  have pair (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
      l x hx = l y hy ∨ m x hx = m y hy := by
    by_contra! bad
    obtain ⟨ll, mm⟩ := bad
    have xy : x ≠ y := by rintro rfl; exact ll rfl
    have cross (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) : l i hi ≠ m j hj := by
      intro eq
      exact lm i hi (fields no4 (zx i hi).symm (xl i hi) (eq ▸ zm j hj) (xm i hi) (zm i hi))
    have points (i : V) (hi : i ∈ S) : s i = s a := by
      have h := color (xl i hi)
      have h' := color (al i hi)
      omega
    have sz : s z = s a := by
      have h := color (zm x hx)
      have h' := color (xm x hx)
      have h'' := points x hx
      omega
    have side (i : V) (hi : i ∈ S) : s (m i hi) ≠ s a := by
      rw [← sz]; exact (color (zm i hi)).symm
    apply no8
    exact octagon (points x hx) sz (points y hy) (color (al x hx)).symm (side x hx)
      (side y hy) (color (al y hy)).symm (ax x hx) az (ax y hy) (zx x hx).symm xy (zx y hy)
      (lm x hx) (cross x hx y hy) ll mm (cross y hy x hx).symm (lm y hy).symm
      (al x hx) (xl x hx) (xm x hx) (zm x hx) (zm y hy) (xm y hy) (xl y hy) (al y hy)
  have cap (t e : V) (edge : G.Adj e t) (all : ∀ i ∈ S, i ≠ e ∧ G.Adj i t) :
      S.card ≤ 2 := by
    have bound := Finset.card_le_card (show S ⊆ (G.neighborFinset t).erase e by
      intro i hi
      exact Finset.mem_erase.mpr ⟨(all i hi).1, (G.mem_neighborFinset _ _).2 (all i hi).2.symm⟩)
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset t e).2 edge.symm), card_neighborFinset_eq_degree] at bound
    have deg := maxDeg t
    omega
  by_cases first : ∀ i (hi : i ∈ S), l i hi = l o ho
  · exact cap _ _ (al o ho) fun i hi => ⟨(ax i hi).symm, first i hi ▸ xl i hi⟩
  · push Not at first
    obtain ⟨j, hj, diff⟩ := first
    have same := (pair j hj o ho).resolve_left diff
    apply cap _ _ (zm o ho)
    intro i hi
    refine ⟨(zx i hi).symm, ?_⟩
    have eq : m i hi = m o ho := by
      rcases pair i hi o ho with row | col
      · exact ((pair i hi j hj).resolve_left (fun h => diff (h.symm.trans row))).trans same
      · exact col
    exact eq ▸ xm i hi

private theorem endpoint_mem {x u v : V} : (u, v) ∈ ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)) ↔
    u ≠ x ∧ v ≠ x ∧ ∃ l m, l ≠ m ∧ G.Adj x l ∧ G.Adj u l ∧ G.Adj x m ∧ G.Adj v m := by
  simp only [mem_biUnion, Prod.exists, mem_offDiag, mem_neighborFinset,
    mem_product, mem_erase]
  constructor
  · rintro ⟨l, m, ⟨xl,xm,lm⟩, ⟨ux,lu⟩, vx,mv⟩
    exact ⟨ux,vx,l,m,lm,xl,lu.symm,xm,mv.symm⟩
  · rintro ⟨ux,vx,l,m,lm,xl,ul,xm,vm⟩
    exact ⟨l,m,⟨xl,xm,lm⟩,⟨ux,ul.symm⟩,vx,vm.symm⟩

private theorem pair_count (x : V)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4) :
    ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card = ∑ ij ∈ (G.neighborFinset x).offDiag,
      (G.degree ij.1 - 1) * (G.degree ij.2 - 1) := by
  rw [card_biUnion]
  · apply sum_congr rfl
    rintro ⟨i,j⟩ hj
    obtain ⟨xi,xj,_⟩ := mem_offDiag.mp hj
    have mem (l : V) (hl : l ∈ G.neighborFinset x) : x ∈ G.neighborFinset l :=
      (G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hl).symm
    rw [Finset.card_product, card_erase_of_mem (mem i xi), card_erase_of_mem (mem j xj),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq diff
    obtain ⟨xi,xj,_⟩ := mem_offDiag.mp hp
    obtain ⟨xk,xl,_⟩ := mem_offDiag.mp hq
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ h₁ h₂
    simp only [mem_product, mem_erase, mem_neighborFinset] at h₁ h₂
    simp only [mem_neighborFinset] at xi xj xk xl
    have ik := fields no4 h₁.1.1.symm xi h₁.1.2.symm xk h₂.1.2.symm
    have jl := fields no4 h₁.2.1.symm xj h₁.2.2.symm xl h₂.2.2.symm
    exact diff (Prod.ext ik jl)

/-- Among the walks with an endpoint at a fixed degree-two vertex there are at
most sixteen in either orientation. -/
private theorem terminal_budget {a : V} (da : G.degree a = 2) (S : Finset V)
    (maxDeg : ∀ x, G.degree x ≤ 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4) :
    let P (x : V) := (G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)
    (∑ x ∈ S, ((P x).filter fun p => p.1 = a ∨ p.2 = a).card) ≤ 32 := by
  classical
  let P (x : V) := (G.neighborFinset x).offDiag.biUnion fun ij =>
    ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)
  let T := (G.neighborFinset a).biUnion fun l => (G.neighborFinset l).erase a
  have eraseBound {y z : V} (e : G.Adj y z) : ((G.neighborFinset y).erase z).card ≤ 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 e), card_neighborFinset_eq_degree]
    have := maxDeg y
    omega
  have boundT : T.card ≤ 4 := calc
    _ ≤ ∑ l ∈ G.neighborFinset a, ((G.neighborFinset l).erase a).card := card_biUnion_le
    _ ≤ ∑ _l ∈ G.neighborFinset a, 2 :=
      sum_le_sum fun l h => eraseBound ((G.mem_neighborFinset _ _).1 h).symm
    _ = _ := by simp [card_neighborFinset_eq_degree, da]
  have row (x : V) : ((P x).filter fun p => p.1 = a).card ≤ if x ∈ T then 4 else 0 := by
    by_cases hx : x ∈ T
    · rw [if_pos hx]
      obtain ⟨l, hal, hxl⟩ := mem_biUnion.mp hx
      obtain ⟨xa,xl⟩ := mem_erase.mp hxl
      have al := (G.mem_neighborFinset _ _).1 hal
      have lx := (G.mem_neighborFinset _ _).1 xl
      let Z := ((G.neighborFinset x).erase l).biUnion fun m => (G.neighborFinset m).erase x
      have boundZ : Z.card ≤ 4 := calc
        _ ≤ ∑ m ∈ (G.neighborFinset x).erase l, ((G.neighborFinset m).erase x).card := card_biUnion_le
        _ ≤ ∑ _m ∈ (G.neighborFinset x).erase l, 2 := sum_le_sum fun m hm =>
          eraseBound ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hm)).symm
        _ ≤ _ := by simp only [sum_const, smul_eq_mul]; have := eraseBound lx.symm; omega
      have inc : ((P x).filter fun p => p.1 = a) ⊆ ({a} : Finset V) ×ˢ Z := by
        rintro ⟨y,z⟩ hy
        obtain ⟨py, eq⟩ := mem_filter.mp hy
        change y = a at eq
        subst y
        obtain ⟨_,zx,l',m,lm,xl',al',xm,zm⟩ := endpoint_mem.mp py
        have eq := fields no4 xa lx.symm al xl' al'
        exact mem_product.mpr ⟨by simp, mem_biUnion.mpr ⟨m,
          mem_erase.mpr ⟨fun h => lm (eq.symm.trans h.symm), (G.mem_neighborFinset _ _).2 xm⟩,
          mem_erase.mpr ⟨zx,(G.mem_neighborFinset _ _).2 zm.symm⟩⟩⟩
      simpa using (Finset.card_le_card inc).trans (show (({a} : Finset V) ×ˢ Z).card ≤ 4 by
        simpa using boundZ)
    · rw [if_neg hx]
      apply Nat.le_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨y,z⟩ hy
      obtain ⟨p, e⟩ := mem_filter.mp hy
      change y = a at e
      subst y
      obtain ⟨ax,_,l,_,_,xl,al,_,_⟩ := endpoint_mem.mp p
      exact hx (mem_biUnion.mpr ⟨l,(G.mem_neighborFinset _ _).2 al,
        mem_erase.mpr ⟨ax.symm,(G.mem_neighborFinset _ _).2 xl.symm⟩⟩)
  have reverse (x y z : V) (p : (y,z) ∈ P x) : (z,y) ∈ P x := by
    obtain ⟨yx,zx,l,m,lm,xl,yl,xm,zm⟩ := endpoint_mem.mp p
    exact endpoint_mem.mpr ⟨zx,yx,m,l,lm.symm,xm,zm,xl,yl⟩
  have total (x : V) : ((P x).filter fun p => p.1 = a ∨ p.2 = a).card ≤
      (if x ∈ T then 8 else 0) := by
    let A := (P x).filter fun p => p.1 = a
    let B := (P x).filter fun p => p.2 = a
    have rev : B.card ≤ A.card := by
      apply Finset.card_le_card_of_injOn Prod.swap
      · rintro ⟨i,j⟩ hp
        exact mem_filter.mpr ⟨reverse _ _ _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
      · exact Prod.swap_injective.injOn
    have split : ((P x).filter fun p => p.1 = a ∨ p.2 = a) = A ∪ B := by
      ext p; simp [A, B]; tauto
    rw [split]
    have one := row x
    change A.card ≤ _ at one
    have both := card_union_le A B
    split_ifs at * <;> omega
  change (∑ x ∈ S, ((P x).filter fun p => p.1 = a ∨ p.2 = a).card) ≤ 32
  calc
    _ ≤ ∑ x ∈ S, (if x ∈ T then 8 else 0) := sum_le_sum fun x _ => total x
    _ = ((S.filter fun x => x ∈ T).card) * 8 := by rw [← sum_filter]; simp
    _ ≤ _ := by
      have h := card_le_card (show (S.filter fun x => x ∈ T) ⊆ T from fun _ h => (mem_filter.mp h).2)
      omega

private theorem path_budget (s : V → Fin 2) (d : Fin 2) {t : V} (dt : G.degree t = 2)
    (color : ∀ ⦃a b⦄, G.Adj a b → s a ≠ s b)
    (maxDeg : ∀ x, G.degree x ≤ 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (no8 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8) :
    let S := univ.filter fun x => s x = d
    (∑ x ∈ S, ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card) ≤ (S.erase t).offDiag.card * 2 + 32 := by
  classical
  let S := univ.filter fun x => s x = d
  let P (x : V) := (G.neighborFinset x).offDiag.biUnion fun ij =>
    ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)
  let E := (S.erase t).offDiag
  have sub (x : V) (hx : x ∈ S) : P x ⊆ S.offDiag := by
    rintro ⟨a,z⟩ h
    obtain ⟨ax, zx, l, m, lm, xl, al, xm, zm⟩ := endpoint_mem.mp h
    have sx : s x = d := (mem_filter.mp hx).2
    have sa : s a = d := by have := color al; have := color xl; omega
    have sz : s z = d := by have := color zm; have := color xm; omega
    refine mem_offDiag.mpr ⟨by simp [S, sa], by simp [S, sz], ?_⟩
    change a ≠ z
    rintro rfl
    exact lm (fields no4 ax al xl zm xm)
  have localBound (x : V) (hx : x ∈ S) : (P x).card ≤
      (∑ p ∈ E, if p ∈ P x then 1 else 0) + ((P x).filter fun p => p.1 = t ∨ p.2 = t).card := by
    rw [Finset.sum_boole]
    let A := E.filter fun p => p ∈ P x
    let B := (P x).filter fun p => p.1 = t ∨ p.2 = t
    have inc : P x ⊆ A ∪ B := by
      intro p hp
      by_cases endT : p.1 = t ∨ p.2 = t
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,endT⟩)
      · obtain ⟨i,j,ij⟩ := mem_offDiag.mp (sub x hx hp)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr
          ⟨mem_erase.mpr ⟨fun h => endT (.inl h),i⟩,
           mem_erase.mpr ⟨fun h => endT (.inr h),j⟩,ij⟩,hp⟩)
    exact (card_le_card inc).trans (card_union_le A B)
  have each (p : V × V) (hp : p ∈ E) : (∑ x ∈ S, if p ∈ P x then 1 else 0) ≤ 2 := by
    obtain ⟨a,z⟩ := p
    rw [Finset.sum_boole]
    apply four_step_mids (mem_offDiag.mp hp).2.2 _ s color maxDeg no4 no8
    intro x hx
    obtain ⟨ax,zx,l,m,lm,xl,al,xm,zm⟩ := endpoint_mem.mp (mem_filter.mp hx).2
    exact ⟨ax,zx,l,m,lm,al,xl,xm,zm⟩
  have coreBound : (∑ x ∈ S, ∑ p ∈ E, if p ∈ P x then 1 else 0) ≤ E.card * 2 := calc
    _ = ∑ p ∈ E, ∑ x ∈ S, if p ∈ P x then 1 else 0 := sum_comm
    _ ≤ ∑ _p ∈ E, 2 := sum_le_sum each
    _ = _ := by simp
  have tailBound := terminal_budget dt S maxDeg no4
  change (∑ x ∈ S, ((P x).filter fun p => p.1 = t ∨ p.2 = t).card) ≤ 32 at tailBound
  have combine := sum_le_sum localBound
  rw [sum_add_distrib] at combine
  change (∑ x ∈ S, (P x).card) ≤ E.card * 2 + 32
  omega

private theorem endpoint_weights {a b : V} (s : V → Fin 2)
    (color : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (opposite : s a ≠ s b)
    (da : G.degree a = 2) (db : G.degree b = 2) (far : ¬ G.Adj a b)
    (cubic : ∀ x, x ≠ a → x ≠ b → G.degree x = 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (x : V) (same : s x = s a) :
    ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card + (if x = a then 16 else 0) +
      (if G.Adj x b then 8 else 0) = 24 := by
  classical
  have xb : x ≠ b := fun eq => opposite (same.symm.trans (congrArg s eq))
  have full (i : V) (hi : i ∈ G.neighborFinset x) (ib : i ≠ b) : G.degree i = 3 := by
    apply cubic i _ ib
    intro eq
    exact color ((G.mem_neighborFinset _ _).1 hi) (same.trans (congrArg s eq).symm)
  rw [pair_count x no4]
  by_cases reach : G.Adj x b
  · have xa : x ≠ a := fun eq => far (eq ▸ reach)
    have d3 := cubic x xa xb
    have near := (G.mem_neighborFinset _ _).2 reach
    have count : ((G.neighborFinset x).erase b).card = 2 := by
      rw [card_erase_of_mem near, card_neighborFinset_eq_degree, d3]
    obtain ⟨i,j,ij,rem⟩ := card_eq_two.mp count
    have memi : i ∈ (G.neighborFinset x).erase b := by rw [rem]; simp
    have memj : j ∈ (G.neighborFinset x).erase b := by rw [rem]; simp
    obtain ⟨ib, hi⟩ := mem_erase.mp memi
    obtain ⟨jb, hj⟩ := mem_erase.mp memj
    have di := full i hi ib
    have dj := full j hj jb
    let N := G.neighborFinset x
    have list : N = {b,i,j} := by rw [← rem, insert_erase near]
    have off : N.offDiag = (N ×ˢ N).filter fun p : V × V => p.1 ≠ p.2 := by ext; simp [and_assoc]
    change (∑ p ∈ N.offDiag, _) + _ + _ = _
    rw [off, sum_filter, sum_product, list]
    simp [di, dj, db, reach, xa, ij, ib, jb, Ne.symm ij, Ne.symm ib, Ne.symm jb]
  · have allDeg (i : V) (hi : i ∈ G.neighborFinset x) : G.degree i = 3 :=
      full i hi (fun eq => reach (eq ▸ (G.mem_neighborFinset _ _).1 hi))
    have flat : ∀ p ∈ (G.neighborFinset x).offDiag,
        (G.degree p.1 - 1) * (G.degree p.2 - 1) = 4 := by
      intro p hp
      obtain ⟨hi, hj, _⟩ := mem_offDiag.mp hp
      rw [allDeg _ hi, allDeg _ hj]
    rw [sum_congr rfl flat]
    by_cases xa : x = a
    · subst x; simp [offDiag_card, card_neighborFinset_eq_degree, da, far]
    · simp [offDiag_card, card_neighborFinset_eq_degree, cubic x xa xb, xa, reach]

/-- Each colour class has at least thirteen vertices. -/
theorem thirteen {a b : V} (s : V → Fin 2)
    (color : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (opposite : s a ≠ s b)
    (da : G.degree a = 2) (db : G.degree b = 2) (far : ¬ G.Adj a b)
    (cubic : ∀ x, x ≠ a → x ≠ b → G.degree x = 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (no8 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8) :
    13 ≤ (univ.filter fun x => s x = s a).card := by
  classical
  let S := univ.filter fun x => s x = s a
  have maxDeg (x : V) : G.degree x ≤ 3 := by
    by_cases xa : x = a
    · subst x; omega
    by_cases xb : x = b
    · subst x; omega
    simp [cubic x xa xb]
  have sa : a ∈ S := by simp [S]
  have adjacent : S.filter (fun x => G.Adj x b) = G.neighborFinset b := by
    ext x
    simp only [S, mem_filter, mem_univ, true_and, mem_neighborFinset]
    constructor
    · exact fun h => h.2.symm
    · intro h
      exact ⟨by have h' := color h; omega,h.symm⟩
  have aux1 : (∑ x ∈ S, if x = a then 16 else 0) = 16 := by simp [sa]
  have aux2 : (∑ x ∈ S, if G.Adj x b then 8 else 0) = 16 := by
    rw [← Finset.sum_filter, adjacent]
    simp [card_neighborFinset_eq_degree, db]
  have sumW := Finset.sum_congr (s₂ := S) rfl (fun x hx =>
    endpoint_weights s color opposite da db far cubic no4 x ((mem_filter.mp hx).2))
  simp only [Finset.sum_add_distrib, aux1, aux2, Finset.sum_const, smul_eq_mul] at sumW
  have bound := path_budget s (s a) da color maxDeg no4 no8
  change (∑ x ∈ S, ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card) ≤ (S.erase a).offDiag.card * 2 + 32 at bound
  rw [offDiag_card, card_erase_of_mem sa] at bound
  have inc : G.neighborFinset b ⊆ S.erase a := by
    intro v hv
    have ev := (G.mem_neighborFinset _ _).1 hv
    exact mem_erase.mpr ⟨fun eq => far (eq ▸ ev.symm),
      (mem_filter.mp (show v ∈ S.filter (fun x => G.Adj x b) by rwa [adjacent])).1⟩
  have small := card_le_card inc
  rw [card_neighborFinset_eq_degree, db, card_erase_of_mem sa] at small
  change 13 ≤ S.card
  by_contra! bad
  let n := S.card
  change 2 ≤ n - 1 at small
  change n < 13 at bad
  change _ = n * 24 at sumW
  change _ ≤ ((n - 1) * (n - 1) - (n - 1)) * 2 + 32 at bound
  interval_cases n <;> omega


end W2Bounds


namespace W2DistFive

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a connected bipartite subcubic graph where a vertex `a` has degree 2 and
the opposite colour class has at least 11 vertices, some vertex of the opposite
colour lies at distance at least 5 from `a`. -/
theorem exists_dist_ge_five {a : V} (conn : G.Connected)
    (c : V → Fin 2) (hc : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y)
    (da : G.degree a = 2) (maxDeg : ∀ x, G.degree x ≤ 3)
    (large : 11 ≤ (univ.filter fun y => c y ≠ c a).card) :
    ∃ y : V, c y ≠ c a ∧ 5 ≤ G.dist a y := by
  classical
  let N1 := G.neighborFinset a
  let N3 := N1.biUnion fun u =>
    ((G.neighborFinset u).erase a).biUnion fun v => (G.neighborFinset v).erase u
  have eraseBound {x z : V} (h : G.Adj x z) : ((G.neighborFinset x).erase z).card ≤ 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 h), card_neighborFinset_eq_degree]
    have := maxDeg x
    omega
  have cardN1 : N1.card = 2 := by rw [card_neighborFinset_eq_degree, da]
  have cardN3 : N3.card ≤ 8 := calc
    N3.card ≤ ∑ u ∈ N1, (((G.neighborFinset u).erase a).biUnion fun v => (G.neighborFinset v).erase u).card :=
      card_biUnion_le
    _ ≤ ∑ u ∈ N1, ∑ v ∈ (G.neighborFinset u).erase a, ((G.neighborFinset v).erase u).card :=
      sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ u ∈ N1, ∑ _v ∈ (G.neighborFinset u).erase a, 2 := by
      refine sum_le_sum fun u _ => sum_le_sum fun v hv => ?_
      exact eraseBound ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hv)).symm
    _ ≤ ∑ _u ∈ N1, 4 := by
      refine sum_le_sum fun u hu => ?_
      simp only [sum_const, smul_eq_mul]
      have := eraseBound ((G.mem_neighborFinset _ _).1 hu).symm
      omega
    _ = 8 := by simp [cardN1]
  have cardU : (N1 ∪ N3).card ≤ 10 := (card_union_le N1 N3).trans (by omega)
  let T := univ.filter fun y => c y ≠ c a
  have hne : (T \ (N1 ∪ N3)).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter T (N1 ∪ N3)
    have hinter : (T ∩ (N1 ∪ N3)).card ≤ (N1 ∪ N3).card := Finset.card_le_card inter_subset_right
    have hT : 11 ≤ T.card := large
    omega
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hyT, hyU⟩ := mem_sdiff.mp hy
  have hcy : c y ≠ c a := (mem_filter.mp hyT).2
  have notN1 : y ∉ N1 := fun h => hyU (mem_union_left _ h)
  have notN3 : y ∉ N3 := fun h => hyU (mem_union_right _ h)
  refine ⟨y, hcy, ?_⟩
  obtain ⟨p, hp⟩ := (conn a y).exists_walk_length_eq_dist
  rw [← hp]
  cases p with
  | nil => exact (hcy rfl).elim
  | cons h1 p1 =>
    cases p1 with
    | nil => exact (notN1 ((G.mem_neighborFinset _ _).2 h1)).elim
    | cons h2 p2 =>
      cases p2 with
      | nil =>
        have c1 := hc h1; have c2 := hc h2
        omega
      | cons h3 p3 =>
        cases p3 with
        | nil =>
          rename_i u v
          by_cases hva : v = a
          · subst hva
            exact (notN1 ((G.mem_neighborFinset _ _).2 h3)).elim
          · by_cases hyu : y = u
            · subst hyu
              exact (notN1 ((G.mem_neighborFinset _ _).2 h1)).elim
            · apply (notN3 _).elim
              refine mem_biUnion.mpr ⟨u, (G.mem_neighborFinset _ _).2 h1, ?_⟩
              refine mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hva, (G.mem_neighborFinset _ _).2 h2⟩, ?_⟩
              exact mem_erase.mpr ⟨hyu, (G.mem_neighborFinset _ _).2 h3⟩
        | cons h4 p4 =>
          cases p4 with
          | nil =>
            have c1 := hc h1; have c2 := hc h2; have c3 := hc h3; have c4 := hc h4
            omega
          | cons h5 p5 =>
            simp only [Walk.length_cons]
            omega

end W2DistFive


namespace W2GirthTen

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

private lemma nodup_bipart6 {s : V → Fin 2} {x1 x2 x3 y1 y2 y3 : V}
    (hx1 : s x1 = s x2) (hx2 : s x1 = s x3)
    (hy1 : s y1 ≠ s x1) (hy2 : s y2 ≠ s x1) (hy3 : s y3 ≠ s x1)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k23 : y2 ≠ y3) :
    [y1, x2, y2, x3, y3, x1].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false]
  repeat' apply And.intro
  all_goals grind

private lemma nodup_bipart8 {s : V → Fin 2} {x1 x2 x3 x4 y1 y2 y3 y4 : V}
    (hx2 : s x2 = s x1) (hx3 : s x3 = s x1) (hx4 : s x4 = s x1)
    (hy1 : s y1 ≠ s x1) (hy2 : s y2 ≠ s x1) (hy3 : s y3 ≠ s x1) (hy4 : s y4 ≠ s x1)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k14 : y1 ≠ y4)
    (k23 : y2 ≠ y3) (k24 : y2 ≠ y4) (k34 : y3 ≠ y4) :
    [y1, x2, y2, x3, y3, x4, y4, x1].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false]
  repeat' apply And.intro
  all_goals grind

private lemma same_of_adj2 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    {x u y : V} (h1 : G.Adj x u) (h2 : G.Adj u y) : s y = s x := by
  have c1 := hc h1; have c2 := hc h2; omega

private lemma diff_of_adj3 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    {x u v w : V} (h1 : G.Adj x u) (h2 : G.Adj u v) (h3 : G.Adj v w) : s w ≠ s x := by
  have c1 := hc h1; have c2 := hc h2; have c3 := hc h3; omega

private lemma unique_walk2 (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x u1 u2 y : V} (hy : y ≠ x)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 y) (k1 : G.Adj x u2) (k2 : G.Adj u2 y) :
    u1 = u2 := by
  by_contra hne
  exact no4 (cycle4 h1.ne hy.symm k1.ne h2.ne hne k2.ne.symm h1 h2 k2.symm k1.symm)

private lemma no_loop4 (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x u v w : V} (hvx : v ≠ x) (hwu : w ≠ u)
    (h1 : G.Adj x u) (h2 : G.Adj u v) (h3 : G.Adj v w) (h4 : G.Adj w x) : False :=
  no4 (cycle4 h1.ne hvx.symm h4.ne.symm h2.ne hwu.symm h3.ne h1 h2 h3 h4)

private lemma no_walk2_walk4 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    {x u1 u2 v2 w2 y : V} (hyx : y ≠ x) (hv2x : v2 ≠ x) (hw2u2 : w2 ≠ u2) (hyv2 : y ≠ v2)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 y)
    (k1 : G.Adj x u2) (k2 : G.Adj u2 v2) (k3 : G.Adj v2 w2) (k4 : G.Adj w2 y) : False := by
  by_cases hu : u1 = u2
  · subst hu
    exact no4 (cycle4 h2.ne hw2u2.symm k2.ne k4.ne.symm hyv2 k3.ne.symm h2 k4.symm k3.symm k2.symm)
  by_cases hw : u1 = w2
  · subst hw
    exact no4 (cycle4 h1.ne hv2x.symm k1.ne k3.ne.symm hu k2.ne.symm h1 k3.symm k2.symm k1.symm)
  have sxv2 : s x = s v2 := (same_of_adj2 hc k1 k2).symm
  have sxy : s x = s y := (same_of_adj2 hc h1 h2).symm
  have hnd : [u1, y, w2, v2, u2, x].Nodup :=
    nodup_bipart6 sxy sxv2 (hc h1).symm (diff_of_adj3 hc k1 k2 k3) (hc k1).symm
      hyx.symm hv2x.symm hyv2 hw hu hw2u2
  exact no6 (cycle6 hnd h1 h2 k4.symm k3.symm k2.symm k1.symm)

private lemma unique_walk3 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    {x u1 v1 u2 v2 w : V} (hv1x : v1 ≠ x) (hwu1 : w ≠ u1) (hv2x : v2 ≠ x) (hwu2 : w ≠ u2)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 v1) (h3 : G.Adj v1 w)
    (k1 : G.Adj x u2) (k2 : G.Adj u2 v2) (k3 : G.Adj v2 w) :
    u1 = u2 ∧ v1 = v2 := by
  by_cases hu : u1 = u2
  · subst hu
    have hv : v1 = v2 := unique_walk2 no4 hwu1 h2 h3 k2 k3
    exact ⟨rfl, hv⟩
  by_cases hv : v1 = v2
  · subst hv
    exact (hu (unique_walk2 no4 hv1x h1 h2 k1 k2)).elim
  have hnd : [u1, v1, w, v2, u2, x].Nodup :=
    nodup_bipart6 (same_of_adj2 hc h1 h2).symm (same_of_adj2 hc k1 k2).symm
      (hc h1).symm (diff_of_adj3 hc h1 h2 h3) (hc k1).symm
      hv1x.symm hv2x.symm hv hwu1.symm hu hwu2
  exact (no6 (cycle6 hnd h1 h2 h3 k3.symm k2.symm k1.symm)).elim

private lemma unique_walk4 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {x u1 v1 w1 u2 v2 w2 y : V}
    (hv1x : v1 ≠ x) (hw1u1 : w1 ≠ u1) (hyv1 : y ≠ v1)
    (hv2x : v2 ≠ x) (hw2u2 : w2 ≠ u2) (hyv2 : y ≠ v2)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 v1) (h3 : G.Adj v1 w1) (h4 : G.Adj w1 y)
    (k1 : G.Adj x u2) (k2 : G.Adj u2 v2) (k3 : G.Adj v2 w2) (k4 : G.Adj w2 y) :
    u1 = u2 ∧ v1 = v2 ∧ w1 = w2 := by
  by_cases hyx : y = x
  · subst hyx
    exact (no_loop4 no4 hv1x hw1u1 h1 h2 h3 h4).elim
  by_cases hu : u1 = u2
  · subst hu
    by_cases hv : v1 = v2
    · subst hv
      exact ⟨rfl, rfl, unique_walk2 no4 hyv1 h3 h4 k3 k4⟩
    · have hnd : [v1, w1, y, w2, v2, u1].Nodup := by
        by_cases hw : w1 = w2
        · subst hw
          exact (hv (unique_walk2 no4 hw1u1 h2 h3 k2 k3)).elim
        have hsy : s y = s x := (same_of_adj2 hc h1 h2).symm ▸ same_of_adj2 hc h3 h4
        have hsv1 : s v1 = s x := same_of_adj2 hc h1 h2
        have hsv2 : s v2 = s x := same_of_adj2 hc k1 k2
        have hsu1 : s u1 ≠ s x := (hc h1).symm
        have hsw1 : s w1 ≠ s x := diff_of_adj3 hc h1 h2 h3
        have hsw2 : s w2 ≠ s x := diff_of_adj3 hc k1 k2 k3
        have : s w1 = s u1 := by omega
        have : s w2 = s u1 := by omega
        have : s v1 ≠ s u1 := by omega
        have : s y ≠ s u1 := by omega
        have : s v2 ≠ s u1 := by omega
        exact nodup_bipart6 (s := s) (by omega) (by omega) (by omega) (by omega) (by omega)
          hw1u1.symm hw2u2.symm hw hyv1.symm hv hyv2
      exact (no6 (cycle6 hnd h2 h3 h4 k4.symm k3.symm k2.symm)).elim
  by_cases hv : v1 = v2
  · subst hv
    exact (hu (unique_walk2 no4 hv1x h1 h2 k1 k2)).elim
  by_cases hw : w1 = w2
  · subst hw
    exact (hu (unique_walk3 hc no4 no6 hv1x hw1u1 hv2x hw2u2 h1 h2 h3 k1 k2 k3).1).elim
  by_cases hw1u2 : w1 = u2
  · subst hw1u2
    exact (no_loop4 no4 hv1x (Ne.symm hu) h1 h2 h3 k1.symm).elim
  by_cases hw2u1 : w2 = u1
  · subst hw2u1
    exact (no_loop4 no4 hv2x hu k1 k2 k3 h1.symm).elim
  have hsv1 : s v1 = s x := same_of_adj2 hc h1 h2
  have hsv2 : s v2 = s x := same_of_adj2 hc k1 k2
  have hsy : s y = s x := hsv1 ▸ same_of_adj2 hc h3 h4
  have hsu1 : s u1 ≠ s x := (hc h1).symm
  have hsu2 : s u2 ≠ s x := (hc k1).symm
  have hsw1 : s w1 ≠ s x := diff_of_adj3 hc h1 h2 h3
  have hsw2 : s w2 ≠ s x := diff_of_adj3 hc k1 k2 k3
  have hnd : [u1, v1, w1, y, w2, v2, u2, x].Nodup :=
    nodup_bipart8 hsv1 hsy hsv2 hsu1 hsw1 hsw2 hsu2
      hv1x.symm (Ne.symm hyx) hv2x.symm hyv1.symm hv hyv2
      hw1u1.symm (Ne.symm hw2u1) hu hw hw1u2 hw2u2
  exact (no8 (cycle8 hnd h1 h2 h3 h4 k4.symm k3.symm k2.symm k1.symm)).elim

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private theorem moore_layers {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (x : V) :
    let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
    let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
    let P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
    1 + P2.card + P4.card ≤ (univ.filter fun z => s z = s x).card := by
  classical
  let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
  let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
  let P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
  let S := univ.filter fun z => s z = s x
  let f2 : (Σ _u : V, V) → V := fun p => p.2
  let f4 : (Σ _q : (Σ _p : (Σ _u : V, V), V), V) → V := fun r => r.2
  have inj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨u1, y1⟩ h1 ⟨u2, y2⟩ h2 eq
    change y1 = y2 at eq
    subst eq
    simp only [P2, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    have hu := unique_walk2 no4 h1.2.1 h1.1 h1.2.2 h2.1 h2.2.2
    subst hu; rfl
  have inj4 : Set.InjOn f4 (P4 : Set _) := by
    rintro ⟨⟨⟨u1, v1⟩, w1⟩, y1⟩ h1 ⟨⟨⟨u2, v2⟩, w2⟩, y2⟩ h2 eq
    change y1 = y2 at eq
    subst eq
    simp only [P4, P3, P2, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    obtain ⟨hu, hv, hw⟩ := unique_walk4 hc no4 no6 no8
      h1.1.1.2.1 h1.1.2.1 h1.2.1 h2.1.1.2.1 h2.1.2.1 h2.2.1
      h1.1.1.1 h1.1.1.2.2 h1.1.2.2 h1.2.2 h2.1.1.1 h2.1.1.2.2 h2.1.2.2 h2.2.2
    subst hu; subst hv; subst hw; rfl
  let A0 : Finset V := {x}
  let A2 : Finset V := P2.image f2
  let A4 : Finset V := P4.image f4
  have hA0 : A0 ⊆ S := by intro z hz; simp [A0, S] at hz ⊢; exact hz ▸ rfl
  have hA2 : A2 ⊆ S := by
    intro z hz
    obtain ⟨⟨u, y⟩, hp, rfl⟩ := mem_image.mp hz
    simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    simp only [S, mem_filter, mem_univ, true_and, f2]
    exact same_of_adj2 hc hp.1 hp.2.2
  have hA4 : A4 ⊆ S := by
    intro z hz
    obtain ⟨⟨⟨⟨u, v⟩, w⟩, y⟩, hp, rfl⟩ := mem_image.mp hz
    simp only [P4, P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    simp only [S, mem_filter, mem_univ, true_and, f4]
    exact (same_of_adj2 hc hp.1.1.1 hp.1.1.2.2) ▸ same_of_adj2 hc hp.1.2.2 hp.2.2
  have d02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    have hzx : z = x := by simpa [A0] using hz0
    obtain ⟨⟨u, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy
    simp only [P2, mem_sigma, mem_erase] at hp
    exact hp.2.1 (hy.trans hzx)
  have d04 : Disjoint A0 A4 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz4
    have hzx : z = x := by simpa [A0] using hz0
    obtain ⟨⟨⟨⟨u, v⟩, w⟩, y⟩, hp, hy⟩ := mem_image.mp hz4
    change y = z at hy
    have hyx : y = x := hy.trans hzx
    subst hyx
    simp only [P4, P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    exact no_loop4 no4 hp.1.1.2.1 hp.1.2.1 hp.1.1.1 hp.1.1.2.2 hp.1.2.2 hp.2.2
  have d24 : Disjoint A2 A4 := by
    rw [Finset.disjoint_left]
    intro z hz2 hz4
    obtain ⟨⟨u1, y1⟩, hp1, rfl⟩ := mem_image.mp hz2
    obtain ⟨⟨⟨⟨u2, v2⟩, w2⟩, y2⟩, hp2, eq⟩ := mem_image.mp hz4
    change y2 = y1 at eq
    subst eq
    simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp1
    simp only [P4, P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hp2
    exact no_walk2_walk4 hc no4 no6 hp1.2.1 hp2.1.1.2.1 hp2.1.2.1 hp2.2.1
      hp1.1 hp1.2.2 hp2.1.1.1 hp2.1.1.2.2 hp2.1.2.2 hp2.2.2
  have hsub : A0 ∪ (A2 ∪ A4) ⊆ S := union_subset hA0 (union_subset hA2 hA4)
  have hcard := Finset.card_le_card hsub
  rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d02, d04⟩),
      card_union_of_disjoint d24,
      Finset.card_image_of_injOn inj2, Finset.card_image_of_injOn inj4] at hcard
  have cA0 : A0.card = 1 := card_singleton x
  change 1 + P2.card + P4.card ≤ S.card
  omega

/-- If a bipartite graph with two non-adjacent degree-2 terminals and all other
vertices of degree 3 avoids 4-, 6-, and 8-cycles, then each colour class has at
least 31 vertices (so the full graph has at least 62 vertices, matching the
girth-10 Moore bound). -/
theorem thirty_one_of_no_six {a b : V} (s : V → Fin 2)
    (hc : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (diff : s a ≠ s b)
    (da : G.degree a = 2) (db : G.degree b = 2) (far : ¬ G.Adj a b)
    (cubic : ∀ x, x ≠ a → x ≠ b → G.degree x = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    31 ≤ (univ.filter fun x => s x = s a).card := by
  classical
  let S := univ.filter fun x => s x = s a
  have deg_of_color_a {v : V} (hv : s v = s a) (hva : v ≠ a) : G.degree v = 3 :=
    cubic v hva (fun eq => diff (hv.symm.trans (congrArg s eq)))
  have deg_of_color_b {v : V} (hv : s v ≠ s a) (hvb : v ≠ b) : G.degree v = 3 :=
    cubic v (fun eq => hv (congrArg s eq)) hvb
  have eraseCard {u v : V} (h : G.Adj u v) : ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 h), card_neighborFinset_eq_degree]
  -- Pass 1: Moore layers from `a` give |S| >= 20.
  have twenty : 20 ≤ S.card := by
    have hml := moore_layers (G := G) hc no4 no6 no8 a
    set P2 := (G.neighborFinset a).sigma fun u => (G.neighborFinset u).erase a
    set P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
    set P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
    have cP2 : P2.card = 4 := by
      rw [card_sigma]
      have h1 : ∀ u ∈ G.neighborFinset a, ((G.neighborFinset u).erase a).card = 2 := by
        intro u hu
        have hau := (G.mem_neighborFinset _ _).1 hu
        rw [eraseCard hau.symm, deg_of_color_b (hc hau).symm (fun eq => far (eq ▸ hau))]
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, da]
    have cP3 : P3.card = 8 := by
      rw [card_sigma]
      have h1 : ∀ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card = 2 := by
        rintro ⟨u, v⟩ hp
        simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
        rw [eraseCard hp.2.2.symm, deg_of_color_a (same_of_adj2 hc hp.1 hp.2.2) hp.2.1]
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, cP2]
    have inj3 : Set.InjOn (fun q : (Σ _p : (Σ _u : V, V), V) => q.2) (P3 : Set _) := by
      rintro ⟨⟨u1, v1⟩, w1⟩ h1 ⟨⟨u2, v2⟩, w2⟩ h2 eq
      change w1 = w2 at eq
      subst eq
      simp only [P3, P2, mem_sigma, mem_coe, mem_neighborFinset, mem_erase] at h1 h2
      obtain ⟨hu, hv⟩ := unique_walk3 hc no4 no6 h1.1.2.1 h1.2.1 h2.1.2.1 h2.2.1
        h1.1.1 h1.1.2.2 h1.2.2 h2.1.1 h2.1.2.2 h2.2.2
      subst hu; subst hv; rfl
    have hbad : (P3.filter fun q => q.2 = b).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro q1 hq1 q2 hq2
      exact inj3 (mem_filter.mp hq1).1 (mem_filter.mp hq2).1
        ((mem_filter.mp hq1).2.trans (mem_filter.mp hq2).2.symm)
    have cP4 : 15 ≤ P4.card := by
      rw [card_sigma]
      have hstep (q : Σ _p : (Σ _u : V, V), V) (hq : q ∈ P3) :
          (if q.2 = b then 1 else 2) ≤ ((G.neighborFinset q.2).erase q.1.2).card := by
        rcases q with ⟨⟨u, v⟩, w⟩
        simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq
        rw [eraseCard hq.2.2.symm]
        by_cases hwb : w = b
        · subst hwb; simp [db]
        · rw [deg_of_color_b (diff_of_adj3 hc hq.1.1 hq.1.2.2 hq.2.2) hwb]; simp [hwb]
      have hsum := Finset.sum_le_sum hstep
      have hsplit : (∑ q ∈ P3, if q.2 = b then 1 else 2) + (P3.filter fun q => q.2 = b).card =
          2 * P3.card := by
        have h2 : ∀ q ∈ P3, (if q.2 = b then 1 else 2) + (if q.2 = b then 1 else 0) = 2 := by
          intro q _; split_ifs <;> omega
        calc
          _ = (∑ q ∈ P3, if q.2 = b then 1 else 2) + ∑ q ∈ P3, (if q.2 = b then 1 else 0) := by
            simp [Finset.sum_boole]
          _ = ∑ q ∈ P3, ((if q.2 = b then 1 else 2) + (if q.2 = b then 1 else 0)) :=
            (Finset.sum_add_distrib).symm
          _ = ∑ _q ∈ P3, 2 := sum_congr rfl h2
          _ = 2 * P3.card := by simp [Nat.mul_comm]
      omega
    change 1 + P2.card + P4.card ≤ S.card at hml
    omega
  -- Pass 2: Pick x in S avoiding {a} ∪ N1(b) ∪ N2(a) ∪ N3(b) (size <= 15 < 20).
  have maxDeg (v : V) : G.degree v ≤ 3 := by
    by_cases hva : v = a
    · subst hva; omega
    by_cases hvb : v = b
    · subst hvb; omega
    exact (cubic v hva hvb).le
  have eraseLe {u v : V} (h : G.Adj u v) : ((G.neighborFinset u).erase v).card ≤ 2 := by
    rw [eraseCard h]; have := maxDeg u; omega
  let E0 : Finset V := {a}
  let E1 : Finset V := G.neighborFinset b
  let E2 : Finset V := (G.neighborFinset a).biUnion fun u => (G.neighborFinset u).erase a
  let E3 : Finset V := (G.neighborFinset b).biUnion fun u =>
    ((G.neighborFinset u).erase b).biUnion fun v => (G.neighborFinset v).erase u
  have cE1 : E1.card = 2 := by rw [card_neighborFinset_eq_degree, db]
  have cE2 : E2.card ≤ 4 := calc
    E2.card ≤ ∑ u ∈ G.neighborFinset a, ((G.neighborFinset u).erase a).card := card_biUnion_le
    _ ≤ ∑ _u ∈ G.neighborFinset a, 2 := sum_le_sum fun u hu => eraseLe ((G.mem_neighborFinset _ _).1 hu).symm
    _ = 4 := by simp [card_neighborFinset_eq_degree, da]
  have cE3 : E3.card ≤ 8 := calc
    E3.card ≤ ∑ u ∈ G.neighborFinset b, (((G.neighborFinset u).erase b).biUnion fun v => (G.neighborFinset v).erase u).card :=
      card_biUnion_le
    _ ≤ ∑ u ∈ G.neighborFinset b, ∑ v ∈ (G.neighborFinset u).erase b, ((G.neighborFinset v).erase u).card :=
      sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ u ∈ G.neighborFinset b, ∑ _v ∈ (G.neighborFinset u).erase b, 2 :=
      sum_le_sum fun _ _ => sum_le_sum fun v hv => eraseLe ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hv)).symm
    _ ≤ ∑ _u ∈ G.neighborFinset b, 4 := by
      refine sum_le_sum fun u hu => ?_
      simp only [sum_const, smul_eq_mul]
      have := eraseLe ((G.mem_neighborFinset _ _).1 hu).symm
      omega
    _ = 8 := by simp [card_neighborFinset_eq_degree, db]
  let E := E0 ∪ (E1 ∪ (E2 ∪ E3))
  have cE : E.card ≤ 15 := by
    have h1 := card_union_le E0 (E1 ∪ (E2 ∪ E3))
    have h2 := card_union_le E1 (E2 ∪ E3)
    have h3 := card_union_le E2 E3
    have cE0 : E0.card = 1 := card_singleton a
    change (E0 ∪ (E1 ∪ (E2 ∪ E3))).card ≤ 15
    omega
  have hne : (S \ E).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter S E
    have hinter : (S ∩ E).card ≤ E.card := Finset.card_le_card inter_subset_right
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxS, hxE⟩ := mem_sdiff.mp hx
  have hcx : s x = s a := (mem_filter.mp hxS).2
  have hxa : x ≠ a := fun eq => hxE (mem_union_left _ (by simp [E0, eq]))
  have hxb1 : x ∉ E1 := fun h => hxE (mem_union_right _ (mem_union_left _ h))
  have hxa2 : x ∉ E2 := fun h => hxE (mem_union_right _ (mem_union_right _ (mem_union_left _ h)))
  have hxb3 : x ∉ E3 := fun h => hxE (mem_union_right _ (mem_union_right _ (mem_union_right _ h)))
  have hml := moore_layers (G := G) hc no4 no6 no8 x
  set P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
  set P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
  set P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
  have hdx : G.degree x = 3 := deg_of_color_a hcx hxa
  have cP2 : P2.card = 6 := by
    rw [card_sigma]
    have h1 : ∀ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card = 2 := by
      intro u hu
      have hxu := (G.mem_neighborFinset _ _).1 hu
      have hub : u ≠ b := fun eq => hxb1 ((G.mem_neighborFinset _ _).2 (eq ▸ hxu).symm)
      rw [eraseCard hxu.symm, deg_of_color_b (hcx ▸ (hc hxu).symm) hub]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hdx]
  have cP3 : P3.card = 12 := by
    rw [card_sigma]
    have h1 : ∀ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card = 2 := by
      rintro ⟨u, v⟩ hp
      simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
      have hva : v ≠ a := by
        rintro rfl
        exact hxa2 (mem_biUnion.mpr ⟨u, (G.mem_neighborFinset _ _).2 hp.2.2.symm,
          mem_erase.mpr ⟨hp.2.1.symm, (G.mem_neighborFinset _ _).2 hp.1.symm⟩⟩)
      rw [eraseCard hp.2.2.symm, deg_of_color_a (hcx ▸ same_of_adj2 hc hp.1 hp.2.2) hva]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, cP2]
  have cP4 : P4.card = 24 := by
    rw [card_sigma]
    have h1 : ∀ q ∈ P3, ((G.neighborFinset q.2).erase q.1.2).card = 2 := by
      rintro ⟨⟨u, v⟩, w⟩ hq
      simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq
      have hwb : w ≠ b := by
        rintro rfl
        exact hxb3 (mem_biUnion.mpr ⟨v, (G.mem_neighborFinset _ _).2 hq.2.2.symm,
          mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hq.2.1.symm, (G.mem_neighborFinset _ _).2 hq.1.2.2.symm⟩,
            mem_erase.mpr ⟨hq.1.2.1.symm, (G.mem_neighborFinset _ _).2 hq.1.1.symm⟩⟩⟩)
      rw [eraseCard hq.2.2.symm, deg_of_color_b (hcx ▸ diff_of_adj3 hc hq.1.1 hq.1.2.2 hq.2.2) hwb]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, cP3]
  have hS : (univ.filter fun z => s z = s x) = S := by
    ext z; simp [S, hcx]
  rw [hS] at hml
  change 1 + P2.card + P4.card ≤ S.card at hml
  change 31 ≤ S.card
  omega

end W2GirthTen


open SimpleGraph
open scoped Sym2

namespace W2EdgeCompletion

variable {V : Type*} (K : SimpleGraph V) {a b : V}

theorem delete_added_edge (hn : ¬ K.Adj a b) :
    (K ⊔ edge a b).deleteEdges {s(a,b)} = K := by
  rw [deleteEdges_sup, deleteEdges_edge (by simp), sup_bot_eq]
  apply deleteEdges_eq_self.mpr
  simpa using hn

theorem marked_cycle_iff_delete (e : Sym2 V) (n : ℕ) :
    (∃ (v : V) (w : K.Walk v v), w.IsCycle ∧ w.length = n ∧ e ∉ w.edges) ↔
      ∃ (v : V) (p : (K.deleteEdges {e}).Walk v v), p.IsCycle ∧ p.length = n := by
  constructor
  · rintro ⟨v, w, hw, hl, he⟩
    have hs (d) (hd : d ∈ w.edges) : d ∈ (K.deleteEdges {e}).edgeSet := by
      rw [edgeSet_deleteEdges]
      exact ⟨w.edges_subset_edgeSet hd, fun eq => he (eq ▸ hd)⟩
    exact ⟨v, w.transfer _ hs, hw.transfer hs, (w.length_transfer hs).trans hl⟩
  · rintro ⟨v, p, hp, hl⟩
    let sub := K.deleteEdges_le {e}
    refine ⟨v, p.mapLe sub, (Walk.isCycle_mapLe sub).2 hp, (p.length_mapLe sub).trans hl, ?_⟩
    rw [Walk.edges_mapLe_eq_edges]
    intro bad
    have h := p.edges_subset_edgeSet bad
    simp at h

theorem marked_cycle_iff_original (hn : ¬ K.Adj a b) (n : ℕ) :
    (∃ (v : V) (w : (K ⊔ edge a b).Walk v v), w.IsCycle ∧ w.length = n ∧ s(a,b) ∉ w.edges) ↔
      ∃ (v : V) (p : K.Walk v v), p.IsCycle ∧ p.length = n := by
  let P (H : SimpleGraph V) := ∃ (v : V) (p : H.Walk v v), p.IsCycle ∧ p.length = n
  exact (marked_cycle_iff_delete (K ⊔ edge a b) s(a,b) n).trans
    (congrArg P (delete_added_edge K hn)).to_iff

theorem completion [Fintype V] [DecidableEq V] [DecidableRel K.Adj]
    (hne : a ≠ b) (hn : ¬ K.Adj a b) (conn : K.Connected)
    (da : K.degree a = 2) (db : K.degree b = 2)
    (dc : ∀ x, x ≠ a → x ≠ b → K.degree x = 3)
    (c : V → Fin 2) (color : ∀ ⦃x y⦄, K.Adj x y → c x ≠ c y) (diff : c a ≠ c b) :
    let F := K ⊔ edge a b
    F.Connected ∧ (∀ x, F.degree x = 3) ∧
      (∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) ∧ F.Adj a b ∧ F.deleteEdges {s(a,b)} = K := by
  classical
  let F := K ⊔ edge a b
  refine ⟨conn.mono le_sup_left, ?_, ?_, Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩),
    delete_added_edge K hn⟩
  · have at_end {u v : V} (he : edge a b = edge u v) (ne : u ≠ v) (notadj : ¬ K.Adj u v) (d : K.degree u = 2) :
        F.degree u = 3 := by
      have hN : F.neighborFinset u = insert v (K.neighborFinset u) := by
        ext w
        change w ∈ (K ⊔ edge a b).neighborFinset u ↔ _
        simp only [mem_neighborFinset, sup_adj, he, edge_adj, Finset.mem_insert]
        grind
      rw [← card_neighborFinset_eq_degree, hN, Finset.card_insert_of_notMem (by simpa using notadj),
        card_neighborFinset_eq_degree, d]
    intro x
    by_cases xa : x = a
    · subst x
      exact at_end rfl hne hn da
    by_cases xb : x = b
    · subst x
      exact at_end (edge_comm a b) hne.symm (fun h => hn h.symm) db
    have hN : F.neighborFinset x = K.neighborFinset x := by
      ext w
      simp [F, edge_adj, xa, xb]
    rw [← card_neighborFinset_eq_degree, hN, card_neighborFinset_eq_degree, dc x xa xb]
  · intro x y h
    rcases h with h | h
    · exact color h
    rcases ((edge_adj ..).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact diff
    · exact diff.symm

end W2EdgeCompletion


open SimpleGraph

namespace W2Adjacent

theorem adjacent_terminals {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : V)
    (A B : {v : V | v ≠ r})
    (root : ∀ x, G.Adj r x ↔ x = A.val ∨ x = B.val)
    (edge : (G.induce {v : V | v ≠ r}).Adj A B)
    (dA : (G.induce {v : V | v ≠ r}).degree A = 2)
    (dB : (G.induce {v : V | v ≠ r}).degree B = 2)
    (cubic : ∀ z, z ≠ A → z ≠ B → (G.induce {v : V | v ≠ r}).degree z = 3)
    (hcut : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y)
    (hbip_rem : ∀ (W : Type) (L : SimpleGraph W) [Fintype W] [DecidableRel L.Adj] (u v : W),
      L.Connected → u ≠ v → ¬ L.Adj u v → L.degree u = 2 → L.degree v = 2 →
      (∀ z, z ≠ u → z ≠ v → L.degree z = 3) → L.IsBipartite →
      ∃ (k : ℕ) (z : W) (w : L.Walk z z), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k)
    (hsmall : ∀ (W : Type) (L : SimpleGraph W) [Fintype W] [DecidableRel L.Adj] (u v : W),
      L.Connected → u ≠ v → ¬ L.Adj u v → L.degree u = 2 → L.degree v = 2 →
      (∀ z, z ≠ u → z ≠ v → L.degree z = 3) →
      (∀ (z : W) (Q : Set W), z ∈ Q → (∃ x ∈ Q, x ≠ z) → (u ∈ Q → u = z) →
        (v ∈ Q → v = z) → ∃ x ∈ Q, x ≠ z ∧ ∃ y ∉ Q, L.Adj x y) →
      ¬ L.IsBipartite →
      (¬ ∃ (z : W) (w : L.Walk z z), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
      (∃ (k : ℕ) (z : W) (w : L.Walk z z), 4 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k) ∨
        ∃ (k : ℕ) (p : L.Walk u v), 3 ≤ k ∧ p.IsPath ∧ (p.length + 3 = 2 ^ k ∨ p.length + 4 = 2 ^ k)) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  classical
  let R : Set V := {z | z ≠ r}
  let K := G.induce R
  have ar : G.Adj A.val r := ((root _).mpr (Or.inl rfl)).symm
  have rb : G.Adj r B.val := (root _).mpr (Or.inr rfl)
  have ab : G.Adj A.val B.val := edge
  obtain ⟨u, ua, ub, left⟩ := W2TriangleDelete.other_neighbor K edge dA
  obtain ⟨v, vb, va, right⟩ := W2TriangleDelete.other_neighbor K edge.symm dB
  have au : G.Adj A.val u.val := (left u).mpr (Or.inr rfl)
  have vB : G.Adj v.val B.val := ((right v).mpr (Or.inr rfl)).symm
  by_cases eq : u = v
  · subst v
    obtain ⟨w, hw, len⟩ := W2Triangle.square_of_common ar rb ab au vB u.property
    exact ⟨2, B.val, w, by decide, hw, len⟩
  let T : Set R := {z | z ≠ A ∧ z ≠ B}
  let L := K.induce T
  let U : T := ⟨u, ua, ub⟩
  let Z : T := ⟨v, va, vb⟩
  have uz : U ≠ Z := fun e => eq (congrArg Subtype.val e)
  let f : L ↪g G := (Embedding.induce T).trans (Embedding.induce R)
  have detours (p : L.Walk U Z) (hp : p.IsPath) :
      (∃ w : G.Walk B.val B.val, w.IsCycle ∧ w.length = p.length + 3) ∧
      (∃ w : G.Walk B.val B.val, w.IsCycle ∧ w.length = p.length + 4) := by
    have avoid {x : V} (h : ∀ y : T, f y ≠ x) : x ∉ (p.map f.toHom).support := by
      rw [Walk.support_map]
      intro hm
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hm
      exact h y hy
    simpa using W2Triangle.two_detours (p.map f.toHom) (hp.map f.injective)
      (avoid (fun y e => y.property.1 (Subtype.ext e)))
      (avoid (fun y e => y.property.2 (Subtype.ext e)))
      (avoid (fun y => y.val.property)) au vB ab ar rb
  by_cases ez : L.Adj U Z
  · obtain ⟨w, hw, len⟩ := (detours ez.toWalk (by simp [uz])).1
    exact ⟨2, B.val, w, by decide, hw, by simpa using len⟩
  have co : L.Connected := W2TriangleDelete.connected K va vb (fun x h => (right x).mp h)
    (W2TriangleDelete.cut_after_root G (a := A) (b := B) (fun x h => (root x).mp h) (hcut A.val))
  have deg := W2TriangleDelete.degrees K eq left right cubic
  have du : L.degree U = 2 := by simpa [U] using deg U
  have dz : L.degree Z = 2 := by simpa [Z] using deg Z
  have deg3 (z : T) (hu : z ≠ U) (hv : z ≠ Z) : L.degree z = 3 := by
    have h1 : z.val ≠ u := fun e => hu (Subtype.ext e)
    have h2 : z.val ≠ v := fun e => hv (Subtype.ext e)
    simpa [h1, h2] using deg z
  have lcut (z : T) (Q : Set T) (zq : z ∈ Q) (inside : ∃ x ∈ Q, x ≠ z)
      (hu : U ∈ Q → U = z) (hv : Z ∈ Q → Z = z) :
      ∃ x ∈ Q, x ≠ z ∧ ∃ y ∉ Q, L.Adj x y := by
    let S : Set V := (fun w : T => w.val.val) '' Q
    have hout : r ∉ S := by
      rintro ⟨w, _, h⟩
      exact w.val.property h
    obtain ⟨w, hw, hwz⟩ := inside
    obtain ⟨_, ⟨x, hx, rfl⟩, hxz, y, hy, e⟩ := hcut z.val.val S ⟨z, zq, rfl⟩
      ⟨w.val.val, ⟨w, hw, rfl⟩, fun h => hwz (Subtype.ext (Subtype.ext h))⟩ ⟨r, hout⟩
    have yr : y ≠ r := by
      rintro rfl
      rcases (root x.val.val).mp e.symm with h | h
      · exact x.property.1 (Subtype.ext h)
      · exact x.property.2 (Subtype.ext h)
    let yR : R := ⟨y, yr⟩
    have yA : yR ≠ A := by
      intro h
      have hAx : K.Adj A x.val := h ▸ e.symm
      rcases (left x.val).mp hAx with hB | hU
      · exact x.property.2 hB
      · have hxU : x = U := Subtype.ext hU
        exact hxz (congrArg (fun t : T => t.val.val) (hxU.trans (hu (hxU ▸ hx))))
    have yB : yR ≠ B := by
      intro h
      have hBx : K.Adj B x.val := h ▸ e.symm
      rcases (right x.val).mp hBx with hA | hZ
      · exact x.property.1 hA
      · have hxZ : x = Z := Subtype.ext hZ
        exact hxz (congrArg (fun t : T => t.val.val) (hxZ.trans (hv (hxZ ▸ hx))))
    let yT : T := ⟨yR, yA, yB⟩
    exact ⟨x, hx, fun h => hxz (congrArg (fun t : T => t.val.val) h), yT,
      fun h => hy ⟨yT, h, rfl⟩, e⟩
  by_cases hbipL : L.IsBipartite
  · exact W2Lift.cycle_induce (W2Lift.cycle_induce (G := K) (S := T)
      (hbip_rem T L U Z co uz ez du dz deg3 hbipL))
  by_cases smallL : ∃ (z : T) (w : L.Walk z z), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
  · obtain ⟨z, w, hw, hl | hl⟩ := smallL
    · exact W2Lift.cycle_induce (W2Lift.cycle_induce (G := K) (S := T) ⟨2, z, w, by decide, hw, hl⟩)
    · exact W2Lift.cycle_induce (W2Lift.cycle_induce (G := K) (S := T) ⟨3, z, w, by decide, hw, hl⟩)
  rcases hsmall T L U Z co uz ez du dz deg3 lcut hbipL smallL with ⟨k, z, w, hk, hw, hl⟩ | ⟨k, p, hk, hp, hlen⟩
  · exact W2Lift.cycle_induce (W2Lift.cycle_induce (G := K) (S := T) ⟨k, z, w, by omega, hw, hl⟩)
  · obtain ⟨⟨w, hw, hl⟩, ⟨w', hw', hl'⟩⟩ := detours p hp
    rcases hlen with h | h
    · exact ⟨k, B.val, w, by omega, hw, hl.trans h⟩
    · exact ⟨k, B.val, w', by omega, hw', hl'.trans h⟩

end W2Adjacent

private theorem solve_bipartite_remainder (bipart : H2)
    (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj] (A B : W)
    (conn : K.Connected) (ne : A ≠ B) (adj : ¬ K.Adj A B)
    (dA : K.degree A = 2) (dB : K.degree B = 2)
    (drest : ∀ x, x ≠ A → x ≠ B → K.degree x = 3)
    (hbip : K.IsBipartite) :
    ∃ (k : ℕ) (v : W) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  classical
  obtain ⟨color⟩ := hbip
  let c : W → Fin 2 := color
  have hc : ∀ ⦃x y : W⦄, K.Adj x y → c x ≠ c y := fun _ _ e => color.valid e
  have hdeg (z : W) : K.degree z + (if z = A then 1 else 0) + (if z = B then 1 else 0) = 3 := by
    by_cases hA : z = A
    · subst z; simp [dA, ne]
    · by_cases hB : z = B
      · subst z; simp [dB, Ne.symm ne]
      · simp [drest z hA hB, hA, hB]
  obtain ⟨eqsize, diffBA⟩ := W2Bridge.two_units K (a := A) (x := B) c hc hdeg
  have diff : c A ≠ c B := diffBA.symm
  by_cases small : ∃ (v : W) (w : K.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
  · obtain ⟨v, w, hw, hl | hl⟩ := small
    · exact ⟨2, v, w, by decide, hw, hl⟩
    · exact ⟨3, v, w, by decide, hw, hl⟩
  have far := W2BipartShort.both_colors_distance_four (G := K) c hc diff (by omega : 2 ≤ K.degree A)
    (by omega : 2 ≤ K.degree B) adj (fun x xa xb => (drest x xa xb).ge) small
  have no4 : ¬ ∃ (v : W) (w : K.Walk v v), w.IsCycle ∧ w.length = 4 :=
    fun ⟨v, w, hw, hl⟩ => small ⟨v, w, hw, Or.inl hl⟩
  have no8 : ¬ ∃ (v : W) (w : K.Walk v v), w.IsCycle ∧ w.length = 8 :=
    fun ⟨v, w, hw, hl⟩ => small ⟨v, w, hw, Or.inr hl⟩
  have large (i : Fin 2) : 13 ≤ (univ.filter (fun v => c v = i)).card := by
    rcases (show i = c A ∨ i = c B by omega) with h | h
    · rw [h]
      exact W2Bounds.thirteen (G := K) c hc diff dA dB adj drest no4 no8
    · rw [h]
      exact W2Bounds.thirteen (G := K) c hc diff.symm dB dA (fun e => adj e.symm)
        (fun x xb xa => drest x xa xb) no4 no8
  have maxDeg (v : W) : K.degree v ≤ 3 := by
    by_cases hA : v = A
    · subst hA; omega
    by_cases hB : v = B
    · subst hB; omega
    exact (drest v hA hB).le
  have distA : ∃ y : W, c y ≠ c A ∧ 5 ≤ K.dist A y := by
    apply W2DistFive.exists_dist_ge_five K conn c hc dA maxDeg
    have hfilt : (univ.filter fun y => c y ≠ c A) = univ.filter fun y => c y = c B := by
      ext y; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfilt]
    exact (by decide : 11 ≤ 13).trans (large (c B))
  have distB : ∃ x : W, c x ≠ c B ∧ 5 ≤ K.dist B x := by
    apply W2DistFive.exists_dist_ge_five K conn c hc dB maxDeg
    have hfilt : (univ.filter fun x => c x ≠ c B) = univ.filter fun x => c x = c A := by
      ext x; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfilt]
    exact (by decide : 11 ≤ 13).trans (large (c A))
  have girth10 (no6 : ¬ ∃ (v : W) (w : K.Walk v v), w.IsCycle ∧ w.length = 6) (i : Fin 2) :
      31 ≤ (univ.filter (fun v => c v = i)).card := by
    rcases (show i = c A ∨ i = c B by omega) with h | h
    · rw [h]
      exact W2GirthTen.thirty_one_of_no_six (G := K) c hc diff dA dB adj drest no4 no6 no8
    · rw [h]
      exact W2GirthTen.thirty_one_of_no_six (G := K) c hc diff.symm dB dA (fun e => adj e.symm)
        (fun x xb xa => drest x xa xb) no4 no6 no8
  let F := K ⊔ edge A B
  obtain ⟨fconn, reg, valid, edgeAB, deleted⟩ :=
    W2EdgeCompletion.completion K ne adj conn dA dB drest c hc diff
  have nbridge {x y : W} (e : F.Adj x y) : ¬ F.IsBridge s(x,y) :=
    W2Regular.bridgeless F c valid reg e
  have sol := bipart W F A B c fconn edgeAB reg (fun _ _ => nbridge)
    valid eqsize large
  dsimp only at sol
  rw [show F.deleteEdges {s(A,B)} = K from deleted] at sol
  obtain ⟨k, v', w', hk, hw', hl', avoid⟩ := sol conn small far distA distB girth10
  obtain ⟨v, w, hw, hl⟩ := (W2EdgeCompletion.marked_cycle_iff_original K adj (2 ^ k)).mp
    ⟨v', w', hw', hl', avoid⟩
  exact ⟨k, v, w, by omega, hw, hl⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1.H1 := by
  intro near bipart nonbip V G _ _ r hr _ hcut _ _ _ cubic _
  classical
  obtain ⟨a, b, ab, neigh⟩ := W2Delete.two_neighbors G hr
  have ra := (neigh a).mpr (Or.inl rfl)
  have rb := (neigh b).mpr (Or.inr rfl)
  let S : Set V := {x | x ≠ r}
  let K := G.induce S
  let A : S := ⟨a, ra.ne.symm⟩
  let B : S := ⟨b, rb.ne.symm⟩
  have ne : A ≠ B := fun h => ab (congrArg Subtype.val h)
  have dA : K.degree A = 2 := by
    simpa [A] using W2Delete.degrees_after_delete G cubic neigh A
  have dB : K.degree B = 2 := by
    simpa [B] using W2Delete.degrees_after_delete G cubic neigh B
  have drest (x : S) (xa : x ≠ A) (xb : x ≠ B) : K.degree x = 3 := by
    simpa [show x.val ≠ a from fun h => xa (Subtype.ext h),
      show x.val ≠ b from fun h => xb (Subtype.ext h)] using
      W2Delete.degrees_after_delete G cubic neigh x
  have conn : K.Connected := W2Delete.connected_delete G ra.ne.symm (hcut r)
  have cut := W2Boundary.terminal_boundary G r A B (fun x hx => (neigh x).mp hx) hcut
  by_cases adj : K.Adj A B
  · exact W2Adjacent.adjacent_terminals G r A B (fun x => neigh x) adj dA dB drest hcut
      (solve_bipartite_remainder bipart) near
  by_cases common : ∃ t, K.Adj A t ∧ K.Adj B t
  · obtain ⟨t, at', bt⟩ := common
    obtain ⟨v, w, hw, hl⟩ := W2BipartShort.square ab (Ne.symm t.property) ra.symm rb.symm
      (show G.Adj a t.val from at') (show G.Adj b t.val from bt)
    exact ⟨2, v, w, by decide, hw, hl⟩
  by_cases hbip : K.IsBipartite
  · exact W2Lift.cycle_induce (solve_bipartite_remainder bipart S K A B conn ne adj dA dB drest hbip)
  · by_cases small : ∃ (v : S) (w : K.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
    · obtain ⟨v, w, hw, hl | hl⟩ := small
      · exact W2Lift.cycle_induce (S := S) ⟨2, v, w, by decide, hw, hl⟩
      · exact W2Lift.cycle_induce (S := S) ⟨3, v, w, by decide, hw, hl⟩
    · rcases nonbip S K A B conn ne adj (fun t ht ht' => common ⟨t, ht, ht'⟩)
        dA dB drest cut hbip small with ⟨k, v, w, hk, hw, hl⟩ | ⟨k, p, hk, hp, hl⟩
      · exact W2Lift.cycle_induce ⟨k, v, w, by omega, hw, hl⟩
      · obtain ⟨w, hw, len⟩ := W2Lift.close_terminal_path ra rb ne p hp
        exact ⟨k, r, w, by omega, hw, len.trans hl⟩


end OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1
