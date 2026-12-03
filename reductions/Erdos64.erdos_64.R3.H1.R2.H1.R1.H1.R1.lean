import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fintype.Card

-- Reduction Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1 of step Erdos64.erdos_64.R3.H1.R2.H1.R1.H1
-- Credit: @animeinc

/-!
Structural reduction of the triangle-free `(2^k + 1)`-edge-covered 2-connected branch
`Erdos64.erdos_64.R3.H1.R2.H1.R1.H1` of Erdős Problem 64.

Using `3 ≤ G.minDegree`, 2-connectivity, triangle-freeness, and the `(2^k + 1)`-cycle edge cover
(`2 ≤ k`), we prove purely analytically (uniformly for arbitrary maximum degrees, with no cubicity
or high-degree independence assumptions):
1. `TFC5Star`: connectivity, non-bipartiteness, the `C_5`-star dichotomy at every edge (all `C_5`s
   through an edge `a ~ b` share a neighbor of `a` or a neighbor of `b`), triangle-free diameter
   `≥ 3` (Avery Carr), and the cubic-pentagon escape theorem (`tf_cubic_c5_forces_ge9_cover`: every
   all-degree-3 5-cycle has an outgoing edge covered by a `(2^k + 1)`-cycle with `3 ≤ k`).
2. `TFInducedP8`: the full Gao-Shan (2022) `P_8`-free theorem for arbitrary triangle-free
   `minDegree ≥ 3`, `{C_4, C_8}`-free graphs (every such graph contains an explicit induced 8-vertex
   path `P_8`).
3. `TFGirthBounds`: unified degree-boosted odd-girth (`1 + G.degree r * (2^d - 1) ≤ |V|`) and
   even-girth (`2 + (G.degree r1 + G.degree r2 - 2) * (2^(d - 1) - 1) ≤ |V|`) Moore tree bounds,
   plus layer-4 bounds for girth `≥ 7` without `C_8` (`34 ≤ |V|`, `125 ≤ |V|` when `minDegree ≥ 4`,
   and eccentricity `≥ 4` for vertices of degree `≤ 4`).
4. `TFOddCycleBounds`: shortest odd cycle `C_{2m+1}` (`4 ≤ m`) forces `5 * m + 3 ≤ |V|`, and
   `8 * m + 4 ≤ |V|` when also `C_6`-free.

We split `Erdos64.erdos_64.R3.H1.R2.H1.R1.H1` into four hypotheses:
- `H1`: monotone `minDegree ≥ 3` finite exclusions for girth `≥ 6` with `C_6` (`28 ≤ |V|`) and
  girth `≥ 7` with `C_7` (`36 ≤ |V|`, sharp for `{C_3..C_6, C_8}`-free).
- `H2`: monotone `minDegree ≥ 3` finite exclusion for girth `= 5` (`25 ≤ |V|`).
- `H3`: girth-5 large core (`25 ≤ |V|`, `1 + 3 * deg v ≤ |V|`, `diam ≥ 3`, induced `P_8`,
  `C_5`-star dichotomy, all-degree-3 `C_5` escape to `k ≥ 3` odd cover; target `5 ≤ k`).
- `H4`: girth-`≥ 6` large core (`28 ≤ |V|`, `hcov` upgraded to `3 ≤ k`, girth `≥ 7` gives
  `36 ≤ |V|` / `minDegree ≥ 4 => 125 ≤ |V|` / `deg ≤ 4 => ecc ≥ 4`, girth `≥ 9 => 46 ≤ |V|`,
  unified odd/even Moore bounds, shortest odd cycle `5m+3` & `8m+4` bounds, `diam ≥ 3`, induced
  `P_8`; target `5 ≤ k`).
-/

namespace TFC5Star

open SimpleGraph Finset
open scoped Classical

theorem exists_cycle4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]

theorem exists_cycle6 {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 6 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hde.ne, hef.ne, hfa.ne,
    hac.symm, had.symm, hae.symm, hbd, hbe, hbf, hce, hcf, hdf]

theorem exists_cycle8 {V : Type*} {G : SimpleGraph V} {a b c d e f g h : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfg : G.Adj f g) (hgh : G.Adj g h) (hha : G.Adj h a)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g) (hbh : b ≠ h)
    (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hdf : d ≠ f) (hdg : d ≠ g) (hdh : d ≠ h)
    (heg : e ≠ g) (heh : e ≠ h)
    (hfh : f ≠ h) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde
    (.cons hef (.cons hfg (.cons hgh (.cons hha .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hde.ne, hef.ne, hfg.ne, hgh.ne, hha.ne,
    hac.symm, had.symm, hae.symm, haf.symm, hag.symm,
    hbd, hbe, hbf, hbg, hbh, hce, hcf, hcg, hch, hdf, hdg, hdh, heg, heh, hfh]

theorem nonempty_of_min_deg_ge3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) : Nonempty V := by
  rcases isEmpty_or_nonempty V with he | hne
  · have hz := G.minDegree_of_subsingleton
    omega
  · exact hne

theorem connected_of_two_connected {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (h2conn : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) :
    G.Connected := by
  have hne : Nonempty V := nonempty_of_min_deg_ge3 hmin
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_contra hnr
  let S : Set V := {x | G.Reachable u x}
  have huS : u ∈ S := Reachable.refl u
  have hvS : v ∉ S := hnr
  have hdeg_u : 0 < G.degree u := by
    have := G.minDegree_le_degree u
    omega
  obtain ⟨u', huu'⟩ := (G.degree_pos_iff_exists_adj u).mp hdeg_u
  have hu'S : u' ∈ S := huu'.reachable
  obtain ⟨x, hxS, _, y, hyS, hxy⟩ := h2conn u S huS ⟨u', hu'S, huu'.ne.symm⟩ ⟨v, hvS⟩
  exact hyS (hxS.trans hxy.reachable)

theorem non_bipartite_of_edge_odd_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree)
    (hcov : ∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) :
    ¬ G.IsBipartite := by
  have hne : Nonempty V := nonempty_of_min_deg_ge3 hmin
  obtain ⟨v0⟩ := hne
  have hpos : 0 < G.degree v0 := by have := G.minDegree_le_degree v0; omega
  obtain ⟨v1, hv01⟩ := (G.degree_pos_iff_exists_adj v0).mp hpos
  obtain ⟨k, w, c, hk, hc, hlen, _⟩ := hcov v0 v1 hv01
  intro ⟨col⟩
  have hwalk_even : ∀ (p : G.Walk w w), Even p.length := by
    intro p
    have hpar : ∀ {x y : V} (q : G.Walk x y), (col x = col y ↔ Even q.length) := by
      intro x y q
      induction q with
      | nil => simp
      | @cons a b c hab rest ih =>
        have hne_col : col a ≠ col b := col.valid hab
        have hfin2 : ∀ r s t : Fin 2, r ≠ s → (r = t ↔ ¬ s = t) := by
          intro r s t hrs
          fin_cases r <;> fin_cases s <;> fin_cases t <;> simp_all
        rw [hfin2 (col a) (col b) (col c) hne_col, ih, Walk.length_cons, Nat.even_add_one]
    exact (hpar p).mp rfl
  obtain ⟨t, ht⟩ := hwalk_even c
  have h2div : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega : k ≠ 0)
  obtain ⟨q, hq⟩ := h2div
  omega

/-- No-matching-of-size-2 C5-star lemma: in ANY triangle-free {C4, C8}-free graph,
any two 5-cycles through the same edge `a ~ b` MUST share an adjacent edge at `a` or at `b`! -/
theorem tf_edge_c5_no_disjoint_pair {V : Type*} {G : SimpleGraph V}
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
  -- Establish distinctness of the 8 vertices `(a, u₁, z₁, w₁, b, w₂, z₂, u₂)`.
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

/-- C5-star dichotomy at every edge `a ~ b`: all 5-cycles through `a ~ b` share a single
neighbor of `a` OR share a single neighbor of `b`. -/
theorem tf_edge_c5_star {V : Type*} {G : SimpleGraph V}
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {a b : V} (hab : G.Adj a b) :
    (∃ u₀ : V, ∀ u w z, u ≠ b → w ≠ a →
      G.Adj a u → G.Adj u z → G.Adj z w → G.Adj w b → u = u₀) ∨
    (∃ w₀ : V, ∀ u w z, u ≠ b → w ≠ a →
      G.Adj a u → G.Adj u z → G.Adj z w → G.Adj w b → w = w₀) := by
  by_cases hex : ∃ u₁ w₁ z₁, u₁ ≠ b ∧ w₁ ≠ a ∧
      G.Adj a u₁ ∧ G.Adj u₁ z₁ ∧ G.Adj z₁ w₁ ∧ G.Adj w₁ b
  · obtain ⟨u₁, w₁, z₁, hu₁b, hw₁a, h1a, h1u, h1z, h1w⟩ := hex
    by_cases hallu : ∀ u w z, u ≠ b → w ≠ a →
        G.Adj a u → G.Adj u z → G.Adj z w → G.Adj w b → u = u₁
    · exact Or.inl ⟨u₁, hallu⟩
    · push Not at hallu
      obtain ⟨u₂, w₂, z₂, hu₂b, hw₂a, h2a, h2u, h2z, h2w, hu2ne⟩ := hallu
      have hw12 : w₁ = w₂ := by
        rcases tf_edge_c5_no_disjoint_pair htf hno4 hno8 hab hu₁b hw₁a hu₂b hw₂a
            h1a h1u h1z h1w h2a h2u h2z h2w with h | h
        · exact (hu2ne h.symm).elim
        · exact h
      refine Or.inr ⟨w₁, fun u w z hub hwa ha hu hz hw => ?_⟩
      rcases tf_edge_c5_no_disjoint_pair htf hno4 hno8 hab hu₁b hw₁a hub hwa
          h1a h1u h1z h1w ha hu hz hw with hu_eq | hw_eq
      · subst hu_eq
        rcases tf_edge_c5_no_disjoint_pair htf hno4 hno8 hab hu₂b hw₂a hu₁b hwa
            h2a h2u h2z h2w ha hu hz hw with hu_eq2 | hw_eq2
        · exact (hu2ne hu_eq2).elim
        · exact hw_eq2.symm.trans hw12.symm
      · exact hw_eq.symm
  · push Not at hex
    exact Or.inl ⟨a, fun u w z hub hwa ha hu hz hw =>
      (hex u w z hub hwa ha hu hz hw).elim⟩

/-- Triangle-free Avery Carr theorem (15 lines from `tf_edge_c5_no_disjoint_pair`):
every finite triangle-free {C4, C8}-free graph with `3 ≤ G.degree v` for all `v` has
diameter at least 3 (`∃ u v, ∀ p : G.Walk u v, 3 ≤ p.length`). -/
theorem tf_diam_ge_3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hne : Nonempty V)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8) :
    ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length := by
  by_contra hdiam2
  push Not at hdiam2
  obtain ⟨a⟩ := hne
  have ha_pos : 0 < (G.neighborFinset a).card := by
    rw [G.card_neighborFinset_eq_degree]; have := hmin a; omega
  obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp ha_pos
  have hab : G.Adj a b := (G.mem_neighborFinset a b).mp hb_mem
  have hA_card : 2 ≤ ((G.neighborFinset a).erase b).card := by
    rw [Finset.card_erase_of_mem hb_mem, G.card_neighborFinset_eq_degree]; have := hmin a; omega
  have hB_card : 2 ≤ ((G.neighborFinset b).erase a).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset b a).mpr hab.symm),
      G.card_neighborFinset_eq_degree]
    have := hmin b; omega
  obtain ⟨u₁, hu₁A, u₂, hu₂A, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset a).erase b).card)
  obtain ⟨w₁, hw₁B, w₂, hw₂B, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset b).erase a).card)
  have hu₁b : u₁ ≠ b := (Finset.mem_erase.mp hu₁A).1
  have hu₂b : u₂ ≠ b := (Finset.mem_erase.mp hu₂A).1
  have hw₁a : w₁ ≠ a := (Finset.mem_erase.mp hw₁B).1
  have hw₂a : w₂ ≠ a := (Finset.mem_erase.mp hw₂B).1
  have hau₁ : G.Adj a u₁ := (G.mem_neighborFinset a u₁).mp (Finset.mem_erase.mp hu₁A).2
  have hau₂ : G.Adj a u₂ := (G.mem_neighborFinset a u₂).mp (Finset.mem_erase.mp hu₂A).2
  have hbw₁ : G.Adj b w₁ := (G.mem_neighborFinset b w₁).mp (Finset.mem_erase.mp hw₁B).2
  have hbw₂ : G.Adj b w₂ := (G.mem_neighborFinset b w₂).mp (Finset.mem_erase.mp hw₂B).2
  have common_nbr : ∀ u w, u ≠ b → w ≠ a → G.Adj a u → G.Adj b w →
      ∃ z, G.Adj u z ∧ G.Adj z w := by
    intro u w hub hwa hau hbw
    have huw_ne : u ≠ w := fun h => htf a b u hab (h ▸ hbw) hau.symm
    have huw_nadj : ¬ G.Adj u w := fun huw => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hau huw hbw.symm hab.symm hwa.symm hub
      exact hno4 r c hc hl
    obtain ⟨p, hplen⟩ := hdiam2 u w
    cases p with
    | nil => exact (huw_ne rfl).elim
    | @cons _ z _ huz q =>
      cases q with
      | nil => exact (huw_nadj huz).elim
      | @cons _ z' _ hzw q' =>
        cases q' with
        | nil => exact ⟨z, huz, hzw⟩
        | cons _ _ => simp only [Walk.length_cons] at hplen; omega
  obtain ⟨z₁, hu₁z₁, hz₁w₁⟩ := common_nbr u₁ w₁ hu₁b hw₁a hau₁ hbw₁
  obtain ⟨z₂, hu₂z₂, hz₂w₂⟩ := common_nbr u₂ w₂ hu₂b hw₂a hau₂ hbw₂
  rcases tf_edge_c5_no_disjoint_pair htf hno4 hno8 hab hu₁b hw₁a hu₂b hw₂a
      hau₁ hu₁z₁ hz₁w₁ hbw₁.symm hau₂ hu₂z₂ hz₂w₂ hbw₂.symm with h | h
  · exact hu12 h
  · exact hw12 h

/-- Unique-C5-per-edge theorem for {C3, C4, C6, C8}-free graphs:
if `G` has no C3, C4, C6, C8, then every edge lies on at most ONE 5-cycle! -/
theorem tf_no_c6_edge_unique_c5 {V : Type*} {G : SimpleGraph V}
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno6 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 6)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {a b u₁ w₁ z₁ u₂ w₂ z₂ : V} (hab : G.Adj a b)
    (hu₁b : u₁ ≠ b) (hw₁a : w₁ ≠ a) (hu₂b : u₂ ≠ b) (hw₂a : w₂ ≠ a)
    (hau₁ : G.Adj a u₁) (hu₁z₁ : G.Adj u₁ z₁) (hz₁w₁ : G.Adj z₁ w₁) (hw₁b : G.Adj w₁ b)
    (hau₂ : G.Adj a u₂) (hu₂z₂ : G.Adj u₂ z₂) (hz₂w₂ : G.Adj z₂ w₂) (hw₂b : G.Adj w₂ b) :
    u₁ = u₂ ∧ z₁ = z₂ ∧ w₁ = w₂ := by
  have common_unique : ∀ {x y p q : V}, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q := by
    intro x y p q hxy hxp hyp hxq hyq
    by_contra hpq
    obtain ⟨w, c, hc, hl⟩ := exists_cycle4 hxp hyp.symm hyq hxq.symm hxy hpq
    exact hno4 w c hc hl
  have c6_at_shared_u : ∀ {x y u s₁ t₁ s₂ t₂ : V},
      G.Adj x y → u ≠ y → s₁ ≠ x → s₂ ≠ x →
      G.Adj x u → G.Adj u t₁ → G.Adj t₁ s₁ → G.Adj s₁ y →
      G.Adj u t₂ → G.Adj t₂ s₂ → G.Adj s₂ y → s₁ = s₂ := by
    intro x y u s₁ t₁ s₂ t₂ hxy huy hs₁x hs₂x hxu hut₁ ht₁s₁ hs₁y hut₂ ht₂s₂ hs₂y
    by_contra hs12
    have hut_ne : u ≠ y := huy
    have hu_s₁ : u ≠ s₁ := fun h => htf x y u hxy (h ▸ hs₁y.symm) hxu.symm
    have hu_s₂ : u ≠ s₂ := fun h => htf x y u hxy (h ▸ hs₂y.symm) hxu.symm
    have hy_t₁ : y ≠ t₁ := fun h => htf x y u hxy (h ▸ hut₁.symm) hxu.symm
    have hy_t₂ : y ≠ t₂ := fun h => htf x y u hxy (h ▸ hut₂.symm) hxu.symm
    have ht12 : t₁ ≠ t₂ := fun h => hs12 (common_unique hy_t₁ hs₁y.symm ht₁s₁ hs₂y.symm (h ▸ ht₂s₂))
    have ht₁s₂ : t₁ ≠ s₂ := fun h => htf y s₁ s₂ hs₁y.symm (h ▸ ht₁s₁.symm) hs₂y
    have ht₂s₁ : t₂ ≠ s₁ := fun h => htf y s₁ s₂ hs₁y.symm (h ▸ ht₂s₂) hs₂y
    obtain ⟨w, c, hc, hl⟩ := exists_cycle6
      hut₁ ht₁s₁ hs₁y hs₂y.symm ht₂s₂.symm hut₂.symm
      hu_s₁ hut_ne hu_s₂ hy_t₁.symm ht₁s₂ ht12 hs12 ht₂s₁.symm hy_t₂
    exact hno6 w c hc hl
  rcases tf_edge_c5_no_disjoint_pair htf hno4 hno8 hab hu₁b hw₁a hu₂b hw₂a
      hau₁ hu₁z₁ hz₁w₁ hw₁b hau₂ hu₂z₂ hz₂w₂ hw₂b with hu_eq | hw_eq
  · subst hu_eq
    have hw_eq : w₁ = w₂ := c6_at_shared_u hab hu₁b hw₁a hw₂a hau₁ hu₁z₁ hz₁w₁ hw₁b hu₂z₂ hz₂w₂ hw₂b
    subst hw_eq
    have huw_ne : u₁ ≠ w₁ := fun h => htf a b u₁ hab (h ▸ hw₁b.symm) hau₁.symm
    exact ⟨rfl, common_unique huw_ne hu₁z₁ hz₁w₁.symm hu₂z₂ hz₂w₂.symm, rfl⟩
  · subst hw_eq
    have hu_eq : u₁ = u₂ := c6_at_shared_u hab.symm hw₁a hu₁b hu₂b hw₁b.symm hz₁w₁.symm hu₁z₁.symm hau₁.symm
      hz₂w₂.symm hu₂z₂.symm hau₂.symm
    subst hu_eq
    have huw_ne : u₁ ≠ w₁ := fun h => htf a b u₁ hab (h ▸ hw₁b.symm) hau₁.symm
    exact ⟨rfl, common_unique huw_ne hu₁z₁ hz₁w₁.symm hu₂z₂ hz₂w₂.symm, rfl⟩

/-- No-all-C5-covered cubic pentagon theorem:
In ANY triangle-free {C4, C8}-free graph `G`, if `v : Fin 5 → V` is a 5-cycle whose 5 vertices
all have degree 3, then AT LEAST ONE of its 5 outgoing edges `v i ~ u` (`u ∉ range v`) lies
on NO 5-cycle at all! (Proved cleanly by handshaking parity on the 5 external neighbors + C8.) -/
theorem tf_cubic_c5_exists_uncovered_ext_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    (v : Fin 5 → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    (hv_deg : ∀ i : Fin 5, G.degree (v i) = 3) :
    ∃ (i : Fin 5) (u : V), G.Adj (v i) u ∧ (∀ j : Fin 5, u ≠ v j) ∧
      ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length = 5 → s(v i, u) ∉ c.edges := by
  -- Extract the unique external neighbor `u i` of each `v i` on the 5-cycle.
  have hcyc_nadj : ∀ i j : Fin 5, G.Adj (v i) (v j) → j = i + 1 ∨ i = j + 1 := by
    intro i j hij
    have hv_adj_add : ∀ k : Fin 5, G.Adj (v k) (v (k + 1)) := hv_adj
    by_contra hno
    push Not at hno
    have hne : i ≠ j := fun h => hij.ne (congrArg v h)
    have hcases : j = i + 2 ∨ i = j + 2 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hcases with rfl | rfl
    · have h12 : G.Adj (v (i + 1)) (v (i + 2)) := by
        have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
        exact this ▸ hv_adj_add (i + 1)
      exact htf (v i) (v (i + 1)) (v (i + 2)) (hv_adj_add i) h12 hij.symm
    · have h12 : G.Adj (v (j + 1)) (v (j + 2)) := by
        have : j + 1 + 1 = j + 2 := by fin_cases j <;> decide
        exact this ▸ hv_adj_add (j + 1)
      exact htf (v j) (v (j + 1)) (v (j + 2)) (hv_adj_add j) h12 hij
  have hex_u : ∀ i : Fin 5, ∃ u : V, G.Adj (v i) u ∧ u ≠ v (i + 1) ∧ u ≠ v (i + 4) := by
    intro i
    have h1 : v (i + 1) ∈ G.neighborFinset (v i) := (G.mem_neighborFinset _ _).mpr (hv_adj i)
    have h4 : v (i + 4) ∈ G.neighborFinset (v i) := by
      have h41 : i + 4 + 1 = i := by fin_cases i <;> decide
      have h4a : G.Adj (v i) (v (i + 4)) := by
        have := (hv_adj (i + 4)).symm
        rwa [h41] at this
      exact (G.mem_neighborFinset _ _).mpr h4a
    have h14 : v (i + 1) ≠ v (i + 4) := fun h => by
      have := hv_inj h; fin_cases i <;> simp at this
    have hpos : 0 < (((G.neighborFinset (v i)).erase (v (i + 1))).erase (v (i + 4))).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h14.symm, h4⟩),
        Finset.card_erase_of_mem h1, G.card_neighborFinset_eq_degree, hv_deg i]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)),
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1, (Finset.mem_erase.mp hu).1⟩
  choose u hu_adj hu_ne1 hu_ne4 using hex_u
  have hu_only : ∀ (i : Fin 5) (x : V), G.Adj (v i) x → x = v (i + 1) ∨ x = v (i + 4) ∨ x = u i := by
    intro i x hx
    by_contra hno
    push Not at hno
    obtain ⟨h1, h4, hu⟩ := hno
    have h14 : v (i + 1) ≠ v (i + 4) := fun h => by have := hv_inj h; fin_cases i <;> simp at this
    have hsub : ({v (i + 1), v (i + 4), u i, x} : Finset V) ⊆ G.neighborFinset (v i) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr (hv_adj i)
      · have h41 : i + 4 + 1 = i := by fin_cases i <;> decide
        have h4a : G.Adj (v i) (v (i + 4)) := by
          have := (hv_adj (i + 4)).symm
          rwa [h41] at this
        exact (G.mem_neighborFinset _ _).mpr h4a
      · exact (G.mem_neighborFinset _ _).mpr (hu_adj i)
      · exact (G.mem_neighborFinset _ _).mpr hx
    have hcard4 : ({v (i + 1), v (i + 4), u i, x} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h14, Ne.symm (hu_ne1 i), Ne.symm h1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm (hu_ne4 i), Ne.symm h4]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hu]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hv_deg i] at hle
    omega
  -- Every `u i` is outside `range v`.
  have hu_out : ∀ i j : Fin 5, u i ≠ v j := by
    intro i j hij
    have hadj : G.Adj (v i) (v j) := hij ▸ hu_adj i
    rcases hcyc_nadj i j hadj with rfl | rfl
    · exact hu_ne1 i hij
    · have : j = j + 1 + 4 := by fin_cases j <;> decide
      exact hu_ne4 (j + 1) (by rwa [← this])
  -- All `u i` are pairwise distinct (girth >= 5).
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hcases : j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by
      fin_cases i <;> fin_cases j <;> simp_all
    have hno_step1 : ∀ a : Fin 5, u a ≠ u (a + 1) := fun a heq =>
      htf (v a) (v (a + 1)) (u a) (hv_adj a) (heq ▸ hu_adj (a + 1)) (hu_adj a).symm
    have hno_step2 : ∀ a : Fin 5, u a ≠ u (a + 2) := fun a heq => by
      have h12 : G.Adj (v (a + 1)) (v (a + 2)) := by
        have : a + 1 + 1 = a + 2 := by fin_cases a <;> decide
        exact this ▸ hv_adj (a + 1)
      have ha2 : v a ≠ v (a + 2) := fun h => by have := hv_inj h; fin_cases a <;> simp at this
      obtain ⟨w, c, hc, hl⟩ := exists_cycle4 (hv_adj a) h12 (heq ▸ hu_adj (a + 2)) (hu_adj a).symm
        ha2 (Ne.symm (hu_out a (a + 1)))
      exact hno4 w c hc hl
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hno_step1 i hij
    · exact hno_step1 j hij.symm
    · exact hno_step2 i hij
    · exact hno_step2 j hij.symm
  -- No edge between `u i` and `u (i + 1)` (else C4).
  have hu_nadj_succ : ∀ i : Fin 5, ¬ G.Adj (u i) (u (i + 1)) := by
    intro i hadj
    obtain ⟨w, c, hc, hl⟩ := exists_cycle4 (hv_adj i) (hu_adj (i + 1)) hadj.symm (hu_adj i).symm
      (hu_out (i + 1) i).symm (hu_out i (i + 1)).symm
    exact hno4 w c hc hl
  -- No `u i` is adjacent to BOTH `u (i + 2)` and `u (i + 3)` (else C8!).
  have hu_no_both : ∀ i : Fin 5, ¬ (G.Adj (u i) (u (i + 2)) ∧ G.Adj (u i) (u (i + 3))) := by
    intro i ⟨h2, h3⟩
    have h40 : G.Adj (v (i + 4)) (v i) := by
      have h41 : i + 4 + 1 = i := by fin_cases i <;> decide
      have := hv_adj (i + 4)
      rwa [h41] at this
    have h12 : G.Adj (v (i + 1)) (v (i + 2)) := by
      have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      exact this ▸ hv_adj (i + 1)
    have h34 : G.Adj (v (i + 3)) (v (i + 4)) := by
      have : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      exact this ▸ hv_adj (i + 3)
    have vne : ∀ a b : Fin 5, a ≠ b → v a ≠ v b := fun a b h heq => h (hv_inj heq)
    have une : ∀ a b : Fin 5, a ≠ b → u a ≠ u b := fun a b h heq => h (hu_inj heq)
    have di : ∀ a b : Fin 5, (a ≠ b) → (i + a ≠ i + b) := fun a b h heq => h (add_left_cancel heq)
    obtain ⟨w, c, hc, hl⟩ := exists_cycle8
      (hv_adj i) h12 (hu_adj (i + 2)) h2.symm h3 (hu_adj (i + 3)).symm h34 h40
      (vne _ _ (by fin_cases i <;> decide)) (hu_out _ _).symm (hu_out _ _).symm (hu_out _ _).symm
      (vne _ _ (by fin_cases i <;> decide))
      (hu_out _ _).symm (hu_out _ _).symm (hu_out _ _).symm
      (vne _ _ (by fin_cases i <;> decide)) (vne _ _ (by fin_cases i <;> decide))
      (hu_out _ _).symm (hu_out _ _).symm
      (vne _ _ (by fin_cases i <;> decide)) (vne _ _ (by fin_cases i <;> decide))
      (une _ _ (by fin_cases i <;> decide))
      (hu_out _ _) (hu_out _ _)
      (hu_out _ _) (hu_out _ _)
      (hu_out _ _)
    exact hno8 w c hc hl
  -- No common neighbor of `u i` and `u (i + 1)` (else C8!).
  have hu_no_common_succ : ∀ (i : Fin 5) (x : V), G.Adj (u i) x → ¬ G.Adj x (u (i + 1)) := by
    intro i x h1 h2
    have hx_out : ∀ j : Fin 5, x ≠ v j := by
      intro j hxj
      subst hxj
      rcases hu_only j (u i) h1.symm with h | h | h
      · exact hu_out i (j + 1) h
      · exact hu_out i (j + 4) h
      · have hij := hu_inj h
        subst hij
        have : G.Adj (v i) (u (i + 1)) := h2
        rcases hu_only i (u (i + 1)) this with h' | h' | h'
        · exact hu_out (i + 1) (i + 1) h'
        · exact hu_out (i + 1) (i + 4) h'
        · have := hu_inj h'; fin_cases i <;> simp at this
    have h12 : G.Adj (v (i + 1)) (v (i + 2)) := by
      have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      exact this ▸ hv_adj (i + 1)
    have h23 : G.Adj (v (i + 2)) (v (i + 3)) := by
      have : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
      exact this ▸ hv_adj (i + 2)
    have h34 : G.Adj (v (i + 3)) (v (i + 4)) := by
      have : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      exact this ▸ hv_adj (i + 3)
    have h40 : G.Adj (v (i + 4)) (v i) := by
      have h41 : i + 4 + 1 = i := by fin_cases i <;> decide
      have := hv_adj (i + 4)
      rwa [h41] at this
    have vne : ∀ a b : Fin 5, a ≠ b → v a ≠ v b := fun a b h heq => h (hv_inj heq)
    have une : ∀ a b : Fin 5, a ≠ b → u a ≠ u b := fun a b h heq => h (hu_inj heq)
    obtain ⟨w, c, hc, hl⟩ := exists_cycle8
      (hu_adj i) h1 h2 (hu_adj (i + 1)).symm h12 h23 h34 h40
      (hx_out _).symm (hu_out _ _).symm
      (vne _ _ (by fin_cases i <;> decide)) (vne _ _ (by fin_cases i <;> decide))
      (vne _ _ (by fin_cases i <;> decide))
      (une _ _ (by fin_cases i <;> decide))
      (hu_out _ _) (hu_out _ _) (hu_out _ _) (hu_out _ _)
      (hx_out _) (hx_out _) (hx_out _) (hx_out _)
      (hu_out _ _) (hu_out _ _) (hu_out _ _)
      (vne _ _ (by fin_cases i <;> decide)) (vne _ _ (by fin_cases i <;> decide))
      (vne _ _ (by fin_cases i <;> decide))
    exact hno8 w c hc hl
  -- Key structural deduction: if `s(v i, u i)` lies on a 5-cycle, then `u i` MUST be adjacent
  -- to `u (i + 2)` or `u (i + 3)`!
  have hcov_forces_u_adj : ∀ i : Fin 5,
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5 ∧ s(v i, u i) ∈ c.edges) →
      G.Adj (u i) (u (i + 2)) ∨ G.Adj (u i) (u (i + 3)) := by
    intro i ⟨w, c, hc, hlen, hedge⟩
    -- Rotate `c` to start at `v i` and orient so the first step is `v i → u i`.
    have hv_mem : v i ∈ c.support := c.fst_mem_support_of_mem_edges hedge
    let c1 := c.rotate (v i) hv_mem
    have hc1 : c1.IsCycle := hc.rotate hv_mem
    have hc1len : c1.length = 5 := by simp [c1, hlen]
    have hc1edge : s(v i, u i) ∈ c1.edges := by
      have hspec : (c.takeUntil (v i) hv_mem).append (c.dropUntil (v i) hv_mem) = c := Walk.take_spec c hv_mem
      have hmem1 : s(v i, u i) ∈ (c.takeUntil (v i) hv_mem).edges ∨ s(v i, u i) ∈ (c.dropUntil (v i) hv_mem).edges := by
        rw [← List.mem_append, ← Walk.edges_append, hspec]
        exact hedge
      change s(v i, u i) ∈ ((c.dropUntil (v i) hv_mem).append (c.takeUntil (v i) hv_mem)).edges
      rw [Walk.edges_append, List.mem_append]
      exact hmem1.symm
    -- Extract the 5 vertices along `c1`: `c1 = v i - p1 - p2 - p3 - p4 - v i`.
    have hstep : ∃ x y z : V,
        G.Adj (v i) (u i) ∧ G.Adj (u i) x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z (v i) ∧
        z ≠ u i ∧ y ≠ v i ∧ x ≠ v i := by
      cases h1 : c1 with
      | nil => simp [h1] at hc1len
      | @cons _ a _ ha1 q1 =>
        cases q1 with
        | nil => simp [h1] at hc1len
        | @cons _ b _ hab q2 =>
          cases q2 with
          | nil => simp [h1] at hc1len
          | @cons _ d _ hbd q3 =>
            cases q3 with
            | nil => simp [h1] at hc1len
            | @cons _ e _ hde q4 =>
              cases q4 with
              | nil => simp [h1] at hc1len
              | @cons _ f _ hef q5 =>
                cases q5 with
                | nil =>
                  have hnd := (h1 ▸ hc1).support_nodup
                  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
                  have hne_ae : a ≠ e := hnd.1.2.2.1
                  have hne_bv : b ≠ v i := hnd.2.1.2.2
                  have hne_dv : d ≠ v i := hnd.2.2.1.2
                  have hedg' : s(v i, u i) ∈
                      [s(v i, a), s(a, b), s(b, d), s(d, e), s(e, v i)] := by
                    simpa [h1] using hc1edge
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hedg'
                  rcases hedg' with h | h | h | h | h
                  · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨hvu, _⟩
                    · exact ⟨b, d, e, ha1, hab, hbd, hde, hef, hne_ae.symm, hne_dv, hne_bv⟩
                    · exact (ha1.ne hvu).elim
                  · exfalso
                    rcases Sym2.eq_iff.mp h with ⟨hva, _⟩ | ⟨hvb, _⟩
                    · exact ha1.ne hva
                    · exact hne_bv hvb.symm
                  · exfalso
                    rcases Sym2.eq_iff.mp h with ⟨hvb, _⟩ | ⟨hvd, _⟩
                    · exact hne_bv hvb.symm
                    · exact hne_dv hvd.symm
                  · exfalso
                    rcases Sym2.eq_iff.mp h with ⟨hvd, _⟩ | ⟨hve, _⟩
                    · exact hne_dv hvd.symm
                    · exact hef.ne hve.symm
                  · rcases Sym2.eq_iff.mp h with ⟨hve, _⟩ | ⟨hve, hvu⟩
                    · exact (hef.ne hve.symm).elim
                    · subst hvu
                      exact ⟨d, b, a, hef.symm, hde.symm, hbd.symm, hab.symm, ha1.symm,
                        hne_ae, hne_bv, hne_dv⟩
                | cons _ _ => simp [h1] at hc1len
    obtain ⟨x, y, z, _, hux, hxy, hyz, hzv, hzu, hyv, hxv⟩ := hstep
    -- Since `z ~ v i` and `z ≠ u i`, `z` must be `v (i + 1)` or `v (i + 4)`.
    have hz_case : z = v (i + 1) ∨ z = v (i + 4) := by
      rcases hu_only i z hzv.symm with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hzu h).elim
    rcases hz_case with rfl | rfl
    · -- `z = v (i + 1)`. Since `y ~ v (i + 1)` and `y ≠ v i`:
      have hy_case : y = v (i + 2) ∨ y = u (i + 1) := by
        have h14 : (i + 1) + 4 = i := by fin_cases i <;> decide
        have h11 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
        rcases hu_only (i + 1) y hyz.symm with h | h | h
        · exact Or.inl (h11 ▸ h)
        · exact (hyv (h14 ▸ h)).elim
        · exact Or.inr h
      rcases hy_case with rfl | rfl
      · -- `y = v (i + 2)`. Since `x ~ v (i + 2)`:
        have h24 : (i + 2) + 4 = i + 1 := by fin_cases i <;> decide
        have h21 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
        rcases hu_only (i + 2) x hxy.symm with h | h | h
        · exfalso
          have hx3 : x = v (i + 3) := h21 ▸ h
          subst hx3
          have h34 : G.Adj (v (i + 3)) (v (i + 4)) := by
            have : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
            exact this ▸ hv_adj (i + 3)
          have h40 : G.Adj (v (i + 4)) (v i) := by
            have h41 : i + 4 + 1 = i := by fin_cases i <;> decide
            have := hv_adj (i + 4)
            rwa [h41] at this
          obtain ⟨w', c', hc', hl'⟩ := exists_cycle4 (hu_adj i) hux h34 h40
            (fun heq => by have := hv_inj heq; fin_cases i <;> simp at this)
            (hu_out i (i + 4))
          exact hno4 w' c' hc' hl'
        · exfalso
          have hx1 : x = v (i + 1) := h24 ▸ h
          subst hx1
          exact htf (v i) (u i) (v (i + 1)) (hu_adj i) hux (hv_adj i).symm
        · exact Or.inl (h ▸ hux)
      · exact (hu_no_common_succ i x hux hxy).elim
    · -- `z = v (i + 4)`. Symmetric case!
      have hy_case : y = v (i + 3) ∨ y = u (i + 4) := by
        have h41 : (i + 4) + 1 = i := by fin_cases i <;> decide
        have h44 : (i + 4) + 4 = i + 3 := by fin_cases i <;> decide
        rcases hu_only (i + 4) y hyz.symm with h | h | h
        · exact (hyv (h41 ▸ h)).elim
        · exact Or.inl (h44 ▸ h)
        · exact Or.inr h
      rcases hy_case with rfl | rfl
      · have h31 : (i + 3) + 1 = i + 4 := by fin_cases i <;> decide
        have h34 : (i + 3) + 4 = i + 2 := by fin_cases i <;> decide
        rcases hu_only (i + 3) x hxy.symm with h | h | h
        · exfalso
          have hx4 : x = v (i + 4) := h31 ▸ h
          subst hx4
          have h40 : G.Adj (v (i + 4)) (v i) := by
            have h41 : i + 4 + 1 = i := by fin_cases i <;> decide
            have := hv_adj (i + 4)
            rwa [h41] at this
          exact htf (v i) (u i) (v (i + 4)) (hu_adj i) hux h40
        · exfalso
          have hx2 : x = v (i + 2) := h34 ▸ h
          subst hx2
          have h12 : G.Adj (v (i + 1)) (v (i + 2)) := by
            have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
            exact this ▸ hv_adj (i + 1)
          obtain ⟨w', c', hc', hl'⟩ := exists_cycle4 (hu_adj i) hux h12.symm (hv_adj i).symm
            (fun heq => by have := hv_inj heq; fin_cases i <;> simp at this)
            (hu_out i (i + 1))
          exact hno4 w' c' hc' hl'
        · exact Or.inr (h ▸ hux)
      · exfalso
        have h41 : (i + 4) + 1 = i := by fin_cases i <;> decide
        have hux' : G.Adj x (u ((i + 4) + 1)) := by rw [h41]; exact hux.symm
        exact hu_no_common_succ (i + 4) x hxy.symm hux'
  -- Finally, by handshaking parity on the 5 vertices `Fin 5`: if every `i : Fin 5` has
  -- `G.Adj (u i) (u (i + 2)) ∨ G.Adj (u i) (u (i + 3))`, then some `i` has BOTH!
  by_contra hno
  push Not at hno
  have hall : ∀ i : Fin 5, G.Adj (u i) (u (i + 2)) ∨ G.Adj (u i) (u (i + 3)) := fun i =>
    hcov_forces_u_adj i (hno i (u i) (hu_adj i) (hu_out i))
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  have h3 := hall 3
  have h4 := hall 4
  have nb0 := hu_no_both 0
  have nb1 := hu_no_both 1
  have nb2 := hu_no_both 2
  have nb3 := hu_no_both 3
  have nb4 := hu_no_both 4
  rcases h0 with h02 | h03
  · have h24 : ¬ G.Adj (u 2) (u 4) := fun h => nb2 ⟨h, h02.symm⟩
    have h20' : G.Adj (u 2) (u 0) := h02.symm
    rcases h4 with h41 | h42
    · have h13 : ¬ G.Adj (u 1) (u 3) := fun h => nb1 ⟨h, h41.symm⟩
      rcases h3 with h30 | h31
      · exact nb0 ⟨h02, h30.symm⟩
      · exact h13 h31.symm
    · exact h24 h42.symm
  · have h31 : ¬ G.Adj (u 3) (u 1) := fun h => nb3 ⟨h03.symm, h⟩
    rcases h1 with h13 | h14
    · exact h31 h13.symm
    · have h42 : ¬ G.Adj (u 4) (u 2) := fun h => nb4 ⟨h14.symm, h⟩
      rcases h2 with h24 | h20
      · exact h42 h24.symm
      · exact nb0 ⟨h20.symm, h03⟩

/-- Corollary under `hcov`: every all-deg-3 5-cycle has an outgoing edge lying on a simple
`(2^k + 1)`-cycle with `3 ≤ k` (`C_9, C_17, C_33, ...`). -/
theorem tf_cubic_c5_forces_ge9_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    (hcov : ∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges)
    (v : Fin 5 → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    (hv_deg : ∀ i : Fin 5, G.degree (v i) = 3) :
    ∃ (i : Fin 5) (u : V) (k : ℕ) (w : V) (c : G.Walk w w),
      G.Adj (v i) u ∧ (∀ j : Fin 5, u ≠ v j) ∧
      3 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(v i, u) ∈ c.edges := by
  obtain ⟨i, u, hiu, hout, hno5⟩ :=
    tf_cubic_c5_exists_uncovered_ext_edge htf hno4 hno8 v hv_inj hv_adj hv_deg
  obtain ⟨k, w, c, hk, hc, hlen, hedge⟩ := hcov (v i) u hiu
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k = 2 := by omega
    subst hk2
    exact hno5 w c hc (by simpa using hlen) hedge
  exact ⟨i, u, k, w, c, hiu, hout, hk3, hc, hlen, hedge⟩

end TFC5Star

namespace TFInducedP8

open SimpleGraph Finset
open scoped Classical

private theorem mk_cycle3 {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 3 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hca .nil)), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hca.ne]

private theorem mk_cycle4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]

private theorem mk_cycle5 {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 5 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hde.ne, hea.ne,
    hac.symm, had.symm, hbd, hbe, hce]

private theorem mk_cycle6 {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 6 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hde.ne, hef.ne, hfa.ne,
    hac.symm, had.symm, hae.symm, hbd, hbe, hbf, hce, hcf, hdf]

private theorem mk_cycle8 {V : Type*} {G : SimpleGraph V} {a b c d e f g h : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfg : G.Adj f g) (hgh : G.Adj g h) (hha : G.Adj h a)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g) (hbh : b ≠ h)
    (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hdf : d ≠ f) (hdg : d ≠ g) (hdh : d ≠ h)
    (heg : e ≠ g) (heh : e ≠ h)
    (hfh : f ≠ h) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde
    (.cons hef (.cons hfg (.cons hgh (.cons hha .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hde.ne, hef.ne, hfg.ne, hgh.ne, hha.ne,
    hac.symm, had.symm, hae.symm, haf.symm, hag.symm,
    hbd, hbe, hbf, hbg, hbh, hce, hcf, hcg, hch, hdf, hdg, hdh, heg, heh, hfh]

private theorem walk_getElem_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (m : ℕ) (hm : m < p.support.length) : p.support[m]'hm = p.getVert m := by
  induction p generalizing m with
  | nil =>
    have hm0 : m = 0 := by simp only [Walk.support_nil, List.length_singleton] at hm; omega
    subst hm0; rfl
  | @cons a b c hab rest ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih k (by simp only [Walk.support_cons, List.length_cons] at hm; omega)

private theorem cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
    (hc : c.IsCycle) {a b : ℕ} (ha : a < c.length) (hb : b < c.length)
    (hab : c.getVert a = c.getVert b) : a = b := by
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hget : ∀ m (hm : m < c.length), c.support.tail[m]'(by rw [List.length_tail, c.length_support]; omega) = c.getVert (m + 1) := by
    intro m hm
    rw [List.getElem_tail, walk_getElem_support c (m + 1) (by rw [c.length_support]; omega)]
  have hinj_tail : ∀ i j (hi : i < c.length) (hj : j < c.length),
      c.support.tail[i]'(by rw [List.length_tail, c.length_support]; omega) =
      c.support.tail[j]'(by rw [List.length_tail, c.length_support]; omega) → i = j := by
    intro i j hi hj heq
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i, by rw [List.length_tail, c.length_support]; omega⟩)
      (a₂ := ⟨j, by rw [List.length_tail, c.length_support]; omega⟩) heq)
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · exact hb0.symm
    · exfalso
      have h1' : c.support.tail[b - 1]'(by rw [List.length_tail, c.length_support]; omega) = c.getVert b := by
        rw [hget (b - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ b)]
      have h2' : c.support.tail[c.length - 1]'(by rw [List.length_tail, c.length_support]; omega) = c.getVert c.length := by
        rw [hget (c.length - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ c.length)]
      have := hinj_tail (b - 1) (c.length - 1) (by omega) (by omega)
        (by rw [h1', h2', c.getVert_length, ← hab, c.getVert_zero])
      omega
  · by_cases hb0 : b = 0
    · subst hb0
      exfalso
      have h1' : c.support.tail[a - 1]'(by rw [List.length_tail, c.length_support]; omega) = c.getVert a := by
        rw [hget (a - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have h2' : c.support.tail[c.length - 1]'(by rw [List.length_tail, c.length_support]; omega) = c.getVert c.length := by
        rw [hget (c.length - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ c.length)]
      have := hinj_tail (a - 1) (c.length - 1) (by omega) (by omega)
        (by rw [h1', h2', c.getVert_length, hab, c.getVert_zero])
      omega
    · have h1' : c.support.tail[a - 1]'(by rw [List.length_tail, c.length_support]; omega) = c.getVert a := by
        rw [hget (a - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have h2' : c.support.tail[b - 1]'(by rw [List.length_tail, c.length_support]; omega) = c.getVert b := by
        rw [hget (b - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ b)]
      have := hinj_tail (a - 1) (b - 1) (by omega) (by omega) (by rw [h1', h2', hab])
      omega

private theorem exists_walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (a b : V),
      (L = [] → G.Adj a b) →
      (∀ (c : V) (cs : List V), L = c :: cs → G.Adj a c) →
      (∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) →
      (∀ hne : L ≠ [], G.Adj (L.getLast hne) b) →
      ∃ p : G.Walk a b, p.length = L.length + 1 ∧ p.support = a :: (L ++ [b])
  | [], a, b, hnil, _, _, _ => ⟨Walk.cons (hnil rfl) Walk.nil, rfl, rfl⟩
  | c :: rest, a, b, _, hcons, hchain, hlast => by
    have h1 : G.Adj a c := hcons c rest rfl
    obtain ⟨q, hqlen, hqsup⟩ := exists_walk_of_chain rest c b
      (fun h => by subst h; exact hlast (List.cons_ne_nil c []))
      (fun d ds h => by subst h; exact hchain 0 (by simp))
      (fun i hi => hchain (i + 1) (by simpa using hi))
      (fun hne => by simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil c rest))
    exact ⟨Walk.cons h1 q, by simp [hqlen], by simp [hqsup]⟩

private theorem exists_cycle_of_nodup_ring {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
    (hlen : 2 ≤ rest.length) (hnd : (a :: rest).Nodup)
    (hfirst : ∀ hne : rest ≠ [], G.Adj a (rest.head hne))
    (hchain : ∀ i (hi : i + 1 < rest.length), G.Adj rest[i] rest[i + 1])
    (hlast : ∀ hne : rest ≠ [], G.Adj (rest.getLast hne) a) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = rest.length + 1 := by
  cases rest with
  | nil => simp at hlen
  | cons c cs =>
    have h1 : G.Adj a c := hfirst (List.cons_ne_nil c cs)
    obtain ⟨q, hqlen, hqsup⟩ := exists_walk_of_chain cs c a
      (fun h => by subst h; exact hlast (List.cons_ne_nil c []))
      (fun d ds h => by subst h; exact hchain 0 (by simp))
      (fun i hi => hchain (i + 1) (by simpa using hi))
      (fun hne => by simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil c cs))
    have hcs1 : 1 ≤ cs.length := by simp only [List.length_cons] at hlen; omega
    refine ⟨a, Walk.cons h1 q, ?_, by simp [hqlen]⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [hqlen]; omega⟩
    rw [Walk.isPath_def]
    have htail : (Walk.cons h1 q).tail.support = q.support := by simp
    rw [htail, hqsup]
    obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hcons : c :: (cs ++ [a]) = (c :: cs) ++ [a] := rfl
    rw [hcons, List.nodup_append]
    refine ⟨hrest_nd, List.nodup_singleton a, fun x hx y hy eq => ?_⟩
    rw [List.mem_singleton.mp hy] at eq
    exact ha_not (eq ▸ hx)

/-- Every nonempty finite graph with minimum degree at least 2 contains a simple cycle. -/
theorem exists_cycle_of_min_deg_ge2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : Nonempty V) (hdeg2 : ∀ v : V, 2 ≤ G.degree v) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle := by
  -- Pick a longest simple path `p` in `G`.
  have hex_path : ∃ n : ℕ, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n := by
    obtain ⟨v0⟩ := hne
    exact ⟨0, v0, v0, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hle_card : ∀ n, (∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n) → n ≤ Fintype.card V := by
    rintro n ⟨u, v, p, hp, rfl⟩
    have hnd : p.support.Nodup := hp.support_nodup
    have hle : p.support.length ≤ Fintype.card V := by
      have := Finset.card_le_univ p.support.toFinset
      rwa [List.toFinset_card_of_nodup hnd] at this
    have hls := p.length_support
    omega
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    fun n => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  have hSne : S.Nonempty := by
    obtain ⟨v0⟩ := hne
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), v0, v0, Walk.nil, Walk.IsPath.nil, rfl⟩⟩
  let M : ℕ := S.max' hSne
  have hM_mem : M ∈ S := Finset.max'_mem S hSne
  obtain ⟨u, v, p, hp, hplen⟩ := (Finset.mem_filter.mp hM_mem).2
  have hM_max : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ M := by
    intro a b q hq
    have hq_le : q.length ≤ Fintype.card V := hle_card q.length ⟨a, b, q, hq, rfl⟩
    exact Finset.le_max' S q.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), a, b, q, hq, rfl⟩)
  -- Since `G.degree u ≥ 2`, `u` has a neighbor `z` that is NOT the first successor on `p`.
  -- By maximality of `p`, `z` MUST lie in `p.support`, closing a simple cycle!
  have h_all_nbrs_in : ∀ z : V, G.Adj z u → z ∈ p.support := by
    intro z hzu
    by_contra hznot
    have hq : (Walk.cons hzu p).IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨hp, hznot⟩
    have hle := hM_max z v (Walk.cons hzu p) hq
    simp only [Walk.length_cons] at hle
    omega
  cases hp_eq : p with
  | nil =>
    have hpos : 0 < (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; have := hdeg2 u; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hzu : G.Adj z u := ((G.mem_neighborFinset u z).mp hz).symm
    have hmem := h_all_nbrs_in z hzu
    rw [hp_eq, Walk.support_nil, List.mem_singleton] at hmem
    exact (hzu.ne hmem).elim
  | @cons _ u1 _ huu1 q =>
    have hcard : 1 ≤ ((G.neighborFinset u).erase u1).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u u1).mpr huu1),
        G.card_neighborFinset_eq_degree]
      have := hdeg2 u; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset u).erase u1).card)
    have hzu1 : z ≠ u1 := (Finset.mem_erase.mp hz).1
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp (Finset.mem_erase.mp hz).2
    have hz_mem : z ∈ p.support := h_all_nbrs_in z huz.symm
    rw [hp_eq] at hz_mem hp
    have hz_q : z ∈ q.support := by
      rw [Walk.support_cons, List.mem_cons] at hz_mem
      rcases hz_mem with rfl | hmem
      · exact (huz.ne rfl).elim
      · exact hmem
    let qt : G.Walk u1 z := q.takeUntil z hz_q
    have hqt_path : qt.IsPath := hp.of_cons.takeUntil hz_q
    have hu_not_qt : u ∉ qt.support := fun hmem =>
      (Walk.cons_isPath_iff huu1 q).mp hp |>.2 (Walk.support_takeUntil_subset_support q hz_q hmem)
    let r : G.Walk u z := Walk.cons huu1 qt
    have hr_path : r.IsPath := (Walk.cons_isPath_iff huu1 qt).mpr ⟨hqt_path, hu_not_qt⟩
    have hlen_r : 2 ≤ r.length := by
      have hqt_pos : 1 ≤ qt.length := by
        by_contra hlt
        have h0 : qt.length = 0 := by omega
        exact hzu1 (Walk.eq_of_length_eq_zero h0).symm
      simp only [r, Walk.length_cons]
      omega
    refine ⟨z, Walk.cons huz.symm r, ?_⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simpa using hr_path, by simp; omega⟩

/-- Every nonempty finite graph with minimum degree >= 2 has a shortest cycle `c` of length `L`. -/
theorem exists_shortest_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : Nonempty V) (hdeg2 : ∀ v : V, 2 ≤ G.degree v) :
    ∃ (L : ℕ) (w : V) (c : G.Walk w w),
      c.IsCycle ∧ c.length = L ∧ ∀ (w' : V) (c' : G.Walk w' w'), c'.IsCycle → L ≤ c'.length := by
  have hex : ∃ n : ℕ, ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = n := by
    obtain ⟨w, c, hc⟩ := exists_cycle_of_min_deg_ge2 hne hdeg2
    exact ⟨c.length, w, c, hc, rfl⟩
  let L := Nat.find hex
  obtain ⟨w, c, hc, hlen⟩ := Nat.find_spec hex
  refine ⟨L, w, c, hc, hlen, fun w' c' hc' => ?_⟩
  by_contra hlt
  exact Nat.find_min hex (by omega) ⟨w', c', hc', rfl⟩

/-- A shortest cycle is automatically induced (chordless): any adjacency `c.getVert i ~ c.getVert j`
with `i < j < L` satisfies `j = i + 1 ∨ (i = 0 ∧ j + 1 = L)`. -/
theorem shortest_cycle_chordless {V : Type*} {G : SimpleGraph V} {w : V}
    (c : G.Walk w w) (hc : c.IsCycle)
    (hmin : ∀ (w' : V) (c' : G.Walk w' w'), c'.IsCycle → c.length ≤ c'.length)
    {i j : ℕ} (hi : i < j) (hj : j < c.length)
    (hadj : G.Adj (c.getVert i) (c.getVert j)) :
    j = i + 1 ∨ (i = 0 ∧ j + 1 = c.length) := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  have h3 := hc.three_le_length
  -- Build the short cycle `c.getVert i, c.getVert (i+1), ..., c.getVert j, c.getVert i`
  -- of length `j - i + 1 < c.length` (when `j - i + 1 < c.length`)!
  have hlen_lt : j - i + 1 < c.length := by
    by_cases hi0 : i = 0
    · have := h2 hi0; omega
    · omega
  let d : ℕ := j - i
  have hd2 : 2 ≤ d := by omega
  let rest : List V := (List.range d).map (fun t => c.getVert (i + 1 + t))
  have hnd : (c.getVert i :: rest).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      simp only [rest, List.mem_map, List.mem_range] at hmem
      obtain ⟨t, ht, hteq⟩ := hmem
      have := cycle_getVert_inj c hc (by omega) (by omega) hteq
      omega
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have := cycle_getVert_inj c hc (by omega) (by omega) hab
      omega
  obtain ⟨w', c', hc', hc'len⟩ := exists_cycle_of_nodup_ring (a := c.getVert i) (rest := rest)
    (by simp [rest]; omega) hnd
    (fun hne => by
      rw [List.head_eq_getElem_zero hne]
      simp only [rest, List.getElem_map, List.getElem_range]
      exact c.adj_getVert_succ (by omega))
    (fun t ht => by
      simp only [rest, List.length_map, List.length_range] at ht
      simp only [rest, List.getElem_map, List.getElem_range]
      have hstep : i + 1 + (t + 1) = (i + 1 + t) + 1 := by omega
      rw [hstep]
      exact c.adj_getVert_succ (by omega))
    (fun hne => by
      rw [List.getLast_eq_getElem]
      simp only [rest, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      have hlast : i + 1 + (d - 1) = j := by omega
      rw [hlast]
      exact hadj.symm)
  have hle := hmin w' c' hc'
  simp only [rest, List.length_map, List.length_range] at hc'len
  omega

/-- Helper: extract 2 distinct neighbors of `u` avoiding a forbidden neighbor `v`. -/
private theorem exists_two_other_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v) {u v : V} (huv : G.Adj u v) :
    ∃ x₁ x₂ : V, x₁ ≠ x₂ ∧ x₁ ≠ v ∧ x₂ ≠ v ∧ G.Adj u x₁ ∧ G.Adj u x₂ := by
  have hcard : 2 ≤ ((G.neighborFinset u).erase v).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
      G.card_neighborFinset_eq_degree]
    have := hmin u; omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset u).erase v).card)
  exact ⟨x₁, x₂, hne, (Finset.mem_erase.mp hx₁).1, (Finset.mem_erase.mp hx₂).1,
    (G.mem_neighborFinset u x₁).mp (Finset.mem_erase.mp hx₁).2,
    (G.mem_neighborFinset u x₂).mp (Finset.mem_erase.mp hx₂).2⟩

/-- Helper: extract a neighbor of `u` avoiding two distinct neighbors `a` and `b`. -/
private theorem exists_third_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v) {u a b : V} (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ∃ x : V, x ≠ a ∧ x ≠ b ∧ G.Adj u x := by
  have hcard : 1 ≤ (((G.neighborFinset u).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset u b).mpr hub⟩),
      Finset.card_erase_of_mem ((G.mem_neighborFinset u a).mpr hua),
      G.card_neighborFinset_eq_degree]
    have := hmin u; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset u).erase a).erase b).card)
  exact ⟨x, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1,
    (G.mem_neighborFinset u x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))⟩

/-- Helper: construct an explicit `Fin 8 → V` induced `P_8` from 8 named vertices with all
pairwise non-equalities, consecutive adjacencies, and non-consecutive non-adjacencies. -/
private theorem mk_induced_p8 {V : Type*} {G : SimpleGraph V}
    {a0 a1 a2 a3 a4 a5 a6 a7 : V}
    (e01 : G.Adj a0 a1) (e12 : G.Adj a1 a2) (e23 : G.Adj a2 a3) (e34 : G.Adj a3 a4)
    (e45 : G.Adj a4 a5) (e56 : G.Adj a5 a6) (e67 : G.Adj a6 a7)
    (n02 : a0 ≠ a2 ∧ ¬ G.Adj a0 a2) (n03 : a0 ≠ a3 ∧ ¬ G.Adj a0 a3) (n04 : a0 ≠ a4 ∧ ¬ G.Adj a0 a4)
    (n05 : a0 ≠ a5 ∧ ¬ G.Adj a0 a5) (n06 : a0 ≠ a6 ∧ ¬ G.Adj a0 a6) (n07 : a0 ≠ a7 ∧ ¬ G.Adj a0 a7)
    (n13 : a1 ≠ a3 ∧ ¬ G.Adj a1 a3) (n14 : a1 ≠ a4 ∧ ¬ G.Adj a1 a4) (n15 : a1 ≠ a5 ∧ ¬ G.Adj a1 a5)
    (n16 : a1 ≠ a6 ∧ ¬ G.Adj a1 a6) (n17 : a1 ≠ a7 ∧ ¬ G.Adj a1 a7)
    (n24 : a2 ≠ a4 ∧ ¬ G.Adj a2 a4) (n25 : a2 ≠ a5 ∧ ¬ G.Adj a2 a5) (n26 : a2 ≠ a6 ∧ ¬ G.Adj a2 a6)
    (n27 : a2 ≠ a7 ∧ ¬ G.Adj a2 a7)
    (n35 : a3 ≠ a5 ∧ ¬ G.Adj a3 a5) (n36 : a3 ≠ a6 ∧ ¬ G.Adj a3 a6) (n37 : a3 ≠ a7 ∧ ¬ G.Adj a3 a7)
    (n46 : a4 ≠ a6 ∧ ¬ G.Adj a4 a6) (n47 : a4 ≠ a7 ∧ ¬ G.Adj a4 a7)
    (n57 : a5 ≠ a7 ∧ ¬ G.Adj a5 a7) :
    ∃ f : Fin 8 → V, Function.Injective f ∧
      ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  let f : Fin 8 → V := fun i =>
    match i.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact e01.ne hij | exact e01.ne.symm hij
      | exact e12.ne hij | exact e12.ne.symm hij
      | exact e23.ne hij | exact e23.ne.symm hij
      | exact e34.ne hij | exact e34.ne.symm hij
      | exact e45.ne hij | exact e45.ne.symm hij
      | exact e56.ne hij | exact e56.ne.symm hij
      | exact e67.ne hij | exact e67.ne.symm hij
      | exact n02.1 hij | exact n02.1.symm hij | exact n03.1 hij | exact n03.1.symm hij
      | exact n04.1 hij | exact n04.1.symm hij | exact n05.1 hij | exact n05.1.symm hij
      | exact n06.1 hij | exact n06.1.symm hij | exact n07.1 hij | exact n07.1.symm hij
      | exact n13.1 hij | exact n13.1.symm hij | exact n14.1 hij | exact n14.1.symm hij
      | exact n15.1 hij | exact n15.1.symm hij | exact n16.1 hij | exact n16.1.symm hij
      | exact n17.1 hij | exact n17.1.symm hij | exact n24.1 hij | exact n24.1.symm hij
      | exact n25.1 hij | exact n25.1.symm hij | exact n26.1 hij | exact n26.1.symm hij
      | exact n27.1 hij | exact n27.1.symm hij | exact n35.1 hij | exact n35.1.symm hij
      | exact n36.1 hij | exact n36.1.symm hij | exact n37.1 hij | exact n37.1.symm hij
      | exact n46.1 hij | exact n46.1.symm hij | exact n47.1 hij | exact n47.1.symm hij
      | exact n57.1 hij | exact n57.1.symm hij
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [f]
    all_goals first
      | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm
      | exact e34 | exact e34.symm | exact e45 | exact e45.symm | exact e56 | exact e56.symm
      | exact e67 | exact e67.symm
      | exact G.loopless _
      | exact n02.2 | exact (fun h => n02.2 (SimpleGraph.Adj.symm h)) | exact n03.2 | exact (fun h => n03.2 (SimpleGraph.Adj.symm h))
      | exact n04.2 | exact (fun h => n04.2 (SimpleGraph.Adj.symm h)) | exact n05.2 | exact (fun h => n05.2 (SimpleGraph.Adj.symm h))
      | exact n06.2 | exact (fun h => n06.2 (SimpleGraph.Adj.symm h)) | exact n07.2 | exact (fun h => n07.2 (SimpleGraph.Adj.symm h))
      | exact n13.2 | exact (fun h => n13.2 (SimpleGraph.Adj.symm h)) | exact n14.2 | exact (fun h => n14.2 (SimpleGraph.Adj.symm h))
      | exact n15.2 | exact (fun h => n15.2 (SimpleGraph.Adj.symm h)) | exact n16.2 | exact (fun h => n16.2 (SimpleGraph.Adj.symm h))
      | exact n17.2 | exact (fun h => n17.2 (SimpleGraph.Adj.symm h)) | exact n24.2 | exact (fun h => n24.2 (SimpleGraph.Adj.symm h))
      | exact n25.2 | exact (fun h => n25.2 (SimpleGraph.Adj.symm h)) | exact n26.2 | exact (fun h => n26.2 (SimpleGraph.Adj.symm h))
      | exact n27.2 | exact (fun h => n27.2 (SimpleGraph.Adj.symm h)) | exact n35.2 | exact (fun h => n35.2 (SimpleGraph.Adj.symm h))
      | exact n36.2 | exact (fun h => n36.2 (SimpleGraph.Adj.symm h)) | exact n37.2 | exact (fun h => n37.2 (SimpleGraph.Adj.symm h))
      | exact n46.2 | exact (fun h => n46.2 (SimpleGraph.Adj.symm h)) | exact n47.2 | exact (fun h => n47.2 (SimpleGraph.Adj.symm h))
      | exact n57.2 | exact (fun h => n57.2 (SimpleGraph.Adj.symm h))

/-- Full Gao-Shan (2022) P8-free theorem for triangle-free graphs of minimum degree >= 3:
every finite nonempty triangle-free {C4, C8}-free graph with `3 <= G.degree v` for all `v`
contains an induced 8-vertex path `P_8`! -/
theorem exists_induced_p8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : Nonempty V) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8) :
    ∃ f : Fin 8 → V, Function.Injective f ∧
      ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  obtain ⟨L, w0, c, hc, hclen, hminL⟩ := exists_shortest_cycle (G := G) hne (fun v => by have := hmin v; omega)
  have hno3 : ∀ (w : V) (p : G.Walk w w), p.IsCycle → p.length ≠ 3 := by
    intro w p hp h3
    have h01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
    have h12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
    have h23 : G.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
    have h3eq : p.getVert 3 = p.getVert 0 := by rw [← h3, p.getVert_length, p.getVert_zero]
    rw [h3eq] at h23
    exact htf _ _ _ h01 h12 h23
  have hL5 : 5 ≤ L := by
    have h3 := hc.three_le_length
    have hn3 := hno3 w0 c hc
    have hn4 := hno4 w0 c hc
    omega
  have hLne8 : L ≠ 8 := fun h => hno8 w0 c hc (by omega)
  have hminC : ∀ (w' : V) (c' : G.Walk w' w'), c'.IsCycle → c.length ≤ c'.length := fun w' c' hc' =>
    hclen ▸ hminL w' c' hc'
  have hadj_succ : ∀ i : ℕ, i < L → G.Adj (c.getVert i) (c.getVert (i + 1)) := fun i hi =>
    c.adj_getVert_succ (by omega)
  have hadj_wrap : G.Adj (c.getVert (L - 1)) (c.getVert 0) := by
    have h := c.adj_getVert_succ (i := L - 1) (by omega)
    have h1 : L - 1 + 1 = c.length := by omega
    rw [h1, c.getVert_length] at h
    rw [c.getVert_zero]
    exact h
  have hinj : ∀ a b : ℕ, a < L → b < L → c.getVert a = c.getVert b → a = b := fun a b ha hb h =>
    cycle_getVert_inj c hc (by omega) (by omega) h
  have hchord : ∀ a b : ℕ, a < b → b < L → G.Adj (c.getVert a) (c.getVert b) →
      b = a + 1 ∨ (a = 0 ∧ b + 1 = L) := fun a b ha hb h => by
    have := shortest_cycle_chordless c hc hminC ha (by omega) h
    omega
  -- Split into the 4 cases: `9 <= L`, `L = 7`, `L = 6`, `L = 5`.
  by_cases hL9 : 9 ≤ L
  · -- Case 1: `L >= 9` — 8 consecutive vertices of the shortest cycle `c` form an induced `P_8`!
    refine ⟨fun i => c.getVert i.val, fun i j hij => Fin.ext (hinj i.val j.val (by omega) (by omega) hij),
      fun i j => ?_⟩
    constructor
    · intro hadj
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · rcases hchord i.val j.val hlt (by omega) hadj with h | ⟨_, h⟩
        · exact Or.inl h.symm
        · omega
      · exact (hadj.ne (by rw [Fin.ext heq])).elim
      · rcases hchord j.val i.val hgt (by omega) hadj.symm with h | ⟨_, h⟩
        · exact Or.inr h.symm
        · omega
    · rintro (h | h)
      · dsimp only; rw [← h]; exact hadj_succ i.val (by omega)
      · dsimp only; rw [← h]; exact (hadj_succ j.val (by omega)).symm
  · have hL_567 : L = 5 ∨ L = 6 ∨ L = 7 := by omega
    rcases hL_567 with hL5eq | hL6eq | hL7eq
    · -- Case 4: `L = 5` (girth = 5, no C3, C4, C8).
      let v0 := c.getVert 0
      let v1 := c.getVert 1
      let v2 := c.getVert 2
      let v3 := c.getVert 3
      let v4 := c.getVert 4
      have e01 : G.Adj v0 v1 := hadj_succ 0 (by omega)
      have e12 : G.Adj v1 v2 := hadj_succ 1 (by omega)
      have e23 : G.Adj v2 v3 := hadj_succ 2 (by omega)
      have e34 : G.Adj v3 v4 := hadj_succ 3 (by omega)
      have e40 : G.Adj v4 v0 := by simpa [v4, v0, hL5eq] using hadj_wrap
      have vne : ∀ a b : ℕ, a < 5 → b < 5 → a ≠ b → c.getVert a ≠ c.getVert b := fun a b ha hb hne h =>
        hne (hinj a b (by omega) (by omega) h)
      have n02v : ¬ G.Adj v0 v2 := fun h => htf v0 v1 v2 e01 e12 h.symm
      have n03v : ¬ G.Adj v0 v3 := fun h => htf v0 v3 v4 h e34 e40
      have n13v : ¬ G.Adj v1 v3 := fun h => htf v1 v2 v3 e12 e23 h.symm
      -- Step 1: `u0 ∈ N(v0) \ {v1, v4}`.
      obtain ⟨u0, hu01, hu04, hv0u0⟩ := exists_third_nbr hmin e01 e40.symm (vne 1 4 (by omega) (by omega) (by omega))
      have hu0_ne_v0 : u0 ≠ v0 := hv0u0.ne.symm
      have hu0_n1 : ¬ G.Adj u0 v1 := fun h => htf v0 u0 v1 hv0u0 h e01.symm
      have hu0_n4 : ¬ G.Adj u0 v4 := fun h => htf v0 u0 v4 hv0u0 h e40
      have hu0_ne_v2 : u0 ≠ v2 := fun h => n02v (h ▸ hv0u0)
      have hu0_ne_v3 : u0 ≠ v3 := fun h => n03v (h ▸ hv0u0)
      have hu0_n2 : ¬ G.Adj u0 v2 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 h e12.symm e01.symm (vne 0 2 (by omega) (by omega) (by omega)) hu01
        exact hno4 w p hp hl
      have hu0_n3 : ¬ G.Adj u0 v3 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 h e34 e40 (vne 0 3 (by omega) (by omega) (by omega)) hu04
        exact hno4 w p hp hl
      -- Step 2: pick `x ∈ N(u0) \ {v0}` with NO neighbor on `{v0, v1, v2, v3, v4}`!
      obtain ⟨x1, x2, hx12, hx1v0, hx2v0, hu0x1, hu0x2⟩ := exists_two_other_nbrs hmin hv0u0.symm
      have hx_basic : ∀ x : V, x ≠ v0 → G.Adj u0 x →
          x ≠ v1 ∧ x ≠ v2 ∧ x ≠ v3 ∧ x ≠ v4 ∧ ¬ G.Adj x v0 ∧ ¬ G.Adj x v1 ∧ ¬ G.Adj x v4 := by
        intro x hxv0 hux
        have hx1 : x ≠ v1 := fun h => hu0_n1 (h ▸ hux)
        have hx2 : x ≠ v2 := fun h => hu0_n2 (h ▸ hux)
        have hx3 : x ≠ v3 := fun h => hu0_n3 (h ▸ hux)
        have hx4 : x ≠ v4 := fun h => hu0_n4 (h ▸ hux)
        have hnx0 : ¬ G.Adj x v0 := fun h => htf v0 u0 x hv0u0 hux h
        have hnx1 : ¬ G.Adj x v1 := fun h => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 hux h e01.symm hxv0.symm hu01
          exact hno4 w p hp hl
        have hnx4 : ¬ G.Adj x v4 := fun h => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 hux h e40 hxv0.symm hu04
          exact hno4 w p hp hl
        exact ⟨hx1, hx2, hx3, hx4, hnx0, hnx1, hnx4⟩
      have hx_exists : ∃ x : V, x ≠ v0 ∧ G.Adj u0 x ∧ ¬ G.Adj x v2 ∧ ¬ G.Adj x v3 := by
        by_contra hno
        push Not at hno
        have h1 : G.Adj x1 v2 ∨ G.Adj x1 v3 := by
          by_cases h : G.Adj x1 v2; exact Or.inl h; exact Or.inr (hno x1 hx1v0 hu0x1 h)
        have h2 : G.Adj x2 v2 ∨ G.Adj x2 v3 := by
          by_cases h : G.Adj x2 v2; exact Or.inl h; exact Or.inr (hno x2 hx2v0 hu0x2 h)
        have hb1 := hx_basic x1 hx1v0 hu0x1
        have hb2 := hx_basic x2 hx2v0 hu0x2
        have hnot_both2 : ¬ (G.Adj x1 v2 ∧ G.Adj x2 v2) := fun ⟨a, b⟩ => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hu0x1 a b.symm hu0x2.symm hu0_ne_v2 hx12
          exact hno4 w p hp hl
        have hnot_both3 : ¬ (G.Adj x1 v3 ∧ G.Adj x2 v3) := fun ⟨a, b⟩ => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hu0x1 a b.symm hu0x2.symm hu0_ne_v3 hx12
          exact hno4 w p hp hl
        have hc8 : ∀ (a b : V), a ≠ b → a ≠ v0 → b ≠ v0 → G.Adj u0 a → G.Adj u0 b →
            G.Adj a v2 → G.Adj b v3 → False := by
          intro a b hab hav0 hbv0 hua hub ha2 hb3
          have hba := hx_basic a hav0 hua
          have hbb := hx_basic b hbv0 hub
          obtain ⟨w, p, hp, hl⟩ := mk_cycle8
            e01 e12 ha2.symm hua.symm hub hb3 e34 e40
            (vne 0 2 (by omega) (by omega) (by omega)) hav0.symm hu0_ne_v0.symm hbv0.symm (vne 0 3 (by omega) (by omega) (by omega))
            hba.1.symm hu01.symm hbb.1.symm (vne 1 3 (by omega) (by omega) (by omega)) (vne 1 4 (by omega) (by omega) (by omega))
            hu0_ne_v2.symm hbb.2.1.symm (vne 2 3 (by omega) (by omega) (by omega)) (vne 2 4 (by omega) (by omega) (by omega))
            hab hba.2.2.1 hba.2.2.2.1
            hu0_ne_v3 hu04
            hbb.2.2.2.1
          exact hno8 w p hp hl
        rcases h1 with h12 | h13 <;> rcases h2 with h22 | h23
        · exact hnot_both2 ⟨h12, h22⟩
        · exact hc8 x1 x2 hx12 hx1v0 hx2v0 hu0x1 hu0x2 h12 h23
        · exact hc8 x2 x1 hx12.symm hx2v0 hx1v0 hu0x2 hu0x1 h22 h13
        · exact hnot_both3 ⟨h13, h23⟩
      obtain ⟨x, hxv0, hu0x, hnx2, hnx3⟩ := hx_exists
      have hxb := hx_basic x hxv0 hu0x
      -- Step 3: pick `y ∈ N(x) \ {u0}` with NO neighbor in `{u0, v0, v1, v2, v3, v4}`!
      obtain ⟨y1, y2, hy12, hy1u0, hy2u0, hxy1, hxy2⟩ := exists_two_other_nbrs hmin hu0x.symm
      have hy_basic : ∀ y : V, y ≠ u0 → G.Adj x y →
          y ≠ v0 ∧ y ≠ v1 ∧ y ≠ v2 ∧ y ≠ v3 ∧ y ≠ v4 ∧
          ¬ G.Adj y u0 ∧ ¬ G.Adj y v0 ∧ ¬ G.Adj y v1 ∧ ¬ G.Adj y v4 := by
        intro y hyu0 hxy
        have hyv0 : y ≠ v0 := fun h => hxb.2.2.2.2.1 (h ▸ hxy)
        have hyv1 : y ≠ v1 := fun h => hxb.2.2.2.2.2.1 (h ▸ hxy)
        have hyv2 : y ≠ v2 := fun h => hnx2 (h ▸ hxy)
        have hyv3 : y ≠ v3 := fun h => hnx3 (h ▸ hxy)
        have hyv4 : y ≠ v4 := fun h => hxb.2.2.2.2.2.2 (h ▸ hxy)
        have hnyu0 : ¬ G.Adj y u0 := fun h => htf u0 x y hu0x hxy h
        have hnyv0 : ¬ G.Adj y v0 := fun h => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 hu0x hxy h hxv0.symm hyu0.symm
          exact hno4 w p hp hl
        have hnyv1 : ¬ G.Adj y v1 := fun h => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle8
            hxy.symm hu0x.symm hv0u0.symm e40.symm e34.symm e23.symm e12.symm h.symm
            hyu0 hyv0 hyv4 hyv3 hyv2
            hxv0 hxb.2.2.2.1 hxb.2.2.1 hxb.2.1 hxb.1
            hu04 hu0_ne_v3 hu0_ne_v2 hu01
            (vne 0 3 (by omega) (by omega) (by omega)) (vne 0 2 (by omega) (by omega) (by omega)) (vne 0 1 (by omega) (by omega) (by omega))
            (vne 4 2 (by omega) (by omega) (by omega)) (vne 4 1 (by omega) (by omega) (by omega))
            (vne 3 1 (by omega) (by omega) (by omega))
          exact hno8 w p hp hl
        have hnyv4 : ¬ G.Adj y v4 := fun h => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle8
            hxy.symm hu0x.symm hv0u0.symm e01 e12 e23 e34 h.symm
            hyu0 hyv0 hyv1 hyv2 hyv3
            hxv0 hxb.1 hxb.2.1 hxb.2.2.1 hxb.2.2.2.1
            hu01 hu0_ne_v2 hu0_ne_v3 hu04
            (vne 0 2 (by omega) (by omega) (by omega)) (vne 0 3 (by omega) (by omega) (by omega)) (vne 0 4 (by omega) (by omega) (by omega))
            (vne 1 3 (by omega) (by omega) (by omega)) (vne 1 4 (by omega) (by omega) (by omega))
            (vne 2 4 (by omega) (by omega) (by omega))
          exact hno8 w p hp hl
        exact ⟨hyv0, hyv1, hyv2, hyv3, hyv4, hnyu0, hnyv0, hnyv1, hnyv4⟩
      have hy_exists : ∃ y : V, y ≠ u0 ∧ G.Adj x y ∧ ¬ G.Adj y v2 ∧ ¬ G.Adj y v3 := by
        by_contra hno
        push Not at hno
        have h1 : G.Adj y1 v2 ∨ G.Adj y1 v3 := by
          by_cases h : G.Adj y1 v2; exact Or.inl h; exact Or.inr (hno y1 hy1u0 hxy1 h)
        have h2 : G.Adj y2 v2 ∨ G.Adj y2 v3 := by
          by_cases h : G.Adj y2 v2; exact Or.inl h; exact Or.inr (hno y2 hy2u0 hxy2 h)
        have hnot_both2 : ¬ (G.Adj y1 v2 ∧ G.Adj y2 v2) := fun ⟨a, b⟩ => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hxy1 a b.symm hxy2.symm hxb.2.1 hy12
          exact hno4 w p hp hl
        have hnot_both3 : ¬ (G.Adj y1 v3 ∧ G.Adj y2 v3) := fun ⟨a, b⟩ => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hxy1 a b.symm hxy2.symm hxb.2.2.1 hy12
          exact hno4 w p hp hl
        have hc8 : ∀ (a b : V), a ≠ b → a ≠ u0 → b ≠ u0 → G.Adj x a → G.Adj x b →
            G.Adj a v2 → G.Adj b v3 → False := by
          intro a b hab hau0 hbu0 hxa hxb' ha2 hb3
          have hba := hy_basic a hau0 hxa
          have hbb := hy_basic b hbu0 hxb'
          obtain ⟨w, p, hp, hl⟩ := mk_cycle8
            hxa.symm hxb' hb3 e34 e40 e01 e12 ha2.symm
            hab hba.2.2.2.1 hba.2.2.2.2.1 hba.1 hba.2.1
            hxb.2.2.1 hxb.2.2.2.1 hxv0 hxb.1 hxb.2.1
            hbb.2.2.2.2.1 hbb.1 hbb.2.1 hbb.2.2.1
            (vne 3 0 (by omega) (by omega) (by omega)) (vne 3 1 (by omega) (by omega) (by omega)) (vne 3 2 (by omega) (by omega) (by omega))
            (vne 4 1 (by omega) (by omega) (by omega)) (vne 4 2 (by omega) (by omega) (by omega))
            (vne 0 2 (by omega) (by omega) (by omega))
          exact hno8 w p hp hl
        rcases h1 with h12 | h13 <;> rcases h2 with h22 | h23
        · exact hnot_both2 ⟨h12, h22⟩
        · exact hc8 y1 y2 hy12 hy1u0 hy2u0 hxy1 hxy2 h12 h23
        · exact hc8 y2 y1 hy12.symm hy2u0 hy1u0 hxy2 hxy1 h22 h13
        · exact hnot_both3 ⟨h13, h23⟩
      obtain ⟨y, hyu0, hxy, hny2, hny3⟩ := hy_exists
      have hyb := hy_basic y hyu0 hxy
      -- Step 4: pick `z ∈ N(y) \ {x}` with NO neighbor in `{x, u0, v0, v1, v2, v3}`!
      obtain ⟨z1, z2, hz12, hz1x, hz2x, hyz1, hyz2⟩ := exists_two_other_nbrs hmin hxy.symm
      have hz_basic : ∀ z : V, z ≠ x → G.Adj y z →
          z ≠ u0 ∧ z ≠ v0 ∧ z ≠ v1 ∧ z ≠ v2 ∧ z ≠ v3 ∧ z ≠ v4 ∧
          ¬ G.Adj z x ∧ ¬ G.Adj z u0 ∧ ¬ G.Adj z v2 ∧ ¬ G.Adj z v3 := by
        intro z hzx hyz
        have hzu0 : z ≠ u0 := fun h => hyb.2.2.2.2.2.1 (h ▸ hyz)
        have hzv0 : z ≠ v0 := fun h => hyb.2.2.2.2.2.2.1 (h ▸ hyz)
        have hzv1 : z ≠ v1 := fun h => hyb.2.2.2.2.2.2.2.1 (h ▸ hyz)
        have hzv2 : z ≠ v2 := fun h => hny2 (h ▸ hyz)
        have hzv3 : z ≠ v3 := fun h => hny3 (h ▸ hyz)
        have hzv4 : z ≠ v4 := fun h => hyb.2.2.2.2.2.2.2.2 (h ▸ hyz)
        have hnzx : ¬ G.Adj z x := fun h => htf x y z hxy hyz h
        have hnzu0 : ¬ G.Adj z u0 := fun h => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hu0x hxy hyz h hyu0.symm hzx.symm
          exact hno4 w p hp hl
        have hnzv2 : ¬ G.Adj z v2 := fun h => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle8
            hyz.symm hxy.symm hu0x.symm hv0u0.symm e40.symm e34.symm e23.symm h.symm
            hzx hzu0 hzv0 hzv4 hzv3
            hyu0 hyb.1 hyb.2.2.2.2.1 hyb.2.2.2.1 hyb.2.2.1
            hxv0 hxb.2.2.2.1 hxb.2.2.1 hxb.2.1
            hu04 hu0_ne_v3 hu0_ne_v2
            (vne 0 3 (by omega) (by omega) (by omega)) (vne 0 2 (by omega) (by omega) (by omega))
            (vne 4 2 (by omega) (by omega) (by omega))
          exact hno8 w p hp hl
        have hnzv3 : ¬ G.Adj z v3 := fun h => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle8
            hyz.symm hxy.symm hu0x.symm hv0u0.symm e01 e12 e23 h.symm
            hzx hzu0 hzv0 hzv1 hzv2
            hyu0 hyb.1 hyb.2.1 hyb.2.2.1 hyb.2.2.2.1
            hxv0 hxb.1 hxb.2.1 hxb.2.2.1
            hu01 hu0_ne_v2 hu0_ne_v3
            (vne 0 2 (by omega) (by omega) (by omega)) (vne 0 3 (by omega) (by omega) (by omega))
            (vne 1 3 (by omega) (by omega) (by omega))
          exact hno8 w p hp hl
        exact ⟨hzu0, hzv0, hzv1, hzv2, hzv3, hzv4, hnzx, hnzu0, hnzv2, hnzv3⟩
      have hz_exists : ∃ z : V, z ≠ x ∧ G.Adj y z ∧ ¬ G.Adj z v0 ∧ ¬ G.Adj z v1 := by
        by_contra hno
        push Not at hno
        have h1 : G.Adj z1 v0 ∨ G.Adj z1 v1 := by
          by_cases h : G.Adj z1 v0; exact Or.inl h; exact Or.inr (hno z1 hz1x hyz1 h)
        have h2 : G.Adj z2 v0 ∨ G.Adj z2 v1 := by
          by_cases h : G.Adj z2 v0; exact Or.inl h; exact Or.inr (hno z2 hz2x hyz2 h)
        have hnot_both0 : ¬ (G.Adj z1 v0 ∧ G.Adj z2 v0) := fun ⟨a, b⟩ => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hyz1 a b.symm hyz2.symm hyb.1 hz12
          exact hno4 w p hp hl
        have hnot_both1 : ¬ (G.Adj z1 v1 ∧ G.Adj z2 v1) := fun ⟨a, b⟩ => by
          obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hyz1 a b.symm hyz2.symm hyb.2.1 hz12
          exact hno4 w p hp hl
        have hc8 : ∀ (a b : V), a ≠ b → a ≠ x → b ≠ x → G.Adj y a → G.Adj y b →
            G.Adj a v0 → G.Adj b v1 → False := by
          intro a b hab hax hbx hya hyb' ha0 hb1
          have hba := hz_basic a hax hya
          have hbb := hz_basic b hbx hyb'
          obtain ⟨w, p, hp, hl⟩ := mk_cycle8
            hya.symm hyb' hb1 e12 e23 e34 e40 ha0.symm
            hab hba.2.2.1 hba.2.2.2.1 hba.2.2.2.2.1 hba.2.2.2.2.2.1
            hyb.2.1 hyb.2.2.1 hyb.2.2.2.1 hyb.2.2.2.2.1 hyb.1
            hbb.2.2.2.1 hbb.2.2.2.2.1 hbb.2.2.2.2.2.1 hbb.2.1
            (vne 1 3 (by omega) (by omega) (by omega)) (vne 1 4 (by omega) (by omega) (by omega)) (vne 1 0 (by omega) (by omega) (by omega))
            (vne 2 4 (by omega) (by omega) (by omega)) (vne 2 0 (by omega) (by omega) (by omega))
            (vne 3 0 (by omega) (by omega) (by omega))
          exact hno8 w p hp hl
        rcases h1 with h10 | h11 <;> rcases h2 with h20 | h21
        · exact hnot_both0 ⟨h10, h20⟩
        · exact hc8 z1 z2 hz12 hz1x hz2x hyz1 hyz2 h10 h21
        · exact hc8 z2 z1 hz12.symm hz2x hz1x hyz2 hyz1 h20 h11
        · exact hnot_both1 ⟨h11, h21⟩
      obtain ⟨z, hzx, hyz, hnz0, hnz1⟩ := hz_exists
      have hzb := hz_basic z hzx hyz
      exact mk_induced_p8 hyz.symm hxy.symm hu0x.symm hv0u0.symm e01 e12 e23
        ⟨hzx, hzb.2.2.2.2.2.2.1⟩ ⟨hzb.1, hzb.2.2.2.2.2.2.2.1⟩ ⟨hzb.2.1, hnz0⟩ ⟨hzb.2.2.1, hnz1⟩
        ⟨hzb.2.2.2.1, hzb.2.2.2.2.2.2.2.2.1⟩ ⟨hzb.2.2.2.2.1, hzb.2.2.2.2.2.2.2.2.2⟩
        ⟨hyu0, hyb.2.2.2.2.2.1⟩ ⟨hyb.1, hyb.2.2.2.2.2.2.1⟩ ⟨hyb.2.1, hyb.2.2.2.2.2.2.2.1⟩
        ⟨hyb.2.2.1, hny2⟩ ⟨hyb.2.2.2.1, hny3⟩
        ⟨hxv0, hxb.2.2.2.2.1⟩ ⟨hxb.1, hxb.2.2.2.2.2.1⟩ ⟨hxb.2.1, hnx2⟩ ⟨hxb.2.2.1, hnx3⟩
        ⟨hu01, hu0_n1⟩ ⟨hu0_ne_v2, hu0_n2⟩ ⟨hu0_ne_v3, hu0_n3⟩
        ⟨vne 0 2 (by omega) (by omega) (by omega), n02v⟩
        ⟨vne 0 3 (by omega) (by omega) (by omega), n03v⟩
        ⟨vne 1 3 (by omega) (by omega) (by omega), n13v⟩
    · -- Case 3: `L = 6` (girth = 6, no C3, C4, C5, C8).
      have hno5 : ∀ (w : V) (p : G.Walk w w), p.IsCycle → p.length ≠ 5 := fun w p hp h5 => by
        have := hminL w p hp; omega
      let v0 := c.getVert 0
      let v1 := c.getVert 1
      let v2 := c.getVert 2
      let v3 := c.getVert 3
      let v4 := c.getVert 4
      let v5 := c.getVert 5
      have e01 : G.Adj v0 v1 := hadj_succ 0 (by omega)
      have e12 : G.Adj v1 v2 := hadj_succ 1 (by omega)
      have e23 : G.Adj v2 v3 := hadj_succ 2 (by omega)
      have e34 : G.Adj v3 v4 := hadj_succ 3 (by omega)
      have e45 : G.Adj v4 v5 := hadj_succ 4 (by omega)
      have e50 : G.Adj v5 v0 := by simpa [v5, v0, hL6eq] using hadj_wrap
      have vne : ∀ a b : ℕ, a < 6 → b < 6 → a ≠ b → c.getVert a ≠ c.getVert b := fun a b ha hb hne h =>
        hne (hinj a b (by omega) (by omega) h)
      have vnadj : ∀ a b : ℕ, a < b → b < 6 → b ≠ a + 1 → ¬ (a = 0 ∧ b = 5) → ¬ G.Adj (c.getVert a) (c.getVert b) := by
        intro a b ha hb h1 h2 hadj
        rcases hchord a b ha (by omega) hadj with h | ⟨ha0, hb5⟩
        · exact h1 h
        · exact h2 ⟨ha0, by omega⟩
      obtain ⟨u0, hu01, hu05, hv0u0⟩ := exists_third_nbr hmin e01 e50.symm (vne 1 5 (by omega) (by omega) (by omega))
      have hu0_ne_v0 : u0 ≠ v0 := hv0u0.ne.symm
      have hu0_ne_v2 : u0 ≠ v2 := fun h => vnadj 0 2 (by omega) (by omega) (by omega) (by omega) (by simpa [v0, v2, h] using hv0u0)
      have hu0_ne_v3 : u0 ≠ v3 := fun h => vnadj 0 3 (by omega) (by omega) (by omega) (by omega) (by simpa [v0, v3, h] using hv0u0)
      have hu0_ne_v4 : u0 ≠ v4 := fun h => vnadj 0 4 (by omega) (by omega) (by omega) (by omega) (by simpa [v0, v4, h] using hv0u0)
      have hu0_n1 : ¬ G.Adj u0 v1 := fun h => htf v0 u0 v1 hv0u0 h e01.symm
      have hu0_n5 : ¬ G.Adj u0 v5 := fun h => htf v0 u0 v5 hv0u0 h e50
      have hu0_n2 : ¬ G.Adj u0 v2 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 h e12.symm e01.symm (vne 0 2 (by omega) (by omega) (by omega)) hu01
        exact hno4 w p hp hl
      have hu0_n4 : ¬ G.Adj u0 v4 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 h e45 e50 (vne 0 4 (by omega) (by omega) (by omega)) hu05
        exact hno4 w p hp hl
      have hu0_n3 : ¬ G.Adj u0 v3 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle5 hv0u0 h e23.symm e12.symm e01.symm
          (vne 0 3 (by omega) (by omega) (by omega)) (vne 0 2 (by omega) (by omega) (by omega))
          hu0_ne_v2 hu01 (vne 3 1 (by omega) (by omega) (by omega))
        exact hno5 w p hp hl
      -- Pick `x ∈ N(u0) \ {v0}` avoiding `v3` (else `x1, x2` form `C4` with `u0, v3`).
      obtain ⟨x1, x2, hx12, hx1v0, hx2v0, hu0x1, hu0x2⟩ := exists_two_other_nbrs hmin hv0u0.symm
      have hx_exists : ∃ x : V, x ≠ v0 ∧ G.Adj u0 x ∧ ¬ G.Adj x v3 := by
        by_cases h1 : G.Adj x1 v3
        · by_cases h2 : G.Adj x2 v3
          · exfalso
            obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hu0x1 h1 h2.symm hu0x2.symm hu0_ne_v3 hx12
            exact hno4 w p hp hl
          · exact ⟨x2, hx2v0, hu0x2, h2⟩
        · exact ⟨x1, hx1v0, hu0x1, h1⟩
      obtain ⟨x, hxv0, hu0x, hnx3⟩ := hx_exists
      have hx1 : x ≠ v1 := fun h => hu0_n1 (h ▸ hu0x)
      have hx2 : x ≠ v2 := fun h => hu0_n2 (h ▸ hu0x)
      have hx3 : x ≠ v3 := fun h => hu0_n3 (h ▸ hu0x)
      have hx4 : x ≠ v4 := fun h => hu0_n4 (h ▸ hu0x)
      have hx5 : x ≠ v5 := fun h => hu0_n5 (h ▸ hu0x)
      have hnx0 : ¬ G.Adj x v0 := fun h => htf v0 u0 x hv0u0 hu0x h
      have hnx1 : ¬ G.Adj x v1 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 hu0x h e01.symm hxv0.symm hu01
        exact hno4 w p hp hl
      have hnx5 : ¬ G.Adj x v5 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 hu0x h e50 hxv0.symm hu05
        exact hno4 w p hp hl
      have hnx2 : ¬ G.Adj x v2 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle5 hv0u0 hu0x h e12.symm e01.symm
          hxv0.symm (vne 0 2 (by omega) (by omega) (by omega)) hu0_ne_v2 hu01 hx1
        exact hno5 w p hp hl
      have hnx4 : ¬ G.Adj x v4 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle5 hv0u0 hu0x h e45 e50
          hxv0.symm (vne 0 4 (by omega) (by omega) (by omega)) hu0_ne_v4 hu05 hx5
        exact hno5 w p hp hl
      -- Pick `y ∈ N(x) \ {u0}` avoiding `v3` (else `y1, y2` form `C4` with `x, v3`).
      obtain ⟨y1, y2, hy12, hy1u0, hy2u0, hxy1, hxy2⟩ := exists_two_other_nbrs hmin hu0x.symm
      have hy_exists : ∃ y : V, y ≠ u0 ∧ G.Adj x y ∧ ¬ G.Adj y v3 := by
        by_cases h1 : G.Adj y1 v3
        · by_cases h2 : G.Adj y2 v3
          · exfalso
            obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hxy1 h1 h2.symm hxy2.symm hx3 hy12
            exact hno4 w p hp hl
          · exact ⟨y2, hy2u0, hxy2, h2⟩
        · exact ⟨y1, hy1u0, hxy1, h1⟩
      obtain ⟨y, hyu0, hxy, hny3⟩ := hy_exists
      have hy0 : y ≠ v0 := fun h => hnx0 (h ▸ hxy)
      have hy1 : y ≠ v1 := fun h => hnx1 (h ▸ hxy)
      have hy2 : y ≠ v2 := fun h => hnx2 (h ▸ hxy)
      have hy3 : y ≠ v3 := fun h => hnx3 (h ▸ hxy)
      have hy4 : y ≠ v4 := fun h => hnx4 (h ▸ hxy)
      have hy5 : y ≠ v5 := fun h => hnx5 (h ▸ hxy)
      have hnyu0 : ¬ G.Adj y u0 := fun h => htf u0 x y hu0x hxy h
      have hny0 : ¬ G.Adj y v0 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 hu0x hxy h hxv0.symm hyu0.symm
        exact hno4 w p hp hl
      have hny1 : ¬ G.Adj y v1 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle5 hv0u0 hu0x hxy h e01.symm
          hxv0.symm hy0.symm hyu0.symm hu01 hx1
        exact hno5 w p hp hl
      have hny2 : ¬ G.Adj y v2 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle8
          hxy.symm hu0x.symm hv0u0.symm e50.symm e45.symm e34.symm e23.symm h.symm
          hyu0 hy0 hy5 hy4 hy3
          hxv0 hx5 hx4 hx3 hx2
          hu05 hu0_ne_v4 hu0_ne_v3 hu0_ne_v2
          (vne 0 4 (by omega) (by omega) (by omega)) (vne 0 3 (by omega) (by omega) (by omega)) (vne 0 2 (by omega) (by omega) (by omega))
          (vne 5 3 (by omega) (by omega) (by omega)) (vne 5 2 (by omega) (by omega) (by omega))
          (vne 4 2 (by omega) (by omega) (by omega))
        exact hno8 w p hp hl
      have hny4 : ¬ G.Adj y v4 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle8
          hxy.symm hu0x.symm hv0u0.symm e01 e12 e23 e34 h.symm
          hyu0 hy0 hy1 hy2 hy3
          hxv0 hx1 hx2 hx3 hx4
          hu01 hu0_ne_v2 hu0_ne_v3 hu0_ne_v4
          (vne 0 2 (by omega) (by omega) (by omega)) (vne 0 3 (by omega) (by omega) (by omega)) (vne 0 4 (by omega) (by omega) (by omega))
          (vne 1 3 (by omega) (by omega) (by omega)) (vne 1 4 (by omega) (by omega) (by omega))
          (vne 2 4 (by omega) (by omega) (by omega))
        exact hno8 w p hp hl
      exact mk_induced_p8 hxy.symm hu0x.symm hv0u0.symm e01 e12 e23 e34
        ⟨hyu0, hnyu0⟩ ⟨hy0, hny0⟩ ⟨hy1, hny1⟩ ⟨hy2, hny2⟩ ⟨hy3, hny3⟩ ⟨hy4, hny4⟩
        ⟨hxv0, hnx0⟩ ⟨hx1, hnx1⟩ ⟨hx2, hnx2⟩ ⟨hx3, hnx3⟩ ⟨hx4, hnx4⟩
        ⟨hu01, hu0_n1⟩ ⟨hu0_ne_v2, hu0_n2⟩ ⟨hu0_ne_v3, hu0_n3⟩ ⟨hu0_ne_v4, hu0_n4⟩
        ⟨vne 0 2 (by omega) (by omega) (by omega), vnadj 0 2 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 0 3 (by omega) (by omega) (by omega), vnadj 0 3 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 0 4 (by omega) (by omega) (by omega), vnadj 0 4 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 1 3 (by omega) (by omega) (by omega), vnadj 1 3 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 1 4 (by omega) (by omega) (by omega), vnadj 1 4 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 2 4 (by omega) (by omega) (by omega), vnadj 2 4 (by omega) (by omega) (by omega) (by omega)⟩
    · -- Case 2: `L = 7` (girth = 7, no C3..C6).
      have hno5 : ∀ (w : V) (p : G.Walk w w), p.IsCycle → p.length ≠ 5 := fun w p hp h5 => by
        have := hminL w p hp; omega
      have hno6 : ∀ (w : V) (p : G.Walk w w), p.IsCycle → p.length ≠ 6 := fun w p hp h6 => by
        have := hminL w p hp; omega
      let v0 := c.getVert 0
      let v1 := c.getVert 1
      let v2 := c.getVert 2
      let v3 := c.getVert 3
      let v4 := c.getVert 4
      let v5 := c.getVert 5
      let v6 := c.getVert 6
      have e01 : G.Adj v0 v1 := hadj_succ 0 (by omega)
      have e12 : G.Adj v1 v2 := hadj_succ 1 (by omega)
      have e23 : G.Adj v2 v3 := hadj_succ 2 (by omega)
      have e34 : G.Adj v3 v4 := hadj_succ 3 (by omega)
      have e45 : G.Adj v4 v5 := hadj_succ 4 (by omega)
      have e56 : G.Adj v5 v6 := hadj_succ 5 (by omega)
      have e60 : G.Adj v6 v0 := by simpa [v6, v0, hL7eq] using hadj_wrap
      have vne : ∀ a b : ℕ, a < 7 → b < 7 → a ≠ b → c.getVert a ≠ c.getVert b := fun a b ha hb hne h =>
        hne (hinj a b (by omega) (by omega) h)
      have vnadj : ∀ a b : ℕ, a < b → b < 7 → b ≠ a + 1 → ¬ (a = 0 ∧ b = 6) → ¬ G.Adj (c.getVert a) (c.getVert b) := by
        intro a b ha hb h1 h2 hadj
        rcases hchord a b ha (by omega) hadj with h | ⟨ha0, hb6⟩
        · exact h1 h
        · exact h2 ⟨ha0, by omega⟩
      obtain ⟨u0, hu01, hu06, hv0u0⟩ := exists_third_nbr hmin e01 e60.symm (vne 1 6 (by omega) (by omega) (by omega))
      have hu0_ne_v0 : u0 ≠ v0 := hv0u0.ne.symm
      have hu0_ne_v2 : u0 ≠ v2 := fun h => vnadj 0 2 (by omega) (by omega) (by omega) (by omega) (by simpa [v0, v2, h] using hv0u0)
      have hu0_ne_v3 : u0 ≠ v3 := fun h => vnadj 0 3 (by omega) (by omega) (by omega) (by omega) (by simpa [v0, v3, h] using hv0u0)
      have hu0_ne_v4 : u0 ≠ v4 := fun h => vnadj 0 4 (by omega) (by omega) (by omega) (by omega) (by simpa [v0, v4, h] using hv0u0)
      have hu0_ne_v5 : u0 ≠ v5 := fun h => vnadj 0 5 (by omega) (by omega) (by omega) (by omega) (by simpa [v0, v5, h] using hv0u0)
      have hu0_n1 : ¬ G.Adj u0 v1 := fun h => htf v0 u0 v1 hv0u0 h e01.symm
      have hu0_n6 : ¬ G.Adj u0 v6 := fun h => htf v0 u0 v6 hv0u0 h e60
      have hu0_n2 : ¬ G.Adj u0 v2 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 h e12.symm e01.symm (vne 0 2 (by omega) (by omega) (by omega)) hu01
        exact hno4 w p hp hl
      have hu0_n5 : ¬ G.Adj u0 v5 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 h e56 e60 (vne 0 5 (by omega) (by omega) (by omega)) hu06
        exact hno4 w p hp hl
      have hu0_n3 : ¬ G.Adj u0 v3 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle5 hv0u0 h e23.symm e12.symm e01.symm
          (vne 0 3 (by omega) (by omega) (by omega)) (vne 0 2 (by omega) (by omega) (by omega))
          hu0_ne_v2 hu01 (vne 3 1 (by omega) (by omega) (by omega))
        exact hno5 w p hp hl
      have hu0_n4 : ¬ G.Adj u0 v4 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle5 hv0u0 h e45 e56 e60
          (vne 0 4 (by omega) (by omega) (by omega)) (vne 0 5 (by omega) (by omega) (by omega))
          hu0_ne_v5 hu06 (vne 4 6 (by omega) (by omega) (by omega))
        exact hno5 w p hp hl
      -- Any `x ∈ N(u0) \ {v0}` has NO neighbor on `{v0..v5}` at all (girth = 7)!
      obtain ⟨x, _, _, hxv0, _, hu0x, _⟩ := exists_two_other_nbrs hmin hv0u0.symm
      have hx1 : x ≠ v1 := fun h => hu0_n1 (h ▸ hu0x)
      have hx2 : x ≠ v2 := fun h => hu0_n2 (h ▸ hu0x)
      have hx3 : x ≠ v3 := fun h => hu0_n3 (h ▸ hu0x)
      have hx4 : x ≠ v4 := fun h => hu0_n4 (h ▸ hu0x)
      have hx5 : x ≠ v5 := fun h => hu0_n5 (h ▸ hu0x)
      have hx6 : x ≠ v6 := fun h => hu0_n6 (h ▸ hu0x)
      have hnx0 : ¬ G.Adj x v0 := fun h => htf v0 u0 x hv0u0 hu0x h
      have hnx1 : ¬ G.Adj x v1 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle4 hv0u0 hu0x h e01.symm hxv0.symm hu01
        exact hno4 w p hp hl
      have hnx2 : ¬ G.Adj x v2 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle5 hv0u0 hu0x h e12.symm e01.symm
          hxv0.symm (vne 0 2 (by omega) (by omega) (by omega)) hu0_ne_v2 hu01 hx1
        exact hno5 w p hp hl
      have hnx3 : ¬ G.Adj x v3 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle6 hv0u0 hu0x h e23.symm e12.symm e01.symm
          hxv0.symm (vne 0 3 (by omega) (by omega) (by omega)) (vne 0 2 (by omega) (by omega) (by omega))
          hu0_ne_v3 hu0_ne_v2 hu01 hx2 hx1 (vne 3 1 (by omega) (by omega) (by omega))
        exact hno6 w p hp hl
      have hnx4 : ¬ G.Adj x v4 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle6 hv0u0 hu0x h e45 e56 e60
          hxv0.symm (vne 0 4 (by omega) (by omega) (by omega)) (vne 0 5 (by omega) (by omega) (by omega))
          hu0_ne_v4 hu0_ne_v5 hu06 hx5 hx6 (vne 4 6 (by omega) (by omega) (by omega))
        exact hno6 w p hp hl
      have hnx5 : ¬ G.Adj x v5 := fun h => by
        obtain ⟨w, p, hp, hl⟩ := mk_cycle5 hv0u0 hu0x h e56 e60
          hxv0.symm (vne 0 5 (by omega) (by omega) (by omega)) hu0_ne_v5 hu06 hx6
        exact hno5 w p hp hl
      exact mk_induced_p8 hu0x.symm hv0u0.symm e01 e12 e23 e34 e45
        ⟨hxv0, hnx0⟩ ⟨hx1, hnx1⟩ ⟨hx2, hnx2⟩ ⟨hx3, hnx3⟩ ⟨hx4, hnx4⟩ ⟨hx5, hnx5⟩
        ⟨hu01, hu0_n1⟩ ⟨hu0_ne_v2, hu0_n2⟩ ⟨hu0_ne_v3, hu0_n3⟩ ⟨hu0_ne_v4, hu0_n4⟩ ⟨hu0_ne_v5, hu0_n5⟩
        ⟨vne 0 2 (by omega) (by omega) (by omega), vnadj 0 2 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 0 3 (by omega) (by omega) (by omega), vnadj 0 3 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 0 4 (by omega) (by omega) (by omega), vnadj 0 4 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 0 5 (by omega) (by omega) (by omega), vnadj 0 5 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 1 3 (by omega) (by omega) (by omega), vnadj 1 3 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 1 4 (by omega) (by omega) (by omega), vnadj 1 4 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 1 5 (by omega) (by omega) (by omega), vnadj 1 5 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 2 4 (by omega) (by omega) (by omega), vnadj 2 4 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 2 5 (by omega) (by omega) (by omega), vnadj 2 5 (by omega) (by omega) (by omega) (by omega)⟩
        ⟨vne 3 5 (by omega) (by omega) (by omega), vnadj 3 5 (by omega) (by omega) (by omega) (by omega)⟩

end TFInducedP8

namespace TFGirthBounds

open SimpleGraph Finset
open scoped Classical

private theorem join_disjoint_paths {V : Type*} {G : SimpleGraph V} {x y : V}
    (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = x ∨ z = y)
    (hlen3 : 3 ≤ p.length + q.length) :
    ∃ (c : G.Walk x x), c.IsCycle ∧ c.length = p.length + q.length := by
  let c : G.Walk x x := p.append q.reverse
  have hclen : c.length = p.length + q.length := by simp [c]
  refine ⟨c, ?_, hclen⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by omega⟩
  rw [Walk.isPath_def]
  cases p with
  | nil =>
    cases q with
    | nil => simp at hlen3
    | cons h1 q1 =>
      exfalso
      have hnd := hq.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (Walk.end_mem_support q1)
  | @cons _ a _ hxa p1 =>
    have hsup : (Walk.cons hxa p1 |>.append q.reverse).tail.support =
        p1.support ++ q.reverse.support.tail := by
      simp [Walk.support_append]
    rw [hsup, List.nodup_append]
    have hp_nd : (x :: p1.support).Nodup := by simpa [Walk.support_cons] using hp.support_nodup
    have hq_nd : q.reverse.support.Nodup := hq.reverse.support_nodup
    refine ⟨(List.nodup_cons.mp hp_nd).2, hq_nd.tail, ?_⟩
    intro z hzp1 z' hzqtail hzz'
    subst hzz'
    have hzp : z ∈ (Walk.cons hxa p1).support := List.mem_cons_of_mem x hzp1
    have hzq : z ∈ q.support := by
      have h1 : z ∈ q.reverse.support := List.mem_of_mem_tail hzqtail
      rw [Walk.support_reverse, List.mem_reverse] at h1
      exact h1
    rcases hdisj z hzp hzq with rfl | rfl
    · exact (List.nodup_cons.mp hp_nd).1 hzp1
    · cases hqr : q.reverse.support with
      | nil => exact (Walk.support_ne_nil q.reverse hqr).elim
      | cons hd tl =>
        have hhd : hd = z := by
          have h1 : (q.reverse.support).head (Walk.support_ne_nil q.reverse) = z :=
            Walk.head_support q.reverse
          simpa [hqr] using h1
        rw [hqr, List.tail_cons] at hzqtail
        rw [hqr, hhd, List.nodup_cons] at hq_nd
        exact hq_nd.1 hzqtail

private theorem shortest_paths_meet_same_dist {V : Type*} {G : SimpleGraph V}
    {r u v : V} (hru : G.Reachable r u) (hrv : G.Reachable r v)
    (huv : u ≠ v) (hdist : G.dist r u = G.dist r v) :
    ∃ (i : ℕ) (w : V) (p' : G.Walk w u) (q' : G.Walk w v),
      i < G.dist r u ∧ p'.IsPath ∧ q'.IsPath ∧
      p'.length = G.dist r u - i ∧ q'.length = G.dist r u - i ∧
      (∀ z ∈ p'.support, z ∈ q'.support → z = w) ∧
      (∀ z ∈ p'.support, G.dist r z ≤ G.dist r u) ∧
      (∀ z ∈ q'.support, G.dist r z ≤ G.dist r u) := by
  obtain ⟨p0, hp0len⟩ := hru.exists_walk_length_eq_dist
  obtain ⟨q0, hq0len⟩ := hrv.exists_walk_length_eq_dist
  let p : G.Walk r u := p0.bypass
  let q : G.Walk r v := q0.bypass
  have hp : p.IsPath := p0.bypass_isPath
  have hq : q.IsPath := q0.bypass_isPath
  have hplen : p.length = G.dist r u :=
    le_antisymm (p0.length_bypass_le_length.trans hp0len.le) (G.dist_le p)
  have hqlen : q.length = G.dist r v :=
    le_antisymm (q0.length_bypass_le_length.trans hq0len.le) (G.dist_le q)
  have hS_ne : ((Finset.range (p.length + 1)).filter (fun i => p.getVert i ∈ q.support)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      by rw [Walk.getVert_zero]; exact q.start_mem_support⟩⟩
  let i := ((Finset.range (p.length + 1)).filter (fun i => p.getVert i ∈ q.support)).max' hS_ne
  have hi_mem := Finset.max'_mem _ hS_ne
  have hi_le : i ≤ p.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
  have hi_on_q : p.getVert i ∈ q.support := (Finset.mem_filter.mp hi_mem).2
  have hi_max : ∀ k, i < k → k ≤ p.length → p.getVert k ∉ q.support := fun k hik hkl hk =>
    Nat.not_lt.mpr (Finset.le_max' _ k
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkl), hk⟩)) hik
  obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hi_on_q
  have hij : i = j := by
    have hle1 : G.dist r (p.getVert i) ≤ i := by
      simpa [Walk.take_length, Nat.min_eq_left hi_le] using G.dist_le (p.take i)
    have hle2 : G.dist r (q.getVert j) ≤ j := by
      simpa [Walk.take_length, Nat.min_eq_left hj_le] using G.dist_le (q.take j)
    have hge1 : p.length ≤ G.dist r (p.getVert i) + (p.length - i) := by
      rw [hplen]
      have hri : G.Reachable r (p.getVert i) := ⟨p.take i⟩
      obtain ⟨s, hslen⟩ := hri.exists_walk_length_eq_dist
      have hle := G.dist_le (s.append (p.drop i))
      rw [Walk.length_append, hslen, Walk.drop_length] at hle; omega
    have hge2 : q.length ≤ G.dist r (q.getVert j) + (q.length - j) := by
      rw [hqlen]
      have hrj : G.Reachable r (q.getVert j) := ⟨q.take j⟩
      obtain ⟨s, hslen⟩ := hrj.exists_walk_length_eq_dist
      have hle := G.dist_le (s.append (q.drop j))
      rw [Walk.length_append, hslen, Walk.drop_length] at hle; omega
    rw [hj_eq] at hle2 hge2; omega
  have hi_lt : i < G.dist r u := by
    by_contra hge
    have hieq : i = p.length := by omega
    have hjeq : j = q.length := by omega
    have huw : p.getVert i = u := by rw [hieq, p.getVert_length]
    have hvw : q.getVert j = v := by rw [hjeq, q.getVert_length]
    exact huv (huw.symm.trans (hj_eq.symm.trans hvw))
  let w : V := p.getVert i
  let p' : G.Walk w u := p.drop i
  let q' : G.Walk w v := (q.drop j).copy hj_eq rfl
  have hp' : p'.IsPath := hp.drop i
  have hq' : q'.IsPath := (Walk.isPath_copy ..).mpr (hq.drop j)
  have hp'_len : p'.length = G.dist r u - i := by rw [p.drop_length, hplen]
  have hq'_len : q'.length = G.dist r u - i := by
    simp only [q', Walk.length_copy, Walk.drop_length]; omega
  refine ⟨i, w, p', q', hi_lt, hp', hq', hp'_len, hq'_len, ?_, ?_, ?_⟩
  · intro z hzp hzq
    obtain ⟨a, rfl, ha⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
    rw [hp'_len] at ha
    have hpa : p'.getVert a = p.getVert (i + a) := p.drop_getVert i a
    rw [hpa]
    by_cases ha0 : a = 0
    · subst ha0; rfl
    · exfalso
      have hzq_q : p.getVert (i + a) ∈ q.support := by
        rw [Walk.support_copy] at hzq
        obtain ⟨b, hb_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hzq
        rw [← hpa, ← hb_eq, Walk.drop_getVert]
        exact q.getVert_mem_support _
      exact hi_max (i + a) (by omega) (by omega) hzq_q
  · intro z hzp
    obtain ⟨a, rfl, ha⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
    rw [hp'_len] at ha
    have hpa : p'.getVert a = p.getVert (i + a) := p.drop_getVert i a
    rw [hpa]
    have hle := G.dist_le (p.take (i + a))
    rw [Walk.take_length] at hle; omega
  · intro z hzq
    rw [Walk.support_copy] at hzq
    obtain ⟨b, rfl, hb⟩ := Walk.mem_support_iff_exists_getVert.mp hzq
    rw [Walk.drop_length] at hb
    rw [Walk.drop_getVert]
    have hle := G.dist_le (q.take (j + b))
    rw [Walk.take_length] at hle; omega

private theorem cycle_of_same_dist_adj {V : Type*} {G : SimpleGraph V}
    {r u v : V} (hru : G.Reachable r u) (hrv : G.Reachable r v)
    (huv : G.Adj u v) (hdist : G.dist r u = G.dist r v) :
    ∃ (w : V) (c : G.Walk w w) (i : ℕ),
      c.IsCycle ∧ i < G.dist r u ∧ c.length = 2 * (G.dist r u - i) + 1 := by
  obtain ⟨i, w, p', q', hi_lt, hp', hq', hp'_len, hq'_len, hmeet, _, _⟩ :=
    shortest_paths_meet_same_dist hru hrv huv.ne hdist
  have hv_not_p' : v ∉ p'.support := by
    intro hvp
    have hvw : v = w := hmeet v hvp q'.end_mem_support
    have hlen0 : q'.length = 0 := by
      have hnd := hq'.support_nodup
      cases hq'c : q' with
      | nil => rfl
      | cons h1 q1 =>
        rw [hq'c] at hnd
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact (hnd.1 (hvw ▸ Walk.end_mem_support q1)).elim
    omega
  have hp_ext : (p'.concat huv).IsPath := hp'.concat hv_not_p' huv
  have hdisj : ∀ z ∈ (p'.concat huv).support, z ∈ q'.support → z = w ∨ z = v := by
    intro z hzp hzq
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hzp
    rcases hzp with hzp' | rfl
    · exact Or.inl (hmeet z hzp' hzq)
    · exact Or.inr rfl
  obtain ⟨c, hc, hclen⟩ := join_disjoint_paths (p'.concat huv) q' hp_ext hq' hdisj
    (by rw [Walk.length_concat, hp'_len, hq'_len]; omega)
  exact ⟨w, c, i, hc, hi_lt, by rw [hclen, Walk.length_concat, hp'_len, hq'_len]; omega⟩

private theorem cycle_of_same_dist_common_nbr {V : Type*} {G : SimpleGraph V}
    {r u v z : V} (hru : G.Reachable r u) (hrv : G.Reachable r v)
    (huv : u ≠ v) (hdist : G.dist r u = G.dist r v)
    (huz : G.Adj u z) (hvz : G.Adj v z) (hz_far : G.dist r u < G.dist r z) :
    ∃ (w : V) (c : G.Walk w w) (i : ℕ),
      c.IsCycle ∧ i < G.dist r u ∧ c.length = 2 * (G.dist r u - i + 1) := by
  obtain ⟨i, w, p', q', hi_lt, hp', hq', hp'_len, hq'_len, hmeet, hp_dist, hq_dist⟩ :=
    shortest_paths_meet_same_dist hru hrv huv hdist
  have hz_not_p' : z ∉ p'.support := fun h => Nat.not_lt.mpr (hp_dist z h) hz_far
  have hz_not_q' : z ∉ q'.support := fun h => Nat.not_lt.mpr (hq_dist z h) hz_far
  have hp_ext : (p'.concat huz).IsPath := hp'.concat hz_not_p' huz
  have hq_ext : (q'.concat hvz).IsPath := hq'.concat hz_not_q' hvz
  have hdisj : ∀ x ∈ (p'.concat huz).support, x ∈ (q'.concat hvz).support → x = w ∨ x = z := by
    intro x hxp hxq
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hxp hxq
    rcases hxp with hxp' | rfl
    · rcases hxq with hxq' | rfl
      · exact Or.inl (hmeet x hxp' hxq')
      · exact (hz_not_p' hxp').elim
    · exact Or.inr rfl
  obtain ⟨c, hc, hclen⟩ := join_disjoint_paths (p'.concat huz) (q'.concat hvz) hp_ext hq_ext hdisj
    (by rw [Walk.length_concat, Walk.length_concat, hp'_len, hq'_len]; omega)
  exact ⟨w, c, i, hc, hi_lt,
    by rw [hclen, Walk.length_concat, Walk.length_concat, hp'_len, hq'_len]; omega⟩

private theorem dist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} {r u v : V}
    (hru : G.Reachable r u) (huv : G.Adj u v) : G.dist r v ≤ G.dist r u + 1 := by
  obtain ⟨p, hplen⟩ := hru.exists_walk_length_eq_dist
  have hle := G.dist_le (p.concat huv)
  rw [Walk.length_concat, hplen] at hle
  exact hle

private theorem dist_eq_zero_iff_connected {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r v : V) : G.dist r v = 0 ↔ v = r := by
  constructor
  · intro h
    obtain ⟨p, hplen⟩ := (hconn r v).exists_walk_length_eq_dist
    rw [h] at hplen
    cases p with
    | nil => rfl
    | cons _ _ => simp at hplen
  · rintro rfl; exact G.dist_self

private theorem dist_eq_one_iff_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r v : V) : G.dist r v = 1 ↔ G.Adj r v := by
  constructor
  · intro h
    obtain ⟨p, hplen⟩ := (hconn r v).exists_walk_length_eq_dist
    rw [h] at hplen
    cases p with
    | nil => simp at hplen
    | cons hadj rest =>
      cases rest with
      | nil => exact hadj
      | cons _ _ => simp at hplen
  · intro hadj
    have hle : G.dist r v ≤ 1 := G.dist_le (Walk.cons hadj Walk.nil)
    have hne0 : G.dist r v ≠ 0 := by
      intro h0
      exact hadj.ne ((dist_eq_zero_iff_connected hconn r v).mp h0).symm
    omega

private theorem exists_parent_of_dist_pos {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {r v : V} (hpos : 1 ≤ G.dist r v) :
    ∃ u : V, G.Adj u v ∧ G.dist r u + 1 = G.dist r v := by
  obtain ⟨p, hplen⟩ := (hconn r v).exists_walk_length_eq_dist
  let d := G.dist r v
  let u := p.getVert (d - 1)
  have hlt : d - 1 < p.length := by omega
  have huv : G.Adj u v := by
    have h1 := p.adj_getVert_succ hlt
    have h2 : d - 1 + 1 = p.length := by omega
    rwa [h2, p.getVert_length] at h1
  have hle : G.dist r u ≤ d - 1 := by
    have h := G.dist_le (p.take (d - 1))
    rw [Walk.take_length] at h
    dsimp only [d, u] at h ⊢
    omega
  have hge : d ≤ G.dist r u + 1 := dist_le_add_one_of_adj (hconn r u) huv
  exact ⟨u, huv, by omega⟩

private theorem cycle3 {V : Type*} {G : SimpleGraph V} {v0 v1 v2 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h20 : G.Adj v2 v0) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 3 := by
  refine ⟨v0, Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil)), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  refine ⟨?_, by simp⟩
  simp [h01.ne.symm, h12.ne, h20.ne]

private theorem cycle4 {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h30 : G.Adj v3 v0)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4 := by
  refine ⟨v0, Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  refine ⟨?_, by simp⟩
  simp [h01.ne.symm, h12.ne, h23.ne, h30.ne, h02.symm, h13]

private theorem cycle5 {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h40 : G.Adj v4 v0)
    (hnd : ([v1, v2, v3, v4, v0] : List V).Nodup) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5 := by
  refine ⟨v0,
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h40 Walk.nil)))),
    ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  exact ⟨by simpa using hnd, by simp⟩

private theorem cycle6 {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0)
    (hnd : ([v1, v2, v3, v4, v5, v0] : List V).Nodup) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 6 := by
  refine ⟨v0,
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34
      (Walk.cons h45 (Walk.cons h50 Walk.nil))))),
    ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  exact ⟨by simpa using hnd, by simp⟩

private theorem cycle8 {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnd : ([v1, v2, v3, v4, v5, v6, v7, v0] : List V).Nodup) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8 := by
  refine ⟨v0,
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34
      (Walk.cons h45 (Walk.cons h56 (Walk.cons h67 (Walk.cons h70 Walk.nil))))))),
    ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  exact ⟨by simpa using hnd, by simp⟩

/-- Degree-boosted odd-girth Moore tree bound for `minDegree >= 3`:
if `G` is connected with `∀ v, 3 ≤ G.degree v` and girth `>= 2 * d + 1`, then for any root `r`,
`1 + G.degree r * (2 ^ d - 1) <= Fintype.card V`. -/
theorem tf_moore_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hconn : G.Connected) {d : ℕ}
    (hg : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) (r : V) :
    1 + G.degree r * (2 ^ d - 1) ≤ Fintype.card V := by
  let L : ℕ → Finset V := fun k => Finset.univ.filter (fun v => G.dist r v = k)
  have huniq_parent : ∀ k, 1 ≤ k → k ≤ d → ∀ v, G.dist r v = k →
      (G.neighborFinset v ∩ L (k - 1)).card = 1 := by
    intro k hk1 hkd v hdv
    obtain ⟨u0, hu0v, hu0d⟩ := exists_parent_of_dist_pos hconn (by omega : 1 ≤ G.dist r v)
    have hu0_mem : u0 ∈ G.neighborFinset v ∩ L (k - 1) := by
      simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      exact ⟨hu0v.symm, by omega⟩
    rw [Finset.card_eq_one]
    refine ⟨u0, Finset.eq_singleton_iff_unique_mem.mpr ⟨hu0_mem, fun u hu => ?_⟩⟩
    simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hu
    by_contra hne
    obtain ⟨w, c, i, hc, _, hclen⟩ := cycle_of_same_dist_common_nbr (hconn r u) (hconn r u0)
      hne (by omega) hu.1.symm hu0v (by omega)
    have hge := hg w c hc
    omega
  have hno_same : ∀ k, 1 ≤ k → k < d → ∀ u, G.dist r u = k →
      G.neighborFinset u ∩ L k = ∅ := by
    intro k hk1 hkd u hdu
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hv
    obtain ⟨w, c, i, hc, _, hclen⟩ :=
      cycle_of_same_dist_adj (hconn r u) (hconn r v) hv.1 (by omega)
    have hge := hg w c hc
    omega
  have hchild_card : ∀ k, 1 ≤ k → k < d → ∀ u, G.dist r u = k →
      2 ≤ (G.neighborFinset u ∩ L (k + 1)).card := by
    intro k hk1 hkd u hdu
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ L (k - 1)) ∪
        (G.neighborFinset u ∩ L (k + 1)) := by
      intro v hv
      have huv : G.Adj u v := (mem_neighborFinset G u v).mp hv
      have hle1 : G.dist r v ≤ k + 1 := by
        have := dist_le_add_one_of_adj (hconn r u) huv; omega
      have hle2 : k ≤ G.dist r v + 1 := by
        have := dist_le_add_one_of_adj (hconn r v) huv.symm; omega
      have hneqk : G.dist r v ≠ k := by
        intro hvk
        have hmem : v ∈ G.neighborFinset u ∩ L k := by
          simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
          exact ⟨huv, hvk⟩
        rw [hno_same k hk1 hkd u hdu] at hmem
        exact Finset.notMem_empty v hmem
      simp only [L, mem_union, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      by_cases hlt : G.dist r v = k - 1
      · exact Or.inl ⟨huv, hlt⟩
      · exact Or.inr ⟨huv, by omega⟩
    have heq : G.neighborFinset u =
        (G.neighborFinset u ∩ L (k - 1)) ∪ (G.neighborFinset u ∩ L (k + 1)) :=
      Finset.Subset.antisymm hsub (Finset.union_subset inter_subset_left inter_subset_left)
    have hdisj : Disjoint (G.neighborFinset u ∩ L (k - 1)) (G.neighborFinset u ∩ L (k + 1)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [L, mem_inter, mem_filter, mem_univ, true_and] at hv1 hv2
      omega
    have hsum : (G.neighborFinset u).card =
        (G.neighborFinset u ∩ L (k - 1)).card + (G.neighborFinset u ∩ L (k + 1)).card := by
      have hc := congrArg Finset.card heq
      rwa [Finset.card_union_of_disjoint hdisj] at hc
    have hdeg : 3 ≤ (G.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin u
    have hpar := huniq_parent k hk1 (by omega) u hdu
    omega
  have hlayer_card : ∀ k, 1 ≤ k → k ≤ d → G.degree r * 2 ^ (k - 1) ≤ (L k).card := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmd
      cases m with
      | zero =>
        have hL1 : L 1 = G.neighborFinset r := by
          ext v
          simp only [L, mem_filter, mem_univ, true_and, mem_neighborFinset]
          exact dist_eq_one_iff_adj hconn r v
        rw [hL1, SimpleGraph.card_neighborFinset_eq_degree]
        simp
      | succ j =>
        have hm1 : 1 ≤ j + 1 := by omega
        have hmltd : j + 1 < d := by omega
        have hih := ih hm1 (by omega)
        have hdc : ∑ u ∈ L (j + 1), (G.neighborFinset u ∩ L (j + 2)).card =
            ∑ v ∈ L (j + 2), (G.neighborFinset v ∩ L (j + 1)).card := by
          trans ∑ u ∈ L (j + 1), ∑ v ∈ L (j + 2), if G.Adj u v then 1 else 0
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.card_filter]; congr 1; ext v
            simp only [mem_inter, mem_neighborFinset, mem_filter, and_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.card_filter]; congr 1; ext u
            simp only [mem_inter, mem_neighborFinset, mem_filter, SimpleGraph.adj_comm, and_comm]
        have hlhs : 2 * (L (j + 1)).card ≤ ∑ u ∈ L (j + 1), (G.neighborFinset u ∩ L (j + 2)).card := by
          have hle := Finset.sum_le_sum (s := L (j + 1)) (f := fun _ => 2)
            (g := fun u => (G.neighborFinset u ∩ L (j + 2)).card)
            (fun u hu => hchild_card (j + 1) hm1 hmltd u (Finset.mem_filter.mp hu).2)
          simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle
        have hrhs : ∑ v ∈ L (j + 2), (G.neighborFinset v ∩ L (j + 1)).card = (L (j + 2)).card := by
          have hcongr : ∑ v ∈ L (j + 2), (G.neighborFinset v ∩ L (j + 1)).card =
              ∑ _v ∈ L (j + 2), 1 :=
            Finset.sum_congr rfl (fun v hv =>
              huniq_parent (j + 2) (by omega) hmd v (Finset.mem_filter.mp hv).2)
          rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        have hmul : G.degree r * (2 * 2 ^ j) = 2 * (G.degree r * 2 ^ j) := Nat.mul_left_comm _ _ _
        simp only [Nat.add_sub_cancel] at hih ⊢
        rw [hpow, hmul]
        change 2 * (G.degree r * 2 ^ j) ≤ (L (j + 2)).card
        omega
  have hL0 : (L 0).card = 1 := by
    have h0 : L 0 = {r} := by
      ext v
      simp only [L, mem_filter, mem_univ, true_and, mem_singleton]
      exact dist_eq_zero_iff_connected hconn r v
    rw [h0, Finset.card_singleton]
  have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ) L := by
    intro a _ b _ hab
    change Disjoint (L a) (L b)
    rw [Finset.disjoint_left]
    intro v hva hvb
    simp only [L, mem_filter, mem_univ, true_and] at hva hvb
    exact hab (hva.symm.trans hvb)
  have hle : ∑ k ∈ Finset.range (d + 1), (L k).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hsplit : ∑ k ∈ Finset.range (d + 1), (L k).card =
      (L 0).card + ∑ j ∈ Finset.range d, (L (j + 1)).card := by
    rw [Finset.sum_range_succ']; omega
  have hgeom : ∀ n : ℕ, (∀ j < n, G.degree r * 2 ^ j ≤ (L (j + 1)).card) →
      G.degree r * (2 ^ n - 1) ≤ ∑ j ∈ Finset.range n, (L (j + 1)).card := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      rw [Finset.sum_range_succ]
      have h1 := ih (fun j hj => h j (by omega))
      have h2 := h m (by omega)
      have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      have hmul_sub : G.degree r * (2 ^ (m + 1) - 1) =
          G.degree r * (2 ^ m - 1) + G.degree r * 2 ^ m := by
        rw [← Nat.mul_add]
        congr 1
        omega
      omega
  have hsum := hgeom d (fun j hj => by simpa using hlayer_card (j + 1) (by omega) (by omega))
  omega

/-- Degree-boosted even-girth edge-rooted Moore tree bound for `minDegree >= 3`:
if `G` is connected with `∀ v, 3 ≤ G.degree v`, girth `>= 2 * d` (`1 <= d`), and `G.Adj r1 r2`,
then `2 + (G.degree r1 + G.degree r2 - 2) * (2 ^ (d - 1) - 1) <= Fintype.card V`. -/
theorem tf_moore_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hconn : G.Connected) {d : ℕ} (hd : 1 ≤ d)
    (hg : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length)
    {r1 r2 : V} (hr12 : G.Adj r1 r2) :
    2 + (G.degree r1 + G.degree r2 - 2) * (2 ^ (d - 1) - 1) ≤ Fintype.card V := by
  let edist : V → ℕ := fun v => min (G.dist r1 v) (G.dist r2 v)
  let E : ℕ → Finset V := fun k => Finset.univ.filter (fun v => edist v = k)
  have hedist_adj : ∀ {u v : V}, G.Adj u v → edist v ≤ edist u + 1 := by
    intro u v huv
    have h1 := dist_le_add_one_of_adj (hconn r1 u) huv
    have h2 := dist_le_add_one_of_adj (hconn r2 u) huv
    dsimp only [edist]; omega
  have hdist_r12 : ∀ v : V, G.dist r1 v ≤ G.dist r2 v + 1 ∧ G.dist r2 v ≤ G.dist r1 v + 1 := by
    intro v
    constructor
    · obtain ⟨p, hplen⟩ := (hconn r2 v).exists_walk_length_eq_dist
      have hle := G.dist_le (Walk.cons hr12 p)
      simp only [Walk.length_cons, hplen] at hle; exact hle
    · obtain ⟨p, hplen⟩ := (hconn r1 v).exists_walk_length_eq_dist
      have hle := G.dist_le (Walk.cons hr12.symm p)
      simp only [Walk.length_cons, hplen] at hle; exact hle
  have huniq_parent : ∀ k, 1 ≤ k → k < d → ∀ v, edist v = k →
      (G.neighborFinset v ∩ E (k - 1)).card = 1 := by
    intro k hk1 hkd v hdv
    have hside : ∀ (a b : V), (a = r1 ∧ b = r2) ∨ (a = r2 ∧ b = r1) →
        G.dist a v = k → k ≤ G.dist b v →
        (G.neighborFinset v ∩ E (k - 1)).card = 1 := by
      intro a b hab_eq hav hbv
      have hab_dist : ∀ x : V, G.dist a x ≤ G.dist b x + 1 ∧ edist x = min (G.dist a x) (G.dist b x) := by
        intro x
        rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(hdist_r12 x).1, rfl⟩
        · exact ⟨(hdist_r12 x).2, by dsimp only [edist]; omega⟩
      obtain ⟨u0, hu0v, hu0d⟩ := exists_parent_of_dist_pos hconn (by omega : 1 ≤ G.dist a v)
      have hu0_mem : u0 ∈ G.neighborFinset v ∩ E (k - 1) := by
        simp only [E, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
        have h1 := hedist_adj hu0v
        have h2 := (hab_dist u0).2
        exact ⟨hu0v.symm, by omega⟩
      rw [Finset.card_eq_one]
      refine ⟨u0, Finset.eq_singleton_iff_unique_mem.mpr ⟨hu0_mem, fun u hu => ?_⟩⟩
      simp only [E, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hu
      have hud_ge : k - 1 ≤ G.dist a u := by
        have := dist_le_add_one_of_adj (hconn a u) hu.1.symm; omega
      have hud_eq : G.dist a u = k - 1 := by
        have hmin' := (hab_dist u).2
        have hle := (hab_dist u).1
        by_cases hlt : G.dist a u = k - 1
        · exact hlt
        · exfalso
          have hda_eq_k : G.dist a u = k := by omega
          obtain ⟨w, c, i, hc, _, hclen⟩ :=
            cycle_of_same_dist_adj (hconn a u) (hconn a v) hu.1.symm (by omega)
          have := hg w c hc
          omega
      by_contra hne
      obtain ⟨w, c, i, hc, _, hclen⟩ := cycle_of_same_dist_common_nbr (hconn a u) (hconn a u0)
        hne (by omega) hu.1.symm hu0v (by omega)
      have := hg w c hc
      omega
    dsimp only [edist] at hdv
    by_cases h1 : G.dist r1 v ≤ G.dist r2 v
    · exact hside r1 r2 (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
    · exact hside r2 r1 (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega)
  have hno_same : ∀ k, 1 ≤ k → k + 1 < d → ∀ u, edist u = k →
      G.neighborFinset u ∩ E k = ∅ := by
    intro k hk1 hkd u hdu
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [E, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hv
    have hside : ∀ (a b : V), (a = r1 ∧ b = r2) ∨ (a = r2 ∧ b = r1) →
        G.dist a u = k → k ≤ G.dist b u → False := by
      intro a b hab_eq hau _
      have hab_dist : ∀ x : V, G.dist a x ≤ G.dist b x + 1 ∧ edist x = min (G.dist a x) (G.dist b x) := by
        intro x
        rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(hdist_r12 x).1, rfl⟩
        · exact ⟨(hdist_r12 x).2, by dsimp only [edist]; omega⟩
      have hav_le : G.dist a v ≤ k + 1 := by
        have := dist_le_add_one_of_adj (hconn a u) hv.1; omega
      have hav_ge : k ≤ G.dist a v := by
        have := (hab_dist v).2; omega
      by_cases havk : G.dist a v = k
      · obtain ⟨w, c, i, hc, _, hclen⟩ :=
          cycle_of_same_dist_adj (hconn a u) (hconn a v) hv.1 (by omega)
        have := hg w c hc; omega
      · have hav1 : G.dist a v = k + 1 := by omega
        have hbv : G.dist b v = k := by have := (hab_dist v).2; omega
        obtain ⟨p, hpv, hpd⟩ := exists_parent_of_dist_pos hconn (by omega : 1 ≤ G.dist b v)
        have hpa_le : G.dist a p ≤ k := by have := (hab_dist p).1; omega
        have hpa_ge : k ≤ G.dist a p := by
          have := dist_le_add_one_of_adj (hconn a p) hpv; omega
        have hpu : p ≠ u := by
          intro h; rw [h] at hpd
          have := (hab_dist u).2; omega
        obtain ⟨w, c, i, hc, _, hclen⟩ := cycle_of_same_dist_common_nbr (hconn a u) (hconn a p)
          hpu.symm (by omega) hv.1 hpv (by omega)
        have := hg w c hc; omega
    dsimp only [edist] at hdu
    by_cases h1 : G.dist r1 u ≤ G.dist r2 u
    · exact hside r1 r2 (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
    · exact hside r2 r1 (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega)
  have hE0 : E 0 = {r1, r2} := by
    ext v
    simp only [E, edist, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      ← dist_eq_zero_iff_connected hconn r1 v, ← dist_eq_zero_iff_connected hconn r2 v]
    omega
  have hE0_card : (E 0).card = 2 := by
    rw [hE0, Finset.card_insert_of_notMem (by simp [hr12.ne]), Finset.card_singleton]
  have hE0_child : ∀ u, u ∈ E 0 → (G.neighborFinset u ∩ E 1).card = G.degree u - 1 := by
    intro u hu0
    have hdu : edist u = 0 := (mem_filter.mp hu0).2
    rw [hE0, mem_insert, mem_singleton] at hu0
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ E 0) ∪ (G.neighborFinset u ∩ E 1) := by
      intro v hv
      have huv : G.Adj u v := (mem_neighborFinset G _ _).mp hv
      have hle1 : edist v ≤ 1 := by have := hedist_adj huv; omega
      simp only [E, mem_union, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      by_cases h0 : edist v = 0
      · exact Or.inl ⟨huv, h0⟩
      · exact Or.inr ⟨huv, by omega⟩
    have heq : G.neighborFinset u = (G.neighborFinset u ∩ E 0) ∪ (G.neighborFinset u ∩ E 1) :=
      Finset.Subset.antisymm hsub (Finset.union_subset inter_subset_left inter_subset_left)
    have hdisj : Disjoint (G.neighborFinset u ∩ E 0) (G.neighborFinset u ∩ E 1) := by
      rw [Finset.disjoint_left]
      intro v h1 h2; simp only [E, mem_inter, mem_filter, mem_univ, true_and] at h1 h2; omega
    have hE0_nbr : (G.neighborFinset u ∩ E 0).card = 1 := by
      rcases hu0 with hu1 | hu2
      · rw [hu1]
        have : G.neighborFinset r1 ∩ E 0 = {r2} := by
          rw [hE0]; ext x; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left (fun hx => (hx ▸ h1).ne rfl),
                 fun hx => ⟨hx ▸ hr12, Or.inr hx⟩⟩
        rw [this, Finset.card_singleton]
      · rw [hu2]
        have : G.neighborFinset r2 ∩ E 0 = {r1} := by
          rw [hE0]; ext x; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right (fun hx => (hx ▸ h1).ne rfl),
                 fun hx => ⟨hx ▸ hr12.symm, Or.inl hx⟩⟩
        rw [this, Finset.card_singleton]
    have hcard := congrArg Finset.card heq
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj, hE0_nbr] at hcard
    omega
  have hchild_ge2 : ∀ m, 1 ≤ m → m + 1 < d → ∀ u, edist u = m →
      2 ≤ (G.neighborFinset u ∩ E (m + 1)).card := by
    intro m hm1 hmd u hdu
    have hsub : G.neighborFinset u ⊆
        (G.neighborFinset u ∩ E (m - 1)) ∪ (G.neighborFinset u ∩ E (m + 1)) := by
      intro v hv
      have huv : G.Adj u v := (mem_neighborFinset G _ _).mp hv
      have hle1 : edist v ≤ m + 1 := by have := hedist_adj huv; omega
      have hge1 : m ≤ edist v + 1 := by have := hedist_adj huv.symm; omega
      have hneq : edist v ≠ m := by
        intro hvm
        have hmem : v ∈ G.neighborFinset u ∩ E m := by
          simp only [E, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
          exact ⟨huv, hvm⟩
        rw [hno_same m hm1 hmd u hdu] at hmem
        exact Finset.notMem_empty v hmem
      simp only [E, mem_union, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      by_cases hlt : edist v = m - 1
      · exact Or.inl ⟨huv, hlt⟩
      · exact Or.inr ⟨huv, by omega⟩
    have heq : G.neighborFinset u =
        (G.neighborFinset u ∩ E (m - 1)) ∪ (G.neighborFinset u ∩ E (m + 1)) :=
      Finset.Subset.antisymm hsub (Finset.union_subset inter_subset_left inter_subset_left)
    have hdisj : Disjoint (G.neighborFinset u ∩ E (m - 1)) (G.neighborFinset u ∩ E (m + 1)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2; simp only [E, mem_inter, mem_filter, mem_univ, true_and] at h1 h2; omega
    have hpar : (G.neighborFinset u ∩ E (m - 1)).card = 1 :=
      huniq_parent m hm1 (by omega) u hdu
    have hcard := congrArg Finset.card heq
    have hdeg := hmin u
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj, hpar] at hcard
    omega
  let base : ℕ := G.degree r1 + G.degree r2 - 2
  have hlayer_card : ∀ k, 1 ≤ k → k < d → base * 2 ^ (k - 1) ≤ (E k).card := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmd
      have hdc : ∑ u ∈ E m, (G.neighborFinset u ∩ E (m + 1)).card =
          ∑ v ∈ E (m + 1), (G.neighborFinset v ∩ E m).card := by
        trans ∑ u ∈ E m, ∑ v ∈ E (m + 1), if G.Adj u v then 1 else 0
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]; congr 1; ext v
          simp only [mem_inter, mem_neighborFinset, mem_filter, and_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.card_filter]; congr 1; ext u
          simp only [mem_inter, mem_neighborFinset, mem_filter, SimpleGraph.adj_comm, and_comm]
      have hrhs : ∑ v ∈ E (m + 1), (G.neighborFinset v ∩ E m).card = (E (m + 1)).card := by
        have hcongr : ∑ v ∈ E (m + 1), (G.neighborFinset v ∩ E m).card = ∑ _v ∈ E (m + 1), 1 :=
          Finset.sum_congr rfl (fun v hv => huniq_parent (m + 1) (by omega) hmd v (mem_filter.mp hv).2)
        rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
      cases m with
      | zero =>
        have hlhs : ∑ u ∈ E 0, (G.neighborFinset u ∩ E 1).card = base := by
          rw [hE0, Finset.sum_pair hr12.ne,
            hE0_child r1 (by rw [hE0]; exact mem_insert_self _ _),
            hE0_child r2 (by rw [hE0]; exact mem_insert_of_mem (mem_singleton_self _))]
          have h1 := hmin r1
          have h2 := hmin r2
          dsimp only [base]; omega
        rw [hlhs, hrhs] at hdc
        simp only [Nat.sub_self, pow_zero, mul_one]
        omega
      | succ j =>
        have hih := ih (by omega) (by omega)
        have hlhs : 2 * (E (j + 1)).card ≤ ∑ u ∈ E (j + 1), (G.neighborFinset u ∩ E (j + 2)).card := by
          have hle := Finset.sum_le_sum (s := E (j + 1)) (f := fun _ => 2)
            (g := fun u => (G.neighborFinset u ∩ E (j + 2)).card)
            (fun u hu => hchild_ge2 (j + 1) (by omega) hmd u (mem_filter.mp hu).2)
          simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        have hmul : base * (2 * 2 ^ j) = 2 * (base * 2 ^ j) := Nat.mul_left_comm _ _ _
        simp only [Nat.add_sub_cancel] at hih ⊢
        rw [hpow, hmul]
        change 2 * (base * 2 ^ j) ≤ (E (j + 2)).card
        have hdc' : ∑ u ∈ E (j + 1), (G.neighborFinset u ∩ E (j + 2)).card = (E (j + 2)).card := by
          simpa [Nat.add_assoc] using hdc.trans hrhs
        omega
  have hdisj : Set.PairwiseDisjoint (Finset.range d : Set ℕ) E := by
    intro a _ b _ hab
    change Disjoint (E a) (E b)
    rw [Finset.disjoint_left]
    intro v hva hvb
    simp only [E, mem_filter, mem_univ, true_and] at hva hvb
    exact hab (hva.symm.trans hvb)
  have hle : ∑ k ∈ Finset.range d, (E k).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hd_eq : d = (d - 1) + 1 := by omega
  have hsplit : ∑ k ∈ Finset.range d, (E k).card =
      (E 0).card + ∑ j ∈ Finset.range (d - 1), (E (j + 1)).card := by
    conv_lhs => rw [hd_eq]
    rw [Finset.sum_range_succ']; omega
  have hgeom : ∀ n : ℕ, (∀ j < n, base * 2 ^ j ≤ (E (j + 1)).card) →
      base * (2 ^ n - 1) ≤ ∑ j ∈ Finset.range n, (E (j + 1)).card := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      rw [Finset.sum_range_succ]
      have h1 := ih (fun j hj => h j (by omega))
      have h2 := h m (by omega)
      have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      have hmul_sub : base * (2 ^ (m + 1) - 1) = base * (2 ^ m - 1) + base * 2 ^ m := by
        rw [← Nat.mul_add]
        congr 1
        omega
      omega
  have hsum := hgeom (d - 1) (fun j hj => by simpa using hlayer_card (j + 1) (by omega) (by omega))
  dsimp only [base] at hsum
  omega

/-- Unified distance-layer lower bounds up to distance 4 in a connected graph of girth `>= 7`
with no `C_8` and minimum degree `>= m` (`2 <= m`), rooted at an arbitrary vertex `r`. -/
private theorem girth7_no_c8_layers {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : 2 ≤ m) (hmin : ∀ v : V, m ≤ G.degree v) (hconn : G.Connected)
    (hg7 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8) (r : V) :
    (Finset.univ.filter (fun v => G.dist r v = 0)).card = 1 ∧
    (Finset.univ.filter (fun v => G.dist r v = 1)).card = G.degree r ∧
    G.degree r * (m - 1) ≤ (Finset.univ.filter (fun v => G.dist r v = 2)).card ∧
    G.degree r * (m - 1) * (m - 1) ≤ (Finset.univ.filter (fun v => G.dist r v = 3)).card ∧
    G.degree r * (m - 1) * ((m - 1) * (m - 1) - (G.degree r - 1)) ≤
      (Finset.univ.filter (fun v => G.dist r v = 4)).card := by
  let L : ℕ → Finset V := fun k => Finset.univ.filter (fun v => G.dist r v = k)
  have hdist_ne : ∀ {x y : V}, G.dist r x ≠ G.dist r y → x ≠ y :=
    fun h hxy => h (congrArg (G.dist r) hxy)
  have huniq_parent : ∀ k, 1 ≤ k → k ≤ 3 → ∀ v, G.dist r v = k →
      (G.neighborFinset v ∩ L (k - 1)).card = 1 := by
    intro k hk1 hk3 v hdv
    obtain ⟨u0, hu0v, hu0d⟩ := exists_parent_of_dist_pos hconn (by omega : 1 ≤ G.dist r v)
    have hu0_mem : u0 ∈ G.neighborFinset v ∩ L (k - 1) := by
      simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      exact ⟨hu0v.symm, by omega⟩
    rw [Finset.card_eq_one]
    refine ⟨u0, Finset.eq_singleton_iff_unique_mem.mpr ⟨hu0_mem, fun u hu => ?_⟩⟩
    simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hu
    by_contra hne
    obtain ⟨w, c, i, hc, _, hclen⟩ := cycle_of_same_dist_common_nbr (hconn r u) (hconn r u0)
      hne (by omega) hu.1.symm hu0v (by omega)
    have hge := hg7 w c hc
    omega
  have hno_same : ∀ k, 1 ≤ k → k ≤ 2 → ∀ u, G.dist r u = k →
      G.neighborFinset u ∩ L k = ∅ := by
    intro k hk1 hk2 u hdu
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hv
    obtain ⟨w, c, i, hc, _, hclen⟩ :=
      cycle_of_same_dist_adj (hconn r u) (hconn r v) hv.1 (by omega)
    have hge := hg7 w c hc
    omega
  have hchild_eq : ∀ k, 1 ≤ k → k ≤ 2 → ∀ u, G.dist r u = k →
      (G.neighborFinset u ∩ L (k + 1)).card = G.degree u - 1 := by
    intro k hk1 hk2 u hdu
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ L (k - 1)) ∪
        (G.neighborFinset u ∩ L (k + 1)) := by
      intro v hv
      have huv : G.Adj u v := (mem_neighborFinset G u v).mp hv
      have hle1 : G.dist r v ≤ k + 1 := by
        have := dist_le_add_one_of_adj (hconn r u) huv; omega
      have hle2 : k ≤ G.dist r v + 1 := by
        have := dist_le_add_one_of_adj (hconn r v) huv.symm; omega
      have hneqk : G.dist r v ≠ k := by
        intro hvk
        have hmem : v ∈ G.neighborFinset u ∩ L k := by
          simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
          exact ⟨huv, hvk⟩
        rw [hno_same k hk1 hk2 u hdu] at hmem
        exact Finset.notMem_empty v hmem
      simp only [L, mem_union, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      by_cases hlt : G.dist r v = k - 1
      · exact Or.inl ⟨huv, hlt⟩
      · exact Or.inr ⟨huv, by omega⟩
    have heq : G.neighborFinset u =
        (G.neighborFinset u ∩ L (k - 1)) ∪ (G.neighborFinset u ∩ L (k + 1)) :=
      Finset.Subset.antisymm hsub (Finset.union_subset inter_subset_left inter_subset_left)
    have hdisj : Disjoint (G.neighborFinset u ∩ L (k - 1)) (G.neighborFinset u ∩ L (k + 1)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [L, mem_inter, mem_filter, mem_univ, true_and] at hv1 hv2
      omega
    have hcard := congrArg Finset.card heq
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj,
      huniq_parent k hk1 (by omega) u hdu] at hcard
    omega
  have hL0 : (L 0).card = 1 := by
    have h0 : L 0 = {r} := by
      ext v
      simp only [L, mem_filter, mem_univ, true_and, mem_singleton]
      exact dist_eq_zero_iff_connected hconn r v
    rw [h0, Finset.card_singleton]
  have hL1 : (L 1).card = G.degree r := by
    have h1 : L 1 = G.neighborFinset r := by
      ext v
      simp only [L, mem_filter, mem_univ, true_and, mem_neighborFinset]
      exact dist_eq_one_iff_adj hconn r v
    rw [h1, SimpleGraph.card_neighborFinset_eq_degree]
  have hdc_layer : ∀ k, ∑ u ∈ L k, (G.neighborFinset u ∩ L (k + 1)).card =
      ∑ v ∈ L (k + 1), (G.neighborFinset v ∩ L k).card := by
    intro k
    trans ∑ u ∈ L k, ∑ v ∈ L (k + 1), if G.Adj u v then 1 else 0
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]; congr 1; ext v
      simp only [mem_inter, mem_neighborFinset, mem_filter, and_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]; congr 1; ext u
      simp only [mem_inter, mem_neighborFinset, mem_filter, SimpleGraph.adj_comm, and_comm]
  have hL2 : G.degree r * (m - 1) ≤ (L 2).card := by
    have hlhs : (L 1).card * (m - 1) ≤ ∑ u ∈ L 1, (G.neighborFinset u ∩ L 2).card := by
      have hle := Finset.sum_le_sum (s := L 1) (f := fun _ => m - 1)
        (g := fun u => (G.neighborFinset u ∩ L 2).card)
        (fun u hu => by
          rw [hchild_eq 1 (by omega) (by omega) u (mem_filter.mp hu).2]
          have := hmin u; omega)
      simpa [Finset.sum_const, smul_eq_mul] using hle
    have hrhs : ∑ v ∈ L 2, (G.neighborFinset v ∩ L 1).card = (L 2).card := by
      have hcongr : ∑ v ∈ L 2, (G.neighborFinset v ∩ L 1).card = ∑ _v ∈ L 2, 1 :=
        Finset.sum_congr rfl fun v hv =>
          huniq_parent 2 (by omega) (by omega) v (mem_filter.mp hv).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
    have hdc : ∑ u ∈ L 1, (G.neighborFinset u ∩ L 2).card =
        ∑ v ∈ L 2, (G.neighborFinset v ∩ L 1).card := hdc_layer 1
    rw [hL1] at hlhs
    omega
  have hL3 : G.degree r * (m - 1) * (m - 1) ≤ (L 3).card := by
    have hlhs : (L 2).card * (m - 1) ≤ ∑ u ∈ L 2, (G.neighborFinset u ∩ L 3).card := by
      have hle := Finset.sum_le_sum (s := L 2) (f := fun _ => m - 1)
        (g := fun u => (G.neighborFinset u ∩ L 3).card)
        (fun u hu => by
          rw [hchild_eq 2 (by omega) (by omega) u (mem_filter.mp hu).2]
          have := hmin u; omega)
      simpa [Finset.sum_const, smul_eq_mul] using hle
    have hrhs : ∑ v ∈ L 3, (G.neighborFinset v ∩ L 2).card = (L 3).card := by
      have hcongr : ∑ v ∈ L 3, (G.neighborFinset v ∩ L 2).card = ∑ _v ∈ L 3, 1 :=
        Finset.sum_congr rfl fun v hv =>
          huniq_parent 3 (by omega) (by omega) v (mem_filter.mp hv).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
    have hdc : ∑ u ∈ L 2, (G.neighborFinset u ∩ L 3).card =
        ∑ v ∈ L 3, (G.neighborFinset v ∩ L 2).card := hdc_layer 2
    have hmul : G.degree r * (m - 1) * (m - 1) ≤ (L 2).card * (m - 1) :=
      Nat.mul_le_mul_right (m - 1) hL2
    omega
  -- Every vertex in `L 4` has at most 1 neighbor in `L 3` (else `C_4`, `C_6`, or `C_8`).
  have hL4_parent_le1 : ∀ w ∈ L 4, (G.neighborFinset w ∩ L 3).card ≤ 1 := by
    intro w hw
    have hdw : G.dist r w = 4 := (mem_filter.mp hw).2
    rw [Finset.card_le_one]
    intro u hu v hv
    simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hu hv
    by_contra huv
    obtain ⟨x, c, i, hc, hi_lt, hclen⟩ := cycle_of_same_dist_common_nbr (hconn r u) (hconn r v)
      huv (by omega) hu.1.symm hv.1.symm (by omega)
    have hge := hg7 x c hc
    have hne := hno8 x c hc
    omega
  have hL34_le_L4 : ∑ z ∈ L 3, (G.neighborFinset z ∩ L 4).card ≤ (L 4).card := by
    rw [hdc_layer 3]
    have hle := Finset.sum_le_sum (s := L 4)
      (f := fun w => (G.neighborFinset w ∩ L 3).card) (g := fun _ => 1) hL4_parent_le1
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using hle
  -- Parent and branch maps for vertices at positive distance from `r`.
  let par : V → V := fun v =>
    if h : 1 ≤ G.dist r v then Classical.choose (exists_parent_of_dist_pos hconn h) else r
  have hpar_adj : ∀ v, 1 ≤ G.dist r v → G.Adj (par v) v := by
    intro v hv
    simp only [par, dif_pos hv]
    exact (Classical.choose_spec (exists_parent_of_dist_pos hconn hv)).1
  have hpar_dist : ∀ v, 1 ≤ G.dist r v → G.dist r (par v) + 1 = G.dist r v := by
    intro v hv
    simp only [par, dif_pos hv]
    exact (Classical.choose_spec (exists_parent_of_dist_pos hconn hv)).2
  have hpar_uniq : ∀ k, 1 ≤ k → k ≤ 3 → ∀ v u, G.dist r v = k → G.dist r u = k - 1 →
      G.Adj u v → u = par v := by
    intro k hk1 hk3 v u hdv hdu huv
    have hle1 : (G.neighborFinset v ∩ L (k - 1)).card ≤ 1 :=
      (huniq_parent k hk1 hk3 v hdv).le
    have hu_mem : u ∈ G.neighborFinset v ∩ L (k - 1) := by
      simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      exact ⟨huv.symm, hdu⟩
    have hp_mem : par v ∈ G.neighborFinset v ∩ L (k - 1) := by
      simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      have hp1 := hpar_adj v (by omega)
      have hp2 := hpar_dist v (by omega)
      exact ⟨hp1.symm, by omega⟩
    exact Finset.card_le_one.mp hle1 u hu_mem (par v) hp_mem
  let br : V → V := fun z => par (par z)
  -- Partition `L 3` by parent `b ∈ L 2`.
  let T : V → Finset V := fun b => G.neighborFinset b ∩ L 3
  have hL3_eq : L 3 = (L 2).biUnion T := by
    ext z
    simp only [T, L, mem_biUnion, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
    constructor
    · intro hz
      have h1 : 1 ≤ G.dist r z := by omega
      exact ⟨par z, by have := hpar_dist z h1; omega, hpar_adj z h1, hz⟩
    · rintro ⟨_, _, _, hz⟩
      exact hz
  have hT_disj : Set.PairwiseDisjoint (L 2 : Set V) T := by
    intro b1 hb1 b2 hb2 hne
    change Disjoint (T b1) (T b2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [T, L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hz1 hz2
    have hdb1 : G.dist r b1 = 2 := (mem_filter.mp hb1).2
    have hdb2 : G.dist r b2 = 2 := (mem_filter.mp hb2).2
    have h1 : b1 = par z := hpar_uniq 3 (by omega) (by omega) z b1 hz1.2 (by omega) hz1.1
    have h2 : b2 = par z := hpar_uniq 3 (by omega) (by omega) z b2 hz2.2 (by omega) hz2.1
    exact hne (h1.trans h2.symm)
  -- For every `z ∈ L 3`, `deg_{L3}(z) + deg_{L4}(z) = G.degree z - 1`.
  have hL3_deg_split : ∀ z ∈ L 3,
      (G.neighborFinset z ∩ L 3).card + (G.neighborFinset z ∩ L 4).card = G.degree z - 1 := by
    intro z hz
    have hdz : G.dist r z = 3 := (mem_filter.mp hz).2
    have hsub : G.neighborFinset z ⊆ (G.neighborFinset z ∩ L 2) ∪
        ((G.neighborFinset z ∩ L 3) ∪ (G.neighborFinset z ∩ L 4)) := by
      intro y hy
      have hzy : G.Adj z y := (mem_neighborFinset G z y).mp hy
      have hle4 : G.dist r y ≤ 4 := by
        have := dist_le_add_one_of_adj (hconn r z) hzy; omega
      have hge2 : 2 ≤ G.dist r y := by
        have := dist_le_add_one_of_adj (hconn r y) hzy.symm; omega
      simp only [L, mem_union, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      by_cases h2 : G.dist r y = 2
      · exact Or.inl ⟨hzy, h2⟩
      · by_cases h3 : G.dist r y = 3
        · exact Or.inr (Or.inl ⟨hzy, h3⟩)
        · exact Or.inr (Or.inr ⟨hzy, by omega⟩)
    have heq : G.neighborFinset z = (G.neighborFinset z ∩ L 2) ∪
        ((G.neighborFinset z ∩ L 3) ∪ (G.neighborFinset z ∩ L 4)) :=
      Finset.Subset.antisymm hsub
        (Finset.union_subset inter_subset_left
          (Finset.union_subset inter_subset_left inter_subset_left))
    have hdisj34 : Disjoint (G.neighborFinset z ∩ L 3) (G.neighborFinset z ∩ L 4) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [L, mem_inter, mem_filter, mem_univ, true_and] at h1 h2; omega
    have hdisj2 : Disjoint (G.neighborFinset z ∩ L 2)
        ((G.neighborFinset z ∩ L 3) ∪ (G.neighborFinset z ∩ L 4)) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [L, mem_union, mem_inter, mem_filter, mem_univ, true_and] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    have hcard := congrArg Finset.card heq
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj34, huniq_parent 3 (by omega) (by omega) z hdz] at hcard
    omega
  -- Key bound: for each `b ∈ L 2`, `T b` sends at most `G.degree r - 1` directed edges into `L 3`.
  have hTb_L3_le : ∀ b ∈ L 2, ∑ z ∈ T b, (G.neighborFinset z ∩ L 3).card ≤ G.degree r - 1 := by
    intro b hb
    have hdb : G.dist r b = 2 := (mem_filter.mp hb).2
    let a_b : V := par b
    have hdab : G.dist r a_b = 1 := by
      dsimp only [a_b]; have := hpar_dist b (by omega); omega
    have hadj_ab : G.Adj a_b b := hpar_adj b (by omega)
    have hab_L1 : a_b ∈ L 1 := mem_filter.mpr ⟨mem_univ _, hdab⟩
    let E_b : Finset (V × V) := (T b ×ˢ L 3).filter (fun e => G.Adj e.1 e.2)
    have hEb_card : E_b.card = ∑ z ∈ T b, (G.neighborFinset z ∩ L 3).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext z'
      simp only [mem_inter, mem_neighborFinset, mem_filter, and_comm]
    -- Claim A: every edge `(z, z') ∈ E_b` lands in a different branch `br z' ∈ (L 1).erase a_b`.
    have hmaps : Set.MapsTo (fun e : V × V => br e.2) (E_b : Set (V × V))
        (((L 1).erase a_b : Finset V) : Set V) := by
      intro e he
      rcases e with ⟨z, z'⟩
      simp only [E_b, T, L, mem_coe, mem_filter, mem_product, mem_inter, mem_neighborFinset,
        mem_univ, true_and] at he
      rcases he with ⟨⟨⟨hbz, hdz⟩, hdz'⟩, hzz'⟩
      let p' : V := par z'
      have hdp' : G.dist r p' = 2 := by dsimp only [p']; have := hpar_dist z' (by omega); omega
      have hp'z' : G.Adj p' z' := hpar_adj z' (by omega)
      have hda' : G.dist r (br z') = 1 := by
        change G.dist r (par p') = 1
        have := hpar_dist p' (by omega); omega
      have ha'p' : G.Adj (br z') p' := hpar_adj p' (by omega)
      simp only [L, mem_coe, mem_erase, mem_filter, mem_univ, true_and]
      refine ⟨?_, hda'⟩
      intro heq_br
      by_cases hp'b : p' = b
      · obtain ⟨w, c, hc, hclen⟩ := cycle3 hzz' (hp'b ▸ hp'z'.symm) hbz
        have := hg7 w c hc; omega
      · have hnd5 : ([z', p', a_b, b, z] : List V).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨hdist_ne (by omega), hdist_ne (by omega), hdist_ne (by omega), hzz'.ne.symm⟩,
            ⟨hdist_ne (by omega), hp'b, hdist_ne (by omega)⟩,
            ⟨hdist_ne (by omega), hdist_ne (by omega)⟩,
            hdist_ne (by omega)⟩
        obtain ⟨w, c, hc, hclen⟩ :=
          cycle5 hzz' hp'z'.symm (heq_br ▸ ha'p'.symm) hadj_ab hbz hnd5
        have := hg7 w c hc; omega
    -- Claim B: `e ↦ br e.2` is injective on `E_b`.
    have hinj : Set.InjOn (fun e : V × V => br e.2) (E_b : Set (V × V)) := by
      intro e1 he1 e2 he2 hbreq
      by_contra hne_e
      have ha'_ne_ab : br e1.2 ≠ a_b :=
        (Finset.mem_erase.mp (Finset.mem_coe.mp (hmaps he1))).1
      rcases e1 with ⟨z1, z1'⟩
      rcases e2 with ⟨z2, z2'⟩
      dsimp only at hbreq ha'_ne_ab
      simp only [E_b, T, L, mem_coe, mem_filter, mem_product, mem_inter, mem_neighborFinset,
        mem_univ, true_and] at he1 he2
      rcases he1 with ⟨⟨⟨hbz1, hdz1⟩, hdz1'⟩, hz1z1'⟩
      rcases he2 with ⟨⟨⟨hbz2, hdz2⟩, hdz2'⟩, hz2z2'⟩
      let p1' : V := par z1'
      let p2' : V := par z2'
      let a' : V := br z1'
      have hdp1' : G.dist r p1' = 2 := by dsimp only [p1']; have := hpar_dist z1' (by omega); omega
      have hdp2' : G.dist r p2' = 2 := by dsimp only [p2']; have := hpar_dist z2' (by omega); omega
      have hp1'z1' : G.Adj p1' z1' := hpar_adj z1' (by omega)
      have hp2'z2' : G.Adj p2' z2' := hpar_adj z2' (by omega)
      have hda' : G.dist r a' = 1 := by
        change G.dist r (par p1') = 1
        have := hpar_dist p1' (by omega); omega
      have ha'p1' : G.Adj a' p1' := hpar_adj p1' (by omega)
      have ha'p2' : G.Adj a' p2' := by
        have h1 : G.Adj (br z2') p2' := hpar_adj p2' (by omega)
        rwa [← hbreq] at h1
      have hpar_z1 : par z1 = b := (hpar_uniq 3 (by omega) (by omega) z1 b hdz1 (by omega) hbz1).symm
      have hpar_z2 : par z2 = b := (hpar_uniq 3 (by omega) (by omega) z2 b hdz2 (by omega) hbz2).symm
      have hp1'_ne_b : p1' ≠ b := fun h =>
        ha'_ne_ab (show par p1' = par b by rw [h])
      have hp2'_ne_b : p2' ≠ b := fun h =>
        ha'_ne_ab (hbreq.trans (show par p2' = par b by rw [h]))
      have hz1_ne_z2' : z1 ≠ z2' := fun h =>
        hp2'_ne_b (show par z2' = b by rw [← h, hpar_z1])
      have hz2_ne_z1' : z2 ≠ z1' := fun h =>
        hp1'_ne_b (show par z1' = b by rw [← h, hpar_z2])
      by_cases hz12 : z1 = z2
      · have hz12' : z1' ≠ z2' := fun h => hne_e (Prod.ext hz12 h)
        have hz2'z1 : G.Adj z2' z1 := hz12 ▸ hz2z2'.symm
        by_cases hp12 : p1' = p2'
        · obtain ⟨w, c, hc, hclen⟩ :=
            cycle4 hz1z1' hp1'z1'.symm (hp12 ▸ hp2'z2') hz2'z1 (hdist_ne (by omega)) hz12'
          have := hg7 w c hc; omega
        · have hnd6 : ([z1', p1', a', p2', z2', z1] : List V).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_or, not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨hdist_ne (by omega), hdist_ne (by omega), hdist_ne (by omega), hz12',
                hz1z1'.ne.symm⟩,
              ⟨hdist_ne (by omega), hp12, hdist_ne (by omega), hdist_ne (by omega)⟩,
              ⟨hdist_ne (by omega), hdist_ne (by omega), hdist_ne (by omega)⟩,
              ⟨hdist_ne (by omega), hdist_ne (by omega)⟩,
              hz1_ne_z2'.symm⟩
          obtain ⟨w, c, hc, hclen⟩ :=
            cycle6 hz1z1' hp1'z1'.symm ha'p1'.symm ha'p2' hp2'z2' hz2'z1 hnd6
          have := hg7 w c hc; omega
      · by_cases hz12' : z1' = z2'
        · obtain ⟨w, c, hc, hclen⟩ :=
            cycle4 hbz1 hz1z1' (hz12' ▸ hz2z2'.symm) hbz2.symm (hdist_ne (by omega)) hz12
          have := hg7 w c hc; omega
        · by_cases hp12 : p1' = p2'
          · have hnd6 : ([z1, z1', p1', z2', z2, b] : List V).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_or, not_false_eq_true, List.nodup_nil, and_true]
              refine ⟨⟨hz1z1'.ne, hdist_ne (by omega), hz1_ne_z2', hz12, hdist_ne (by omega)⟩,
                ⟨hdist_ne (by omega), hz12', hz2_ne_z1'.symm, hdist_ne (by omega)⟩,
                ⟨hdist_ne (by omega), hdist_ne (by omega), hp1'_ne_b⟩,
                ⟨hz2z2'.ne.symm, hdist_ne (by omega)⟩,
                hdist_ne (by omega)⟩
            obtain ⟨w, c, hc, hclen⟩ :=
              cycle6 hbz1 hz1z1' hp1'z1'.symm (hp12 ▸ hp2'z2') hz2z2'.symm hbz2.symm hnd6
            have := hg7 w c hc; omega
          · have hnd8 : ([z1, z1', p1', a', p2', z2', z2, b] : List V).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_or, not_false_eq_true, List.nodup_nil, and_true]
              refine ⟨⟨hz1z1'.ne, hdist_ne (by omega), hdist_ne (by omega), hdist_ne (by omega),
                  hz1_ne_z2', hz12, hdist_ne (by omega)⟩,
                ⟨hdist_ne (by omega), hdist_ne (by omega), hdist_ne (by omega), hz12',
                  hz2_ne_z1'.symm, hdist_ne (by omega)⟩,
                ⟨hdist_ne (by omega), hp12, hdist_ne (by omega), hdist_ne (by omega), hp1'_ne_b⟩,
                ⟨hdist_ne (by omega), hdist_ne (by omega), hdist_ne (by omega),
                  hdist_ne (by omega)⟩,
                ⟨hdist_ne (by omega), hdist_ne (by omega), hp2'_ne_b⟩,
                ⟨hz2z2'.ne.symm, hdist_ne (by omega)⟩,
                hdist_ne (by omega)⟩
            obtain ⟨w, c, hc, hclen⟩ :=
              cycle8 hbz1 hz1z1' hp1'z1'.symm ha'p1'.symm ha'p2' hp2'z2' hz2z2'.symm hbz2.symm hnd8
            exact hno8 w c hc hclen
    have hcard_le : E_b.card ≤ ((L 1).erase a_b).card :=
      Finset.card_le_card_of_injOn (fun e => br e.2) hmaps hinj
    rw [Finset.card_erase_of_mem hab_L1, hL1, hEb_card] at hcard_le
    exact hcard_le
  -- Combine per-branch stub counts into the lower bound on `(L 4).card`.
  have hTb_L4_ge : ∀ b ∈ L 2,
      (m - 1) * (m - 1) - (G.degree r - 1) ≤ ∑ z ∈ T b, (G.neighborFinset z ∩ L 4).card := by
    intro b hb
    have hdb : G.dist r b = 2 := (mem_filter.mp hb).2
    have hTb_card : m - 1 ≤ (T b).card := by
      change m - 1 ≤ (G.neighborFinset b ∩ L 3).card
      rw [hchild_eq 2 (by omega) (by omega) b hdb]
      have := hmin b; omega
    have hsum_ge : (T b).card * (m - 1) ≤
        (∑ z ∈ T b, (G.neighborFinset z ∩ L 3).card) +
        (∑ z ∈ T b, (G.neighborFinset z ∩ L 4).card) := by
      rw [← Finset.sum_add_distrib]
      have hle := Finset.sum_le_sum (s := T b) (f := fun _ => m - 1)
        (g := fun z => (G.neighborFinset z ∩ L 3).card + (G.neighborFinset z ∩ L 4).card)
        (fun z hz => by
          rw [hL3_deg_split z (mem_inter.mp hz).2]
          have := hmin z; omega)
      simpa [Finset.sum_const, smul_eq_mul] using hle
    have hsq : (m - 1) * (m - 1) ≤ (T b).card * (m - 1) :=
      Nat.mul_le_mul_right (m - 1) hTb_card
    have hL3_le := hTb_L3_le b hb
    omega
  have hL4 : G.degree r * (m - 1) * ((m - 1) * (m - 1) - (G.degree r - 1)) ≤ (L 4).card := by
    have hpart : ∑ z ∈ L 3, (G.neighborFinset z ∩ L 4).card =
        ∑ b ∈ L 2, ∑ z ∈ T b, (G.neighborFinset z ∩ L 4).card := by
      rw [hL3_eq, Finset.sum_biUnion hT_disj]
    have hsum_L2 : (L 2).card * ((m - 1) * (m - 1) - (G.degree r - 1)) ≤
        ∑ b ∈ L 2, ∑ z ∈ T b, (G.neighborFinset z ∩ L 4).card := by
      have hle := Finset.sum_le_sum (s := L 2)
        (f := fun _ => (m - 1) * (m - 1) - (G.degree r - 1))
        (g := fun b => ∑ z ∈ T b, (G.neighborFinset z ∩ L 4).card) hTb_L4_ge
      simpa [Finset.sum_const, smul_eq_mul] using hle
    have hmul := Nat.mul_le_mul_right ((m - 1) * (m - 1) - (G.degree r - 1)) hL2
    omega
  exact ⟨hL0, hL1, hL2, hL3, hL4⟩

/-- Connected graphs of minimum degree `>= 3`, girth `>= 7`, and no `C_8` have at least 34 vertices. -/
theorem tf_girth7_no_c8_ge_34 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hconn : G.Connected)
    (hg7 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8) :
    34 ≤ Fintype.card V := by
  obtain ⟨v0⟩ := hconn.nonempty
  obtain ⟨r, _, hr_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset V) (fun v => G.degree v) ⟨v0, Finset.mem_univ v0⟩
  have hmin_r : ∀ v : V, G.degree r ≤ G.degree v := fun v => hr_min v (Finset.mem_univ v)
  have hdr3 : 3 ≤ G.degree r := hmin r
  obtain ⟨hL0, hL1, hL2, hL3, hL4⟩ :=
    girth7_no_c8_layers (m := G.degree r) (by omega) hmin_r hconn hg7 hno8 r
  let L : ℕ → Finset V := fun k => Finset.univ.filter (fun v => G.dist r v = k)
  have hdisj : Set.PairwiseDisjoint (Finset.range 5 : Set ℕ) L := by
    intro a _ b _ hab
    change Disjoint (L a) (L b)
    rw [Finset.disjoint_left]
    intro v hva hvb
    simp only [L, mem_filter, mem_univ, true_and] at hva hvb
    exact hab (hva.symm.trans hvb)
  have hsum_le : ∑ k ∈ Finset.range 5, (L k).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hsum_eq : ∑ k ∈ Finset.range 5, (L k).card =
      (L 0).card + (L 1).card + (L 2).card + (L 3).card + (L 4).card := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  let k : ℕ := G.degree r - 1
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hdk : 6 ≤ G.degree r * k := Nat.mul_le_mul hdr3 hk2
  have hdk2 : 12 ≤ G.degree r * k * k := Nat.mul_le_mul hdk hk2
  have hsub : k * (k - 1) = k * k - k := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hkk : 2 ≤ k * k - k := by
    rw [← hsub]
    exact Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
  have hdk3 : 12 ≤ G.degree r * k * (k * k - k) := Nat.mul_le_mul hdk hkk
  dsimp only [k] at hdk hdk2 hdk3
  dsimp only [L] at hsum_le hsum_eq
  omega

/-- Connected graphs of minimum degree `>= 4`, girth `>= 7`, and no `C_8` have at least 125 vertices. -/
theorem tf_girth7_no_c8_min4_ge_125 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin4 : ∀ v : V, 4 ≤ G.degree v) (hconn : G.Connected)
    (hg7 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8) :
    125 ≤ Fintype.card V := by
  obtain ⟨v0⟩ := hconn.nonempty
  obtain ⟨r, _, hr_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset V) (fun v => G.degree v) ⟨v0, Finset.mem_univ v0⟩
  have hmin_r : ∀ v : V, G.degree r ≤ G.degree v := fun v => hr_min v (Finset.mem_univ v)
  have hdr4 : 4 ≤ G.degree r := hmin4 r
  obtain ⟨hL0, hL1, hL2, hL3, hL4⟩ :=
    girth7_no_c8_layers (m := G.degree r) (by omega) hmin_r hconn hg7 hno8 r
  let L : ℕ → Finset V := fun k => Finset.univ.filter (fun v => G.dist r v = k)
  have hdisj : Set.PairwiseDisjoint (Finset.range 5 : Set ℕ) L := by
    intro a _ b _ hab
    change Disjoint (L a) (L b)
    rw [Finset.disjoint_left]
    intro v hva hvb
    simp only [L, mem_filter, mem_univ, true_and] at hva hvb
    exact hab (hva.symm.trans hvb)
  have hsum_le : ∑ k ∈ Finset.range 5, (L k).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hsum_eq : ∑ k ∈ Finset.range 5, (L k).card =
      (L 0).card + (L 1).card + (L 2).card + (L 3).card + (L 4).card := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  let k : ℕ := G.degree r - 1
  have hk3 : 3 ≤ k := by dsimp only [k]; omega
  have hdk : 12 ≤ G.degree r * k := Nat.mul_le_mul hdr4 hk3
  have hdk2 : 36 ≤ G.degree r * k * k := Nat.mul_le_mul hdk hk3
  have hsub : k * (k - 1) = k * k - k := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hkk : 6 ≤ k * k - k := by
    rw [← hsub]
    exact Nat.mul_le_mul hk3 (by omega : 2 ≤ k - 1)
  have hdk3 : 72 ≤ G.degree r * k * (k * k - k) := Nat.mul_le_mul hdk hkk
  dsimp only [k] at hdk hdk2 hdk3
  dsimp only [L] at hsum_le hsum_eq
  omega

/-- In a connected graph of minimum degree `>= 3`, girth `>= 7`, and no `C_8`, every vertex `r`
with `G.degree r <= 4` has eccentricity at least 4. -/
theorem tf_girth7_no_c8_deg3_ecc_ge_4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hconn : G.Connected)
    (hg7 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    (r : V) (hr : G.degree r ≤ 4) :
    ∃ w : V, ∀ p : G.Walk r w, 4 ≤ p.length := by
  obtain ⟨_, _, _, _, hL4⟩ :=
    girth7_no_c8_layers (m := 3) (by omega) hmin hconn hg7 hno8 r
  have hdr3 : 3 ≤ G.degree r := hmin r
  have hpos : 0 < (Finset.univ.filter (fun v => G.dist r v = 4)).card := by
    have h1 : 1 ≤ (3 - 1) * (3 - 1) - (G.degree r - 1) := by omega
    have h2 : 6 ≤ G.degree r * (3 - 1) := by omega
    have h3 : 6 ≤ G.degree r * (3 - 1) * ((3 - 1) * (3 - 1) - (G.degree r - 1)) :=
      Nat.mul_le_mul h2 h1
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hdw : G.dist r w = 4 := (Finset.mem_filter.mp hw).2
  exact ⟨w, fun p => by have := G.dist_le p; omega⟩

end TFGirthBounds

namespace TFOddCycleBounds

open SimpleGraph Finset
open scoped Classical

/-- Element `m` of `p.support` equals `p.getVert m`. -/
private theorem walk_getElem_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (m : ℕ) (hm : m < p.support.length) : p.support[m]'hm = p.getVert m := by
  induction p generalizing m with
  | nil =>
    have hm0 : m = 0 := by simp only [Walk.support_nil, List.length_singleton] at hm; omega
    subst hm0; rfl
  | @cons a b c hab rest ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih k (by simp only [Walk.support_cons, List.length_cons] at hm; omega)

/-- Build a walk from an adjacency chain `a :: L` ending at `b`. -/
private theorem exists_walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (a b : V),
      (L = [] → G.Adj a b) →
      (∀ (c : V) (cs : List V), L = c :: cs → G.Adj a c) →
      (∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) →
      (∀ hne : L ≠ [], G.Adj (L.getLast hne) b) →
      ∃ p : G.Walk a b, p.length = L.length + 1 ∧ p.support = a :: (L ++ [b])
  | [], a, b, hnil, _, _, _ => ⟨Walk.cons (hnil rfl) Walk.nil, rfl, rfl⟩
  | c :: rest, a, b, _, hcons, hchain, hlast => by
    have h1 : G.Adj a c := hcons c rest rfl
    obtain ⟨q, hqlen, hqsup⟩ := exists_walk_of_chain rest c b
      (fun h => by subst h; exact hlast (List.cons_ne_nil c []))
      (fun d ds h => by subst h; exact hchain 0 (by simp))
      (fun i hi => hchain (i + 1) (by simpa using hi))
      (fun hne => by simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil c rest))
    exact ⟨Walk.cons h1 q, by simp [hqlen], by simp [hqsup]⟩

/-- Turn a nodup cyclic list `a :: rest` of length at least 3 into a simple cycle. -/
private theorem exists_cycle_of_nodup_ring {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
    (hlen : 2 ≤ rest.length) (hnd : (a :: rest).Nodup)
    (hfirst : ∀ hne : rest ≠ [], G.Adj a (rest.head hne))
    (hchain : ∀ i (hi : i + 1 < rest.length), G.Adj rest[i] rest[i + 1])
    (hlast : ∀ hne : rest ≠ [], G.Adj (rest.getLast hne) a) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = rest.length + 1 := by
  cases rest with
  | nil => simp at hlen
  | cons c cs =>
    have h1 : G.Adj a c := hfirst (List.cons_ne_nil c cs)
    obtain ⟨q, hqlen, hqsup⟩ := exists_walk_of_chain cs c a
      (fun h => by subst h; exact hlast (List.cons_ne_nil c []))
      (fun d ds h => by subst h; exact hchain 0 (by simp))
      (fun i hi => hchain (i + 1) (by simpa using hi))
      (fun hne => by simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil c cs))
    have hcs1 : 1 ≤ cs.length := by simp only [List.length_cons] at hlen; omega
    refine ⟨a, Walk.cons h1 q, ?_, by simp [hqlen]⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [hqlen]; omega⟩
    rw [Walk.isPath_def]
    have htail : (Walk.cons h1 q).tail.support = q.support := by simp
    rw [htail, hqsup]
    obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hcons : c :: (cs ++ [a]) = (c :: cs) ++ [a] := rfl
    rw [hcons, List.nodup_append]
    refine ⟨hrest_nd, List.nodup_singleton a, fun x hx y hy eq => ?_⟩
    rw [List.mem_singleton.mp hy] at eq
    exact ha_not (eq ▸ hx)

/-- Join two internally vertex-disjoint simple paths `p, q : G.Walk x y` of total length `≥ 3`
into a simple cycle of length `p.length + q.length`. -/
private theorem join_disjoint_paths {V : Type*} {G : SimpleGraph V} {x y : V}
    (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = x ∨ z = y)
    (hlen3 : 3 ≤ p.length + q.length) :
    ∃ (c : G.Walk x x), c.IsCycle ∧ c.length = p.length + q.length := by
  let c : G.Walk x x := p.append q.reverse
  have hclen : c.length = p.length + q.length := by simp [c]
  refine ⟨c, ?_, hclen⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by omega⟩
  rw [Walk.isPath_def]
  cases p with
  | nil =>
    cases q with
    | nil => simp at hlen3
    | cons h1 q1 =>
      exfalso
      have hnd := hq.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (Walk.end_mem_support q1)
  | @cons _ a _ hxa p1 =>
    have hsup : (Walk.cons hxa p1 |>.append q.reverse).tail.support =
        p1.support ++ q.reverse.support.tail := by
      simp [Walk.support_append]
    rw [hsup, List.nodup_append]
    have hp_nd : (x :: p1.support).Nodup := by simpa [Walk.support_cons] using hp.support_nodup
    have hq_nd : q.reverse.support.Nodup := hq.reverse.support_nodup
    refine ⟨(List.nodup_cons.mp hp_nd).2, hq_nd.tail, ?_⟩
    intro z hzp1 z' hzqtail hzz'
    subst hzz'
    have hzp : z ∈ (Walk.cons hxa p1).support := List.mem_cons_of_mem x hzp1
    have hzq : z ∈ q.support := by
      have h1 : z ∈ q.reverse.support := List.mem_of_mem_tail hzqtail
      rw [Walk.support_reverse, List.mem_reverse] at h1
      exact h1
    rcases hdisj z hzp hzq with rfl | rfl
    · exact (List.nodup_cons.mp hp_nd).1 hzp1
    · cases hqr : q.reverse.support with
      | nil => exact (Walk.support_ne_nil q.reverse hqr).elim
      | cons hd tl =>
        have hhd : hd = z := by
          have h1 : (q.reverse.support).head (Walk.support_ne_nil q.reverse) = z :=
            Walk.head_support q.reverse
          simpa [hqr] using h1
        rw [hqr, List.tail_cons] at hzqtail
        rw [hqr, hhd, List.nodup_cons] at hq_nd
        exact hq_nd.1 hzqtail

/-- Shortest-path meeting lemma for two distinct vertices at equal distance from `r`. -/
private theorem shortest_paths_meet_same_dist {V : Type*} {G : SimpleGraph V}
    {r u v : V} (hru : G.Reachable r u) (hrv : G.Reachable r v)
    (huv : u ≠ v) (hdist : G.dist r u = G.dist r v) :
    ∃ (i : ℕ) (w : V) (p' : G.Walk w u) (q' : G.Walk w v),
      i < G.dist r u ∧ p'.IsPath ∧ q'.IsPath ∧
      p'.length = G.dist r u - i ∧ q'.length = G.dist r u - i ∧
      (∀ z ∈ p'.support, z ∈ q'.support → z = w) := by
  obtain ⟨p0, hp0len⟩ := hru.exists_walk_length_eq_dist
  obtain ⟨q0, hq0len⟩ := hrv.exists_walk_length_eq_dist
  let p : G.Walk r u := p0.bypass
  let q : G.Walk r v := q0.bypass
  have hp : p.IsPath := p0.bypass_isPath
  have hq : q.IsPath := q0.bypass_isPath
  have hplen : p.length = G.dist r u :=
    le_antisymm (p0.length_bypass_le_length.trans hp0len.le) (G.dist_le p)
  have hqlen : q.length = G.dist r v :=
    le_antisymm (q0.length_bypass_le_length.trans hq0len.le) (G.dist_le q)
  have hS_ne : ((Finset.range (p.length + 1)).filter (fun i => p.getVert i ∈ q.support)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      by rw [Walk.getVert_zero]; exact q.start_mem_support⟩⟩
  let i := ((Finset.range (p.length + 1)).filter (fun i => p.getVert i ∈ q.support)).max' hS_ne
  have hi_mem := Finset.max'_mem _ hS_ne
  have hi_le : i ≤ p.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
  have hi_on_q : p.getVert i ∈ q.support := (Finset.mem_filter.mp hi_mem).2
  have hi_max : ∀ k, i < k → k ≤ p.length → p.getVert k ∉ q.support := fun k hik hkl hk =>
    Nat.not_lt.mpr (Finset.le_max' _ k
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkl), hk⟩)) hik
  obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hi_on_q
  have hij : i = j := by
    have hle1 : G.dist r (p.getVert i) ≤ i := by
      simpa [Walk.take_length, Nat.min_eq_left hi_le] using G.dist_le (p.take i)
    have hle2 : G.dist r (q.getVert j) ≤ j := by
      simpa [Walk.take_length, Nat.min_eq_left hj_le] using G.dist_le (q.take j)
    have hge1 : p.length ≤ G.dist r (p.getVert i) + (p.length - i) := by
      rw [hplen]
      have hri : G.Reachable r (p.getVert i) := ⟨p.take i⟩
      obtain ⟨s, hslen⟩ := hri.exists_walk_length_eq_dist
      have hle := G.dist_le (s.append (p.drop i))
      rw [Walk.length_append, hslen, Walk.drop_length] at hle; omega
    have hge2 : q.length ≤ G.dist r (q.getVert j) + (q.length - j) := by
      rw [hqlen]
      have hrj : G.Reachable r (q.getVert j) := ⟨q.take j⟩
      obtain ⟨s, hslen⟩ := hrj.exists_walk_length_eq_dist
      have hle := G.dist_le (s.append (q.drop j))
      rw [Walk.length_append, hslen, Walk.drop_length] at hle; omega
    rw [hj_eq] at hle2 hge2; omega
  have hi_lt : i < G.dist r u := by
    by_contra hge
    have hieq : i = p.length := by omega
    have hjeq : j = q.length := by omega
    have huw : p.getVert i = u := by rw [hieq, p.getVert_length]
    have hvw : q.getVert j = v := by rw [hjeq, q.getVert_length]
    exact huv (huw.symm.trans (hj_eq.symm.trans hvw))
  let w : V := p.getVert i
  let p' : G.Walk w u := p.drop i
  let q' : G.Walk w v := (q.drop j).copy hj_eq rfl
  have hp' : p'.IsPath := hp.drop i
  have hq' : q'.IsPath := (Walk.isPath_copy ..).mpr (hq.drop j)
  have hp'_len : p'.length = G.dist r u - i := by rw [p.drop_length, hplen]
  have hq'_len : q'.length = G.dist r u - i := by
    simp only [q', Walk.length_copy, Walk.drop_length]; omega
  refine ⟨i, w, p', q', hi_lt, hp', hq', hp'_len, hq'_len, ?_⟩
  intro z hzp hzq
  obtain ⟨a, rfl, ha⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
  rw [hp'_len] at ha
  have hpa : p'.getVert a = p.getVert (i + a) := p.drop_getVert i a
  rw [hpa]
  by_cases ha0 : a = 0
  · subst ha0; rfl
  · exfalso
    have hzq_q : p.getVert (i + a) ∈ q.support := by
      rw [Walk.support_copy] at hzq
      obtain ⟨b, hb_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hzq
      rw [← hpa, ← hb_eq, Walk.drop_getVert]
      exact q.getVert_mem_support _
    exact hi_max (i + a) (by omega) (by omega) hzq_q

/-- An edge between two vertices at equal distance from `r` produces a simple odd cycle. -/
private theorem cycle_of_same_dist_adj {V : Type*} {G : SimpleGraph V}
    {r u v : V} (hru : G.Reachable r u) (hrv : G.Reachable r v)
    (huv : G.Adj u v) (hdist : G.dist r u = G.dist r v) :
    ∃ (w : V) (c : G.Walk w w) (i : ℕ),
      c.IsCycle ∧ i < G.dist r u ∧ c.length = 2 * (G.dist r u - i) + 1 := by
  obtain ⟨i, w, p', q', hi_lt, hp', hq', hp'_len, hq'_len, hmeet⟩ :=
    shortest_paths_meet_same_dist hru hrv huv.ne hdist
  have hv_not_p' : v ∉ p'.support := by
    intro hvp
    have hvw : v = w := hmeet v hvp q'.end_mem_support
    have hlen0 : q'.length = 0 := by
      have hnd := hq'.support_nodup
      cases hq'c : q' with
      | nil => rfl
      | cons h1 q1 =>
        rw [hq'c] at hnd
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact (hnd.1 (hvw ▸ Walk.end_mem_support q1)).elim
    omega
  have hp_ext : (p'.concat huv).IsPath := hp'.concat hv_not_p' huv
  have hdisj : ∀ z ∈ (p'.concat huv).support, z ∈ q'.support → z = w ∨ z = v := by
    intro z hzp hzq
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hzp
    rcases hzp with hzp' | rfl
    · exact Or.inl (hmeet z hzp' hzq)
    · exact Or.inr rfl
  obtain ⟨c, hc, hclen⟩ := join_disjoint_paths (p'.concat huv) q' hp_ext hq' hdisj
    (by rw [Walk.length_concat, hp'_len, hq'_len]; omega)
  exact ⟨w, c, i, hc, hi_lt, by rw [hclen, Walk.length_concat, hp'_len, hq'_len]; omega⟩

/-- Adjacent vertices differ in distance from `r` by at most `1`. -/
private theorem dist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} {r u v : V}
    (hru : G.Reachable r u) (huv : G.Adj u v) : G.dist r v ≤ G.dist r u + 1 := by
  obtain ⟨p, hplen⟩ := hru.exists_walk_length_eq_dist
  have hle := G.dist_le (p.concat huv)
  rw [Walk.length_concat, hplen] at hle
  exact hle

/-- Every connected non-bipartite graph has a shortest simple odd cycle `C_{2m+1}` (`1 ≤ m`). -/
theorem tf_exists_shortest_odd_cycle {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∃ (m : ℕ), 1 ≤ m ∧
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 2 * m + 1) ∧
      ∀ (w : V) (c : G.Walk w w), c.IsCycle → Odd c.length → 2 * m + 1 ≤ c.length := by
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 2 * m + 1 := by
    obtain ⟨r⟩ := hconn.nonempty
    have hbad : ¬ ∀ {u v : V}, G.Adj u v →
        (⟨G.dist r u % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) ≠
        ⟨G.dist r v % 2, Nat.mod_lt _ (by omega)⟩ := by
      intro hvalid
      exact hnb ⟨SimpleGraph.Coloring.mk (fun v => ⟨G.dist r v % 2, Nat.mod_lt _ (by omega)⟩)
        (fun hadj => hvalid hadj)⟩
    push Not at hbad
    obtain ⟨u, v, huv, hpar⟩ := hbad
    have hmod : G.dist r u % 2 = G.dist r v % 2 := congrArg Fin.val hpar
    have hle1 : G.dist r v ≤ G.dist r u + 1 := dist_le_add_one_of_adj (hconn r u) huv
    have hle2 : G.dist r u ≤ G.dist r v + 1 := dist_le_add_one_of_adj (hconn r v) huv.symm
    have hdist : G.dist r u = G.dist r v := by omega
    obtain ⟨w, c, i, hc, hi_lt, hclen⟩ :=
      cycle_of_same_dist_adj (hconn r u) (hconn r v) huv hdist
    exact ⟨G.dist r u - i, by omega, w, c, hc, hclen⟩
  let m := Nat.find hex
  obtain ⟨hm1, hcm⟩ := Nat.find_spec hex
  refine ⟨m, hm1, hcm, ?_⟩
  intro w c hc hodd
  rcases hodd with ⟨k, hk⟩
  have h3 : 3 ≤ c.length := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).2
  have hk1 : 1 ≤ k := by omega
  by_contra hlt
  have hkm : k < m := by omega
  exact Nat.find_min hex hkm ⟨hk1, w, c, hc, hk⟩

/-- On any simple cycle `c`, `i ↦ c.getVert i` is injective on `{0, ..., c.length - 1}`. -/
private theorem cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
    (hc : c.IsCycle) {a b : ℕ} (ha : a < c.length) (hb : b < c.length)
    (hab : c.getVert a = c.getVert b) : a = b := by
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    have := c.length_support; simp [List.length_tail, this]
  have hget : ∀ m (hm : m < c.length), c.support.tail[m]'(by omega) = c.getVert (m + 1) := by
    intro m hm
    have hsup : c.support[m + 1]'(by rw [c.length_support]; omega) = c.getVert (m + 1) :=
      walk_getElem_support c (m + 1) (by rw [c.length_support]; omega)
    rw [List.getElem_tail, hsup]
  have hinj_tail : ∀ i j (hi : i < c.length) (hj : j < c.length),
      c.support.tail[i]'(by omega) = c.support.tail[j]'(by omega) → i = j := by
    intro i j hi hj heq
    exact congrArg Fin.val
      ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq)
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · exact hb0.symm
    · exfalso
      have h1' : c.support.tail[b - 1]'(by omega) = c.getVert b := by
        rw [hget (b - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ b)]
      have h2' : c.support.tail[c.length - 1]'(by omega) = c.getVert c.length := by
        rw [hget (c.length - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ c.length)]
      have heq' : c.support.tail[b - 1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
        rw [h1', h2', c.getVert_length, ← hab, c.getVert_zero]
      have := hinj_tail (b - 1) (c.length - 1) (by omega) (by omega) heq'
      omega
  · by_cases hb0 : b = 0
    · subst hb0
      exfalso
      have h1' : c.support.tail[a - 1]'(by omega) = c.getVert a := by
        rw [hget (a - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have h2' : c.support.tail[c.length - 1]'(by omega) = c.getVert c.length := by
        rw [hget (c.length - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ c.length)]
      have heq' : c.support.tail[a - 1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
        rw [h1', h2', c.getVert_length, hab, c.getVert_zero]
      have := hinj_tail (a - 1) (c.length - 1) (by omega) (by omega) heq'
      omega
    · have h1' : c.support.tail[a - 1]'(by omega) = c.getVert a := by
        rw [hget (a - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have h2' : c.support.tail[b - 1]'(by omega) = c.getVert b := by
        rw [hget (b - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ b)]
      have heq' : c.support.tail[a - 1]'(by omega) = c.support.tail[b - 1]'(by omega) := by
        rw [h1', h2', hab]
      have := hinj_tail (a - 1) (b - 1) (by omega) (by omega) heq'
      omega

/-- Cyclic adjacency along any simple cycle `c` of positive length. -/
private theorem cycle_adj_mod {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
    (hpos : 0 < c.length) (k : ℕ) :
    G.Adj (c.getVert (k % c.length)) (c.getVert ((k + 1) % c.length)) := by
  have hlt : k % c.length < c.length := Nat.mod_lt k hpos
  have hadj := c.adj_getVert_succ hlt
  have haddmod : (k + 1) % c.length = (k % c.length + 1) % c.length := by
    rw [Nat.add_mod, Nat.add_mod (k % c.length), Nat.mod_mod]; simp
  by_cases hlast : k % c.length + 1 = c.length
  · have hmod : (k + 1) % c.length = 0 := by rw [haddmod, hlast, Nat.mod_self]
    rw [hmod, c.getVert_zero]
    rwa [hlast, c.getVert_length] at hadj
  · have hmod : (k + 1) % c.length = k % c.length + 1 := by
      rw [haddmod, Nat.mod_eq_of_lt (by omega)]
    rwa [hmod]

/-- Modular injectivity on a small shift interval `i, j < n`. -/
private theorem mod_shift_inj {s n i j : ℕ} (hi : i < n) (hj : j < n)
    (heq : (s + i) % n = (s + j) % n) : i = j := by
  have hpos : 0 < n := by omega
  have hs : s % n < n := Nat.mod_lt s hpos
  have h1 : (s + i) % n = (s % n + i) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
  have h2 : (s + j) % n = (s % n + j) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
  rw [h1, h2] at heq
  have eval : ∀ a < n, (s % n + a) % n = if s % n + a < n then s % n + a else s % n + a - n := by
    intro a ha
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [eval i hi, eval j hj] at heq
  split_ifs at heq <;> omega

/-- Combine an arc of length `d` (`1 ≤ d < c.length`) along a cycle `c` starting at `s` with a
nodup bridge disjoint from `c` to produce a simple cycle of length `d + bridge.length + 1`. -/
private theorem cycle_of_arc_and_bridge {V : Type*} {G : SimpleGraph V} {w0 : V}
    (c : G.Walk w0 w0) (hc : c.IsCycle)
    (s d : ℕ) (hd1 : 1 ≤ d) (hdlt : d < c.length)
    (bridge : List V) (hnd_b : bridge.Nodup)
    (hdisj : ∀ x ∈ bridge, ∀ j < c.length, x ≠ c.getVert j)
    (hblen : 2 ≤ d + bridge.length)
    (hnil : bridge = [] → G.Adj (c.getVert ((s + d) % c.length)) (c.getVert (s % c.length)))
    (hhead : ∀ hne : bridge ≠ [], G.Adj (c.getVert ((s + d) % c.length)) (bridge.head hne))
    (hchain : ∀ i (hi : i + 1 < bridge.length), G.Adj bridge[i] bridge[i + 1])
    (hlast : ∀ hne : bridge ≠ [], G.Adj (bridge.getLast hne) (c.getVert (s % c.length))) :
    ∃ (w : V) (c' : G.Walk w w), c'.IsCycle ∧ c'.length = d + bridge.length + 1 := by
  let L := c.length
  have hLpos : 0 < L := by omega
  let a : V := c.getVert (s % L)
  let arcTail : List V := (List.range d).map (fun t => c.getVert ((s + (t + 1)) % L))
  let rest : List V := arcTail ++ bridge
  have harcTail_len : arcTail.length = d := by simp [arcTail]
  have hrest_len : rest.length = d + bridge.length := by simp [rest, harcTail_len]
  have hnd : (a :: rest).Nodup := by
    have heq : a :: rest = ((List.range (d + 1)).map (fun t => c.getVert ((s + t) % L))) ++ bridge := by
      simp [a, rest, arcTail, List.range_succ_eq_map, List.map_map, Function.comp_def]
    rw [heq, List.nodup_append]
    refine ⟨?_, hnd_b, ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj hcv
      rw [List.mem_range] at hi hj
      have hmod := cycle_getVert_inj c hc (Nat.mod_lt _ hLpos) (Nat.mod_lt _ hLpos) hcv
      exact mod_shift_inj (by omega) (by omega) hmod
    · intro x hx y hy hxy
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact (hdisj y hy ((s + t) % L) (Nat.mod_lt _ hLpos) hxy.symm).elim
  obtain ⟨w, c', hc', hc'len⟩ := exists_cycle_of_nodup_ring (a := a) (rest := rest)
    (by omega) hnd
    (fun hne => by
      have harc_ne : arcTail ≠ [] := by
        intro h; have := congrArg List.length h; simp [harcTail_len] at this; omega
      have hhd : rest.head hne = arcTail.head harc_ne := List.head_append_of_ne_nil harc_ne
      rw [hhd, List.head_eq_getElem]
      have h0 : arcTail[0]'(by omega) = c.getVert ((s + 1) % L) := by simp [arcTail]
      rw [h0]
      exact cycle_adj_mod c hLpos s)
    (fun i hi => by
      rw [hrest_len] at hi
      by_cases hi1 : i + 1 < d
      · have hl : rest[i]'(by rw [hrest_len]; omega) = c.getVert ((s + (i + 1)) % L) := by
          simp [rest, List.getElem_append_left (by omega : i < arcTail.length), arcTail]
        have hr : rest[i + 1]'(by rw [hrest_len]; omega) = c.getVert ((s + (i + 2)) % L) := by
          simp [rest, List.getElem_append_left (by omega : i + 1 < arcTail.length), arcTail]
        rw [hl, hr]
        simpa [Nat.add_assoc] using cycle_adj_mod c hLpos (s + (i + 1))
      · by_cases hi2 : i + 1 = d
        · have hbne : bridge ≠ [] := by
            intro h; subst h; simp at hi; omega
          have hl : rest[i]'(by rw [hrest_len]; omega) = c.getVert ((s + d) % L) := by
            simp only [rest, List.getElem_append_left (by omega : i < arcTail.length), arcTail,
              List.getElem_map, List.getElem_range]
            rw [hi2]
          have hr : rest[i + 1]'(by rw [hrest_len]; omega) = bridge.head hbne := by
            have hidx : i + 1 - arcTail.length = 0 := by omega
            simp only [rest, List.getElem_append_right (by omega : arcTail.length ≤ i + 1), hidx,
              List.head_eq_getElem]
          rw [hl, hr]
          exact hhead hbne
        · have hge : d ≤ i := by omega
          have hl : rest[i]'(by rw [hrest_len]; omega) = bridge[i - d]'(by omega) := by
            simp only [rest, List.getElem_append_right (by omega : arcTail.length ≤ i), harcTail_len]
          have hr : rest[i + 1]'(by rw [hrest_len]; omega) = bridge[(i - d) + 1]'(by omega) := by
            have hidx : i + 1 - arcTail.length = (i - d) + 1 := by omega
            simp only [rest, List.getElem_append_right (by omega : arcTail.length ≤ i + 1), hidx]
          rw [hl, hr]
          exact hchain (i - d) (by omega))
    (fun hne => by
      by_cases hbnil : bridge = []
      · have harc_ne : arcTail ≠ [] := by
          intro h; have := congrArg List.length h; simp [harcTail_len] at this; omega
        have hgl : rest.getLast hne = c.getVert ((s + d) % L) := by
          rw [List.getLast_eq_getElem]
          simp only [rest, hbnil, List.append_nil, harcTail_len, arcTail, List.getElem_map,
            List.getElem_range]
          have : d - 1 + 1 = d := by omega
          rw [this]
        rw [hgl]
        exact hnil hbnil
      · have hgl : rest.getLast hne = bridge.getLast hbnil := List.getLast_append_of_ne_nil _ hbnil
        rw [hgl]
        exact hlast hbnil)
  exact ⟨w, c', hc', by omega⟩

/-- Sum of induced degrees over any finite vertex subset `S` is even (handshaking lemma on `G[S]`). -/
private theorem even_sum_induced_deg {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Even (∑ x ∈ S, (G.neighborFinset x ∩ S).card) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_eq : (G.neighborFinset a ∩ insert a s).card = (G.neighborFinset a ∩ s).card := by
      congr 1; ext x
      simp only [mem_inter, mem_neighborFinset, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun hx => (hx ▸ h1).ne rfl)⟩,
             fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
    have hs_eq : ∑ x ∈ s, (G.neighborFinset x ∩ insert a s).card =
        (∑ x ∈ s, (G.neighborFinset x ∩ s).card) + (G.neighborFinset a ∩ s).card := by
      have hterm : ∀ x ∈ s, (G.neighborFinset x ∩ insert a s).card =
          (G.neighborFinset x ∩ s).card + if G.Adj a x then 1 else 0 := by
        intro x _
        by_cases hax : G.Adj a x
        · have heq : G.neighborFinset x ∩ insert a s = insert a (G.neighborFinset x ∩ s) := by
            ext y; simp only [mem_inter, mem_neighborFinset, mem_insert]
            constructor
            · rintro ⟨hxy, rfl | hys⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxy, hys⟩
            · rintro (rfl | ⟨hxy, hys⟩)
              · exact ⟨hax.symm, Or.inl rfl⟩
              · exact ⟨hxy, Or.inr hys⟩
          have ha_not : a ∉ G.neighborFinset x ∩ s := fun h => ha (mem_inter.mp h).2
          rw [heq, Finset.card_insert_of_notMem ha_not, if_pos hax]
        · have heq : G.neighborFinset x ∩ insert a s = G.neighborFinset x ∩ s := by
            ext y; simp only [mem_inter, mem_neighborFinset, mem_insert]
            exact ⟨fun ⟨hxy, hy⟩ => ⟨hxy, hy.resolve_left (fun h => hax (h ▸ hxy.symm))⟩,
                   fun ⟨hxy, hy⟩ => ⟨hxy, Or.inr hy⟩⟩
          rw [heq, if_neg hax, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.card_filter]
      congr 1; ext x
      simp only [mem_filter, mem_inter, mem_neighborFinset, and_comm]
    rw [ha_eq, hs_eq]
    rcases ih with ⟨k, hk⟩
    exact ⟨k + (G.neighborFinset a ∩ s).card, by omega⟩

/-- Shared core for both `5 * m + 3` and (when `C_6`-free) `8 * m + 4` lower bounds. -/
private theorem tf_shortest_odd_cycle_core {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {m : ℕ} (hm : 4 ≤ m)
    {w0 : V} (c0 : G.Walk w0 w0) (hc0 : c0.IsCycle) (hc0len : c0.length = 2 * m + 1)
    (hshort : ∀ (w : V) (c : G.Walk w w), c.IsCycle → Odd c.length → 2 * m + 1 ≤ c.length) :
    5 * m + 3 ≤ Fintype.card V ∧
    ((∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 6) → 8 * m + 4 ≤ Fintype.card V) := by
  let L := 2 * m + 1
  have hL9 : 9 ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hclenL : c0.length = L := hc0len
  let v : ℕ → V := fun i => c0.getVert (i % L)
  have hv_inj : ∀ i j, i < L → j < L → v i = v j → i = j := by
    intro i j hi hj heq
    dsimp only [v] at heq
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
    exact cycle_getVert_inj c0 hc0 (by omega) (by omega) heq
  let C : Finset V := (Finset.range L).image v
  have hC_card : C.card = L := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range L
    · intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hv_inj i j hi hj heq
  have hv_mem_C : ∀ i, v i ∈ C := fun i =>
    Finset.mem_image.mpr ⟨i % L, Finset.mem_range.mpr (Nat.mod_lt _ hLpos),
      by dsimp only [v]; rw [Nat.mod_mod]⟩
  have hnotC_disj : ∀ x, x ∉ C → ∀ j < c0.length, x ≠ c0.getVert j := by
    intro x hx j hj hxj
    apply hx
    rw [hxj]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega),
      by dsimp only [v]; rw [Nat.mod_eq_of_lt (by omega)]⟩
  have harc_pair : ∀ i j, i < L → j < L → i ≠ j →
      ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ d1 + d2 = L ∧
        (i + d1) % L = j ∧ (j + d2) % L = i := by
    intro i j hi hj hij
    by_cases hlt : i < j
    · refine ⟨j - i, L - (j - i), by omega, by omega, by omega, ?_, ?_⟩
      · rw [Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt hj]
      · have : j + (L - (j - i)) = i + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · refine ⟨L - (i - j), i - j, by omega, by omega, by omega, ?_, ?_⟩
      · have : i + (L - (i - j)) = j + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · rw [Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt hi]
  -- Step 1: `C` is chordless.
  have hchordless : ∀ i j, i < L → j < L → G.Adj (v i) (v j) →
      (j + L - i) % L = 1 ∨ (i + L - j) % L = 1 := by
    intro i j hi hj hij
    by_contra hnot
    push Not at hnot
    have hne : i ≠ j := fun h => hij.ne (by rw [h])
    let d1 : ℕ := (j + L - i) % L
    let d2 : ℕ := (i + L - j) % L
    have hd12 : d1 + d2 = L ∧ 2 ≤ d1 ∧ 2 ≤ d2 := by
      dsimp only [d1, d2]
      by_cases hlt : i < j
      · have h1 : (j + L - i) % L = j - i := by
          have : j + L - i = (j - i) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i + L - j) % L = L - (j - i) := by
          have : i + L - j = L - (j - i) := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hnot ⊢; omega
      · have h1 : (j + L - i) % L = L - (i - j) := by
          have : j + L - i = L - (i - j) := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i + L - j) % L = i - j := by
          have : i + L - j = (i - j) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hnot ⊢; omega
    have heven_arc : ∃ (s e : ℕ), Even e ∧ 2 ≤ e ∧ e ≤ L - 2 ∧
        G.Adj (c0.getVert ((s + e) % c0.length)) (c0.getVert (s % c0.length)) := by
      by_cases hd1e : d1 % 2 = 0
      · refine ⟨i, d1, ⟨d1 / 2, by omega⟩, hd12.2.1, by omega, ?_⟩
        have hmod1 : (i + d1) % c0.length = j := by
          rw [hclenL]; dsimp only [d1]
          by_cases hlt : i < j
          · have h1 : (j + L - i) % L = j - i := by
              have : j + L - i = (j - i) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt hj]
          · have h1 : (j + L - i) % L = L - (i - j) := by
              have : j + L - i = L - (i - j) := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : i + (L - (i - j)) = j + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        have hmod2 : i % c0.length = i := by rw [hclenL]; exact Nat.mod_eq_of_lt hi
        rw [hmod1, hmod2]
        simpa [v, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij.symm
      · refine ⟨j, d2, ⟨d2 / 2, by omega⟩, hd12.2.2, by omega, ?_⟩
        have hmod1 : (j + d2) % c0.length = i := by
          rw [hclenL]; dsimp only [d2]
          by_cases hlt : j < i
          · have h1 : (i + L - j) % L = i - j := by
              have : i + L - j = (i - j) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt hi]
          · have h1 : (i + L - j) % L = L - (j - i) := by
              have : i + L - j = L - (j - i) := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : j + (L - (j - i)) = i + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have hmod2 : j % c0.length = j := by rw [hclenL]; exact Nat.mod_eq_of_lt hj
        rw [hmod1, hmod2]
        simpa [v, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij
    obtain ⟨s, e, ⟨k, hk⟩, he2, hele, hadj_e⟩ := heven_arc
    obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c0 hc0 s e (by omega) (by omega)
      [] List.nodup_nil (by simp) (by simp; omega)
      (fun _ => hadj_e) (fun hne => (hne rfl).elim) (fun _ hi => by simp at hi)
      (fun hne => (hne rfl).elim)
    have hge := hshort w c' hc' ⟨k, by simp at hc'len; omega⟩
    simp at hc'len; omega
  -- Step 2: Every `v i ∈ C` has at least one neighbor outside `C`; pick a representative `u i`.
  have hex_u : ∀ i, ∃ x, x ∉ C ∧ G.Adj (v i) x := by
    intro i
    let prev : V := v ((i % L + (L - 1)) % L)
    let next : V := v ((i % L + 1) % L)
    have hsub : G.neighborFinset (v i) ∩ C ⊆ {prev, next} := by
      intro y hy
      have hvy : G.Adj (v i) y := (mem_neighborFinset G _ _).mp (mem_inter.mp hy).1
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hy).2
      rw [Finset.mem_range] at hj
      have hiL : i % L < L := Nat.mod_lt i hLpos
      have hvy' : G.Adj (v (i % L)) (v j) := by
        simpa only [v, Nat.mod_mod] using hvy
      have hne : i % L ≠ j := fun h => hvy'.ne (by rw [h])
      rcases hchordless (i % L) j hiL hj hvy' with h1 | h2
      · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
        have hj_eq : j = (i % L + 1) % L := by
          by_cases hlt : i % L < j
          · have hsub1 : (j + L - i % L) % L = j - i % L := by
              have : j + L - i % L = (j - i % L) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub1] at h1
            have : i % L + 1 = j := by omega
            rw [this, Nat.mod_eq_of_lt hj]
          · have hsub1 : (j + L - i % L) % L = L - (i % L - j) := by
              have : j + L - i % L = L - (i % L - j) := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hsub1] at h1
            have : j = 0 ∧ i % L = L - 1 := by omega
            rw [this.1, this.2]
            have : L - 1 + 1 = L := by omega
            rw [this, Nat.mod_self]
        rw [hj_eq]
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        have hj_eq : j = (i % L + (L - 1)) % L := by
          by_cases hlt : j < i % L
          · have hsub1 : (i % L + L - j) % L = i % L - j := by
              have : i % L + L - j = (i % L - j) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub1] at h2
            have : i % L + (L - 1) = j + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have hsub1 : (i % L + L - j) % L = L - (j - i % L) := by
              have : i % L + L - j = L - (j - i % L) := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hsub1] at h2
            have : i % L = 0 ∧ j = L - 1 := by omega
            rw [this.1, this.2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hj_eq]
    have hle2 : (G.neighborFinset (v i) ∩ C).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hdeg := hmin (v i)
    have hsdiff : 1 ≤ (G.neighborFinset (v i) \ C).card := by
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset (v i)) C
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset (v i) \ C).card)
    exact ⟨x, (Finset.mem_sdiff.mp hx).2, (mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hx).1⟩
  let u : ℕ → V := fun i => Classical.choose (hex_u (i % L))
  have hu_notC : ∀ i, u i ∉ C := fun i => (Classical.choose_spec (hex_u (i % L))).1
  have hu_adj : ∀ i, G.Adj (v i) (u i) := fun i => by
    have h : G.Adj (v (i % L)) (u i) := (Classical.choose_spec (hex_u (i % L))).2
    have hveq : v (i % L) = v i := by dsimp only [v]; rw [Nat.mod_mod]
    rwa [hveq] at h
  -- Step 3: Any vertex `x ∉ C` has at most one neighbor in `C` (by `hno4` and `hshort`).
  have hnotC_uniq_C_nbr : ∀ x, x ∉ C → ∀ i j, i < L → j < L →
      G.Adj (v i) x → G.Adj (v j) x → i = j := by
    intro x hxC i j hi hj hix hjx
    by_contra hij
    obtain ⟨d1, d2, hd1, hd2, hsum, h1, h2⟩ := harc_pair i j hi hj hij
    have hmk : ∀ (s d : ℕ), 1 ≤ d → d < L →
        G.Adj (v s) x → G.Adj (v ((s + d) % L)) x →
        ∃ (w : V) (c' : G.Walk w w), c'.IsCycle ∧ c'.length = d + 2 := by
      intro s d hd1' hdlt hs1 hs2
      obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c0 hc0 s d hd1' (by omega)
        [x] (List.nodup_singleton _)
        (fun y hy => by rw [List.mem_singleton.mp hy]; exact hnotC_disj x hxC)
        (by simp; omega)
        (fun h => by simp at h)
        (fun _ => by simpa [v, hclenL] using hs2)
        (fun _ hi' => by simp at hi')
        (fun _ => by simpa [v, hclenL] using hs1.symm)
      exact ⟨w, c', hc', by simpa using hc'len⟩
    obtain ⟨w1, c1, hc1, hc1len⟩ := hmk i d1 hd1 (by omega) hix (by rwa [h1])
    obtain ⟨w2, c2, hc2, hc2len⟩ := hmk j d2 hd2 (by omega) hjx (by rwa [h2])
    have h4_1 := hno4 w1 c1 hc1
    have h4_2 := hno4 w2 c2 hc2
    by_cases hp1 : d1 % 2 = 1
    · have hge := hshort w1 c1 hc1 ⟨(d1 + 1) / 2, by omega⟩
      omega
    · have hge := hshort w2 c2 hc2 ⟨(d2 + 1) / 2, by omega⟩
      omega
  have hu_inj : ∀ i j, i < L → j < L → u i = u j → i = j := by
    intro i j hi hj heq
    exact hnotC_uniq_C_nbr (u i) (hu_notC i) i j hi hj (hu_adj i) (heq ▸ hu_adj j)
  let N1 : Finset V := (Finset.range L).image u
  have hN1_card : N1.card = L := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range L
    · intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hu_inj i j hi hj heq
  have hdisj_CN1 : Disjoint C N1 := by
    rw [Finset.disjoint_left]
    intro x hxC hxN1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxN1
    exact hu_notC i hxC
  have hu_C_nbr : ∀ i, G.neighborFinset (u i) ∩ C = {v i} := by
    intro i
    ext x
    simp only [mem_inter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨hux, hxC⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxC
      rw [Finset.mem_range] at hj
      have hiL := Nat.mod_lt i hLpos
      have hui_adj : G.Adj (v (i % L)) (u i) := by
        simpa only [v, Nat.mod_mod] using hu_adj i
      have hjeq := hnotC_uniq_C_nbr (u i) (hu_notC i) (i % L) j hiL hj hui_adj hux.symm
      dsimp only [v]; rw [← hjeq, Nat.mod_mod]
    · rintro rfl
      exact ⟨(hu_adj i).symm, hv_mem_C i⟩
  -- Step 4: Any edge inside `N1` forces cyclic distance 3 and creates a `C_6`.
  have hN1_edge : ∀ i j, i < L → j < L → G.Adj (u i) (u j) →
      ((i + 3) % L = j ∨ (j + 3) % L = i) ∧
      ∃ (w : V) (c' : G.Walk w w), c'.IsCycle ∧ c'.length = 6 := by
    intro i j hi hj hij
    have hne : i ≠ j := fun h => hij.ne (by rw [h])
    obtain ⟨d1, d2, hd1, hd2, hsum, h1, h2⟩ := harc_pair i j hi hj hne
    have hmk3 : ∀ (a b d : ℕ), a < L → b < L → a ≠ b → 1 ≤ d → d < L → (a + d) % L = b →
        G.Adj (u a) (u b) →
        ∃ (w : V) (c' : G.Walk w w), c'.IsCycle ∧ c'.length = d + 3 := by
      intro a b d ha hb hab hd1' hdlt hmod hab_adj
      have hub_ne : u b ≠ u a := fun h => hab (hu_inj b a hb ha h).symm
      obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c0 hc0 a d hd1' (by omega)
        [u b, u a] (by simp [hub_ne])
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact hnotC_disj _ (hu_notC _))
        (by simp)
        (fun h => by simp at h)
        (fun _ => by
          have hv_eq : c0.getVert ((a + d) % c0.length) = v b := by
            dsimp only [v]; rw [hclenL, hmod, Nat.mod_eq_of_lt hb]
          rw [hv_eq]; exact hu_adj b)
        (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact hab_adj.symm)
        (fun _ => by
          have hv_eq : c0.getVert (a % c0.length) = v a := by dsimp only [v]; rw [hclenL]
          rw [hv_eq]; exact (hu_adj a).symm)
      exact ⟨w, c', hc', by simpa using hc'len⟩
    obtain ⟨w1, c1, hc1, hc1len⟩ := hmk3 i j d1 hi hj hne hd1 (by omega) h1 hij
    obtain ⟨w2, c2, hc2, hc2len⟩ := hmk3 j i d2 hj hi hne.symm hd2 (by omega) h2 hij.symm
    have h4_1 := hno4 w1 c1 hc1
    have h4_2 := hno4 w2 c2 hc2
    by_cases hp1 : d1 % 2 = 0
    · have hge := hshort w1 c1 hc1 ⟨(d1 + 2) / 2, by omega⟩
      have hd2_eq3 : d2 = 3 := by omega
      exact ⟨Or.inr (hd2_eq3 ▸ h2), w2, c2, hc2, by omega⟩
    · have hge := hshort w2 c2 hc2 ⟨(d2 + 2) / 2, by omega⟩
      have hd1_eq3 : d1 = 3 := by omega
      exact ⟨Or.inl (hd1_eq3 ▸ h1), w1, c1, hc1, by omega⟩
  -- Step 5: Every vertex in `N1` has at most one neighbor in `N1`.
  have hN1_deg_le1 : ∀ x ∈ N1, (G.neighborFinset x ∩ N1).card ≤ 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    rw [Finset.card_le_one]
    intro y hy z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hy).2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hz).2
    rw [Finset.mem_range] at hj hk
    have hij : G.Adj (u i) (u j) := (mem_neighborFinset G _ _).mp (mem_inter.mp hy).1
    have hik : G.Adj (u i) (u k) := (mem_neighborFinset G _ _).mp (mem_inter.mp hz).1
    rcases (hN1_edge i j hi hj hij).1 with hj_plus | hj_minus <;>
    rcases (hN1_edge i k hi hk hik).1 with hk_plus | hk_minus
    · rw [← hj_plus, ← hk_plus]
    · exfalso
      have hkj_dist : (j + (L - 6)) % L = k := by
        rw [← hj_plus]
        have h1 : ((i + 3) % L + (L - 6)) % L = (k + 3 + 3 + (L - 6)) % L := by
          rw [Nat.mod_add_mod, ← hk_minus, Nat.add_assoc, Nat.mod_add_mod]
          congr 1; omega
        have h2 : k + 3 + 3 + (L - 6) = k + L := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hne_ki : k ≠ i := fun h => hik.ne (by rw [h])
      have hne_ij : i ≠ j := fun h => hij.ne (by rw [h])
      have hne_kj : k ≠ j := by
        intro h
        have hmod : (k + 6) % L = k := by
          rw [← h] at hj_plus
          have h1 : (k + 6) % L = ((k + 3) % L + 3) % L := by rw [Nat.mod_add_mod]
          rw [h1, hk_minus, hj_plus]
        have hlt := mod_shift_inj (s := k) (n := L) (i := 6) (j := 0) (by omega) (by omega)
          (by simpa [Nat.mod_eq_of_lt hk] using hmod)
        omega
      have hnd3 : ([u k, u i, u j] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hne_ki (hu_inj k i hk hi h), fun h => hne_kj (hu_inj k j hk hj h)⟩,
          fun h => hne_ij (hu_inj i j hi hj h)⟩
      obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c0 hc0 j (L - 6) (by omega) (by omega)
        [u k, u i, u j] hnd3
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hnotC_disj _ (hu_notC _))
        (by simp)
        (fun h => by simp at h)
        (fun _ => by
          have hv_eq : c0.getVert ((j + (L - 6)) % c0.length) = v k := by
            dsimp only [v]; rw [hclenL, hkj_dist, Nat.mod_eq_of_lt hk]
          rw [hv_eq]; exact hu_adj k)
        (fun idx hidx => by
          simp only [List.length_cons, List.length_nil] at hidx
          match idx with
          | 0 => exact hik.symm
          | 1 => exact hij)
        (fun _ => by
          have hv_eq : c0.getVert (j % c0.length) = v j := by dsimp only [v]; rw [hclenL]
          rw [hv_eq]; exact (hu_adj j).symm)
      have hge := hshort w c' hc' ⟨m - 1, by simp at hc'len; omega⟩
      simp at hc'len; omega
    · exfalso
      have hjk_dist : (k + (L - 6)) % L = j := by
        rw [← hk_plus]
        have h1 : ((i + 3) % L + (L - 6)) % L = (j + 3 + 3 + (L - 6)) % L := by
          rw [Nat.mod_add_mod, ← hj_minus, Nat.add_assoc, Nat.mod_add_mod]
          congr 1; omega
        have h2 : j + 3 + 3 + (L - 6) = j + L := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have hne_ji : j ≠ i := fun h => hij.ne (by rw [h])
      have hne_ik : i ≠ k := fun h => hik.ne (by rw [h])
      have hne_jk : j ≠ k := by
        intro h
        have hmod : (j + 6) % L = j := by
          rw [← h] at hk_plus
          have h1 : (j + 6) % L = ((j + 3) % L + 3) % L := by rw [Nat.mod_add_mod]
          rw [h1, hj_minus, hk_plus]
        have hlt := mod_shift_inj (s := j) (n := L) (i := 6) (j := 0) (by omega) (by omega)
          (by simpa [Nat.mod_eq_of_lt hj] using hmod)
        omega
      have hnd3 : ([u j, u i, u k] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hne_ji (hu_inj j i hj hi h), fun h => hne_jk (hu_inj j k hj hk h)⟩,
          fun h => hne_ik (hu_inj i k hi hk h)⟩
      obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c0 hc0 k (L - 6) (by omega) (by omega)
        [u j, u i, u k] hnd3
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hnotC_disj _ (hu_notC _))
        (by simp)
        (fun h => by simp at h)
        (fun _ => by
          have hv_eq : c0.getVert ((k + (L - 6)) % c0.length) = v j := by
            dsimp only [v]; rw [hclenL, hjk_dist, Nat.mod_eq_of_lt hj]
          rw [hv_eq]; exact hu_adj j)
        (fun idx hidx => by
          simp only [List.length_cons, List.length_nil] at hidx
          match idx with
          | 0 => exact hij.symm
          | 1 => exact hik)
        (fun _ => by
          have hv_eq : c0.getVert (k % c0.length) = v k := by dsimp only [v]; rw [hclenL]
          rw [hv_eq]; exact (hu_adj k).symm)
      have hge := hshort w c' hc' ⟨m - 1, by simp at hc'len; omega⟩
      simp at hc'len; omega
    · have hjk : j = k :=
        mod_shift_inj (s := 3) (n := L) (i := j) (j := k) hj hk
          (by rw [Nat.add_comm 3 j, Nat.add_comm 3 k, hj_minus, hk_minus])
      rw [hjk]
  -- Step 6: `L2 := Finset.univ \ (C ∪ N1)`. Any two `N1`-neighbors of `w ∈ L2` are at cyclic
  -- distance 2 and create a `C_6`; hence every `w ∈ L2` has at most 2 neighbors in `N1`.
  let L2 : Finset V := Finset.univ \ (C ∪ N1)
  have hL2_pair : ∀ w ∈ L2, ∀ i j, i < L → j < L → i ≠ j →
      G.Adj w (u i) → G.Adj w (u j) →
      ((i + 2) % L = j ∨ (j + 2) % L = i) ∧
      ∃ (w1 : V) (c' : G.Walk w1 w1), c'.IsCycle ∧ c'.length = 6 := by
    intro w hw i j hi hj hij hwi hwj
    have hwC : w ∉ C := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
    have hwN1 : w ∉ N1 := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
    obtain ⟨d1, d2, hd1, hd2, hsum, h1, h2⟩ := harc_pair i j hi hj hij
    have hmk4 : ∀ (a b d : ℕ), a < L → b < L → a ≠ b → 1 ≤ d → d < L → (a + d) % L = b →
        G.Adj w (u a) → G.Adj w (u b) →
        ∃ (w1 : V) (c' : G.Walk w1 w1), c'.IsCycle ∧ c'.length = d + 4 := by
      intro a b d ha hb hab hd1' hdlt hmod hwa hwb
      have hub_ne_w : u b ≠ w := fun h =>
        hwN1 (h ▸ Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩)
      have hua_ne_w : u a ≠ w := fun h =>
        hwN1 (h ▸ Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩)
      have hub_ne_a : u b ≠ u a := fun h => hab (hu_inj b a hb ha h).symm
      have hnd3 : ([u b, w, u a] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hub_ne_w, hub_ne_a⟩, Ne.symm hua_ne_w⟩
      obtain ⟨w1, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c0 hc0 a d hd1' (by omega)
        [u b, w, u a] hnd3
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hnotC_disj _ (hu_notC _)
          · exact hnotC_disj _ hwC
          · exact hnotC_disj _ (hu_notC _))
        (by simp)
        (fun h => by simp at h)
        (fun _ => by
          have hv_eq : c0.getVert ((a + d) % c0.length) = v b := by
            dsimp only [v]; rw [hclenL, hmod, Nat.mod_eq_of_lt hb]
          rw [hv_eq]; exact hu_adj b)
        (fun idx hidx => by
          simp only [List.length_cons, List.length_nil] at hidx
          match idx with
          | 0 => exact hwb.symm
          | 1 => exact hwa)
        (fun _ => by
          have hv_eq : c0.getVert (a % c0.length) = v a := by dsimp only [v]; rw [hclenL]
          rw [hv_eq]; exact (hu_adj a).symm)
      exact ⟨w1, c', hc', by simpa using hc'len⟩
    obtain ⟨w1, c1, hc1, hc1len⟩ := hmk4 i j d1 hi hj hij hd1 (by omega) h1 hwi hwj
    obtain ⟨w2, c2, hc2, hc2len⟩ := hmk4 j i d2 hj hi hij.symm hd2 (by omega) h2 hwj hwi
    have h8_1 := hno8 w1 c1 hc1
    have h8_2 := hno8 w2 c2 hc2
    by_cases hp1 : d1 % 2 = 1
    · have hge := hshort w1 c1 hc1 ⟨(d1 + 3) / 2, by omega⟩
      have hd2_eq2 : d2 = 2 := by omega
      exact ⟨Or.inr (hd2_eq2 ▸ h2), w2, c2, hc2, by omega⟩
    · have hge := hshort w2 c2 hc2 ⟨(d2 + 3) / 2, by omega⟩
      have hd1_eq2 : d1 = 2 := by omega
      exact ⟨Or.inl (hd1_eq2 ▸ h1), w1, c1, hc1, by omega⟩
  have hL2_deg_le2 : ∀ w ∈ L2, (G.neighborFinset w ∩ N1).card ≤ 2 := by
    intro w hw
    by_contra hgt2
    have hge3 : 3 ≤ (G.neighborFinset w ∩ N1).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w ∩ N1).card)
    have hrem2' : 2 ≤ ((G.neighborFinset w ∩ N1).erase x).card := by
      rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp
      (by omega : 1 < ((G.neighborFinset w ∩ N1).erase x).card)
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    have hxz : x ≠ z := (Finset.mem_erase.mp hz).1.symm
    have hy_in := (Finset.mem_erase.mp hy).2
    have hz_in := (Finset.mem_erase.mp hz).2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hx).2
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hy_in).2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hz_in).2
    rw [Finset.mem_range] at hi hj hk
    have hwi : G.Adj w (u i) := (mem_neighborFinset G _ _).mp (mem_inter.mp hx).1
    have hwj : G.Adj w (u j) := (mem_neighborFinset G _ _).mp (mem_inter.mp hy_in).1
    have hwk : G.Adj w (u k) := (mem_neighborFinset G _ _).mp (mem_inter.mp hz_in).1
    have hij : i ≠ j := fun h => hxy (by rw [h])
    have hik : i ≠ k := fun h => hxz (by rw [h])
    have hjk : j ≠ k := fun h => hyz (by rw [h])
    have hno_dist4 : ∀ a b, a < L → b < L → (a + 2) % L = b → ∀ c1, c1 < L → (c1 + 2) % L = a →
        (b + 2) % L ≠ c1 ∧ (c1 + 2) % L ≠ b := by
      intro a b ha hb hab c1 hc1 hc1a
      constructor
      · intro hbc
        have h6 : (c1 + 6) % L = c1 := by
          have h1 : (c1 + 6) % L = (((c1 + 2) % L + 2) % L + 2) % L := by
            rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
          rw [h1, hc1a, hab, hbc]
        have := mod_shift_inj (s := c1) (n := L) (i := 6) (j := 0) (by omega) (by omega)
          (by simpa [Nat.mod_eq_of_lt hc1] using h6)
        omega
      · intro hcb
        rw [hc1a] at hcb
        have h2 : (a + 2) % L = a := by rw [hab, hcb]
        have := mod_shift_inj (s := a) (n := L) (i := 2) (j := 0) (by omega) (by omega)
          (by simpa [Nat.mod_eq_of_lt ha] using h2)
        omega
    rcases (hL2_pair w hw i j hi hj hij hwi hwj).1 with hij2 | hji2 <;>
    rcases (hL2_pair w hw i k hi hk hik hwi hwk).1 with hik2 | hki2
    · exact hjk (hij2.symm.trans hik2)
    · rcases (hL2_pair w hw j k hj hk hjk hwj hwk).1 with hjk2 | hkj2
      · exact (hno_dist4 i j hi hj hij2 k hk hki2).1 hjk2
      · exact (hno_dist4 i j hi hj hij2 k hk hki2).2 hkj2
    · rcases (hL2_pair w hw j k hj hk hjk hwj hwk).1 with hjk2 | hkj2
      · exact (hno_dist4 i k hi hk hik2 j hj hji2).2 hjk2
      · exact (hno_dist4 i k hi hk hik2 j hj hji2).1 hkj2
    · have := mod_shift_inj (s := 2) (n := L) (i := j) (j := k) hj hk
        (by rw [Nat.add_comm 2 j, Nat.add_comm 2 k, hji2, hki2])
      exact hjk this
  -- Step 7: Double count edges between `N1` and `L2`.
  have hsum_N1_L2_ge : 2 * L ≤ ∑ x ∈ N1, (G.neighborFinset x ∩ L2).card +
      ∑ x ∈ N1, (G.neighborFinset x ∩ N1).card := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ x ∈ N1, 2 ≤ (G.neighborFinset x ∩ L2).card + (G.neighborFinset x ∩ N1).card := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hsplit : G.neighborFinset (u i) =
          (G.neighborFinset (u i) ∩ C) ∪ (G.neighborFinset (u i) ∩ N1) ∪
          (G.neighborFinset (u i) ∩ L2) := by
        ext y
        simp only [L2, mem_union, mem_inter, mem_sdiff, mem_univ, true_and, mem_neighborFinset]
        constructor
        · intro h
          by_cases hyC : y ∈ C
          · exact Or.inl (Or.inl ⟨h, hyC⟩)
          · by_cases hyN1 : y ∈ N1
            · exact Or.inl (Or.inr ⟨h, hyN1⟩)
            · exact Or.inr ⟨h, by simp [hyC, hyN1]⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd1 : Disjoint (G.neighborFinset (u i) ∩ C) (G.neighborFinset (u i) ∩ N1) :=
        Finset.disjoint_left.mpr (fun y h1 h2 =>
          Finset.disjoint_left.mp hdisj_CN1 (mem_inter.mp h1).2 (mem_inter.mp h2).2)
      have hd2 : Disjoint ((G.neighborFinset (u i) ∩ C) ∪ (G.neighborFinset (u i) ∩ N1))
          (G.neighborFinset (u i) ∩ L2) := by
        rw [Finset.disjoint_left]
        intro y h1 h2
        have hy_not := (Finset.mem_sdiff.mp (mem_inter.mp h2).2).2
        simp only [mem_union] at h1 hy_not
        rcases h1 with h1C | h1N1
        · exact hy_not (Or.inl (mem_inter.mp h1C).2)
        · exact hy_not (Or.inr (mem_inter.mp h1N1).2)
      have hcard := congrArg Finset.card hsplit
      have hdeg := hmin (u i)
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        hu_C_nbr i, Finset.card_singleton] at hcard
      omega
    have hle : ∑ _x ∈ N1, 2 ≤
        ∑ x ∈ N1, ((G.neighborFinset x ∩ L2).card + (G.neighborFinset x ∩ N1).card) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, smul_eq_mul, hN1_card, mul_comm] at hle
    exact hle
  have hdc : ∑ x ∈ N1, (G.neighborFinset x ∩ L2).card =
      ∑ w ∈ L2, (G.neighborFinset w ∩ N1).card := by
    trans ∑ x ∈ N1, ∑ w ∈ L2, if G.Adj x w then 1 else 0
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext w
      simp only [mem_inter, mem_neighborFinset, mem_filter, and_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext x
      simp only [mem_inter, mem_neighborFinset, mem_filter, SimpleGraph.adj_comm, and_comm]
  have htotal : C.card + N1.card + L2.card = Fintype.card V := by
    have h1 : (C ∪ N1).card = C.card + N1.card := Finset.card_union_of_disjoint hdisj_CN1
    have h2 : L2.card = Fintype.card V - (C ∪ N1).card := by
      dsimp only [L2]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h3 : (C ∪ N1).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  constructor
  · have hsum_N1_le : ∑ x ∈ N1, (G.neighborFinset x ∩ N1).card ≤ 2 * m := by
      have hleL : ∑ x ∈ N1, (G.neighborFinset x ∩ N1).card ≤ L := by
        have h1 : ∑ x ∈ N1, (G.neighborFinset x ∩ N1).card ≤ ∑ _x ∈ N1, 1 :=
          Finset.sum_le_sum hN1_deg_le1
        simpa [hN1_card] using h1
      rcases even_sum_induced_deg G N1 with ⟨k, hk⟩
      omega
    have hrhs_le : ∑ w ∈ L2, (G.neighborFinset w ∩ N1).card ≤ 2 * L2.card := by
      have h1 : ∑ w ∈ L2, (G.neighborFinset w ∩ N1).card ≤ ∑ _w ∈ L2, 2 :=
        Finset.sum_le_sum hL2_deg_le2
      simpa [mul_comm] using h1
    omega
  · intro hno6
    have hN1_deg_0 : ∀ x ∈ N1, (G.neighborFinset x ∩ N1).card = 0 := by
      intro x hx
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hy).2
      rw [Finset.mem_range] at hi hj
      have hij : G.Adj (u i) (u j) := (mem_neighborFinset G _ _).mp (mem_inter.mp hy).1
      obtain ⟨w, c', hc', hc'len⟩ := (hN1_edge i j hi hj hij).2
      exact hno6 w c' hc' hc'len
    have hL2_deg_le1 : ∀ w ∈ L2, (G.neighborFinset w ∩ N1).card ≤ 1 := by
      intro w hw
      rw [Finset.card_le_one]
      intro y hy z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hy).2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hz).2
      rw [Finset.mem_range] at hi hj
      by_cases hij : i = j
      · rw [hij]
      · exfalso
        have hwi : G.Adj w (u i) := (mem_neighborFinset G _ _).mp (mem_inter.mp hy).1
        have hwj : G.Adj w (u j) := (mem_neighborFinset G _ _).mp (mem_inter.mp hz).1
        obtain ⟨w1, c', hc', hc'len⟩ := (hL2_pair w hw i j hi hj hij hwi hwj).2
        exact hno6 w1 c' hc' hc'len
    have hsum0 : ∑ x ∈ N1, (G.neighborFinset x ∩ N1).card = 0 :=
      Finset.sum_eq_zero hN1_deg_0
    have hrhs_le1 : ∑ w ∈ L2, (G.neighborFinset w ∩ N1).card ≤ L2.card := by
      have h1 : ∑ w ∈ L2, (G.neighborFinset w ∩ N1).card ≤ ∑ _w ∈ L2, 1 :=
        Finset.sum_le_sum hL2_deg_le1
      simpa using h1
    omega

/-- Purely analytic lower bound for shortest odd cycles in `C_4, C_8`-free graphs of minimum
degree at least 3: a shortest odd cycle `C_{2m+1}` with `4 ≤ m` forces `5 * m + 3 ≤ |V|`. -/
theorem tf_shortest_odd_ge_5m_plus_3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {m : ℕ} (hm : 4 ≤ m)
    {w0 : V} (c0 : G.Walk w0 w0) (hc0 : c0.IsCycle) (hc0len : c0.length = 2 * m + 1)
    (hshort : ∀ (w : V) (c : G.Walk w w), c.IsCycle → Odd c.length → 2 * m + 1 ≤ c.length) :
    5 * m + 3 ≤ Fintype.card V :=
  (tf_shortest_odd_cycle_core hmin hno4 hno8 hm c0 hc0 hc0len hshort).1

/-- Strengthening for `C_4, C_6, C_8`-free graphs of minimum degree at least 3: a shortest odd
cycle `C_{2m+1}` with `4 ≤ m` forces `8 * m + 4 ≤ |V|`. -/
theorem tf_shortest_odd_g7_ge_8m_plus_4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno6 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 6)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {m : ℕ} (hm : 4 ≤ m)
    {w0 : V} (c0 : G.Walk w0 w0) (hc0 : c0.IsCycle) (hc0len : c0.length = 2 * m + 1)
    (hshort : ∀ (w : V) (c : G.Walk w w), c.IsCycle → Odd c.length → 2 * m + 1 ≤ c.length) :
    8 * m + 4 ≤ Fintype.card V :=
  (tf_shortest_odd_cycle_core hmin hno4 hno8 hm c0 hc0 hc0len hshort).2 hno6

end TFOddCycleBounds

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1

def H1 : Prop :=
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, 3 ≤ G.degree v) →
    (∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) →
    (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 6) →
    28 ≤ Fintype.card V) ∧
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, 3 ≤ G.degree v) →
    (∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8) →
    (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
    36 ≤ Fintype.card V)

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, 3 ≤ G.degree v) →
    (∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8) →
    (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5) →
    25 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    G.Connected →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    25 ≤ Fintype.card V →
    (∀ v : V, 1 + 3 * G.degree v ≤ Fintype.card V) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ f : Fin 8 → V, Function.Injective f ∧
      ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
    (∀ a b : V, G.Adj a b →
      (∃ u₀ : V, ∀ u w z, u ≠ b → w ≠ a →
        G.Adj a u → G.Adj u z → G.Adj z w → G.Adj w b → u = u₀) ∨
      (∃ w₀ : V, ∀ u w z, u ≠ b → w ≠ a →
        G.Adj a u → G.Adj u z → G.Adj z w → G.Adj w b → w = w₀)) →
    (∀ (v : Fin 5 → V), Function.Injective v →
      (∀ i : Fin 5, G.Adj (v i) (v (i + 1))) → (∀ i : Fin 5, G.degree (v i) = 3) →
      ∃ (i : Fin 5) (u : V) (k : ℕ) (w : V) (c : G.Walk w w),
        G.Adj (v i) u ∧ (∀ j : Fin 5, u ≠ v j) ∧
        3 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(v i, u) ∈ c.edges) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    G.Connected →
    ¬ G.IsBipartite →
    (∀ (w : V) (c : G.Walk w w), c.IsCycle →
      6 ≤ c.length ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      3 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    28 ≤ Fintype.card V →
    ((∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length) →
      36 ≤ Fintype.card V ∧
      ((∀ v : V, 4 ≤ G.degree v) → 125 ≤ Fintype.card V) ∧
      (∀ r : V, G.degree r ≤ 4 → ∃ w : V, ∀ p : G.Walk r w, 4 ≤ p.length)) →
    ((∀ (w : V) (c : G.Walk w w), c.IsCycle → 9 ≤ c.length) → 46 ≤ Fintype.card V) →
    (∀ (d : ℕ), (∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) →
      ∀ r : V, 1 + G.degree r * (2 ^ d - 1) ≤ Fintype.card V) →
    (∀ (d : ℕ), 1 ≤ d → (∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length) →
      ∀ r1 r2 : V, G.Adj r1 r2 →
        2 + (G.degree r1 + G.degree r2 - 2) * (2 ^ (d - 1) - 1) ≤ Fintype.card V) →
    (∃ m : ℕ, 3 ≤ m ∧ (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 2 * m + 1) ∧
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → Odd c.length → 2 * m + 1 ≤ c.length) ∧
      (4 ≤ m → 5 * m + 3 ≤ Fintype.card V ∧
        ((∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 6) → 8 * m + 4 ≤ Fintype.card V))) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ f : Fin 8 → V, Function.Injective f ∧
      ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4 V G _ _ hmin h2c htf hcov
  by_contra hno
  have hne : Nonempty V := TFC5Star.nonempty_of_min_deg_ge3 hmin
  have hminv : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
  have hminv_cl : ∀ (v : V) (i : Fintype (G.neighborSet v)),
      3 ≤ @SimpleGraph.degree V G v i := fun v i => by convert hminv v
  have hconn : G.Connected := TFC5Star.connected_of_two_connected hmin h2c
  have hnb : ¬ G.IsBipartite := TFC5Star.non_bipartite_of_edge_odd_cover hmin hcov
  have hno3 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 := by
    intro w c hc h3
    have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
    have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have h23 : G.Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
    have h30 : c.getVert 3 = c.getVert 0 := by rw [← h3, c.getVert_length, c.getVert_zero]
    rw [h30] at h23
    exact htf _ _ _ h01 h12 h23
  have hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 := fun w c hc h4l =>
    hno ⟨2, w, c, by omega, hc, by simpa using h4l⟩
  have hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8 := fun w c hc h8l =>
    hno ⟨3, w, c, by omega, hc, by simpa using h8l⟩
  have hno16 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 16 := fun w c hc h16l =>
    hno ⟨4, w, c, by omega, hc, by simpa using h16l⟩
  have hdiam : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length :=
    TFC5Star.tf_diam_ge_3 (fun v => hminv_cl v _) hne htf hno4 hno8
  have hp8 : ∃ f : Fin 8 → V, Function.Injective f ∧
      ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
    TFInducedP8.exists_induced_p8 hne (fun v => hminv_cl v _) htf hno4 hno8
  have hmoore_odd : ∀ (d : ℕ), (∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) →
      ∀ r : V, 1 + G.degree r * (2 ^ d - 1) ≤ Fintype.card V := by
    intro d hgd r
    have hm := TFGirthBounds.tf_moore_odd (fun v => hminv_cl v _) hconn hgd r
    convert hm
  have hmoore_even : ∀ (d : ℕ), 1 ≤ d → (∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length) →
      ∀ r1 r2 : V, G.Adj r1 r2 →
        2 + (G.degree r1 + G.degree r2 - 2) * (2 ^ (d - 1) - 1) ≤ Fintype.card V := by
    intro d hd hgd r1 r2 hr12
    have hm := TFGirthBounds.tf_moore_even (fun v => hminv_cl v _) hconn hd hgd hr12
    convert hm
  by_cases hc5 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5
  · have h25 : 25 ≤ Fintype.card V :=
      h2 V G hminv (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, hno8 w c hc⟩) hc5
    have hmoore2 : ∀ v : V, 1 + 3 * G.degree v ≤ Fintype.card V := fun v => by
      have hm := hmoore_odd 2
        (fun w c hc => by
          have h3 := hc.three_le_length
          have hn3 := hno3 w c hc
          have hn4 := hno4 w c hc
          omega) v
      have hmul : 3 * G.degree v = G.degree v * (2 ^ 2 - 1) := by omega
      omega
    obtain ⟨k, w, c, hk, hc, hlen⟩ := h3 V G hmin h2c hconn hnb htf
      (fun w c hc => ⟨hno4 w c hc, hno8 w c hc, hno16 w c hc⟩) hc5 hcov h25 hmoore2 hdiam hp8
      (fun a b hab => TFC5Star.tf_edge_c5_star htf hno4 hno8 hab)
      (fun v hv1 hv2 hv3 => TFC5Star.tf_cubic_c5_forces_ge9_cover htf hno4 hno8 hcov v hv1 hv2
        (fun i => by convert hv3 i))
    exact hno ⟨k, w, c, by omega, hc, hlen⟩
  · have hno5 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 5 := fun w c hc h5 =>
      hc5 ⟨w, c, hc, h5⟩
    have hg6 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 6 ≤ c.length := fun w c hc => by
      have h3 := hc.three_le_length
      have hn3 := hno3 w c hc
      have hn4 := hno4 w c hc
      have hn5 := hno5 w c hc
      omega
    have hcov3 : ∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
        3 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges := by
      intro a b hab
      obtain ⟨k, w, c, hk, hc, hlen, hedge⟩ := hcov a b hab
      have hk3 : 3 ≤ k := by
        by_contra hlt
        have hk2 : k = 2 := by omega
        subst hk2
        exact hno5 w c hc (by simpa using hlen)
      exact ⟨k, w, c, hk3, hc, hlen, hedge⟩
    have hg9_46 : (∀ (w : V) (c : G.Walk w w), c.IsCycle → 9 ≤ c.length) →
        46 ≤ Fintype.card V := by
      intro hg9
      obtain ⟨r⟩ := hne
      have hm := hmoore_odd 4 hg9 r
      have hr := hminv r
      have h15 : 45 ≤ G.degree r * (2 ^ 4 - 1) := by omega
      omega
    have hg7_36 : (∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length) →
        36 ≤ Fintype.card V := by
      intro hg7
      by_cases hc7 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7
      · exact h1.2 V G hminv (fun w c hc => by
          have h7 := hg7 w c hc
          have hn8 := hno8 w c hc
          exact ⟨by omega, by omega, by omega, by omega, hn8⟩) hc7
      · have hg9 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 9 ≤ c.length := fun w c hc => by
          have h7 := hg7 w c hc
          have hn7 : c.length ≠ 7 := fun h => hc7 ⟨w, c, hc, h⟩
          have hn8 := hno8 w c hc
          omega
        have h46 := hg9_46 hg9
        omega
    have h28 : 28 ≤ Fintype.card V := by
      by_cases hc6 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 6
      · exact h1.1 V G hminv (fun w c hc => by
          have h6 := hg6 w c hc
          have hn8 := hno8 w c hc
          exact ⟨by omega, by omega, by omega, hn8⟩) hc6
      · have hg7 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length := fun w c hc => by
          have h6 := hg6 w c hc
          have hn6 : c.length ≠ 6 := fun h => hc6 ⟨w, c, hc, h⟩
          omega
        have h36 := hg7_36 hg7
        omega
    have hg7_bundle : (∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length) →
        36 ≤ Fintype.card V ∧
        ((∀ v : V, 4 ≤ G.degree v) → 125 ≤ Fintype.card V) ∧
        (∀ r : V, G.degree r ≤ 4 → ∃ w : V, ∀ p : G.Walk r w, 4 ≤ p.length) := fun hg7 =>
      ⟨hg7_36 hg7,
       fun hmin4 => TFGirthBounds.tf_girth7_no_c8_min4_ge_125
         (fun v => by convert hmin4 v) hconn hg7 hno8,
       fun r hr => TFGirthBounds.tf_girth7_no_c8_deg3_ecc_ge_4
         (fun v => hminv_cl v _) hconn hg7 hno8 r (by convert hr)⟩
    have hshort_odd : ∃ m : ℕ, 3 ≤ m ∧
        (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 2 * m + 1) ∧
        (∀ (w : V) (c : G.Walk w w), c.IsCycle → Odd c.length → 2 * m + 1 ≤ c.length) ∧
        (4 ≤ m → 5 * m + 3 ≤ Fintype.card V ∧
          ((∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 6) →
            8 * m + 4 ≤ Fintype.card V)) := by
      obtain ⟨m, _, ⟨w0, c0, hc0, hc0len⟩, hshort⟩ :=
        TFOddCycleBounds.tf_exists_shortest_odd_cycle hconn hnb
      have hm3 : 3 ≤ m := by
        have h6 := hg6 w0 c0 hc0
        omega
      refine ⟨m, hm3, ⟨w0, c0, hc0, hc0len⟩, hshort, fun hm4 => ?_⟩
      exact ⟨TFOddCycleBounds.tf_shortest_odd_ge_5m_plus_3 (fun v => hminv_cl v _) hno4 hno8 hm4 c0 hc0 hc0len hshort,
             fun hno6 => TFOddCycleBounds.tf_shortest_odd_g7_ge_8m_plus_4 (fun v => hminv_cl v _) hno4 hno6 hno8 hm4 c0 hc0 hc0len hshort⟩
    obtain ⟨k, w, c, hk, hc, hlen⟩ := h4 V G hmin h2c hconn hnb
      (fun w c hc => ⟨hg6 w c hc, hno8 w c hc, hno16 w c hc⟩) hcov3 h28 hg7_bundle hg9_46
      hmoore_odd hmoore_even hshort_odd hdiam hp8
    exact hno ⟨k, w, c, by omega, hc, hlen⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1
