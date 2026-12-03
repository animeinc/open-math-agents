import OMAReductions.R_Erdos64_erdos_64_R6
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Tauto

-- Reduction Erdos64.erdos_64.R6.H1.R1 of step Erdos64.erdos_64.R6.H1
-- Credit: @animeinc

/-!
Structural reduction of the cubic branch `Erdos64.erdos_64.R6.H1` of Erdős Problem 64.

Using only the cubic, connectivity, non-bipartite, `C4`-free, Identification, Projection, and
Subdivision hypotheses of `R6.H1`, we establish purely analytically:
1. Complete elimination of claw-free cubic graphs (`R6Triangles.r6_not_claw_free`): every
   `(2^k+1)`-cycle (`k ≥ 2`) visits an odd number (`≥ 1`) of triangle-free vertices via a
   fixed-point-free involution pairing vertices inside triangles. Hence any counterexample
   containing a triangle has an explicit triangle adjacent to a triangle-free vertex.
2. Unified odd-girth (`1 + 3 * (2^d - 1) ≤ |V|`) and even-girth (`2 * (2^d - 1) ≤ |V|`) Moore
   tree lower bounds, a purely analytic girth-7 no-`C8` lower bound `32 ≤ |V|`, and a purely
   analytic shortest-odd-cycle lower bound `5m + 3 ≤ |V|` (`m ≥ 4`: `C9 ⇒ 24`, `C11 ⇒ 28`,
   `g_odd ≥ 13 ⇒ 34`).
3. 2-connectivity, odd-cycle transversal `τ_odd ≥ 2`, radius `≥ 4` (once `24 ≤ |V|`), and an
   induced hole of length `≥ 5` (Dirac simplicial vertex theorem / Gao-Shan).

We split `Erdos64.erdos_64.R6.H1` into four hypotheses:
- `H1`: finite cubic exclusions for girth `≥ 6` (`g7+C7 ⇒ 38`, `g6+C7 ⇒ 30` sharp, `g6+C9 ⇒ 34`,
  `g6+C11 ⇒ 34`).
- `H2`: finite cubic exclusions for girth `≤ 5` (`triangle-free + C5 ⇒ 26`,
  `triangle adjacent to triangle-free vertex ⇒ 26`).
- `H3`: large triangle-free cubic core (`|V| ≥ 26`, `≥ 30` for girth `≥ 6`, `≥ 34` for girth `≥ 6`
  no `C7`, `≥ 38` for girth `≥ 7`, unified odd/even Moore bounds, 2-connected, `τ_odd ≥ 2`,
  radius `≥ 4`, induced hole `≥ 5`, plus Identification, Projection, Subdivision; target `k ≥ 5`).
- `H4`: large mixed triangle/triangle-free cubic core (claw-free eliminated, explicit triangle
  adjacent to triangle-free vertex, `|V| ≥ 26`, odd triangle-free parity on every `(2^k+1)`-cycle,
  2-connected, `τ_odd ≥ 2`, radius `≥ 4`, induced hole `≥ 5`, plus Identification, Projection,
  Subdivision; target `k ≥ 5`).
-/

namespace R6Core

open SimpleGraph Finset
open scoped Classical

/-- Every cubic finite graph has even vertex count. -/
theorem even_card_of_cubic {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [hdeg, Finset.sum_const, Finset.card_univ, mul_comm]
  rw [h3] at hsum
  exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩

/-- Every non-bipartite graph is nonempty. -/
theorem nonempty_of_not_bipartite {V : Type*} (G : SimpleGraph V) (hnb : ¬ G.IsBipartite) :
    Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hnb ⟨⟨fun v => (IsEmpty.false v).elim, fun {v} => (IsEmpty.false v).elim⟩⟩

/-- Closing an edge `x ~ y` with a simple `x-y` path of length at least 2 yields a simple cycle
of length `p.length + 1` containing `s(x, y)`. -/
theorem cycle_of_path_and_adj {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (p : G.Walk x y) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    ∃ (c : G.Walk y y), c.IsCycle ∧ c.length = p.length + 1 ∧ s(x, y) ∈ c.edges := by
  refine ⟨Walk.cons hxy.symm p, ?_, by simp, by simp [Sym2.eq_swap]⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, ?_⟩
  intro hmem
  cases p with
  | nil => simp at hlen
  | @cons _ z _ hxz q =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hqmem
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨hyx, _⟩
      · exact (hxy.ne rfl).elim
      · subst hyx
        cases q with
        | nil => simp at hlen
        | cons h1 q' =>
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support q')
    · have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (Walk.snd_mem_support_of_mem_edges q (by rwa [Sym2.eq_swap] at hqmem))

/-- From `R6.H1` Identification: every edge not in a triangle lies on a simple cycle of length
`2 ^ k + 1` with `2 ≤ k`. -/
theorem r6_edge_covered_non_tri {V : Type*} {G : SimpleGraph V}
    (hIdent : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k)
    {x y : V} (hxy : G.Adj x y) (hnotri : ∀ w, G.Adj x w → ¬ G.Adj y w) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧
      s(x, y) ∈ c.edges := by
  obtain ⟨k, p, hk, hp, hlen⟩ := hIdent x y hxy.ne hnotri
  have h2 : 2 ≤ p.length := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  obtain ⟨c, hc, hcl, hce⟩ := cycle_of_path_and_adj hxy p hp h2
  exact ⟨k, y, c, hk, hc, by omega, hce⟩

/-- From `R6.H1` Identification: every edge lies on a simple cycle of length `2 ^ k + 1` (`1 ≤ k`). -/
theorem r6_edge_covered_all {V : Type*} {G : SimpleGraph V}
    (hIdent : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k)
    {x y : V} (hxy : G.Adj x y) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧
      s(x, y) ∈ c.edges := by
  by_cases htri : ∃ w, G.Adj x w ∧ G.Adj y w
  · obtain ⟨w, hxw, hyw⟩ := htri
    have hpath : (Walk.cons hxw (Walk.cons hyw.symm Walk.nil)).IsPath := by
      rw [Walk.isPath_def]
      simp [Walk.support_cons, hxw.ne, hxy.ne, hyw.ne.symm]
    obtain ⟨c, hc, hcl, hce⟩ := cycle_of_path_and_adj hxy (Walk.cons hxw (Walk.cons hyw.symm Walk.nil)) hpath (by simp)
    exact ⟨1, y, c, le_rfl, hc, by simpa using hcl, hce⟩
  · push Not at htri
    obtain ⟨k, w, c, hk, hc, hcl, hce⟩ := r6_edge_covered_non_tri hIdent hxy htri
    exact ⟨k, w, c, by omega, hc, hcl, hce⟩

/-- Every edge of an `R6.H1` graph is non-bridge (lies on a simple cycle). -/
theorem r6_bridgeless {V : Type*} {G : SimpleGraph V}
    (hIdent : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k)
    {x y : V} (hxy : G.Adj x y) : ¬ G.IsBridge s(x, y) := by
  obtain ⟨_, w, c, _, hc, _, hce⟩ := r6_edge_covered_all hIdent hxy
  rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hxy)]
  intro hno
  exact hno c hc hce

/-- Every connected bridgeless cubic graph is 2-connected (no cut-vertex). -/
theorem r6_two_connected {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (hconn : G.Connected)
    (hbr : ∀ ⦃x y : V⦄, G.Adj x y → ¬ G.IsBridge s(x, y)) :
    ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y := by
  intro a S haS ⟨x₀, hx₀S, hx₀a⟩ ⟨y₀, hy₀S⟩
  by_contra hno
  push Not at hno
  let A : Finset V := Finset.univ.filter (fun v => v ∈ S ∧ v ≠ a)
  let B : Finset V := Finset.univ.filter (fun v => v ∉ S)
  let NA : Finset V := G.neighborFinset a ∩ A
  let NB : Finset V := G.neighborFinset a ∩ B
  have hdisj : Disjoint NA NB := Finset.disjoint_left.mpr fun v hvA hvB =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp hvB).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp hvA).2).2.1
  have hunion : NA ∪ NB = G.neighborFinset a := by
    ext v
    simp only [NA, NB, A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hva : v ≠ a := ((G.mem_neighborFinset a v).mp hv).ne.symm
      by_cases hvS : v ∈ S
      · exact Or.inl ⟨hv, hvS, hva⟩
      · exact Or.inr ⟨hv, hvS⟩
  have hsum : NA.card + NB.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree, hdeg a]
  -- Helper: if a side `T` has no edges to `V \ (T ∪ {a})` and at most 1 neighbor of `a`,
  -- then either `T` is disconnected from `a` or the single edge is a bridge!
  have hside : ∀ (T : Finset V) (t₀ : V), t₀ ∈ T → a ∉ T →
      (∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T ∨ v = a) →
      (G.neighborFinset a ∩ T).card ≤ 1 → False := by
    intro T t₀ ht₀ haT hTbd hcard1
    by_cases h0 : (G.neighborFinset a ∩ T).card = 0
    · obtain ⟨p⟩ := hconn t₀ a
      have hstay : ∀ z ∈ p.support, z ∈ T := by
        have aux : ∀ {u v : V} (q : G.Walk u v), u ∈ T → ∀ z ∈ q.support, z ∈ T := by
          intro u v q hu
          induction q with
          | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
          | @cons u w v hadj rest ih =>
            intro z hz
            have hwT : w ∈ T := by
              rcases hTbd u hu w hadj with h | rfl
              · exact h
              · exfalso
                have hmem : u ∈ G.neighborFinset w ∩ T :=
                  Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr hadj.symm, hu⟩
                rw [Finset.card_eq_zero.mp h0] at hmem
                exact Finset.notMem_empty u hmem
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hu
            · exact ih hwT z hz'
        exact aux p ht₀
      exact haT (hstay a p.end_mem_support)
    · have h1 : (G.neighborFinset a ∩ T).card = 1 := by omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
      have hu_mem : u ∈ G.neighborFinset a ∩ T := by rw [hu_eq]; exact Finset.mem_singleton_self u
      have hau : G.Adj a u := (G.mem_neighborFinset a u).mp (Finset.mem_inter.mp hu_mem).1
      have huT : u ∈ T := (Finset.mem_inter.mp hu_mem).2
      have huniq : ∀ z ∈ T, G.Adj a z → z = u := by
        intro z hzT haz
        have hmem : z ∈ ({u} : Finset V) := by
          rw [← hu_eq]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr haz, hzT⟩
        exact Finset.mem_singleton.mp hmem
      apply hbr hau
      rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
      intro p
      -- Any walk `p` from `a` to `u` must leave `Tᶜ` into `T` via `s(a, u)`.
      have hcross : ∀ {x y : V} (q : G.Walk x y), x ∉ T → y ∈ T → s(a, u) ∈ q.edges := by
        intro x y q hx hy
        induction q with
        | nil => exact (hx hy).elim
        | @cons x w y hxw rest ih =>
          by_cases hwT : w ∈ T
          · have hxa : x = a := by
              rcases hTbd w hwT x hxw.symm with h | h
              · exact (hx h).elim
              · exact h
            subst hxa
            have hwu : w = u := huniq w hwT hxw
            subst hwu
            simp
          · exact List.mem_cons_of_mem _ (ih hwT hy)
      exact hcross p haT huT
  by_cases hNA : NA.card ≤ 1
  · exact hside A x₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀S, hx₀a⟩)
      (by simp [A]) (fun u hu v huv => by
        have ⟨huS, hua⟩ := (Finset.mem_filter.mp hu).2
        by_cases hvS : v ∈ S
        · by_cases hva : v = a
          · exact Or.inr hva
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hva⟩)
        · exact (hno u huS hua v hvS huv).elim) hNA
  · have hNB : NB.card ≤ 1 := by omega
    exact hside B y₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀S⟩)
      (by simp [B, haS]) (fun u hu v huv => by
        have huS := (Finset.mem_filter.mp hu).2
        by_cases hvS : v ∈ S
        · by_cases hva : v = a
          · exact Or.inr hva
          · exact (hno v hvS hva u huS huv.symm).elim
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩)) hNB

/-- Mod-3 odd-cycle vertex transversal bound: deleting ANY single vertex from a non-bipartite
cubic finite graph leaves a non-bipartite graph. -/
theorem r6_odd_cycle_transversal_ge_two {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (hnb : ¬ G.IsBipartite) (v₀ : V) :
    ¬ (G.induce {u : V | u ≠ v₀}).IsBipartite := by
  rintro ⟨col⟩
  let A : Finset V := Finset.univ.filter (fun u => ∃ h : u ≠ v₀, col ⟨u, h⟩ = 0)
  let B : Finset V := Finset.univ.filter (fun u => ∃ h : u ≠ v₀, col ⟨u, h⟩ = 1)
  let kA : ℕ := (G.neighborFinset v₀ ∩ A).card
  let kB : ℕ := (G.neighborFinset v₀ ∩ B).card
  have hv₀A : v₀ ∉ A := by simp [A]
  have hv₀B : v₀ ∉ B := by simp [B]
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB => by
    obtain ⟨h1, hc1⟩ := (Finset.mem_filter.mp huA).2
    obtain ⟨h2, hc2⟩ := (Finset.mem_filter.mp huB).2
    rw [hc1] at hc2; exact (by decide : (0 : Fin 2) ≠ 1) hc2
  have hpart : ∀ u, u ≠ v₀ → u ∈ A ∨ u ∈ B := fun u huv => by
    by_cases h : col ⟨u, huv⟩ = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, h⟩)
    · have h1 : col ⟨u, huv⟩ = 1 := by
        have := (col ⟨u, huv⟩).isLt
        ext; change (col ⟨u, huv⟩).val = 1
        have hne0 : (col ⟨u, huv⟩).val ≠ 0 := fun hz => h (Fin.ext hz)
        omega
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, h1⟩)
  have hA_indep : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w := by
    intro u hu w hw huw
    obtain ⟨hu', hcu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hw', hcw⟩ := (Finset.mem_filter.mp hw).2
    exact col.valid (v := ⟨u, hu'⟩) (w := ⟨w, hw'⟩) huw (hcu.trans hcw.symm)
  have hB_indep : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w := by
    intro u hu w hw huw
    obtain ⟨hu', hcu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hw', hcw⟩ := (Finset.mem_filter.mp hw).2
    exact col.valid (v := ⟨u, hu'⟩) (w := ⟨w, hw'⟩) huw (hcu.trans hcw.symm)
  -- `kA + kB = 3`
  have hkAB : kA + kB = 3 := by
    have hd : Disjoint (G.neighborFinset v₀ ∩ A) (G.neighborFinset v₀ ∩ B) :=
      Finset.disjoint_left.mpr fun u h1 h2 => Finset.disjoint_left.mp hAB_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hu : (G.neighborFinset v₀ ∩ A) ∪ (G.neighborFinset v₀ ∩ B) = G.neighborFinset v₀ := by
      ext u; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : u ≠ v₀ := ((G.mem_neighborFinset v₀ u).mp h).ne.symm
        rcases hpart u hne with hA | hB
        · exact Or.inl ⟨h, hA⟩
        · exact Or.inr ⟨h, hB⟩
    rw [← Finset.card_union_of_disjoint hd, hu, G.card_neighborFinset_eq_degree, hdeg v₀]
  -- Neither `kA = 0` nor `kB = 0` (else extending `col` to `v₀` makes `G` bipartite!)
  have hkA_pos : 0 < kA := by
    by_contra h0
    have hzero : G.neighborFinset v₀ ∩ A = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hnb
    refine ⟨⟨fun u => if h : u = v₀ then 0 else col ⟨u, h⟩, ?_⟩⟩
    intro u w huw
    by_cases hu : u = v₀
    · subst hu
      have hw : w ≠ u := huw.ne.symm
      rw [dif_pos rfl, dif_neg hw]
      intro hc
      have hwA : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hc.symm⟩
      exact Finset.notMem_empty w (hzero ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hwA⟩)
    · by_cases hw : w = v₀
      · subst hw
        rw [dif_neg hu, dif_pos rfl]
        intro hc
        have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hc⟩
        exact Finset.notMem_empty u (hzero ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, huA⟩)
      · rw [dif_neg hu, dif_neg hw]
        exact col.valid (v := ⟨u, hu⟩) (w := ⟨w, hw⟩) huw
  have hkB_pos : 0 < kB := by
    by_contra h0
    have hzero : G.neighborFinset v₀ ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hnb
    refine ⟨⟨fun u => if h : u = v₀ then 1 else col ⟨u, h⟩, ?_⟩⟩
    intro u w huw
    by_cases hu : u = v₀
    · subst hu
      have hw : w ≠ u := huw.ne.symm
      rw [dif_pos rfl, dif_neg hw]
      intro hc
      have hwB : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hc.symm⟩
      exact Finset.notMem_empty w (hzero ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hwB⟩)
    · by_cases hw : w = v₀
      · subst hw
        rw [dif_neg hu, dif_pos rfl]
        intro hc
        have huB : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hc⟩
        exact Finset.notMem_empty u (hzero ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, huB⟩)
      · rw [dif_neg hu, dif_neg hw]
        exact col.valid (v := ⟨u, hu⟩) (w := ⟨w, hw⟩) huw
  -- Double count edges between `A` and `B`: `3|A| - kA = e(A, B) = 3|B| - kB`!
  have hsumA : ∑ u ∈ A, (G.neighborFinset u ∩ B).card + kA = 3 * A.card := by
    have h1 : ∀ u ∈ A, (G.neighborFinset u ∩ B).card + (if G.Adj v₀ u then 1 else 0) = 3 := by
      intro u hu
      have hdisj : Disjoint (G.neighborFinset u ∩ B) (if G.Adj v₀ u then {v₀} else ∅) := by
        split_ifs <;> simp [hv₀B]
      have hunion : (G.neighborFinset u ∩ B) ∪ (if G.Adj v₀ u then {v₀} else ∅) = G.neighborFinset u := by
        ext w
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨h, _⟩ | h)
          · exact h
          · split_ifs at h with hadj
            · rw [Finset.mem_singleton.mp h]; exact (G.mem_neighborFinset u v₀).mpr hadj.symm
            · exact (Finset.notMem_empty w h).elim
        · intro hw
          have huw := (G.mem_neighborFinset u w).mp hw
          by_cases hwv : w = v₀
          · subst hwv; right; rw [if_pos huw.symm]; exact Finset.mem_singleton_self w
          · left
            rcases hpart w hwv with hwA | hwB
            · exact (hA_indep u hu w hwA huw).elim
            · exact ⟨hw, hwB⟩
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree, hdeg u] at hc
      have hif : (if G.Adj v₀ u then ({v₀} : Finset V) else ∅).card = if G.Adj v₀ u then 1 else 0 := by
        split_ifs <;> simp
      omega
    have hsum1 : ∑ u ∈ A, ((G.neighborFinset u ∩ B).card + (if G.Adj v₀ u then 1 else 0)) = 3 * A.card := by
      rw [Finset.sum_congr rfl h1]; simp [Finset.sum_const, mul_comm]
    rw [Finset.sum_add_distrib] at hsum1
    have hkA_eq : ∑ u ∈ A, (if G.Adj v₀ u then 1 else 0) = kA := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset, and_comm]
    omega
  have hsumB : ∑ w ∈ B, (G.neighborFinset w ∩ A).card + kB = 3 * B.card := by
    have h1 : ∀ w ∈ B, (G.neighborFinset w ∩ A).card + (if G.Adj v₀ w then 1 else 0) = 3 := by
      intro w hw
      have hdisj : Disjoint (G.neighborFinset w ∩ A) (if G.Adj v₀ w then {v₀} else ∅) := by
        split_ifs <;> simp [hv₀A]
      have hunion : (G.neighborFinset w ∩ A) ∪ (if G.Adj v₀ w then {v₀} else ∅) = G.neighborFinset w := by
        ext u
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨h, _⟩ | h)
          · exact h
          · split_ifs at h with hadj
            · rw [Finset.mem_singleton.mp h]; exact (G.mem_neighborFinset w v₀).mpr hadj.symm
            · exact (Finset.notMem_empty u h).elim
        · intro hu
          have hwu := (G.mem_neighborFinset w u).mp hu
          by_cases huv : u = v₀
          · subst huv; right; rw [if_pos hwu.symm]; exact Finset.mem_singleton_self u
          · left
            rcases hpart u huv with huA | huB
            · exact ⟨hu, huA⟩
            · exact (hB_indep w hw u huB hwu).elim
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree, hdeg w] at hc
      have hif : (if G.Adj v₀ w then ({v₀} : Finset V) else ∅).card = if G.Adj v₀ w then 1 else 0 := by
        split_ifs <;> simp
      omega
    have hsum1 : ∑ w ∈ B, ((G.neighborFinset w ∩ A).card + (if G.Adj v₀ w then 1 else 0)) = 3 * B.card := by
      rw [Finset.sum_congr rfl h1]; simp [Finset.sum_const, mul_comm]
    rw [Finset.sum_add_distrib] at hsum1
    have hkB_eq : ∑ w ∈ B, (if G.Adj v₀ w then 1 else 0) = kB := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset, and_comm]
    omega
  have heq : ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ w ∈ B, (G.neighborFinset w ∩ A).card := by
    have hA' : ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ u ∈ A, ∑ w ∈ B, if G.Adj u w then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext w; simp [G.mem_neighborFinset, and_comm]
    have hB' : ∑ w ∈ B, (G.neighborFinset w ∩ A).card = ∑ w ∈ B, ∑ u ∈ A, if G.Adj w u then 1 else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext u; simp [G.mem_neighborFinset, and_comm]
    rw [hA', hB', Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
      simp [G.adj_comm]
  omega

/-- Every independent set `S` in a non-bipartite cubic graph satisfies `2 * |S| + 2 ≤ |V|`. -/
theorem r6_indep_card_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (hnb : ¬ G.IsBipartite)
    (S : Finset V) (hind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) :
    2 * S.card + 2 ≤ Fintype.card V := by
  have heven := even_card_of_cubic G hdeg
  have hle : 2 * S.card ≤ Fintype.card V := by
    have hsumS : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card = 3 * S.card := by
      have h1 : ∀ u ∈ S, G.neighborFinset u ∩ Sᶜ = G.neighborFinset u := by
        intro u hu; ext w; simp only [Finset.mem_inter, Finset.mem_compl, G.mem_neighborFinset, and_iff_left_iff_imp]
        intro huw hwS; exact hind u hu w hwS huw
      rw [Finset.sum_congr rfl (fun u hu => congrArg Finset.card (h1 u hu))]
      simp [G.card_neighborFinset_eq_degree, hdeg, Finset.sum_const, mul_comm]
    have hsumC : ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card ≤ 3 * Sᶜ.card := by
      calc ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card
          ≤ ∑ w ∈ Sᶜ, (G.neighborFinset w).card :=
            Finset.sum_le_sum fun w _ => Finset.card_le_card Finset.inter_subset_left
        _ = 3 * Sᶜ.card := by simp [G.card_neighborFinset_eq_degree, hdeg, Finset.sum_const, mul_comm]
    have heq : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card = ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card := by
      have h1 : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card = ∑ u ∈ S, ∑ w ∈ Sᶜ, if G.Adj u w then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp [G.mem_neighborFinset, and_comm]
      have h2 : ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card = ∑ w ∈ Sᶜ, ∑ u ∈ S, if G.Adj w u then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u; simp [G.mem_neighborFinset, and_comm]
      rw [h1, h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by simp [G.adj_comm]
    have hcomp : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    omega
  by_contra hlt
  have heq_card : 2 * S.card = Fintype.card V := by obtain ⟨m, hm⟩ := heven; omega
  have hcomp : S.card = Sᶜ.card := by have := Finset.card_add_card_compl S; omega
  -- Then `3 * |Sᶜ| = ∑ w ∈ Sᶜ, deg(w) = ∑ w ∈ Sᶜ, |N(w) ∩ S|`, so EVERY `w ∈ Sᶜ` has all 3 neighbors in `S`,
  -- making `Sᶜ` independent and `G` bipartite!
  have hsumS : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card = 3 * S.card := by
    have h1 : ∀ u ∈ S, G.neighborFinset u ∩ Sᶜ = G.neighborFinset u := by
      intro u hu; ext w; simp only [Finset.mem_inter, Finset.mem_compl, G.mem_neighborFinset, and_iff_left_iff_imp]
      intro huw hwS; exact hind u hu w hwS huw
    rw [Finset.sum_congr rfl (fun u hu => congrArg Finset.card (h1 u hu))]
    simp [G.card_neighborFinset_eq_degree, hdeg, Finset.sum_const, mul_comm]
  have heq : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card = ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card := by
    have h1 : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card = ∑ u ∈ S, ∑ w ∈ Sᶜ, if G.Adj u w then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp [G.mem_neighborFinset, and_comm]
    have h2 : ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card = ∑ w ∈ Sᶜ, ∑ u ∈ S, if G.Adj w u then 1 else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u; simp [G.mem_neighborFinset, and_comm]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by simp [G.adj_comm]
  have hall_eq : ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card = ∑ w ∈ Sᶜ, (G.neighborFinset w).card := by
    rw [← heq, hsumS, hcomp]
    simp [G.card_neighborFinset_eq_degree, hdeg, Finset.sum_const, mul_comm]
  have hsub_eq : ∀ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card = (G.neighborFinset w).card := by
    by_contra hne
    push Not at hne
    obtain ⟨w₀, hw₀, hlt0⟩ := hne
    have hle0 : (G.neighborFinset w₀ ∩ S).card < (G.neighborFinset w₀).card :=
      lt_of_le_of_ne (Finset.card_le_card Finset.inter_subset_left) hlt0
    have hstrict := Finset.sum_lt_sum (s := Sᶜ)
      (f := fun w => (G.neighborFinset w ∩ S).card) (g := fun w => (G.neighborFinset w).card)
      (fun w _ => Finset.card_le_card Finset.inter_subset_left) ⟨w₀, hw₀, hle0⟩
    omega
  apply hnb
  refine ⟨⟨fun v => if v ∈ S then 0 else 1, ?_⟩⟩
  intro u w huw hcol
  by_cases hu : u ∈ S
  · have hw : w ∈ S := by
      by_contra hw'
      rw [if_pos hu, if_neg hw'] at hcol
      exact (by decide : (0 : Fin 2) ≠ 1) hcol
    exact hind u hu w hw huw
  · have hw : w ∉ S := by
      intro hw'
      rw [if_neg hu, if_pos hw'] at hcol
      exact (by decide : (1 : Fin 2) ≠ 0) hcol
    have huC : u ∈ Sᶜ := Finset.mem_compl.mpr hu
    have heqU := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hsub_eq u huC).ge
    have hw_mem : w ∈ G.neighborFinset u ∩ S := by rw [heqU]; exact (G.mem_neighborFinset u w).mpr huw
    exact hw (Finset.mem_inter.mp hw_mem).2

/-- From `R6.H1` Projection: any nonempty independent set `S` such that every vertex has at most
2 neighbors in `S` satisfies `3 * |S| + 1 ≤ 2 * |N(S)|`. -/
theorem r6_indep_projection_expansion {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hProj : ∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c)
    (S : Finset V) (hSne : S.Nonempty) (hind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hle2 : ∀ v : V, (G.neighborFinset v ∩ S).card ≤ 2) :
    3 * S.card + 1 ≤ 2 * (S.biUnion (fun v => G.neighborFinset v)).card := by
  let NS := S.biUnion (fun v => G.neighborFinset v)
  have hex := hProj (S : Set V) hSne (fun a ha b hb => hind a ha b hb)
  obtain ⟨v₀, hv₀⟩ := hex
  have hv₀_one : v₀ ∈ NS ∧ (G.neighborFinset v₀ ∩ S).card = 1 := by
    rcases hv₀ with ⟨a, ha, hva, huniq⟩ | ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hva, hvb, hvc⟩
    · refine ⟨Finset.mem_biUnion.mpr ⟨a, ha, (G.mem_neighborFinset a v₀).mpr hva.symm⟩, ?_⟩
      have heq : G.neighborFinset v₀ ∩ S = {a} := by
        ext x; simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun ⟨hvx, hxS⟩ => huniq x hxS hvx, fun hx => hx ▸ ⟨hva, ha⟩⟩
      rw [heq, Finset.card_singleton]
    · exfalso
      have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v₀ ∩ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ‹_›, ‹_›⟩
      have hcard3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]),
          Finset.card_singleton]
      have := (Finset.card_le_card hsub).trans (hle2 v₀)
      omega
  have hsum_eq : ∑ v ∈ NS, (G.neighborFinset v ∩ S).card = 3 * S.card := by
    have h1 : ∑ v ∈ NS, (G.neighborFinset v ∩ S).card = ∑ v ∈ NS, ∑ u ∈ S, if G.Adj v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u; simp [G.mem_neighborFinset, and_comm]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ u ∈ S, ∑ v ∈ NS, (if G.Adj v u then 1 else 0) = 3 := by
      intro u hu
      rw [Finset.sum_boole, Nat.cast_id]
      have heq : NS.filter (fun v => G.Adj v u) = G.neighborFinset u := by
        ext v; simp only [Finset.mem_filter, G.mem_neighborFinset, NS, Finset.mem_biUnion]
        exact ⟨fun ⟨_, hvu⟩ => hvu.symm, fun huv => ⟨⟨u, hu, huv⟩, huv.symm⟩⟩
      rw [heq, G.card_neighborFinset_eq_degree, hdeg u]
    rw [Finset.sum_congr rfl h2]; simp [Finset.sum_const, mul_comm]
  have hsum_le : ∑ v ∈ NS, (G.neighborFinset v ∩ S).card + 1 ≤ 2 * NS.card := by
    rw [← Finset.add_sum_erase _ _ hv₀_one.1, hv₀_one.2]
    have hrest : ∑ v ∈ NS.erase v₀, (G.neighborFinset v ∩ S).card ≤ 2 * (NS.erase v₀).card := by
      calc ∑ v ∈ NS.erase v₀, (G.neighborFinset v ∩ S).card
          ≤ ∑ _ ∈ NS.erase v₀, 2 := Finset.sum_le_sum fun v _ => hle2 v
        _ = 2 * (NS.erase v₀).card := by simp [Finset.sum_const, mul_comm]
    have her : (NS.erase v₀).card + 1 = NS.card := Finset.card_erase_add_one hv₀_one.1
    omega
  change 3 * S.card + 1 ≤ 2 * NS.card
  omega

/-- Every cubic graph with `24 ≤ |V|` has radius at least 4 (every vertex has eccentricity `≥ 4`). -/
theorem r6_eccentricity_ge_four {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (h24 : 24 ≤ Fintype.card V) (u : V) :
    ∃ v : V, ∀ p : G.Walk u v, 4 ≤ p.length := by
  let L0 : Finset V := {u}
  let L1 : Finset V := G.neighborFinset u
  let L2 : Finset V := L1.biUnion (fun x => (G.neighborFinset x).erase u)
  let L3 : Finset V := L2.biUnion (fun y => G.neighborFinset y \ L1)
  have hL0 : L0.card = 1 := Finset.card_singleton u
  have hL1 : L1.card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg u]
  have hL2 : L2.card ≤ 6 := by
    calc L2.card ≤ ∑ x ∈ L1, ((G.neighborFinset x).erase u).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ L1, 2 := Finset.sum_le_sum fun x hx => by
          have hux : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr ((G.mem_neighborFinset u x).mp hx).symm
          rw [Finset.card_erase_of_mem hux, G.card_neighborFinset_eq_degree, hdeg x]
      _ = 6 := by simp [Finset.sum_const, hL1]
  have hL3 : L3.card ≤ 12 := by
    calc L3.card ≤ ∑ y ∈ L2, (G.neighborFinset y \ L1).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ L2, 2 := Finset.sum_le_sum fun y hy => by
          obtain ⟨x, hxL1, hyx⟩ := Finset.mem_biUnion.mp hy
          have hxy : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr
            ((G.mem_neighborFinset x y).mp (Finset.mem_of_mem_erase hyx)).symm
          have hsub : G.neighborFinset y \ L1 ⊆ (G.neighborFinset y).erase x := by
            intro z hz
            rw [Finset.mem_sdiff] at hz
            exact Finset.mem_erase.mpr ⟨fun hzx => hz.2 (hzx ▸ hxL1), hz.1⟩
          calc (G.neighborFinset y \ L1).card
              ≤ ((G.neighborFinset y).erase x).card := Finset.card_le_card hsub
            _ = 2 := by rw [Finset.card_erase_of_mem hxy, G.card_neighborFinset_eq_degree, hdeg y]
      _ = 2 * L2.card := by simp [Finset.sum_const, mul_comm]
      _ ≤ 12 := by omega
  let B : Finset V := L0 ∪ L1 ∪ L2 ∪ L3
  have hB : B.card < (Finset.univ : Finset V).card := by
    have h1 : B.card ≤ L0.card + L1.card + L2.card + L3.card := by
      calc B.card ≤ (L0 ∪ L1 ∪ L2).card + L3.card := Finset.card_union_le _ _
        _ ≤ (L0 ∪ L1).card + L2.card + L3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ L0.card + L1.card + L2.card + L3.card := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    rw [Finset.card_univ]; omega
  obtain ⟨v, _, hvB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  refine ⟨v, fun p => ?_⟩
  by_contra hlt
  have hle3 : p.length ≤ 3 := by omega
  apply hvB
  cases p with
  | nil => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
  | @cons _ a _ hua p1 =>
    have haL1 : a ∈ L1 := (G.mem_neighborFinset u a).mpr hua
    cases p1 with
    | nil => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ haL1))
    | @cons _ b _ hab p2 =>
      by_cases hbu : b = u
      · subst hbu
        cases p2 with
        | nil => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
        | @cons _ c _ hbc p3 =>
          cases p3 with
          | nil => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((G.mem_neighborFinset _ _).mpr hbc)))
          | cons _ _ => simp at hle3; omega
      · have hbL2 : b ∈ L2 := Finset.mem_biUnion.mpr ⟨a, haL1, Finset.mem_erase.mpr ⟨hbu, (G.mem_neighborFinset a b).mpr hab⟩⟩
        cases p2 with
        | nil => exact Finset.mem_union_left _ (Finset.mem_union_right _ hbL2)
        | @cons _ c _ hbc p3 =>
          cases p3 with
          | nil =>
            by_cases hvL1 : v ∈ L1
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hvL1))
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hbL2, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b v).mpr hbc, hvL1⟩⟩)
          | cons _ _ => simp at hle3; omega

end R6Core

namespace R6Triangles

open SimpleGraph Finset
open scoped Classical

/-- Element `m` of `p.support` equals `p.getVert m`. -/
theorem walk_getElem_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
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
theorem exists_walk_of_chain {V : Type*} {G : SimpleGraph V} :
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
theorem exists_cycle_of_nodup_ring {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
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

/-- On any simple cycle `c`, `i ↦ c.getVert i` is injective on `{0, ..., c.length - 1}`. -/
theorem cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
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
    have := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq
    exact congrArg Fin.val this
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
theorem cycle_adj_mod {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
    (hpos : 0 < c.length) (k : ℕ) :
    G.Adj (c.getVert (k % c.length)) (c.getVert ((k + 1) % c.length)) := by
  have hlt : k % c.length < c.length := Nat.mod_lt k hpos
  have hadj := c.adj_getVert_succ hlt
  have haddmod : (k + 1) % c.length = (k % c.length + 1) % c.length := by
    rw [Nat.add_mod, Nat.add_mod (k % c.length), Nat.mod_mod]
    simp
  by_cases hlast : k % c.length + 1 = c.length
  · have hmod : (k + 1) % c.length = 0 := by rw [haddmod, hlast, Nat.mod_self]
    rw [hmod, c.getVert_zero]
    rwa [hlast, c.getVert_length] at hadj
  · have hmod : (k + 1) % c.length = k % c.length + 1 := by
      rw [haddmod, Nat.mod_eq_of_lt (by omega)]
    rwa [hmod]

/-- Shortcut lemma: if a simple cycle `c` of length `L ≥ 4` has a chord between `c.getVert i`
and `c.getVert ((i + 2) % L)`, then `G` contains a simple cycle of length `L - 1`. -/
theorem cycle_shortcut_of_chord {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
    (hc : c.IsCycle) (hL4 : 4 ≤ c.length)
    (i : ℕ) (hi : i < c.length)
    (hchord : G.Adj (c.getVert i) (c.getVert ((i + 2) % c.length))) :
    ∃ (u : V) (c' : G.Walk u u), c'.IsCycle ∧ c'.length = c.length - 1 := by
  let L := c.length
  let f : ℕ → V := fun j => c.getVert ((i + j) % L)
  have hf_inj : ∀ j₁ j₂, j₁ < L → j₂ < L → f j₁ = f j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    have hmod := cycle_getVert_inj c hc (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
    by_cases h1 : i + j₁ < L
    · rw [Nat.mod_eq_of_lt h1] at hmod
      by_cases h2 : i + j₂ < L
      · rw [Nat.mod_eq_of_lt h2] at hmod; omega
      · have : (i + j₂) % L = i + j₂ - L := by
          conv_lhs => rw [show i + j₂ = (i + j₂ - L) + L by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod; omega
    · have h1' : (i + j₁) % L = i + j₁ - L := by
        conv_lhs => rw [show i + j₁ = (i + j₁ - L) + L by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1'] at hmod
      by_cases h2 : i + j₂ < L
      · rw [Nat.mod_eq_of_lt h2] at hmod; omega
      · have h2' : (i + j₂) % L = i + j₂ - L := by
          conv_lhs => rw [show i + j₂ = (i + j₂ - L) + L by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2'] at hmod; omega
  let rest : List V := List.ofFn (fun t : Fin (L - 2) => f (t.val + 2))
  have hrest_len : rest.length = L - 2 := List.length_ofFn
  have hnd : (f 0 :: rest).Nodup := by
    rw [List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_ofFn] at hmem
      obtain ⟨t, ht⟩ := hmem
      have := hf_inj (t.val + 2) 0 (by omega) (by omega) ht
      omega
    · rw [List.nodup_ofFn]
      intro t₁ t₂ ht
      have := hf_inj (t₁.val + 2) (t₂.val + 2) (by omega) (by omega) ht
      exact Fin.ext (by omega)
  have hfirst : ∀ hne : rest ≠ [], G.Adj (f 0) (rest.head hne) := by
    intro hne
    have hhd : rest.head hne = f 2 := by
      rw [List.head_eq_getElem]
      simp [rest]
    rw [hhd]
    have h0 : f 0 = c.getVert i := by
      change c.getVert ((i + 0) % L) = c.getVert i
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
    rw [h0]
    exact hchord
  have hchain : ∀ k (hk : k + 1 < rest.length), G.Adj rest[k] rest[k + 1] := by
    intro k hk
    have h1 : rest[k] = f (k + 2) := by simp [rest]
    have h2 : rest[k + 1] = f (k + 3) := by simp [rest]
    rw [h1, h2]
    have hstep := cycle_adj_mod c (by omega) (i + k + 2)
    simpa [f, Nat.add_assoc] using hstep
  have hlast : ∀ hne : rest ≠ [], G.Adj (rest.getLast hne) (f 0) := by
    intro hne
    have hgl : rest.getLast hne = f (L - 1) := by
      rw [List.getLast_eq_getElem]
      simp only [rest, List.length_ofFn, List.getElem_ofFn]
      congr 1; omega
    rw [hgl]
    have hstep := cycle_adj_mod c (by omega) (i + L - 1)
    have h1 : (i + L - 1) % L = (i + (L - 1)) % L := by congr 1; omega
    have h2 : (i + L - 1 + 1) % L = (i + 0) % L := by
      have : i + L - 1 + 1 = i + L := by omega
      rw [this, Nat.add_mod_right, Nat.add_zero]
    rw [h1, h2] at hstep
    exact hstep
  obtain ⟨u, c', hc', hlen'⟩ := exists_cycle_of_nodup_ring (by omega : 2 ≤ rest.length) hnd hfirst hchain hlast
  exact ⟨u, c', hc', by omega⟩

/-- Fixed-point-free involution on a `Finset` implies even cardinality. -/
theorem even_card_of_fpf_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (σ : α → α) (hmem : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x ∈ S, σ (σ x) = x)
    (hne : ∀ x ∈ S, σ x ≠ x) : Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hE : S = ∅
    · rw [← hn, hE, Finset.card_empty]; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hy : σ x ∈ S := hmem x hx
      have hxy : σ x ≠ x := hne x hx
      let S' : Finset α := (S.erase x).erase (σ x)
      have hcard' : S'.card + 2 = S.card := by
        have h1 : σ x ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
        have hc1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one h1
        have hc2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hsub : ∀ z ∈ S', z ∈ S := fun z hz =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have hmem' : ∀ z ∈ S', σ z ∈ S' := by
        intro z hz
        have hzS := hsub z hz
        have hzy : z ≠ σ x := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem z hzS⟩⟩
        · intro h; apply hzx; rw [← hinv z hzS, h, hinv x hx]
        · intro h; apply hzy; rw [← hinv z hzS, h]
      have hev' : Even S'.card := ih S'.card (by omega) S' hmem'
        (fun z hz => hinv z (hsub z hz)) (fun z hz => hne z (hsub z hz)) rfl
      obtain ⟨m, hm⟩ := hev'
      exact ⟨m + 1, by omega⟩

/-- In a cubic `C4`-free graph, every vertex lies in at most one triangle. -/
theorem r6_triangle_unique_at {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    {a b c d e : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (had : G.Adj a d) (hae : G.Adj a e) (hde : G.Adj d e) :
    (d = b ∧ e = c) ∨ (d = c ∧ e = b) := by
  have hcard3 : (G.neighborFinset a).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg a]
  by_cases hdb : d = b
  · subst hdb
    by_cases hec : e = c
    · exact Or.inl ⟨rfl, hec⟩
    · exfalso
      exact hec (hC4 a d e c had.ne hae hde hac hbc)
  · by_cases hdc : d = c
    · subst hdc
      by_cases heb : e = b
      · exact Or.inr ⟨rfl, heb⟩
      · exfalso
        exact heb (hC4 a d e b had.ne hae hde hab hbc.symm)
    · exfalso
      have hsub : ({b, c, d} : Finset V) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact (G.mem_neighborFinset ..).mpr ‹_›
      have h3 : ({b, c, d} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc.ne, Ne.symm hdb]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hdc]), Finset.card_singleton]
      have heq : ({b, c, d} : Finset V) = G.neighborFinset a :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have he_mem : e ∈ ({b, c, d} : Finset V) := heq ▸ (G.mem_neighborFinset a e).mpr hae
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · exact hdc (hC4 a e d c hae.ne had hde.symm hac hbc)
      · exact hdb (hC4 a e d b hae.ne had hde.symm hab hbc.symm)
      · exact hde.ne rfl

/-- In a cubic `C4`-free graph, every triangle `{a, b, c}` has unique external neighbors
`a', b', c'` which are distinct, disjoint from `{a, b, c}`, and pairwise non-adjacent. -/
theorem r6_tri_ext_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ a' b' c' : V,
      G.Adj a a' ∧ G.Adj b b' ∧ G.Adj c c' ∧
      a' ≠ b ∧ a' ≠ c ∧ b' ≠ a ∧ b' ≠ c ∧ c' ≠ a ∧ c' ≠ b ∧
      a' ≠ b' ∧ a' ≠ c' ∧ b' ≠ c' ∧
      ¬ G.Adj a' b' ∧ ¬ G.Adj a' c' ∧ ¬ G.Adj b' c' ∧
      (∀ z, G.Adj a z → z = b ∨ z = c ∨ z = a') ∧
      (∀ z, G.Adj b z → z = a ∨ z = c ∨ z = b') ∧
      (∀ z, G.Adj c z → z = a ∨ z = b ∨ z = c') ∧
      (∀ w, G.Adj a w → ¬ G.Adj a' w) := by
  have ext_of : ∀ x y z : V, G.Adj x y → G.Adj x z → y ≠ z →
      ∃ x' : V, G.Adj x x' ∧ x' ≠ y ∧ x' ≠ z ∧ ∀ w, G.Adj x w → w = y ∨ w = z ∨ w = x' := by
    intro x y z hxy hxz hyz
    have hcard : (((G.neighborFinset x).erase y).erase z).card = 1 := by
      have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      have hz : z ∈ (G.neighborFinset x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, (G.mem_neighborFinset x z).mpr hxz⟩
      rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy, G.card_neighborFinset_eq_degree, hdeg x]
    obtain ⟨x', hx'eq⟩ := Finset.card_eq_one.mp hcard
    have hx'mem : x' ∈ ((G.neighborFinset x).erase y).erase z := by rw [hx'eq]; exact Finset.mem_singleton_self x'
    have hx'z : x' ≠ z := (Finset.mem_erase.mp hx'mem).1
    have hx'y : x' ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx'mem)).1
    have hxx' : G.Adj x x' := (G.mem_neighborFinset x x').mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'mem))
    refine ⟨x', hxx', hx'y, hx'z, fun w hxw => ?_⟩
    by_cases hwy : w = y
    · exact Or.inl hwy
    · by_cases hwz : w = z
      · exact Or.inr (Or.inl hwz)
      · right; right
        have hmem : w ∈ ({x'} : Finset V) := by
          rw [← hx'eq]
          exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwy, (G.mem_neighborFinset x w).mpr hxw⟩⟩
        exact Finset.mem_singleton.mp hmem
  obtain ⟨a', haa', ha'b, ha'c, hNa⟩ := ext_of a b c hab hca.symm hbc.ne
  obtain ⟨b', hbb', hb'a, hb'c, hNb⟩ := ext_of b a c hab.symm hbc hca.ne.symm
  obtain ⟨c', hcc', hc'a, hc'b, hNc⟩ := ext_of c a b hca hbc.symm hab.ne
  have ha'b' : a' ≠ b' := fun h => by subst h; exact ha'c (hC4 a b a' c hab.ne haa' hbb' hca.symm hbc)
  have ha'c' : a' ≠ c' := fun h => by subst h; exact ha'b (hC4 a c a' b hca.ne.symm haa' hcc' hab hbc.symm)
  have hb'c' : b' ≠ c' := fun h => by subst h; exact hb'a (hC4 b c b' a hbc.ne hbb' hcc' hab.symm hca)
  have hna'b' : ¬ G.Adj a' b' := fun h =>
    hb'a (hC4 a' b a b' ha'b haa'.symm hab.symm h hbb').symm
  have hna'c' : ¬ G.Adj a' c' := fun h =>
    hc'a (hC4 a' c a c' ha'c haa'.symm hca h hcc').symm
  have hnb'c' : ¬ G.Adj b' c' := fun h =>
    hc'b (hC4 b' c b c' hb'c hbb'.symm hbc.symm h hcc').symm
  have hno_com : ∀ w, G.Adj a w → ¬ G.Adj a' w := by
    intro w haw ha'w
    rcases hNa w haw with hwb | hwc | hwa'
    · subst hwb; exact ha'c (hC4 a w a' c hab.ne haa' ha'w.symm hca.symm hbc)
    · subst hwc; exact ha'b (hC4 a w a' b hca.ne.symm haa' ha'w.symm hab hbc.symm)
    · subst hwa'; exact ha'w.ne rfl
  exact ⟨a', b', c', haa', hbb', hcc', ha'b, ha'c, hb'a, hb'c, hc'a, hc'b,
    ha'b', ha'c', hb'c', hna'b', hna'c', hnb'c', hNa, hNb, hNc, hno_com⟩

/-- Triangle-Parity Theorem: in a cubic `C4`-free graph avoiding all `2^k`-cycles (`2 ≤ k`),
EVERY simple cycle of length `2^k + 1` (`2 ≤ k`) visits an ODD number of triangle-free vertices
(hence at least one triangle-free vertex!). -/
theorem r6_pow2_plus1_odd_trifree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (noDyadic : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {k : ℕ} (hk : 2 ≤ k) {w : V} (c : G.Walk w w) (hc : c.IsCycle) (hclen : c.length = 2 ^ k + 1) :
    Odd (Finset.univ.filter (fun i : Fin c.length =>
      ∀ x y, G.Adj (c.getVert i.val) x → G.Adj (c.getVert i.val) y → ¬ G.Adj x y)).card := by
  have hL5 : 5 ≤ c.length := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hno_chord : ∀ i : ℕ, i < c.length → ¬ G.Adj (c.getVert i) (c.getVert ((i + 2) % c.length)) := by
    intro i hi hch
    obtain ⟨u, c', hc', hlen'⟩ := cycle_shortcut_of_chord c hc (by omega) i hi hch
    exact noDyadic ⟨k, u, c', hk, hc', by omega⟩
  let inTri : Fin c.length → Prop := fun i =>
    ∃ x y, G.Adj (c.getVert i.val) x ∧ G.Adj (c.getVert i.val) y ∧ G.Adj x y
  let S : Finset (Fin c.length) := Finset.univ.filter inTri
  let U : Finset (Fin c.length) := Finset.univ.filter (fun i =>
    ∀ x y, G.Adj (c.getVert i.val) x → G.Adj (c.getVert i.val) y → ¬ G.Adj x y)
  have hSU_card : S.card + U.card = c.length := by
    have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun i hiS hiU => by
      obtain ⟨x, y, h1, h2, h3⟩ := (Finset.mem_filter.mp hiS).2
      exact (Finset.mem_filter.mp hiU).2 x y h1 h2 h3
    have hunion : S ∪ U = Finset.univ := by
      ext i; simp only [S, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, inTri]
      by_cases h : ∃ x y, G.Adj (c.getVert i.val) x ∧ G.Adj (c.getVert i.val) y ∧ G.Adj x y
      · exact Or.inl h
      · push Not at h; exact Or.inr h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let nxt : Fin c.length → Fin c.length := fun i => ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  let prv : Fin c.length → Fin c.length := fun i => ⟨(i.val + c.length - 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have hnxt_prv : ∀ i : Fin c.length, prv (nxt i) = i := fun i => by
    ext; change ((i.val + 1) % c.length + c.length - 1) % c.length = i.val
    have hi := i.isLt
    by_cases h : i.val + 1 < c.length
    · rw [Nat.mod_eq_of_lt h]
      have : i.val + 1 + c.length - 1 = i.val + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = c.length := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hprv_nxt : ∀ i : Fin c.length, nxt (prv i) = i := fun i => by
    ext; change ((i.val + c.length - 1) % c.length + 1) % c.length = i.val
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
      have hsum : c.length - 1 + 1 = c.length := by omega
      rw [hsum, Nat.mod_self]
    · have hmod : (i.val + c.length - 1) % c.length = i.val - 1 := by
        have h1 : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  have hadj_nxt : ∀ i : Fin c.length, G.Adj (c.getVert i.val) (c.getVert (nxt i).val) := fun i => by
    have h := cycle_adj_mod c (by omega) i.val
    rwa [Nat.mod_eq_of_lt i.isLt] at h
  have hadj_prv : ∀ i : Fin c.length, G.Adj (c.getVert i.val) (c.getVert (prv i).val) := fun i => by
    have h := hadj_nxt (prv i)
    rw [hprv_nxt i] at h
    exact h.symm
  have hprv_ne_nxt : ∀ i : Fin c.length, c.getVert (prv i).val ≠ c.getVert (nxt i).val := fun i h => by
    have h1 := cycle_getVert_inj c hc (prv i).isLt (nxt i).isLt h
    have hi := i.isLt
    change (i.val + c.length - 1) % c.length = (i.val + 1) % c.length at h1
    by_cases h0 : i.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · by_cases hl : i.val + 1 = c.length
      · have hmod : (i.val + c.length - 1) % c.length = i.val - 1 := by
          have : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, hl, Nat.mod_self] at h1; omega
      · have hmod : (i.val + c.length - 1) % c.length = i.val - 1 := by
          have : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hno_prv_nxt : ∀ i : Fin c.length, ¬ G.Adj (c.getVert (prv i).val) (c.getVert (nxt i).val) := by
    intro i hadj
    have h2 : ((prv i).val + 2) % c.length = (nxt i).val := by
      have h1 : nxt (nxt (prv i)) = nxt i := congrArg nxt (hprv_nxt i)
      have hval : (((prv i).val + 1) % c.length + 1) % c.length = (nxt i).val := congrArg Fin.val h1
      have hadd : (((prv i).val + 1) % c.length + 1) % c.length = ((prv i).val + 2) % c.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact hadd.symm.trans hval
    rw [← h2] at hadj
    exact hno_chord (prv i).val (prv i).isLt hadj
  have htri_edge : ∀ i ∈ S,
      (∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z) ↔
      ¬ (∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (prv i).val) z) := by
    intro i hiS
    obtain ⟨x, y, hix, hiy, hxy⟩ := (Finset.mem_filter.mp hiS).2
    obtain ⟨a', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNa, _, _, hno_com⟩ :=
      r6_tri_ext_neighbors hdeg hC4 hix hxy hiy.symm
    have hnxt_or := hNa _ (hadj_nxt i)
    have hprv_or := hNa _ (hadj_prv i)
    constructor
    · rintro ⟨z, hiz, hnz⟩ ⟨z', hiz', hpz'⟩
      have hnxt_ne : c.getVert (nxt i).val ≠ a' := fun h => hno_com z hiz (h ▸ hnz)
      have hprv_ne : c.getVert (prv i).val ≠ a' := fun h => hno_com z' hiz' (h ▸ hpz')
      rcases hnxt_or with hn1 | hn2 | hn3
      · rcases hprv_or with hp1 | hp2 | hp3
        · exact hprv_ne_nxt i (hp1.trans hn1.symm)
        · exact hno_prv_nxt i (hp2 ▸ hn1 ▸ hxy.symm)
        · exact hprv_ne hp3
      · rcases hprv_or with hp1 | hp2 | hp3
        · exact hno_prv_nxt i (hp1 ▸ hn2 ▸ hxy)
        · exact hprv_ne_nxt i (hp2.trans hn2.symm)
        · exact hprv_ne hp3
      · exact hnxt_ne hn3
    · intro hnot_prv
      have hprv_eq : c.getVert (prv i).val = a' := by
        rcases hprv_or with hp1 | hp2 | hp3
        · exact (hnot_prv ⟨y, hiy, hp1 ▸ hxy⟩).elim
        · exact (hnot_prv ⟨x, hix, hp2 ▸ hxy.symm⟩).elim
        · exact hp3
      rcases hnxt_or with hn1 | hn2 | hn3
      · exact ⟨y, hiy, hn1 ▸ hxy⟩
      · exact ⟨x, hix, hn2 ▸ hxy.symm⟩
      · exact (hprv_ne_nxt i (hprv_eq.trans hn3.symm)).elim
  let σ : Fin c.length → Fin c.length := fun i =>
    if ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z then nxt i else prv i
  have hS_even : Even S.card := by
    apply even_card_of_fpf_involution S σ
    · intro i hiS
      dsimp only [σ]
      by_cases h : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z
      · rw [if_pos h]
        obtain ⟨z, hiz, hnz⟩ := h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.getVert i.val, z, (hadj_nxt i).symm, hnz, hiz⟩
      · rw [if_neg h]
        have hp : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (prv i).val) z := by
          by_contra hnp; exact h ((htri_edge i hiS).mpr hnp)
        obtain ⟨z, hiz, hpz⟩ := hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.getVert i.val, z, (hadj_prv i).symm, hpz, hiz⟩
    · intro i hiS
      by_cases h : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z
      · have hσi : σ i = nxt i := by dsimp only [σ]; exact if_pos h
        rw [hσi]
        have hnxtS : nxt i ∈ S := by
          obtain ⟨z, hiz, hnz⟩ := h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.getVert i.val, z, (hadj_nxt i).symm, hnz, hiz⟩
        have hprv_at_nxt : ∃ z, G.Adj (c.getVert (nxt i).val) z ∧ G.Adj (c.getVert (prv (nxt i)).val) z := by
          rw [hnxt_prv i]; obtain ⟨z, hiz, hnz⟩ := h; exact ⟨z, hnz, hiz⟩
        have hnot_nxt2 : ¬ ∃ z, G.Adj (c.getVert (nxt i).val) z ∧ G.Adj (c.getVert (nxt (nxt i)).val) z :=
          fun h2 => (htri_edge (nxt i) hnxtS).mp h2 hprv_at_nxt
        dsimp only [σ]; rw [if_neg hnot_nxt2, hnxt_prv i]
      · have hσi : σ i = prv i := by dsimp only [σ]; exact if_neg h
        rw [hσi]
        have hp : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (prv i).val) z := by
          by_contra hnp; exact h ((htri_edge i hiS).mpr hnp)
        have hnxt_at_prv : ∃ z, G.Adj (c.getVert (prv i).val) z ∧ G.Adj (c.getVert (nxt (prv i)).val) z := by
          rw [hprv_nxt i]; obtain ⟨z, hiz, hpz⟩ := hp; exact ⟨z, hpz, hiz⟩
        dsimp only [σ]; rw [if_pos hnxt_at_prv, hprv_nxt i]
    · intro i _
      dsimp only [σ]
      by_cases h : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z
      · rw [if_pos h]
        intro heq; exact (hadj_nxt i).ne (congrArg (fun j : Fin c.length => c.getVert j.val) heq).symm
      · rw [if_neg h]
        intro heq; exact (hadj_prv i).ne (congrArg (fun j : Fin c.length => c.getVert j.val) heq).symm
  obtain ⟨m, hm⟩ := hS_even
  have hev_pow : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  obtain ⟨r, hr⟩ := hev_pow
  change Odd U.card
  exact ⟨r - m, by omega⟩

/-- Complete Claw-Free Elimination for `Erdos64.erdos_64.R6.H1`:
no claw-free cubic graph satisfies `R6.H1` without a `2^k`-cycle (`2 ≤ k`)! -/
theorem r6_not_claw_free {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (hnb : ¬ G.IsBipartite)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (hIdent : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k)
    (noDyadic : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∃ v₀ : V, ∀ x y, G.Adj v₀ x → G.Adj v₀ y → ¬ G.Adj x y := by
  by_contra hclaw
  push Not at hclaw
  have hne : Nonempty V := by
    by_contra h; rw [not_nonempty_iff] at h
    exact hnb ⟨⟨fun v => (IsEmpty.false v).elim, fun {v} => (IsEmpty.false v).elim⟩⟩
  obtain ⟨a⟩ := hne
  obtain ⟨b, c, hab, hac, hbc⟩ := hclaw a
  obtain ⟨a', _, _, haa', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hno_com⟩ :=
    r6_tri_ext_neighbors hdeg hC4 hab hbc hac.symm
  obtain ⟨k, p, hk, hp, hplen⟩ := hIdent a a' haa'.ne hno_com
  have h2 : 2 ≤ p.length := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  let cyc : G.Walk a' a' := Walk.cons haa'.symm p
  have hcyc : cyc.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp, ?_⟩
    intro hmem
    cases p with
    | nil => simp at h2
    | @cons _ z _ haz q =>
      simp only [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hqmem
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨hza', _⟩
        · exact haa'.ne rfl
        · subst hza'
          cases q with
          | nil => simp at h2
          | cons h1 q' =>
            have hnd := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 (Walk.end_mem_support q')
      · have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (Walk.snd_mem_support_of_mem_edges q (by rwa [Sym2.eq_swap] at hqmem))
  have hodd := r6_pow2_plus1_odd_trifree hdeg hC4 noDyadic hk cyc hcyc (by simp [cyc, hplen])
  have hpos : 0 < (Finset.univ.filter (fun i : Fin cyc.length =>
      ∀ x y, G.Adj (cyc.getVert i.val) x → G.Adj (cyc.getVert i.val) y → ¬ G.Adj x y)).card := by
    obtain ⟨m, hm⟩ := hodd; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨x, y, hx, hy, hxy⟩ := hclaw (cyc.getVert i.val)
  exact (Finset.mem_filter.mp hi).2 x y hx hy hxy

/-- Whenever an `R6.H1` graph contains a triangle, connectedness + `r6_not_claw_free` yields
a triangle `{a, b, c}` adjacent to a triangle-free vertex `u`. -/
theorem r6_tri_trifree_interface {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hntri : ∃ v₀ : V, ∀ x y, G.Adj v₀ x → G.Adj v₀ y → ¬ G.Adj x y) :
    ∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧
      (∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y) := by
  obtain ⟨a₀, b₀, c₀, h1, h2, h3⟩ := htri
  obtain ⟨v₀, hv₀⟩ := hntri
  obtain ⟨p⟩ := hconn a₀ v₀
  have aux : ∀ {s t : V} (q : G.Walk s t),
      (∃ x y, G.Adj s x ∧ G.Adj s y ∧ G.Adj x y) →
      (∀ x y, G.Adj t x → G.Adj t y → ¬ G.Adj x y) →
      ∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧
        (∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y) := by
    intro s t q hs ht
    induction q with
    | nil =>
      obtain ⟨x, y, h1, h2, h3⟩ := hs
      exact (ht x y h1 h2 h3).elim
    | @cons s w t hsw rest ih =>
      by_cases hw : ∃ x y, G.Adj w x ∧ G.Adj w y ∧ G.Adj x y
      · exact ih hw ht
      · push Not at hw
        obtain ⟨x, y, hsx, hsy, hxy⟩ := hs
        exact ⟨s, x, y, w, hsx, hxy, hsy.symm, hsw, hw⟩
  exact aux p ⟨b₀, c₀, h1, h3.symm, h2⟩ hv₀

/-- Adjacent-Triangle External Separation: if two vertex-disjoint triangles `{a, b, c}` and
`{d, e, f}` are joined by edge `a ~ d` in a `C4, C8`-free cubic graph, then the remaining
external neighbors `b', e'` have NO cross-edge and (when `b' ≠ e'`) NO common neighbor. -/
theorem r6_adj_tri_separated {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (noC8 : ∀ (w : V) (cy : G.Walk w w), cy.IsCycle → cy.length ≠ 8)
    {a b c d e f : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfd : G.Adj f d) (had : G.Adj a d)
    (hdb : d ≠ b) (hdc : d ≠ c) :
    ∀ b' e' : V, G.Adj b b' → b' ≠ a → b' ≠ c → G.Adj e e' → e' ≠ d → e' ≠ f →
      ¬ G.Adj b' e' ∧ (b' ≠ e' → ∀ z : V, G.Adj b' z → ¬ G.Adj e' z) := by
  obtain ⟨a', b1, c1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNa, hNb, hNc, hno_com_a⟩ :=
    r6_tri_ext_neighbors hdeg hC4 hab hbc hca
  have hd_eq : d = a' := by
    rcases hNa d had with rfl | rfl | rfl
    · exact (hdb rfl).elim
    · exact (hdc rfl).elim
    · rfl
  have hbe : b ≠ e := fun h => by subst h; exact hno_com_a b hab (hd_eq ▸ hde)
  have hbf : b ≠ f := fun h => by subst h; exact hno_com_a b hab (hd_eq ▸ hfd.symm)
  have hce : c ≠ e := fun h => by subst h; exact hno_com_a c hca.symm (hd_eq ▸ hde)
  have hcf : c ≠ f := fun h => by subst h; exact hno_com_a c hca.symm (hd_eq ▸ hfd.symm)
  have hae : a ≠ e := fun h => by
    subst h
    rcases r6_triangle_unique_at hdeg hC4 hab hca.symm hbc had hef hfd.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hdb rfl
    · exact hdc rfl
  have haf : a ≠ f := fun h => by
    subst h
    rcases r6_triangle_unique_at hdeg hC4 hab hca.symm hbc had hef.symm hde with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hdb rfl
    · exact hdc rfl
  obtain ⟨d', e1, f1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNd, hNe, _, hno_com_d⟩ :=
    r6_tri_ext_neighbors hdeg hC4 hde hef hfd
  have ha_eq : a = d' := by
    rcases hNd a had.symm with rfl | rfl | rfl
    · exact (hae rfl).elim
    · exact (haf rfl).elim
    · rfl
  intro b' e' hbb' hb'a hb'c hee' he'd he'f
  have hb'd : b' ≠ d := fun h => by subst h; exact hno_com_a b hab (hd_eq ▸ hbb'.symm)
  have hb'e : b' ≠ e := fun h => by subst h; exact hdb (hC4 a b' b d hae hab hbb'.symm had hde.symm).symm
  have hb'f : b' ≠ f := fun h => by subst h; exact hdb (hC4 a b' b d haf hab hbb'.symm had hfd).symm
  have he'a : e' ≠ a := fun h => by subst h; exact hno_com_d e hde (ha_eq ▸ hee'.symm)
  have he'b : e' ≠ b := fun h => by subst h; exact hae (hC4 d e' e a hdb hde hee'.symm had.symm hab.symm).symm
  have he'c : e' ≠ c := fun h => by subst h; exact hae (hC4 d e' e a hdc hde hee'.symm had.symm hca).symm
  have hb'b : b' ≠ b := hbb'.ne.symm
  have he'e : e' ≠ e := hee'.ne.symm
  have hcb'_nadj : ¬ G.Adj c b' := fun h =>
    hb'a (hC4 b c b' a hbc.ne hbb' h hab.symm hca)
  have hfe'_nadj : ¬ G.Adj f e' := fun h =>
    he'd (hC4 e f e' d hef.ne hee' h hde.symm hfd)
  constructor
  · intro hb'e'_adj
    have hb'e' : b' ≠ e' := hb'e'_adj.ne
    have hnd : ([a, c, b, b', e', e, f, d] : List V).Nodup := by
      simp [hca.ne.symm, hab.ne, hb'a.symm, he'a.symm, hae, haf, had.ne,
        hbc.ne.symm, hb'c.symm, he'c.symm, hce, hcf, hdc.symm,
        hb'b.symm, he'b.symm, hbe, hbf, hdb.symm,
        hb'e', hb'e, hb'f, hb'd, he'e, he'f, he'd, hef.ne, hde.ne.symm, hfd.ne]
    obtain ⟨w, cy, hcy, hlen⟩ := exists_cycle_of_nodup_ring (G := G) (a := a) (rest := [c, b, b', e', e, f, d])
      (by simp) hnd (by simp [hca.symm])
      (fun i hi => by
        have hi6 : i < 6 := by simp only [List.length_cons, List.length_nil] at hi; omega
        interval_cases i <;> simp [hbc.symm, hbb', hb'e'_adj, hee'.symm, hef, hfd])
      (by simp [had.symm])
    exact noC8 w cy hcy (by simpa using hlen)
  · intro hb'e' z hzb' hze'
    have hzb : z ≠ b := fun h => by
      subst h
      rcases hNb e' hze'.symm with rfl | rfl | rfl
      · exact he'a rfl
      · exact he'c rfl
      · rcases hNb b' hbb' with rfl | rfl | rfl
        · exact hb'a rfl
        · exact hb'c rfl
        · exact hb'e' rfl
    have hza : z ≠ a := fun h => by
      subst h
      rcases hNa b' hzb'.symm with rfl | rfl | rfl
      · exact hb'b rfl
      · exact hb'c rfl
      · exact hb'd hd_eq.symm
    have hzc : z ≠ c := fun h => by subst h; exact hcb'_nadj hzb'.symm
    have hzd : z ≠ d := fun h => by
      subst h
      rcases hNd b' hzb'.symm with rfl | rfl | rfl
      · exact hb'e rfl
      · exact hb'f rfl
      · exact hb'a ha_eq.symm
    have hze : z ≠ e := fun h => by
      subst h
      rcases hNe b' hzb'.symm with rfl | rfl | rfl
      · exact hb'd rfl
      · exact hb'f rfl
      · rcases hNe e' hee' with rfl | rfl | rfl
        · exact he'd rfl
        · exact he'f rfl
        · exact hb'e' rfl
    have hzf : z ≠ f := fun h => by subst h; exact hfe'_nadj hze'.symm
    have hzb'_ne : z ≠ b' := hzb'.ne.symm
    have hze'_ne : z ≠ e' := hze'.ne.symm
    have hnd : ([a, b, b', z, e', e, f, d] : List V).Nodup := by
      simp [hab.ne, hb'a.symm, hza.symm, he'a.symm, hae, haf, had.ne,
        hb'b.symm, hzb.symm, he'b.symm, hbe, hbf, hdb.symm,
        hzb'_ne.symm, hb'e', hb'e, hb'f, hb'd, hze'_ne, hze, hzf, hzd,
        he'e, he'f, he'd, hef.ne, hde.ne.symm, hfd.ne]
    obtain ⟨w, cy, hcy, hlen⟩ := exists_cycle_of_nodup_ring (G := G) (a := a) (rest := [b, b', z, e', e, f, d])
      (by simp) hnd (by simp [hab])
      (fun i hi => by
        have hi6 : i < 6 := by simp only [List.length_cons, List.length_nil] at hi; omega
        interval_cases i <;> simp [hbb', hzb', hze'.symm, hee'.symm, hef, hfd])
      (by simp [had.symm])
    exact noC8 w cy hcy (by simpa using hlen)

end R6Triangles

namespace R6Girth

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
theorem join_disjoint_paths {V : Type*} {G : SimpleGraph V} {x y : V}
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

/-- Shortest-path meeting lemma: two distinct vertices `u ≠ v` at equal distance `d` from `r`
yield internally vertex-disjoint shortest paths `p' : w → u` and `q' : w → v` of equal positive
length `d - i` from a common ancestor `w` at distance `i < d`, with every vertex on `p'` and `q'`
at distance `≤ d` from `r`. -/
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

/-- An edge between two vertices at equal distance `d` from `r` produces a simple odd cycle of
length `2 * (d - i) + 1` for some `i < d`. -/
theorem cycle_of_same_dist_adj {V : Type*} {G : SimpleGraph V}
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

/-- Two distinct vertices `u ≠ v` at equal distance `d` from `r` sharing a common neighbor `z`
with `d < G.dist r z` produce a simple even cycle of length `2 * (d - i + 1)` for some `i < d`. -/
theorem cycle_of_same_dist_common_nbr {V : Type*} {G : SimpleGraph V}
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

/-- Adjacent vertices differ in distance from `r` by at most `1`. -/
private theorem dist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} {r u v : V}
    (hru : G.Reachable r u) (huv : G.Adj u v) : G.dist r v ≤ G.dist r u + 1 := by
  obtain ⟨p, hplen⟩ := hru.exists_walk_length_eq_dist
  have hle := G.dist_le (p.concat huv)
  rw [Walk.length_concat, hplen] at hle
  exact hle

/-- In a connected graph, `G.dist r v = 0 ↔ v = r`. -/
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

/-- In a connected graph, `G.dist r v = 1 ↔ G.Adj r v`. -/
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

/-- In a connected graph, any vertex at positive distance `d` from `r` has a neighbor at distance
`d - 1`. -/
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

/-- Every connected non-bipartite graph contains a simple odd cycle. -/
theorem exists_odd_cycle_of_not_bipartite {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hnbip : ¬ G.IsBipartite) :
    ∃ (m : ℕ) (w : V) (c : G.Walk w w), 1 ≤ m ∧ c.IsCycle ∧ c.length = 2 * m + 1 := by
  obtain ⟨r⟩ := hconn.nonempty
  have hbad : ¬ ∀ {u v : V}, G.Adj u v →
      (⟨G.dist r u % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) ≠
      ⟨G.dist r v % 2, Nat.mod_lt _ (by omega)⟩ := by
    intro hvalid
    exact hnbip ⟨SimpleGraph.Coloring.mk (fun v => ⟨G.dist r v % 2, Nat.mod_lt _ (by omega)⟩)
      (fun hadj => hvalid hadj)⟩
  push Not at hbad
  obtain ⟨u, v, huv, hpar⟩ := hbad
  have hmod : G.dist r u % 2 = G.dist r v % 2 := congrArg Fin.val hpar
  have hle1 : G.dist r v ≤ G.dist r u + 1 := dist_le_add_one_of_adj (hconn r u) huv
  have hle2 : G.dist r u ≤ G.dist r v + 1 := dist_le_add_one_of_adj (hconn r v) huv.symm
  have hdist : G.dist r u = G.dist r v := by omega
  obtain ⟨w, c, i, hc, hi_lt, hclen⟩ :=
    cycle_of_same_dist_adj (hconn r u) (hconn r v) huv hdist
  exact ⟨G.dist r u - i, w, c, by omega, hc, hclen⟩

/-- Every connected non-bipartite graph has a shortest simple odd cycle `C_{2m+1}` (`1 ≤ m`). -/
theorem exists_shortest_odd_cycle_of_not_bipartite {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hnbip : ¬ G.IsBipartite) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 2 * m + 1) ∧
      (∀ k : ℕ, 1 ≤ k → k < m → ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 2 * k + 1) := by
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 2 * m + 1 := by
    obtain ⟨m, w, c, hm, hc, hlen⟩ := exists_odd_cycle_of_not_bipartite hconn hnbip
    exact ⟨m, hm, w, c, hc, hlen⟩
  let m := Nat.find hex
  obtain ⟨hm1, hcm⟩ := Nat.find_spec hex
  exact ⟨m, hm1, hcm, fun k hk1 hkm hck => Nat.find_min hex hkm ⟨hk1, hck⟩⟩

/-- In a cubic connected graph of girth `≥ 2*d + 1`, the distance layers `L k = {v | dist r v = k}`
for `1 ≤ k ≤ d` have exact size `3 * 2 ^ (k - 1)`, and every vertex in `L k` (`1 ≤ k ≤ d`) has a
unique neighbor in `L (k - 1)` and (for `k < d`) zero neighbors in `L k` and two in `L (k + 1)`. -/
theorem cubic_moore_layers {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3) (hconn : G.Connected) {d : ℕ}
    (hgirth : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) (r : V) :
    (∀ k, 1 ≤ k → k ≤ d →
      (Finset.univ.filter (fun v => G.dist r v = k)).card = 3 * 2 ^ (k - 1)) ∧
    (∀ k, 1 ≤ k → k ≤ d → ∀ v, G.dist r v = k →
      (G.neighborFinset v ∩ Finset.univ.filter (fun u => G.dist r u = k - 1)).card = 1) := by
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
    have hge := hgirth w c hc
    omega
  have hno_same : ∀ k, 1 ≤ k → k < d → ∀ u, G.dist r u = k →
      G.neighborFinset u ∩ L k = ∅ := by
    intro k hk1 hkd u hdu
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [L, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hv
    obtain ⟨w, c, i, hc, _, hclen⟩ :=
      cycle_of_same_dist_adj (hconn r u) (hconn r v) hv.1 (by omega)
    have hge := hgirth w c hc
    omega
  have hchild_card : ∀ k, 1 ≤ k → k < d → ∀ u, G.dist r u = k →
      (G.neighborFinset u ∩ L (k + 1)).card = 2 := by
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
    have hdeg : (G.neighborFinset u).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg u
    have hpar := huniq_parent k hk1 (by omega) u hdu
    omega
  have hlayer_card : ∀ k, 1 ≤ k → k ≤ d → (L k).card = 3 * 2 ^ (k - 1) := by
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
        rw [hL1, SimpleGraph.card_neighborFinset_eq_degree, hreg r]
        norm_num
      | succ j =>
        have hm1 : 1 ≤ j + 1 := by omega
        have hmltd : j + 1 < d := by omega
        have hih := ih hm1 (by omega)
        -- Double count edges between `L (j + 1)` and `L (j + 2)`.
        have hdc : ∑ u ∈ L (j + 1), (G.neighborFinset u ∩ L (j + 2)).card =
            ∑ v ∈ L (j + 2), (G.neighborFinset v ∩ L (j + 1)).card := by
          trans ∑ u ∈ L (j + 1), ∑ v ∈ L (j + 2), if G.Adj u v then 1 else 0
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext v
            simp only [mem_inter, mem_neighborFinset, mem_filter, and_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext u
            simp only [mem_inter, mem_neighborFinset, mem_filter, SimpleGraph.adj_comm, and_comm]
        have hlhs : ∑ u ∈ L (j + 1), (G.neighborFinset u ∩ L (j + 2)).card =
            2 * (L (j + 1)).card := by
          have hcongr : ∑ u ∈ L (j + 1), (G.neighborFinset u ∩ L (j + 2)).card =
              ∑ _u ∈ L (j + 1), 2 :=
            Finset.sum_congr rfl (fun u hu =>
              hchild_card (j + 1) hm1 hmltd u (Finset.mem_filter.mp hu).2)
          rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
        have hrhs : ∑ v ∈ L (j + 2), (G.neighborFinset v ∩ L (j + 1)).card = (L (j + 2)).card := by
          have hcongr : ∑ v ∈ L (j + 2), (G.neighborFinset v ∩ L (j + 1)).card =
              ∑ _v ∈ L (j + 2), 1 :=
            Finset.sum_congr rfl (fun v hv =>
              huniq_parent (j + 2) (by omega) hmd v (Finset.mem_filter.mp hv).2)
          rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hlhs, hrhs] at hdc
        rw [← hdc, hih]
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        simp only [Nat.add_sub_cancel] at hpow ⊢
        omega
  exact ⟨hlayer_card, huniq_parent⟩

/-- Unified Moore tree lower bound: every connected cubic graph of girth `≥ 2*d + 1` has
at least `1 + 3 * (2 ^ d - 1)` vertices (`d=3 ⇒ 22`, `d=4 ⇒ 46`, `d=5 ⇒ 94`, `d=8 ⇒ 766`). -/
theorem cubic_moore_tree_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3) (hconn : G.Connected) {d : ℕ}
    (hgirth : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) :
    1 + 3 * (2 ^ d - 1) ≤ Fintype.card V := by
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨hlayer_card, _⟩ := cubic_moore_layers hreg hconn hgirth r
  let L : ℕ → Finset V := fun k => Finset.univ.filter (fun v => G.dist r v = k)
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
  have hsum : ∑ k ∈ Finset.range (d + 1), (L k).card = 1 + 3 * (2 ^ d - 1) := by
    have hsplit : ∑ k ∈ Finset.range (d + 1), (L k).card =
        (L 0).card + ∑ j ∈ Finset.range d, (L (j + 1)).card := by
      rw [Finset.sum_range_succ']
      omega
    rw [hsplit, hL0]
    have hgeom : ∀ n : ℕ, (∀ j < n, (L (j + 1)).card = 3 * 2 ^ j) →
        ∑ j ∈ Finset.range n, (L (j + 1)).card = 3 * (2 ^ n - 1) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro h
        rw [Finset.sum_range_succ, ih (fun j hj => h j (by omega)), h m (by omega)]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        omega
    rw [hgeom d (fun j hj => by simpa using hlayer_card (j + 1) (by omega) (by omega))]
  omega

/-- Every nonempty vertex subset `R` with minimum induced degree `≥ 2` contains a simple cycle
whose vertices all lie in `R`. -/
private theorem min_deg_two_has_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {R : Finset V} (hne : R.Nonempty)
    (hdeg : ∀ w ∈ R, 2 ≤ (G.neighborFinset w ∩ R).card) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ ∀ x ∈ c.support, x ∈ R := by
  let S : Finset ℕ := (Finset.range (R.card + 1)).filter
    (fun n => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n ∧ ∀ x ∈ p.support, x ∈ R)
  have hS_ne : S.Nonempty := by
    obtain ⟨w0, hw0⟩ := hne
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      w0, w0, Walk.nil, Walk.IsPath.nil, rfl, fun x hx => ?_⟩⟩
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hw0
  let L := S.max' hS_ne
  have hL_mem := Finset.max'_mem S hS_ne
  obtain ⟨u, v, p, hp, hplen, hpR⟩ := (Finset.mem_filter.mp hL_mem).2
  have hvR : v ∈ R := hpR v p.end_mem_support
  -- Every neighbor of `v` in `R` must already lie in `p.support` (by maximality of `L`).
  have hnbr_on_p : ∀ y ∈ G.neighborFinset v ∩ R, y ∈ p.support := by
    intro y hy
    by_contra hnot
    have hvy : G.Adj v y := (mem_neighborFinset G v y).mp (mem_inter.mp hy).1
    have hyR : y ∈ R := (mem_inter.mp hy).2
    let p' : G.Walk u y := p.concat hvy
    have hp' : p'.IsPath := hp.concat hnot hvy
    have hp'R : ∀ x ∈ p'.support, x ∈ R := by
      intro x hx
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hxp | rfl
      · exact hpR x hxp
      · exact hyR
    have hp'len_lt : p'.length < R.card + 1 := by
      have hsub : p'.support.toFinset ⊆ R := fun x hx => hp'R x (List.mem_toFinset.mp hx)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hp'.support_nodup, p'.length_support] at hcard
      omega
    have hmemS : L + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Walk.length_concat, hplen] at hp'len_lt; exact hp'len_lt),
       u, y, p', hp', by rw [Walk.length_concat, hplen], hp'R⟩
    have hle := Finset.le_max' S (L + 1) hmemS
    omega
  -- `v` has ≥ 2 neighbors in `R`, so at least one is distinct from `p.getVert (L - 1)`.
  have h2 := hdeg v hvR
  have hex_y : ∃ y ∈ G.neighborFinset v ∩ R, y ≠ p.getVert (L - 1) := by
    by_contra hall
    push Not at hall
    have hsub : G.neighborFinset v ∩ R ⊆ {p.getVert (L - 1)} :=
      fun y hy => Finset.mem_singleton.mpr (hall y hy)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  obtain ⟨y, hy, hy_ne_prev⟩ := hex_y
  have hvy : G.Adj v y := (mem_neighborFinset G v y).mp (mem_inter.mp hy).1
  obtain ⟨k, hky, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hnbr_on_p y hy)
  have hk_ne_L : k ≠ L := by
    intro h
    dsimp only [L] at h
    rw [h, ← hplen, p.getVert_length] at hky
    exact hvy.ne hky
  have hk_ne_prev : k ≠ L - 1 := by
    intro h
    rw [h] at hky
    exact hy_ne_prev hky.symm
  have hk_lt : k + 2 ≤ p.length := by omega
  let q : G.Walk y v := (p.drop k).copy hky rfl
  have hq_path : q.IsPath := (Walk.isPath_copy ..).mpr (hp.drop k)
  have hq_len : q.length = p.length - k := by simp [q, Walk.length_copy, Walk.drop_length]
  let c : G.Walk v v := Walk.cons hvy q
  refine ⟨v, c, ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simpa [c] using hq_path, by simp [c, hq_len]; omega⟩
  · intro x hx
    simp only [c, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact hvR
    · rw [Walk.support_copy] at hxq
      obtain ⟨b, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hxq
      rw [Walk.drop_getVert]
      exact hpR _ (p.getVert_mem_support _)

/-- Every finite cubic graph has an even number of vertices. -/
private theorem even_card_of_cubic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [hreg, mul_comm]
  rw [h3] at hsum
  exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩

/-- Purely analytic girth-7 no-`C_8` lower bound: every connected cubic graph of girth `≥ 7`
with no `8`-cycle has at least `32` vertices. -/
theorem cubic_girth7_no_c8_ge_32 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3) (hconn : G.Connected)
    (hg7 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8) :
    32 ≤ Fintype.card V := by
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨hlayer_card, huniq_parent⟩ :=
    cubic_moore_layers hreg hconn (d := 3) (by simpa using hg7) r
  let L : ℕ → Finset V := fun k => Finset.univ.filter (fun v => G.dist r v = k)
  let B : Finset V := Finset.univ.filter (fun v => G.dist r v ≤ 3)
  let R : Finset V := Finset.univ.filter (fun v => 4 ≤ G.dist r v)
  have hB_card : B.card = 22 := by
    have hBU : B = (Finset.range 4).biUnion L := by
      ext v
      simp only [B, L, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
      exact ⟨fun h => ⟨G.dist r v, by omega, rfl⟩, fun ⟨k, hk, h⟩ => by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range 4 : Set ℕ) L := by
      intro a _ b _ hab
      change Disjoint (L a) (L b)
      rw [Finset.disjoint_left]
      intro v hva hvb
      simp only [L, mem_filter, mem_univ, true_and] at hva hvb
      exact hab (hva.symm.trans hvb)
    rw [hBU, Finset.card_biUnion hdisj, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hL0 : (L 0).card = 1 := by
      have h0 : L 0 = {r} := by
        ext v; simp only [L, mem_filter, mem_univ, true_and, mem_singleton]
        exact dist_eq_zero_iff_connected hconn r v
      rw [h0, Finset.card_singleton]
    have hL1 : (L 1).card = 3 := by
      simpa only [Nat.sub_self, pow_zero, mul_one] using hlayer_card 1 (by omega) (by omega)
    have hL2 : (L 2).card = 6 := by
      simpa only [Nat.reduceSub, pow_one, Nat.reduceMul] using hlayer_card 2 (by omega) (by omega)
    have hL3 : (L 3).card = 12 := by
      simpa only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using hlayer_card 3 (by omega) (by omega)
    omega
  have hBR_sum : B.card + R.card = Fintype.card V := by
    have hdisj : Disjoint B R := by
      rw [Finset.disjoint_left]
      intro v hvB hvR
      simp only [B, R, mem_filter, mem_univ, true_and] at hvB hvR
      omega
    have hunion : B ∪ R = Finset.univ := by
      ext v
      simp only [B, R, mem_union, mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have heven := even_card_of_cubic hreg
  -- Key step 1: every vertex `w ∈ R` has at most 1 neighbor in `B`, hence ≥ 2 neighbors in `R`.
  have hdegR : ∀ w ∈ R, 2 ≤ (G.neighborFinset w ∩ R).card := by
    intro w hwR
    have hdw : 4 ≤ G.dist r w := (mem_filter.mp hwR).2
    have hle1 : (G.neighborFinset w ∩ B).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      simp only [B, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and] at hu hv
      have hdu3 : G.dist r u = 3 := by
        have := dist_le_add_one_of_adj (hconn r u) hu.1.symm; omega
      have hdv3 : G.dist r v = 3 := by
        have := dist_le_add_one_of_adj (hconn r v) hv.1.symm; omega
      have hdw4 : G.dist r w = 4 := by
        have := dist_le_add_one_of_adj (hconn r u) hu.1.symm; omega
      by_contra huv
      obtain ⟨x, c, i, hc, hi_lt, hclen⟩ := cycle_of_same_dist_common_nbr (hconn r u) (hconn r v)
        huv (by omega) hu.1.symm hv.1.symm (by omega)
      have hge := hg7 x c hc
      have hne := hno8 x c hc
      omega
    have hsplit : G.neighborFinset w = (G.neighborFinset w ∩ B) ∪ (G.neighborFinset w ∩ R) := by
      ext x
      simp only [B, R, mem_union, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
      constructor
      · intro h; by_cases hx : G.dist r x ≤ 3
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (G.neighborFinset w ∩ B) (G.neighborFinset w ∩ R) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [B, R, mem_inter, mem_filter, mem_univ, true_and] at hx1 hx2
      omega
    have hcard := congrArg Finset.card hsplit
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w,
      Finset.card_union_of_disjoint hdisj] at hcard
    omega
  -- Key step 2: show `9 ≤ R.card` (hence `10 ≤ R.card` by parity, so `32 ≤ |V|`).
  suffices hR9 : 9 ≤ R.card by
    rcases heven with ⟨k, hk⟩
    omega
  by_contra hlt9
  push Not at hlt9
  by_cases hRne : R.Nonempty
  · -- Case `1 ≤ R.card ≤ 8`: `R` contains a cycle `c` of length `≥ 7` and `≠ 8`, so `c.length = 7`
    -- and `R.card = 8` (since `R.card` is even). The 8th vertex `x ∈ R \ C` has ≥ 2 neighbors on `C`,
    -- creating a cycle of length `≤ 5`!
    obtain ⟨w0, c, hc, hcR⟩ := min_deg_two_has_cycle hRne hdegR
    have hclen7 : 7 ≤ c.length := hg7 w0 c hc
    have hclen_ne8 : c.length ≠ 8 := hno8 w0 c hc
    let Cset : Finset V := c.support.tail.toFinset
    have hCsub : Cset ⊆ R := fun x hx =>
      hcR x (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
    have hCcard : Cset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support]
      omega
    have hC_le_R : Cset.card ≤ R.card := Finset.card_le_card hCsub
    have hclen_eq7 : c.length = 7 := by omega
    have hRcard_eq8 : R.card = 8 := by
      rcases heven with ⟨k, hk⟩; omega
    have hdiff_card : (R \ Cset).card = 1 := by
      rw [Finset.card_sdiff_of_subset hCsub, hRcard_eq8, hCcard, hclen_eq7]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hx_mem : x ∈ R \ Cset := hx_eq ▸ Finset.mem_singleton_self x
    have hxR : x ∈ R := (Finset.mem_sdiff.mp hx_mem).1
    have hx_notC : x ∉ Cset := (Finset.mem_sdiff.mp hx_mem).2
    have hxnbr_sub : G.neighborFinset x ∩ R ⊆ Cset := by
      intro y hy
      have hxy : G.Adj x y := (mem_neighborFinset G x y).mp (mem_inter.mp hy).1
      have hyR : y ∈ R := (mem_inter.mp hy).2
      by_contra hnot
      have hy_diff : y ∈ R \ Cset := Finset.mem_sdiff.mpr ⟨hyR, hnot⟩
      rw [hx_eq, Finset.mem_singleton] at hy_diff
      exact hxy.ne hy_diff.symm
    have h2 : 2 ≤ (G.neighborFinset x ∩ R).card := hdegR x hxR
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset x ∩ R).card)
    have huC : u ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp (hxnbr_sub hu))
    have hvC : v ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp (hxnbr_sub hv))
    have hxu : G.Adj x u := (mem_neighborFinset G x u).mp (mem_inter.mp hu).1
    have hxv : G.Adj x v := (mem_neighborFinset G x v).mp (mem_inter.mp hv).1
    -- Express `u = c.getVert a` and `v = c.getVert b` with `a, b < 7`, `a ≠ b`.
    have get_lt7 : ∀ y ∈ c.support, ∃ i < 7, c.getVert i = y := by
      intro y hy
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      by_cases hi7 : i = 7
      · exact ⟨0, by omega, by rw [hi7, ← hclen_eq7, c.getVert_length, c.getVert_zero]⟩
      · exact ⟨i, by omega, rfl⟩
    obtain ⟨a, ha7, rfl⟩ := get_lt7 u huC
    obtain ⟨b, hb7, rfl⟩ := get_lt7 v hvC
    have hab : a ≠ b := fun h => huv (by rw [h])
    -- Choose the shorter arc of length `d ∈ {1, 2, 3}` along the 7-cycle between `a` and `b`.
    let d_ab : ℕ := (b + 7 - a) % 7
    have hd_pos : 1 ≤ d_ab := by dsimp [d_ab]; omega
    have hd_le6 : d_ab ≤ 6 := by dsimp [d_ab]; omega
    -- Either `d_ab ≤ 3` (start at `a`, step `d_ab` times to `b`) or `7 - d_ab ≤ 3` (start at `b`, step `7 - d_ab` times to `a`).
    have hshort : ∃ (s d : ℕ), s < 7 ∧ 1 ≤ d ∧ d ≤ 3 ∧
        G.Adj x (c.getVert s) ∧ G.Adj x (c.getVert ((s + d) % 7)) := by
      by_cases hd3 : d_ab ≤ 3
      · refine ⟨a, d_ab, ha7, hd_pos, hd3, hxu, ?_⟩
        have hmod : (a + d_ab) % 7 = b := by dsimp [d_ab]; omega
        rwa [hmod]
      · refine ⟨b, 7 - d_ab, hb7, by omega, by omega, hxv, ?_⟩
        have hmod : (b + (7 - d_ab)) % 7 = a := by dsimp [d_ab]; omega
        rwa [hmod]
    obtain ⟨s, d, hs7, hd1, hd3, hxs, hxt⟩ := hshort
    -- Build the simple cycle `x - c[s] - c[s+1] - ... - c[s+d] - x` of length `d + 2 ≤ 5`.
    let arc : List V := (List.range (d + 1)).map (fun j => c.getVert ((s + j) % 7))
    have hx_not_cv : ∀ j < 7, x ≠ c.getVert j := by
      intro j hj hxj
      have hmem : c.getVert j ∈ Cset := by
        rw [List.mem_toFinset]
        by_cases hj0 : j = 0
        · subst hj0
          have h07 : c.getVert 0 = c.getVert 7 := by
            rw [c.getVert_zero, ← hclen_eq7, c.getVert_length]
          have htail : c.support.tail[6]'(by rw [List.length_tail, c.length_support, hclen_eq7]; omega) =
              c.getVert 7 := by
            rw [List.getElem_tail]
            exact walk_getElem_support c 7 (by rw [c.length_support, hclen_eq7]; omega)
          rw [h07, ← htail]
          exact List.getElem_mem _
        · have htail : c.support.tail[j - 1]'(by rw [List.length_tail, c.length_support, hclen_eq7]; omega) =
              c.getVert j := by
            rw [List.getElem_tail]
            have hsup := walk_getElem_support c (j - 1 + 1) (by rw [c.length_support, hclen_eq7]; omega)
            have hjeq : j - 1 + 1 = j := by omega
            exact hsup.trans (congrArg c.getVert hjeq)
          rw [← htail]
          exact List.getElem_mem _
      exact hx_notC (hxj ▸ hmem)
    have harc_len : arc.length = d + 1 := by simp [arc]
    have hnd : (x :: arc).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [arc, List.mem_map, List.mem_range, not_exists, not_and]
        intro j _ hxj
        exact hx_not_cv ((s + j) % 7) (Nat.mod_lt _ (by omega)) hxj.symm
      · rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro i hi j hj heq
        rw [List.mem_range] at hi hj
        have hmod := cycle_getVert_inj c hc (by rw [hclen_eq7]; exact Nat.mod_lt _ (by omega))
          (by rw [hclen_eq7]; exact Nat.mod_lt _ (by omega)) heq
        omega
    obtain ⟨w1, c1, hc1, hc1len⟩ := exists_cycle_of_nodup_ring (a := x) (rest := arc)
      (by omega) hnd
      (fun hne => by
        have hhead : arc.head hne = c.getVert s := by
          have : arc = c.getVert (s % 7) ::
              (List.range d).map (fun j => c.getVert ((s + (j + 1)) % 7)) := by
            simp [arc, List.range_succ_eq_map, List.map_map, Function.comp_def]
          simp [this, Nat.mod_eq_of_lt hs7]
        rw [hhead]; exact hxs)
      (fun i hi => by
        simp only [arc, List.getElem_map, List.getElem_range]
        have h := cycle_adj_mod c (by omega) (s + i)
        simpa [hclen_eq7, Nat.add_assoc] using h)
      (fun hne => by
        have hlast : arc.getLast hne = c.getVert ((s + d) % 7) := by
          rw [List.getLast_eq_getElem]
          simp [arc, harc_len]
        rw [hlast]; exact hxt.symm)
    have hge7 := hg7 w1 c1 hc1
    omega
  · -- Case `R = ∅` (`|V| = 22`): every vertex of `L 3` has degree 2 inside `L 3`!
    rw [Finset.not_nonempty_iff_eq_empty] at hRne
    have hL3_deg : ∀ u ∈ L 3, 2 ≤ (G.neighborFinset u ∩ L 3).card := by
      intro u hu
      have hdu : G.dist r u = 3 := (mem_filter.mp hu).2
      have hsub : G.neighborFinset u ⊆
          (G.neighborFinset u ∩ L 2) ∪ (G.neighborFinset u ∩ L 3) := by
        intro v hv
        have huv : G.Adj u v := (mem_neighborFinset G u v).mp hv
        have hge2 : 2 ≤ G.dist r v := by
          have := dist_le_add_one_of_adj (hconn r v) huv.symm; omega
        have hle3 : G.dist r v ≤ 3 := by
          by_contra h4
          have hvR : v ∈ R := mem_filter.mpr ⟨mem_univ v, by omega⟩
          rw [hRne] at hvR; exact Finset.notMem_empty v hvR
        simp only [L, mem_union, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
        by_cases h2 : G.dist r v = 2
        · exact Or.inl ⟨huv, h2⟩
        · exact Or.inr ⟨huv, by omega⟩
      have heq : G.neighborFinset u =
          (G.neighborFinset u ∩ L 2) ∪ (G.neighborFinset u ∩ L 3) :=
        Finset.Subset.antisymm hsub (Finset.union_subset inter_subset_left inter_subset_left)
      have hdisj : Disjoint (G.neighborFinset u ∩ L 2) (G.neighborFinset u ∩ L 3) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [L, mem_inter, mem_filter, mem_univ, true_and] at hv1 hv2; omega
      have hcard := congrArg Finset.card heq
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u,
        Finset.card_union_of_disjoint hdisj] at hcard
      have hpar : (G.neighborFinset u ∩ L 2).card = 1 :=
        huniq_parent 3 (by omega) (by omega) u hdu
      omega
    have hL3_card : (L 3).card = 12 := by
      simpa only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using hlayer_card 3 (by omega) (by omega)
    have hL3_ne : (L 3).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w0, c, hc, hcL3⟩ := min_deg_two_has_cycle hL3_ne hL3_deg
    have hLge7 : 7 ≤ c.length := hg7 w0 c hc
    have hLne8 : c.length ≠ 8 := hno8 w0 c hc
    have hLle12 : c.length ≤ 12 := by
      have hsub : c.support.tail.toFinset ⊆ L 3 :=
        fun x hx => hcL3 x (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support,
        hL3_card] at hle
      omega
    -- Define parent `p(u) ∈ L 2` and branch `b(u) ∈ L 1` for every `u ∈ L 3`.
    have hex_par : ∀ u : V, u ∈ L 3 → ∃ p ∈ L 2, G.Adj u p := by
      intro u hu
      have hdu : G.dist r u = 3 := (mem_filter.mp hu).2
      obtain ⟨p, hpu, hdp⟩ := exists_parent_of_dist_pos hconn (by omega : 1 ≤ G.dist r u)
      exact ⟨p, mem_filter.mpr ⟨mem_univ p, by omega⟩, hpu.symm⟩
    have hex_br : ∀ p : V, p ∈ L 2 → ∃ b ∈ L 1, G.Adj p b := by
      intro p hp
      have hdp : G.dist r p = 2 := (mem_filter.mp hp).2
      obtain ⟨b, hbp, hdb⟩ := exists_parent_of_dist_pos hconn (by omega : 1 ≤ G.dist r p)
      exact ⟨b, mem_filter.mpr ⟨mem_univ b, by omega⟩, hbp.symm⟩
    let v_of : ℕ → V := fun i => c.getVert (i % c.length)
    have hv_in_L3 : ∀ i, v_of i ∈ L 3 := fun i => hcL3 _ (c.getVert_mem_support _)
    have hv_dist : ∀ i, G.dist r (v_of i) = 3 := fun i => (mem_filter.mp (hv_in_L3 i)).2
    let p_of : ℕ → V := fun i => Classical.choose (hex_par (v_of i) (hv_in_L3 i))
    have hp_in_L2 : ∀ i, p_of i ∈ L 2 := fun i => (Classical.choose_spec (hex_par (v_of i) (hv_in_L3 i))).1
    have hp_dist : ∀ i, G.dist r (p_of i) = 2 := fun i => (mem_filter.mp (hp_in_L2 i)).2
    have hp_adj : ∀ i, G.Adj (v_of i) (p_of i) := fun i => (Classical.choose_spec (hex_par (v_of i) (hv_in_L3 i))).2
    let b_of : ℕ → V := fun i => Classical.choose (hex_br (p_of i) (hp_in_L2 i))
    have hb_in_L1 : ∀ i, b_of i ∈ L 1 := fun i => (Classical.choose_spec (hex_br (p_of i) (hp_in_L2 i))).1
    have hb_dist : ∀ i, G.dist r (b_of i) = 1 := fun i => (mem_filter.mp (hb_in_L1 i)).2
    have hb_adj : ∀ i, G.Adj (p_of i) (b_of i) := fun i => (Classical.choose_spec (hex_br (p_of i) (hp_in_L2 i))).2
    have hv_adj : ∀ i, G.Adj (v_of i) (v_of (i + 1)) := fun i => cycle_adj_mod c (by omega) i
    have hv_inj : ∀ i j, i % c.length ≠ j % c.length → v_of i ≠ v_of j := by
      intro i j hne heq
      exact hne (cycle_getVert_inj c hc (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq)
    have hmod_add_ne : ∀ (a k : ℕ), 0 < k → k < c.length → a % c.length ≠ (a + k) % c.length := by
      intro a k hk hkl heq
      have h1 : (a + k) % c.length = (a % c.length + k % c.length) % c.length := Nat.add_mod a k c.length
      have h2 : k % c.length = k := Nat.mod_eq_of_lt hkl
      have h3 : a % c.length < c.length := Nat.mod_lt a (by omega)
      rw [← heq, h2] at h1
      by_cases hsum : a % c.length + k < c.length
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have hlt2 : a % c.length + k - c.length < c.length := by omega
        have hsub : (a % c.length + k) % c.length = a % c.length + k - c.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
        rw [hsub] at h1; omega
    -- Step A: `b_of i ≠ b_of (i + 1)` (else `C_3` or `C_5`).
    have hb_ne1 : ∀ i, b_of i ≠ b_of (i + 1) := by
      intro i hbeq
      have hne01 : v_of i ≠ v_of (i + 1) := (hv_adj i).ne
      by_cases hpeq : p_of i = p_of (i + 1)
      · -- 3-cycle: `v_of i - v_of (i+1) - p_of i - v_of i`
        have hnd3 : ([v_of i, v_of (i + 1), p_of i] : List V).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨hne01, fun h => by have := hv_dist i; have := hp_dist i; rw [h] at *; omega⟩,
            fun h => by have := hv_dist (i + 1); have := hp_dist i; rw [h] at *; omega⟩
        obtain ⟨w1, c1, hc1, hc1len⟩ := exists_cycle_of_nodup_ring
          (a := v_of i) (rest := [v_of (i + 1), p_of i]) (by simp) hnd3
          (fun _ => hv_adj i)
          (fun j hj => by
            have hj0 : j = 0 := by simp at hj; omega
            subst hj0; simpa [hpeq] using hp_adj (i + 1))
          (fun _ => (hp_adj i).symm)
        have := hg7 w1 c1 hc1; simp at hc1len; omega
      · -- 5-cycle: `v_of i - v_of (i+1) - p_of (i+1) - b_of i - p_of i - v_of i`
        have hnd5 : ([v_of i, v_of (i + 1), p_of (i + 1), b_of i, p_of i] : List V).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨hne01,
            fun h => by have := hv_dist i; have := hp_dist (i + 1); rw [h] at *; omega,
            fun h => by have := hv_dist i; have := hb_dist i; rw [h] at *; omega,
            fun h => by have := hv_dist i; have := hp_dist i; rw [h] at *; omega⟩,
            ⟨fun h => by have := hv_dist (i + 1); have := hp_dist (i + 1); rw [h] at *; omega,
             fun h => by have := hv_dist (i + 1); have := hb_dist i; rw [h] at *; omega,
             fun h => by have := hv_dist (i + 1); have := hp_dist i; rw [h] at *; omega⟩,
            ⟨fun h => by have := hp_dist (i + 1); have := hb_dist i; rw [h] at *; omega,
             Ne.symm hpeq⟩,
            fun h => by have := hb_dist i; have := hp_dist i; rw [h] at *; omega⟩
        obtain ⟨w1, c1, hc1, hc1len⟩ := exists_cycle_of_nodup_ring
          (a := v_of i) (rest := [v_of (i + 1), p_of (i + 1), b_of i, p_of i]) (by simp) hnd5
          (fun _ => hv_adj i)
          (fun j hj => by
            simp only [List.length_cons, List.length_nil] at hj
            match j with
            | 0 => exact hp_adj (i + 1)
            | 1 => simpa [hbeq] using hb_adj (i + 1)
            | 2 => exact (hb_adj i).symm)
          (fun _ => (hp_adj i).symm)
        have := hg7 w1 c1 hc1; simp at hc1len; omega
    -- Step B: `b_of i ≠ b_of (i + 2)` (else `C_4` or `C_6`).
    have hb_ne2 : ∀ i, b_of i ≠ b_of (i + 2) := by
      intro i hbeq
      have h01 : v_of i ≠ v_of (i + 1) := (hv_adj i).ne
      have h12 : v_of (i + 1) ≠ v_of (i + 2) := (hv_adj (i + 1)).ne
      have h02 : v_of i ≠ v_of (i + 2) := hv_inj i (i + 2) (hmod_add_ne i 2 (by omega) (by omega))
      by_cases hpeq : p_of i = p_of (i + 2)
      · -- 4-cycle: `v_of i - v_of (i+1) - v_of (i+2) - p_of i - v_of i`
        have hnd4 : ([v_of i, v_of (i + 1), v_of (i + 2), p_of i] : List V).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨h01, h02, fun h => by have := hv_dist i; have := hp_dist i; rw [h] at *; omega⟩,
            ⟨h12, fun h => by have := hv_dist (i + 1); have := hp_dist i; rw [h] at *; omega⟩,
            fun h => by have := hv_dist (i + 2); have := hp_dist i; rw [h] at *; omega⟩
        obtain ⟨w1, c1, hc1, hc1len⟩ := exists_cycle_of_nodup_ring
          (a := v_of i) (rest := [v_of (i + 1), v_of (i + 2), p_of i]) (by simp) hnd4
          (fun _ => hv_adj i)
          (fun j hj => by
            simp only [List.length_cons, List.length_nil] at hj
            match j with
            | 0 => exact hv_adj (i + 1)
            | 1 => simpa [hpeq] using hp_adj (i + 2))
          (fun _ => (hp_adj i).symm)
        have := hg7 w1 c1 hc1; simp at hc1len; omega
      · -- 6-cycle: `v_of i - v_of (i+1) - v_of (i+2) - p_of (i+2) - b_of i - p_of i - v_of i`
        have hnd6 : ([v_of i, v_of (i + 1), v_of (i + 2), p_of (i + 2), b_of i, p_of i] : List V).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨h01, h02,
            fun h => by have := hv_dist i; have := hp_dist (i + 2); rw [h] at *; omega,
            fun h => by have := hv_dist i; have := hb_dist i; rw [h] at *; omega,
            fun h => by have := hv_dist i; have := hp_dist i; rw [h] at *; omega⟩,
            ⟨h12,
             fun h => by have := hv_dist (i + 1); have := hp_dist (i + 2); rw [h] at *; omega,
             fun h => by have := hv_dist (i + 1); have := hb_dist i; rw [h] at *; omega,
             fun h => by have := hv_dist (i + 1); have := hp_dist i; rw [h] at *; omega⟩,
            ⟨fun h => by have := hv_dist (i + 2); have := hp_dist (i + 2); rw [h] at *; omega,
             fun h => by have := hv_dist (i + 2); have := hb_dist i; rw [h] at *; omega,
             fun h => by have := hv_dist (i + 2); have := hp_dist i; rw [h] at *; omega⟩,
            ⟨fun h => by have := hp_dist (i + 2); have := hb_dist i; rw [h] at *; omega,
             Ne.symm hpeq⟩,
            fun h => by have := hb_dist i; have := hp_dist i; rw [h] at *; omega⟩
        obtain ⟨w1, c1, hc1, hc1len⟩ := exists_cycle_of_nodup_ring
          (a := v_of i) (rest := [v_of (i + 1), v_of (i + 2), p_of (i + 2), b_of i, p_of i])
          (by simp) hnd6
          (fun _ => hv_adj i)
          (fun j hj => by
            simp only [List.length_cons, List.length_nil] at hj
            match j with
            | 0 => exact hv_adj (i + 1)
            | 1 => exact hp_adj (i + 2)
            | 2 => simpa [hbeq] using hb_adj (i + 2)
            | 3 => exact (hb_adj i).symm)
          (fun _ => (hp_adj i).symm)
        have := hg7 w1 c1 hc1; simp at hc1len; omega
    -- Step C: Since `|L 1| = 3`, `b_of (i + 3) = b_of i` for all `i`, forcing `c.length ∈ {9, 12}`.
    have hL1_card : (L 1).card = 3 := by
      simpa only [Nat.sub_self, pow_zero, mul_one] using hlayer_card 1 (by omega) (by omega)
    have hb_per3 : ∀ i, b_of (i + 3) = b_of i := by
      intro i
      let T : Finset V := {b_of i, b_of (i + 1), b_of (i + 2)}
      have hT_sub : T ⊆ L 1 := by
        intro x hx
        simp only [T, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact hb_in_L1 _
      have hT_card : T.card = 3 := by
        have h01 := hb_ne1 i
        have h02 := hb_ne2 i
        have h12 := hb_ne1 (i + 1)
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      have hT_eq : T = L 1 := Finset.eq_of_subset_of_card_le hT_sub (by omega)
      have hmem : b_of (i + 3) ∈ T := hT_eq ▸ hb_in_L1 (i + 3)
      simp only [T, mem_insert, mem_singleton] at hmem
      have hne1 : b_of (i + 3) ≠ b_of (i + 1) := (hb_ne2 (i + 1)).symm
      have hne2 : b_of (i + 3) ≠ b_of (i + 2) := (hb_ne1 (i + 2)).symm
      rcases hmem with h | h | h
      · exact h
      · exact (hne1 h).elim
      · exact (hne2 h).elim
    have hb_mod : ∀ i j, i % c.length = j % c.length → b_of i = b_of j := by
      intro i j h
      dsimp only [b_of, p_of, v_of]
      simp only [h]
    have hb_03 : b_of 3 = b_of 0 := hb_per3 0
    have hb_06 : b_of 6 = b_of 0 := (hb_per3 3).trans hb_03
    have hb_09 : b_of 9 = b_of 0 := (hb_per3 6).trans hb_06
    have hL_9_or_12 : c.length = 9 ∨ c.length = 12 := by
      by_contra hneither
      have hcases : c.length = 7 ∨ c.length = 10 ∨ c.length = 11 := by omega
      rcases hcases with h7 | h10 | h11
      · have h92 : b_of 9 = b_of 2 := hb_mod 9 2 (by rw [h7])
        exact hb_ne2 0 (hb_09.symm.trans h92)
      · have h10_0 : b_of 10 = b_of 0 := hb_mod 10 0 (by rw [h10])
        exact hb_ne1 9 (hb_09.trans h10_0.symm)
      · have h11_0 : b_of 11 = b_of 0 := hb_mod 11 0 (by rw [h11])
        exact hb_ne2 9 (hb_09.trans h11_0.symm)
    -- Step D: `p_of i ≠ p_of (i + 3)` for all `i` (else `C_5`).
    have hp_ne3 : ∀ i, p_of i ≠ p_of (i + 3) := by
      intro i hpeq
      have h01 : v_of i ≠ v_of (i + 1) := hv_inj i (i + 1) (hmod_add_ne i 1 (by omega) (by omega))
      have h02 : v_of i ≠ v_of (i + 2) := hv_inj i (i + 2) (hmod_add_ne i 2 (by omega) (by omega))
      have h03 : v_of i ≠ v_of (i + 3) := hv_inj i (i + 3) (hmod_add_ne i 3 (by omega) (by omega))
      have h12 : v_of (i + 1) ≠ v_of (i + 2) :=
        hv_inj (i + 1) (i + 2) (hmod_add_ne (i + 1) 1 (by omega) (by omega))
      have h13 : v_of (i + 1) ≠ v_of (i + 3) :=
        hv_inj (i + 1) (i + 3) (by simpa [Nat.add_assoc] using hmod_add_ne (i + 1) 2 (by omega) (by omega))
      have h23 : v_of (i + 2) ≠ v_of (i + 3) :=
        hv_inj (i + 2) (i + 3) (hmod_add_ne (i + 2) 1 (by omega) (by omega))
      have hnd5 : ([v_of i, v_of (i + 1), v_of (i + 2), v_of (i + 3), p_of i] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨h01, h02, h03, fun h => by have := hv_dist i; have := hp_dist i; rw [h] at *; omega⟩,
          ⟨h12, h13, fun h => by have := hv_dist (i + 1); have := hp_dist i; rw [h] at *; omega⟩,
          ⟨h23, fun h => by have := hv_dist (i + 2); have := hp_dist i; rw [h] at *; omega⟩,
          fun h => by have := hv_dist (i + 3); have := hp_dist i; rw [h] at *; omega⟩
      obtain ⟨w1, c1, hc1, hc1len⟩ := exists_cycle_of_nodup_ring
        (a := v_of i) (rest := [v_of (i + 1), v_of (i + 2), v_of (i + 3), p_of i]) (by simp) hnd5
        (fun _ => hv_adj i)
        (fun j hj => by
          simp only [List.length_cons, List.length_nil] at hj
          match j with
          | 0 => exact hv_adj (i + 1)
          | 1 => exact hv_adj (i + 2)
          | 2 => simpa [hpeq] using hp_adj (i + 3))
        (fun _ => (hp_adj i).symm)
      have := hg7 w1 c1 hc1; simp at hc1len; omega
    -- Step E: `p_of 0, p_of 3, p_of 6` all lie in the 2-element set `G.neighborFinset (b_of 0) ∩ L 2`,
    -- with `p_of 0 ≠ p_of 3` and `p_of 3 ≠ p_of 6`, hence `p_of 0 = p_of 6`!
    have hbr_children_le2 : (G.neighborFinset (b_of 0) ∩ L 2).card ≤ 2 := by
      have hrb : G.Adj r (b_of 0) := (dist_eq_one_iff_adj hconn r (b_of 0)).mp (hb_dist 0)
      have hr_mem : r ∈ G.neighborFinset (b_of 0) := (mem_neighborFinset G _ _).mpr hrb.symm
      have hr_not_L2 : r ∉ L 2 := by
        simp only [L, mem_filter, mem_univ, true_and, SimpleGraph.dist_self]; omega
      have hsub : G.neighborFinset (b_of 0) ∩ L 2 ⊆ (G.neighborFinset (b_of 0)).erase r := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨fun hxr => hr_not_L2 (hxr ▸ (mem_inter.mp hx).2),
          (mem_inter.mp hx).1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hr_mem, SimpleGraph.card_neighborFinset_eq_degree, hreg] at hle
      exact hle
    have hp0_mem : p_of 0 ∈ G.neighborFinset (b_of 0) ∩ L 2 :=
      mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr (hb_adj 0).symm, hp_in_L2 0⟩
    have hp3_mem : p_of 3 ∈ G.neighborFinset (b_of 0) ∩ L 2 :=
      mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr (hb_03 ▸ hb_adj 3).symm, hp_in_L2 3⟩
    have hp6_mem : p_of 6 ∈ G.neighborFinset (b_of 0) ∩ L 2 :=
      mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr (hb_06 ▸ hb_adj 6).symm, hp_in_L2 6⟩
    have hp06 : p_of 0 = p_of 6 := by
      by_contra h06
      have h3sub : ({p_of 0, p_of 3, p_of 6} : Finset V) ⊆ G.neighborFinset (b_of 0) ∩ L 2 := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hp0_mem
        · exact hp3_mem
        · exact hp6_mem
      have h3card : ({p_of 0, p_of 3, p_of 6} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hp_ne3 0, h06]),
          Finset.card_insert_of_notMem (by simp [hp_ne3 3]), Finset.card_singleton]
      have := Finset.card_le_card h3sub
      omega
    rcases hL_9_or_12 with h9 | h12
    · -- `c.length = 9`: `p_of 9 = p_of 0 = p_of 6`, contradicting `p_of 6 ≠ p_of 9`!
      have hp90 : p_of 9 = p_of 0 := by
        dsimp only [p_of, v_of]
        have hmod : 9 % c.length = 0 % c.length := by rw [h9]
        simp only [hmod]
      exact hp_ne3 6 (hp06.symm.trans hp90.symm)
    · -- `c.length = 12`: `v_0 - v_1 - v_2 - v_3 - v_4 - v_5 - v_6 - p_0 - v_0` is a `C_8`!
      have hnd8 : ([v_of 0, v_of 1, v_of 2, v_of 3, v_of 4, v_of 5, v_of 6, p_of 0] : List V).Nodup := by
        let pref : List V := (List.range 7).map v_of
        have heq_list : [v_of 0, v_of 1, v_of 2, v_of 3, v_of 4, v_of 5, v_of 6, p_of 0] =
            pref ++ [p_of 0] := by simp [pref, List.range_succ]
        rw [heq_list, List.nodup_append]
        refine ⟨?_, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
        · rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro i hi j hj heq
          rw [List.mem_range] at hi hj
          have hmod := cycle_getVert_inj c hc (by rw [h12]; exact Nat.mod_lt _ (by omega))
            (by rw [h12]; exact Nat.mod_lt _ (by omega)) heq
          rw [h12] at hmod
          omega
        · rw [List.mem_singleton.mp hy] at hxy
          simp only [pref, List.mem_map, List.mem_range] at hx
          obtain ⟨i, _, rfl⟩ := hx
          have h1 := hv_dist i
          have h2 := hp_dist 0
          rw [hxy] at h1; omega
      obtain ⟨w1, c1, hc1, hc1len⟩ := exists_cycle_of_nodup_ring
        (a := v_of 0) (rest := [v_of 1, v_of 2, v_of 3, v_of 4, v_of 5, v_of 6, p_of 0])
        (by simp) hnd8
        (fun _ => hv_adj 0)
        (fun j hj => by
          simp only [List.length_cons, List.length_nil] at hj
          match j with
          | 0 => exact hv_adj 1
          | 1 => exact hv_adj 2
          | 2 => exact hv_adj 3
          | 3 => exact hv_adj 4
          | 4 => exact hv_adj 5
          | 5 => simpa [hp06] using hp_adj 6)
        (fun _ => (hp_adj 0).symm)
      exact hno8 w1 c1 hc1 (by simpa using hc1len)

/-- Unified edge-rooted Moore tree bound for even girth: every connected cubic graph of girth
`≥ 2 * d` (`1 ≤ d`) has at least `2 * (2 ^ d - 1)` vertices (`d=3 ⇒ 14`, `d=4 ⇒ 30`, `d=5 ⇒ 62`,
`d=6 ⇒ 126`, `d=8 ⇒ 510`). -/
theorem cubic_even_girth_moore_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3) (hconn : G.Connected) {d : ℕ}
    (hgirth : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length) :
    2 * (2 ^ d - 1) ≤ Fintype.card V := by
  obtain ⟨r1⟩ := hconn.nonempty
  have hdeg1 : (G.neighborFinset r1).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg r1
  obtain ⟨r2, hr2_mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r1).card)
  have hr12 : G.Adj r1 r2 := (mem_neighborFinset G r1 r2).mp hr2_mem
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
  -- Every vertex in `E k` (`1 ≤ k ≤ d - 1`) has a unique neighbor in `E (k - 1)`.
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
        have hmin := (hab_dist u).2
        have hle := (hab_dist u).1
        by_cases hlt : G.dist a u = k - 1
        · exact hlt
        · exfalso
          have hda_eq_k : G.dist a u = k := by omega
          obtain ⟨w, c, i, hc, _, hclen⟩ :=
            cycle_of_same_dist_adj (hconn a u) (hconn a v) hu.1.symm (by omega)
          have := hgirth w c hc
          omega
      by_contra hne
      obtain ⟨w, c, i, hc, _, hclen⟩ := cycle_of_same_dist_common_nbr (hconn a u) (hconn a u0)
        hne (by omega) hu.1.symm hu0v (by omega)
      have := hgirth w c hc
      omega
    dsimp only [edist] at hdv
    by_cases h1 : G.dist r1 v ≤ G.dist r2 v
    · exact hside r1 r2 (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
    · exact hside r2 r1 (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega)
  -- For `1 ≤ k < d - 1`, there are NO edges inside `E k`.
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
        have := hgirth w c hc; omega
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
        have := hgirth w c hc; omega
    dsimp only [edist] at hdu
    by_cases h1 : G.dist r1 u ≤ G.dist r2 u
    · exact hside r1 r2 (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
    · exact hside r2 r1 (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega)
  -- Layer `E 0 = {r1, r2}` has size 2, and every `u ∈ E k` (`0 ≤ k < d - 1`) has 2 neighbors in `E (k + 1)`.
  have hE0 : E 0 = {r1, r2} := by
    ext v
    simp only [E, edist, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      ← dist_eq_zero_iff_connected hconn r1 v, ← dist_eq_zero_iff_connected hconn r2 v]
    omega
  have hE0_card : (E 0).card = 2 := by
    rw [hE0, Finset.card_insert_of_notMem (by simp [hr12.ne]), Finset.card_singleton]
  have hchild_card : ∀ k, k + 1 < d → ∀ u, edist u = k →
      (G.neighborFinset u ∩ E (k + 1)).card = 2 := by
    intro k hkd u hdu
    cases k with
    | zero =>
      have hu0 : u ∈ E 0 := mem_filter.mpr ⟨mem_univ u, hdu⟩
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
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u,
        Finset.card_union_of_disjoint hdisj, hE0_nbr] at hcard
      change (G.neighborFinset u ∩ E 1).card = 2
      omega
    | succ m =>
      have hsub : G.neighborFinset u ⊆
          (G.neighborFinset u ∩ E m) ∪ (G.neighborFinset u ∩ E (m + 2)) := by
        intro v hv
        have huv : G.Adj u v := (mem_neighborFinset G _ _).mp hv
        have hle1 : edist v ≤ m + 2 := by have := hedist_adj huv; omega
        have hge1 : m ≤ edist v := by have := hedist_adj huv.symm; omega
        have hneq : edist v ≠ m + 1 := by
          intro hvm
          have hmem : v ∈ G.neighborFinset u ∩ E (m + 1) := by
            simp only [E, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
            exact ⟨huv, hvm⟩
          rw [hno_same (m + 1) (by omega) hkd u hdu] at hmem
          exact Finset.notMem_empty v hmem
        simp only [E, mem_union, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
        by_cases hlt : edist v = m
        · exact Or.inl ⟨huv, hlt⟩
        · exact Or.inr ⟨huv, by omega⟩
      have heq : G.neighborFinset u =
          (G.neighborFinset u ∩ E m) ∪ (G.neighborFinset u ∩ E (m + 2)) :=
        Finset.Subset.antisymm hsub (Finset.union_subset inter_subset_left inter_subset_left)
      have hdisj : Disjoint (G.neighborFinset u ∩ E m) (G.neighborFinset u ∩ E (m + 2)) := by
        rw [Finset.disjoint_left]
        intro v h1 h2; simp only [E, mem_inter, mem_filter, mem_univ, true_and] at h1 h2; omega
      have hpar : (G.neighborFinset u ∩ E m).card = 1 :=
        huniq_parent (m + 1) (by omega) (by omega) u hdu
      have hcard := congrArg Finset.card heq
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u,
        Finset.card_union_of_disjoint hdisj, hpar] at hcard
      change (G.neighborFinset u ∩ E (m + 2)).card = 2
      omega
  -- By induction on `k < d`, `(E k).card = 2 ^ (k + 1)`.
  have hlayer_card : ∀ k, k < d → (E k).card = 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simpa using hE0_card
    | succ m ih =>
      intro hmd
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
      have hlhs : ∑ u ∈ E m, (G.neighborFinset u ∩ E (m + 1)).card = 2 * (E m).card := by
        have hcongr : ∑ u ∈ E m, (G.neighborFinset u ∩ E (m + 1)).card = ∑ _u ∈ E m, 2 :=
          Finset.sum_congr rfl (fun u hu => hchild_card m hmd u (mem_filter.mp hu).2)
        rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
      have hrhs : ∑ v ∈ E (m + 1), (G.neighborFinset v ∩ E m).card = (E (m + 1)).card := by
        have hcongr : ∑ v ∈ E (m + 1), (G.neighborFinset v ∩ E m).card = ∑ _v ∈ E (m + 1), 1 :=
          Finset.sum_congr rfl (fun v hv => huniq_parent (m + 1) (by omega) hmd v (mem_filter.mp hv).2)
        rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hlhs, hrhs] at hdc
      rw [← hdc, ih (by omega), pow_succ (2 : ℕ) (m + 1), mul_comm]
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
  have hsum : ∑ k ∈ Finset.range d, (E k).card = 2 * (2 ^ d - 1) := by
    have hgeom : ∀ n : ℕ, (∀ j < n, (E j).card = 2 ^ (j + 1)) →
        ∑ j ∈ Finset.range n, (E j).card = 2 * (2 ^ n - 1) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro h
        rw [Finset.sum_range_succ, ih (fun j hj => h j (by omega)), h m (by omega)]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        omega
    exact hgeom d hlayer_card
  omega

end R6Girth

namespace R6OddCycle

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
      · have hreq : rest = arcTail := by simp [rest, hbnil]
        have harc_ne : arcTail ≠ [] := by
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

/-- Every finite cubic graph has an even number of vertices. -/
private theorem even_card_of_cubic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [hreg, mul_comm]
  rw [h3] at hsum
  exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩

/-- Purely analytic lower bound for shortest odd cycles in `C_4, C_8`-free cubic graphs:
if `G` is cubic, has no `C_4` or `C_8`, and has a shortest odd cycle `C_{2m+1}` with `4 ≤ m`,
then `5 * m + 3 ≤ Fintype.card V`. -/
theorem shortest_odd_cycle_card_ge_5m_plus_3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {m : ℕ} (hm4 : 4 ≤ m)
    {w0 : V} (c : G.Walk w0 w0) (hc : c.IsCycle) (hclen : c.length = 2 * m + 1)
    (hshort : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → Odd c'.length → 2 * m + 1 ≤ c'.length) :
    5 * m + 3 ≤ Fintype.card V := by
  let L := 2 * m + 1
  have hL9 : 9 ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hclenL : c.length = L := hclen
  let v : ℕ → V := fun i => c.getVert (i % L)
  have hv_adj : ∀ i, G.Adj (v i) (v (i + 1)) := fun i => by
    dsimp only [v]; rw [← hclenL]; exact cycle_adj_mod c (by omega) i
  have hv_inj : ∀ i j, i < L → j < L → v i = v j → i = j := by
    intro i j hi hj heq
    dsimp only [v] at heq
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
    exact cycle_getVert_inj c hc (by omega) (by omega) heq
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
  -- Helper: any vertex `x ∉ C` is disjoint from every `c.getVert j` (`j < c.length`).
  have hnotC_disj : ∀ x, x ∉ C → ∀ j < c.length, x ≠ c.getVert j := by
    intro x hx j hj hxj
    apply hx
    rw [hxj]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega),
      by dsimp only [v]; rw [Nat.mod_eq_of_lt (by omega)]⟩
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
    -- One of `d1, d2` is even (`2 ≤ e ≤ L - 2`), giving an odd cycle of length `e + 1 < L`.
    have heven_arc : ∃ (s e : ℕ), Even e ∧ 2 ≤ e ∧ e ≤ L - 2 ∧
        G.Adj (c.getVert ((s + e) % c.length)) (c.getVert (s % c.length)) := by
      by_cases hd1e : d1 % 2 = 0
      · refine ⟨i, d1, ⟨d1 / 2, by omega⟩, hd12.2.1, by omega, ?_⟩
        have hmod1 : (i + d1) % c.length = j := by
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
        have hmod2 : i % c.length = i := by rw [hclenL]; exact Nat.mod_eq_of_lt hi
        rw [hmod1, hmod2]
        simpa [v, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij.symm
      · refine ⟨j, d2, ⟨d2 / 2, by omega⟩, hd12.2.2, by omega, ?_⟩
        have hmod1 : (j + d2) % c.length = i := by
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
        have hmod2 : j % c.length = j := by rw [hclenL]; exact Nat.mod_eq_of_lt hj
        rw [hmod1, hmod2]
        simpa [v, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij
    obtain ⟨s, e, ⟨k, hk⟩, he2, hele, hadj_e⟩ := heven_arc
    obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c hc s e (by omega) (by omega)
      [] List.nodup_nil (by simp) (by simp; omega)
      (fun _ => hadj_e) (fun hne => (hne rfl).elim) (fun _ hi => by simp at hi)
      (fun hne => (hne rfl).elim)
    have hge := hshort w c' hc' ⟨k, by simp at hc'len; omega⟩
    simp at hc'len; omega
  -- Step 2: Every `v i ∈ C` has a unique neighbor `u i ∉ C`.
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
    have hsdiff : 1 ≤ (G.neighborFinset (v i) \ C).card := by
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset (v i)) C
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg] at h1
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset (v i) \ C).card)
    exact ⟨x, (Finset.mem_sdiff.mp hx).2, (mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hx).1⟩
  let u : ℕ → V := fun i => Classical.choose (hex_u (i % L))
  have hu_notC : ∀ i, u i ∉ C := fun i => (Classical.choose_spec (hex_u (i % L))).1
  have hu_adj : ∀ i, G.Adj (v i) (u i) := fun i => by
    have h : G.Adj (v (i % L)) (u i) := (Classical.choose_spec (hex_u (i % L))).2
    have hveq : v (i % L) = v i := by dsimp only [v]; rw [Nat.mod_mod]
    rwa [hveq] at h
  have hu_mod : ∀ i j, i % L = j % L → u i = u j := by
    intro i j h; dsimp only [u]; simp only [h]
  -- Uniqueness of the outer neighbor of `v i`:
  have hu_unique : ∀ i x, x ∉ C → G.Adj (v i) x → x = u i := by
    intro i x hxC hvx
    let prev : V := v ((i % L + (L - 1)) % L)
    let next : V := v ((i % L + 1) % L)
    have hprev_adj : G.Adj (v i) prev := by
      have h := hv_adj ((i % L + (L - 1)) % L)
      have hmod : ((i % L + (L - 1)) % L + 1) % L = i % L := by
        rw [Nat.mod_add_mod]
        have : i % L + (L - 1) + 1 = i % L + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_mod]
      have hveq : v ((i % L + (L - 1)) % L + 1) = v i := by dsimp only [v]; rw [hmod]
      rw [hveq] at h; exact h.symm
    have hnext_adj : G.Adj (v i) next := by
      have h := hv_adj (i % L)
      simpa only [v, next, Nat.mod_mod] using h
    have hpn : prev ≠ next := by
      intro heq
      have hmod := hv_inj _ _ (Nat.mod_lt _ hLpos) (Nat.mod_lt _ hLpos) heq
      have hiL := Nat.mod_lt i hLpos
      by_cases h0 : i % L = 0
      · rw [h0] at hmod; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L),
          Nat.mod_eq_of_lt (by omega : 1 < L)] at hmod; omega
      · by_cases hlast : i % L = L - 1
        · rw [hlast] at hmod
          have h1 : (L - 1 + (L - 1)) % L = L - 2 := by
            have : L - 1 + (L - 1) = (L - 2) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (L - 1 + 1) % L = 0 := by
            have : L - 1 + 1 = L := by omega
            rw [this, Nat.mod_self]
          rw [h1, h2] at hmod; omega
        · have h1 : (i % L + (L - 1)) % L = i % L - 1 := by
            have : i % L + (L - 1) = (i % L - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (i % L + 1) % L = i % L + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2] at hmod; omega
    by_contra hne
    have h4sub : ({prev, next, u i, x} : Finset V) ⊆ G.neighborFinset (v i) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rw [mem_neighborFinset]
      rcases hy with rfl | rfl | rfl | rfl
      · exact hprev_adj
      · exact hnext_adj
      · exact hu_adj i
      · exact hvx
    have h4card : ({prev, next, u i, x} : Finset V).card = 4 := by
      have hpC : prev ∈ C := hv_mem_C _
      have hnC : next ∈ C := hv_mem_C _
      rw [Finset.card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨hpn, fun h => hu_notC i (h ▸ hpC), fun h => hxC (h ▸ hpC)⟩),
          Finset.card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hu_notC i (h ▸ hnC), fun h => hxC (h ▸ hnC)⟩),
          Finset.card_insert_of_notMem (by simp [Ne.symm hne]),
          Finset.card_singleton]
    have hle := Finset.card_le_card h4sub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg] at hle
    omega
  -- Helper: given `i < L`, `j < L`, `i ≠ j`, get the two directed arc lengths `d1, d2` summing to `L`.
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
  -- Step 3: `u 0, ..., u (L - 1)` are pairwise distinct.
  have hu_inj : ∀ i j, i < L → j < L → u i = u j → i = j := by
    intro i j hi hj heq
    by_contra hij
    obtain ⟨d1, d2, hd1, hd2, hsum, h1, h2⟩ := harc_pair i j hi hj hij
    have hmk : ∀ (s d : ℕ), 1 ≤ d → d < L → (s + d) % L < L →
        G.Adj (v s) (u i) → G.Adj (v ((s + d) % L)) (u i) →
        ∃ (w : V) (c' : G.Walk w w), c'.IsCycle ∧ c'.length = d + 2 := by
      intro s d hd1' hdlt _ hs1 hs2
      obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c hc s d hd1' (by omega)
        [u i] (List.nodup_singleton _)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hnotC_disj (u i) (hu_notC i))
        (by simp; omega)
        (fun h => by simp at h)
        (fun _ => by simpa [v, hclenL] using hs2)
        (fun _ hi' => by simp at hi')
        (fun _ => by simpa [v, hclenL] using hs1.symm)
      exact ⟨w, c', hc', by simpa using hc'len⟩
    have hui : G.Adj (v i) (u i) := hu_adj i
    have huj : G.Adj (v j) (u i) := heq ▸ hu_adj j
    obtain ⟨w1, c1, hc1, hc1len⟩ := hmk i d1 hd1 (by omega) (by omega) hui (by rwa [h1])
    obtain ⟨w2, c2, hc2, hc2len⟩ := hmk j d2 hd2 (by omega) (by omega) huj (by rwa [h2])
    have h4_1 := hno4 w1 c1 hc1
    have h4_2 := hno4 w2 c2 hc2
    by_cases hp1 : d1 % 2 = 1
    · have hge := hshort w1 c1 hc1 ⟨(d1 + 1) / 2, by omega⟩
      omega
    · have hge := hshort w2 c2 hc2 ⟨(d2 + 1) / 2, by omega⟩
      omega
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
  -- Every `u i` has exact `C`-neighborhood `{v i}` (size 1).
  have hu_C_nbr : ∀ i, G.neighborFinset (u i) ∩ C = {v i} := by
    intro i
    ext x
    simp only [mem_inter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨hux, hxC⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxC
      rw [Finset.mem_range] at hj
      have heq : u i = u j := hu_unique j (u i) (hu_notC i) hux.symm
      have hiL := Nat.mod_lt i hLpos
      have hu_eq : u (i % L) = u j := (hu_mod (i % L) i (Nat.mod_mod i L)).trans heq
      have hjeq := hu_inj (i % L) j hiL hj hu_eq
      dsimp only [v]; rw [← hjeq, Nat.mod_mod]
    · rintro rfl
      exact ⟨(hu_adj i).symm, hv_mem_C i⟩
  -- Step 4: Any edge inside `N1`, `G.Adj (u i) (u j)` (`i, j < L`), forces cyclic distance 3!
  have hN1_edge_dist3 : ∀ i j, i < L → j < L → G.Adj (u i) (u j) →
      (i + 3) % L = j ∨ (j + 3) % L = i := by
    intro i j hi hj hij
    have hne : i ≠ j := fun h => hij.ne (by rw [h])
    obtain ⟨d1, d2, hd1, hd2, hsum, h1, h2⟩ := harc_pair i j hi hj hne
    have hmk3 : ∀ (a b d : ℕ), a < L → b < L → a ≠ b → 1 ≤ d → d < L → (a + d) % L = b →
        G.Adj (u a) (u b) →
        ∃ (w : V) (c' : G.Walk w w), c'.IsCycle ∧ c'.length = d + 3 := by
      intro a b d ha hb hab hd1' hdlt hmod hab_adj
      have hub_ne : u b ≠ u a := fun h => hab (hu_inj b a hb ha h).symm
      obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c hc a d hd1' (by omega)
        [u b, u a] (by simp [hub_ne])
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact hnotC_disj _ (hu_notC _))
        (by simp)
        (fun h => by simp at h)
        (fun _ => by
          have hv_eq : c.getVert ((a + d) % c.length) = v b := by
            dsimp only [v]; rw [hclenL, hmod, Nat.mod_eq_of_lt hb]
          rw [hv_eq]; exact hu_adj b)
        (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact hab_adj.symm)
        (fun _ => by
          have hv_eq : c.getVert (a % c.length) = v a := by dsimp only [v]; rw [hclenL]
          rw [hv_eq]; exact (hu_adj a).symm)
      exact ⟨w, c', hc', by simpa using hc'len⟩
    obtain ⟨w1, c1, hc1, hc1len⟩ := hmk3 i j d1 hi hj hne hd1 (by omega) h1 hij
    obtain ⟨w2, c2, hc2, hc2len⟩ := hmk3 j i d2 hj hi hne.symm hd2 (by omega) h2 hij.symm
    have h4_1 := hno4 w1 c1 hc1
    have h4_2 := hno4 w2 c2 hc2
    by_cases hp1 : d1 % 2 = 0
    · have hge := hshort w1 c1 hc1 ⟨(d1 + 2) / 2, by omega⟩
      have hd2_eq3 : d2 = 3 := by omega
      exact Or.inr (hd2_eq3 ▸ h2)
    · have hge := hshort w2 c2 hc2 ⟨(d2 + 2) / 2, by omega⟩
      have hd1_eq3 : d1 = 3 := by omega
      exact Or.inl (hd1_eq3 ▸ h1)
  -- Step 5: Every vertex in `N1` has AT MOST ONE neighbor in `N1`!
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
    rcases hN1_edge_dist3 i j hi hj hij with hj_plus | hj_minus <;>
    rcases hN1_edge_dist3 i k hi hk hik with hk_plus | hk_minus
    · rw [← hj_plus, ← hk_plus]
    · -- `j = (i + 3) % L` and `(k + 3) % L = i`: builds odd cycle of length `L - 2`!
      exfalso
      have hkj_dist : (j + (L - 6)) % L = k := by
        rw [← hj_plus]
        have h1 : ((i + 3) % L + (L - 6)) % L = (k + 3 + 3 + (L - 6)) % L := by
          rw [Nat.mod_add_mod, ← hk_minus, Nat.add_assoc, Nat.mod_add_mod]
          ring_nf
        have h2 : k + 3 + 3 + (L - 6) = k + L := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hne_ki : k ≠ i := fun h => hik.ne (by rw [h])
      have hne_ij : i ≠ j := fun h => hij.ne (by rw [h])
      have hne_kj : k ≠ j := by
        intro h
        have hmod : (k + 6) % L = k := by
          rw [← h] at hj_plus
          have h1 : (k + 6) % L = ((k + 3) % L + 3) % L := by
            rw [Nat.mod_add_mod]
          rw [h1, hk_minus, hj_plus]
        have hlt := mod_shift_inj (s := k) (n := L) (i := 6) (j := 0) (by omega) (by omega)
          (by simpa [Nat.mod_eq_of_lt hk] using hmod)
        omega
      have hnd3 : ([u k, u i, u j] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hne_ki (hu_inj k i hk hi h), fun h => hne_kj (hu_inj k j hk hj h)⟩,
          fun h => hne_ij (hu_inj i j hi hj h)⟩
      obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c hc j (L - 6) (by omega) (by omega)
        [u k, u i, u j] hnd3
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hnotC_disj _ (hu_notC _))
        (by simp)
        (fun h => by simp at h)
        (fun _ => by
          have hv_eq : c.getVert ((j + (L - 6)) % c.length) = v k := by
            dsimp only [v]; rw [hclenL, hkj_dist, Nat.mod_eq_of_lt hk]
          rw [hv_eq]; exact hu_adj k)
        (fun idx hidx => by
          simp only [List.length_cons, List.length_nil] at hidx
          match idx with
          | 0 => exact hik.symm
          | 1 => exact hij)
        (fun _ => by
          have hv_eq : c.getVert (j % c.length) = v j := by dsimp only [v]; rw [hclenL]
          rw [hv_eq]; exact (hu_adj j).symm)
      have hge := hshort w c' hc' ⟨m - 1, by simp at hc'len; omega⟩
      simp at hc'len; omega
    · -- Symmetric case: `(j + 3) % L = i` and `k = (i + 3) % L`.
      exfalso
      have hjk_dist : (k + (L - 6)) % L = j := by
        rw [← hk_plus]
        have h1 : ((i + 3) % L + (L - 6)) % L = (j + 3 + 3 + (L - 6)) % L := by
          rw [Nat.mod_add_mod, ← hj_minus, Nat.add_assoc, Nat.mod_add_mod]
          ring_nf
        have h2 : j + 3 + 3 + (L - 6) = j + L := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have hne_ji : j ≠ i := fun h => hij.ne (by rw [h])
      have hne_ik : i ≠ k := fun h => hik.ne (by rw [h])
      have hne_jk : j ≠ k := by
        intro h
        have hmod : (j + 6) % L = j := by
          rw [← h] at hk_plus
          have h1 : (j + 6) % L = ((j + 3) % L + 3) % L := by
            rw [Nat.mod_add_mod]
          rw [h1, hj_minus, hk_plus]
        have hlt := mod_shift_inj (s := j) (n := L) (i := 6) (j := 0) (by omega) (by omega)
          (by simpa [Nat.mod_eq_of_lt hj] using hmod)
        omega
      have hnd3 : ([u j, u i, u k] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hne_ji (hu_inj j i hj hi h), fun h => hne_jk (hu_inj j k hj hk h)⟩,
          fun h => hne_ik (hu_inj i k hi hk h)⟩
      obtain ⟨w, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c hc k (L - 6) (by omega) (by omega)
        [u j, u i, u k] hnd3
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hnotC_disj _ (hu_notC _))
        (by simp)
        (fun h => by simp at h)
        (fun _ => by
          have hv_eq : c.getVert ((k + (L - 6)) % c.length) = v j := by
            dsimp only [v]; rw [hclenL, hjk_dist, Nat.mod_eq_of_lt hj]
          rw [hv_eq]; exact hu_adj j)
        (fun idx hidx => by
          simp only [List.length_cons, List.length_nil] at hidx
          match idx with
          | 0 => exact hij.symm
          | 1 => exact hik)
        (fun _ => by
          have hv_eq : c.getVert (k % c.length) = v k := by dsimp only [v]; rw [hclenL]
          rw [hv_eq]; exact (hu_adj k).symm)
      have hge := hshort w c' hc' ⟨m - 1, by simp at hc'len; omega⟩
      simp at hc'len; omega
    · -- Both `(j + 3) % L = i` and `(k + 3) % L = i`, so `j = k`.
      have hjk : j = k := by
        have := mod_shift_inj (s := 3) (n := L) (i := j) (j := k) hj hk
          (by rw [Nat.add_comm 3 j, Nat.add_comm 3 k, hj_minus, hk_minus])
        exact this
      rw [hjk]
  -- Step 6: Define `L2 := Finset.univ \ (C ∪ N1)`. Every `w ∈ L2` has at most 2 neighbors in `N1`.
  let L2 : Finset V := Finset.univ \ (C ∪ N1)
  have hL2_pair_dist2 : ∀ w ∈ L2, ∀ i j, i < L → j < L → i ≠ j →
      G.Adj w (u i) → G.Adj w (u j) → (i + 2) % L = j ∨ (j + 2) % L = i := by
    intro w hw i j hi hj hij hwi hwj
    have hwC : w ∉ C := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
    have hwN1 : w ∉ N1 := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
    obtain ⟨d1, d2, hd1, hd2, hsum, h1, h2⟩ := harc_pair i j hi hj hij
    have hmk4 : ∀ (a b d : ℕ), a < L → b < L → a ≠ b → 1 ≤ d → d < L → (a + d) % L = b →
        G.Adj w (u a) → G.Adj w (u b) →
        ∃ (w1 : V) (c' : G.Walk w1 w1), c'.IsCycle ∧ c'.length = d + 4 := by
      intro a b d ha hb hab hd1' hdlt hmod hwa hwb
      have hub_ne_w : u b ≠ w := fun h => hwN1 (h ▸ Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩)
      have hua_ne_w : u a ≠ w := fun h => hwN1 (h ▸ Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩)
      have hub_ne_a : u b ≠ u a := fun h => hab (hu_inj b a hb ha h).symm
      have hnd3 : ([u b, w, u a] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hub_ne_w, hub_ne_a⟩, Ne.symm hua_ne_w⟩
      obtain ⟨w1, c', hc', hc'len⟩ := cycle_of_arc_and_bridge c hc a d hd1' (by omega)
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
          have hv_eq : c.getVert ((a + d) % c.length) = v b := by
            dsimp only [v]; rw [hclenL, hmod, Nat.mod_eq_of_lt hb]
          rw [hv_eq]; exact hu_adj b)
        (fun idx hidx => by
          simp only [List.length_cons, List.length_nil] at hidx
          match idx with
          | 0 => exact hwb.symm
          | 1 => exact hwa)
        (fun _ => by
          have hv_eq : c.getVert (a % c.length) = v a := by dsimp only [v]; rw [hclenL]
          rw [hv_eq]; exact (hu_adj a).symm)
      exact ⟨w1, c', hc', by simpa using hc'len⟩
    obtain ⟨w1, c1, hc1, hc1len⟩ := hmk4 i j d1 hi hj hij hd1 (by omega) h1 hwi hwj
    obtain ⟨w2, c2, hc2, hc2len⟩ := hmk4 j i d2 hj hi hij.symm hd2 (by omega) h2 hwj hwi
    have h8_1 := hno8 w1 c1 hc1
    have h8_2 := hno8 w2 c2 hc2
    by_cases hp1 : d1 % 2 = 1
    · have hge := hshort w1 c1 hc1 ⟨(d1 + 3) / 2, by omega⟩
      have hd2_eq2 : d2 = 2 := by omega
      exact Or.inr (hd2_eq2 ▸ h2)
    · have hge := hshort w2 c2 hc2 ⟨(d2 + 3) / 2, by omega⟩
      have hd1_eq2 : d1 = 2 := by omega
      exact Or.inl (hd1_eq2 ▸ h1)
  have hL2_deg_le2 : ∀ w ∈ L2, (G.neighborFinset w ∩ N1).card ≤ 2 := by
    intro w hw
    by_contra hgt2
    have hge3 : 3 ≤ (G.neighborFinset w ∩ N1).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w ∩ N1).card)
    have hrem2' : 2 ≤ ((G.neighborFinset w ∩ N1).erase x).card := by
      rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset w ∩ N1).erase x).card)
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
    -- All 3 pairs `(i, j)`, `(i, k)`, `(j, k)` must be at cyclic distance 2, impossible since `L ≥ 9`.
    have hno_dist4 : ∀ a b, a < L → b < L → (a + 2) % L = b → ∀ c0, c0 < L → (c0 + 2) % L = a →
        (b + 2) % L ≠ c0 ∧ (c0 + 2) % L ≠ b := by
      intro a b ha hb hab c0 hc0 hc0a
      constructor
      · intro hbc
        have h6 : (c0 + 6) % L = c0 := by
          have h1 : (c0 + 6) % L = (((c0 + 2) % L + 2) % L + 2) % L := by
            rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
          rw [h1, hc0a, hab, hbc]
        have := mod_shift_inj (s := c0) (n := L) (i := 6) (j := 0) (by omega) (by omega)
          (by simpa [Nat.mod_eq_of_lt hc0] using h6)
        omega
      · intro hcb
        rw [hc0a] at hcb
        have h2 : (a + 2) % L = a := by rw [hab, hcb]
        have := mod_shift_inj (s := a) (n := L) (i := 2) (j := 0) (by omega) (by omega)
          (by simpa [Nat.mod_eq_of_lt ha] using h2)
        omega
    rcases hL2_pair_dist2 w hw i j hi hj hij hwi hwj with hij2 | hji2 <;>
    rcases hL2_pair_dist2 w hw i k hi hk hik hwi hwk with hik2 | hki2
    · exact hjk (hij2.symm.trans hik2)
    · rcases hL2_pair_dist2 w hw j k hj hk hjk hwj hwk with hjk2 | hkj2
      · exact (hno_dist4 i j hi hj hij2 k hk hki2).1 hjk2
      · exact (hno_dist4 i j hi hj hij2 k hk hki2).2 hkj2
    · rcases hL2_pair_dist2 w hw j k hj hk hjk hwj hwk with hjk2 | hkj2
      · exact (hno_dist4 i k hi hk hik2 j hj hji2).2 hjk2
      · exact (hno_dist4 i k hi hk hik2 j hj hji2).1 hkj2
    · have := mod_shift_inj (s := 2) (n := L) (i := j) (j := k) hj hk
        (by rw [Nat.add_comm 2 j, Nat.add_comm 2 k, hji2, hki2])
      exact hjk this
  -- Step 7: Double count edges between `N1` and `L2`.
  have hsum_N1_le : ∑ x ∈ N1, (G.neighborFinset x ∩ N1).card ≤ 2 * m := by
    have hleL : ∑ x ∈ N1, (G.neighborFinset x ∩ N1).card ≤ L := by
      have h1 : ∑ x ∈ N1, (G.neighborFinset x ∩ N1).card ≤ ∑ _x ∈ N1, 1 :=
        Finset.sum_le_sum hN1_deg_le1
      simpa [hN1_card] using h1
    rcases even_sum_induced_deg G N1 with ⟨k, hk⟩
    omega
  have hsum_N1_L2 : ∑ x ∈ N1, (G.neighborFinset x ∩ L2).card +
      ∑ x ∈ N1, (G.neighborFinset x ∩ N1).card = 2 * L := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ x ∈ N1, (G.neighborFinset x ∩ L2).card + (G.neighborFinset x ∩ N1).card = 2 := by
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
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        hu_C_nbr i, Finset.card_singleton] at hcard
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hN1_card, mul_comm]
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
  have hrhs_le : ∑ w ∈ L2, (G.neighborFinset w ∩ N1).card ≤ 2 * L2.card := by
    have h1 : ∑ w ∈ L2, (G.neighborFinset w ∩ N1).card ≤ ∑ _w ∈ L2, 2 :=
      Finset.sum_le_sum hL2_deg_le2
    simpa [mul_comm] using h1
  have hL2_ge : m + 1 ≤ L2.card := by omega
  have htotal : C.card + N1.card + L2.card = Fintype.card V := by
    have h1 : (C ∪ N1).card = C.card + N1.card := Finset.card_union_of_disjoint hdisj_CN1
    have h2 : L2.card = Fintype.card V - (C ∪ N1).card := by
      dsimp only [L2]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h3 : (C ∪ N1).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  omega

/-- Corollary (`m = 4`): shortest odd cycle `C_9` in a `C_4, C_8`-free cubic graph forces `24 ≤ |V|`. -/
theorem shortest_odd_c9_card_ge_24 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {w0 : V} (c : G.Walk w0 w0) (hc : c.IsCycle) (hclen : c.length = 9)
    (hshort : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → Odd c'.length → 9 ≤ c'.length) :
    24 ≤ Fintype.card V := by
  have h23 := shortest_odd_cycle_card_ge_5m_plus_3 hreg hno4 hno8 (m := 4) (by omega) c hc hclen hshort
  rcases even_card_of_cubic hreg with ⟨k, hk⟩
  omega

/-- Corollary (`m = 5`): shortest odd cycle `C_11` in a `C_4, C_8`-free cubic graph forces `28 ≤ |V|`. -/
theorem shortest_odd_c11_card_ge_28 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {w0 : V} (c : G.Walk w0 w0) (hc : c.IsCycle) (hclen : c.length = 11)
    (hshort : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → Odd c'.length → 11 ≤ c'.length) :
    28 ≤ Fintype.card V :=
  shortest_odd_cycle_card_ge_5m_plus_3 hreg hno4 hno8 (m := 5) (by omega) c hc hclen hshort

/-- Corollary (`m ≥ 6`): any shortest odd cycle `C_{2m+1}` with `m ≥ 6` in a `C_4, C_8`-free
cubic graph forces `34 ≤ |V|`. -/
theorem shortest_odd_ge13_card_ge_34 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {m : ℕ} (hm6 : 6 ≤ m)
    {w0 : V} (c : G.Walk w0 w0) (hc : c.IsCycle) (hclen : c.length = 2 * m + 1)
    (hshort : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → Odd c'.length → 2 * m + 1 ≤ c'.length) :
    34 ≤ Fintype.card V := by
  have h33 := shortest_odd_cycle_card_ge_5m_plus_3 hreg hno4 hno8 (m := m) (by omega) c hc hclen hshort
  rcases even_card_of_cubic hreg with ⟨k, hk⟩
  omega

end R6OddCycle

namespace R6HoleP5

open SimpleGraph Finset

universe u

variable {V : Type u} {G : SimpleGraph V}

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

private lemma hasHoleGe_of_induce {S : Set V} {m : ℕ} (h : (∃ (k : ℕ) (f : Fin k → _), m ≤ k ∧ Function.Injective f ∧ ∀ i j : Fin k, (G.induce S).Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)) :
    (∃ (k : ℕ) (f : Fin k → _), m ≤ k ∧ Function.Injective f ∧ ∀ i j : Fin k, (G).Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) := by
  obtain ⟨k, f, hmk, hinj, hadj⟩ := h
  refine ⟨k, fun i => (f i).val, hmk, Subtype.val_injective.comp hinj, fun i j => hadj i j⟩

private lemma exists_goodPath_of_reachable {D : Set V} {x y : V}
    {a b : D} (hxa : G.Adj x a.val) (hby : G.Adj b.val y)
    (hreach : (G.induce D).Reachable a b) :
    ∃ L : List V, (∃ hne : (L) ≠ [], (∀ v ∈ (L), v ∈ (D)) ∧ (G).Adj (x) ((L).head hne) ∧ (G).Adj ((L).getLast hne) (y) ∧ ∀ i (hi : i + 1 < (L).length), (G).Adj (L)[i] (L)[i + 1]) := by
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
    (hex : ∃ L : List V, (∃ hne : (L) ≠ [], (∀ v ∈ (L), v ∈ (D)) ∧ (G).Adj (x) ((L).head hne) ∧ (G).Adj ((L).getLast hne) (y) ∧ ∀ i (hi : i + 1 < (L).length), (G).Adj (L)[i] (L)[i + 1])) :
    ∃ L : List V, (∃ hne : (L) ≠ [], (∀ v ∈ (L), v ∈ (D)) ∧ (G).Adj (x) ((L).head hne) ∧ (G).Adj ((L).getLast hne) (y) ∧ ∀ i (hi : i + 1 < (L).length), (G).Adj (L)[i] (L)[i + 1]) ∧
      L.Nodup ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        G.Adj L[i] L[j] → i + 1 = j ∨ j + 1 = i) ∧
      (∀ (i : ℕ) (hi : i < L.length), G.Adj x L[i] → i = 0) ∧
      (∀ (i : ℕ) (hi : i < L.length), G.Adj L[i] y → i + 1 = L.length) := by
  classical
  have hex_len : ∃ n : ℕ, ∃ L : List V, L.length = n ∧ (∃ hne : (L) ≠ [], (∀ v ∈ (L), v ∈ (D)) ∧ (G).Adj (x) ((L).head hne) ∧ (G).Adj ((L).getLast hne) (y) ∧ ∀ i (hi : i + 1 < (L).length), (G).Adj (L)[i] (L)[i + 1]) := by
    obtain ⟨L, hL⟩ := hex
    exact ⟨L.length, L, rfl, hL⟩
  let n := Nat.find hex_len
  obtain ⟨L, hLlen, hGL⟩ := Nat.find_spec hex_len
  have hmin : ∀ L' : List V, (∃ hne : (L') ≠ [], (∀ v ∈ (L'), v ∈ (D)) ∧ (G).Adj (x) ((L').head hne) ∧ (G).Adj ((L').getLast hne) (y) ∧ ∀ i (hi : i + 1 < (L').length), (G).Adj (L')[i] (L')[i + 1]) → L.length ≤ L'.length := by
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
    have hGL' : (∃ hne : (L') ≠ [], (∀ v ∈ (L'), v ∈ (D)) ∧ (G).Adj (x) ((L').head hne) ∧ (G).Adj ((L').getLast hne) (y) ∧ ∀ i (hi : i + 1 < (L').length), (G).Adj (L')[i] (L')[i + 1]) := by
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
    have hGL' : (∃ hne : (L') ≠ [], (∀ v ∈ (L'), v ∈ (D)) ∧ (G).Adj (x) ((L').head hne) ∧ (G).Adj ((L').getLast hne) (y) ∧ ∀ i (hi : i + 1 < (L').length), (G).Adj (L')[i] (L')[i + 1]) := by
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
    have hGL' : (∃ hne : (L') ≠ [], (∀ v ∈ (L'), v ∈ (D)) ∧ (G).Adj (x) ((L').head hne) ∧ (G).Adj ((L').getLast hne) (y) ∧ ∀ i (hi : i + 1 < (L').length), (G).Adj (L')[i] (L')[i + 1]) := by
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
    have hGL' : (∃ hne : (L') ≠ [], (∀ v ∈ (L'), v ∈ (D)) ∧ (G).Adj (x) ((L').head hne) ∧ (G).Adj ((L').getLast hne) (y) ∧ ∀ i (hi : i + 1 < (L').length), (G).Adj (L')[i] (L')[i + 1]) := by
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
    (hchordal : ¬ (∃ (k : ℕ) (f : Fin k → _), 4 ≤ k ∧ Function.Injective f ∧ ∀ i j : Fin k, (G).Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)) :
    (∀ u v : V, u ≠ v → G.Adj u v) ∨
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      (∀ a b, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b) ∧
      (∀ a b, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) := by
  classical
  -- Strong induction on n = Fintype.card V.
  suffices key : ∀ n : ℕ, ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableEq W] [DecidableRel H.Adj],
      Fintype.card W = n → ¬ (∃ (k : ℕ) (f : Fin k → _), 4 ≤ k ∧ Function.Injective f ∧ ∀ i j : Fin k, (H).Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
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
      have hU_ch : ¬ (∃ (k : ℕ) (f : Fin k → _), 4 ≤ k ∧ Function.Injective f ∧ ∀ i j : Fin k, (H.induce U).Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) := fun h => hch (hasHoleGe_of_induce h)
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
  have hhole4 : (∃ (k : ℕ) (f : Fin k → _), 4 ≤ k ∧ Function.Injective f ∧ ∀ i j : Fin k, (G).Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) := by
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

end R6HoleP5

namespace OMA.R_Erdos64_erdos_64_R6_H1_R1

open SimpleGraph

private theorem no_c4_of_unique_common_nbr {V : Type*} {G : SimpleGraph V}
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) :
    ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 := by
  intro w c hc hlen
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = 4 := by
    have := c.length_support; simp [List.length_tail, this, hlen]
  have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
  have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
  have h23 : G.Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
  have h30 : G.Adj (c.getVert 3) (c.getVert 0) := by
    have h := c.adj_getVert_succ (i := 3) (by omega)
    have h4 : c.getVert 4 = c.getVert 0 := by rw [← hlen, c.getVert_length, c.getVert_zero]
    rwa [h4] at h
  have hget : ∀ m (hm : m < 4), c.support.tail[m]'(by omega) = c.getVert (m + 1) := by
    intro m hm
    rw [List.getElem_tail]
    have hsup : ∀ (u v : V) (p : G.Walk u v) (n : ℕ) (hn : n < p.support.length),
        p.support[n]'hn = p.getVert n := by
      intro u v p
      induction p with
      | nil =>
        intro n hn
        have hn0 : n = 0 := by simp only [Walk.support_nil, List.length_singleton] at hn; omega
        subst hn0; rfl
      | cons _ _ ih =>
        intro n hn
        cases n with
        | zero => rfl
        | succ j =>
          simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
          exact ih j (by simp only [Walk.support_cons, List.length_cons] at hn; omega)
    exact hsup w w c (m + 1) (by rw [c.length_support, hlen]; omega)
  have hinj : ∀ a b (ha : a < 4) (hb : b < 4), c.support.tail[a]'(by omega) = c.support.tail[b]'(by omega) → a = b := by
    intro a b ha hb heq
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) heq)
  have h02 : c.getVert 0 ≠ c.getVert 2 := by
    intro heq
    have h1 : c.support.tail[3]'(by omega) = c.getVert 0 := by
      have h4 : 3 + 1 = c.length := by omega
      rw [hget 3 (by omega), h4, c.getVert_length, c.getVert_zero]
    have h2 : c.support.tail[1]'(by omega) = c.getVert 2 := hget 1 (by omega)
    have := hinj 3 1 (by omega) (by omega) (h1.trans (heq.trans h2.symm))
    omega
  have h13 : c.getVert 1 = c.getVert 3 :=
    hC4 (c.getVert 0) (c.getVert 2) (c.getVert 1) (c.getVert 3) h02 h01 h12.symm h30.symm h23
  have h1 : c.support.tail[0]'(by omega) = c.getVert 1 := hget 0 (by omega)
  have h2 : c.support.tail[2]'(by omega) = c.getVert 3 := hget 2 (by omega)
  have := hinj 0 2 (by omega) (by omega) (h1.trans (h13.trans h2.symm))
  omega

private theorem triangle_of_cycle3 {V : Type*} {G : SimpleGraph V}
    {w : V} (c : G.Walk w w) (hlen : c.length = 3) :
    ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a := by
  refine ⟨c.getVert 0, c.getVert 1, c.getVert 2,
    c.adj_getVert_succ (by omega), c.adj_getVert_succ (by omega), ?_⟩
  have h := c.adj_getVert_succ (i := 2) (by omega)
  have h3 : c.getVert 3 = c.getVert 0 := by rw [← hlen, c.getVert_length, c.getVert_zero]
  rwa [h3] at h

def H1 : Prop :=
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
      32 ≤ Fintype.card V → Even (Fintype.card V) → 38 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
      Even (Fintype.card V) → 30 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 9) →
      24 ≤ Fintype.card V → Even (Fintype.card V) → 34 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 9) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 11) →
      28 ≤ Fintype.card V → Even (Fintype.card V) → 34 ≤ Fintype.card V)

def H2 : Prop :=
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5) →
      Even (Fintype.card V) → 26 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
      (∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧ (∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y)) →
      Even (Fintype.card V) → 26 ≤ Fintype.card V)

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → G.Connected → ¬ G.IsBipartite → Even (Fintype.card V) → 26 ≤ Fintype.card V →
    (∀ w (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∀ w (c : G.Walk w w), c.IsCycle → 6 ≤ c.length) → 30 ≤ Fintype.card V) →
    ((∀ w (c : G.Walk w w), c.IsCycle → 6 ≤ c.length ∧ c.length ≠ 7) → 34 ≤ Fintype.card V) →
    ((∀ w (c : G.Walk w w), c.IsCycle → 7 ≤ c.length) → 38 ≤ Fintype.card V) →
    (∀ d, (∀ w (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) → 1 + 3 * (2 ^ d - 1) ≤ Fintype.card V) →
    (∀ d, (∀ w (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length) → 2 * (2 ^ d - 1) ≤ Fintype.card V) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y, y ∉ S) → ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v0, ¬ (G.induce {u | u ≠ v0}).IsBipartite) → (∀ u, ∃ v, ∀ p : G.Walk u v, 4 ≤ p.length) →
    (∃ (k : ℕ) (f : Fin k → V), 5 ≤ k ∧ Function.Injective f ∧ ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) → ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) → (∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) → (∀ (T : Set V) (K : SimpleGraph T) j (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1), T.Nonempty → T ≠ Set.univ → (∀ a : T, ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) → (∀ a b h, (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) → (∀ a b h (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) → (∀ a b h c d h', s(a, b) ≠ s(c, d) → ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → G.Connected → ¬ G.IsBipartite → Even (Fintype.card V) → 26 ≤ Fintype.card V →
    (∀ w (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧ ∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y) →
    (∀ k w (c : G.Walk w w), 2 ≤ k → c.IsCycle → c.length = 2 ^ k + 1 → Odd (Finset.univ.filter fun i : Fin c.length => ∀ x y, G.Adj (c.getVert i.val) x → G.Adj (c.getVert i.val) y → ¬ G.Adj x y).card) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y, y ∉ S) → ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v0, ¬ (G.induce {u | u ≠ v0}).IsBipartite) → (∀ u, ∃ v, ∀ p : G.Walk u v, 4 ≤ p.length) →
    (∃ (k : ℕ) (f : Fin k → V), 5 ≤ k ∧ Function.Injective f ∧ ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) → ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) → (∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) → (∀ (T : Set V) (K : SimpleGraph T) j (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1), T.Nonempty → T ≠ Set.univ → (∀ a : T, ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) → (∀ a b h, (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) → (∀ a b h (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) → (∀ a b h c d h', s(a, b) ≠ s(c, d) → ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R6.H1 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hreg hconn hnbip hC4 hIdent hProj hSubdiv
  let : DecidableEq V := Classical.decEq V
  by_contra hnoDyadic
  have hreg_cl : ∀ v : V,
      @SimpleGraph.degree V G v
        (@Subtype.fintype V _ (fun a => @SimpleGraph.neighborSet.memDecidable V G v (fun x y => Classical.propDecidable (G.Adj x y)) a) _) = 3 := fun v => by
    rw [← hreg v]
    simp only [SimpleGraph.degree]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  have hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 :=
    no_c4_of_unique_common_nbr hC4
  have hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8 := fun w c hc hlen =>
    hnoDyadic ⟨3, w, c, by omega, hc, by simpa using hlen⟩
  have hno16 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 16 := fun w c hc hlen =>
    hnoDyadic ⟨4, w, c, by omega, hc, by simpa using hlen⟩
  have heven : Even (Fintype.card V) := R6Core.even_card_of_cubic G hreg
  have hne : Nonempty V := hconn.nonempty
  have h2conn := R6Core.r6_two_connected hreg hconn (fun _ _ hxy => R6Core.r6_bridgeless hIdent hxy)
  have htau2 : ∀ v0 : V, ¬ (G.induce {u | u ≠ v0}).IsBipartite :=
    R6Core.r6_odd_cycle_transversal_ge_two hreg hnbip
  have hhole5 := @R6HoleP5.exists_hole_ge_five V G _ _ _ hne (fun v => by rw [hreg v])
    (fun ⟨w, c, hc, hlen⟩ => hno4 w c hc hlen)
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · -- Mixed triangle / triangle-free branch (`H4`): claw-free graphs are eliminated by `r6_not_claw_free`.
    have hntri : ∃ v0 : V, ∀ x y, G.Adj v0 x → G.Adj v0 y → ¬ G.Adj x y :=
      R6Triangles.r6_not_claw_free hreg hnbip hC4 hIdent hnoDyadic
    have hiface := R6Triangles.r6_tri_trifree_interface hconn htri hntri
    have h26 : 26 ≤ Fintype.card V :=
      hH2.2 V G hreg (fun w c hc => ⟨hno4 w c hc, hno8 w c hc, hno16 w c hc⟩) hiface heven
    have hecc := R6Core.r6_eccentricity_ge_four hreg (by omega)
    have hpar : ∀ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k → c.IsCycle → c.length = 2 ^ k + 1 →
        Odd (Finset.univ.filter fun i : Fin c.length =>
          ∀ x y, G.Adj (c.getVert i.val) x → G.Adj (c.getVert i.val) y → ¬ G.Adj x y).card := by
      intro k w c hk hc hlen
      have hodd := R6Triangles.r6_pow2_plus1_odd_trifree hreg hC4 hnoDyadic hk c hc hlen
      convert hodd
    obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
      hH4 V G hreg hconn hnbip heven h26
        (fun w c hc => ⟨hno4 w c hc, hno8 w c hc, hno16 w c hc⟩)
        hiface hpar h2conn htau2 hecc hhole5 hIdent hProj hSubdiv
    exact hnoDyadic ⟨k, v, c, by omega, hc, hlen⟩
  · -- Triangle-free branch (`H3`).
    have hno3 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 := fun w c _ hlen =>
      htri (triangle_of_cycle3 c hlen)
    have hge34_no57 : (∀ (w : V) (c : G.Walk w w), c.IsCycle → 6 ≤ c.length ∧ c.length ≠ 7) →
        34 ≤ Fintype.card V := by
      intro hg
      obtain ⟨m, hm1, ⟨w0, c0, hc0, hc0len⟩, hmin⟩ :=
        R6Girth.exists_shortest_odd_cycle_of_not_bipartite hconn hnbip
      have hshort : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → Odd c'.length → 2 * m + 1 ≤ c'.length := by
        intro w c' hc' ⟨k, hk⟩
        have h3 := hc'.three_le_length
        by_contra hlt
        exact hmin k (by omega) (by omega) ⟨w, c', hc', hk⟩
      have hm4 : 4 ≤ m := by
        have h := hg w0 c0 hc0
        omega
      by_cases hm4eq : m = 4
      · subst hm4eq
        have h24 := R6OddCycle.shortest_odd_c9_card_ge_24 hreg_cl hno4 hno8 c0 hc0 hc0len hshort
        exact hH1.2.2.1 V G hreg
          (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, fun h5 => by have := (hg w c hc).1; omega,
            (hg w c hc).2, hno8 w c hc⟩)
          ⟨w0, c0, hc0, hc0len⟩ h24 heven
      · by_cases hm5eq : m = 5
        · subst hm5eq
          have h28 := R6OddCycle.shortest_odd_c11_card_ge_28 hreg_cl hno4 hno8 c0 hc0 hc0len hshort
          exact hH1.2.2.2 V G hreg
            (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, fun h5 => by have := (hg w c hc).1; omega,
              (hg w c hc).2, hno8 w c hc, fun h9 => hmin 4 (by omega) (by omega) ⟨w, c, hc, h9⟩⟩)
            ⟨w0, c0, hc0, hc0len⟩ h28 heven
        · exact R6OddCycle.shortest_odd_ge13_card_ge_34 hreg_cl hno4 hno8 (by omega) c0 hc0 hc0len hshort
    have hge30_g6 : (∀ (w : V) (c : G.Walk w w), c.IsCycle → 6 ≤ c.length) →
        30 ≤ Fintype.card V := by
      intro hg6
      by_cases hC7 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7
      · exact hH1.2.1 V G hreg
          (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, fun h5 => by have := hg6 w c hc; omega,
            hno8 w c hc⟩)
          hC7 heven
      · have h34 := hge34_no57 (fun w c hc => ⟨hg6 w c hc, fun h7 => hC7 ⟨w, c, hc, h7⟩⟩)
        omega
    have hge38_g7 : (∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length) →
        38 ≤ Fintype.card V := by
      intro hg7
      by_cases hC7 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7
      · have h32 := R6Girth.cubic_girth7_no_c8_ge_32 hreg_cl hconn hg7 hno8
        exact hH1.1 V G hreg
          (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, fun h5 => by have := hg7 w c hc; omega,
            fun h6 => by have := hg7 w c hc; omega, hno8 w c hc, hno16 w c hc⟩)
          hC7 h32 heven
      · have hg9 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * 4 + 1 ≤ c.length := by
          intro w c hc
          have h7 := hg7 w c hc
          have hne7 : c.length ≠ 7 := fun h => hC7 ⟨w, c, hc, h⟩
          have hne8 := hno8 w c hc
          omega
        have h46 := R6Girth.cubic_moore_tree_bound hreg_cl hconn hg9
        omega
    have h26 : 26 ≤ Fintype.card V := by
      by_cases hC5 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5
      · exact hH2.1 V G hreg (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, hno8 w c hc⟩) hC5 heven
      · have hg6 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 6 ≤ c.length := by
          intro w c hc
          have h3 := hc.three_le_length
          have hne3 := hno3 w c hc
          have hne4 := hno4 w c hc
          have hne5 : c.length ≠ 5 := fun h => hC5 ⟨w, c, hc, h⟩
          omega
        have h30 := hge30_g6 hg6
        omega
    have hecc := R6Core.r6_eccentricity_ge_four hreg (by omega)
    obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
      hH3 V G hreg hconn hnbip heven h26
        (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, hno8 w c hc, hno16 w c hc⟩)
        hge30_g6 hge34_no57 hge38_g7
        (fun d hg => R6Girth.cubic_moore_tree_bound hreg_cl hconn hg)
        (fun d hg => R6Girth.cubic_even_girth_moore_bound hreg_cl hconn hg)
        h2conn htau2 hecc hhole5 hIdent hProj hSubdiv
    exact hnoDyadic ⟨k, v, c, by omega, hc, hlen⟩

end OMA.R_Erdos64_erdos_64_R6_H1_R1
