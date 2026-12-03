import OMAReductions.R_Erdos64_erdos_64_R6
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Tauto

-- Reduction Erdos64.erdos_64.R6.H2.R1 of step Erdos64.erdos_64.R6.H2
-- Credit: @animeinc

/-!
Structural reduction of the non-cubic branch `Erdos64.erdos_64.R6.H2` of Erdős Problem 64.

Using the `minDegree >= 3`, high-degree independent set, degree-3 neighbor, connectivity,
non-bipartiteness, `C4`-free, Identification, Projection, and Subdivision hypotheses of `R6.H2`,
we establish purely analytically:
1. Bridgelessness: every edge lies on a triangle or a `(2^k + 1)`-cycle (`k >= 2`) via
   Identification.
2. Exact degree-4 2+2 cut-vertex characterization (`R6H2Core.r6h2_cut_vertex_deg4`): via
   `Subdivision (j = 0)` + bridgelessness, neither degree-3 vertices nor vertices of degree `>= 5`
   can ever be cut-vertices; every cut-vertex has exact degree 4 with a 2+2 split.
3. High-degree independent-set projection expansion (`R6H2Core.r6h2_high_expansion`): combining
   `Projection` with the high-degree independent set and degree-3 neighbor axioms gives
   `3 * |H| + 1 <= |V|` and `2 * |H| + sum_{u in H} deg(u) + 1 <= 2 * |V|`, plus existence of a
   degree-3 vertex with a unique high-degree neighbor.
4. High-degree 2-ball bounds (`1 + 2 * deg(v) <= |V|`, and `1 + 3 * deg(v) <= |V|` when
   triangle-free at `v`), unified degree-boosted odd-girth (`1 + deg(r) * (2^d - 1) <= |V|`) and
   even-girth (`2 + (deg(r1) + deg(r2) - 2) * (2^(d - 1) - 1) <= |V|`) Moore tree bounds, and an
   induced hole of length `>= 5` (Dirac simplicial vertex theorem).

We split `Erdos64.erdos_64.R6.H2` into four hypotheses:
- `H1`: monotone `minDegree >= 3` finite exclusions for girth `>= 6` (`girth >= 6 => 28 <= |V|`,
  `girth >= 7 => 42 <= |V|`, uniformly for all maximum degrees `>= 4`).
- `H2`: monotone `minDegree >= 3` finite exclusions for general (`21 <= |V|`) and
  triangle-free (`24 <= |V|`) non-cubic graphs (uniformly for all maximum degrees `>= 4`).
- `H3`: triangle-containing non-cubic core (`21 <= |V|`, bridgeless, degree-4 cut-vertex
  theorem, `3 * |H| + 1 <= |V|`, `1 + 2 * deg(v) <= |V|`, induced hole `>= 5`, plus Identification,
  Projection, Subdivision; target `k >= 5`).
- `H4`: triangle-free non-cubic core (`24 <= |V|`, `girth >= 6 => 28 <= |V|`,
  `girth >= 7 => 42 <= |V|`, degree-boosted odd/even Moore bounds, bridgeless, degree-4
  cut-vertex theorem, `3 * |H| + 1 <= |V|`, plus Identification, Projection, Subdivision;
  target `k >= 5`).
-/

namespace R6H2Core

open SimpleGraph Finset
open scoped Classical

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

/-- From `R6.H2` Identification: every edge lies on a simple cycle of length `2^k + 1` (`1 <= k`). -/
theorem r6h2_edge_covered_all {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hIdent : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k)
    {x y : V} (hxy : G.Adj x y) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧
      s(x, y) ∈ c.edges := by
  by_cases htri : ∃ w, G.Adj x w ∧ G.Adj y w
  · obtain ⟨w, hxw, hyw⟩ := htri
    have hpath : (Walk.cons hxw (Walk.cons hyw.symm Walk.nil)).IsPath := by
      rw [Walk.isPath_def]
      simp [Walk.support_cons, hxw.ne, hxy.ne, hyw.ne.symm]
    obtain ⟨c, hc, hcl, hce⟩ :=
      cycle_of_path_and_adj hxy (Walk.cons hxw (Walk.cons hyw.symm Walk.nil)) hpath (by simp)
    exact ⟨1, y, c, le_rfl, hc, by simpa using hcl, hce⟩
  · push Not at htri
    obtain ⟨k, p, hk, hp, hlen⟩ :=
      hIdent x y hxy.ne (fun w hxw hyw => (htri w hxw hyw).elim)
    have h2 : 2 ≤ p.length := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    obtain ⟨c, hc, hcl, hce⟩ := cycle_of_path_and_adj hxy p hp h2
    exact ⟨k, y, c, by omega, hc, by omega, hce⟩

/-- Every edge of an `R6.H2` graph is non-bridge (lies on a simple cycle). -/
theorem r6h2_bridgeless {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hIdent : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k)
    {x y : V} (hxy : G.Adj x y) : ¬ G.IsBridge s(x, y) := by
  obtain ⟨_, w, c, _, hc, _, hce⟩ := r6h2_edge_covered_all hIdent hxy
  rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hxy)]
  intro hno
  exact hno c hc hce

/-- Helper: extracting 3 distinct elements from a Finset of cardinality at least 3. -/
private theorem exists_three_distinct_of_card_ge_three {α : Type*} {s : Finset α}
    (h : 3 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h2 : 2 ≤ (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb').1
  have hb : b ∈ s := (Finset.mem_erase.mp hb').2
  have h1 : 1 ≤ ((s.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb']; omega
  obtain ⟨c, hc''⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc'').1
  have hc' : c ∈ s.erase a := (Finset.mem_erase.mp hc'').2
  have hca : c ≠ a := (Finset.mem_erase.mp hc').1
  have hc : c ∈ s := (Finset.mem_erase.mp hc').2
  exact ⟨a, ha, b, hb, c, hc, hba.symm, hca.symm, hcb.symm⟩

/-- Exact degree-4 2+2 cut-vertex characterization via `Subdivision (j = 0)` + bridgelessness:
if `a` separates `S \ {a}` from `Sᶜ`, then `a` has EXACTLY 2 neighbors on each side and
`G.degree a = 4`. In particular, neither degree-3 vertices nor vertices of degree `>= 5` can
ever be cut-vertices. -/
theorem r6h2_cut_vertex_deg4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v, 3 ≤ G.degree v) (hconn : G.Connected)
    (hbr : ∀ ⦃x y : V⦄, G.Adj x y → ¬ G.IsBridge s(x, y))
    (hSubdiv : ∀ (T : Set V) (K : SimpleGraph T) (j : ℕ) (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1),
      T.Nonempty → T ≠ Set.univ →
      (∀ a : T, ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) →
      (∀ a b (h : K.Adj a b), (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) →
      (∀ a b (h : K.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) →
      (∀ a b (h : K.Adj a b) c d (h' : K.Adj c d), s(a, b) ≠ s(c, d) →
        ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False)
    (a : V) (S : Set V) (haS : a ∈ S)
    (hA_ne : ∃ x ∈ S, x ≠ a) (hB_ne : ∃ y : V, y ∉ S)
    (hsep : ∀ x ∈ S, x ≠ a → ∀ y, y ∉ S → ¬ G.Adj x y) :
    G.degree a = 4 ∧
      (G.neighborFinset a ∩ Finset.univ.filter (fun v => v ∈ S ∧ v ≠ a)).card = 2 ∧
      (G.neighborFinset a ∩ Finset.univ.filter (fun v => v ∉ S)).card = 2 := by
  obtain ⟨x₀, hx₀S, hx₀a⟩ := hA_ne
  obtain ⟨y₀, hy₀S⟩ := hB_ne
  let A : Finset V := Finset.univ.filter (fun v => v ∈ S ∧ v ≠ a)
  let B : Finset V := Finset.univ.filter (fun v => v ∉ S)
  let NA : Finset V := G.neighborFinset a ∩ A
  let NB : Finset V := G.neighborFinset a ∩ B
  have hdisj : Disjoint NA NB := Finset.disjoint_left.mpr fun v hvA hvB =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp hvB).2).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hvA).2).2.1
  have hunion : NA ∪ NB = G.neighborFinset a := by
    ext v
    simp only [NA, NB, A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hva : v ≠ a := ((G.mem_neighborFinset a v).mp hv).ne.symm
      by_cases hvS : v ∈ S
      · exact Or.inl ⟨hv, hvS, hva⟩
      · exact Or.inr ⟨hv, hvS⟩
  have hdeg_split : G.degree a = NA.card + NB.card := by
    rw [← G.card_neighborFinset_eq_degree, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hside_ge2 : ∀ (T : Finset V) (t₀ : V), t₀ ∈ T → a ∉ T →
      (∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T ∨ v = a) →
      2 ≤ (G.neighborFinset a ∩ T).card := by
    intro T t₀ ht₀ haT hTbd
    by_contra hlt2
    have hcard1 : (G.neighborFinset a ∩ T).card ≤ 1 := by omega
    by_cases h0 : (G.neighborFinset a ∩ T).card = 0
    · obtain ⟨p⟩ := hconn t₀ a
      have hstay : ∀ z ∈ p.support, z ∈ T := by
        have aux : ∀ {u v : V} (q : G.Walk u v), u ∈ T → ∀ z ∈ q.support, z ∈ T := by
          intro u v q hu
          induction q with
          | nil =>
            intro z hz
            simp only [Walk.support_nil, List.mem_singleton] at hz
            exact hz ▸ hu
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
      have hu_mem : u ∈ G.neighborFinset a ∩ T := by
        rw [hu_eq]; exact Finset.mem_singleton_self u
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
  have hside_le2 : ∀ (T : Finset V) (out : V), out ∉ T → out ≠ a → a ∉ T →
      (∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T ∨ v = a) →
      (G.neighborFinset a ∩ T).card ≤ 2 := by
    intro T out houtT houta haT hTbd
    by_contra hgt2
    have hge3 : 3 ≤ (G.neighborFinset a ∩ T).card := by omega
    let U : Set V := {v : V | v ∈ T ∨ v = a}
    have hU_ne : U.Nonempty := ⟨a, Or.inr rfl⟩
    have hU_proper : U ≠ Set.univ := by
      intro huniv
      have hmem : out ∈ U := by rw [huniv]; trivial
      rcases hmem with h | h
      · exact houtT h
      · exact houta h
    refine hSubdiv U (G.induce U) 0
      (fun u v huv => Walk.cons (show G.Adj u.1 v.1 from huv) Walk.nil) hU_ne hU_proper ?_ ?_ ?_ ?_
    · intro ⟨u, huU⟩
      by_cases hua : u = a
      · subst hua
        obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ :=
          exists_three_distinct_of_card_ge_three hge3
        refine ⟨⟨b, Or.inl (Finset.mem_inter.mp hb).2⟩,
                ⟨c, Or.inl (Finset.mem_inter.mp hc).2⟩,
                ⟨d, Or.inl (Finset.mem_inter.mp hd).2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun h => hbc (congrArg Subtype.val h)
        · exact fun h => hbd (congrArg Subtype.val h)
        · exact fun h => hcd (congrArg Subtype.val h)
        · exact (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
        · exact (G.mem_neighborFinset u c).mp (Finset.mem_inter.mp hc).1
        · exact (G.mem_neighborFinset u d).mp (Finset.mem_inter.mp hd).1
      · have huT : u ∈ T := huU.resolve_right hua
        have hdeg_u : 3 ≤ (G.neighborFinset u).card := by
          rw [G.card_neighborFinset_eq_degree]; exact hmin u
        obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ :=
          exists_three_distinct_of_card_ge_three hdeg_u
        have hub : G.Adj u b := (G.mem_neighborFinset u b).mp hb
        have huc : G.Adj u c := (G.mem_neighborFinset u c).mp hc
        have hud : G.Adj u d := (G.mem_neighborFinset u d).mp hd
        refine ⟨⟨b, hTbd u huT b hub⟩, ⟨c, hTbd u huT c huc⟩, ⟨d, hTbd u huT d hud⟩,
          ?_, ?_, ?_, hub, huc, hud⟩
        · exact fun h => hbc (congrArg Subtype.val h)
        · exact fun h => hbd (congrArg Subtype.val h)
        · exact fun h => hcd (congrArg Subtype.val h)
    · intro u v huv
      have huv' : G.Adj u.1 v.1 := huv
      refine ⟨?_, rfl⟩
      rw [Walk.isPath_def]
      simp [Walk.support_cons, huv'.ne]
    · intro u v huv c hc
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · intro u v huv _ _ _ _ x hx _
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      · exact u.2
      · exact v.2
  have hAbd : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A ∨ v = a := by
    intro u hu v huv
    have ⟨huS, hua⟩ := (Finset.mem_filter.mp hu).2
    by_cases hvS : v ∈ S
    · by_cases hva : v = a
      · exact Or.inr hva
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hva⟩)
    · exact (hsep u huS hua v hvS huv).elim
  have hBbd : ∀ u ∈ B, ∀ v, G.Adj u v → v ∈ B ∨ v = a := by
    intro u hu v huv
    have huS := (Finset.mem_filter.mp hu).2
    by_cases hvS : v ∈ S
    · by_cases hva : v = a
      · exact Or.inr hva
      · exact (hsep v hvS hva u huS huv.symm).elim
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩)
  have hNA_ge2 : 2 ≤ NA.card :=
    hside_ge2 A x₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀S, hx₀a⟩) (by simp [A]) hAbd
  have hNB_ge2 : 2 ≤ NB.card :=
    hside_ge2 B y₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀S⟩) (by simp [B, haS]) hBbd
  have hy₀a : y₀ ≠ a := fun h => hy₀S (h ▸ haS)
  have hNA_le2 : NA.card ≤ 2 :=
    hside_le2 A y₀ (by simp [A, hy₀S]) hy₀a (by simp [A]) hAbd
  have hNB_le2 : NB.card ≤ 2 :=
    hside_le2 B x₀ (by simp [B, hx₀S]) hx₀a (by simp [B, haS]) hBbd
  exact ⟨by omega, by change NA.card = 2; omega, by change NB.card = 2; omega⟩

/-- Projection expansion for ANY nonempty subset `S` of high-degree vertices `H = {v | 3 < deg v}`:
since `H` is independent (`hHind`) and every vertex has a degree-3 neighbor (`hdeg3nbr`),
no vertex has `>= 3` neighbors in `S`. Hence `hProj` produces a vertex with EXACTLY 1 neighbor
in `S`, giving `(sum_{u in S} deg u) + 1 <= 2 * |N(S)|`. -/
theorem r6h2_high_subset_projection {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hdeg3nbr : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (hProj : ∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c)
    (S : Finset V) (hSne : S.Nonempty) (hS : ∀ u ∈ S, 3 < G.degree u) :
    (∃ w : V, G.degree w = 3 ∧ ∃ a ∈ S, G.Adj w a ∧ ∀ b ∈ S, G.Adj w b → b = a) ∧
      (∑ u ∈ S, G.degree u) + 1 ≤ 2 * (Finset.univ.filter (fun v => ∃ u ∈ S, G.Adj v u)).card := by
  have hSind : ∀ a ∈ (S : Set V), ∀ b ∈ (S : Set V), ¬ G.Adj a b := by
    intro a ha b hb hab
    have h3 := hHind hab
    have ha' := hS a ha
    have hb' := hS b hb
    omega
  have hle2 : ∀ v : V, (G.neighborFinset v ∩ S).card ≤ 2 := by
    intro v
    by_cases hv : 3 < G.degree v
    · have hempty : G.neighborFinset v ∩ S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu).1
        have hu' := hS u (Finset.mem_inter.mp hu).2
        have h3 := hHind hvu
        omega
      rw [hempty, Finset.card_empty]; omega
    · have hv3 : G.degree v = 3 := by have := hmin v; omega
      obtain ⟨b, hvb, hb3⟩ := hdeg3nbr v
      have hb_not_S : b ∉ S := fun hbS => by have := hS b hbS; omega
      have hsub : G.neighborFinset v ∩ S ⊆ (G.neighborFinset v).erase b := by
        intro u hu
        have huS := (Finset.mem_inter.mp hu).2
        refine Finset.mem_erase.mpr ⟨fun hub => hb_not_S (hub ▸ huS), (Finset.mem_inter.mp hu).1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v b).mpr hvb),
        G.card_neighborFinset_eq_degree, hv3] at hle
      exact hle
  obtain ⟨w, hw⟩ := hProj (S : Set V) hSne hSind
  have hw_uniq : ∃ a ∈ S, G.Adj w a ∧ ∀ b ∈ S, G.Adj w b → b = a := by
    rcases hw with h1 | ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hwa, hwb, hwc⟩
    · exact h1
    · exfalso
      have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset w ∩ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr hwa, ha⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr hwb, hb⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr hwc, hc⟩
      have h3card : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      have := hle2 w
      omega
  obtain ⟨a₀, ha₀S, hwa₀, ha₀_uniq⟩ := hw_uniq
  have hw3 : G.degree w = 3 := by
    have h3 := hHind hwa₀
    have ha₀' := hS a₀ ha₀S
    omega
  refine ⟨⟨w, hw3, a₀, ha₀S, hwa₀, ha₀_uniq⟩, ?_⟩
  let N : Finset V := Finset.univ.filter (fun v => ∃ u ∈ S, G.Adj v u)
  have hwN : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀, ha₀S, hwa₀⟩
  have hw_card1 : (G.neighborFinset w ∩ S).card = 1 := by
    have heq : G.neighborFinset w ∩ S = {a₀} := by
      ext x
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun ⟨hwx, hxS⟩ => ha₀_uniq x hxS hwx, fun hx => hx ▸ ⟨hwa₀, ha₀S⟩⟩
    rw [heq, Finset.card_singleton]
  have hsum_eq : ∑ u ∈ S, G.degree u = ∑ v ∈ N, (G.neighborFinset v ∩ S).card := by
    have hlhs : ∑ u ∈ S, G.degree u = ∑ u ∈ S, (G.neighborFinset u ∩ N).card := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp only [N, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun huv => ⟨huv, u, hu, huv.symm⟩, fun h => h.1⟩
    rw [hlhs]
    trans ∑ u ∈ S, ∑ v ∈ N, if G.Adj u v then 1 else 0
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext v
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter, and_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext u
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter,
        SimpleGraph.adj_comm, and_comm]
  have hsum_le : ∑ v ∈ N, (G.neighborFinset v ∩ S).card + 1 ≤ 2 * N.card := by
    rw [← Finset.add_sum_erase _ _ hwN, hw_card1]
    have hrest : ∑ v ∈ N.erase w, (G.neighborFinset v ∩ S).card ≤
        ∑ _v ∈ N.erase w, 2 := Finset.sum_le_sum fun v _ => hle2 v
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem hwN] at hrest
    have hpos : 1 ≤ N.card := Finset.card_pos.mpr ⟨w, hwN⟩
    omega
  change (∑ u ∈ S, G.degree u) + 1 ≤ 2 * N.card
  omega

/-- Global high-degree expansion bounds for `R6.H2`: letting `H = {v | 3 < G.degree v}`,
`2 * |H| + sum_{u in H} deg(u) + 1 <= 2 * |V|`, `3 * |H| + 1 <= |V|`, and there exists a
degree-3 vertex with a unique neighbor in `H`. -/
theorem r6h2_high_expansion {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v, 3 ≤ G.degree v) (hhi : ∃ v, 3 < G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hdeg3nbr : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (hProj : ∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) :
    let H := Finset.univ.filter (fun v : V => 3 < G.degree v)
    2 * H.card + (∑ u ∈ H, G.degree u) + 1 ≤ 2 * Fintype.card V ∧
      3 * H.card + 1 ≤ Fintype.card V ∧
      ∃ w : V, G.degree w = 3 ∧ ∃ a : V, 3 < G.degree a ∧ G.Adj w a ∧
        ∀ b : V, 3 < G.degree b → G.Adj w b → b = a := by
  intro H
  obtain ⟨v₀, hv₀⟩ := hhi
  have hHne : H.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  have hH : ∀ u ∈ H, 3 < G.degree u := fun u hu => (Finset.mem_filter.mp hu).2
  obtain ⟨⟨w, hw3, a, haH, hwa, huniq⟩, hexp⟩ :=
    r6h2_high_subset_projection hmin hHind hdeg3nbr hProj H hHne hH
  let N : Finset V := Finset.univ.filter (fun v => ∃ u ∈ H, G.Adj v u)
  have hexp' : (∑ u ∈ H, G.degree u) + 1 ≤ 2 * N.card := hexp
  have hdisj : Disjoint H N := Finset.disjoint_left.mpr fun v hvH hvN => by
    obtain ⟨u, huH, hvu⟩ := (Finset.mem_filter.mp hvN).2
    have h3 := hHind hvu
    have hv' := hH v hvH
    have hu' := hH u huH
    omega
  have hHN_le : H.card + N.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsum_ge : 4 * H.card ≤ ∑ u ∈ H, G.degree u := by
    have := Finset.sum_le_sum (s := H) (f := fun _ => 4) (g := fun u => G.degree u)
      (fun u hu => by have := hH u hu; omega)
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
  refine ⟨by omega, by omega, w, hw3, a, hH a haH, hwa, fun b hb hwb =>
    huniq b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) hwb⟩

/-- High-degree 2-ball bounds for `R6.H2`:
for any vertex `v` with `3 < G.degree v`, no `C_4` implies:
1. `1 + 2 * G.degree v <= Fintype.card V` (always), and
2. `1 + 3 * G.degree v <= Fintype.card V` if `v` lies in no triangle. -/
theorem r6h2_high_ball_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (v : V) :
    1 + 2 * G.degree v ≤ Fintype.card V ∧
      ((∀ u w, G.Adj v u → G.Adj v w → ¬ G.Adj u w) → 1 + 3 * G.degree v ≤ Fintype.card V) := by
  let L1 : Finset V := G.neighborFinset v
  let B1 : Finset V := insert v L1
  have hv_not_L1 : v ∉ L1 := fun h => ((G.mem_neighborFinset v v).mp h).ne rfl
  have hL1_card : L1.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hB1_card : B1.card = 1 + G.degree v := by
    rw [Finset.card_insert_of_notMem hv_not_L1, hL1_card]; omega
  let Out : V → Finset V := fun u => G.neighborFinset u \ B1
  have hdisj_out : Set.PairwiseDisjoint (L1 : Set V) Out := by
    intro u1 hu1 u2 hu2 hne
    change Disjoint (Out u1) (Out u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hvu1 : G.Adj v u1 := (G.mem_neighborFinset v u1).mp hu1
    have hvu2 : G.Adj v u2 := (G.mem_neighborFinset v u2).mp hu2
    have hu1w : G.Adj u1 w := (G.mem_neighborFinset u1 w).mp (Finset.mem_sdiff.mp hw1).1
    have hu2w : G.Adj u2 w := (G.mem_neighborFinset u2 w).mp (Finset.mem_sdiff.mp hw2).1
    have hwv : w = v := hC4 u1 u2 w v hne hu1w hu2w hvu1.symm hvu2.symm
    exact (Finset.mem_sdiff.mp hw1).2 (hwv ▸ Finset.mem_insert_self v L1)
  have hdisj_B1 : Disjoint B1 (L1.biUnion Out) := by
    rw [Finset.disjoint_right]
    intro w hw
    obtain ⟨u, _, hwu⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_sdiff.mp hwu).2
  have htotal : B1.card + ∑ u ∈ L1, (Out u).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj_out, ← Finset.card_union_of_disjoint hdisj_B1]
    exact Finset.card_le_univ _
  have hL1_nbr_le1 : ∀ u ∈ L1, (G.neighborFinset u ∩ L1).card ≤ 1 := by
    intro u hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    rw [Finset.card_le_one]
    intro w1 hw1 w2 hw2
    have huw1 : G.Adj u w1 := (G.mem_neighborFinset u w1).mp (Finset.mem_inter.mp hw1).1
    have hvw1 : G.Adj v w1 := (G.mem_neighborFinset v w1).mp (Finset.mem_inter.mp hw1).2
    have huw2 : G.Adj u w2 := (G.mem_neighborFinset u w2).mp (Finset.mem_inter.mp hw2).1
    have hvw2 : G.Adj v w2 := (G.mem_neighborFinset v w2).mp (Finset.mem_inter.mp hw2).2
    exact hC4 u v w1 w2 hvu.ne.symm huw1 hvw1 huw2 hvw2
  have hOut_ge1 : ∀ u ∈ L1, 1 ≤ (Out u).card := by
    intro u hu
    have hdeg_u : 3 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hmin u
    have hsub : G.neighborFinset u ∩ B1 ⊆ insert v (G.neighborFinset u ∩ L1) := by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | hxL1
      · exact Finset.mem_insert_self x _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxL1⟩)
    have hB1_le2 : (G.neighborFinset u ∩ B1).card ≤ 2 := by
      calc (G.neighborFinset u ∩ B1).card
          ≤ (insert v (G.neighborFinset u ∩ L1)).card := Finset.card_le_card hsub
        _ ≤ (G.neighborFinset u ∩ L1).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 := by have := hL1_nbr_le1 u hu; omega
    have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u) B1
    change (Out u).card + (G.neighborFinset u ∩ B1).card = (G.neighborFinset u).card at hsplit
    omega
  constructor
  · have hsum1 : L1.card ≤ ∑ u ∈ L1, (Out u).card := by
      have := Finset.sum_le_sum (s := L1) (f := fun _ => 1) (g := fun u => (Out u).card) hOut_ge1
      simpa using this
    omega
  · intro hnotri
    have hOut_ge2 : ∀ u ∈ L1, 2 ≤ (Out u).card := by
      intro u hu
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have hdeg_u : 3 ≤ (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hmin u
      have hsub : G.neighborFinset u ∩ B1 ⊆ {v} := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | hxL1
        · exact Finset.mem_singleton_self x
        · exfalso
          exact hnotri u x hvu ((G.mem_neighborFinset v x).mp hxL1)
            ((G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1)
      have hB1_le1 : (G.neighborFinset u ∩ B1).card ≤ 1 := by
        calc (G.neighborFinset u ∩ B1).card
            ≤ ({v} : Finset V).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton v
      have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u) B1
      change (Out u).card + (G.neighborFinset u ∩ B1).card = (G.neighborFinset u).card at hsplit
      omega
    have hsum2 : 2 * L1.card ≤ ∑ u ∈ L1, (Out u).card := by
      have := Finset.sum_le_sum (s := L1) (f := fun _ => 2) (g := fun u => (Out u).card) hOut_ge2
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    omega

/-- Any two distinct neighbors of a high-degree vertex are joined by a simple path of length
`2^k` (`2 <= k`), directly from `hC4` and `R6.H2` Identification. -/
theorem r6h2_high_nbrs_2k_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (hIdent : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k)
    {v u1 u2 : V} (hv : 3 < G.degree v) (h1 : G.Adj v u1) (h2 : G.Adj v u2) (hne : u1 ≠ u2) :
    ∃ (k : ℕ) (p : G.Walk u1 u2), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
  refine hIdent u1 u2 hne fun w hu1w hu2w => ?_
  have hwv : w = v := hC4 u1 u2 w v hne hu1w hu2w h1.symm h2.symm
  exact hwv ▸ hv

end R6H2Core

namespace R6H2Girth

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

/-- Degree-boosted odd-girth Moore tree bound for `minDegree >= 3`:
if `G` is connected with `∀ v, 3 ≤ G.degree v` and girth `>= 2 * d + 1`, then for any root `r`,
`1 + G.degree r * (2 ^ d - 1) <= Fintype.card V`. -/
theorem r6h2_moore_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v, 3 ≤ G.degree v) (hconn : G.Connected) {d : ℕ}
    (hgirth : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) (r : V) :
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
theorem r6h2_moore_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v, 3 ≤ G.degree v) (hconn : G.Connected) {d : ℕ} (hd : 1 ≤ d)
    (hgirth : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length)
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

end R6H2Girth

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

namespace OMA.R_Erdos64_erdos_64_R6_H2_R1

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
    (∀ v, 3 ≤ G.degree v) → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) →
    28 ≤ Fintype.card V) ∧
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8) →
    42 ≤ Fintype.card V)

def H2 : Prop :=
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    21 ≤ Fintype.card V) ∧
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8) →
    24 ≤ Fintype.card V)

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree → (∃ v, 3 < G.degree v) → (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) → (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) → G.Connected → ¬ G.IsBipartite → 21 ≤ Fintype.card V →
    (∀ w (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) → (∀ ⦃x y : V⦄, G.Adj x y → ¬ G.IsBridge s(x, y)) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y, y ∉ S) → (∀ x ∈ S, x ≠ a → ∀ y ∉ S, ¬ G.Adj x y) → G.degree a = 4) →
    3 * (Finset.univ.filter fun v : V => 3 < G.degree v).card + 1 ≤ Fintype.card V → (∀ v : V, 1 + 2 * G.degree v ≤ Fintype.card V) →
    (∃ (k : ℕ) (f : Fin k → V), 5 ≤ k ∧ Function.Injective f ∧ ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∀ x y : V, x ≠ y → (∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w) → ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) → (∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) → (∀ (T : Set V) (K : SimpleGraph T) j (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1), T.Nonempty → T ≠ Set.univ → (∀ a : T, ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) → (∀ a b h, (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) → (∀ a b h (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) → (∀ a b h c d h', s(a, b) ≠ s(c, d) → ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree → (∃ v, 3 < G.degree v) → (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) → (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) → G.Connected → ¬ G.IsBipartite → 24 ≤ Fintype.card V →
    (∀ w (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∀ w (c : G.Walk w w), c.IsCycle → 6 ≤ c.length) → 28 ≤ Fintype.card V) → ((∀ w (c : G.Walk w w), c.IsCycle → 7 ≤ c.length) → 42 ≤ Fintype.card V) →
    (∀ d r, (∀ w (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) → 1 + G.degree r * (2 ^ d - 1) ≤ Fintype.card V) →
    (∀ d r1 r2, 1 ≤ d → G.Adj r1 r2 → (∀ w (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length) → 2 + (G.degree r1 + G.degree r2 - 2) * (2 ^ (d - 1) - 1) ≤ Fintype.card V) →
    (∀ ⦃x y : V⦄, G.Adj x y → ¬ G.IsBridge s(x, y)) → (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y, y ∉ S) → (∀ x ∈ S, x ≠ a → ∀ y ∉ S, ¬ G.Adj x y) → G.degree a = 4) →
    3 * (Finset.univ.filter fun v : V => 3 < G.degree v).card + 1 ≤ Fintype.card V →
    (∀ x y : V, x ≠ y → (∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w) → ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) → (∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) → (∀ (T : Set V) (K : SimpleGraph T) j (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1), T.Nonempty → T ≠ Set.univ → (∀ a : T, ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) → (∀ a b h, (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) → (∀ a b h (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) → (∀ a b h c d h', s(a, b) ≠ s(c, d) → ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R6.H2 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hmin hhi hHind hdeg3nbr hconn hnbip hC4 hIdent hProj hSubdiv
  let : DecidableEq V := Classical.decEq V
  by_contra hnoDyadic
  have hdeg_ge3 : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
  have hdeg_cl_eq : ∀ v : V,
      @SimpleGraph.degree V G v
        (@Subtype.fintype V _ (fun a => @SimpleGraph.neighborSet.memDecidable V G v (fun x y => Classical.propDecidable (G.Adj x y)) a) _) = G.degree v := fun v => by
    simp only [SimpleGraph.degree]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  have hmin_cl : ∀ v : V,
      3 ≤ @SimpleGraph.degree V G v
        (@Subtype.fintype V _ (fun a => @SimpleGraph.neighborSet.memDecidable V G v (fun x y => Classical.propDecidable (G.Adj x y)) a) _) := fun v => by
    rw [hdeg_cl_eq v]; exact hdeg_ge3 v
  have hhi_cl : ∃ v : V,
      3 < @SimpleGraph.degree V G v
        (@Subtype.fintype V _ (fun a => @SimpleGraph.neighborSet.memDecidable V G v (fun x y => Classical.propDecidable (G.Adj x y)) a) _) := by
    obtain ⟨v, hv⟩ := hhi; exact ⟨v, by rwa [hdeg_cl_eq v]⟩
  have hHind_cl : ∀ ⦃a b : V⦄, G.Adj a b →
      @SimpleGraph.degree V G a
        (@Subtype.fintype V _ (fun x => @SimpleGraph.neighborSet.memDecidable V G a (fun u w => Classical.propDecidable (G.Adj u w)) x) _) = 3 ∨
      @SimpleGraph.degree V G b
        (@Subtype.fintype V _ (fun x => @SimpleGraph.neighborSet.memDecidable V G b (fun u w => Classical.propDecidable (G.Adj u w)) x) _) = 3 := by
    intro a b hab
    rw [hdeg_cl_eq a, hdeg_cl_eq b]
    exact hHind hab
  have hdeg3nbr_cl : ∀ a : V, ∃ b : V, G.Adj a b ∧
      @SimpleGraph.degree V G b
        (@Subtype.fintype V _ (fun x => @SimpleGraph.neighborSet.memDecidable V G b (fun u w => Classical.propDecidable (G.Adj u w)) x) _) = 3 := by
    intro a
    obtain ⟨b, hab, hb3⟩ := hdeg3nbr a
    exact ⟨b, hab, by rwa [hdeg_cl_eq b]⟩
  have hIdent_cl : ∀ x y : V, x ≠ y →
      (∀ w, G.Adj x w → G.Adj y w →
        3 < @SimpleGraph.degree V G w
          (@Subtype.fintype V _ (fun a => @SimpleGraph.neighborSet.memDecidable V G w (fun u z => Classical.propDecidable (G.Adj u z)) a) _)) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
    intro x y hne hcommon
    exact hIdent x y hne (fun w hxw hyw => by rw [← hdeg_cl_eq w]; exact hcommon w hxw hyw)
  have hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 :=
    no_c4_of_unique_common_nbr hC4
  have hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8 := fun w c hc hlen =>
    hnoDyadic ⟨3, w, c, by omega, hc, by simpa using hlen⟩
  have hno16 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 16 := fun w c hc hlen =>
    hnoDyadic ⟨4, w, c, by omega, hc, by simpa using hlen⟩
  have hne : Nonempty V := hconn.nonempty
  have hbr : ∀ ⦃x y : V⦄, G.Adj x y → ¬ G.IsBridge s(x, y) := fun _ _ hxy =>
    R6H2Core.r6h2_bridgeless hIdent_cl hxy
  have hcut4 : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y, y ∉ S) →
      (∀ x ∈ S, x ≠ a → ∀ y ∉ S, ¬ G.Adj x y) → G.degree a = 4 := by
    intro a S haS hA hB hsep
    have h4 := (R6H2Core.r6h2_cut_vertex_deg4 hmin_cl hconn hbr hSubdiv a S haS hA hB hsep).1
    rwa [hdeg_cl_eq a] at h4
  have hHexp : 3 * (Finset.univ.filter fun v : V => 3 < G.degree v).card + 1 ≤ Fintype.card V := by
    have hraw := (R6H2Core.r6h2_high_expansion hmin_cl hhi_cl hHind_cl hdeg3nbr_cl hProj).2.1
    have hfeq : (Finset.univ.filter fun v : V =>
        3 < @SimpleGraph.degree V G v
          (@Subtype.fintype V _ (fun a => @SimpleGraph.neighborSet.memDecidable V G v (fun x y => Classical.propDecidable (G.Adj x y)) a) _)) =
        (Finset.univ.filter fun v : V => 3 < G.degree v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_cl_eq v]
    rwa [hfeq] at hraw
  have hball : ∀ v : V, 1 + 2 * G.degree v ≤ Fintype.card V := fun v => by
    have hraw := (R6H2Core.r6h2_high_ball_bounds hmin_cl hC4 v).1
    rwa [hdeg_cl_eq v] at hraw
  have hhole5 := @R6HoleP5.exists_hole_ge_five V G _ _ _ hne hdeg_ge3
    (fun ⟨w, c, hc, hlen⟩ => hno4 w c hc hlen)
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · -- Triangle-containing branch (`H3`).
    have hgen : 21 ≤ Fintype.card V :=
      hH2.1 V G hdeg_ge3 hhi hHind (fun w c hc => ⟨hno4 w c hc, hno8 w c hc⟩)
    obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
      hH3 V G hmin hhi hHind hdeg3nbr hconn hnbip hgen
        (fun w c hc => ⟨hno4 w c hc, hno8 w c hc, hno16 w c hc⟩)
        htri hbr hcut4 hHexp hball hhole5 hIdent hProj hSubdiv
    exact hnoDyadic ⟨k, v, c, by omega, hc, hlen⟩
  · -- Triangle-free branch (`H4`).
    have hno3 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 := fun w c _ hlen =>
      htri (triangle_of_cycle3 c hlen)
    have htf : 24 ≤ Fintype.card V :=
      hH2.2 V G hdeg_ge3 hhi hHind (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, hno8 w c hc⟩)
    have hg6 : (∀ w (c : G.Walk w w), c.IsCycle → 6 ≤ c.length) → 28 ≤ Fintype.card V := by
      intro h6
      exact hH1.1 V G hdeg_ge3 hhi hHind
        (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, fun h5 => by have := h6 w c hc; omega, hno8 w c hc⟩)
    have hg7 : (∀ w (c : G.Walk w w), c.IsCycle → 7 ≤ c.length) → 42 ≤ Fintype.card V := by
      intro h7
      exact hH1.2 V G hdeg_ge3 hhi hHind
        (fun w c hc => ⟨hno3 w c hc, hno4 w c hc,
          fun h5 => by have := h7 w c hc; omega,
          fun h6 => by have := h7 w c hc; omega, hno8 w c hc⟩)
    have hmoore_odd : ∀ d r, (∀ w (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) →
        1 + G.degree r * (2 ^ d - 1) ≤ Fintype.card V := by
      intro d r hg
      have hraw := R6H2Girth.r6h2_moore_odd hmin_cl hconn hg r
      rwa [hdeg_cl_eq r] at hraw
    have hmoore_even : ∀ d r1 r2, 1 ≤ d → G.Adj r1 r2 →
        (∀ w (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length) →
        2 + (G.degree r1 + G.degree r2 - 2) * (2 ^ (d - 1) - 1) ≤ Fintype.card V := by
      intro d r1 r2 hd hr12 hg
      have hraw := R6H2Girth.r6h2_moore_even hmin_cl hconn hd hg hr12
      rwa [hdeg_cl_eq r1, hdeg_cl_eq r2] at hraw
    obtain ⟨k, v, c, hk5, hc, hlen⟩ :=
      hH4 V G hmin hhi hHind hdeg3nbr hconn hnbip htf
        (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, hno8 w c hc, hno16 w c hc⟩)
        hg6 hg7 hmoore_odd hmoore_even hbr hcut4 hHexp hIdent hProj hSubdiv
    exact hnoDyadic ⟨k, v, c, by omega, hc, hlen⟩

end OMA.R_Erdos64_erdos_64_R6_H2_R1
