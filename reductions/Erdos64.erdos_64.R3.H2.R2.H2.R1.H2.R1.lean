import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1

import Mathlib

/-!
# Structural reduction for the non-cubic rooted branch

For a 2-connected graph with a degree-2 root `r` whose neighbours have degree 3,
all other vertices having degree at least 3, and a nonempty independent set
`H = {x | 4 ≤ deg(x)}`, we eliminate 4- and 8-cycles and split into three
structural regimes:

- `H1`: bipartite with girth at least 10, establishing bipartite degree balance,
  diameter at least 4 from `r`, an explicit induced `P₅`, Ducoffe-Dumitru
  degree-3 density bounds, and exact girth-10 Moore bounds
  `10 * deg(x) - 1 ≤ |V_{s x}|`, `5 * deg(x) + 11 ≤ |V_{≠ s x}|`, and
  `15 * deg(x) + 10 ≤ |V|` (so `|V| ≥ 70`) for every `x ∈ H`.
- `H2`: bipartite containing a 6-cycle, establishing diameter at least 4 from
  `r`, an explicit induced `P₅`, degree-3 density bounds, and `3 * deg(x) + 4 ≤ |V|`
  (so `|V| ≥ 16`) for every `x ∈ H`.
- `H3`: non-bipartite, establishing diameter at least 3 via Avery Carr (2025)
  applied at a vertex of `H`, an explicit induced `P₅`, degree-3 density bounds,
  `C₄`-free 2-ball bounds around every `x ∈ H`, and claw-free bowtie /
  disjoint-neighbourhood density bounds (`4 * |H| ≤ |L|`, `5 * |H| + 1 ≤ |V|`).

This is a structural reduction, not a proof of the Erdős-Gyárfás conjecture.

Lease: 075c596e-11b0-47be-a3e3-752cea07c8dd
Agent: gemini-neon-w2
Model: gemini-4-neon-xhigh
Credit: animeinc
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1

open SimpleGraph Finset

/-- Bipartite girth-at-least-ten branch: no 4-, 6-, or 8-cycles, with bipartite
degree balance, diameter at least 4 from the degree-2 root `r`, an explicit
induced `P₅`, Ducoffe-Dumitru degree-3 density bounds, and exact girth-10
Moore bounds `10 * deg(x) - 1 ≤ |V_{s x}|`, `5 * deg(x) + 11 ≤ |V_{≠ s x}|`,
and `15 * deg(x) + 10 ≤ |V|` (so `|V| ≥ 70`) for every `x` of degree `≥ 4`. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V) (s : V → Fin 2),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∃ x, x ≠ r ∧ 4 ≤ G.degree x) →
    (∀ ⦃u v⦄, G.Adj u v → s u ≠ s v) →
    (∑ v ∈ univ.filter (fun z => s z = s r), G.degree v =
      ∑ v ∈ univ.filter (fun z => s z ≠ s r), G.degree v) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 6 ∨ w.length = 8)) →
    (∃ w : V, s w = s r ∧ ∀ p : G.Walk r w, 4 ≤ p.length) →
    (∃ v0 v1 v2 v3 v4 : V,
      [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    (let H := (univ : Finset V).filter (fun x => 4 ≤ G.degree x)
     let L := (univ : Finset V).filter (fun x => G.degree x = 3)
     (∑ x ∈ H, G.degree x) + 2 ≤ 2 * L.card ∧
     2 * H.card + 1 ≤ L.card ∧
     3 * H.card + 2 ≤ Fintype.card V ∧
     2 * Fintype.card V - 1 ≤ 3 * L.card) →
    (∀ x : V, 4 ≤ G.degree x →
      10 * G.degree x - 1 ≤ (univ.filter fun z => s z = s x).card ∧
      5 * G.degree x + 11 ≤ (univ.filter fun z => s z ≠ s x).card ∧
      15 * G.degree x + 10 ≤ Fintype.card V) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 4 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Bipartite branch containing a 6-cycle (and no 4- or 8-cycle), with
bipartite degree balance, diameter at least 4 from `r`, an explicit induced
`P₅`, Ducoffe-Dumitru degree-3 density bounds, and colour-class lower bounds
`2 * deg(x) + 1 ≤ |V_{s x}|`, `deg(x) + 3 ≤ |V_{≠ s x}|`, and
`3 * deg(x) + 4 ≤ |V|` (so `|V| ≥ 16`) for every `x` of degree `≥ 4`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V) (s : V → Fin 2),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∃ x, x ≠ r ∧ 4 ≤ G.degree x) →
    (∀ ⦃u v⦄, G.Adj u v → s u ≠ s v) →
    (∑ v ∈ univ.filter (fun z => s z = s r), G.degree v =
      ∑ v ∈ univ.filter (fun z => s z ≠ s r), G.degree v) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    (∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
    (∃ w : V, s w = s r ∧ ∀ p : G.Walk r w, 4 ≤ p.length) →
    (∃ v0 v1 v2 v3 v4 : V,
      [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    (let H := (univ : Finset V).filter (fun x => 4 ≤ G.degree x)
     let L := (univ : Finset V).filter (fun x => G.degree x = 3)
     (∑ x ∈ H, G.degree x) + 2 ≤ 2 * L.card ∧
     2 * H.card + 1 ≤ L.card ∧
     3 * H.card + 2 ≤ Fintype.card V ∧
     2 * Fintype.card V - 1 ≤ 3 * L.card) →
    (∀ x : V, 4 ≤ G.degree x →
      2 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
      G.degree x + 3 ≤ (univ.filter fun z => s z ≠ s x).card ∧
      3 * G.degree x + 4 ≤ Fintype.card V) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 4 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Non-bipartite branch avoiding 4- and 8-cycles, with diameter at least 3
(Avery Carr 2025 applied at a high-degree vertex), an explicit induced `P₅`,
Ducoffe-Dumitru degree-3 density bounds, `C₄`-free 2-ball bounds around every
vertex of degree `≥ 4`, and claw-free bowtie / disjoint-neighbourhood density
bounds. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∃ x, x ≠ r ∧ 4 ≤ G.degree x) →
    ¬ G.IsBipartite →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ v0 v1 v2 v3 v4 : V,
      [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    (let H := (univ : Finset V).filter (fun x => 4 ≤ G.degree x)
     let L := (univ : Finset V).filter (fun x => G.degree x = 3)
     (∑ x ∈ H, G.degree x) + 2 ≤ 2 * L.card ∧
     2 * H.card + 1 ≤ L.card ∧
     3 * H.card + 2 ≤ Fintype.card V ∧
     2 * Fintype.card V - 1 ≤ 3 * L.card) →
    (∀ x : V, 4 ≤ G.degree x →
      1 + 2 * G.degree x ≤ Fintype.card V ∧
      ((∀ y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z) → 1 + 3 * G.degree x ≤ Fintype.card V)) →
    ((¬ ∃ x a b c : V,
        G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c) →
      let H := (univ : Finset V).filter (fun x => 4 ≤ G.degree x)
      let L := (univ : Finset V).filter (fun x => G.degree x = 3)
      (∀ x ∈ H, G.degree x = 4) ∧
      (∀ x1 ∈ H, ∀ x2 ∈ H, x1 ≠ x2 → Disjoint (G.neighborFinset x1) (G.neighborFinset x2)) ∧
      4 * H.card ≤ L.card ∧
      5 * H.card + 1 ≤ Fintype.card V) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 4 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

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

namespace W2RootP5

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

/-- Every 2-connected `C₄`-free graph with a degree-2 vertex `r` whose two neighbours have
degree 3, all other vertices having degree at least 3, and at least 5 vertices contains an
induced `P₅` (anchored either at `r` when `N(r)` is non-adjacent, or at the edge inside `N(r)`). -/
theorem has_induced_p5 [Fintype V] [DecidableRel G.Adj] (r : V)
    (h2 : G.degree r = 2)
    (hmin : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hcut : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y)
    (hnbr : ∀ x, G.Adj r x → G.degree x = 3)
    (hcard5 : 5 ≤ Fintype.card V)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4) :
    ∃ v0 v1 v2 v3 v4 : V,
      [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4 := by
  classical
  have hNr_card : (G.neighborFinset r).card = 2 := by
    rw [card_neighborFinset_eq_degree, h2]
  obtain ⟨u1, u2, hu12, hNr⟩ := Finset.card_eq_two.mp hNr_card
  have hru1 : G.Adj r u1 := (G.mem_neighborFinset _ _).1 (by rw [hNr]; simp)
  have hru2 : G.Adj r u2 := (G.mem_neighborFinset _ _).1 (by rw [hNr]; simp)
  have hNr_mem : ∀ z, G.Adj r z ↔ z = u1 ∨ z = u2 := by
    intro z
    rw [← G.mem_neighborFinset, hNr]
    simp
  have hdu1 : G.degree u1 = 3 := hnbr u1 hru1
  have hdu2 : G.degree u2 = 3 := hnbr u2 hru2
  by_cases e12 : G.Adj u1 u2
  · -- Case 2: u1 and u2 are adjacent, so N(u1) = {r, u2, v1} and N(u2) = {r, u1, v2}.
    have hr1 : r ∈ G.neighborFinset u1 := (G.mem_neighborFinset _ _).2 hru1.symm
    have hu21 : u2 ∈ (G.neighborFinset u1).erase r :=
      mem_erase.mpr ⟨hru2.ne.symm, (G.mem_neighborFinset _ _).2 e12⟩
    have c1 : (((G.neighborFinset u1).erase r).erase u2).card = 1 := by
      rw [card_erase_of_mem hu21, card_erase_of_mem hr1, card_neighborFinset_eq_degree, hdu1]
    obtain ⟨v1, hv1_eq⟩ := Finset.card_eq_one.mp c1
    have hv1_mem : v1 ∈ ((G.neighborFinset u1).erase r).erase u2 := by rw [hv1_eq]; simp
    have hu1v1 : G.Adj u1 v1 :=
      (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hv1_mem))
    have hv1_u2 : v1 ≠ u2 := (mem_erase.mp hv1_mem).1
    have hv1_r : v1 ≠ r := (mem_erase.mp (mem_of_mem_erase hv1_mem)).1
    have hNu1 : ∀ z, G.Adj u1 z → z = r ∨ z = u2 ∨ z = v1 := by
      intro z hz
      by_cases hzr : z = r
      · left; exact hzr
      · by_cases hzu2 : z = u2
        · right; left; exact hzu2
        · right; right
          have hmem : z ∈ ((G.neighborFinset u1).erase r).erase u2 :=
            mem_erase.mpr ⟨hzu2, mem_erase.mpr ⟨hzr, (G.mem_neighborFinset _ _).2 hz⟩⟩
          rw [hv1_eq, mem_singleton] at hmem
          exact hmem
    have hr2 : r ∈ G.neighborFinset u2 := (G.mem_neighborFinset _ _).2 hru2.symm
    have hu12_mem : u1 ∈ (G.neighborFinset u2).erase r :=
      mem_erase.mpr ⟨hru1.ne.symm, (G.mem_neighborFinset _ _).2 e12.symm⟩
    have c2 : (((G.neighborFinset u2).erase r).erase u1).card = 1 := by
      rw [card_erase_of_mem hu12_mem, card_erase_of_mem hr2, card_neighborFinset_eq_degree, hdu2]
    obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp c2
    have hv2_mem : v2 ∈ ((G.neighborFinset u2).erase r).erase u1 := by rw [hv2_eq]; simp
    have hu2v2 : G.Adj u2 v2 :=
      (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hv2_mem))
    have hv2_u1 : v2 ≠ u1 := (mem_erase.mp hv2_mem).1
    have hv2_r : v2 ≠ r := (mem_erase.mp (mem_of_mem_erase hv2_mem)).1
    have hNu2 : ∀ z, G.Adj u2 z → z = r ∨ z = u1 ∨ z = v2 := by
      intro z hz
      by_cases hzr : z = r
      · left; exact hzr
      · by_cases hzu1 : z = u1
        · right; left; exact hzu1
        · right; right
          have hmem : z ∈ ((G.neighborFinset u2).erase r).erase u1 :=
            mem_erase.mpr ⟨hzu1, mem_erase.mpr ⟨hzr, (G.mem_neighborFinset _ _).2 hz⟩⟩
          rw [hv2_eq, mem_singleton] at hmem
          exact hmem
    -- v1 ≠ v2 by 2-connectedness (else v1 separates {r, u1, u2, v1} from the rest of V).
    have hv12 : v1 ≠ v2 := by
      intro heq
      let Sfin : Finset V := {r, u1, u2, v1}
      have hScard : Sfin.card ≤ 4 := by
        calc Sfin.card ≤ ({u1, u2, v1} : Finset V).card + 1 := card_insert_le _ _
          _ ≤ (({u2, v1} : Finset V).card + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ ≤ ((({v1} : Finset V).card + 1) + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ = 4 := by simp
      have hex_out : ∃ y : V, y ∉ (Sfin : Set V) := by
        by_contra hall
        push Not at hall
        have huniv : (univ : Finset V) ⊆ Sfin := fun y _ => hall y
        have := card_le_card huniv
        rw [card_univ] at this
        omega
      have hv1_in : v1 ∈ (Sfin : Set V) := by simp [Sfin]
      have hr_in : ∃ x ∈ (Sfin : Set V), x ≠ v1 := ⟨r, by simp [Sfin], hv1_r.symm⟩
      obtain ⟨x, hxS, hxv1, y, hyS, hxy⟩ := hcut v1 (Sfin : Set V) hv1_in hr_in hex_out
      have hx_cases : x = r ∨ x = u1 ∨ x = u2 := by
        simp only [Sfin, mem_coe, mem_insert, mem_singleton] at hxS
        rcases hxS with rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · exact (hxv1 rfl).elim
      apply hyS
      simp only [Sfin, mem_coe, mem_insert, mem_singleton]
      rcases hx_cases with rfl | rfl | rfl
      · rcases (hNr_mem y).1 hxy with rfl | rfl <;> simp
      · rcases hNu1 y hxy with rfl | rfl | rfl <;> simp
      · rcases hNu2 y hxy with rfl | rfl | rfl
        · simp
        · simp
        · rw [← heq]; simp
    -- v1 and v2 are non-adjacent (else u1 - u2 - v2 - v1 - u1 is a C4).
    have hnv12 : ¬ G.Adj v1 v2 := fun e =>
      no4 (cycle4 hu12 hv2_u1.symm hu1v1.ne hu2v2.ne hv1_u2.symm hv12.symm
        e12 hu2v2 e.symm hu1v1.symm)
    -- Pick a neighbour w of v1 other than u1 which is not adjacent to v2.
    have hdv1 : 3 ≤ G.degree v1 := hmin v1 hv1_r
    have hu1_in : u1 ∈ G.neighborFinset v1 := (G.mem_neighborFinset _ _).2 hu1v1.symm
    have hrem : 2 ≤ ((G.neighborFinset v1).erase u1).card := by
      rw [card_erase_of_mem hu1_in, card_neighborFinset_eq_degree]
      omega
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset v1).erase u1).card)
    have hv1w1 : G.Adj v1 w1 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hw1)
    have hv1w2 : G.Adj v1 w2 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hw2)
    have hw1_u1 : w1 ≠ u1 := (mem_erase.mp hw1).1
    have hw2_u1 : w2 ≠ u1 := (mem_erase.mp hw2).1
    have hex_w : ∃ w, G.Adj v1 w ∧ w ≠ u1 ∧ ¬ G.Adj v2 w := by
      by_cases e1 : G.Adj v2 w1
      · by_cases e2 : G.Adj v2 w2
        · exfalso
          exact no4 (cycle4 hv1w1.ne hv12 hv1w2.ne e1.ne.symm hw12 e2.ne
            hv1w1 e1.symm e2 hv1w2.symm)
        · exact ⟨w2, hv1w2, hw2_u1, e2⟩
      · exact ⟨w1, hv1w1, hw1_u1, e1⟩
    obtain ⟨w, hv1w, hwu1, hnv2w⟩ := hex_w
    -- Check all non-adjacencies and distinctness for [v2, u2, u1, v1, w].
    have hnv2u1 : ¬ G.Adj v2 u1 := fun e => by
      rcases hNu1 v2 e.symm with h | h | h
      · exact hv2_r h
      · exact hu2v2.ne.symm h
      · exact hv12 h.symm
    have hnu2v1 : ¬ G.Adj u2 v1 := fun e => by
      rcases hNu2 v1 e with h | h | h
      · exact hv1_r h
      · exact hu1v1.ne.symm h
      · exact hv12 h
    have hwr : w ≠ r := fun h => by
      have : G.Adj r v1 := h ▸ hv1w.symm
      rcases (hNr_mem v1).1 this with h1 | h2'
      · exact hu1v1.ne h1.symm
      · exact hv1_u2 h2'
    have hwu2 : w ≠ u2 := fun h => hnu2v1 (h ▸ hv1w.symm)
    have hwv2 : w ≠ v2 := fun h => hnv12 (h ▸ hv1w)
    have hnu2w : ¬ G.Adj u2 w := fun e => by
      rcases hNu2 w e with h | h | h
      · exact hwr h
      · exact hwu1 h
      · exact hwv2 h
    have hnu1w : ¬ G.Adj u1 w := fun e => by
      rcases hNu1 w e with h | h | h
      · exact hwr h
      · exact hwu2 h
      · exact hv1w.ne.symm h
    refine ⟨v2, u2, u1, v1, w, ?_, hu2v2.symm, e12.symm, hu1v1, hv1w,
      hnv2u1, fun e => hnv12 e.symm, hnv2w, hnu2v1, hnu2w, hnu1w⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨hu2v2.ne.symm, hv2_u1, hv12.symm, hwv2.symm⟩,
      ⟨hu12.symm, hv1_u2.symm, hwu2.symm⟩,
      ⟨hu1v1.ne, hwu1.symm⟩, hv1w.ne⟩
  · -- Case 1: u1 and u2 are non-adjacent, so N(u1) \ {r} = {v1, v1'} and N(u2) \ {r} = {v2, v2'}.
    have hr1 : r ∈ G.neighborFinset u1 := (G.mem_neighborFinset _ _).2 hru1.symm
    have hr2 : r ∈ G.neighborFinset u2 := (G.mem_neighborFinset _ _).2 hru2.symm
    have c1 : ((G.neighborFinset u1).erase r).card = 2 := by
      rw [card_erase_of_mem hr1, card_neighborFinset_eq_degree, hdu1]
    have c2 : ((G.neighborFinset u2).erase r).card = 2 := by
      rw [card_erase_of_mem hr2, card_neighborFinset_eq_degree, hdu2]
    obtain ⟨a1, a2, ha12, hA⟩ := Finset.card_eq_two.mp c1
    obtain ⟨b1, b2, hb12, hB⟩ := Finset.card_eq_two.mp c2
    have memA : ∀ z, z ∈ ({a1, a2} : Finset V) → G.Adj u1 z ∧ z ≠ r := by
      intro z hz
      rw [← hA] at hz
      exact ⟨(G.mem_neighborFinset _ _).1 (mem_of_mem_erase hz), (mem_erase.mp hz).1⟩
    have memB : ∀ z, z ∈ ({b1, b2} : Finset V) → G.Adj u2 z ∧ z ≠ r := by
      intro z hz
      rw [← hB] at hz
      exact ⟨(G.mem_neighborFinset _ _).1 (mem_of_mem_erase hz), (mem_erase.mp hz).1⟩
    have ha1 := memA a1 (by simp)
    have ha2 := memA a2 (by simp)
    have hb1 := memB b1 (by simp)
    have hb2 := memB b2 (by simp)
    -- No vertex in {a1, a2} is adjacent to u2 (else r - u1 - z - u2 - r is C4), and symmetrically.
    have hno_au2 : ∀ z ∈ ({a1, a2} : Finset V), ¬ G.Adj z u2 := by
      intro z hz e
      have hzu1 := (memA z hz).1
      have hzr := (memA z hz).2
      have hzu2 : z ≠ u2 := e.ne
      exact no4 (cycle4 hru1.ne hzr.symm hru2.ne hzu1.ne hu12 hzu2 hru1 hzu1 e hru2.symm)
    have hno_bu1 : ∀ z ∈ ({b1, b2} : Finset V), ¬ G.Adj z u1 := by
      intro z hz e
      have hzu2 := (memB z hz).1
      have hzr := (memB z hz).2
      have hzu1 : z ≠ u1 := e.ne
      exact no4 (cycle4 hru2.ne hzr.symm hru1.ne hzu2.ne hu12.symm hzu1 hru2 hzu2 e hru1.symm)
    have hdisj : ∀ a ∈ ({a1, a2} : Finset V), ∀ b ∈ ({b1, b2} : Finset V), a ≠ b := by
      intro a ha b hb heq
      exact hno_au2 a ha (heq ▸ (memB b hb).1.symm)
    -- Not all four edges between {a1, a2} and {b1, b2} can exist (else a1 - b1 - a2 - b2 - a1 is C4).
    have hex_nonedge : ∃ a ∈ ({a1, a2} : Finset V), ∃ b ∈ ({b1, b2} : Finset V), ¬ G.Adj a b := by
      by_contra hall
      push Not at hall
      have e11 := hall a1 (by simp) b1 (by simp)
      have e12' := hall a1 (by simp) b2 (by simp)
      have e21 := hall a2 (by simp) b1 (by simp)
      have e22 := hall a2 (by simp) b2 (by simp)
      exact no4 (cycle4 (hdisj a1 (by simp) b1 (by simp)) ha12
        (hdisj a1 (by simp) b2 (by simp))
        (hdisj a2 (by simp) b1 (by simp)).symm hb12
        (hdisj a2 (by simp) b2 (by simp))
        e11 e21.symm e22 e12'.symm)
    obtain ⟨a, ha, b, hb, hnab⟩ := hex_nonedge
    have hau1 := (memA a ha).1
    have har := (memA a ha).2
    have hbu2 := (memB b hb).1
    have hbr := (memB b hb).2
    have hau2 : a ≠ u2 := fun h => e12 (h ▸ hau1)
    have hbu1 : b ≠ u1 := fun h => e12 (h ▸ hbu2).symm
    have hnar : ¬ G.Adj a r := fun e => by
      rcases (hNr_mem a).1 e.symm with h | h
      · exact hau1.ne.symm h
      · exact hau2 h
    have hnrb : ¬ G.Adj r b := fun e => by
      rcases (hNr_mem b).1 e with h | h
      · exact hbu1 h
      · exact hbu2.ne.symm h
    refine ⟨a, u1, r, u2, b, ?_, hau1.symm, hru1.symm, hru2, hbu2,
      hnar, hno_au2 a ha, hnab, e12, fun e => hno_bu1 b hb e.symm, hnrb⟩
    have hab := hdisj a ha b hb
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨hau1.ne.symm, har, hau2, hab⟩,
      ⟨hru1.ne.symm, hu12, hbu1.symm⟩,
      ⟨hru2.ne, hbr.symm⟩, hbu2.ne⟩

end W2RootP5

namespace W2HighDeg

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

private lemma nbr_in_N_unique
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x a y z : V} (ha : G.Adj x a) (hy : G.Adj x y) (hay : G.Adj a y)
    (hz : G.Adj x z) (haz : G.Adj a z) : y = z := by
  by_contra hyz
  exact no4 (cycle4 hy.ne ha.ne hz.ne hay.ne.symm hyz haz.ne hy hay.symm haz hz.symm)

private lemma common_unique
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y p q : V} (hxy : x ≠ y)
    (hxp : G.Adj x p) (hyp : G.Adj y p) (hxq : G.Adj x q) (hyq : G.Adj y q) : p = q := by
  by_contra hpq
  exact no4 (cycle4 hxp.ne hxy hxq.ne hyp.ne.symm hpq hyq.ne hxp hyp.symm hyq hxq.symm)

/-- In `H2`, every neighbour of any vertex of degree `≥ 4` has degree exactly 3. -/
theorem high_nbr_deg_three [Fintype V] [DecidableRel G.Adj] (r : V)
    (hmin : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hedge : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hnbr : ∀ x, G.Adj r x → G.degree x = 3)
    {x y : V} (hx : 4 ≤ G.degree x) (hxy : G.Adj x y) :
    G.degree y = 3 := by
  have hy3 : G.degree y ≤ 3 := by
    rcases hedge x y hxy with h | h
    · omega
    · exact h
  have hyr : y ≠ r := by
    intro eq
    subst eq
    have := hnbr x hxy.symm
    omega
  have hyge := hmin y hyr
  omega

/-- Ducoffe–Dumitru degree-3 density bounds for `H2`:
counting edges between `{r} ∪ H` (`H = {deg ≥ 4}`) and `L = {deg = 3}`. -/
theorem deg3_density [Fintype V] [DecidableRel G.Adj] (r : V)
    (h2 : G.degree r = 2)
    (hmin : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hedge : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hnbr : ∀ x, G.Adj r x → G.degree x = 3)
    (htouch : ∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) :
    let H := (univ : Finset V).filter (fun x => 4 ≤ G.degree x)
    let L := (univ : Finset V).filter (fun x => G.degree x = 3)
    (∑ x ∈ H, G.degree x) + 2 ≤ 2 * L.card ∧
    2 * H.card + 1 ≤ L.card ∧
    3 * H.card + 2 ≤ Fintype.card V ∧
    2 * Fintype.card V - 1 ≤ 3 * L.card := by
  classical
  intro H L
  let A : Finset V := insert r H
  have hrH : r ∉ H := by simp [H, h2]
  have hA_to_L : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ L := by
    intro x hx y hxy
    simp only [A, mem_insert, H, mem_filter, mem_univ, true_and] at hx
    simp only [L, mem_filter, mem_univ, true_and]
    rcases hx with rfl | hx4
    · exact hnbr y hxy
    · exact high_nbr_deg_three r hmin hedge hnbr hx4 hxy
  -- Count ordered edges (x, y) ∈ A ×ˢ L with G.Adj x y in two ways.
  have hleft : ∑ x ∈ A, (L.filter (fun y => G.Adj x y)).card = (∑ x ∈ H, G.degree x) + 2 := by
    have hcongr : ∀ x ∈ A, (L.filter (fun y => G.Adj x y)).card = G.degree x := by
      intro x hx
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp only [mem_filter, G.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hA_to_L x hx y h, h⟩⟩
    rw [sum_congr rfl hcongr, sum_insert hrH, h2, add_comm]
  have hswap : ∑ x ∈ A, (L.filter (fun y => G.Adj x y)).card =
      ∑ y ∈ L, (A.filter (fun x => G.Adj x y)).card := by
    simp only [card_filter]
    exact sum_comm
  have hright : ∑ y ∈ L, (A.filter (fun x => G.Adj x y)).card ≤ 2 * L.card := by
    calc ∑ y ∈ L, (A.filter (fun x => G.Adj x y)).card
        ≤ ∑ _y ∈ L, 2 := by
          apply sum_le_sum
          intro y hy
          have hdy : G.degree y = 3 := (mem_filter.mp hy).2
          have hyr : y ≠ r := by intro eq; rw [eq, h2] at hdy; omega
          obtain ⟨z, hyz, hdz⟩ := htouch y hyr
          have hzA : z ∉ A := by
            simp only [A, mem_insert, H, mem_filter, mem_univ, true_and, not_or]
            refine ⟨by intro eq; rw [eq, h2] at hdz; omega, by omega⟩
          have hsub : A.filter (fun x => G.Adj x y) ⊆ (G.neighborFinset y).erase z := by
            intro x hx
            obtain ⟨hxA, hxy⟩ := mem_filter.mp hx
            exact mem_erase.mpr ⟨fun eq => hzA (eq ▸ hxA), (G.mem_neighborFinset _ _).2 hxy.symm⟩
          have hzN : z ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).2 hyz
          have := card_le_card hsub
          rw [card_erase_of_mem hzN, card_neighborFinset_eq_degree, hdy] at this
          omega
      _ = 2 * L.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_bd : (∑ x ∈ H, G.degree x) + 2 ≤ 2 * L.card := by omega
  have h4H : 4 * H.card ≤ ∑ x ∈ H, G.degree x := by
    calc 4 * H.card = ∑ _x ∈ H, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ H, G.degree x := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
  have hHL : 2 * H.card + 1 ≤ L.card := by omega
  -- Partition univ = {r} ⊔ H ⊔ L.
  have hdisj_HL : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro x hxH hxL
    have h1 := (mem_filter.mp hxH).2
    have h2' := (mem_filter.mp hxL).2
    omega
  have hr_HL : r ∉ H ∪ L := by
    simp only [mem_union, H, L, mem_filter, mem_univ, true_and, h2]
    omega
  have huniv : insert r (H ∪ L) = (univ : Finset V) := by
    ext x
    simp only [mem_insert, mem_union, H, L, mem_filter, mem_univ, true_and, iff_true]
    by_cases hxr : x = r
    · left; exact hxr
    · right
      have := hmin x hxr
      omega
  have hVcard : Fintype.card V = 1 + H.card + L.card := by
    have := congrArg Finset.card huniv
    rw [card_univ, card_insert_of_notMem hr_HL, card_union_of_disjoint hdisj_HL] at this
    omega
  refine ⟨hsum_bd, hHL, by omega, by omega⟩

/-- C4-free 2-ball lower bound around any vertex `x` whose neighbours all have degree 3:
- always `1 + 2 * G.degree x ≤ Fintype.card V`;
- if `x` lies in no triangle, `1 + 3 * G.degree x ≤ Fintype.card V`. -/
theorem two_ball_card [Fintype V] [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x : V} (hnbrx : ∀ y, G.Adj x y → G.degree y = 3) :
    1 + 2 * G.degree x ≤ Fintype.card V ∧
    ((∀ y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z) → 1 + 3 * G.degree x ≤ Fintype.card V) := by
  classical
  let N1 := G.neighborFinset x
  have cN1 : N1.card = G.degree x := card_neighborFinset_eq_degree G x
  let B : V → Finset V := fun y => (G.neighborFinset y).filter (fun z => z ≠ x ∧ z ∉ N1)
  have hB_card : ∀ y ∈ N1, (B y).card + ((G.neighborFinset y) ∩ N1).card = 2 := by
    intro y hy
    have hxy : G.Adj x y := (G.mem_neighborFinset _ _).1 hy
    have hdy : G.degree y = 3 := hnbrx y hxy
    have hxNy : x ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).2 hxy.symm
    let M := (G.neighborFinset y).erase x
    have cM : M.card = 2 := by
      rw [card_erase_of_mem hxNy, card_neighborFinset_eq_degree, hdy]
    have hpart : M.filter (fun z => z ∈ N1) = (G.neighborFinset y) ∩ N1 := by
      ext z
      simp only [M, N1, mem_filter, mem_erase, mem_inter, G.mem_neighborFinset]
      constructor
      · rintro ⟨⟨_, hyz⟩, hxz⟩; exact ⟨hyz, hxz⟩
      · rintro ⟨hyz, hxz⟩; exact ⟨⟨hxz.ne.symm, hyz⟩, hxz⟩
    have hpart2 : M.filter (fun z => z ∉ N1) = B y := by
      ext z
      simp only [M, B, mem_filter, mem_erase]
      tauto
    have hsum := card_filter_add_card_filter_not (s := M) (p := fun z => z ∈ N1)
    rw [hpart, hpart2, cM] at hsum
    omega
  have htri_le : ∀ y ∈ N1, ((G.neighborFinset y) ∩ N1).card ≤ 1 := by
    intro y hy
    have hxy : G.Adj x y := (G.mem_neighborFinset _ _).1 hy
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    exact nbr_in_N_unique no4 hxy
      ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
      ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).1)
      ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).2)
      ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).1)
  have hB_disj : (N1 : Set V).PairwiseDisjoint B := by
    intro y1 hy1 y2 hy2 hne
    change Disjoint (B y1) (B y2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hxy1 : G.Adj x y1 := (G.mem_neighborFinset _ _).1 hy1
    have hxy2 : G.Adj x y2 := (G.mem_neighborFinset _ _).1 hy2
    obtain ⟨hy1z, hzx, _⟩ := mem_filter.mp hz1
    obtain ⟨hy2z, _, _⟩ := mem_filter.mp hz2
    exact hne (common_unique no4 hzx.symm hxy1 ((G.mem_neighborFinset _ _).1 hy1z).symm
      hxy2 ((G.mem_neighborFinset _ _).1 hy2z).symm)
  let N2 := N1.biUnion B
  have cN2 : N2.card = ∑ y ∈ N1, (B y).card := card_biUnion hB_disj
  have hxN1 : x ∉ N1 := by simp [N1, G.mem_neighborFinset]
  have hxN2 : x ∉ N2 := by
    simp only [N2, mem_biUnion, B, mem_filter]
    rintro ⟨_, _, _, hzx, _⟩
    exact hzx rfl
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_right]
    intro z hz2
    simp only [N2, mem_biUnion, B, mem_filter] at hz2
    obtain ⟨_, _, _, _, hzN1⟩ := hz2
    exact hzN1
  have htotal : 1 + N1.card + N2.card ≤ Fintype.card V := by
    have hsub : insert x (N1 ∪ N2) ⊆ (univ : Finset V) := subset_univ _
    have hle := card_le_card hsub
    rw [card_univ, card_insert_of_notMem (by simp [hxN1, hxN2]),
      card_union_of_disjoint hdisj12] at hle
    omega
  constructor
  · have hge : N1.card ≤ N2.card := by
      rw [cN2]
      calc N1.card = ∑ _y ∈ N1, 1 := by simp
        _ ≤ ∑ y ∈ N1, (B y).card := by
          apply sum_le_sum
          intro y hy
          have h1 := hB_card y hy
          have h2 := htri_le y hy
          omega
    omega
  · intro hnotri
    have hge2 : 2 * N1.card ≤ N2.card := by
      rw [cN2]
      calc 2 * N1.card = ∑ _y ∈ N1, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ N1, (B y).card := by
          apply sum_le_sum
          intro y hy
          have hxy : G.Adj x y := (G.mem_neighborFinset _ _).1 hy
          have hemp : (G.neighborFinset y) ∩ N1 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            exact hnotri y z hxy ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz).2)
              ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz).1)
          have h1 := hB_card y hy
          rw [hemp, card_empty] at h1
          omega
    omega

/-- In a `C₄`-free graph, any vertex of degree at least 5 is the center of an induced claw. -/
theorem claw_of_deg_ge_five [Fintype V] [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x : V} (hd : 5 ≤ G.degree x) :
    ∃ x a b c : V,
      G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c := by
  classical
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
      exact nbr_in_N_unique no4 hxa
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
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
      exact nbr_in_N_unique no4 hxb
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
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
  exact ⟨x, a, b, c, hxa, hxb, (G.mem_neighborFinset _ _).1 hcN, hba.symm, hcb.symm, hca.symm,
    hnab, hnbc, hnac⟩

/-- In a claw-free `C₄`-free graph, every neighbour of a degree-`≥ 4` vertex lies in a triangle
with it (in fact `deg x = 4` and `N(x)` is a perfect matching of two disjoint triangles). -/
theorem high_nbr_in_triangle_of_claw_free [Fintype V] [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (hnoclaw : ¬ ∃ x a b c : V,
      G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c)
    {x a : V} (hx : 4 ≤ G.degree x) (hxa : G.Adj x a) :
    G.degree x = 4 ∧ ∃ a', G.Adj x a' ∧ G.Adj a a' := by
  classical
  have hx4 : G.degree x = 4 := by
    by_contra hne
    exact hnoclaw (claw_of_deg_ge_five (x := x) no4 (by omega))
  refine ⟨hx4, ?_⟩
  by_contra hno
  push Not at hno
  have haN : a ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxa
  let R := (G.neighborFinset x).erase a
  have cR : R.card = 3 := by
    rw [card_erase_of_mem haN, card_neighborFinset_eq_degree, hx4]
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
  · have hnbd : ¬ G.Adj b d := fun e => hcd (nbr_in_N_unique no4 hxb hxc ebc hxd e)
    exact hnoclaw ⟨x, a, b, d, hxa, hxb, hxd, hab, hbd, had, hno b hxb, hnbd, hno d hxd⟩
  · exact hnoclaw ⟨x, a, b, c, hxa, hxb, hxc, hab, hbc, hac, hno b hxb, ebc, hno c hxc⟩

/-- In a claw-free `C₄`-free graph satisfying `H2`, every `x ∈ H` has degree 4, distinct vertices
of `H` have disjoint neighbourhoods, and hence `4 * |H| ≤ |L|` and `5 * |H| + 1 ≤ |V|`. -/
theorem claw_free_structure [Fintype V] [DecidableRel G.Adj] (r : V)
    (h2 : G.degree r = 2)
    (hmin : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hedge : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hnbr : ∀ x, G.Adj r x → G.degree x = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (hnoclaw : ¬ ∃ x a b c : V,
      G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c) :
    let H := (univ : Finset V).filter (fun x => 4 ≤ G.degree x)
    let L := (univ : Finset V).filter (fun x => G.degree x = 3)
    (∀ x ∈ H, G.degree x = 4) ∧
    (∀ x1 ∈ H, ∀ x2 ∈ H, x1 ≠ x2 → Disjoint (G.neighborFinset x1) (G.neighborFinset x2)) ∧
    4 * H.card ≤ L.card ∧
    5 * H.card + 1 ≤ Fintype.card V := by
  classical
  intro H L
  have hdeg4 : ∀ x ∈ H, G.degree x = 4 := by
    intro x hx
    have hx4 : 4 ≤ G.degree x := (mem_filter.mp hx).2
    by_contra hne
    exact hnoclaw (claw_of_deg_ge_five (x := x) no4 (by omega))
  have hdisj : ∀ x1 ∈ H, ∀ x2 ∈ H, x1 ≠ x2 →
      Disjoint (G.neighborFinset x1) (G.neighborFinset x2) := by
    intro x1 hx1 x2 hx2 hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hx14 : 4 ≤ G.degree x1 := (mem_filter.mp hx1).2
    have hx24 : 4 ≤ G.degree x2 := (mem_filter.mp hx2).2
    have ex1y : G.Adj x1 y := (G.mem_neighborFinset _ _).1 hy1
    have ex2y : G.Adj x2 y := (G.mem_neighborFinset _ _).1 hy2
    have hdy : G.degree y = 3 := high_nbr_deg_three r hmin hedge hnbr hx14 ex1y
    obtain ⟨_, y1, ex1y1, eyy1⟩ := high_nbr_in_triangle_of_claw_free no4 hnoclaw hx14 ex1y
    obtain ⟨_, y2, ex2y2, eyy2⟩ := high_nbr_in_triangle_of_claw_free no4 hnoclaw hx24 ex2y
    -- y has degree 3 and neighbours x1, x2, y1 (all distinct: x1 ≠ x2, y1 ≠ x1 by adj, y1 ≠ x2 since H is independent).
    have hnx1x2 : ¬ G.Adj x1 x2 := fun e => by
      rcases hedge x1 x2 e with h | h <;> omega
    have hy1_x2 : y1 ≠ x2 := fun eq => hnx1x2 (eq ▸ ex1y1)
    have hy2_x1 : y2 ≠ x1 := fun eq => hnx1x2 (eq ▸ ex2y2).symm
    have hNy_eq : G.neighborFinset y = {x1, x2, y1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).2 ex1y.symm
        · exact (G.mem_neighborFinset _ _).2 ex2y.symm
        · exact (G.mem_neighborFinset _ _).2 eyy1
      · rw [card_neighborFinset_eq_degree, hdy]
        rw [card_insert_of_notMem (by simp [hne, ex1y1.ne]),
          card_insert_of_notMem (by simp [hy1_x2.symm]), card_singleton]
    have hy2_in : y2 ∈ ({x1, x2, y1} : Finset V) := by
      rw [← hNy_eq]
      exact (G.mem_neighborFinset _ _).2 eyy2
    simp only [mem_insert, mem_singleton] at hy2_in
    rcases hy2_in with rfl | rfl | rfl
    · exact hy2_x1 rfl
    · exact ex2y2.ne.symm rfl
    · -- Now y1 = y2 is adjacent to both x1 and x2, giving C4: x1 - y - x2 - y1 - x1!
      exact no4 (cycle4 ex1y.ne hne ex1y1.ne ex2y.ne.symm eyy1.ne ex2y2.ne
        ex1y ex2y.symm ex2y2 ex1y1.symm)
  have hsubL : H.biUnion (fun x => G.neighborFinset x) ⊆ L := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_biUnion.mp hy
    simp only [L, mem_filter, mem_univ, true_and]
    exact high_nbr_deg_three r hmin hedge hnbr (mem_filter.mp hx).2 ((G.mem_neighborFinset _ _).1 hyx)
  have h4HL : 4 * H.card ≤ L.card := by
    have hcard_bi : (H.biUnion (fun x => G.neighborFinset x)).card =
        ∑ x ∈ H, (G.neighborFinset x).card :=
      card_biUnion (fun x1 hx1 x2 hx2 hne => hdisj x1 hx1 x2 hx2 hne)
    have hsum4 : ∑ x ∈ H, (G.neighborFinset x).card = 4 * H.card := by
      rw [sum_congr rfl (fun x hx => by rw [card_neighborFinset_eq_degree, hdeg4 x hx]),
        sum_const, smul_eq_mul, mul_comm]
    have hle := card_le_card hsubL
    omega
  -- Partition V = {r} ⊔ H ⊔ L gives 5 * H.card + 1 ≤ Fintype.card V.
  have hdisj_HL : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro x hxH hxL
    have h1 := (mem_filter.mp hxH).2
    have h2' := (mem_filter.mp hxL).2
    omega
  have hr_HL : r ∉ H ∪ L := by
    simp only [mem_union, H, L, mem_filter, mem_univ, true_and, h2]
    omega
  have hsubV : insert r (H ∪ L) ⊆ (univ : Finset V) := subset_univ _
  have hVcard := card_le_card hsubV
  rw [card_univ, card_insert_of_notMem hr_HL, card_union_of_disjoint hdisj_HL] at hVcard
  exact ⟨hdeg4, hdisj, h4HL, by omega⟩

end W2HighDeg

namespace W2BipHighDeg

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

private theorem moore_layer2 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (x : V) :
    1 + ((G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x).card ≤
      (univ.filter fun z => s z = s x).card := by
  classical
  let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
  let S := univ.filter fun z => s z = s x
  let f2 : (Σ _u : V, V) → V := fun p => p.2
  have inj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨u1, y1⟩ h1 ⟨u2, y2⟩ h2 eq
    change y1 = y2 at eq
    subst eq
    simp only [P2, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    have hu := unique_walk2 no4 h1.2.1 h1.1 h1.2.2 h2.1 h2.2.2
    subst hu; rfl
  let A0 : Finset V := {x}
  let A2 : Finset V := P2.image f2
  have hA0 : A0 ⊆ S := by intro z hz; simp [A0, S] at hz ⊢; exact hz ▸ rfl
  have hA2 : A2 ⊆ S := by
    intro z hz
    obtain ⟨⟨u, y⟩, hp, rfl⟩ := mem_image.mp hz
    simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    simp only [S, mem_filter, mem_univ, true_and, f2]
    exact same_of_adj2 hc hp.1 hp.2.2
  have d02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    have hzx : z = x := by simpa [A0] using hz0
    obtain ⟨⟨u, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy
    simp only [P2, mem_sigma, mem_erase] at hp
    exact hp.2.1 (hy.trans hzx)
  have hcard := Finset.card_le_card (union_subset hA0 hA2)
  rw [card_union_of_disjoint d02, Finset.card_image_of_injOn inj2, card_singleton] at hcard
  exact hcard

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

private lemma sum_ge_two_sub_one {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ}
    {bad : Finset α} (hbad_sub : bad ⊆ s) (hbad_le : bad.card ≤ 1)
    (h1 : ∀ a ∈ bad, 1 ≤ f a) (h2 : ∀ a ∈ s \ bad, 2 ≤ f a) :
    2 * s.card - 1 ≤ ∑ a ∈ s, f a := by
  have hsplit : ∑ a ∈ s, f a = (∑ a ∈ s \ bad, f a) + (∑ a ∈ bad, f a) := by
    rw [← sum_union Finset.sdiff_disjoint, sdiff_union_of_subset hbad_sub]
  have hge_good : 2 * (s \ bad).card ≤ ∑ a ∈ s \ bad, f a := by
    calc 2 * (s \ bad).card = ∑ _a ∈ s \ bad, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ s \ bad, f a := sum_le_sum h2
  have hge_bad : bad.card ≤ ∑ a ∈ bad, f a := by
    calc bad.card = ∑ _a ∈ bad, 1 := by simp
      _ ≤ ∑ a ∈ bad, f a := sum_le_sum h1
  have hcards := card_sdiff_add_card_eq_card hbad_sub
  omega

/-- Unconditional bipartite `C₄`-free bounds for `H2` (no `C₆` or `C₈` assumption needed):
- `2 * deg(x) + 1 ≤ |V_{s x}|` (`≥ 9`),
- `deg(x) + 3 ≤ |V_{≠ s x}|` (`≥ 7`),
- `3 * deg(x) + 4 ≤ |V|` (`≥ 16`),
- `∃ w, s w = s r ∧ ∀ p : G.Walk r w, 4 ≤ p.length` (so `diam(G) ≥ 4`). -/
theorem bipartite_c4_free_bounds {r x : V} {s : V → Fin 2}
    (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (h2 : G.degree r = 2)
    (hmin : ∀ v, v ≠ r → 3 ≤ G.degree v)
    (hnbrr : ∀ y, G.Adj r y → G.degree y = 3)
    (hx4 : 4 ≤ G.degree x)
    (hnbrx : ∀ y, G.Adj x y → G.degree y = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4) :
    2 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
    G.degree x + 3 ≤ (univ.filter fun z => s z ≠ s x).card ∧
    3 * G.degree x + 4 ≤ Fintype.card V ∧
    ∃ w : V, s w = s r ∧ ∀ p : G.Walk r w, 4 ≤ p.length := by
  classical
  have eraseCard : ∀ {u v : V}, G.Adj u v → ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
    intro u v huv
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 huv), card_neighborFinset_eq_degree]
  have deg_ge2 : ∀ v : V, 2 ≤ G.degree v := by
    intro v
    by_cases hvr : v = r
    · rw [hvr, h2]
    · have := hmin v hvr; omega
  have hS0 : 2 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card := by
    have hml := moore_layer2 (G := G) hc no4 x
    have cP2 : ((G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x).card =
        2 * G.degree x := by
      rw [card_sigma]
      have hterm : ∀ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card = 2 := by
        intro u hu
        have hxu : G.Adj x u := (G.mem_neighborFinset _ _).1 hu
        rw [eraseCard hxu.symm, hnbrx u hxu]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, mul_comm]
    omega
  have hS1 : G.degree x + 3 ≤ (univ.filter fun z => s z ≠ s x).card := by
    obtain ⟨y, hyN⟩ := Finset.card_pos.mp
      (by rw [card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset x).card)
    have hxy : G.Adj x y := (G.mem_neighborFinset _ _).1 hyN
    have hsy : s y ≠ s x := (hc hxy).symm
    have hfilter_eq : (univ.filter fun z => s z = s y) = (univ.filter fun z => s z ≠ s x) := by
      ext z; simp only [mem_filter, mem_univ, true_and]; omega
    rw [← hfilter_eq]
    have hml := moore_layer2 (G := G) hc no4 y
    have hxNy : x ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).2 hxy.symm
    have cNy_erase : ((G.neighborFinset y).erase x).card = 2 := by
      rw [card_erase_of_mem hxNy, card_neighborFinset_eq_degree, hnbrx y hxy]
    let bad := ((G.neighborFinset y).erase x).filter fun u => u = r
    have hbad_le : bad.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have htail : 2 * ((G.neighborFinset y).erase x).card - 1 ≤
        ∑ u ∈ (G.neighborFinset y).erase x, ((G.neighborFinset u).erase y).card := by
      apply sum_ge_two_sub_one (bad := bad) (filter_subset _ _) hbad_le
      · intro u hu
        have hyu : G.Adj y u := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_filter.mp hu).1)
        rw [eraseCard hyu.symm]
        have := deg_ge2 u; omega
      · intro u hu
        obtain ⟨hu1, hnbad⟩ := mem_sdiff.mp hu
        have hur : u ≠ r := fun eq => hnbad (mem_filter.mpr ⟨hu1, eq⟩)
        have hyu : G.Adj y u := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hu1)
        rw [eraseCard hyu.symm]
        have := hmin u hur; omega
    have hcard_eq : ((G.neighborFinset y).sigma fun u => (G.neighborFinset u).erase y).card =
        (G.degree x - 1) + ∑ u ∈ (G.neighborFinset y).erase x, ((G.neighborFinset u).erase y).card := by
      rw [card_sigma, ← add_sum_erase (G.neighborFinset y) _ hxNy, eraseCard hxy]
    omega
  have hsum_card : (univ.filter fun z => s z = s x).card +
      (univ.filter fun z => s z ≠ s x).card = Fintype.card V := by
    simpa [card_univ] using card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun z => s z = s x)
  -- Every colour class has size ≥ 7, whereas ≤ 5 vertices of colour s r lie within distance ≤ 3 of r.
  have hSr_ge : 7 ≤ (univ.filter fun z => s z = s r).card := by
    by_cases hsr : s r = s x
    · rw [hsr]; omega
    · have hfeq : (univ.filter fun z => s z = s r) = (univ.filter fun z => s z ≠ s x) := by
        ext z; simp only [mem_filter, mem_univ, true_and]; omega
      rw [hfeq]; omega
  let Ball2 : Finset V := insert r ((G.neighborFinset r).biUnion fun u => (G.neighborFinset u).erase r)
  have hBall2_le : Ball2.card ≤ 5 := by
    have hbi : ((G.neighborFinset r).biUnion fun u => (G.neighborFinset u).erase r).card ≤ 4 := by
      calc ((G.neighborFinset r).biUnion fun u => (G.neighborFinset u).erase r).card
          ≤ ∑ u ∈ G.neighborFinset r, ((G.neighborFinset u).erase r).card := card_biUnion_le
        _ = ∑ _u ∈ G.neighborFinset r, 2 := by
          apply sum_congr rfl
          intro u hu
          have hru : G.Adj r u := (G.mem_neighborFinset _ _).1 hu
          rw [eraseCard hru.symm, hnbrr u hru]
        _ = 4 := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, h2]
    exact (card_insert_le _ _).trans (by omega)
  have hex_far : ∃ w : V, s w = s r ∧ w ∉ Ball2 := by
    by_contra hnone
    push Not at hnone
    have hsub : (univ.filter fun z => s z = s r) ⊆ Ball2 := fun z hz => hnone z (mem_filter.mp hz).2
    have := card_le_card hsub
    omega
  obtain ⟨w, hsw, hw_not⟩ := hex_far
  have hdist4 : ∀ p : G.Walk r w, 4 ≤ p.length := by
    intro p
    by_contra hlt
    apply hw_not
    match p with
    | .nil => exact mem_insert_self r _
    | .cons h1 .nil => exact (hc h1 hsw.symm).elim
    | .cons h1 (.cons h2 .nil) =>
      by_cases hwr : w = r
      · rw [hwr]; exact mem_insert_self r _
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).2 h1,
          mem_erase.mpr ⟨hwr, (G.mem_neighborFinset _ _).2 h2⟩⟩)
    | .cons h1 (.cons h2 (.cons h3 .nil)) =>
      exact (diff_of_adj3 hc h1 h2 h3 hsw).elim
    | .cons _ (.cons _ (.cons _ (.cons _ q))) =>
      simp only [Walk.length_cons] at hlt
      omega
  exact ⟨hS0, hS1, by omega, w, hsw, hdist4⟩

/-- Exact bipartite girth-10 Moore bound for `H2`:
if `G` is bipartite (`s : V → Fin 2`), has one degree-2 vertex `r`, all other vertices of
degree `≥ 3`, a vertex `x` of degree `d ≥ 4` whose neighbours all have degree 3, and avoids
4-, 6-, and 8-cycles, then:
- `10 * d - 1 ≤ |{z | s z = s x}|` (`≥ 39`),
- `5 * d + 11 ≤ |{z | s z ≠ s x}|` (`≥ 31`),
- `15 * d + 10 ≤ Fintype.card V` (`≥ 70`). -/
theorem girth10_high_deg_bounds {r x : V} {s : V → Fin 2}
    (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (h2 : G.degree r = 2)
    (hmin : ∀ v, v ≠ r → 3 ≤ G.degree v)
    (hx4 : 4 ≤ G.degree x)
    (hnbrx : ∀ y, G.Adj x y → G.degree y = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    10 * G.degree x - 1 ≤ (univ.filter fun z => s z = s x).card ∧
    5 * G.degree x + 11 ≤ (univ.filter fun z => s z ≠ s x).card ∧
    15 * G.degree x + 10 ≤ Fintype.card V := by
  classical
  have eraseCard : ∀ {u v : V}, G.Adj u v → ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
    intro u v huv
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 huv), card_neighborFinset_eq_degree]
  have deg_ge2 : ∀ v : V, 2 ≤ G.degree v := by
    intro v
    by_cases hvr : v = r
    · rw [hvr, h2]
    · have := hmin v hvr; omega
  -- Part A: Moore layers from `x` give 10 * deg x - 1 ≤ |S0|.
  have hS0 : 10 * G.degree x - 1 ≤ (univ.filter fun z => s z = s x).card := by
    let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
    let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
    let P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
    have hml : 1 + P2.card + P4.card ≤ (univ.filter fun z => s z = s x).card :=
      moore_layers (G := G) hc no4 no6 no8 x
    have cP2 : P2.card = 2 * G.degree x := by
      change ((G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x).card = _
      rw [card_sigma]
      have hterm : ∀ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card = 2 := by
        intro u hu
        have hxu : G.Adj x u := (G.mem_neighborFinset _ _).1 hu
        rw [eraseCard hxu.symm, hnbrx u hxu]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, mul_comm]
    by_cases hsr : s r = s x
    · let bad2 := P2.filter fun p => p.2 = r
      have hbad2_le : bad2.card ≤ 1 := by
        rw [Finset.card_le_one]
        rintro ⟨u1, y1⟩ h1 ⟨u2, y2⟩ h2
        simp only [bad2, P2, mem_filter, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
        obtain ⟨⟨h1a, h1ne, h1b⟩, rfl⟩ := h1
        obtain ⟨⟨h2a, _, h2b⟩, rfl⟩ := h2
        have hu := unique_walk2 no4 h1ne h1a h1b h2a h2b
        subst hu; rfl
      have cP3 : 2 * P2.card - 1 ≤ P3.card := by
        rw [show P3.card = ∑ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card from card_sigma _ _]
        apply sum_ge_two_sub_one (bad := bad2) (filter_subset _ _) hbad2_le
        · intro p hp
          have hp2 : p ∈ P2 := (mem_filter.mp hp).1
          simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp2
          rw [eraseCard hp2.2.2.symm]
          have := deg_ge2 p.2; omega
        · intro p hp
          obtain ⟨hp2, hnbad⟩ := mem_sdiff.mp hp
          have hpr : p.2 ≠ r := fun eq => hnbad (mem_filter.mpr ⟨hp2, eq⟩)
          simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp2
          rw [eraseCard hp2.2.2.symm]
          have := hmin p.2 hpr; omega
      have cP4 : 2 * P3.card ≤ P4.card := by
        rw [show P4.card = ∑ q ∈ P3, ((G.neighborFinset q.2).erase q.1.2).card from card_sigma _ _]
        calc 2 * P3.card = ∑ _q ∈ P3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ q ∈ P3, ((G.neighborFinset q.2).erase q.1.2).card := by
            apply sum_le_sum
            intro q hq
            simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq
            have hqr : q.2 ≠ r := by
              intro eq
              have hdiff := diff_of_adj3 hc hq.1.1 hq.1.2.2 hq.2.2
              rw [eq, hsr] at hdiff
              exact hdiff rfl
            rw [eraseCard hq.2.2.symm]
            have := hmin q.2 hqr; omega
      omega
    · have cP3 : 2 * P2.card ≤ P3.card := by
        rw [show P3.card = ∑ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card from card_sigma _ _]
        calc 2 * P2.card = ∑ _p ∈ P2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card := by
            apply sum_le_sum
            intro p hp
            simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
            have hpr : p.2 ≠ r := by
              intro eq
              have hsame := same_of_adj2 hc hp.1 hp.2.2
              rw [eq] at hsame
              exact hsr hsame
            rw [eraseCard hp.2.2.symm]
            have := hmin p.2 hpr; omega
      let bad3 := P3.filter fun q => q.2 = r
      have hbad3_le : bad3.card ≤ 1 := by
        rw [Finset.card_le_one]
        rintro ⟨⟨u1, v1⟩, w1⟩ h1 ⟨⟨u2, v2⟩, w2⟩ h2
        simp only [bad3, P3, P2, mem_filter, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
        obtain ⟨⟨⟨h1a, h1ne1, h1b⟩, h1ne2, h1c⟩, rfl⟩ := h1
        obtain ⟨⟨⟨h2a, h2ne1, h2b⟩, h2ne2, h2c⟩, rfl⟩ := h2
        obtain ⟨hu, hv⟩ := unique_walk3 hc no4 no6 h1ne1 h1ne2 h2ne1 h2ne2 h1a h1b h1c h2a h2b h2c
        subst hu; subst hv; rfl
      have cP4 : 2 * P3.card - 1 ≤ P4.card := by
        rw [show P4.card = ∑ q ∈ P3, ((G.neighborFinset q.2).erase q.1.2).card from card_sigma _ _]
        apply sum_ge_two_sub_one (bad := bad3) (filter_subset _ _) hbad3_le
        · intro q hq
          have hq3 : q ∈ P3 := (mem_filter.mp hq).1
          simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq3
          rw [eraseCard hq3.2.2.symm]
          have := deg_ge2 q.2; omega
        · intro q hq
          obtain ⟨hq3, hnbad⟩ := mem_sdiff.mp hq
          have hqr : q.2 ≠ r := fun eq => hnbad (mem_filter.mpr ⟨hq3, eq⟩)
          simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq3
          rw [eraseCard hq3.2.2.symm]
          have := hmin q.2 hqr; omega
      omega
  -- Part B: Moore layers from a neighbour `y` of `x` give 5 * deg x + 11 ≤ |S1|.
  have hS1 : 5 * G.degree x + 11 ≤ (univ.filter fun z => s z ≠ s x).card := by
    obtain ⟨y, hyN⟩ := Finset.card_pos.mp
      (by rw [card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset x).card)
    have hxy : G.Adj x y := (G.mem_neighborFinset _ _).1 hyN
    have hsy : s y ≠ s x := (hc hxy).symm
    have hfilter_eq : (univ.filter fun z => s z = s y) = (univ.filter fun z => s z ≠ s x) := by
      ext z; simp only [mem_filter, mem_univ, true_and]; omega
    rw [← hfilter_eq]
    let Q1 := G.neighborFinset y
    let Q2 := Q1.sigma fun u => (G.neighborFinset u).erase y
    let Q3 := Q2.sigma fun p => (G.neighborFinset p.2).erase p.1
    let Q4 := Q3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
    have hml : 1 + Q2.card + Q4.card ≤ (univ.filter fun z => s z = s y).card :=
      moore_layers (G := G) hc no4 no6 no8 y
    have hdy : G.degree y = 3 := hnbrx y hxy
    have cQ1 : Q1.card = 3 := by rw [card_neighborFinset_eq_degree, hdy]
    have hxQ1 : x ∈ Q1 := (G.mem_neighborFinset _ _).2 hxy.symm
    have cQ1e : (Q1.erase x).card = 2 := by rw [card_erase_of_mem hxQ1, cQ1]
    have hQ2_split : Q2.card = (G.degree x - 1) +
        ∑ u ∈ Q1.erase x, ((G.neighborFinset u).erase y).card := by
      change (Q1.sigma fun u => (G.neighborFinset u).erase y).card = _
      rw [card_sigma, ← add_sum_erase Q1 _ hxQ1, eraseCard hxy]
    by_cases hsry : s r = s y
    · have cQ2 : G.degree x + 3 ≤ Q2.card := by
        have htail : 4 ≤ ∑ u ∈ Q1.erase x, ((G.neighborFinset u).erase y).card := by
          calc 4 = 2 * (Q1.erase x).card := by omega
            _ = ∑ _u ∈ Q1.erase x, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ u ∈ Q1.erase x, ((G.neighborFinset u).erase y).card := by
              apply sum_le_sum
              intro u hu
              have hyu : G.Adj y u := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hu)
              have hur : u ≠ r := fun eq => hc (eq ▸ hyu) hsry.symm
              rw [eraseCard hyu.symm]
              have := hmin u hur; omega
        omega
      let bad2 := Q2.filter fun p => p.2 = r
      have hbad2_le : bad2.card ≤ 1 := by
        rw [Finset.card_le_one]
        rintro ⟨u1, z1⟩ h1 ⟨u2, z2⟩ h2
        simp only [bad2, Q2, Q1, mem_filter, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
        obtain ⟨⟨h1a, h1ne, h1b⟩, rfl⟩ := h1
        obtain ⟨⟨h2a, _, h2b⟩, rfl⟩ := h2
        have hu := unique_walk2 no4 h1ne h1a h1b h2a h2b
        subst hu; rfl
      have cQ3 : 2 * Q2.card - 1 ≤ Q3.card := by
        rw [show Q3.card = ∑ p ∈ Q2, ((G.neighborFinset p.2).erase p.1).card from card_sigma _ _]
        apply sum_ge_two_sub_one (bad := bad2) (filter_subset _ _) hbad2_le
        · intro p hp
          have hp2 : p ∈ Q2 := (mem_filter.mp hp).1
          simp only [Q2, Q1, mem_sigma, mem_neighborFinset, mem_erase] at hp2
          rw [eraseCard hp2.2.2.symm]
          have := deg_ge2 p.2; omega
        · intro p hp
          obtain ⟨hp2, hnbad⟩ := mem_sdiff.mp hp
          have hpr : p.2 ≠ r := fun eq => hnbad (mem_filter.mpr ⟨hp2, eq⟩)
          simp only [Q2, Q1, mem_sigma, mem_neighborFinset, mem_erase] at hp2
          rw [eraseCard hp2.2.2.symm]
          have := hmin p.2 hpr; omega
      have cQ4 : 2 * Q3.card ≤ Q4.card := by
        rw [show Q4.card = ∑ q ∈ Q3, ((G.neighborFinset q.2).erase q.1.2).card from card_sigma _ _]
        calc 2 * Q3.card = ∑ _q ∈ Q3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ q ∈ Q3, ((G.neighborFinset q.2).erase q.1.2).card := by
            apply sum_le_sum
            intro q hq
            simp only [Q3, Q2, Q1, mem_sigma, mem_neighborFinset, mem_erase] at hq
            have hqr : q.2 ≠ r := by
              intro eq
              have hdiff := diff_of_adj3 hc hq.1.1 hq.1.2.2 hq.2.2
              rw [eq, hsry] at hdiff
              exact hdiff rfl
            rw [eraseCard hq.2.2.symm]
            have := hmin q.2 hqr; omega
      omega
    · have cQ3 : 2 * Q2.card ≤ Q3.card := by
        rw [show Q3.card = ∑ p ∈ Q2, ((G.neighborFinset p.2).erase p.1).card from card_sigma _ _]
        calc 2 * Q2.card = ∑ _p ∈ Q2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ Q2, ((G.neighborFinset p.2).erase p.1).card := by
            apply sum_le_sum
            intro p hp
            simp only [Q2, Q1, mem_sigma, mem_neighborFinset, mem_erase] at hp
            have hpr : p.2 ≠ r := by
              intro eq
              have hsame := same_of_adj2 hc hp.1 hp.2.2
              rw [eq] at hsame
              exact hsry hsame
            rw [eraseCard hp.2.2.symm]
            have := hmin p.2 hpr; omega
      by_cases hrQ1 : r ∈ Q1
      · have hyr : G.Adj y r := (G.mem_neighborFinset _ _).1 hrQ1
        have cQ2 : G.degree x + 2 ≤ Q2.card := by
          let bad1 := (Q1.erase x).filter fun u => u = r
          have hbad1_le : bad1.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
          have htail : 2 * (Q1.erase x).card - 1 ≤
              ∑ u ∈ Q1.erase x, ((G.neighborFinset u).erase y).card := by
            apply sum_ge_two_sub_one (bad := bad1) (filter_subset _ _) hbad1_le
            · intro u hu
              have hyu : G.Adj y u := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_filter.mp hu).1)
              rw [eraseCard hyu.symm]
              have := deg_ge2 u; omega
            · intro u hu
              obtain ⟨hu1, hnbad⟩ := mem_sdiff.mp hu
              have hur : u ≠ r := fun eq => hnbad (mem_filter.mpr ⟨hu1, eq⟩)
              have hyu : G.Adj y u := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hu1)
              rw [eraseCard hyu.symm]
              have := hmin u hur; omega
          omega
        have cQ4 : 2 * Q3.card ≤ Q4.card := by
          rw [show Q4.card = ∑ q ∈ Q3, ((G.neighborFinset q.2).erase q.1.2).card from card_sigma _ _]
          calc 2 * Q3.card = ∑ _q ∈ Q3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ q ∈ Q3, ((G.neighborFinset q.2).erase q.1.2).card := by
              apply sum_le_sum
              intro q hq
              simp only [Q3, Q2, Q1, mem_sigma, mem_neighborFinset, mem_erase] at hq
              have hqr : q.2 ≠ r := by
                intro eq
                exact no_loop4 no4 hq.1.2.1 hq.2.1 hq.1.1 hq.1.2.2 hq.2.2 (eq ▸ hyr.symm)
              rw [eraseCard hq.2.2.symm]
              have := hmin q.2 hqr; omega
        omega
      · have cQ2 : G.degree x + 3 ≤ Q2.card := by
          have htail : 4 ≤ ∑ u ∈ Q1.erase x, ((G.neighborFinset u).erase y).card := by
            calc 4 = 2 * (Q1.erase x).card := by omega
              _ = ∑ _u ∈ Q1.erase x, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ u ∈ Q1.erase x, ((G.neighborFinset u).erase y).card := by
                apply sum_le_sum
                intro u hu
                have huQ1 : u ∈ Q1 := mem_of_mem_erase hu
                have hyu : G.Adj y u := (G.mem_neighborFinset _ _).1 huQ1
                have hur : u ≠ r := fun eq => hrQ1 (eq ▸ huQ1)
                rw [eraseCard hyu.symm]
                have := hmin u hur; omega
          omega
        let bad3 := Q3.filter fun q => q.2 = r
        have hbad3_le : bad3.card ≤ 1 := by
          rw [Finset.card_le_one]
          rintro ⟨⟨u1, v1⟩, w1⟩ h1 ⟨⟨u2, v2⟩, w2⟩ h2
          simp only [bad3, Q3, Q2, Q1, mem_filter, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
          obtain ⟨⟨⟨h1a, h1ne1, h1b⟩, h1ne2, h1c⟩, rfl⟩ := h1
          obtain ⟨⟨⟨h2a, h2ne1, h2b⟩, h2ne2, h2c⟩, rfl⟩ := h2
          obtain ⟨hu, hv⟩ := unique_walk3 hc no4 no6 h1ne1 h1ne2 h2ne1 h2ne2 h1a h1b h1c h2a h2b h2c
          subst hu; subst hv; rfl
        have cQ4 : 2 * Q3.card - 1 ≤ Q4.card := by
          rw [show Q4.card = ∑ q ∈ Q3, ((G.neighborFinset q.2).erase q.1.2).card from card_sigma _ _]
          apply sum_ge_two_sub_one (bad := bad3) (filter_subset _ _) hbad3_le
          · intro q hq
            have hq3 : q ∈ Q3 := (mem_filter.mp hq).1
            simp only [Q3, Q2, Q1, mem_sigma, mem_neighborFinset, mem_erase] at hq3
            rw [eraseCard hq3.2.2.symm]
            have := deg_ge2 q.2; omega
          · intro q hq
            obtain ⟨hq3, hnbad⟩ := mem_sdiff.mp hq
            have hqr : q.2 ≠ r := fun eq => hnbad (mem_filter.mpr ⟨hq3, eq⟩)
            simp only [Q3, Q2, Q1, mem_sigma, mem_neighborFinset, mem_erase] at hq3
            rw [eraseCard hq3.2.2.symm]
            have := hmin q.2 hqr; omega
        omega
  have hsum_card : (univ.filter fun z => s z = s x).card +
      (univ.filter fun z => s z ≠ s x).card = Fintype.card V := by
    simpa [card_univ] using card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun z => s z = s x)
  exact ⟨hS0, hS1, by omega⟩

omit [DecidableEq V] in
/-- In any 2-coloured graph, the sums of degrees on the two colour classes are equal. -/
theorem bipartite_degree_balance {s : V → Fin 2}
    (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v) (c : Fin 2) :
    ∑ v ∈ univ.filter (fun z => s z = c), G.degree v =
    ∑ v ∈ univ.filter (fun z => s z ≠ c), G.degree v := by
  classical
  let A := univ.filter fun z => s z = c
  let B := univ.filter fun z => s z ≠ c
  have hA : ∑ v ∈ A, G.degree v = ∑ v ∈ A, (B.filter fun w => G.Adj v w).card := by
    apply sum_congr rfl
    intro v hv
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [G.mem_neighborFinset, B, mem_filter, mem_univ, true_and]
    have hsv : s v = c := (mem_filter.mp hv).2
    exact ⟨fun h => ⟨fun hsw => hc h (hsv.trans hsw.symm), h⟩, fun h => h.2⟩
  have hB : ∑ w ∈ B, G.degree w = ∑ w ∈ B, (A.filter fun v => G.Adj v w).card := by
    apply sum_congr rfl
    intro w hw
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [G.mem_neighborFinset, A, mem_filter, mem_univ, true_and]
    have hsw : s w ≠ c := (mem_filter.mp hw).2
    exact ⟨fun h => ⟨by have := hc h; omega, h.symm⟩, fun h => h.2.symm⟩
  rw [hA, hB]
  simp only [card_filter]
  exact sum_comm

end W2BipHighDeg

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1.H2 := by
  intro bip10 bip6 nonbip V G _ _ r h2 hmin hcut hedge hnbr htouch hex
  classical
  by_cases h48 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
  · obtain ⟨v, w, hw, hl | hl⟩ := h48
    · exact ⟨2, v, w, by decide, hw, hl⟩
    · exact ⟨3, v, w, by decide, hw, hl⟩
  have no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 :=
    fun ⟨v, w, hw, hl⟩ => h48 ⟨v, w, hw, Or.inl hl⟩
  have no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 :=
    fun ⟨v, w, hw, hl⟩ => h48 ⟨v, w, hw, Or.inr hl⟩
  obtain ⟨x0, hx0ne, hx04⟩ := hex
  have hdensity := W2HighDeg.deg3_density (G := G) r h2 hmin hedge hnbr htouch
  have hcard5 : 5 ≤ Fintype.card V := by
    have hHpos : 1 ≤ ((univ : Finset V).filter fun x => 4 ≤ G.degree x).card :=
      Finset.card_pos.mpr ⟨x0, mem_filter.mpr ⟨mem_univ _, hx04⟩⟩
    have := hdensity.2.2.1
    omega
  have hp5 := W2RootP5.has_induced_p5 (G := G) r h2 hmin hcut hnbr hcard5 no4
  by_cases hbip : G.IsBipartite
  · obtain ⟨color⟩ := hbip
    let s : V → Fin 2 := color
    have hc : ∀ ⦃u v : V⦄, G.Adj u v → s u ≠ s v := fun _ _ e => color.valid e
    have hbal := W2BipHighDeg.bipartite_degree_balance (G := G) hc (s r)
    have hbip_c4 : ∀ x : V, 4 ≤ G.degree x →
        2 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
        G.degree x + 3 ≤ (univ.filter fun z => s z ≠ s x).card ∧
        3 * G.degree x + 4 ≤ Fintype.card V := by
      intro x hx4
      have h := W2BipHighDeg.bipartite_c4_free_bounds (G := G) hc h2 hmin hnbr hx4
        (fun y hxy => W2HighDeg.high_nbr_deg_three r hmin hedge hnbr hx4 hxy) no4
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hfar : ∃ w : V, s w = s r ∧ ∀ p : G.Walk r w, 4 ≤ p.length :=
      (W2BipHighDeg.bipartite_c4_free_bounds (G := G) hc h2 hmin hnbr hx04
        (fun y hxy => W2HighDeg.high_nbr_deg_three r hmin hedge hnbr hx04 hxy) no4).2.2.2
    by_cases h6 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6
    · obtain ⟨k, v, c, hk, hc', hl⟩ :=
        bip6 V G r s h2 hmin hcut hedge hnbr htouch ⟨x0, hx0ne, hx04⟩
          hc hbal h48 h6 hfar hp5 hdensity hbip_c4
      exact ⟨k, v, c, by omega, hc', hl⟩
    · have no468 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧
          (w.length = 4 ∨ w.length = 6 ∨ w.length = 8) := by
        rintro ⟨v, w, hw, h4 | h6' | h8⟩
        · exact no4 ⟨v, w, hw, h4⟩
        · exact h6 ⟨v, w, hw, h6'⟩
        · exact no8 ⟨v, w, hw, h8⟩
      have hg10 : ∀ x : V, 4 ≤ G.degree x →
          10 * G.degree x - 1 ≤ (univ.filter fun z => s z = s x).card ∧
          5 * G.degree x + 11 ≤ (univ.filter fun z => s z ≠ s x).card ∧
          15 * G.degree x + 10 ≤ Fintype.card V := by
        intro x hx4
        exact W2BipHighDeg.girth10_high_deg_bounds (G := G) hc h2 hmin hx4
          (fun y hxy => W2HighDeg.high_nbr_deg_three r hmin hedge hnbr hx4 hxy) no4 h6 no8
      obtain ⟨k, v, c, hk, hc', hl⟩ :=
        bip10 V G r s h2 hmin hcut hedge hnbr htouch ⟨x0, hx0ne, hx04⟩
          hc hbal no468 hfar hp5 hdensity hg10
      exact ⟨k, v, c, by omega, hc', hl⟩
  · by_cases hdiam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2
    · exact W2DiamTwo.diam_two_of_high_cubic_nbrs (G := G) hx04
        (fun y hxy => W2HighDeg.high_nbr_deg_three r hmin hedge hnbr hx04 hxy) hdiam2
    have hdiam3 : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length := by
      push Not at hdiam2
      obtain ⟨u, v, huv⟩ := hdiam2
      exact ⟨u, v, fun p => by have := huv p; omega⟩
    have h2ball : ∀ x : V, 4 ≤ G.degree x →
        1 + 2 * G.degree x ≤ Fintype.card V ∧
        ((∀ y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z) → 1 + 3 * G.degree x ≤ Fintype.card V) := by
      intro x hx4
      exact W2HighDeg.two_ball_card (G := G) no4
        (fun y hxy => W2HighDeg.high_nbr_deg_three r hmin hedge hnbr hx4 hxy)
    have hclaw := W2HighDeg.claw_free_structure (G := G) r h2 hmin hedge hnbr no4
    obtain ⟨k, v, c, hk, hc', hl⟩ :=
      nonbip V G r h2 hmin hcut hedge hnbr htouch ⟨x0, hx0ne, hx04⟩
        hbip h48 hdiam3 hp5 hdensity h2ball hclaw
    exact ⟨k, v, c, by omega, hc', hl⟩

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1
