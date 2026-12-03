import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Tauto

-- Reduction Erdos64.erdos_64.R3.H1.R1.H1.R1.H2.R1 of step Erdos64.erdos_64.R3.H1.R1.H1.R1.H2
-- Credit: @animeinc

/-!
Structural reduction of the 2-connected non-cubic high-degree-independent-set branch
`Erdos64.erdos_64.R3.H1.R1.H1.R1.H2` of Erdős Problem 64.

Using `3 ≤ G.minDegree`, 2-connectivity, high-degree independence (`hHind`), and `∃ v, 4 ≤ deg v`,
we establish purely analytically (zero auxiliary defs/structures/instances):
1. `Diam2Proof`: full Avery Carr diameter `≥ 3` theorem for ALL `minDegree ≥ 3`, `{C_4, C_8}`-free
   graphs (both triangle-containing and triangle-free).
2. `R3H1H2Core`: 2-connectedness implies connectivity and bridgelessness (every edge lies on a
   simple cycle); high-degree independent-set degree-sum bound `3 * |H| + ∑_{u ∈ H} deg(u) ≤ 3 * |V|`
   and `7 * |H| ≤ 3 * |V|`; `C_4`-free 2-ball bounds (`1 + 2 * deg(v) ≤ |V|` general,
   `1 + 3 * deg(v) ≤ |V|` triangle-free at `v`); edge-disjointness of triangles (`≥ 2` degree-3
   vertices per triangle); bipartite cycle parity.
3. `R6HoleP5`: Dirac chordal theorem giving an induced hole of length `≥ 5` for `C_4`-free
   `minDegree ≥ 3` graphs.
4. `TFC5Star`, `TFInducedP8`, `TFGirthBounds`, `TFOddCycleBounds`: full Gao-Shan (2022) induced
   `P_8` theorem, `C_5`-star dichotomy, unified degree-boosted odd/even Moore tree bounds (giving
   `61 ≤ |V|` for girth `≥ 9` and `77 ≤ |V|` for bipartite girth `≥ 7`), girth-7 eccentricity `≥ 4`
   for `deg ≤ 4`, and shortest odd cycle `5m+3` / `8m+4` bounds when non-bipartite.

We split `Erdos64.erdos_64.R3.H1.R1.H1.R1.H2` into four hypotheses:
- `H1`: monotone `minDegree ≥ 3 + hHind` finite exclusions for girth `≥ 6` (`28 ≤ |V|`) and
  girth `≥ 7` (`42 ≤ |V|`).
- `H2`: monotone `minDegree ≥ 3 + hHind` finite exclusions for general (`21 ≤ |V|`) and
  triangle-free (`24 ≤ |V|`) graphs.
- `H3`: triangle-containing 2-connected `hHind` core (`21 ≤ |V|`, bridgeless, `diam ≥ 3`,
  `3*|H| + ∑_{u∈H} deg u ≤ 3*|V|`, `1 + 2*deg v ≤ |V|`, edge-disjoint triangles, induced hole
  `≥ 5`; target `5 ≤ k`).
- `H4`: triangle-free 2-connected `hHind` core (`24 ≤ |V|`, girth `≥ 6 => 28`, girth `≥ 7 => 42` /
  `ecc ≥ 4` / `bipartite => 77`, girth `≥ 9 => 61`, unified odd/even Moore bounds, bridgeless,
  `diam ≥ 3`, `3*|H| + ∑_{u∈H} deg u ≤ 3*|V|`, induced `P_8`, `C_5`-star, non-bipartite shortest
  odd cycle `5m+3` / `8m+4` bounds; target `5 ≤ k`).
-/

namespace Diam2Proof

open SimpleGraph Finset
open scoped Classical

private theorem exists_cycle4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]

private theorem exists_cycle8 {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (n02 : v0 ≠ v2) (n03 : v0 ≠ v3) (n04 : v0 ≠ v4) (n05 : v0 ≠ v5) (n06 : v0 ≠ v6)
    (n13 : v1 ≠ v3) (n14 : v1 ≠ v4) (n15 : v1 ≠ v5) (n16 : v1 ≠ v6) (n17 : v1 ≠ v7)
    (n24 : v2 ≠ v4) (n25 : v2 ≠ v5) (n26 : v2 ≠ v6) (n27 : v2 ≠ v7)
    (n35 : v3 ≠ v5) (n36 : v3 ≠ v6) (n37 : v3 ≠ v7)
    (n46 : v4 ≠ v6) (n47 : v4 ≠ v7)
    (n57 : v5 ≠ v7) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8 := by
  refine ⟨v0, .cons e01 (.cons e12 (.cons e23 (.cons e34 (.cons e45 (.cons e56 (.cons e67 (.cons e70 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, e01.ne.symm, e12.ne, e23.ne, e34.ne, e45.ne, e56.ne, e67.ne, e70.ne,
    n02.symm, n03.symm, n04.symm, n05.symm, n06.symm,
    n13, n14, n15, n16, n17, n24, n25, n26, n27, n35, n36, n37, n46, n47, n57]

private theorem exists_third_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : ∀ v : V, 3 ≤ G.degree v) (x a b : V) :
    ∃ y : V, G.Adj x y ∧ y ≠ a ∧ y ≠ b := by
  have hlt : ({a, b} : Finset V).card < (G.neighborFinset x).card := by
    have hcard : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    have hdeg := hmin x
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  obtain ⟨y, hyN, hyAB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hyN
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyAB
  exact ⟨y, hxy, hyAB.1, hyAB.2⟩

private theorem exists_common_nbr {V : Type*} {G : SimpleGraph V}
    (hdiam : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ z : V, G.Adj u z ∧ G.Adj z v := by
  obtain ⟨p, hp⟩ := hdiam u v
  cases p with
  | nil => exact (hne rfl).elim
  | cons h1 p1 =>
    cases p1 with
    | nil => exact (hnadj h1).elim
    | cons h2 p2 =>
      cases p2 with
      | nil => exact ⟨_, h1, h2⟩
      | cons _ _ => simp only [Walk.length_cons] at hp; omega

/-- No-matching-of-size-2 C5-star lemma for triangle-free `{C4, C8}`-free graphs. -/
private theorem tf_edge_c5_no_disjoint_pair {V : Type*} {G : SimpleGraph V}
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

/-- Triangle-free diameter-2 impossibility for `minDegree >= 3`, `{C4, C8}`-free graphs. -/
private theorem tf_no_diam2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : Nonempty V) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    (hdiam : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) : False := by
  obtain ⟨a⟩ := hne
  have hda : 3 ≤ (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]; exact hmin a
  obtain ⟨b, hbN⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card)
  have hab : G.Adj a b := (G.mem_neighborFinset a b).mp hbN
  have hda_rem : 2 ≤ ((G.neighborFinset a).erase b).card := by
    rw [Finset.card_erase_of_mem hbN]; omega
  obtain ⟨u₁, hu₁m, u₂, hu₂m, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset a).erase b).card)
  have hu₁b : u₁ ≠ b := (Finset.mem_erase.mp hu₁m).1
  have hu₂b : u₂ ≠ b := (Finset.mem_erase.mp hu₂m).1
  have hau₁ : G.Adj a u₁ := (G.mem_neighborFinset a u₁).mp (Finset.mem_erase.mp hu₁m).2
  have hau₂ : G.Adj a u₂ := (G.mem_neighborFinset a u₂).mp (Finset.mem_erase.mp hu₂m).2
  have hdb : 3 ≤ (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]; exact hmin b
  have haNb : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
  have hdb_rem : 2 ≤ ((G.neighborFinset b).erase a).card := by
    rw [Finset.card_erase_of_mem haNb]; omega
  obtain ⟨w₁, hw₁m, w₂, hw₂m, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset b).erase a).card)
  have hw₁a : w₁ ≠ a := (Finset.mem_erase.mp hw₁m).1
  have hw₂a : w₂ ≠ a := (Finset.mem_erase.mp hw₂m).1
  have hbw₁ : G.Adj b w₁ := (G.mem_neighborFinset b w₁).mp (Finset.mem_erase.mp hw₁m).2
  have hbw₂ : G.Adj b w₂ := (G.mem_neighborFinset b w₂).mp (Finset.mem_erase.mp hw₂m).2
  have hpair : ∀ u w, G.Adj a u → u ≠ b → G.Adj b w → w ≠ a →
      ∃ z, G.Adj u z ∧ G.Adj z w := by
    intro u w hau hub hbw hwa
    have huw_ne : u ≠ w := fun h => htf a b u hab (h ▸ hbw) hau.symm
    have huw_nadj : ¬ G.Adj u w := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hau h hbw.symm hab.symm hwa.symm hub
      exact hno4 r c hc hl
    exact exists_common_nbr hdiam huw_ne huw_nadj
  obtain ⟨z₁, hu₁z₁, hz₁w₁⟩ := hpair u₁ w₁ hau₁ hu₁b hbw₁ hw₁a
  obtain ⟨z₂, hu₂z₂, hz₂w₂⟩ := hpair u₂ w₂ hau₂ hu₂b hbw₂ hw₂a
  rcases tf_edge_c5_no_disjoint_pair htf hno4 hno8 hab hu₁b hw₁a hu₂b hw₂a
      hau₁ hu₁z₁ hz₁w₁ hbw₁.symm hau₂ hu₂z₂ hz₂w₂ hbw₂.symm with h | h
  · exact hu12 h
  · exact hw12 h

/-- Main theorem: every finite graph with `3 ≤ G.minDegree` and diameter ≤ 2 contains a `C_4` or `C_8`. -/
theorem diam2_has_c4_or_c8 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin_deg : 3 ≤ G.minDegree)
    (hdiam : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  by_contra hno
  have hne : Nonempty V := by
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    have h0 : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
    omega
  have hmin : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hmin_deg (G.minDegree_le_degree v)
  have hmin_cl : ∀ (v : V) (i : Fintype (G.neighborSet v)), 3 ≤ @SimpleGraph.degree V G v i :=
    fun v _ => by convert hmin v
  have hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 := fun w c hc hl =>
    hno ⟨2, w, c, by omega, hc, by simpa using hl⟩
  have hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8 := fun w c hc hl =>
    hno ⟨3, w, c, by omega, hc, by simpa using hl⟩
  by_cases htri : ∃ v a b : V, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v
  · obtain ⟨v, a, b, hva, hab, hbv⟩ := htri
    obtain ⟨a', haa', ha'v, ha'b⟩ := exists_third_nbr (fun x => hmin_cl x _) a v b
    obtain ⟨b', hbb', hb'v, hb'a⟩ := exists_third_nbr (fun x => hmin_cl x _) b v a
    have hna'v : ¬ G.Adj a' v := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hbv.symm hab.symm haa' h hva.ne ha'b.symm
      exact hno4 r c hc hl
    have hna'b : ¬ G.Adj a' b := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hbv hva haa' h hab.ne.symm ha'v.symm
      exact hno4 r c hc hl
    have hnb'v : ¬ G.Adj b' v := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hva hab hbb' h hbv.ne.symm hb'a.symm
      exact hno4 r c hc hl
    have hnb'a : ¬ G.Adj b' a := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hva.symm hbv.symm hbb' h hab.ne hb'v.symm
      exact hno4 r c hc hl
    have ha'b' : a' ≠ b' := fun h => hna'b (h ▸ hbb'.symm)
    have hna'b' : ¬ G.Adj a' b' := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 haa' h hbb'.symm hab.symm hb'a.symm ha'b
      exact hno4 r c hc hl
    obtain ⟨z, ha'z, hzb'⟩ := exists_common_nbr hdiam ha'b' hna'b'
    have hzv : z ≠ v := fun h => hna'v (h ▸ ha'z)
    have hza : z ≠ a := fun h => hnb'a (h ▸ hzb'.symm)
    have hzb : z ≠ b := fun h => hna'b (h ▸ ha'z)
    have hnzv : ¬ G.Adj z v := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hva haa' ha'z h ha'v.symm hza.symm
      exact hno4 r c hc hl
    have hnza : ¬ G.Adj z a := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hab hbb' hzb'.symm h hb'a.symm hzb.symm
      exact hno4 r c hc hl
    have hnzb : ¬ G.Adj z b := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hab.symm haa' ha'z h ha'b.symm hza.symm
      exact hno4 r c hc hl
    obtain ⟨w, hzw, hwv⟩ := exists_common_nbr hdiam hzv hnzv
    have hwa : w ≠ a := fun h => hnza (h ▸ hzw)
    have hwb : w ≠ b := fun h => hnzb (h ▸ hzw)
    have hwa' : w ≠ a' := fun h => hna'v (h ▸ hwv)
    have hwb' : w ≠ b' := fun h => hnb'v (h ▸ hwv)
    have hnwa : ¬ G.Adj w a := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 h hab hbv hwv.symm hwb hva.ne.symm
      exact hno4 r c hc hl
    have hnwb : ¬ G.Adj w b := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 h hab.symm hva.symm hwv.symm hwa hbv.ne
      exact hno4 r c hc hl
    have hnwa' : ¬ G.Adj w a' := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 h haa'.symm hva.symm hwv.symm hwa ha'v
      exact hno4 r c hc hl
    have hnwb' : ¬ G.Adj w b' := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 h hbb'.symm hbv hwv.symm hwb hb'v
      exact hno4 r c hc hl
    obtain ⟨w', hww', hw'v, hw'z⟩ := exists_third_nbr (fun x => hmin_cl x _) w v z
    have hw'a : w' ≠ a := fun h => hnwa (h ▸ hww')
    have hw'b : w' ≠ b := fun h => hnwb (h ▸ hww')
    have hw'a' : w' ≠ a' := fun h => hnwa' (h ▸ hww')
    have hw'b' : w' ≠ b' := fun h => hnwb' (h ▸ hww')
    have hnw'a : ¬ G.Adj w' a := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hwv.symm hww' h hva.symm hw'v.symm hwa
      exact hno4 r c hc hl
    have hnw'b : ¬ G.Adj w' b := fun h => by
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hwv.symm hww' h hbv hw'v.symm hwb
      exact hno4 r c hc hl
    by_cases hw'z_adj : G.Adj w' z
    · -- Subcase B: `w' ~ z`
      have hnw'v : ¬ G.Adj w' v := fun h => by
        obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hwv.symm hzw.symm hw'z_adj.symm h hzv.symm hww'.ne
        exact hno4 r c hc hl
      have hnw'a' : ¬ G.Adj w' a' := fun h => by
        obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hww' h ha'z hzw hwa' hw'z
        exact hno4 r c hc hl
      have hnw'b' : ¬ G.Adj w' b' := fun h => by
        obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hww' h hzb'.symm hzw hwb' hw'z
        exact hno4 r c hc hl
      obtain ⟨w'', hw'w'', hw''w, hw''z⟩ := exists_third_nbr (fun x => hmin_cl x _) w' w z
      have hw''v : w'' ≠ v := fun h => hnw'v (h ▸ hw'w'')
      have hw''a : w'' ≠ a := fun h => hnw'a (h ▸ hw'w'')
      have hw''b : w'' ≠ b := fun h => hnw'b (h ▸ hw'w'')
      have hw''a' : w'' ≠ a' := fun h => hnw'a' (h ▸ hw'w'')
      have hw''b' : w'' ≠ b' := fun h => hnw'b' (h ▸ hw'w'')
      by_cases hw''a_adj : G.Adj w'' a
      · -- 8-cycle: `v - b - b' - z - w - w' - w'' - a - v`
        obtain ⟨r, c, hc, hl⟩ := exists_cycle8
          hbv.symm hbb' hzb'.symm hzw hww' hw'w'' hw''a_adj hva.symm
          hb'v.symm hzv.symm hwv.ne.symm hw'v.symm hw''v.symm
          hzb.symm hwb.symm hw'b.symm hw''b.symm hab.ne.symm
          hwb'.symm hw'b'.symm hw''b'.symm hb'a
          hw'z.symm hw''z.symm hza
          hw''w.symm hwa
          hw'a
        exact hno8 r c hc hl
      · by_cases hw''b_adj : G.Adj w'' b
        · -- 8-cycle: `v - a - a' - z - w - w' - w'' - b - v`
          obtain ⟨r, c, hc, hl⟩ := exists_cycle8
            hva haa' ha'z hzw hww' hw'w'' hw''b_adj hbv
            ha'v.symm hzv.symm hwv.ne.symm hw'v.symm hw''v.symm
            hza.symm hwa.symm hw'a.symm hw''a.symm hab.ne
            hwa'.symm hw'a'.symm hw''a'.symm ha'b
            hw'z.symm hw''z.symm hzb
            hw''w.symm hwb
            hw'b
          exact hno8 r c hc hl
        · have hnw''v : ¬ G.Adj w'' v := fun h => by
            obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hwv.symm hww' hw'w'' h hw'v.symm hw''w.symm
            exact hno4 r c hc hl
          obtain ⟨q, hw''q, hqv⟩ := exists_common_nbr hdiam hw''v hnw''v
          have hqa : q ≠ a := fun h => hw''a_adj (h ▸ hw''q)
          have hqb : q ≠ b := fun h => hw''b_adj (h ▸ hw''q)
          have hqa' : q ≠ a' := fun h => hna'v (h ▸ hqv)
          have hqz : q ≠ z := fun h => hnzv (h ▸ hqv)
          have hqw' : q ≠ w' := fun h => hnw'v (h ▸ hqv)
          -- 8-cycle: `v - b - a - a' - z - w' - w'' - q - v`
          obtain ⟨r, c, hc, hl⟩ := exists_cycle8
            hbv.symm hab.symm haa' ha'z hw'z_adj.symm hw'w'' hw''q hqv
            hva.ne ha'v.symm hzv.symm hw'v.symm hw''v.symm
            ha'b.symm hzb.symm hw'b.symm hw''b.symm hqb.symm
            hza.symm hw'a.symm hw''a.symm hqa.symm
            hw'a'.symm hw''a'.symm hqa'.symm
            hw''z.symm hqz.symm
            hqw'.symm
          exact hno8 r c hc hl
    · -- Subcase A: `¬ G.Adj w' z`
      by_cases hw'a'_adj : G.Adj w' a'
      · have hnw'b' : ¬ G.Adj w' b' := fun h => by
          obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hw'a'_adj ha'z hzb' h.symm hw'z ha'b'
          exact hno4 r c hc hl
        obtain ⟨p, hw'p, hpb'⟩ := exists_common_nbr hdiam hw'b' hnw'b'
        have hpa : p ≠ a := fun h => hnw'a (h ▸ hw'p)
        have hpb : p ≠ b := fun h => hnw'b (h ▸ hw'p)
        have hpa' : p ≠ a' := fun h => hna'b' (h ▸ hpb')
        have hpz : p ≠ z := fun h => hw'z_adj (h ▸ hw'p)
        have hpw : p ≠ w := fun h => hnwb' (h ▸ hpb')
        -- 8-cycle: `w' - p - b' - b - a - a' - z - w - w'`
        obtain ⟨r, c, hc, hl⟩ := exists_cycle8
          hw'p hpb' hbb'.symm hab.symm haa' ha'z hzw hww'
          hw'b' hw'b hw'a hw'a' hw'z
          hpb hpa hpa' hpz hpw
          hb'a ha'b'.symm hzb'.ne.symm hwb'.symm
          ha'b.symm hzb.symm hwb.symm
          hza.symm hwa.symm
          hwa'.symm
        exact hno8 r c hc hl
      · obtain ⟨p, hw'p, hpa'⟩ := exists_common_nbr hdiam hw'a' hw'a'_adj
        have hpa : p ≠ a := fun h => hnw'a (h ▸ hw'p)
        have hpb : p ≠ b := fun h => hnw'b (h ▸ hw'p)
        have hpb' : p ≠ b' := fun h => hna'b' (h ▸ hpa'.symm)
        have hpz : p ≠ z := fun h => hw'z_adj (h ▸ hw'p)
        have hpw : p ≠ w := fun h => hnwa' (h ▸ hpa')
        -- 8-cycle: `w' - p - a' - a - b - b' - z - w - w'`
        obtain ⟨r, c, hc, hl⟩ := exists_cycle8
          hw'p hpa' haa'.symm hab hbb' hzb'.symm hzw hww'
          hw'a' hw'a hw'b hw'b' hw'z
          hpa hpb hpb' hpz hpw
          ha'b ha'b' ha'z.ne hwa'.symm
          hb'a.symm hza.symm hwa.symm
          hzb.symm hwb.symm
          hwb'.symm
        exact hno8 r c hc hl
  · have htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj z x := fun x y z h1 h2 h3 =>
      htri ⟨x, y, z, h1, h2, h3⟩
    exact tf_no_diam2 hne (fun x => hmin_cl x _) htf hno4 hno8 hdiam

end Diam2Proof

namespace R3H1H2Core

open SimpleGraph Finset
open scoped Classical

private theorem exists_cycle4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons, Walk.length_nil]; decide⟩
  simp only [Walk.tail_cons]
  simp [Walk.support_cons, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]

/-- Every 2-connected graph with `3 ≤ G.minDegree` is bridgeless: every edge lies on a simple cycle. -/
theorem bridgeless_of_two_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (h2c : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    {a b : V} (hab : G.Adj a b) :
    ∃ (c : G.Walk a a), c.IsCycle ∧ s(a, b) ∈ c.edges := by
  let S : Set V := {x : V | ∃ p : G.Walk a x, s(a, b) ∉ p.edges}
  have haS : a ∈ S := ⟨.nil, by simp⟩
  have hbS : b ∈ S := by
    by_contra hbnot
    have hda : 3 ≤ (G.neighborFinset a).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact le_trans hmin (G.minDegree_le_degree a)
    have hbN : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
    have hpos : 0 < ((G.neighborFinset a).erase b).card := by
      rw [Finset.card_erase_of_mem hbN]; omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos
    have hx0b : x0 ≠ b := (Finset.mem_erase.mp hx0).1
    have hax0 : G.Adj a x0 := (G.mem_neighborFinset a x0).mp (Finset.mem_erase.mp hx0).2
    have hx0S : x0 ∈ S := by
      refine ⟨.cons hax0 .nil, ?_⟩
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hx0b h2.symm
      · exact hax0.ne h1
    obtain ⟨u, huS, hua, y, hyNot, huy⟩ := h2c a S haS ⟨x0, hx0S, hax0.ne.symm⟩ ⟨b, hbnot⟩
    obtain ⟨p, hp⟩ := huS
    have hne_e : s(u, y) ≠ s(a, b) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hua h1
      · exact hyNot (h2 ▸ haS)
    apply hyNot
    refine ⟨p.concat huy, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hp h
    · exact hne_e h.symm
  obtain ⟨p, hp⟩ := hbS
  let q := p.toPath
  have hq_no : s(a, b) ∉ q.1.edges := fun h => hp (Walk.edges_toPath_subset_edges p h)
  have hq_path : q.1.IsPath := q.2
  have hq_len : 2 ≤ q.1.length := by
    have h0 : q.1.length ≠ 0 := by
      intro h0
      exact hab.ne (Walk.eq_of_length_eq_zero h0)
    have h1 : q.1.length ≠ 1 := by
      intro h1
      cases hq : q.1 with
      | nil => simp [hq] at h1
      | cons hstep rest =>
        cases rest with
        | nil =>
          apply hq_no
          rw [hq]
          simp
        | cons _ _ => simp [hq] at h1
    omega
  refine ⟨.cons hab q.1.reverse, ?_, by simp⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, ?_⟩
  · simp only [Walk.tail_cons]
    simp [hq_path.reverse]
  · simp only [Walk.length_cons, Walk.length_reverse]
    omega

/-- High-degree independent-set degree-sum bound:
for `H = {u | 4 ≤ G.degree u}`, `3 * |H| + ∑ u ∈ H, G.degree u ≤ 3 * |V|` and `7 * |H| ≤ 3 * |V|`. -/
theorem high_indep_deg_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hHind : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) :
    3 * (Finset.univ.filter (fun u : V => 4 ≤ G.degree u)).card +
      ∑ u ∈ Finset.univ.filter (fun u : V => 4 ≤ G.degree u), G.degree u ≤ 3 * Fintype.card V ∧
    7 * (Finset.univ.filter (fun u : V => 4 ≤ G.degree u)).card ≤ 3 * Fintype.card V := by
  let H : Finset V := Finset.univ.filter (fun u : V => 4 ≤ G.degree u)
  let V3 : Finset V := Finset.univ.filter (fun u : V => G.degree u = 3)
  have hpart : H.card + V3.card = Fintype.card V := by
    have hdisj : Disjoint H V3 := by
      rw [Finset.disjoint_left]
      intro u huH hu3
      simp only [H, V3, Finset.mem_filter, Finset.mem_univ, true_and] at huH hu3
      omega
    have hunion : H ∪ V3 = Finset.univ := by
      ext u
      simp only [H, V3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hmin u
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsub : ∀ u ∈ H, G.neighborFinset u ⊆ V3 := by
    intro u hu w hw
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    simp only [V3, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hHind u w huw with h1 | h2
    · omega
    · exact h2
  have hsum_eq : ∑ u ∈ H, G.degree u = ∑ w ∈ V3, (G.neighborFinset w ∩ H).card := by
    have h1 : ∑ u ∈ H, G.degree u = ∑ u ∈ H, ∑ w ∈ V3, if G.Adj u w then 1 else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← G.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext w
      simp only [Finset.mem_filter, G.mem_neighborFinset]
      exact ⟨fun h => ⟨hsub u hu ((G.mem_neighborFinset u w).mpr h), h⟩, fun h => h.2⟩
    have h2 : ∑ w ∈ V3, (G.neighborFinset w ∩ H).card =
        ∑ w ∈ V3, ∑ u ∈ H, if G.Adj u w then 1 else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨hwu, huH⟩ => ⟨huH, hwu.symm⟩, fun ⟨huH, huw⟩ => ⟨huw.symm, huH⟩⟩
    rw [h1, Finset.sum_comm, ← h2]
  have hsum_le : ∑ w ∈ V3, (G.neighborFinset w ∩ H).card ≤ 3 * V3.card := by
    have hle : ∑ w ∈ V3, (G.neighborFinset w ∩ H).card ≤ ∑ _w ∈ V3, 3 := by
      refine Finset.sum_le_sum fun w hw => ?_
      simp only [V3, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      calc (G.neighborFinset w ∩ H).card ≤ (G.neighborFinset w).card :=
            Finset.card_le_card Finset.inter_subset_left
        _ = G.degree w := G.card_neighborFinset_eq_degree w
        _ = 3 := hw
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle
  have h4H : 4 * H.card ≤ ∑ u ∈ H, G.degree u := by
    have hle : ∑ _u ∈ H, 4 ≤ ∑ u ∈ H, G.degree u := by
      refine Finset.sum_le_sum fun u hu => ?_
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hu
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle
  change 3 * H.card + ∑ u ∈ H, G.degree u ≤ 3 * Fintype.card V ∧ 7 * H.card ≤ 3 * Fintype.card V
  constructor <;> omega

/-- General `C_4`-free 2-ball lower bound: for `minDegree >= 3`, `1 + 2 * G.degree v ≤ |V|`. -/
theorem ball2_c4_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (v : V) :
    1 + 2 * G.degree v ≤ Fintype.card V := by
  let N1 := G.neighborFinset v
  let B1 := insert v N1
  have hN1_card : N1.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hv_notN1 : v ∉ N1 := by simp [N1]
  have hB1_card : B1.card = 1 + G.degree v := by
    rw [Finset.card_insert_of_notMem hv_notN1, hN1_card]; omega
  -- In a C_4-free graph, each `u ∈ N1` has at most 1 neighbor inside `N1`, hence >= 1 outside `B1`.
  have hex_out : ∀ u ∈ N1, ∃ w : V, G.Adj u w ∧ w ∉ B1 := by
    intro u hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hle1 : (G.neighborFinset u ∩ N1).card ≤ 1 := by
      by_contra hgt
      have h1 : 1 < (G.neighborFinset u ∩ N1).card := by omega
      obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp h1
      simp only [N1, Finset.mem_inter, G.mem_neighborFinset] at hx1 hx2
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hx1.2 hx1.1.symm hx2.1 hx2.2.symm hvu.ne hx12
      exact hno4 r c hc hl
    have hsub : G.neighborFinset u ∩ B1 ⊆ insert v (G.neighborFinset u ∩ N1) := by
      intro w hw
      simp only [B1, Finset.mem_inter, Finset.mem_insert] at hw ⊢
      rcases hw.2 with rfl | hwN1
      · exact Or.inl rfl
      · exact Or.inr ⟨hw.1, hwN1⟩
    have hcard_in : (G.neighborFinset u ∩ B1).card ≤ 2 := by
      calc (G.neighborFinset u ∩ B1).card
          ≤ (insert v (G.neighborFinset u ∩ N1)).card := Finset.card_le_card hsub
        _ ≤ (G.neighborFinset u ∩ N1).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 := by omega
    have hdu : 3 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hmin u
    have hlt : (G.neighborFinset u ∩ B1).card < (G.neighborFinset u).card := by omega
    obtain ⟨w, hwN, hwNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hw_notB1 : w ∉ B1 := fun h => hwNot (Finset.mem_inter.mpr ⟨hwN, h⟩)
    exact ⟨w, (G.mem_neighborFinset u w).mp hwN, hw_notB1⟩
  choose f hf_adj hf_notB1 using hex_out
  -- Map `u ∈ N1` to `f u hu` is injective by `no C_4`!
  let N2 := N1.attach.image (fun u => f u.1 u.2)
  have hN2_disj : Disjoint B1 N2 := by
    rw [Finset.disjoint_left]
    intro w hwB hwN2
    simp only [N2, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hwN2
    obtain ⟨u, hu, rfl⟩ := hwN2
    exact hf_notB1 u hu hwB
  have hN2_card : N1.card ≤ N2.card := by
    have hinj : Set.InjOn (fun u : {x // x ∈ N1} => f u.1 u.2) (N1.attach : Set {x // x ∈ N1}) := by
      intro u1 _ u2 _ heq
      apply Subtype.ext
      by_contra hne
      have hv1 : G.Adj v u1.1 := (G.mem_neighborFinset v u1.1).mp u1.2
      have hv2 : G.Adj v u2.1 := (G.mem_neighborFinset v u2.1).mp u2.2
      have hu1w : G.Adj u1.1 (f u1.1 u1.2) := hf_adj u1.1 u1.2
      have hu2w : G.Adj u2.1 (f u1.1 u1.2) := by
        dsimp only at heq; rw [heq]; exact hf_adj u2.1 u2.2
      have hvw : v ≠ f u1.1 u1.2 := fun h => hf_notB1 u1.1 u1.2 (h ▸ Finset.mem_insert_self v N1)
      obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hv1 hu1w hu2w.symm hv2.symm hvw hne
      exact hno4 r c hc hl
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
  have hle : (B1 ∪ N2).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hN2_disj] at hle
  omega

/-- Triangle-free-at-`v` `C_4`-free 2-ball bound: if `N(v)` is independent, `1 + 3 * G.degree v ≤ |V|`. -/
theorem ball2_tf_at_v {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    (v : V) (hind : ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b) :
    1 + 3 * G.degree v ≤ Fintype.card V := by
  let N1 := G.neighborFinset v
  let B1 := insert v N1
  have hN1_card : N1.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hv_notN1 : v ∉ N1 := by simp [N1]
  have hB1_card : B1.card = 1 + G.degree v := by
    rw [Finset.card_insert_of_notMem hv_notN1, hN1_card]; omega
  let S : V → Finset V := fun u => G.neighborFinset u \ B1
  have hS_ge2 : ∀ u ∈ N1, 2 ≤ (S u).card := by
    intro u hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hsub : G.neighborFinset u ∩ B1 ⊆ {v} := by
      intro w hw
      simp only [B1, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw.2 with rfl | hwN1
      · rfl
      · exact (hind u w hvu ((G.mem_neighborFinset v w).mp hwN1) ((G.mem_neighborFinset u w).mp hw.1)).elim
    have hcard_in : (G.neighborFinset u ∩ B1).card ≤ 1 := by
      calc (G.neighborFinset u ∩ B1).card ≤ ({v} : Finset V).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton v
    have hdu : 3 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hmin u
    have hsplit : (S u).card + (G.neighborFinset u ∩ B1).card = (G.neighborFinset u).card :=
      Finset.card_sdiff_add_card_inter (G.neighborFinset u) B1
    omega
  have hS_disj : Set.PairwiseDisjoint (N1 : Set V) S := by
    intro u1 hu1 u2 hu2 hne
    change Disjoint (S u1) (S u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [S, Finset.mem_sdiff, G.mem_neighborFinset] at hw1 hw2
    have hv1 : G.Adj v u1 := (G.mem_neighborFinset v u1).mp hu1
    have hv2 : G.Adj v u2 := (G.mem_neighborFinset v u2).mp hu2
    have hvw : v ≠ w := fun h => hw1.2 (h ▸ Finset.mem_insert_self v N1)
    obtain ⟨r, c, hc, hl⟩ := exists_cycle4 hv1 hw1.1 hw2.1.symm hv2.symm hvw hne
    exact hno4 r c hc hl
  let N2 := N1.biUnion S
  have hN2_disj : Disjoint B1 N2 := by
    rw [Finset.disjoint_left]
    intro w hwB hwN2
    simp only [N2, Finset.mem_biUnion, S, Finset.mem_sdiff] at hwN2
    obtain ⟨_, _, _, hwNot⟩ := hwN2
    exact hwNot hwB
  have hN2_card : 2 * N1.card ≤ N2.card := by
    rw [Finset.card_biUnion hS_disj]
    have hle : ∑ _u ∈ N1, 2 ≤ ∑ u ∈ N1, (S u).card := Finset.sum_le_sum hS_ge2
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle
  have hle : (B1 ∪ N2).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hN2_disj] at hle
  omega

/-- Every triangle under `hHind` has at least two degree-3 vertices. -/
theorem tri_at_least_two_deg3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hHind : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (G.degree a = 3 ∧ G.degree b = 3) ∨
    (G.degree b = 3 ∧ G.degree c = 3) ∨
    (G.degree c = 3 ∧ G.degree a = 3) := by
  rcases hHind a b hab with ha | hb
  · rcases hHind b c hbc with hb | hc
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inr ⟨hc, ha⟩)
  · rcases hHind c a hca with hc | ha
    · exact Or.inr (Or.inl ⟨hb, hc⟩)
    · exact Or.inl ⟨ha, hb⟩

/-- In any `C_4`-free graph, two triangles sharing an edge coincide. -/
theorem tri_edge_disjoint {V : Type*} {G : SimpleGraph V}
    (hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4)
    {a b c d : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) (hca : G.Adj c a)
    (hbd : G.Adj b d) (hda : G.Adj d a) : c = d := by
  by_contra hcd
  obtain ⟨r, cyc, hc, hl⟩ := exists_cycle4 hca.symm hbc.symm hbd hda hab.ne hcd
  exact hno4 r cyc hc hl

/-- Every cycle in a bipartite graph has even length. -/
theorem bipartite_cycle_even {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {w : V} (c : G.Walk w w) : Even c.length := by
  obtain ⟨col⟩ := hbip
  have hpar : ∀ {u v : V} (p : G.Walk u v), (col u = col v ↔ Even p.length) := by
    intro u v p
    induction p with
    | nil => simp
    | @cons x y z hxy rest ih =>
      have hxy_ne : col x ≠ col y := col.valid hxy
      have hfin : ∀ a b c : Fin 2, a ≠ b → (a = c ↔ b ≠ c) := by decide
      rw [hfin (col x) (col y) (col z) hxy_ne, Walk.length_cons, Nat.even_add_one, ← ih]
  exact (hpar c).mp rfl

end R3H1H2Core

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

namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H2_R1

open SimpleGraph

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
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    G.Connected →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ v, 4 ≤ G.degree v) →
    21 ≤ Fintype.card V →
    (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b : V, G.Adj a b → ∃ c : G.Walk a a, c.IsCycle ∧ s(a, b) ∈ c.edges) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    3 * (Finset.univ.filter fun u : V => 4 ≤ G.degree u).card +
      ∑ u ∈ Finset.univ.filter (fun u : V => 4 ≤ G.degree u), G.degree u ≤ 3 * Fintype.card V →
    (∀ v : V, 1 + 2 * G.degree v ≤ Fintype.card V) →
    (∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c a → G.Adj b d → G.Adj d a → c = d) →
    (∃ (k : ℕ) (f : Fin k → V), 5 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    G.Connected → (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) → (∃ v, 4 ≤ G.degree v) →
    24 ≤ Fintype.card V → (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ w (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∀ a b, G.Adj a b → ∃ c : G.Walk a a, c.IsCycle ∧ s(a, b) ∈ c.edges) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    3 * (Finset.univ.filter fun u : V => 4 ≤ G.degree u).card +
      ∑ u ∈ Finset.univ.filter (fun u : V => 4 ≤ G.degree u), G.degree u ≤ 3 * Fintype.card V →
    ((∀ w (c : G.Walk w w), c.IsCycle → 6 ≤ c.length) → 28 ≤ Fintype.card V) →
    ((∀ w (c : G.Walk w w), c.IsCycle → 7 ≤ c.length) →
      42 ≤ Fintype.card V ∧ (∀ r, G.degree r ≤ 4 → ∃ w, ∀ p : G.Walk r w, 4 ≤ p.length) ∧
      (G.IsBipartite → 77 ≤ Fintype.card V)) →
    ((∀ w (c : G.Walk w w), c.IsCycle → 9 ≤ c.length) → 61 ≤ Fintype.card V) →
    (∀ d r, (∀ w (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) →
      1 + G.degree r * (2 ^ d - 1) ≤ Fintype.card V) →
    (∀ d r1 r2, 1 ≤ d → G.Adj r1 r2 → (∀ w (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length) →
      2 + (G.degree r1 + G.degree r2 - 2) * (2 ^ (d - 1) - 1) ≤ Fintype.card V) →
    (∃ f : Fin 8 → V, Function.Injective f ∧
      ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
    (¬ G.IsBipartite → ∃ m, 2 ≤ m ∧
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 2 * m + 1) ∧
      (∀ w (c : G.Walk w w), c.IsCycle → Odd c.length → 2 * m + 1 ≤ c.length) ∧
      (4 ≤ m → 5 * m + 3 ≤ Fintype.card V ∧
        ((∀ w (c : G.Walk w w), c.IsCycle → c.length ≠ 6) → 8 * m + 4 ≤ Fintype.card V))) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 V G _ _ hmin h2c hHind hhi
  let : DecidableEq V := Classical.decEq V
  by_contra hno
  have hne : Nonempty V := TFC5Star.nonempty_of_min_deg_ge3 hmin
  have hminv : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
  have hminv_cl : ∀ (v : V) (i : Fintype (G.neighborSet v)),
      3 ≤ @SimpleGraph.degree V G v i := fun v _ => by convert hminv v
  have hhi_gt : ∃ v : V, 3 < G.degree v := by
    obtain ⟨v, hv⟩ := hhi; exact ⟨v, by omega⟩
  have hHind_imp : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3 :=
    fun a b hab => hHind a b hab
  have hconn : G.Connected := TFC5Star.connected_of_two_connected hmin h2c
  have hno4 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 := fun w c hc hl =>
    hno ⟨2, w, c, by omega, hc, by simpa using hl⟩
  have hno8 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8 := fun w c hc hl =>
    hno ⟨3, w, c, by omega, hc, by simpa using hl⟩
  have hno16 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 16 := fun w c hc hl =>
    hno ⟨4, w, c, by omega, hc, by simpa using hl⟩
  have hbr : ∀ a b : V, G.Adj a b → ∃ c : G.Walk a a, c.IsCycle ∧ s(a, b) ∈ c.edges :=
    fun _ _ hab => R3H1H2Core.bridgeless_of_two_connected hmin h2c hab
  have hdiam : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length := by
    by_contra hle2
    push Not at hle2
    have hdiam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2 := fun u v => by
      obtain ⟨p, hp⟩ := hle2 u v
      exact ⟨p, by omega⟩
    exact hno (Diam2Proof.diam2_has_c4_or_c8 hmin hdiam2)
  have hdegsum := (R3H1H2Core.high_indep_deg_sum hminv hHind).1
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · have h21 : 21 ≤ Fintype.card V :=
      h2.1 V G hminv hhi_gt hHind_imp (fun w c hc => ⟨hno4 w c hc, hno8 w c hc⟩)
    have hball2 : ∀ v : V, 1 + 2 * G.degree v ≤ Fintype.card V :=
      fun v => R3H1H2Core.ball2_c4_free hminv hno4 v
    have htrid : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c a → G.Adj b d → G.Adj d a → c = d :=
      fun _ _ _ _ hab hbc hca hbd hda => R3H1H2Core.tri_edge_disjoint hno4 hab hbc hca hbd hda
    have hhole : ∃ (k : ℕ) (f : Fin k → V), 5 ≤ k ∧ Function.Injective f ∧
        ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val := by
      have : Nonempty V := hne
      exact R6HoleP5.exists_hole_ge_five hminv (fun ⟨w, c, hc, hl⟩ => hno4 w c hc hl)
    obtain ⟨k, v, c, hk, hc, hlen⟩ := h3 V G hmin h2c hconn hHind hhi h21
      (fun w c hc => ⟨hno4 w c hc, hno8 w c hc, hno16 w c hc⟩) htri hbr hdiam hdegsum hball2 htrid hhole
    exact hno ⟨k, v, c, by omega, hc, hlen⟩
  · have htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a := fun a b c h1 h2 h3 =>
      htri ⟨a, b, c, h1, h2, h3⟩
    have hno3 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 := by
      intro w c hc h3l
      have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
      have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
      have h23 : G.Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
      have h30 : c.getVert 3 = c.getVert 0 := by rw [← h3l, c.getVert_length, c.getVert_zero]
      rw [h30] at h23
      exact htf _ _ _ h01 h12 h23
    have h24 : 24 ≤ Fintype.card V :=
      h2.2 V G hminv hhi_gt hHind_imp (fun w c hc => ⟨hno3 w c hc, hno4 w c hc, hno8 w c hc⟩)
    have hg6_28 : (∀ (w : V) (c : G.Walk w w), c.IsCycle → 6 ≤ c.length) → 28 ≤ Fintype.card V := by
      intro hg6
      exact h1.1 V G hminv hhi_gt hHind_imp (fun w c hc => by
        have h6 := hg6 w c hc; have hn8 := hno8 w c hc
        exact ⟨by omega, by omega, by omega, hn8⟩)
    have hmoore_odd : ∀ d r, (∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d + 1 ≤ c.length) →
        1 + G.degree r * (2 ^ d - 1) ≤ Fintype.card V := by
      intro d r hgd
      have hm := TFGirthBounds.tf_moore_odd (fun v => hminv_cl v _) hconn hgd r
      convert hm
    have hmoore_even : ∀ d r1 r2, 1 ≤ d → G.Adj r1 r2 →
        (∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * d ≤ c.length) →
        2 + (G.degree r1 + G.degree r2 - 2) * (2 ^ (d - 1) - 1) ≤ Fintype.card V := by
      intro d r1 r2 hd hr12 hgd
      have hm := TFGirthBounds.tf_moore_even (fun v => hminv_cl v _) hconn hd hgd hr12
      convert hm
    have hg7_bundle : (∀ (w : V) (c : G.Walk w w), c.IsCycle → 7 ≤ c.length) →
        42 ≤ Fintype.card V ∧
        (∀ r : V, G.degree r ≤ 4 → ∃ w : V, ∀ p : G.Walk r w, 4 ≤ p.length) ∧
        (G.IsBipartite → 77 ≤ Fintype.card V) := by
      intro hg7
      refine ⟨?_, ?_, ?_⟩
      · exact h1.2 V G hminv hhi_gt hHind_imp (fun w c hc => by
          have h7 := hg7 w c hc; have hn8 := hno8 w c hc
          exact ⟨by omega, by omega, by omega, by omega, hn8⟩)
      · intro r hr
        exact TFGirthBounds.tf_girth7_no_c8_deg3_ecc_ge_4
          (fun v => hminv_cl v _) hconn hg7 hno8 r (by convert hr)
      · intro hbip
        have hg10 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → 2 * 5 ≤ c.length := by
          intro w c hc
          have h7 := hg7 w c hc
          have hn8 := hno8 w c hc
          have hev := R3H1H2Core.bipartite_cycle_even hbip c
          rcases hev with ⟨t, ht⟩
          omega
        obtain ⟨r1, hr1⟩ := hhi
        have hpos : 0 < (G.neighborFinset r1).card := by
          rw [G.card_neighborFinset_eq_degree]; omega
        obtain ⟨r2, hr2N⟩ := Finset.card_pos.mp hpos
        have hr12 : G.Adj r1 r2 := (G.mem_neighborFinset r1 r2).mp hr2N
        have hr2 := hminv r2
        have hm := hmoore_even 5 r1 r2 (by omega) hr12 hg10
        have hpow : 2 ^ (5 - 1) - 1 = 15 := by decide
        rw [hpow] at hm
        omega
    have hg9_61 : (∀ (w : V) (c : G.Walk w w), c.IsCycle → 9 ≤ c.length) → 61 ≤ Fintype.card V := by
      intro hg9
      obtain ⟨r, hr⟩ := hhi
      have hm := hmoore_odd 4 r hg9
      have hpow : 2 ^ 4 - 1 = 15 := by decide
      rw [hpow] at hm
      omega
    have hp8 : ∃ f : Fin 8 → V, Function.Injective f ∧
        ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
      TFInducedP8.exists_induced_p8 hne (fun v => hminv_cl v _) htf hno4 hno8
    have hnb_odd : ¬ G.IsBipartite → ∃ m : ℕ, 2 ≤ m ∧
        (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 2 * m + 1) ∧
        (∀ (w : V) (c : G.Walk w w), c.IsCycle → Odd c.length → 2 * m + 1 ≤ c.length) ∧
        (4 ≤ m → 5 * m + 3 ≤ Fintype.card V ∧
          ((∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 6) → 8 * m + 4 ≤ Fintype.card V)) := by
      intro hnb
      obtain ⟨m, hm1, ⟨w0, c0, hc0, hc0len⟩, hshort⟩ :=
        TFOddCycleBounds.tf_exists_shortest_odd_cycle hconn hnb
      have hm2 : 2 ≤ m := by
        have hn3 := hno3 w0 c0 hc0
        omega
      refine ⟨m, hm2, ⟨w0, c0, hc0, hc0len⟩, hshort, fun hm4 => ?_⟩
      exact ⟨TFOddCycleBounds.tf_shortest_odd_ge_5m_plus_3 (fun v => hminv_cl v _) hno4 hno8 hm4 c0 hc0 hc0len hshort,
             fun hno6 => TFOddCycleBounds.tf_shortest_odd_g7_ge_8m_plus_4 (fun v => hminv_cl v _) hno4 hno6 hno8 hm4 c0 hc0 hc0len hshort⟩
    obtain ⟨k, v, c, hk, hc, hlen⟩ := h4 V G hmin h2c hconn hHind hhi h24 htf
      (fun w c hc => ⟨hno4 w c hc, hno8 w c hc, hno16 w c hc⟩) hbr hdiam hdegsum
      hg6_28 hg7_bundle hg9_61 hmoore_odd hmoore_even hp8 hnb_odd
    exact hno ⟨k, v, c, by omega, hc, hlen⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H2_R1
