import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reduction `R1` of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2` (`D_b >= 3` on `H2`: Shifted-Rank & UlowHall Split into `D_b = 3` vs `D_b >= 4`)

Exports `E19H1Db3ShiftedRank` and `E19UlowHall`. Across the entire `(u <= 17 \/ D_b <= (u + 5) / 3)`
regime on `H2`, closes `B_{>=3}`-gap + `C_1`, `B_{>=4}`-gap + `C_1 /\ C_2`, `D_b = 3 /\ C_1 /\ C_2`,
and `UlowHall` (`s = 0, 1`), splitting cleanly into:
- `H1`: `D_b = 3` (all `u >= 7` unconditionally, since `3 <= (u + 5)/3`, with `not(C_1 /\ C_2)`,
  `not(B_3-gap /\ C_1)`, `exists y, dy y <= 2`, and `2 <= |{y : dy y <= 3}|`),
- `H2`: `D_b >= 4` (automatically `8 <= u`, with all shifted-rank barriers in the `u <= 17 \/ D_b <= (u+5)/3` regime).
-/

section

open Finset
open scoped Classical BigOperators

namespace E19H1Db3ShiftedRank

/- ## Section 1: Core Incidence Lemmas -/

lemma deg_G_add_two_mul_deg_LU_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {x : Fin n} (hxb : x ∈ b) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    (G.filter (fun p => p.1 = x)).card + 2 * (LU.filter (fun a => x ∈ a)).card ≤ U.card := by
  intro U LU G
  let Sx := LU.filter (fun a => x ∈ a)
  let Gy := (G.filter (fun p => p.1 = x)).image Prod.snd
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_bU : ∀ y ∈ U, x ≠ y := fun y hy h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hy)
  have hpw : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
    intro a₁ h₁ a₂ h₂ hne
    change Disjoint (a₁ ∩ U) (a₂ ∩ U)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have ha1L : a₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
    have ha2L : a₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
    have hx1 : x ∈ a₁ := (Finset.mem_filter.mp h₁).2
    have hx2 : x ∈ a₂ := (Finset.mem_filter.mp h₂).2
    have hyU : y ∈ U := (Finset.mem_inter.mp hy1).2
    have hsub : ({x, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (hne_bU y hyU)] at h2
    have := hlin a₁ ha1L a₂ ha2L hne; omega
  have hdisj_G : Disjoint Gy (Sx.biUnion (fun a => a ∩ U)) := by
    rw [Finset.disjoint_left]
    intro y hyG hyU_bi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hyG
    obtain ⟨a, haSx, hyaU⟩ := Finset.mem_biUnion.mp hyU_bi
    have hpG := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hpx : p.1 = x := (Finset.mem_filter.mp hp).2
    have hp2U : p.2 ∈ U := (Finset.mem_product.mp hpG.1).2
    have hpairL : ({x, p.2} : Finset (Fin n)) ∈ L := hpx ▸ hpG.2
    have haLU := (Finset.mem_filter.mp haSx).1
    have hxa : x ∈ a := (Finset.mem_filter.mp haSx).2
    have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp haLU).1
    have ha2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    have hne : ({x, p.2} : Finset (Fin n)) ≠ a := by
      intro heq
      have h1 : (({x, p.2} : Finset (Fin n)) ∩ U).card ≤ 1 := by
        have : ({x, p.2} : Finset (Fin n)) ∩ U ⊆ {p.2} := by
          intro z hz; have hz' := Finset.mem_inter.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
          rcases hz'.1 with rfl | rfl
          · exact (Finset.disjoint_left.mp hbu_disj hxb hz'.2).elim
          · rfl
        exact (Finset.card_le_card this).trans (by simp)
      rw [heq] at h1; omega
    have hsub : ({x, p.2} : Finset (Fin n)) ⊆ ({x, p.2} : Finset (Fin n)) ∩ a := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, hxa⟩
      · exact Finset.mem_inter.mpr ⟨by simp, (Finset.mem_inter.mp hyaU).1⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (hne_bU p.2 hp2U)] at h2
    have := hlin _ hpairL a haL hne; omega
  have hGy_card : Gy.card = (G.filter (fun p => p.1 = x)).card := by
    apply Finset.card_image_of_injOn
    intro p₁ h₁ p₂ h₂ heq
    exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
  have hbi_ge : 2 * Sx.card ≤ (Sx.biUnion (fun a => a ∩ U)).card := by
    rw [Finset.card_biUnion hpw]
    calc 2 * Sx.card = ∑ _a ∈ Sx, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ Sx, (a ∩ U).card := Finset.sum_le_sum fun a ha =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hunion_sub : Gy ∪ Sx.biUnion (fun a => a ∩ U) ⊆ U := by
    refine Finset.union_subset ?_ (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
  have htot := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_G, hGy_card] at htot
  change (G.filter (fun p => p.1 = x)).card + 2 * Sx.card ≤ U.card
  omega

lemma deg_G_add_deg_LUb_eq {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hyU : y ∈ Finset.univ \ b) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    (G.filter (fun p => p.2 = y)).card +
      (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = b.card := by
  intro U LU G
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hy_nb : y ∉ b := (Finset.mem_sdiff.mp hyU).2
  let Gy := (G.filter (fun p => p.2 = y)).image Prod.fst
  let LUy := LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  have hGy_card : Gy.card = (G.filter (fun p => p.2 = y)).card := by
    apply Finset.card_image_of_injOn
    intro p₁ h₁ p₂ h₂ heq
    exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  have hbi_eq : (LUy.biUnion (fun a => a ∩ b)).card = LUy.card := by
    have hpw : (LUy : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ b) := by
      intro a₁ h₁ a₂ h₂ hne
      change Disjoint (a₁ ∩ b) (a₂ ∩ b)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxb : x ∈ b := (Finset.mem_inter.mp hx1).2
      have hxy : x ≠ y := fun h => hy_nb (h ▸ hxb)
      have ha1L : a₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
      have ha2L : a₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
      have hsub : ({x, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx2).1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hxy] at h2
      have := hlin a₁ ha1L a₂ ha2L hne; omega
    rw [Finset.card_biUnion hpw]
    calc ∑ a ∈ LUy, (a ∩ b).card = ∑ _a ∈ LUy, 1 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_filter.mp ha
          have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha'.1).1
          have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp ha'.1).1).1
          have hle1 := hlin a haL b hb hab
          have hpos := Finset.card_pos.mpr ha'.2.2
          omega
      _ = LUy.card := by simp
  have hdisj : Disjoint Gy (LUy.biUnion (fun a => a ∩ b)) := by
    rw [Finset.disjoint_left]
    intro x hxG hxLU
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxG
    obtain ⟨a, haLUy, hxab⟩ := Finset.mem_biUnion.mp hxLU
    have hpG := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hpy : p.2 = y := (Finset.mem_filter.mp hp).2
    have hpairL : ({p.1, y} : Finset (Fin n)) ∈ L := hpy ▸ hpG.2
    have hxb : p.1 ∈ b := (Finset.mem_product.mp hpG.1).1
    have hxy : p.1 ≠ y := fun h => hy_nb (h ▸ hxb)
    have haLU := (Finset.mem_filter.mp haLUy).1
    have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp haLU).1
    have ha2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    have hne : ({p.1, y} : Finset (Fin n)) ≠ a := by
      intro heq
      have h1 : (({p.1, y} : Finset (Fin n)) ∩ U).card ≤ 1 := by
        have : ({p.1, y} : Finset (Fin n)) ∩ U ⊆ {y} := by
          intro z hz; have hz' := Finset.mem_inter.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
          rcases hz'.1 with rfl | rfl
          · exact (Finset.disjoint_left.mp hbu_disj hxb hz'.2).elim
          · rfl
        exact (Finset.card_le_card this).trans (by simp)
      rw [heq] at h1; omega
    have hsub : ({p.1, y} : Finset (Fin n)) ⊆ ({p.1, y} : Finset (Fin n)) ∩ a := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, (Finset.mem_inter.mp hxab).1⟩
      · exact Finset.mem_inter.mpr ⟨by simp, (Finset.mem_filter.mp haLUy).2.1⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hxy] at h2
    have := hlin _ hpairL a haL hne; omega
  have hunion : Gy ∪ LUy.biUnion (fun a => a ∩ b) = b := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hG | hLU
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hG
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      · obtain ⟨_, _, hxab⟩ := Finset.mem_biUnion.mp hLU
        exact (Finset.mem_inter.mp hxab).2
    · intro hxb
      have hxy : x ≠ y := fun h => hy_nb (h ▸ hxb)
      obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
      have heb : e ≠ b := fun h => hy_nb (h ▸ hye)
      by_cases he2 : 2 ≤ (e ∩ U).card
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, he2⟩,
          hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩
      · have hle1 : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
        have hpart : (e ∩ b).card + (e ∩ U).card = e.card := by
          have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
            Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
          have hu : (e ∩ b) ∪ (e ∩ U) = e := by
            ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have h2le : 2 ≤ e.card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub2
        have he_eq : e = {x, y} := (Finset.eq_of_subset_of_card_le hsub2
          (by rw [Finset.card_pair hxy]; omega)).symm
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩,
            he_eq ▸ heL⟩, rfl⟩, rfl⟩)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hGy_card, hbi_eq] at hcard
  exact hcard

lemma mem_G_of_mem_B0 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x y : Fin n} (hxb : x ∈ b) (hyU : y ∈ Finset.univ \ b)
    (hdx0 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card = 0) :
    (x, y) ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) := by
  let U := Finset.univ \ b
  have hy_nb : y ∉ b := (Finset.mem_sdiff.mp hyU).2
  have hxy : x ≠ y := fun h => hy_nb (h ▸ hxb)
  obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
  have heb : e ≠ b := fun h => hy_nb (h ▸ hye)
  have heU_le1 : (e ∩ U).card ≤ 1 := by
    by_contra hge2
    have hmem : e ∈ ((L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)).filter (fun a => x ∈ a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, by omega⟩, hxe⟩
    have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
    dsimp only [U] at hpos; omega
  have hble1 : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
  have hpart : (e ∩ b).card + (e ∩ U).card = e.card := by
    have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U)
        (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hu : (e ∩ b) ∪ (e ∩ U) = e := by
      ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have h2le : 2 ≤ e.card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub2
  have he_eq : e = {x, y} := (Finset.eq_of_subset_of_card_le hsub2
    (by rw [Finset.card_pair hxy]; omega)).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, he_eq ▸ heL⟩

lemma nonadj_card_eq_dy {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hyU : y ∈ Finset.univ \ b) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    (b.filter (fun x => (x, y) ∉ G)).card =
      (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card := by
  intro U LU G
  have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
  have hdeg_eq : (b.filter (fun x => (x, y) ∈ G)).card = (G.filter (fun p => p.2 = y)).card := by
    apply Finset.card_bij (fun x _ => (x, y))
    · intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩
    · intro x₁ _ x₂ _ h; exact congrArg Prod.fst h
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hxb : p.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hp'.1).1).1
      exact ⟨p.1, Finset.mem_filter.mpr ⟨hxb, hp'.2 ▸ hp'.1⟩, Prod.ext rfl hp'.2.symm⟩
  have hdy_eq := deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
  change (G.filter (fun p => p.2 = y)).card +
    (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = b.card at hdy_eq
  omega

/- ## Section 2: Master Two-Stage Galvin + Shifted-Rank Engine (Arbitrary `D_b`) -/

set_option maxHeartbeats 800000 in
/-- Master two-stage engine (arbitrary `D_b`):
Peels `G_hi = G[B_hi, U]` first via multi-tier Galvin (requiring `deg_{G_hi}(y) <= |b| - u`
for every `y in U` and `dx x >= 1` for every `x in B_hi`), then colors `G_lo = G \ G_hi`
via any shifted-rank `phi` on `G_lo` and assembles a proper `n`-coloring of `L`. -/
theorem color_of_split_galvin_shifted_phi {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
    (B_hi : Finset (Fin n))
    (hBhi_sub : B_hi ⊆ b)
    (hBhi_dx1 : ∀ x ∈ B_hi,
      1 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => x ∈ a)).card)
    (hgap_hi : ∀ y ∈ Finset.univ \ b,
      ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
        (fun p => p.1 ∈ B_hi)).filter (fun p => p.2 = y)).card ≤ b.card - (Finset.univ \ b).card)
    (φ : Fin n × Fin n → ℕ)
    (hφ_lo : ∀ e ∈ (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
        (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
          (fun p => p.1 ∈ B_hi))),
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
        (fun a => e.1 ∈ a)).card ≤ φ e ∧ φ e < (Finset.univ \ b).card)
    (hφ_inj : ∀ e₁ ∈ (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
        (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
          (fun p => p.1 ∈ B_hi))),
      ∀ e₂ ∈ (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
        (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
          (fun p => p.1 ∈ B_hi))),
      e₁ ≠ e₂ → e₁.1 = e₂.1 → φ e₁ ≠ φ e₂)
    (hφ_cov : ∀ y ∈ Finset.univ \ b, ∀ j : ℕ, 1 ≤ j → j ≤ (Finset.univ \ b).card →
      j ≤ ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
          (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
            (fun p => p.1 ∈ B_hi))).filter (fun e => e.2 = y ∧ φ e < j)).card +
        (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card +
        (if (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0))
    (hI₀_ex : ∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ Finset.univ \ b,
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2))
    (hcU_all : ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hgalvin_mt : ∀ (H : Finset (Fin n × Fin n)) (m : ℕ)
      (List : Fin n × Fin n → Finset (Fin (n - 1))),
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ m) →
      (∀ e ∈ H, max m ((H.filter (fun e' => e'.2 = e.2)).card + 1) ≤ (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hranksum : ∀ (H : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ H, rL e + rR e < (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hright_sort : ∀ (H : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (H.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ H, rL e + rR e < B e)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let G_hi : Finset (Fin n × Fin n) := G.filter (fun p => p.1 ∈ B_hi)
  let G_lo : Finset (Fin n × Fin n) := G \ G_hi
  have hGhi_sub : G_hi ⊆ G := Finset.filter_subset _ _
  have hGlo_sub : G_lo ⊆ G := Finset.sdiff_subset
  have hbu : b.card + U.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U]; omega
  have hu2' : 2 ≤ U.card := hu2
  have hn_pos : 1 ≤ n := by omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  obtain ⟨I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hI₀_deg⟩ := hI₀_ex
  let LU' := LU \ I₀
  obtain ⟨cU, hcU⟩ := hcU_all I₀ hI₀_sub
  let forbAt : Fin n → Finset (Fin (n - 1)) := fun v =>
    (LU'.attach.filter (fun A => v ∈ A.1)).image cU
  let List0 : Fin n × Fin n → Finset (Fin (n - 1)) := fun p =>
    Finset.univ \ (forbAt p.1 ∪ forbAt p.2)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  have hforb_le : ∀ v, (forbAt v).card ≤ (LU'.filter (fun a => v ∈ a)).card := by
    intro v
    calc (forbAt v).card ≤ (LU'.attach.filter (fun A => v ∈ A.1)).card := Finset.card_image_le
      _ = (LU'.filter (fun a => v ∈ a)).card := by
          apply Finset.card_bij (fun A _ => A.1)
          · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
          · intro A₁ _ A₂ _ h; exact Subtype.ext h
          · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
  have hforb_x : ∀ x ∈ b, (forbAt x).card ≤ dx x := fun x _ =>
    (hforb_le x).trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
  have hforb_y_all : ∀ y ∈ U, (forbAt y).card ≤ U.card - 1 := by
    intro y hy
    refine (hforb_le y).trans ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans ?_)
    let Sy := LU.filter (fun a => y ∈ a)
    have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
      intro e₁ h₁ e₂ h₂ hne
      change Disjoint ((e₁ ∩ U).erase y) ((e₂ ∩ U).erase y)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h₁' := Finset.mem_filter.mp h₁
      have h₂' := Finset.mem_filter.mp h₂
      have he₁L : e₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp h₁'.1).1
      have he₂L : e₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp h₂'.1).1
      have hz1' := Finset.mem_erase.mp hz1
      have hz2' := Finset.mem_erase.mp hz2
      have hsub : ({y, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h₁'.2, h₂'.2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1'.2).1, (Finset.mem_inter.mp hz2'.2).1⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hz1'.1.symm] at h2
      have := hlin e₁ he₁L e₂ he₂L hne; omega
    have hsub : Sy.biUnion (fun e => (e ∩ U).erase y) ⊆ U.erase y := by
      intro z hz; obtain ⟨e, _, hze⟩ := Finset.mem_biUnion.mp hz
      have h' := Finset.mem_erase.mp hze
      exact Finset.mem_erase.mpr ⟨h'.1, (Finset.mem_inter.mp h'.2).2⟩
    calc Sy.card = ∑ _e ∈ Sy, 1 := by simp
      _ ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := by
          refine Finset.sum_le_sum fun e he => ?_
          have h' := Finset.mem_filter.mp he
          have h2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp h'.1).2
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨h'.2, hy⟩)]; omega
      _ = (Sy.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (U.erase y).card := Finset.card_le_card hsub
      _ = U.card - 1 := Finset.card_erase_of_mem hy
  have hforb_y_dy0 : ∀ y ∈ U, dy y = 0 → (forbAt y).card ≤ U.card - 2 := by
    intro y hyU hdy0
    have hemp : LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) = ∅ := Finset.card_eq_zero.mp hdy0
    have hsub_disj : LU'.filter (fun a => y ∈ a) ⊆ LU'.filter (fun a => Disjoint a b ∧ y ∈ a) := by
      intro a ha; have ha' := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨ha'.1, ?_, ha'.2⟩
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hmem : a ∈ LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha'.1).1, ha'.2, Finset.nonempty_iff_ne_empty.mpr hne⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    exact (hforb_le y).trans ((Finset.card_le_card hsub_disj).trans (hI₀_deg y hyU))
  have hList0_ge : ∀ p ∈ G,
      b.card - dx p.1 + (if dy p.2 = 0 then 1 else 0) ≤ (List0 p).card := by
    intro p hp
    have hxb : p.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hyU : p.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have h1 : (List0 p).card = (n - 1) - (forbAt p.1 ∪ forbAt p.2).card := by
      dsimp only [List0]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : (forbAt p.1 ∪ forbAt p.2).card ≤ (forbAt p.1).card + (forbAt p.2).card :=
      Finset.card_union_le _ _
    have hfx := hforb_x p.1 hxb
    have hdegx : (G.filter (fun q => q.1 = p.1)).card + 2 * dx p.1 ≤ U.card :=
      deg_G_add_two_mul_deg_LU_le L b hlin hxb
    by_cases hdy0 : dy p.2 = 0
    · rw [if_pos hdy0]; have hfy := hforb_y_dy0 p.2 hyU hdy0; omega
    · rw [if_neg hdy0]; have hfy := hforb_y_all p.2 hyU; omega
  -- Stage 1: Color G_hi^T via multi-tier Galvin (U on left, B_hi on right, m = |b| - u)
  let G_hiT : Finset (Fin n × Fin n) := G_hi.image Prod.swap
  have hswap_in : ∀ q : Fin n × Fin n, q ∈ G_hiT ↔ q.swap ∈ G_hi := by
    intro q; constructor
    · intro hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; simpa using hp
    · intro hq; exact Finset.mem_image.mpr ⟨q.swap, hq, by simp⟩
  have hdeg_T1 : ∀ y : Fin n, (G_hiT.filter (fun q => q.1 = y)).card = (G_hi.filter (fun p => p.2 = y)).card := by
    intro y
    apply Finset.card_bij (fun q _ => q.swap)
    · intro q hq; have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(hswap_in q).mp hq'.1, hq'.2⟩
    · intro q₁ _ q₂ _ h; exact Prod.swap_injective h
    · intro p hp; have hp' := Finset.mem_filter.mp hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨(hswap_in p.swap).mpr (by simpa using hp'.1), hp'.2⟩, by simp⟩
  have hdeg_T2 : ∀ x : Fin n, (G_hiT.filter (fun q => q.2 = x)).card = (G_hi.filter (fun p => p.1 = x)).card := by
    intro x
    apply Finset.card_bij (fun q _ => q.swap)
    · intro q hq; have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(hswap_in q).mp hq'.1, hq'.2⟩
    · intro q₁ _ q₂ _ h; exact Prod.swap_injective h
    · intro p hp; have hp' := Finset.mem_filter.mp hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨(hswap_in p.swap).mpr (by simpa using hp'.1), hp'.2⟩, by simp⟩
  obtain ⟨fHiT, hfHiT_L, hfHiT_prop⟩ := hgalvin_mt G_hiT (b.card - U.card) (fun q => List0 q.swap)
    (fun y => by
      rw [hdeg_T1 y]
      by_cases hyU : y ∈ U
      · exact hgap_hi y hyU
      · have hemp : G_hi.filter (fun p => p.2 = y) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          have hpG := hGhi_sub (Finset.mem_filter.mp hp).1
          exact hyU ((Finset.mem_filter.mp hp).2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _)
    (fun q hq => by
      have hpHi : q.swap ∈ G_hi := (hswap_in q).mp hq
      have hpG : q.swap ∈ G := hGhi_sub hpHi
      have hxBhi : q.2 ∈ B_hi := (Finset.mem_filter.mp hpHi).2
      have hxb : q.2 ∈ b := hBhi_sub hxBhi
      have hdx1 : 1 ≤ dx q.2 := hBhi_dx1 q.2 hxBhi
      have hdegx : (G.filter (fun p => p.1 = q.2)).card + 2 * dx q.2 ≤ U.card :=
        deg_G_add_two_mul_deg_LU_le L b hlin hxb
      have hle_G : (G_hi.filter (fun p => p.1 = q.2)).card ≤ (G.filter (fun p => p.1 = q.2)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hGhi_sub)
      have hList := hList0_ge q.swap hpG
      rw [hdeg_T2 q.2]
      dsimp only [Prod.swap] at hList ⊢
      omega)
  -- Stage 2: Update lists at y ∈ U and color G_lo via shifted-rank φ
  let usedHiAt : Fin n → Finset (Fin (n - 1)) := fun y =>
    (G_hiT.attach.filter (fun Q => Q.1.1 = y)).image fHiT
  let List1 : Fin n × Fin n → Finset (Fin (n - 1)) := fun p =>
    List0 p \ usedHiAt p.2
  have husedHi_card : ∀ y, (usedHiAt y).card ≤ (G_hi.filter (fun p => p.2 = y)).card := by
    intro y
    rw [← hdeg_T1 y]
    calc (usedHiAt y).card ≤ (G_hiT.attach.filter (fun Q => Q.1.1 = y)).card := Finset.card_image_le
      _ = (G_hiT.filter (fun q => q.1 = y)).card := by
          apply Finset.card_bij (fun Q _ => Q.1)
          · intro Q hQ; exact Finset.mem_filter.mpr ⟨Q.2, (Finset.mem_filter.mp hQ).2⟩
          · intro Q₁ _ Q₂ _ h; exact Subtype.ext h
          · intro q hq; exact ⟨⟨q, (Finset.mem_filter.mp hq).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
  let dHi : Fin n → ℕ := fun y => (G_hi.filter (fun p => p.2 = y)).card
  have hdegB_split : ∀ y, (G_lo.filter (fun p => p.2 = y)).card + dHi y = (G.filter (fun p => p.2 = y)).card := by
    intro y
    have hd : Disjoint (G_lo.filter (fun p => p.2 = y)) (G_hi.filter (fun p => p.2 = y)) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    dsimp only [dHi]
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext p
    simp only [G_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨hpG, _⟩, hy⟩ | ⟨hpHi, hy⟩)
      · exact ⟨hpG, hy⟩
      · exact ⟨hGhi_sub hpHi, hy⟩
    · rintro ⟨hpG, hy⟩
      by_cases h : p ∈ G_hi
      · exact Or.inr ⟨h, hy⟩
      · exact Or.inl ⟨⟨hpG, h⟩, hy⟩
  let rL : Fin n × Fin n → ℕ := fun e => φ e - dx e.1
  let Bnd : Fin n × Fin n → ℕ := fun e => (b.card - dHi e.2) - dx e.1 + (if dy e.2 = 0 then 1 else 0)
  have hBnd_le_List1 : ∀ e ∈ G_lo, Bnd e ≤ (List1 e).card := by
    intro e he
    have heG : e ∈ G := hGlo_sub he
    have hyU : e.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).2
    have hL0 := hList0_ge e heG
    have h1 := Finset.card_sdiff_add_card_inter (List0 e) (usedHiAt e.2)
    have h2 : (List0 e ∩ usedHiAt e.2).card ≤ (usedHiAt e.2).card := Finset.card_le_card Finset.inter_subset_right
    have h3 := husedHi_card e.2
    have hgap : (G_hi.filter (fun p => p.2 = e.2)).card ≤ b.card - U.card := hgap_hi e.2 hyU
    have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1
    have hdegx : (G.filter (fun p => p.1 = e.1)).card + 2 * dx e.1 ≤ U.card :=
      deg_G_add_two_mul_deg_LU_le L b hlin hxb
    dsimp only [Bnd, List1, dHi] at *
    omega
  have hrL_inj : ∀ e₁ ∈ G_lo, ∀ e₂ ∈ G_lo, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂ := by
    intro e₁ h₁ e₂ h₂ hne h1 heq
    have hlo1 : dx e₁.1 ≤ φ e₁ := (hφ_lo e₁ h₁).1
    have hlo2 : dx e₂.1 ≤ φ e₂ := (hφ_lo e₂ h₂).1
    dsimp only [rL] at heq
    have hφeq : φ e₁ = φ e₂ := by rw [h1] at hlo1 heq; omega
    exact hφ_inj e₁ h₁ e₂ h₂ hne h1 hφeq
  have hbud : ∀ y : Fin n, ∀ t : ℕ, (G_lo.filter (fun e => e.2 = y ∧ Bnd e - rL e ≤ t)).card ≤ t := by
    intro y t
    by_cases hyU : y ∈ U
    · have hdy_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card :=
        deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
      have hsp := hdegB_split y
      have hgap := hgap_hi y hyU
      by_cases htbig : (b.card - dHi y) + (if dy y = 0 then 1 else 0) ≤ t
      · have hle : (G_lo.filter (fun e => e.2 = y ∧ Bnd e - rL e ≤ t)).card ≤
            (G_lo.filter (fun e => e.2 = y)).card :=
          Finset.card_le_card fun e he => by
            have he' := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨he'.1, he'.2.1⟩
        omega
      · set j := (b.card - dHi y) + (if dy y = 0 then 1 else 0) - t with hj_def
        have hj1 : 1 ≤ j := by omega
        have hpart : (G_lo.filter (fun e => e.2 = y ∧ φ e < j)).card +
            (G_lo.filter (fun e => e.2 = y ∧ j ≤ φ e)).card = (G_lo.filter (fun e => e.2 = y)).card := by
          have hd : Disjoint (G_lo.filter (fun e => e.2 = y ∧ φ e < j))
              (G_lo.filter (fun e => e.2 = y ∧ j ≤ φ e)) :=
            Finset.disjoint_left.mpr fun e h1 h2 => by
              have a := (Finset.mem_filter.mp h1).2.2
              have b := (Finset.mem_filter.mp h2).2.2
              omega
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext e
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hlt : φ e < j
            · exact Or.inl ⟨h1, h2, hlt⟩
            · exact Or.inr ⟨h1, h2, by omega⟩
        have hsub : G_lo.filter (fun e => e.2 = y ∧ Bnd e - rL e ≤ t) ⊆
            G_lo.filter (fun e => e.2 = y ∧ j ≤ φ e) := by
          intro e he
          have he' := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨he'.1, he'.2.1, ?_⟩
          have hlo : dx e.1 ≤ φ e := (hφ_lo e he'.1).1
          have hhi : φ e < U.card := (hφ_lo e he'.1).2
          have hkey := he'.2.2
          dsimp only [Bnd, rL] at hkey
          rw [he'.2.1] at hkey
          omega
        by_cases hju : j ≤ U.card
        · have hcov_j := hφ_cov y hyU j hj1 hju
          have hle_j := Finset.card_le_card hsub
          change j ≤ (G_lo.filter (fun e => e.2 = y ∧ φ e < j)).card + dy y +
            (if dy y = 0 then 1 else 0) at hcov_j
          omega
        · have hemp : G_lo.filter (fun e => e.2 = y ∧ j ≤ φ e) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            have hhi : φ e < U.card := (hφ_lo e (Finset.mem_filter.mp he).1).2
            have hge := (Finset.mem_filter.mp he).2.2
            omega
          have hle0 := Finset.card_le_card hsub
          rw [hemp, Finset.card_empty] at hle0
          omega
    · have hemp : G_lo.filter (fun e => e.2 = y ∧ Bnd e - rL e ≤ t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have heG := hGlo_sub (Finset.mem_filter.mp he).1
        exact hyU ((Finset.mem_filter.mp he).2.1 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).2)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨rR, hrR_inj, hrR_bd⟩ := hright_sort G_lo rL Bnd hbud
  obtain ⟨fLo, hfLo_L, hfLo_prop⟩ := hranksum G_lo List1 rL rR hrL_inj hrR_inj
    (fun e he => lt_of_lt_of_le (hrR_bd e he) (hBnd_le_List1 e he))
  -- Combine fHiT and fLo into fG : G → Fin (n - 1)
  let fG : G → Fin (n - 1) := fun e =>
    if h : e.1 ∈ G_hi then fHiT ⟨e.1.swap, (hswap_in e.1.swap).mpr (by simpa using h)⟩
    else fLo ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
  have hfGL : ∀ e : G, fG e ∈ List0 e.1 := by
    intro e; dsimp only [fG]
    by_cases h : e.1 ∈ G_hi
    · rw [dif_pos h]
      simpa using hfHiT_L ⟨e.1.swap, (hswap_in e.1.swap).mpr (by simpa using h)⟩
    · rw [dif_neg h]
      exact (Finset.mem_sdiff.mp (hfLo_L ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩)).1
  have hfGprop : ∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → fG e₁ ≠ fG e₂ := by
    intro e₁ e₂ hne hshare; dsimp only [fG]
    by_cases h1 : e₁.1 ∈ G_hi <;> by_cases h2 : e₂.1 ∈ G_hi
    · rw [dif_pos h1, dif_pos h2]
      refine hfHiT_prop _ _ (fun heq => hne (Subtype.ext (Prod.swap_injective (congrArg Subtype.val heq)))) ?_
      rcases hshare with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rw [dif_pos h1, dif_neg h2]
      intro heq
      have h1x : e₁.1.1 ∈ B_hi := (Finset.mem_filter.mp h1).2
      have h2x : e₂.1.1 ∉ B_hi := fun hx => h2 (Finset.mem_filter.mpr ⟨e₂.2, hx⟩)
      have h12y : e₁.1.2 = e₂.1.2 := hshare.resolve_left (fun h => h2x (h ▸ h1x))
      have hnot := (Finset.mem_sdiff.mp (hfLo_L ⟨e₂.1, Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩⟩)).2
      rw [← heq] at hnot
      exact hnot (Finset.mem_image.mpr ⟨⟨e₁.1.swap, (hswap_in e₁.1.swap).mpr (by simpa using h1)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h12y⟩, rfl⟩)
    · rw [dif_neg h1, dif_pos h2]
      intro heq
      have h2x : e₂.1.1 ∈ B_hi := (Finset.mem_filter.mp h2).2
      have h1x : e₁.1.1 ∉ B_hi := fun hx => h1 (Finset.mem_filter.mpr ⟨e₁.2, hx⟩)
      have h12y : e₁.1.2 = e₂.1.2 := hshare.resolve_left (fun h => h1x (h.symm ▸ h2x))
      have hnot := (Finset.mem_sdiff.mp (hfLo_L ⟨e₁.1, Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩⟩)).2
      rw [heq] at hnot
      exact hnot (Finset.mem_image.mpr ⟨⟨e₂.1.swap, (hswap_in e₂.1.swap).mpr (by simpa using h2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h12y.symm⟩, rfl⟩)
    · rw [dif_neg h1, dif_neg h2]
      exact hfLo_prop ⟨e₁.1, Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩⟩
        ⟨e₂.1, Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩⟩
        (fun h => hne (Subtype.ext (congrArg (fun x : G_lo => x.1) h))) hshare
  -- Assemble full coloring col : L → Fin n
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ p ∈ G, a = ({p.1, p.2} : Finset (Fin n)) := by
    intro a ha hab haLU
    have hUle1 : (a ∩ U).card ≤ 1 := by
      by_contra hge2
      exact haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, by omega⟩)
    have hble1 : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hsum : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (a ∩ b).card = 1)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : (a ∩ U).card = 1)
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hxa : x ∈ a := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    have hya : y ∈ a := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).1
    have heq : a = ({x, y} : Finset (Fin n)) := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair (hne_bU x hxb y hyU)]; omega)).symm
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, heq ▸ ha⟩, heq⟩
  let topColor : Fin n := ⟨n - 1, by omega⟩
  let liftC : Fin (n - 1) → Fin n := fun c => ⟨c.val, by omega⟩
  have hlift_ne_top : ∀ c : Fin (n - 1), liftC c ≠ topColor := fun c h => by
    have hval := congrArg Fin.val h; have := c.isLt; dsimp only [liftC, topColor] at hval; omega
  have hlift_inj : Function.Injective liftC := fun _ _ h =>
    Fin.ext (congrArg (fun x : Fin n => x.val) h)
  let col : L → Fin n := fun A =>
    if h1 : A.1 = b ∨ A.1 ∈ I₀ then topColor
    else if h2 : A.1 ∈ LU' then liftC (cU ⟨A.1, h2⟩)
    else
      have hGex : ∃ p ∈ G, A.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass A.1 A.2 (fun h => h1 (Or.inl h)) (fun hLU => h2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => h1 (Or.inr hI)⟩))
      liftC (fG ⟨hGex.choose, hGex.choose_spec.1⟩)
  refine ⟨col, fun A B hne hmeet => ?_⟩
  by_cases hA1 : A.1 = b ∨ A.1 ∈ I₀ <;> by_cases hB1 : B.1 = b ∨ B.1 ∈ I₀
  · exfalso
    have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    obtain ⟨z, hz⟩ := hmeet
    have hzA := (Finset.mem_inter.mp hz).1
    have hzB := (Finset.mem_inter.mp hz).2
    rcases hA1 with hAb | hAI <;> rcases hB1 with hBb | hBI
    · exact hAB (hAb.trans hBb.symm)
    · exact Finset.disjoint_left.mp (hI₀_disj_b B.1 hBI) hzB (hAb ▸ hzA)
    · exact Finset.disjoint_left.mp (hI₀_disj_b A.1 hAI) hzA (hBb ▸ hzB)
    · exact Finset.disjoint_left.mp (hI₀_pw A.1 hAI B.1 hBI hAB) hzA hzB
  · dsimp only [col]; rw [dif_pos hA1, dif_neg hB1]
    split_ifs <;> exact (hlift_ne_top _).symm
  · dsimp only [col]; rw [dif_neg hA1, dif_pos hB1]
    split_ifs <;> exact hlift_ne_top _
  · dsimp only [col]; rw [dif_neg hA1, dif_neg hB1]
    by_cases hA2 : A.1 ∈ LU' <;> by_cases hB2 : B.1 ∈ LU'
    · rw [dif_pos hA2, dif_pos hB2]
      intro heq
      exact hcU ⟨A.1, hA2⟩ ⟨B.1, hB2⟩ (fun h => hne (Subtype.ext (congrArg (fun x : LU' => x.1) h))) hmeet (hlift_inj heq)
    · rw [dif_pos hA2, dif_neg hB2]
      intro heq
      have hGex : ∃ p ∈ G, B.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass B.1 B.2 (fun h => hB1 (Or.inl h)) (fun hLU => hB2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hB1 (Or.inr hI)⟩))
      set p := hGex.choose
      have hpG : p ∈ G := hGex.choose_spec.1
      have hpEq : B.1 = {p.1, p.2} := hGex.choose_spec.2
      have hfmem : fG ⟨p, hpG⟩ ∈ List0 p := hfGL ⟨p, hpG⟩
      have hcEq : cU ⟨A.1, hA2⟩ = fG ⟨p, hpG⟩ := hlift_inj heq
      obtain ⟨z, hz⟩ := hmeet
      have hzA := (Finset.mem_inter.mp hz).1
      have hzB := hpEq ▸ (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
      have hnot := (Finset.mem_sdiff.mp hfmem).2
      rw [← hcEq] at hnot
      apply hnot
      rcases hzB with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨A.1, hA2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hzA⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨A.1, hA2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hzA⟩, rfl⟩)
    · rw [dif_neg hA2, dif_pos hB2]
      intro heq
      have hGex : ∃ p ∈ G, A.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass A.1 A.2 (fun h => hA1 (Or.inl h)) (fun hLU => hA2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hA1 (Or.inr hI)⟩))
      set p := hGex.choose
      have hpG : p ∈ G := hGex.choose_spec.1
      have hpEq : A.1 = {p.1, p.2} := hGex.choose_spec.2
      have hfmem : fG ⟨p, hpG⟩ ∈ List0 p := hfGL ⟨p, hpG⟩
      have hcEq : fG ⟨p, hpG⟩ = cU ⟨B.1, hB2⟩ := hlift_inj heq
      obtain ⟨z, hz⟩ := hmeet
      have hzA := hpEq ▸ (Finset.mem_inter.mp hz).1
      have hzB := (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
      have hnot := (Finset.mem_sdiff.mp hfmem).2
      rw [hcEq] at hnot
      apply hnot
      rcases hzA with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨B.1, hB2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hzB⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨B.1, hB2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hzB⟩, rfl⟩)
    · rw [dif_neg hA2, dif_neg hB2]
      intro heq
      have hGexA : ∃ p ∈ G, A.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass A.1 A.2 (fun h => hA1 (Or.inl h)) (fun hLU => hA2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hA1 (Or.inr hI)⟩))
      have hGexB : ∃ p ∈ G, B.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass B.1 B.2 (fun h => hB1 (Or.inl h)) (fun hLU => hB2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hB1 (Or.inr hI)⟩))
      set pA := hGexA.choose
      set pB := hGexB.choose
      have hpAG : pA ∈ G := hGexA.choose_spec.1
      have hpAEq : A.1 = {pA.1, pA.2} := hGexA.choose_spec.2
      have hpBG : pB ∈ G := hGexB.choose_spec.1
      have hpBEq : B.1 = {pB.1, pB.2} := hGexB.choose_spec.2
      have hpne : (⟨pA, hpAG⟩ : G) ≠ ⟨pB, hpBG⟩ := fun h => by
        have hpeq : pA = pB := congrArg Subtype.val h
        exact hne (Subtype.ext (hpAEq.trans (hpeq ▸ hpBEq.symm)))
      have hshare : pA.1 = pB.1 ∨ pA.2 = pB.2 := by
        obtain ⟨z, hz⟩ := hmeet
        have hzA := hpAEq ▸ (Finset.mem_inter.mp hz).1
        have hzB := hpBEq ▸ (Finset.mem_inter.mp hz).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB
        have hpAb := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).1
        have hpAU := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).2
        have hpBb := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).1
        have hpBU := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).2
        rcases hzA with rfl | rfl <;> rcases hzB with h | h
        · exact Or.inl h
        · exact (Finset.disjoint_left.mp hbu_disj hpAb (h ▸ hpBU)).elim
        · exact (Finset.disjoint_left.mp hbu_disj (h ▸ hpBb) hpAU).elim
        · exact Or.inr h
      exact hfGprop ⟨pA, hpAG⟩ ⟨pB, hpBG⟩ hpne hshare (hlift_inj heq)

/- ## Section 3: Padding & Equitable-Tail Helpers -/

/-- Extends an initial ranked edge set `E_in subseteq G_lo` on `B_0` so that every `x in B_0`
receives all `k` ranks `0, ..., k - 1` on distinct edges `(x, y) in G_lo`. -/
lemma pad_B0_ranks {n : ℕ} (U B₀ : Finset (Fin n)) (G_lo : Finset (Fin n × Fin n))
    (k : ℕ) (hku : k ≤ U.card)
    (hB0_comp : ∀ x ∈ B₀, ∀ y ∈ U, (x, y) ∈ G_lo)
    (hGlo_snd : ∀ e ∈ G_lo, e.2 ∈ U)
    (E_in : Finset (Fin n × Fin n)) (r_in : Fin n × Fin n → ℕ)
    (hE_sub : E_in ⊆ G_lo)
    (hE_rank_B0 : ∀ e ∈ E_in, e.1 ∈ B₀ → r_in e < k)
    (hE_inj : ∀ e₁ ∈ E_in, ∀ e₂ ∈ E_in, e₁ ≠ e₂ → e₁.1 = e₂.1 → r_in e₁ ≠ r_in e₂) :
    ∃ (E_out : Finset (Fin n × Fin n)) (r_out : Fin n × Fin n → ℕ),
      E_in ⊆ E_out ∧ E_out ⊆ G_lo ∧
      (∀ e ∈ E_in, r_out e = r_in e) ∧
      (∀ e ∈ E_out \ E_in, e.1 ∈ B₀ ∧ r_out e < k) ∧
      (∀ e₁ ∈ E_out, ∀ e₂ ∈ E_out, e₁ ≠ e₂ → e₁.1 = e₂.1 → r_out e₁ ≠ r_out e₂) ∧
      (∀ x ∈ B₀, (E_out.filter (fun e => e.1 = x)).card = k) := by
  let usedY : Fin n → Finset (Fin n) := fun x => (E_in.filter (fun e => e.1 = x)).image Prod.snd
  let usedR : Fin n → Finset ℕ := fun x => (E_in.filter (fun e => e.1 = x)).image r_in
  let remY : Fin n → Finset (Fin n) := fun x => U \ usedY x
  let remR : Fin n → Finset ℕ := fun x => Finset.range k \ usedR x
  have husedY_card : ∀ x, (usedY x).card = (E_in.filter (fun e => e.1 = x)).card := fun x => by
    apply Finset.card_image_of_injOn
    intro e₁ h₁ e₂ h₂ heq
    exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
  have husedR_card : ∀ x, (usedR x).card = (E_in.filter (fun e => e.1 = x)).card := fun x => by
    apply Finset.card_image_of_injOn
    intro e₁ h₁ e₂ h₂ heq
    by_contra hne
    exact hE_inj e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne
      ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
  have husedY_sub : ∀ x, usedY x ⊆ U := fun x y hy => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    exact hGlo_snd e (hE_sub (Finset.mem_filter.mp he).1)
  have husedR_sub : ∀ x ∈ B₀, usedR x ⊆ Finset.range k := fun x hxB0 r hr => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (hE_rank_B0 e (Finset.mem_filter.mp he).1 ((Finset.mem_filter.mp he).2.symm ▸ hxB0))
  have hrem_le : ∀ x ∈ B₀, (remR x).card ≤ (remY x).card := fun x hxB0 => by
    have hR : (remR x).card = k - (usedR x).card := by
      dsimp only [remR]; rw [Finset.card_sdiff_of_subset (husedR_sub x hxB0), Finset.card_range]
    have hY : (remY x).card = U.card - (usedY x).card := by
      dsimp only [remY]; rw [Finset.card_sdiff_of_subset (husedY_sub x)]
    have hc1 := husedY_card x
    have hc2 := husedR_card x
    omega
  let eR : ∀ x, remR x ≃ Fin (remR x).card := fun x => (remR x).equivFin
  let eY : ∀ x, remY x ≃ Fin (remY x).card := fun x => (remY x).equivFin
  let mapY : ∀ x (hx : x ∈ B₀), remR x → Fin n := fun x hx r =>
    ((eY x).symm (Fin.castLE (hrem_le x hx) (eR x r))).1
  have hmapY_mem : ∀ x (hx : x ∈ B₀) (r : remR x), mapY x hx r ∈ remY x := fun x hx r =>
    ((eY x).symm (Fin.castLE (hrem_le x hx) (eR x r))).2
  have hmapY_inj : ∀ x (hx : x ∈ B₀), Function.Injective (mapY x hx) := by
    intro x hx r₁ r₂ heq
    have hsub : (eY x).symm (Fin.castLE (hrem_le x hx) (eR x r₁)) =
        (eY x).symm (Fin.castLE (hrem_le x hx) (eR x r₂)) := Subtype.ext heq
    have hcast : Fin.castLE (hrem_le x hx) (eR x r₁) = Fin.castLE (hrem_le x hx) (eR x r₂) :=
      (eY x).symm.injective hsub
    have hfin : eR x r₁ = eR x r₂ := Fin.ext (congrArg (fun z : Fin (remY x).card => z.val) hcast)
    exact (eR x).injective hfin
  let E_pad : Finset (Fin n × Fin n) :=
    B₀.attach.biUnion (fun x => (remR x.1).attach.image (fun r => (x.1, mapY x.1 x.2 r)))
  have hEpad_disj : Disjoint E_in E_pad := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨x, _, he'⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨r, _, hEq⟩ := Finset.mem_image.mp he'
    have hmemY : mapY x.1 x.2 r ∈ remY x.1 := hmapY_mem x.1 x.2 r
    have hnot : mapY x.1 x.2 r ∉ usedY x.1 := (Finset.mem_sdiff.mp hmemY).2
    apply hnot
    refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨h1, (congrArg Prod.fst hEq).symm⟩,
      (congrArg Prod.snd hEq).symm⟩
  have hEpad_sub : E_pad ⊆ G_lo := fun e he => by
    obtain ⟨x, _, he'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he'
    exact hB0_comp x.1 x.2 _ (Finset.mem_sdiff.mp (hmapY_mem x.1 x.2 r)).1
  have hEpad_uniq : ∀ e ∈ E_pad, ∃ (hx : e.1 ∈ B₀) (r : remR e.1), mapY e.1 hx r = e.2 := by
    intro e he
    obtain ⟨x, _, he'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨r, _, hEq⟩ := Finset.mem_image.mp he'
    rcases e with ⟨ex, ey⟩
    have hxEq : x.1 = ex := congrArg Prod.fst hEq
    have hyEq : mapY x.1 x.2 r = ey := congrArg Prod.snd hEq
    subst hxEq
    exact ⟨x.2, r, hyEq⟩
  let E_out : Finset (Fin n × Fin n) := E_in ∪ E_pad
  let r_out : Fin n × Fin n → ℕ := fun e =>
    if e ∈ E_in then r_in e
    else if h : e ∈ E_pad then (hEpad_uniq e h).choose_spec.choose.1
    else 0
  have hrout_pad : ∀ e (he : e ∈ E_pad),
      e.1 ∈ B₀ ∧ r_out e ∈ remR e.1 ∧
      ∀ (hx : e.1 ∈ B₀) (r : remR e.1), mapY e.1 hx r = e.2 → r_out e = r.1 := by
    intro e he
    have hnotIn : e ∉ E_in := fun h => Finset.disjoint_left.mp hEpad_disj h he
    have hxB0 : e.1 ∈ B₀ := (hEpad_uniq e he).choose
    set r0 := (hEpad_uniq e he).choose_spec.choose
    have hr0_eq : mapY e.1 hxB0 r0 = e.2 := (hEpad_uniq e he).choose_spec.choose_spec
    have hrout_eq : r_out e = r0.1 := by dsimp only [r_out]; rw [if_neg hnotIn, dif_pos he]
    refine ⟨hxB0, hrout_eq ▸ r0.2, fun hx r hreq => ?_⟩
    rw [hrout_eq]
    have : r0 = r := hmapY_inj e.1 hxB0 (hr0_eq.trans hreq.symm)
    exact congrArg Subtype.val this
  refine ⟨E_out, r_out, Finset.subset_union_left, Finset.union_subset hE_sub hEpad_sub, ?_, ?_, ?_, ?_⟩
  · intro e he; dsimp only [r_out]; rw [if_pos he]
  · intro e he
    have hePad : e ∈ E_pad := (Finset.mem_union.mp (Finset.mem_sdiff.mp he).1).resolve_left (Finset.mem_sdiff.mp he).2
    have h := hrout_pad e hePad
    exact ⟨h.1, Finset.mem_range.mp (Finset.mem_sdiff.mp h.2.1).1⟩
  · intro e₁ h₁ e₂ h₂ hne h1eq
    by_cases hi1 : e₁ ∈ E_in <;> by_cases hi2 : e₂ ∈ E_in
    · dsimp only [r_out]; rw [if_pos hi1, if_pos hi2]
      exact hE_inj e₁ hi1 e₂ hi2 hne h1eq
    · have hp2 : e₂ ∈ E_pad := (Finset.mem_union.mp h₂).resolve_left hi2
      have h2' := (hrout_pad e₂ hp2).2.1
      have h1' : r_in e₁ ∈ usedR e₁.1 := Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr ⟨hi1, rfl⟩, rfl⟩
      intro heq
      have hr1 : r_out e₁ = r_in e₁ := by dsimp only [r_out]; rw [if_pos hi1]
      rw [hr1] at heq
      have hnot := (Finset.mem_sdiff.mp h2').2
      rw [← h1eq, ← heq] at hnot
      exact hnot h1'
    · have hp1 : e₁ ∈ E_pad := (Finset.mem_union.mp h₁).resolve_left hi1
      have h1' := (hrout_pad e₁ hp1).2.1
      have h2' : r_in e₂ ∈ usedR e₂.1 := Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨hi2, rfl⟩, rfl⟩
      intro heq
      have hr2 : r_out e₂ = r_in e₂ := by dsimp only [r_out]; rw [if_pos hi2]
      rw [hr2] at heq
      have hnot := (Finset.mem_sdiff.mp h1').2
      rw [h1eq, heq] at hnot
      exact hnot h2'
    · have hp1 : e₁ ∈ E_pad := (Finset.mem_union.mp h₁).resolve_left hi1
      have hp2 : e₂ ∈ E_pad := (Finset.mem_union.mp h₂).resolve_left hi2
      have hx1 : e₁.1 ∈ B₀ := (hrout_pad e₁ hp1).1
      rcases e₁ with ⟨x1, y1⟩; rcases e₂ with ⟨x2, y2⟩
      dsimp only at h1eq; subst h1eq
      obtain ⟨_, r1, hr1⟩ := hEpad_uniq (x1, y1) hp1
      obtain ⟨_, r2, hr2⟩ := hEpad_uniq (x1, y2) hp2
      have hro1 := (hrout_pad (x1, y1) hp1).2.2 hx1 r1 hr1
      have hro2 := (hrout_pad (x1, y2) hp2).2.2 hx1 r2 hr2
      intro heq
      have hrEq : r1 = r2 := Subtype.ext (hro1.symm.trans (heq.trans hro2))
      have hyEq : y1 = y2 := hr1.symm.trans ((congrArg (mapY x1 hx1) hrEq).trans hr2)
      exact hne (Prod.ext rfl hyEq)
  · intro x hxB0
    have hd : Disjoint (E_in.filter (fun e => e.1 = x)) (E_pad.filter (fun e => e.1 = x)) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        Finset.disjoint_left.mp hEpad_disj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hun : E_out.filter (fun e => e.1 = x) =
        E_in.filter (fun e => e.1 = x) ∪ E_pad.filter (fun e => e.1 = x) := by
      ext e; simp only [E_out, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hun, Finset.card_union_of_disjoint hd]
    have hpad_card : (E_pad.filter (fun e => e.1 = x)).card = (remR x).card := by
      have heq_set : E_pad.filter (fun e => e.1 = x) =
          (remR x).attach.image (fun r => (x, mapY x hxB0 r)) := by
        ext ⟨ex, ey⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨hmem, rfl⟩
          obtain ⟨_, r, hr⟩ := hEpad_uniq (ex, ey) hmem
          exact ⟨r, Prod.ext rfl hr⟩
        · rintro ⟨r, hEq⟩
          refine ⟨Finset.mem_biUnion.mpr ⟨⟨x, hxB0⟩, Finset.mem_attach _ _,
            Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, hEq⟩⟩, (congrArg Prod.fst hEq).symm⟩
      rw [heq_set, Finset.card_image_of_injOn]
      · exact Finset.card_attach
      · intro r₁ _ r₂ _ h; exact hmapY_inj x hxB0 (congrArg Prod.snd h)
    rw [hpad_card, ← husedR_card x]
    have hR : (remR x).card = k - (usedR x).card := by
      dsimp only [remR]; rw [Finset.card_sdiff_of_subset (husedR_sub x hxB0), Finset.card_range]
    have hle : (usedR x).card ≤ k := by
      calc (usedR x).card ≤ (Finset.range k).card := Finset.card_le_card (husedR_sub x hxB0)
        _ = k := Finset.card_range k
    omega

/-- Pads any vertex `x in B_1` that has `0` edges in `E_in` and full degree `d_max + 1` in `G_lo`
with one arbitrary edge from `G_lo` assigned rank `r_pad`. -/
lemma pad_B1_highdeg {n : ℕ} (B₁ : Finset (Fin n)) (G_lo : Finset (Fin n × Fin n))
    (d_max r_pad : ℕ)
    (hB1_deg : ∀ x ∈ B₁, (G_lo.filter (fun e => e.1 = x)).card ≤ d_max + 1)
    (E_in : Finset (Fin n × Fin n)) (r_in : Fin n × Fin n → ℕ)
    (hE_sub : E_in ⊆ G_lo)
    (hE_inj : ∀ e₁ ∈ E_in, ∀ e₂ ∈ E_in, e₁ ≠ e₂ → e₁.1 = e₂.1 → r_in e₁ ≠ r_in e₂) :
    ∃ (E_out : Finset (Fin n × Fin n)) (r_out : Fin n × Fin n → ℕ),
      E_in ⊆ E_out ∧ E_out ⊆ G_lo ∧
      (∀ e ∈ E_in, r_out e = r_in e) ∧
      (∀ e ∈ E_out \ E_in, e.1 ∈ B₁ ∧ r_out e = r_pad) ∧
      (∀ e₁ ∈ E_out, ∀ e₂ ∈ E_out, e₁ ≠ e₂ → e₁.1 = e₂.1 → r_out e₁ ≠ r_out e₂) ∧
      (∀ x ∈ B₁, ((G_lo \ E_out).filter (fun e => e.1 = x)).card ≤ d_max) := by
  let B₁_need := B₁.filter (fun x => (E_in.filter (fun e => e.1 = x)).card = 0 ∧
    (G_lo.filter (fun e => e.1 = x)).card = d_max + 1)
  have hex_edge : ∀ x ∈ B₁_need, (G_lo.filter (fun e => e.1 = x)).Nonempty := fun x hx => by
    have hcard := (Finset.mem_filter.mp hx).2.2
    exact Finset.card_pos.mp (by omega)
  let pickE : ∀ x ∈ B₁_need, Fin n × Fin n := fun x hx => (hex_edge x hx).choose
  have hpick_mem : ∀ x (hx : x ∈ B₁_need), pickE x hx ∈ G_lo ∧ (pickE x hx).1 = x := fun x hx =>
    Finset.mem_filter.mp (hex_edge x hx).choose_spec
  let E_pad : Finset (Fin n × Fin n) := B₁_need.attach.image (fun x => pickE x.1 x.2)
  have hEpad_sub : E_pad ⊆ G_lo := fun e he => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he; exact (hpick_mem x.1 x.2).1
  have hEpad_disj : Disjoint E_in E_pad := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2
    have h0 := (Finset.mem_filter.mp x.2).2.1
    have hpos : 0 < (E_in.filter (fun e => e.1 = x.1)).card :=
      Finset.card_pos.mpr ⟨pickE x.1 x.2, Finset.mem_filter.mpr ⟨h1, (hpick_mem x.1 x.2).2⟩⟩
    omega
  let E_out := E_in ∪ E_pad
  let r_out : Fin n × Fin n → ℕ := fun e => if e ∈ E_in then r_in e else r_pad
  refine ⟨E_out, r_out, Finset.subset_union_left, Finset.union_subset hE_sub hEpad_sub, ?_, ?_, ?_, ?_⟩
  · intro e he; dsimp only [r_out]; rw [if_pos he]
  · intro e he
    have hePad : e ∈ E_pad := (Finset.mem_union.mp (Finset.mem_sdiff.mp he).1).resolve_left (Finset.mem_sdiff.mp he).2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hePad
    refine ⟨(hpick_mem x.1 x.2).2.symm ▸ (Finset.mem_filter.mp x.2).1, ?_⟩
    dsimp only [r_out]; rw [if_neg (Finset.mem_sdiff.mp he).2]
  · intro e₁ h₁ e₂ h₂ hne h1eq
    by_cases hi1 : e₁ ∈ E_in <;> by_cases hi2 : e₂ ∈ E_in
    · dsimp only [r_out]; rw [if_pos hi1, if_pos hi2]; exact hE_inj e₁ hi1 e₂ hi2 hne h1eq
    · exfalso
      have hp2 : e₂ ∈ E_pad := (Finset.mem_union.mp h₂).resolve_left hi2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp2
      have h0 := (Finset.mem_filter.mp x.2).2.1
      have hpos : 0 < (E_in.filter (fun e => e.1 = x.1)).card :=
        Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨hi1, h1eq.trans (hpick_mem x.1 x.2).2⟩⟩
      omega
    · exfalso
      have hp1 : e₁ ∈ E_pad := (Finset.mem_union.mp h₁).resolve_left hi1
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp1
      have h0 := (Finset.mem_filter.mp x.2).2.1
      have hpos : 0 < (E_in.filter (fun e => e.1 = x.1)).card :=
        Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨hi2, h1eq.symm.trans (hpick_mem x.1 x.2).2⟩⟩
      omega
    · exfalso
      have hp1 : e₁ ∈ E_pad := (Finset.mem_union.mp h₁).resolve_left hi1
      have hp2 : e₂ ∈ E_pad := (Finset.mem_union.mp h₂).resolve_left hi2
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hp2
      have hxEq : x₁ = x₂ := Subtype.ext ((hpick_mem x₁.1 x₁.2).2.symm.trans (h1eq.trans (hpick_mem x₂.1 x₂.2).2))
      exact hne (by rw [hxEq])
  · intro x hxB1
    have hsplit : ((G_lo \ E_out).filter (fun e => e.1 = x)).card + (E_out.filter (fun e => e.1 = x)).card =
        (G_lo.filter (fun e => e.1 = x)).card := by
      have hd : Disjoint ((G_lo \ E_out).filter (fun e => e.1 = x)) (E_out.filter (fun e => e.1 = x)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨heG, _⟩, hex⟩ | ⟨heE, hex⟩)
        · exact ⟨heG, hex⟩
        · exact ⟨Finset.union_subset hE_sub hEpad_sub heE, hex⟩
      · rintro ⟨heG, hex⟩
        by_cases h : e ∈ E_out
        · exact Or.inr ⟨h, hex⟩
        · exact Or.inl ⟨⟨heG, h⟩, hex⟩
    have hdeg := hB1_deg x hxB1
    by_cases hpos : 1 ≤ (E_out.filter (fun e => e.1 = x)).card
    · omega
    · by_cases hfull : (G_lo.filter (fun e => e.1 = x)).card = d_max + 1
      · exfalso
        have h0in : (E_in.filter (fun e => e.1 = x)).card = 0 := by
          have hle : (E_in.filter (fun e => e.1 = x)).card ≤ (E_out.filter (fun e => e.1 = x)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
          omega
        have hxNeed : x ∈ B₁_need := Finset.mem_filter.mpr ⟨hxB1, h0in, hfull⟩
        have hmemOut : pickE x hxNeed ∈ E_out.filter (fun e => e.1 = x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨x, hxNeed⟩, Finset.mem_attach _ _, rfl⟩), (hpick_mem x hxNeed).2⟩
        have := Finset.card_pos.mpr ⟨pickE x hxNeed, hmemOut⟩
        omega
      · omega

set_option maxHeartbeats 600000 in
/-- Unified equitable-tail wrapper: given `s < u`, `B_hi ⊆ b` (`dx x >= 1` on `B_hi`, `dx x <= s` on `b \ B_hi`),
and an initial peeled set `E_init ⊆ G_lo` with ranks `< s` achieving left-degree `<= u - s` on `G_lo \ E_init`
and early prefix coverage `j <= s`, extends to a proper `n`-coloring of `L`. -/
theorem color_of_split_init_peel {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (s : ℕ) (hs_lt : s + 1 ≤ (Finset.univ \ b).card) (hs_ge1 : 1 ≤ s)
    (B_hi : Finset (Fin n))
    (hBhi_sub : B_hi ⊆ b)
    (hBhi_dx1 : ∀ x ∈ B_hi,
      1 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => x ∈ a)).card)
    (hBlo_dxs : ∀ x ∈ b \ B_hi,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => x ∈ a)).card ≤ s)
    (hgap_hi : ∀ y ∈ Finset.univ \ b,
      ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
        (fun p => p.1 ∈ B_hi)).filter (fun p => p.2 = y)).card ≤ b.card - (Finset.univ \ b).card)
    (E_init : Finset (Fin n × Fin n)) (r_init : Fin n × Fin n → ℕ)
    (hE_sub : E_init ⊆ ((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
      (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
        (fun p => p.1 ∈ B_hi)))
    (hE_lo : ∀ e ∈ E_init,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
        (fun a => e.1 ∈ a)).card ≤ r_init e ∧ r_init e < s)
    (hE_inj : ∀ e₁ ∈ E_init, ∀ e₂ ∈ E_init, e₁ ≠ e₂ → e₁.1 = e₂.1 → r_init e₁ ≠ r_init e₂)
    (hE_tail_deg : ∀ x : Fin n,
      (((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
        (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
          (fun p => p.1 ∈ B_hi))) \ E_init).filter (fun e => e.1 = x)).card ≤
        (Finset.univ \ b).card - s)
    (hE_cov : ∀ y ∈ Finset.univ \ b, ∀ j : ℕ, 1 ≤ j → j ≤ s →
      j ≤ (E_init.filter (fun e => e.2 = y ∧ r_init e < j)).card +
        (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card +
        (if (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0))
    (hI₀_ex : ∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ Finset.univ \ b,
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2))
    (hcU_all : ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hveq : ∀ (E : Finset (Fin n × Fin n)) (D : ℕ),
      1 ≤ D →
      (∀ a : Fin n, (E.filter (fun e => e.1 = a)).card ≤ D) →
      ∃ c : E → Fin D,
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
        (∀ y : Fin n, ∀ γ : Fin D,
          (E.filter (fun e => e.2 = y)).card / D ≤
            (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ∧
          (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ≤
            (E.filter (fun e => e.2 = y)).card / D + 1))
    (hgalvin_mt : ∀ (H : Finset (Fin n × Fin n)) (m : ℕ)
      (List : Fin n × Fin n → Finset (Fin (n - 1))),
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ m) →
      (∀ e ∈ H, max m ((H.filter (fun e' => e'.2 = e.2)).card + 1) ≤ (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hranksum : ∀ (H : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ H, rL e + rR e < (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hright_sort : ∀ (H : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (H.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ H, rL e + rR e < B e)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let G_hi : Finset (Fin n × Fin n) := G.filter (fun p => p.1 ∈ B_hi)
  let G_lo : Finset (Fin n × Fin n) := G \ G_hi
  let G' : Finset (Fin n × Fin n) := G_lo \ E_init
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [u, U]; omega
  have hs_lt' : s + 1 ≤ u := hs_lt
  obtain ⟨c', hc'_inj, hc'_eq⟩ := hveq G' (u - s) (by omega) hE_tail_deg
  let φ : Fin n × Fin n → ℕ := fun e =>
    if e ∈ E_init then r_init e
    else if hG' : e ∈ G' then (c' ⟨e, hG'⟩).val + s
    else 0
  refine color_of_split_galvin_shifted_phi L b hb hsize hlin hcov h2b (by omega)
    B_hi hBhi_sub hBhi_dx1 hgap_hi φ ?_ ?_ ?_ hI₀_ex hcU_all hgalvin_mt hranksum hright_sort
  · intro e he
    dsimp only [φ]
    by_cases hE : e ∈ E_init
    · rw [if_pos hE]
      have h1 : dx e.1 ≤ r_init e ∧ r_init e < s := hE_lo e hE
      change dx e.1 ≤ r_init e ∧ r_init e < u
      omega
    · rw [if_neg hE]
      have hG' : e ∈ G' := Finset.mem_sdiff.mpr ⟨he, hE⟩
      rw [dif_pos hG']
      have heG : e ∈ G := (Finset.mem_sdiff.mp he).1
      have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1
      have hx_notHi : e.1 ∉ B_hi := fun hx => (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heG, hx⟩)
      have hdx_le : dx e.1 ≤ s := hBlo_dxs e.1 (Finset.mem_sdiff.mpr ⟨hxb, hx_notHi⟩)
      have hcLt : (c' ⟨e, hG'⟩).val < u - s := (c' ⟨e, hG'⟩).isLt
      change dx e.1 ≤ _ ∧ _ < u
      omega
  · intro e₁ h₁ e₂ h₂ hne h1eq heq
    dsimp only [φ] at heq
    by_cases he1 : e₁ ∈ E_init <;> by_cases he2 : e₂ ∈ E_init
    · rw [if_pos he1, if_pos he2] at heq
      exact hE_inj e₁ he1 e₂ he2 hne h1eq heq
    · rw [if_pos he1, if_neg he2] at heq
      have hG'2 : e₂ ∈ G' := Finset.mem_sdiff.mpr ⟨h₂, he2⟩
      rw [dif_pos hG'2] at heq
      have := (hE_lo e₁ he1).2; omega
    · rw [if_neg he1, if_pos he2] at heq
      have hG'1 : e₁ ∈ G' := Finset.mem_sdiff.mpr ⟨h₁, he1⟩
      rw [dif_pos hG'1] at heq
      have := (hE_lo e₂ he2).2; omega
    · rw [if_neg he1, if_neg he2] at heq
      have hG'1 : e₁ ∈ G' := Finset.mem_sdiff.mpr ⟨h₁, he1⟩
      have hG'2 : e₂ ∈ G' := Finset.mem_sdiff.mpr ⟨h₂, he2⟩
      rw [dif_pos hG'1, dif_pos hG'2] at heq
      exact hc'_inj ⟨e₁, hG'1⟩ ⟨e₂, hG'2⟩ (fun h => hne (Subtype.mk.inj h)) h1eq (Fin.ext (by omega))
  · intro y hyU j hj1 hju
    have hju' : j ≤ u := hju
    change j ≤ (G_lo.filter (fun e => e.2 = y ∧ φ e < j)).card + dy y + (if dy y = 0 then 1 else 0)
    by_cases hjs : j ≤ s
    · have hsub : E_init.filter (fun e => e.2 = y ∧ r_init e < j) ⊆
          G_lo.filter (fun e => e.2 = y ∧ φ e < j) := fun e he => by
        have he' := Finset.mem_filter.mp he
        refine Finset.mem_filter.mpr ⟨hE_sub he'.1, he'.2.1, ?_⟩
        dsimp only [φ]; rw [if_pos he'.1]; exact he'.2.2
      have hcov0 := hE_cov y hyU j hj1 hjs
      have hle := Finset.card_le_card hsub
      change j ≤ (E_init.filter (fun e => e.2 = y ∧ r_init e < j)).card + dy y + (if dy y = 0 then 1 else 0) at hcov0
      omega
    · have hj_ge : s ≤ j := by omega
      let cInit := (E_init.filter (fun e => e.2 = y)).card
      let Dy := (G'.filter (fun e => e.2 = y)).card
      have hcInit_ge : s ≤ cInit + dy y + (if dy y = 0 then 1 else 0) := by
        have hcovs := hE_cov y hyU s hs_ge1 le_rfl
        have hEq : E_init.filter (fun e => e.2 = y ∧ r_init e < s) = E_init.filter (fun e => e.2 = y) := by
          ext e; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2, (hE_lo e h1).2⟩
        rw [hEq] at hcovs
        exact hcovs
      have hGlo_split : cInit + Dy = (G_lo.filter (fun e => e.2 = y)).card := by
        have hd : Disjoint (E_init.filter (fun e => e.2 = y)) (G'.filter (fun e => e.2 = y)) :=
          Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
        dsimp only [cInit, Dy]
        rw [← Finset.card_union_of_disjoint hd]
        congr 1; ext e
        simp only [G', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hE, hy⟩ | ⟨⟨hG, _⟩, hy⟩)
          · exact ⟨hE_sub hE, hy⟩
          · exact ⟨hG, hy⟩
        · rintro ⟨hG, hy⟩
          by_cases hE : e ∈ E_init
          · exact Or.inl ⟨hE, hy⟩
          · exact Or.inr ⟨⟨hG, hE⟩, hy⟩
      have hG_split : (G_lo.filter (fun e => e.2 = y)).card + (G_hi.filter (fun e => e.2 = y)).card =
          (G.filter (fun e => e.2 = y)).card := by
        have hd : Disjoint (G_lo.filter (fun e => e.2 = y)) (G_hi.filter (fun e => e.2 = y)) :=
          Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
        rw [← Finset.card_union_of_disjoint hd]
        congr 1; ext e
        simp only [G_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (⟨⟨hG, _⟩, hy⟩ | ⟨hHi, hy⟩)
          · exact ⟨hG, hy⟩
          · exact ⟨(Finset.mem_filter.mp hHi).1, hy⟩
        · rintro ⟨hG, hy⟩
          by_cases hHi : e ∈ G_hi
          · exact Or.inr ⟨hHi, hy⟩
          · exact Or.inl ⟨⟨hG, hHi⟩, hy⟩
      have hdy_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card :=
        deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
      have hgap := hgap_hi y hyU
      have hGlo_ge_u : u ≤ cInit + Dy + dy y := by
        change (G_hi.filter (fun e => e.2 = y)).card ≤ b.card - u at hgap
        omega
      let countLt := (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - s)).card
      let countGe := (G'.attach.filter (fun e => e.1.2 = y ∧ j - s ≤ (c' e).val)).card
      have hcount_sum : countLt + countGe = Dy := by
        have hd : Disjoint (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - s))
            (G'.attach.filter (fun e => e.1.2 = y ∧ j - s ≤ (c' e).val)) :=
          Finset.disjoint_left.mpr fun e h1 h2 => by
            have a := (Finset.mem_filter.mp h1).2.2
            have b := (Finset.mem_filter.mp h2).2.2; omega
        dsimp only [countLt, countGe, Dy]
        rw [← Finset.card_union_of_disjoint hd]
        have hun : (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - s)) ∪
            (G'.attach.filter (fun e => e.1.2 = y ∧ j - s ≤ (c' e).val)) =
            G'.attach.filter (fun e => e.1.2 = y) := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            rcases lt_or_ge (c' e).val (j - s) with h | h
            · exact Or.inl ⟨h1, h2, h⟩
            · exact Or.inr ⟨h1, h2, h⟩
        rw [hun]
        apply Finset.card_bij (fun e _ => e.1)
        · intro e he; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro e he; have he' := Finset.mem_filter.mp he
          exact ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he'.2⟩, rfl⟩
      have hlt_le_phi : cInit + countLt ≤ (G_lo.filter (fun e => e.2 = y ∧ φ e < j)).card := by
        let A := E_init.filter (fun e => e.2 = y)
        let Bset := (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - s)).image Subtype.val
        have hBcard : Bset.card = countLt := Finset.card_image_of_injective _ Subtype.val_injective
        have hAB_disj : Disjoint A Bset := Finset.disjoint_left.mpr fun e hA hB => by
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
          exact (Finset.mem_sdiff.mp z.2).2 (Finset.mem_filter.mp hA).1
        have hAB_sub : A ∪ Bset ⊆ G_lo.filter (fun e => e.2 = y ∧ φ e < j) := by
          intro e he
          rcases Finset.mem_union.mp he with hA | hB
          · have hA' := Finset.mem_filter.mp hA
            refine Finset.mem_filter.mpr ⟨hE_sub hA'.1, hA'.2, ?_⟩
            dsimp only [φ]; rw [if_pos hA'.1]; have := (hE_lo e hA'.1).2; omega
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hB
            have hz' := Finset.mem_filter.mp hz
            refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hz'.2.1, ?_⟩
            dsimp only [φ]; rw [if_neg (Finset.mem_sdiff.mp z.2).2, dif_pos z.2]
            have heta : (⟨z.1, z.2⟩ : G') = z := Subtype.eta z z.2
            rw [heta]; have := hz'.2.2; omega
        calc cInit + countLt = A.card + Bset.card := by rw [hBcard]
          _ = (A ∪ Bset).card := (Finset.card_union_of_disjoint hAB_disj).symm
          _ ≤ (G_lo.filter (fun e => e.2 = y ∧ φ e < j)).card := Finset.card_le_card hAB_sub
      let Slt : Finset (Fin (u - s)) := Finset.univ.filter (fun γ => γ.val < j - s)
      let Sge : Finset (Fin (u - s)) := Finset.univ.filter (fun γ => j - s ≤ γ.val)
      have hSlt_card : Slt.card = j - s := by
        rw [← Finset.card_range (j - s)]
        apply Finset.card_bij (fun γ _ => γ.val)
        · intro γ hγ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hγ).2
        · intro _ _ _ _ h; exact Fin.ext h
        · intro k hk; have hk' := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      have hSge_card : Sge.card = u - j := by
        have hd : Disjoint Slt Sge := Finset.disjoint_left.mpr fun γ h1 h2 => by
          have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
        have hun : Slt ∪ Sge = Finset.univ := by
          ext γ; simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact lt_or_ge γ.val (j - s)
        have htot := Finset.card_union_of_disjoint hd
        rw [hun, Finset.card_univ, Fintype.card_fin, hSlt_card] at htot; omega
      let fib : Fin (u - s) → Finset G' := fun γ => G'.attach.filter (fun e => e.1.2 = y ∧ c' e = γ)
      have hfib_pw : ∀ S : Finset (Fin (u - s)), Set.PairwiseDisjoint (S : Set (Fin (u - s))) fib :=
        fun _ _ _ _ _ hne => Finset.disjoint_left.mpr fun e h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      have hcountLt_eq : countLt = ∑ γ ∈ Slt, (fib γ).card := by
        dsimp only [countLt]; rw [← Finset.card_biUnion (hfib_pw Slt)]
        congr 1; ext e
        simp only [Finset.mem_biUnion, Slt, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach]
        constructor
        · rintro ⟨hy, hlt⟩; exact ⟨c' e, hlt, hy, rfl⟩
        · rintro ⟨γ, hlt, hy, rfl⟩; exact ⟨hy, hlt⟩
      have hcountGe_eq : countGe = ∑ γ ∈ Sge, (fib γ).card := by
        dsimp only [countGe]; rw [← Finset.card_biUnion (hfib_pw Sge)]
        congr 1; ext e
        simp only [Finset.mem_biUnion, Sge, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach]
        constructor
        · rintro ⟨hy, hge⟩; exact ⟨c' e, hge, hy, rfl⟩
        · rintro ⟨γ, hge, hy, rfl⟩; exact ⟨hy, hge⟩
      by_cases hDy : u - s ≤ Dy
      · have hdiv1 : 1 ≤ Dy / (u - s) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hlt_ge : j - s ≤ countLt := by
          rw [hcountLt_eq]
          calc j - s = ∑ _γ ∈ Slt, 1 := by simp [hSlt_card]
            _ ≤ ∑ γ ∈ Slt, (fib γ).card := Finset.sum_le_sum fun γ _ => le_trans hdiv1 (hc'_eq y γ).1
        omega
      · have hdiv0 : Dy / (u - s) = 0 := Nat.div_eq_of_lt (by omega)
        have hge_le : countGe ≤ u - j := by
          rw [hcountGe_eq]
          calc ∑ γ ∈ Sge, (fib γ).card ≤ ∑ _γ ∈ Sge, 1 := Finset.sum_le_sum fun γ _ => by
                have := (hc'_eq y γ).2
                rw [show (G'.filter (fun e => e.2 = y)).card = Dy from rfl, hdiv0] at this; omega
            _ = u - j := by simp [hSge_card]
        omega

/- ## Section 4: `B_{>=3}`-Gap + `C_2` Closure Theorem (Arbitrary `D_b`) -/

set_option maxHeartbeats 800000 in
/-- Two-stage `B_{>=3}`-gap + `C_2` closure (ARBITRARY `D_b`, `3 <= u <= |b|`):
Closes ANY large-block space (`chi(LU \ I_0) <= n - 1`) whenever every `y in U` satisfies
`deg_{G[B_{>=3}, U]}(y) <= |b| - u` AND `(|U_{<=1}| <= 2 * |B_0| \/ |U_{<=1}| + 1 <= 2 * |B_0| + |B_1|)`. -/
theorem color_of_Bge3_le_gap_and_C2 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu3 : 3 ≤ (Finset.univ \ b).card)
    (hgap3 :
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let Bge3 := b.filter (fun x => 3 ≤ (LU.filter (fun a => x ∈ a)).card)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      ∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge3)).filter (fun p => p.2 = y)).card ≤ b.card - U.card)
    (hC1 :
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
      Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card)
    (hI₀_ex : ∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ Finset.univ \ b,
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2))
    (hcU_all : ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hveq : ∀ (E : Finset (Fin n × Fin n)) (D : ℕ),
      1 ≤ D →
      (∀ a : Fin n, (E.filter (fun e => e.1 = a)).card ≤ D) →
      ∃ c : E → Fin D,
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
        (∀ y : Fin n, ∀ γ : Fin D,
          (E.filter (fun e => e.2 = y)).card / D ≤
            (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ∧
          (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ≤
            (E.filter (fun e => e.2 = y)).card / D + 1))
    (hgalvin_mt : ∀ (H : Finset (Fin n × Fin n)) (m : ℕ)
      (List : Fin n × Fin n → Finset (Fin (n - 1))),
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ m) →
      (∀ e ∈ H, max m ((H.filter (fun e' => e'.2 = e.2)).card + 1) ≤ (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hranksum : ∀ (H : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ H, rL e + rR e < (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hright_sort : ∀ (H : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (H.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ H, rL e + rR e < B e)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  let Bge3 := b.filter (fun x => 3 ≤ dx x)
  let Ule1 := U.filter (fun y => dy y ≤ 1)
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let G_hi := G.filter (fun p => p.1 ∈ Bge3)
  let G_lo := G \ G_hi
  have hB0_disj_B1 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  -- Hall Call 1: match Ule1 injectively into Slots1 = (B₀ × {0, 1}) ∪ (B₁ × {1})
  let Slots1 : Finset (Fin n × ℕ) := (B₀ ×ˢ ({0, 1} : Finset ℕ)) ∪ (B₁ ×ˢ ({1} : Finset ℕ))
  have hSlots1_card : Slots1.card = 2 * B₀.card + B₁.card := by
    have hd : Disjoint (B₀ ×ˢ ({0, 1} : Finset ℕ)) (B₁ ×ˢ ({1} : Finset ℕ)) :=
      Finset.disjoint_left.mpr fun s h1 h2 =>
        Finset.disjoint_left.mp hB0_disj_B1 (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
    rw [Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product]
    have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
    have h1 : ({1} : Finset ℕ).card = 1 := by simp
    rw [h2, h1]; omega
  let avail1 : Ule1 → Finset (Fin n × ℕ) := fun y => Slots1.filter (fun s => (s.1, y.1) ∈ G)
  have hhall1 : ∀ S : Finset Ule1, S.card ≤ (S.biUnion avail1).card := by
    intro S
    by_cases hS0 : S.card = 0
    · omega
    · obtain ⟨y₀, hy₀S⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
      have hy₀U : y₀.1 ∈ U := (Finset.mem_filter.mp y₀.2).1
      have hdy₀ : dy y₀.1 ≤ 1 := (Finset.mem_filter.mp y₀.2).2
      have hS_le : S.card ≤ Ule1.card := by
        have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
      have hsub_bi : avail1 y₀ ⊆ S.biUnion avail1 := Finset.subset_biUnion_of_mem avail1 hy₀S
      refine le_trans ?_ (Finset.card_le_card hsub_bi)
      rcases hC1 with hB0_big | hB01_big
      · have hB0_sub : B₀ ×ˢ ({0, 1} : Finset ℕ) ⊆ avail1 y₀ := fun s hs => by
          have hs' := Finset.mem_product.mp hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hs, ?_⟩
          exact mem_G_of_mem_B0 L b hb hlin hcov (Finset.mem_filter.mp hs'.1).1 hy₀U (Finset.mem_filter.mp hs'.1).2
        have hcardB0 : (B₀ ×ˢ ({0, 1} : Finset ℕ)).card = 2 * B₀.card := by
          rw [Finset.card_product, show ({0, 1} : Finset ℕ).card = 2 by decide]; omega
        have hle := Finset.card_le_card hB0_sub
        rw [hcardB0] at hle
        change Ule1.card ≤ 2 * B₀.card at hB0_big
        omega
      · have hpart := Finset.card_filter_add_card_filter_not (s := Slots1) (fun s => (s.1, y₀.1) ∈ G)
        have hbad_sub : Slots1.filter (fun s => (s.1, y₀.1) ∉ G) ⊆
            (b.filter (fun x => (x, y₀.1) ∉ G)) ×ˢ ({1} : Finset ℕ) := by
          intro s hs
          have hs' := Finset.mem_filter.mp hs
          rcases Finset.mem_union.mp hs'.1 with h0 | h1
          · exfalso
            have hx0 := (Finset.mem_product.mp h0).1
            exact hs'.2 (mem_G_of_mem_B0 L b hb hlin hcov (Finset.mem_filter.mp hx0).1 hy₀U
              (Finset.mem_filter.mp hx0).2)
          · have h1' := Finset.mem_product.mp h1
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1'.1).1, hs'.2⟩, h1'.2⟩
        have hbad_le : (Slots1.filter (fun s => (s.1, y₀.1) ∉ G)).card ≤ 1 := by
          have h1 := Finset.card_le_card hbad_sub
          rw [Finset.card_product, Finset.card_singleton, mul_one,
            nonadj_card_eq_dy L b hb hlin hcov hy₀U] at h1
          change (Slots1.filter (fun s => (s.1, y₀.1) ∉ G)).card ≤ dy y₀.1 at h1
          omega
        change Ule1.card + 1 ≤ 2 * B₀.card + B₁.card at hB01_big
        dsimp only [avail1]; omega
  obtain ⟨g1, hg1_inj, hg1_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail1).mp hhall1
  let E1 : Finset (Fin n × Fin n) := (Finset.univ : Finset Ule1).image (fun y => ((g1 y).1, y.1))
  have hE1_sub : E1 ⊆ G_lo := fun e he => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    have hm := Finset.mem_filter.mp (hg1_mem y)
    refine Finset.mem_sdiff.mpr ⟨hm.2, fun hhi => ?_⟩
    have hdx3 : 3 ≤ dx (g1 y).1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hhi).2).2
    rcases Finset.mem_union.mp hm.1 with h0 | h1
    · have := (Finset.mem_filter.mp (Finset.mem_product.mp h0).1).2; omega
    · have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2; omega
  have hE1_rank : ∀ y : Ule1, dx (g1 y).1 ≤ (g1 y).2 ∧ (g1 y).2 < 2 := fun y => by
    rcases Finset.mem_union.mp (Finset.mem_filter.mp (hg1_mem y)).1 with h0 | h1
    · have h0' := Finset.mem_product.mp h0
      have hdx0 : dx (g1 y).1 = 0 := (Finset.mem_filter.mp h0'.1).2
      have hr : (g1 y).2 ∈ ({0, 1} : Finset ℕ) := h0'.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega
    · have h1' := Finset.mem_product.mp h1
      have hdx1 : dx (g1 y).1 = 1 := (Finset.mem_filter.mp h1'.1).2
      have hr : (g1 y).2 = 1 := Finset.mem_singleton.mp h1'.2
      omega
  let r1 : Fin n × Fin n → ℕ := fun e =>
    if hy : e.2 ∈ Ule1 then (g1 ⟨e.2, hy⟩).2 else 0
  have hr1_eq : ∀ y : Ule1, r1 ((g1 y).1, y.1) = (g1 y).2 := fun y => by
    dsimp only [r1]; rw [dif_pos y.2]
  have hr1_inj : ∀ e₁ ∈ E1, ∀ e₂ ∈ E1, e₁ ≠ e₂ → e₁.1 = e₂.1 → r1 e₁ ≠ r1 e₂ := by
    intro e₁ h₁ e₂ h₂ hne h1eq heq
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp h₂
    rw [hr1_eq y₁, hr1_eq y₂] at heq
    have hgEq : g1 y₁ = g1 y₂ := Prod.ext h1eq heq
    have hyEq : y₁ = y₂ := hg1_inj hgEq
    exact hne (by rw [hyEq])
  -- Pad B₀ to 2 ranks {0, 1}
  obtain ⟨E2, r2, hE1_E2, hE2_sub, hr2_eq, hr2_pad, hr2_inj, hE2_B0⟩ :=
    pad_B0_ranks U B₀ G_lo 2 (by dsimp only [U] at hu3 ⊢; omega)
      (fun x hxB0 y hyU => Finset.mem_sdiff.mpr
        ⟨mem_G_of_mem_B0 L b hb hlin hcov (Finset.mem_filter.mp hxB0).1 hyU (Finset.mem_filter.mp hxB0).2,
          fun hhi => by
            have h0 : dx x = 0 := (Finset.mem_filter.mp hxB0).2
            have h3 : 3 ≤ dx x := (Finset.mem_filter.mp (Finset.mem_filter.mp hhi).2).2; omega⟩)
      (fun e he => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1).2)
      E1 r1 hE1_sub
      (fun e he _ => by obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he; rw [hr1_eq y]; exact (hE1_rank y).2)
      hr1_inj
  -- Notice: for B₁, deg_{G_lo}(x) <= u - 2 ALREADY! So no padding of B₁ is even needed!
  refine color_of_split_init_peel L b hb hsize hlin hcov h2b 2 (by omega) (by omega)
    Bge3 (Finset.filter_subset _ _)
    (fun x hx => by have h3 : 3 ≤ dx x := (Finset.mem_filter.mp hx).2; change 1 ≤ dx x; omega)
    (fun x hx => by
      have hx' := Finset.mem_sdiff.mp hx
      change dx x ≤ 2
      by_contra hgt
      exact hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, by omega⟩))
    hgap3 E2 r2 hE2_sub
    (fun e he => by
      by_cases h1 : e ∈ E1
      · rw [hr2_eq e h1]
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
        rw [hr1_eq y]; exact hE1_rank y
      · have hp := hr2_pad e (Finset.mem_sdiff.mpr ⟨he, h1⟩)
        have hdx0 : dx e.1 = 0 := (Finset.mem_filter.mp hp.1).2
        change dx e.1 ≤ r2 e ∧ r2 e < 2; omega)
    hr2_inj
    (fun x => by
      by_cases hxb : x ∈ b
      · by_cases hx0 : x ∈ B₀
        · have hsplit : ((G_lo \ E2).filter (fun e => e.1 = x)).card + (E2.filter (fun e => e.1 = x)).card =
              (G_lo.filter (fun e => e.1 = x)).card := by
            have hd : Disjoint ((G_lo \ E2).filter (fun e => e.1 = x)) (E2.filter (fun e => e.1 = x)) :=
              Finset.disjoint_left.mpr fun e h1 h2 =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
            rw [← Finset.card_union_of_disjoint hd]
            congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro (⟨⟨hG, _⟩, hx⟩ | ⟨hE, hx⟩)
              · exact ⟨hG, hx⟩
              · exact ⟨hE2_sub hE, hx⟩
            · rintro ⟨hG, hx⟩; by_cases h : e ∈ E2 <;> [exact Or.inr ⟨h, hx⟩; exact Or.inl ⟨⟨hG, h⟩, hx⟩]
          have hleG : (G_lo.filter (fun e => e.1 = x)).card ≤ (G.filter (fun e => e.1 = x)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have hdeg := deg_G_add_two_mul_deg_LU_le L b hlin hxb
          have hc2 := hE2_B0 x hx0
          change (G.filter (fun p => p.1 = x)).card + 2 * dx x ≤ u at hdeg
          change ((G_lo \ E2).filter (fun e => e.1 = x)).card ≤ u - 2
          omega
        · have hdx_pos : 1 ≤ dx x := by
            by_contra h0; exact hx0 (Finset.mem_filter.mpr ⟨hxb, by omega⟩)
          have hleG := Finset.card_le_card (Finset.filter_subset_filter (fun e : Fin n × Fin n => e.1 = x)
            ((Finset.sdiff_subset : G_lo \ E2 ⊆ G_lo).trans Finset.sdiff_subset))
          have hdeg := deg_G_add_two_mul_deg_LU_le L b hlin hxb
          change (G.filter (fun p => p.1 = x)).card + 2 * dx x ≤ u at hdeg
          change ((G_lo \ E2).filter (fun e => e.1 = x)).card ≤ u - 2
          omega
      · have hemp : (G_lo \ E2).filter (fun e => e.1 = x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          have heG : e ∈ G := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1
          exact hxb ((Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _)
    (fun y hyU j hj1 hj2 => by
      change j ≤ (E2.filter (fun e => e.2 = y ∧ r2 e < j)).card + dy y + (if dy y = 0 then 1 else 0)
      by_cases hj1' : j = 1
      · subst hj1'; split_ifs <;> omega
      · have hjEq : j = 2 := by omega
        subst hjEq
        by_cases hdy2 : 2 ≤ dy y
        · omega
        · have hyUle1 : y ∈ Ule1 := Finset.mem_filter.mpr ⟨hyU, by omega⟩
          have he1 : ((g1 ⟨y, hyUle1⟩).1, y) ∈ E1 :=
            Finset.mem_image.mpr ⟨⟨y, hyUle1⟩, Finset.mem_univ _, rfl⟩
          have he2 : ((g1 ⟨y, hyUle1⟩).1, y) ∈ E2 := hE1_E2 he1
          have hrlt : r2 ((g1 ⟨y, hyUle1⟩).1, y) < 2 := by
            rw [hr2_eq _ he1, hr1_eq ⟨y, hyUle1⟩]; exact (hE1_rank ⟨y, hyUle1⟩).2
          have hpos : 1 ≤ (E2.filter (fun e => e.2 = y ∧ r2 e < 2)).card :=
            Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨he2, rfl, hrlt⟩⟩
          split_ifs <;> omega)
    hI₀_ex hcU_all hveq hgalvin_mt hranksum hright_sort

/- ## Section 5: `B_{>=4}`-Gap + `C_3` Closure Theorem (Arbitrary `D_b`) & `D_b <= 3` Corollary -/

set_option maxHeartbeats 1000000 in
/-- Two-stage `B_{>=4}`-gap + `C_3` closure (ARBITRARY `D_b`, `4 <= u <= |b|`):
Closes ANY large-block space (`chi(LU \ I_0) <= n - 1`) whenever:
- `forall y in U, deg_{G[B_{>=4}, U]}(y) <= |b| - u`,
- `|U_{<=1}| <= 2 * |B_0| \/ |U_{<=1}| + 1 <= 2 * |B_0| + |B_1|`, AND
- `(|U_{<=1}| = 0 /\ |U_2| <= 3 * |B_0|) \/ 2 * |U_{<=1}| + |U_2| + 4 <= 3 * |B_0| + 2 * |B_1| + |B_2|`. -/
theorem color_of_Bge4_le_gap_and_C3 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu4 : 4 ≤ (Finset.univ \ b).card)
    (hgap4 :
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let Bge4 := b.filter (fun x => 4 ≤ (LU.filter (fun a => x ∈ a)).card)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      ∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge4)).filter (fun p => p.2 = y)).card ≤ b.card - U.card)
    (hC1 :
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
      Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card)
    (hC2 :
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let B₂ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 2)
      let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
      let U2 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 2)
      (Ule1.card = 0 ∧ U2.card ≤ 3 * B₀.card) ∨
        2 * Ule1.card + U2.card + 4 ≤ 3 * B₀.card + 2 * B₁.card + B₂.card)
    (hI₀_ex : ∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ Finset.univ \ b,
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2))
    (hcU_all : ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hveq : ∀ (E : Finset (Fin n × Fin n)) (D : ℕ),
      1 ≤ D →
      (∀ a : Fin n, (E.filter (fun e => e.1 = a)).card ≤ D) →
      ∃ c : E → Fin D,
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
        (∀ y : Fin n, ∀ γ : Fin D,
          (E.filter (fun e => e.2 = y)).card / D ≤
            (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ∧
          (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ≤
            (E.filter (fun e => e.2 = y)).card / D + 1))
    (hgalvin_mt : ∀ (H : Finset (Fin n × Fin n)) (m : ℕ)
      (List : Fin n × Fin n → Finset (Fin (n - 1))),
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ m) →
      (∀ e ∈ H, max m ((H.filter (fun e' => e'.2 = e.2)).card + 1) ≤ (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hranksum : ∀ (H : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ H, rL e + rR e < (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hright_sort : ∀ (H : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (H.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ H, rL e + rR e < B e)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  let B₂ := b.filter (fun x => dx x = 2)
  let Bge4 := b.filter (fun x => 4 ≤ dx x)
  let Ule1 := U.filter (fun y => dy y ≤ 1)
  let U2 := U.filter (fun y => dy y = 2)
  let D2 := Ule1 ∪ U2
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let G_hi := G.filter (fun p => p.1 ∈ Bge4)
  let G_lo := G \ G_hi
  have hB0_disj_B1 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hB0_disj_B2 : Disjoint B₀ B₂ := Finset.disjoint_left.mpr fun x h0 h2 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h2).2; omega
  have hB1_disj_B2 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun x h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hUle1_disj_U2 : Disjoint Ule1 U2 := Finset.disjoint_left.mpr fun y h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hD2_card : D2.card = Ule1.card + U2.card := Finset.card_union_of_disjoint hUle1_disj_U2
  -- Hall Call 1: match Ule1 injectively into Slots1 = (B₀ × {0, 1}) ∪ (B₁ × {1})
  let Slots1 : Finset (Fin n × ℕ) := (B₀ ×ˢ ({0, 1} : Finset ℕ)) ∪ (B₁ ×ˢ ({1} : Finset ℕ))
  have hSlots1_card : Slots1.card = 2 * B₀.card + B₁.card := by
    have hd : Disjoint (B₀ ×ˢ ({0, 1} : Finset ℕ)) (B₁ ×ˢ ({1} : Finset ℕ)) :=
      Finset.disjoint_left.mpr fun s h1 h2 =>
        Finset.disjoint_left.mp hB0_disj_B1 (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
    rw [Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product,
      show ({0, 1} : Finset ℕ).card = 2 by decide, Finset.card_singleton]; omega
  let avail1 : Ule1 → Finset (Fin n × ℕ) := fun y => Slots1.filter (fun s => (s.1, y.1) ∈ G)
  have hhall1 : ∀ S : Finset Ule1, S.card ≤ (S.biUnion avail1).card := by
    intro S
    by_cases hS0 : S.card = 0
    · omega
    · obtain ⟨y₀, hy₀S⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
      have hy₀U : y₀.1 ∈ U := (Finset.mem_filter.mp y₀.2).1
      have hdy₀ : dy y₀.1 ≤ 1 := (Finset.mem_filter.mp y₀.2).2
      have hS_le : S.card ≤ Ule1.card := by
        have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
      refine le_trans ?_ (Finset.card_le_card (Finset.subset_biUnion_of_mem avail1 hy₀S))
      rcases hC1 with hB0_big | hB01_big
      · have hB0_sub : B₀ ×ˢ ({0, 1} : Finset ℕ) ⊆ avail1 y₀ := fun s hs => by
          have hs' := Finset.mem_product.mp hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hs,
            mem_G_of_mem_B0 L b hb hlin hcov (Finset.mem_filter.mp hs'.1).1 hy₀U (Finset.mem_filter.mp hs'.1).2⟩
        have hle := Finset.card_le_card hB0_sub
        rw [Finset.card_product, show ({0, 1} : Finset ℕ).card = 2 by decide] at hle
        change Ule1.card ≤ 2 * B₀.card at hB0_big; omega
      · have hpart := Finset.card_filter_add_card_filter_not (s := Slots1) (fun s => (s.1, y₀.1) ∈ G)
        have hbad_sub : Slots1.filter (fun s => (s.1, y₀.1) ∉ G) ⊆
            (b.filter (fun x => (x, y₀.1) ∉ G)) ×ˢ ({1} : Finset ℕ) := fun s hs => by
          have hs' := Finset.mem_filter.mp hs
          rcases Finset.mem_union.mp hs'.1 with h0 | h1
          · exfalso; have hx0 := (Finset.mem_product.mp h0).1
            exact hs'.2 (mem_G_of_mem_B0 L b hb hlin hcov (Finset.mem_filter.mp hx0).1 hy₀U
              (Finset.mem_filter.mp hx0).2)
          · have h1' := Finset.mem_product.mp h1
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1'.1).1, hs'.2⟩, h1'.2⟩
        have hbad_le : (Slots1.filter (fun s => (s.1, y₀.1) ∉ G)).card ≤ 1 := by
          have h1 := Finset.card_le_card hbad_sub
          rw [Finset.card_product, Finset.card_singleton, mul_one,
            nonadj_card_eq_dy L b hb hlin hcov hy₀U] at h1
          change (Slots1.filter (fun s => (s.1, y₀.1) ∉ G)).card ≤ dy y₀.1 at h1; omega
        change Ule1.card + 1 ≤ 2 * B₀.card + B₁.card at hB01_big
        dsimp only [avail1]; omega
  obtain ⟨g1, hg1_inj, hg1_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail1).mp hhall1
  -- Hall Call 2: match D2 = Ule1 ∪ U2 injectively into Slots2 = SlotsAll \ Used1
  let SlotsAll : Finset (Fin n × ℕ) :=
    (B₀ ×ˢ ({0, 1, 2} : Finset ℕ)) ∪ (B₁ ×ˢ ({1, 2} : Finset ℕ)) ∪ (B₂ ×ˢ ({2} : Finset ℕ))
  have hSlotsAll_card : SlotsAll.card = 3 * B₀.card + 2 * B₁.card + B₂.card := by
    have hd01 : Disjoint (B₀ ×ˢ ({0, 1, 2} : Finset ℕ)) (B₁ ×ˢ ({1, 2} : Finset ℕ)) :=
      Finset.disjoint_left.mpr fun s h1 h2 =>
        Finset.disjoint_left.mp hB0_disj_B1 (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
    have hd012 : Disjoint ((B₀ ×ˢ ({0, 1, 2} : Finset ℕ)) ∪ (B₁ ×ˢ ({1, 2} : Finset ℕ))) (B₂ ×ˢ ({2} : Finset ℕ)) :=
      Finset.disjoint_left.mpr fun s h1 h2 => by
        rcases Finset.mem_union.mp h1 with h0 | h1'
        · exact Finset.disjoint_left.mp hB0_disj_B2 (Finset.mem_product.mp h0).1 (Finset.mem_product.mp h2).1
        · exact Finset.disjoint_left.mp hB1_disj_B2 (Finset.mem_product.mp h1').1 (Finset.mem_product.mp h2).1
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_product, Finset.card_product, Finset.card_product,
      show ({0, 1, 2} : Finset ℕ).card = 3 by decide,
      show ({1, 2} : Finset ℕ).card = 2 by decide, Finset.card_singleton]; omega
  let Used1 : Finset (Fin n × ℕ) := (Finset.univ : Finset Ule1).image g1
  have hUsed1_sub : Used1 ⊆ SlotsAll := fun s hs => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hs
    rcases Finset.mem_union.mp (Finset.mem_filter.mp (hg1_mem y)).1 with h0 | h1
    · have h0' := Finset.mem_product.mp h0
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h0'.1, ?_⟩))
      have hr := h0'.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; tauto
    · have h1' := Finset.mem_product.mp h1
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1'.1, ?_⟩))
      have hr := Finset.mem_singleton.mp h1'.2; rw [hr]; simp
  have hUsed1_card : Used1.card = Ule1.card := by
    rw [Finset.card_image_of_injective _ hg1_inj, Finset.card_univ, Fintype.card_coe]
  let Slots2 : Finset (Fin n × ℕ) := SlotsAll \ Used1
  have hSlots2_card : Slots2.card = 3 * B₀.card + 2 * B₁.card + B₂.card - Ule1.card := by
    dsimp only [Slots2]; rw [Finset.card_sdiff_of_subset hUsed1_sub, hSlotsAll_card, hUsed1_card]
  let avail2 : D2 → Finset (Fin n × ℕ) := fun y =>
    Slots2.filter (fun s => (s.1, y.1) ∈ G ∧ (∀ hy1 : y.1 ∈ Ule1, s.1 ≠ (g1 ⟨y.1, hy1⟩).1))
  have hhall2 : ∀ S : Finset D2, S.card ≤ (S.biUnion avail2).card := by
    intro S
    by_cases hS0 : S.card = 0
    · omega
    · obtain ⟨y₀, hy₀S⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
      have hy₀U : y₀.1 ∈ U := by
        rcases Finset.mem_union.mp y₀.2 with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      have hS_le : S.card ≤ D2.card := by
        have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
      refine le_trans ?_ (Finset.card_le_card (Finset.subset_biUnion_of_mem avail2 hy₀S))
      rcases hC2 with ⟨hU1_zero, hU2_B0⟩ | hC2_gen
      · change Ule1.card = 0 at hU1_zero
        change U2.card ≤ 3 * B₀.card at hU2_B0
        have hUsed1_emp : Used1 = ∅ := Finset.card_eq_zero.mp (by rw [hUsed1_card]; exact hU1_zero)
        have hUle1_emp : Ule1 = ∅ := Finset.card_eq_zero.mp hU1_zero
        have hB0_sub : B₀ ×ˢ ({0, 1, 2} : Finset ℕ) ⊆ avail2 y₀ := fun s hs => by
          have hs' := Finset.mem_product.mp hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
            (Finset.mem_union_left _ hs), by rw [hUsed1_emp]; exact Finset.notMem_empty _⟩,
            mem_G_of_mem_B0 L b hb hlin hcov (Finset.mem_filter.mp hs'.1).1 hy₀U (Finset.mem_filter.mp hs'.1).2,
            fun hy1 => by rw [hUle1_emp] at hy1; exact (Finset.notMem_empty _ hy1).elim⟩
        have hle := Finset.card_le_card hB0_sub
        rw [Finset.card_product, show ({0, 1, 2} : Finset ℕ).card = 3 by decide] at hle
        omega
      · change 2 * Ule1.card + U2.card + 4 ≤ 3 * B₀.card + 2 * B₁.card + B₂.card at hC2_gen
        have hpart := Finset.card_filter_add_card_filter_not (s := Slots2)
          (fun s => (s.1, y₀.1) ∈ G ∧ (∀ hy1 : y₀.1 ∈ Ule1, s.1 ≠ (g1 ⟨y₀.1, hy1⟩).1))
        let BadG := Slots2.filter (fun s => (s.1, y₀.1) ∉ G)
        have hBadG_sub : BadG ⊆ (b.filter (fun x => (x, y₀.1) ∉ G)) ×ˢ ({1, 2} : Finset ℕ) := fun s hs => by
          have hs' := Finset.mem_filter.mp hs
          have hsAll := (Finset.mem_sdiff.mp hs'.1).1
          rcases Finset.mem_union.mp hsAll with h01 | h2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · exfalso; have hx0 := (Finset.mem_product.mp h0).1
              exact hs'.2 (mem_G_of_mem_B0 L b hb hlin hcov (Finset.mem_filter.mp hx0).1 hy₀U
                (Finset.mem_filter.mp hx0).2)
            · have h1' := Finset.mem_product.mp h1
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1'.1).1, hs'.2⟩, h1'.2⟩
          · have h2' := Finset.mem_product.mp h2
            refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2'.1).1, hs'.2⟩, ?_⟩
            have hr := Finset.mem_singleton.mp h2'.2; rw [hr]; simp
        have hBadG_le : BadG.card ≤ 2 * dy y₀.1 := by
          have h1 := Finset.card_le_card hBadG_sub
          rw [Finset.card_product, show ({1, 2} : Finset ℕ).card = 2 by decide,
            nonadj_card_eq_dy L b hb hlin hcov hy₀U] at h1
          change BadG.card ≤ dy y₀.1 * 2 at h1; omega
        have hBadAll_le : (Slots2.filter (fun s => ¬ ((s.1, y₀.1) ∈ G ∧
            (∀ hy1 : y₀.1 ∈ Ule1, s.1 ≠ (g1 ⟨y₀.1, hy1⟩).1)))).card ≤ 4 := by
          by_cases hy1 : y₀.1 ∈ Ule1
          · have hdy1 : dy y₀.1 ≤ 1 := (Finset.mem_filter.mp hy1).2
            let x₀ := (g1 ⟨y₀.1, hy1⟩).1
            let BadPrev := Slots2.filter (fun s => s.1 = x₀)
            have hsubU : Slots2.filter (fun s => ¬ ((s.1, y₀.1) ∈ G ∧
                (∀ hy1' : y₀.1 ∈ Ule1, s.1 ≠ (g1 ⟨y₀.1, hy1'⟩).1))) ⊆ BadG ∪ BadPrev := by
              intro s hs
              have hs' := Finset.mem_filter.mp hs
              by_cases hG : (s.1, y₀.1) ∈ G
              · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs'.1, ?_⟩)
                by_contra hne; exact hs'.2 ⟨hG, fun _ => hne⟩
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs'.1, hG⟩)
            have hBadPrev_le : BadPrev.card ≤ 2 := by
              have hsub3 : BadPrev ⊆ (({x₀} : Finset (Fin n)) ×ˢ ({0, 1, 2} : Finset ℕ)).erase (g1 ⟨y₀.1, hy1⟩) := by
                intro s hs
                have hs' := Finset.mem_filter.mp hs
                refine Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_sdiff.mp hs'.1).2
                  (hEq ▸ Finset.mem_image.mpr ⟨⟨y₀.1, hy1⟩, Finset.mem_univ _, rfl⟩), ?_⟩
                refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hs'.2, ?_⟩
                have hsAll := (Finset.mem_sdiff.mp hs'.1).1
                rcases Finset.mem_union.mp hsAll with h01 | h2
                · rcases Finset.mem_union.mp h01 with h0 | h1
                  · exact (Finset.mem_product.mp h0).2
                  · have hr := (Finset.mem_product.mp h1).2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; tauto
                · have hr := Finset.mem_singleton.mp (Finset.mem_product.mp h2).2; rw [hr]; simp
              have hmem3 : g1 ⟨y₀.1, hy1⟩ ∈ ({x₀} : Finset (Fin n)) ×ˢ ({0, 1, 2} : Finset ℕ) := by
                refine Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, ?_⟩
                rcases Finset.mem_union.mp (Finset.mem_filter.mp (hg1_mem ⟨y₀.1, hy1⟩)).1 with h0 | h1
                · have hr := (Finset.mem_product.mp h0).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; tauto
                · have hr := Finset.mem_singleton.mp (Finset.mem_product.mp h1).2; rw [hr]; simp
              have hle := Finset.card_le_card hsub3
              rw [Finset.card_erase_of_mem hmem3, Finset.card_product, Finset.card_singleton,
                show ({0, 1, 2} : Finset ℕ).card = 3 by decide] at hle; omega
            have hleU := (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
            omega
          · have hy2 : y₀.1 ∈ U2 := (Finset.mem_union.mp y₀.2).resolve_left hy1
            have hdy2 : dy y₀.1 = 2 := (Finset.mem_filter.mp hy2).2
            have hsubG : Slots2.filter (fun s => ¬ ((s.1, y₀.1) ∈ G ∧
                (∀ hy1' : y₀.1 ∈ Ule1, s.1 ≠ (g1 ⟨y₀.1, hy1'⟩).1))) ⊆ BadG := fun s hs => by
              have hs' := Finset.mem_filter.mp hs
              refine Finset.mem_filter.mpr ⟨hs'.1, fun hG => hs'.2 ⟨hG, fun hy1' => (hy1 hy1').elim⟩⟩
            have hle := Finset.card_le_card hsubG
            omega
        dsimp only [avail2]; omega
  obtain ⟨g2, hg2_inj, hg2_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail2).mp hhall2
  -- Build E1 ∪ E2 ⊆ G_lo with disjoint ranks
  let E1 : Finset (Fin n × Fin n) := (Finset.univ : Finset Ule1).image (fun y => ((g1 y).1, y.1))
  let E2 : Finset (Fin n × Fin n) := (Finset.univ : Finset D2).image (fun y => ((g2 y).1, y.1))
  have hE12_disj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y₁, _, hEq1⟩ := Finset.mem_image.mp h1
    obtain ⟨y₂, _, hEq2⟩ := Finset.mem_image.mp h2
    have hyEq : y₁.1 = y₂.1 := (congrArg Prod.snd hEq1).trans (congrArg Prod.snd hEq2).symm
    have hxEq : (g1 y₁).1 = (g2 y₂).1 := (congrArg Prod.fst hEq1).trans (congrArg Prod.fst hEq2).symm
    have hne := (Finset.mem_filter.mp (hg2_mem y₂)).2.2 (hyEq ▸ y₁.2)
    have hsubEq : (⟨y₂.1, hyEq ▸ y₁.2⟩ : Ule1) = y₁ := Subtype.ext hyEq.symm
    rw [hsubEq] at hne
    exact hne hxEq.symm
  have hSlotsAll_prop : ∀ s ∈ SlotsAll, s.1 ∉ Bge4 ∧ dx s.1 ≤ s.2 ∧ s.2 < 3 := fun s hs => by
    rcases Finset.mem_union.mp hs with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · have h0' := Finset.mem_product.mp h0
        have hdx0 : dx s.1 = 0 := (Finset.mem_filter.mp h0'.1).2
        have hr := h0'.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        exact ⟨fun h4 => by have := (Finset.mem_filter.mp h4).2; omega, by omega, by omega⟩
      · have h1' := Finset.mem_product.mp h1
        have hdx1 : dx s.1 = 1 := (Finset.mem_filter.mp h1'.1).2
        have hr := h1'.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        exact ⟨fun h4 => by have := (Finset.mem_filter.mp h4).2; omega, by omega, by omega⟩
    · have h2' := Finset.mem_product.mp h2
      have hdx2 : dx s.1 = 2 := (Finset.mem_filter.mp h2'.1).2
      have hr := Finset.mem_singleton.mp h2'.2
      exact ⟨fun h4 => by have := (Finset.mem_filter.mp h4).2; omega, by omega, by omega⟩
  have hE1_sub : E1 ⊆ G_lo := fun e he => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    have hm := Finset.mem_filter.mp (hg1_mem y)
    have hp := hSlotsAll_prop (g1 y) (hUsed1_sub (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩))
    exact Finset.mem_sdiff.mpr ⟨hm.2, fun hhi => hp.1 (Finset.mem_filter.mp hhi).2⟩
  have hE2_sub : E2 ⊆ G_lo := fun e he => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    have hm := Finset.mem_filter.mp (hg2_mem y)
    have hp := hSlotsAll_prop (g2 y) (Finset.mem_sdiff.mp hm.1).1
    exact Finset.mem_sdiff.mpr ⟨hm.2.1, fun hhi => hp.1 (Finset.mem_filter.mp hhi).2⟩
  let E12 := E1 ∪ E2
  let r12 : Fin n × Fin n → ℕ := fun e =>
    if he1 : e ∈ E1 then (if hy : e.2 ∈ Ule1 then (g1 ⟨e.2, hy⟩).2 else 0)
    else if hy2 : e.2 ∈ D2 then (g2 ⟨e.2, hy2⟩).2
    else 0
  have hr12_E1 : ∀ y : Ule1, r12 ((g1 y).1, y.1) = (g1 y).2 := fun y => by
    have hmem : ((g1 y).1, y.1) ∈ E1 := Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
    dsimp only [r12]; rw [dif_pos hmem, dif_pos y.2]
  have hr12_E2 : ∀ y : D2, r12 ((g2 y).1, y.1) = (g2 y).2 := fun y => by
    have hmem2 : ((g2 y).1, y.1) ∈ E2 := Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
    have hnot1 : ((g2 y).1, y.1) ∉ E1 := fun h1 => Finset.disjoint_left.mp hE12_disj h1 hmem2
    dsimp only [r12]; rw [dif_neg hnot1, dif_pos y.2]
  have hr12_inj : ∀ e₁ ∈ E12, ∀ e₂ ∈ E12, e₁ ≠ e₂ → e₁.1 = e₂.1 → r12 e₁ ≠ r12 e₂ := by
    intro e₁ h₁ e₂ h₂ hne h1eq heq
    by_cases hi1 : e₁ ∈ E1 <;> by_cases hi2 : e₂ ∈ E1
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hi1
      obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hi2
      rw [hr12_E1 y₁, hr12_E1 y₂] at heq
      have hyEq : y₁ = y₂ := hg1_inj (Prod.ext h1eq heq)
      exact hne (by rw [hyEq])
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hi1
      obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp h₂).resolve_left hi2)
      rw [hr12_E1 y₁, hr12_E2 y₂] at heq
      have hgEq : g1 y₁ = g2 y₂ := Prod.ext h1eq heq
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hg2_mem y₂)).1).2
      exact hnot (hgEq ▸ Finset.mem_image.mpr ⟨y₁, Finset.mem_univ _, rfl⟩)
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp h₁).resolve_left hi1)
      obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hi2
      rw [hr12_E2 y₁, hr12_E1 y₂] at heq
      have hgEq : g2 y₁ = g1 y₂ := Prod.ext h1eq heq
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hg2_mem y₁)).1).2
      exact hnot (hgEq.symm ▸ Finset.mem_image.mpr ⟨y₂, Finset.mem_univ _, rfl⟩)
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp h₁).resolve_left hi1)
      obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp h₂).resolve_left hi2)
      rw [hr12_E2 y₁, hr12_E2 y₂] at heq
      have hyEq : y₁ = y₂ := hg2_inj (Prod.ext h1eq heq)
      exact hne (by rw [hyEq])
  have hr12_bd : ∀ e ∈ E12, dx e.1 ≤ r12 e ∧ r12 e < 3 := fun e he => by
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
      rw [hr12_E1 y]
      exact (hSlotsAll_prop (g1 y) (hUsed1_sub (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩))).2
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h2
      rw [hr12_E2 y]
      exact (hSlotsAll_prop (g2 y) (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hg2_mem y)).1).1).2
  -- Pad B₀ to 3 ranks {0, 1, 2}
  obtain ⟨E3, r3, hE12_E3, hE3_sub, hr3_eq, hr3_pad, hr3_inj, hE3_B0⟩ :=
    pad_B0_ranks U B₀ G_lo 3 (by dsimp only [U] at hu4 ⊢; omega)
      (fun x hxB0 y hyU => Finset.mem_sdiff.mpr
        ⟨mem_G_of_mem_B0 L b hb hlin hcov (Finset.mem_filter.mp hxB0).1 hyU (Finset.mem_filter.mp hxB0).2,
          fun hhi => by
            have h0 : dx x = 0 := (Finset.mem_filter.mp hxB0).2
            have h4 : 4 ≤ dx x := (Finset.mem_filter.mp (Finset.mem_filter.mp hhi).2).2; omega⟩)
      (fun e he => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1).2)
      E12 r12 (Finset.union_subset hE1_sub hE2_sub) (fun e he _ => (hr12_bd e he).2) hr12_inj
  -- Pad B₁ vertices of degree u - 2 with 0 edges in E3 using rank 2
  have hB1_deg : ∀ x ∈ B₁, (G_lo.filter (fun e => e.1 = x)).card ≤ (u - 3) + 1 := by
    intro x hxB1
    have hle : (G_lo.filter (fun e => e.1 = x)).card ≤ (G.filter (fun e => e.1 = x)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have hdeg := deg_G_add_two_mul_deg_LU_le L b hlin (Finset.mem_filter.mp hxB1).1
    have hdx1 : dx x = 1 := (Finset.mem_filter.mp hxB1).2
    change (G.filter (fun p => p.1 = x)).card + 2 * dx x ≤ u at hdeg
    omega
  obtain ⟨E4, r4, hE3_E4, hE4_sub, hr4_eq, hr4_pad, hr4_inj, hE4_B1_tail⟩ :=
    pad_B1_highdeg B₁ G_lo (u - 3) 2 hB1_deg E3 r3 hE3_sub hr3_inj
  -- Feed into color_of_split_init_peel with s = 3
  refine color_of_split_init_peel L b hb hsize hlin hcov h2b 3 (by omega) (by omega)
    Bge4 (Finset.filter_subset _ _)
    (fun x hx => by have h4 : 4 ≤ dx x := (Finset.mem_filter.mp hx).2; change 1 ≤ dx x; omega)
    (fun x hx => by
      have hx' := Finset.mem_sdiff.mp hx
      change dx x ≤ 3
      by_contra hgt; exact hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, by omega⟩))
    hgap4 E4 r4 hE4_sub
    (fun e he => by
      by_cases h3 : e ∈ E3
      · rw [hr4_eq e h3]
        by_cases h12 : e ∈ E12
        · rw [hr3_eq e h12]; exact hr12_bd e h12
        · have hp := hr3_pad e (Finset.mem_sdiff.mpr ⟨h3, h12⟩)
          have hdx0 : dx e.1 = 0 := (Finset.mem_filter.mp hp.1).2
          change dx e.1 ≤ r3 e ∧ r3 e < 3; omega
      · have hp := hr4_pad e (Finset.mem_sdiff.mpr ⟨he, h3⟩)
        have hdx1 : dx e.1 = 1 := (Finset.mem_filter.mp hp.1).2
        change dx e.1 ≤ r4 e ∧ r4 e < 3; omega)
    hr4_inj
    (fun x => by
      by_cases hxb : x ∈ b
      · by_cases hx0 : x ∈ B₀
        · have hsplit : ((G_lo \ E4).filter (fun e => e.1 = x)).card + (E4.filter (fun e => e.1 = x)).card =
              (G_lo.filter (fun e => e.1 = x)).card := by
            have hd : Disjoint ((G_lo \ E4).filter (fun e => e.1 = x)) (E4.filter (fun e => e.1 = x)) :=
              Finset.disjoint_left.mpr fun e h1 h2 =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
            rw [← Finset.card_union_of_disjoint hd]
            congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro (⟨⟨hG, _⟩, hx⟩ | ⟨hE, hx⟩)
              · exact ⟨hG, hx⟩
              · exact ⟨hE4_sub hE, hx⟩
            · rintro ⟨hG, hx⟩; by_cases h : e ∈ E4 <;> [exact Or.inr ⟨h, hx⟩; exact Or.inl ⟨⟨hG, h⟩, hx⟩]
          have hge3 : 3 ≤ (E4.filter (fun e => e.1 = x)).card := by
            rw [← hE3_B0 x hx0]
            exact Finset.card_le_card (Finset.filter_subset_filter _ hE3_E4)
          have hleG : (G_lo.filter (fun e => e.1 = x)).card ≤ (G.filter (fun e => e.1 = x)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have hdeg := deg_G_add_two_mul_deg_LU_le L b hlin hxb
          change (G.filter (fun p => p.1 = x)).card + 2 * dx x ≤ u at hdeg
          change ((G_lo \ E4).filter (fun e => e.1 = x)).card ≤ u - 3
          omega
        · by_cases hx1 : x ∈ B₁
          · exact hE4_B1_tail x hx1
          · have hdx2 : 2 ≤ dx x := by
              by_contra hlt
              have h01 : dx x = 0 ∨ dx x = 1 := by omega
              rcases h01 with h0 | h1
              · exact hx0 (Finset.mem_filter.mpr ⟨hxb, h0⟩)
              · exact hx1 (Finset.mem_filter.mpr ⟨hxb, h1⟩)
            have hleG := Finset.card_le_card (Finset.filter_subset_filter (fun e : Fin n × Fin n => e.1 = x)
              ((Finset.sdiff_subset : G_lo \ E4 ⊆ G_lo).trans Finset.sdiff_subset))
            have hdeg := deg_G_add_two_mul_deg_LU_le L b hlin hxb
            change (G.filter (fun p => p.1 = x)).card + 2 * dx x ≤ u at hdeg
            change ((G_lo \ E4).filter (fun e => e.1 = x)).card ≤ u - 3
            omega
      · have hemp : (G_lo \ E4).filter (fun e => e.1 = x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          have heG : e ∈ G := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1
          exact hxb ((Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _)
    (fun y hyU j hj1 hj3 => by
      change j ≤ (E4.filter (fun e => e.2 = y ∧ r4 e < j)).card + dy y + (if dy y = 0 then 1 else 0)
      have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj123 with rfl | rfl | rfl
      · split_ifs <;> omega
      · by_cases hdy2 : 2 ≤ dy y
        · omega
        · have hyUle1 : y ∈ Ule1 := Finset.mem_filter.mpr ⟨hyU, by omega⟩
          have he1 : ((g1 ⟨y, hyUle1⟩).1, y) ∈ E1 := Finset.mem_image.mpr ⟨⟨y, hyUle1⟩, Finset.mem_univ _, rfl⟩
          have he12 : ((g1 ⟨y, hyUle1⟩).1, y) ∈ E12 := Finset.mem_union_left _ he1
          have he3 : ((g1 ⟨y, hyUle1⟩).1, y) ∈ E3 := hE12_E3 he12
          have he4 : ((g1 ⟨y, hyUle1⟩).1, y) ∈ E4 := hE3_E4 he3
          have hrlt : r4 ((g1 ⟨y, hyUle1⟩).1, y) < 2 := by
            rw [hr4_eq _ he3, hr3_eq _ he12, hr12_E1 ⟨y, hyUle1⟩]
            rcases Finset.mem_union.mp (Finset.mem_filter.mp (hg1_mem ⟨y, hyUle1⟩)).1 with h0 | h1
            · have hr := (Finset.mem_product.mp h0).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega
            · have hr := Finset.mem_singleton.mp (Finset.mem_product.mp h1).2; omega
          have hpos : 1 ≤ (E4.filter (fun e => e.2 = y ∧ r4 e < 2)).card :=
            Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨he4, rfl, hrlt⟩⟩
          split_ifs <;> omega
      · by_cases hdy3 : 3 ≤ dy y
        · omega
        · by_cases hdy2 : dy y = 2
          · have hyD2 : y ∈ D2 := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyU, hdy2⟩)
            have he2 : ((g2 ⟨y, hyD2⟩).1, y) ∈ E2 := Finset.mem_image.mpr ⟨⟨y, hyD2⟩, Finset.mem_univ _, rfl⟩
            have he12 : ((g2 ⟨y, hyD2⟩).1, y) ∈ E12 := Finset.mem_union_right _ he2
            have he3 : ((g2 ⟨y, hyD2⟩).1, y) ∈ E3 := hE12_E3 he12
            have he4 : ((g2 ⟨y, hyD2⟩).1, y) ∈ E4 := hE3_E4 he3
            have hrlt : r4 ((g2 ⟨y, hyD2⟩).1, y) < 3 := by
              rw [hr4_eq _ he3, hr3_eq _ he12]; exact (hr12_bd _ he12).2
            have hpos : 1 ≤ (E4.filter (fun e => e.2 = y ∧ r4 e < 3)).card :=
              Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨he4, rfl, hrlt⟩⟩
            omega
          · have hyUle1 : y ∈ Ule1 := Finset.mem_filter.mpr ⟨hyU, by omega⟩
            have hyD2 : y ∈ D2 := Finset.mem_union_left _ hyUle1
            let eA := ((g1 ⟨y, hyUle1⟩).1, y)
            let eB := ((g2 ⟨y, hyD2⟩).1, y)
            have heA1 : eA ∈ E1 := Finset.mem_image.mpr ⟨⟨y, hyUle1⟩, Finset.mem_univ _, rfl⟩
            have heB2 : eB ∈ E2 := Finset.mem_image.mpr ⟨⟨y, hyD2⟩, Finset.mem_univ _, rfl⟩
            have hneAB : eA ≠ eB := fun h => Finset.disjoint_left.mp hE12_disj heA1 (h ▸ heB2)
            have heA12 : eA ∈ E12 := Finset.mem_union_left _ heA1
            have heB12 : eB ∈ E12 := Finset.mem_union_right _ heB2
            have heA4 : eA ∈ E4 := hE3_E4 (hE12_E3 heA12)
            have heB4 : eB ∈ E4 := hE3_E4 (hE12_E3 heB12)
            have hrA : r4 eA < 3 := by
              rw [hr4_eq _ (hE12_E3 heA12), hr3_eq _ heA12]; exact (hr12_bd _ heA12).2
            have hrB : r4 eB < 3 := by
              rw [hr4_eq _ (hE12_E3 heB12), hr3_eq _ heB12]; exact (hr12_bd _ heB12).2
            have hsub2 : ({eA, eB} : Finset (Fin n × Fin n)) ⊆ E4.filter (fun e => e.2 = y ∧ r4 e < 3) := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨heA4, rfl, hrA⟩
              · exact Finset.mem_filter.mpr ⟨heB4, rfl, hrB⟩
            have h2le : 2 ≤ (E4.filter (fun e => e.2 = y ∧ r4 e < 3)).card :=
              (Finset.card_pair hneAB).symm ▸ Finset.card_le_card hsub2
            split_ifs <;> omega)
    hI₀_ex hcU_all hveq hgalvin_mt hranksum hright_sort

/-- Direct `D_b <= 3` corollary (`B_{>=4} = empty`, ARBITRARY `|B_3|`, `4 <= u <= |b|`):
Closes EVERY `D_b <= 3` large-block space (`chi(LU \ I_0) <= n - 1`) whenever `C_1 /\ C_2` hold.
In particular closes `U_{<=2} = empty` unconditionally even when `B_3 = b`! -/
theorem color_of_db3_C3_cover {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu4 : 4 ≤ (Finset.univ \ b).card)
    (hdb3 : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card ≤ 3)
    (hC1 :
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
      Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card)
    (hC2 :
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let B₂ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 2)
      let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
      let U2 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 2)
      (Ule1.card = 0 ∧ U2.card ≤ 3 * B₀.card) ∨
        2 * Ule1.card + U2.card + 4 ≤ 3 * B₀.card + 2 * B₁.card + B₂.card)
    (hI₀_ex : ∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ Finset.univ \ b,
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2))
    (hcU_all : ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hveq : ∀ (E : Finset (Fin n × Fin n)) (D : ℕ),
      1 ≤ D →
      (∀ a : Fin n, (E.filter (fun e => e.1 = a)).card ≤ D) →
      ∃ c : E → Fin D,
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
        (∀ y : Fin n, ∀ γ : Fin D,
          (E.filter (fun e => e.2 = y)).card / D ≤
            (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ∧
          (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ≤
            (E.filter (fun e => e.2 = y)).card / D + 1))
    (hgalvin_mt : ∀ (H : Finset (Fin n × Fin n)) (m : ℕ)
      (List : Fin n × Fin n → Finset (Fin (n - 1))),
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ m) →
      (∀ e ∈ H, max m ((H.filter (fun e' => e'.2 = e.2)).card + 1) ≤ (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hranksum : ∀ (H : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ H, rL e + rR e < (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hright_sort : ∀ (H : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (H.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ H, rL e + rR e < B e)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine color_of_Bge4_le_gap_and_C3 L b hb hsize hlin hcov h2b hu4 ?_ hC1 hC2
    hI₀_ex hcU_all hveq hgalvin_mt hranksum hright_sort
  intro U LU Bge4 G y _
  have hemp : (G.filter (fun p => p.1 ∈ Bge4)).filter (fun p => p.2 = y) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hx := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h3 : (LU.filter (fun a => p.1 ∈ a)).card ≤ 3 := hdb3 p.1 hx.1
    have h4 := hx.2
    omega
  rw [hemp, Finset.card_empty]
  exact Nat.zero_le _

end E19H1Db3ShiftedRank

namespace E19UlowHall

/-- Exact degree bound `deg_G(x) + 2 * deg_{LU}(x) ≤ |U|` for every `x ∈ b`. -/
lemma deg_G_add_two_mul_deg_LU_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {x : Fin n} (hxb : x ∈ b) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    (G.filter (fun p => p.1 = x)).card + 2 * (LU.filter (fun a => x ∈ a)).card ≤ U.card := by
  intro U LU G
  let Sx := LU.filter (fun a => x ∈ a)
  let Gy := (G.filter (fun p => p.1 = x)).image Prod.snd
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_bU : ∀ y ∈ U, x ≠ y := fun y hy h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hy)
  have hpw : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
    intro a₁ h₁ a₂ h₂ hne
    change Disjoint (a₁ ∩ U) (a₂ ∩ U)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have ha1L : a₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
    have ha2L : a₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
    have hx1 : x ∈ a₁ := (Finset.mem_filter.mp h₁).2
    have hx2 : x ∈ a₂ := (Finset.mem_filter.mp h₂).2
    have hyU : y ∈ U := (Finset.mem_inter.mp hy1).2
    have hsub : ({x, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (hne_bU y hyU)] at h2
    have := hlin a₁ ha1L a₂ ha2L hne; omega
  have hdisj_G : Disjoint Gy (Sx.biUnion (fun a => a ∩ U)) := by
    rw [Finset.disjoint_left]
    intro y hyG hyU_bi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hyG
    obtain ⟨a, haSx, hyaU⟩ := Finset.mem_biUnion.mp hyU_bi
    have hpG := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hpx : p.1 = x := (Finset.mem_filter.mp hp).2
    have hp2U : p.2 ∈ U := (Finset.mem_product.mp hpG.1).2
    have hpairL : ({x, p.2} : Finset (Fin n)) ∈ L := hpx ▸ hpG.2
    have haLU := (Finset.mem_filter.mp haSx).1
    have hxa : x ∈ a := (Finset.mem_filter.mp haSx).2
    have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp haLU).1
    have ha2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    have hne : ({x, p.2} : Finset (Fin n)) ≠ a := by
      intro heq
      have h1 : (({x, p.2} : Finset (Fin n)) ∩ U).card ≤ 1 := by
        have : ({x, p.2} : Finset (Fin n)) ∩ U ⊆ {p.2} := by
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
          rcases hz'.1 with rfl | rfl
          · exact (Finset.disjoint_left.mp hbu_disj hxb hz'.2).elim
          · rfl
        exact (Finset.card_le_card this).trans (by simp)
      rw [heq] at h1; omega
    have hsub : ({x, p.2} : Finset (Fin n)) ⊆ ({x, p.2} : Finset (Fin n)) ∩ a := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, hxa⟩
      · exact Finset.mem_inter.mpr ⟨by simp, (Finset.mem_inter.mp hyaU).1⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (hne_bU p.2 hp2U)] at h2
    have := hlin _ hpairL a haL hne; omega
  have hGy_card : Gy.card = (G.filter (fun p => p.1 = x)).card := by
    apply Finset.card_image_of_injOn
    intro p₁ h₁ p₂ h₂ heq
    exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
  have hbi_ge : 2 * Sx.card ≤ (Sx.biUnion (fun a => a ∩ U)).card := by
    rw [Finset.card_biUnion hpw]
    calc 2 * Sx.card = ∑ _a ∈ Sx, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ Sx, (a ∩ U).card := Finset.sum_le_sum fun a ha =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hunion_sub : Gy ∪ Sx.biUnion (fun a => a ∩ U) ⊆ U := by
    refine Finset.union_subset ?_ ?_
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    · intro y hy
      obtain ⟨_, _, hy2⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_inter.mp hy2).2
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_G, hGy_card] at hle
  have hSx_eq : Sx.card = (LU.filter (fun a => x ∈ a)).card := rfl
  omega

/-- Exact identity `deg_G(y) + deg_{LU_b}(y) = |b|` for every `y ∈ U` in a complete linear space. -/
lemma deg_G_add_deg_LUb_eq {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hyU : y ∈ Finset.univ \ b) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    (G.filter (fun p => p.2 = y)).card +
      (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = b.card := by
  intro U LU G
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_bU : ∀ x ∈ b, x ≠ y := fun x hx h => Finset.disjoint_left.mp hbu_disj hx (h ▸ hyU)
  let Gx := (G.filter (fun p => p.2 = y)).image Prod.fst
  let Ty := LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  have hGx_card : Gx.card = (G.filter (fun p => p.2 = y)).card := by
    apply Finset.card_image_of_injOn
    intro p₁ h₁ p₂ h₂ heq
    exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  have hpw : (Ty : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ b) := by
    intro a₁ h₁ a₂ h₂ hne
    change Disjoint (a₁ ∩ b) (a₂ ∩ b)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have ha1L : a₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
    have ha2L : a₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
    have hy1 : y ∈ a₁ := (Finset.mem_filter.mp h₁).2.1
    have hy2 : y ∈ a₂ := (Finset.mem_filter.mp h₂).2.1
    have hxb : x ∈ b := (Finset.mem_inter.mp hx1).2
    have hsub : ({x, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx2).1⟩
      · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (hne_bU x hxb)] at h2
    have := hlin a₁ ha1L a₂ ha2L hne; omega
  have hTy_card : (Ty.biUnion (fun a => a ∩ b)).card = Ty.card := by
    rw [Finset.card_biUnion hpw]
    calc ∑ a ∈ Ty, (a ∩ b).card = ∑ _a ∈ Ty, 1 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_filter.mp ha
          have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha'.1).1
          have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp ha'.1).1).1
          have hle1 : (a ∩ b).card ≤ 1 := hlin a haL b hb hab
          have hge1 : 1 ≤ (a ∩ b).card := Finset.card_pos.mpr ha'.2.2
          omega
      _ = Ty.card := by simp
  have hdisj : Disjoint Gx (Ty.biUnion (fun a => a ∩ b)) := by
    rw [Finset.disjoint_left]
    intro x hxG hxT
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxG
    obtain ⟨a, haTy, hxab⟩ := Finset.mem_biUnion.mp hxT
    have hpG := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hpy : p.2 = y := (Finset.mem_filter.mp hp).2
    have hxb : p.1 ∈ b := (Finset.mem_product.mp hpG.1).1
    have hpairL : ({p.1, y} : Finset (Fin n)) ∈ L := hpy ▸ hpG.2
    have haTy' := Finset.mem_filter.mp haTy
    have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp haTy'.1).1
    have ha2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haTy'.1).2
    have hne : ({p.1, y} : Finset (Fin n)) ≠ a := by
      intro heq
      have h1 : (({p.1, y} : Finset (Fin n)) ∩ U).card ≤ 1 := by
        have : ({p.1, y} : Finset (Fin n)) ∩ U ⊆ {y} := by
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
          rcases hz'.1 with rfl | rfl
          · exact (Finset.disjoint_left.mp hbu_disj hxb hz'.2).elim
          · rfl
        exact (Finset.card_le_card this).trans (by simp)
      rw [heq] at h1; omega
    have hsub : ({p.1, y} : Finset (Fin n)) ⊆ ({p.1, y} : Finset (Fin n)) ∩ a := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, (Finset.mem_inter.mp hxab).1⟩
      · exact Finset.mem_inter.mpr ⟨by simp, haTy'.2.1⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (hne_bU p.1 hxb)] at h2
    have := hlin _ hpairL a haL hne; omega
  have hunion : Gx ∪ Ty.biUnion (fun a => a ∩ b) = b := by
    apply Finset.Subset.antisymm
    · refine Finset.union_subset ?_ ?_
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      · intro x hx
        obtain ⟨_, _, hxab⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_inter.mp hxab).2
    · intro x hxb
      obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_bU x hxb)
      have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
      by_cases he2 : 2 ≤ (e ∩ U).card
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, he2⟩,
          hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩
      · have hle1U : (e ∩ U).card ≤ 1 := by omega
        have hle1b : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
        have hsum : (e ∩ b).card + (e ∩ U).card = e.card := by
          have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
            Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
          have hu : (e ∩ b) ∪ (e ∩ U) = e := by
            ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hcard_e : e.card = 2 := by
          have := Finset.card_le_card hsub2
          rw [Finset.card_pair (hne_bU x hxb)] at this
          omega
        have he_eq : e = {x, y} :=
          (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_e, Finset.card_pair (hne_bU x hxb)])).symm
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, he_eq ▸ heL⟩, rfl⟩
  have := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hGx_card, hTy_card] at this
  exact this

/-- Every color `c` used in a proper coloring of `LU'` covers at most `|U| / 2` vertices of `b`. -/
lemma card_b_cov_le_u_div_two {n q : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {LU' : Finset (Finset (Fin n))}
    (hLU'_sub : LU' ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (cU : LU' → Fin q)
    (hcU : ∀ A B : LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (γ : Fin q) :
    (b.filter (fun x => γ ∈ (LU'.attach.filter (fun A => x ∈ A.1)).image cU)).card ≤
      (Finset.univ \ b).card / 2 := by
  let U := Finset.univ \ b
  let Bc := b.filter (fun x => γ ∈ (LU'.attach.filter (fun A => x ∈ A.1)).image cU)
  let Mc := LU'.attach.filter (fun A => cU A = γ ∧ (A.1 ∩ b).Nonempty)
  -- Injection Bc -> Mc: each x in Bc picks its unique block A in Mc containing x
  have hinj : Bc.card ≤ Mc.card := by
    have hex : ∀ x ∈ Bc, ∃ A ∈ Mc, x ∈ A.1 := by
      intro x hx
      have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
      obtain ⟨A, hA, hAc⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
      have hxA : x ∈ A.1 := (Finset.mem_filter.mp hA).2
      exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hAc, ⟨x, Finset.mem_inter.mpr ⟨hxA, hxb⟩⟩⟩, hxA⟩
    let pick : Fin n → Finset (Fin n) := fun x =>
      if h : x ∈ Bc then (Classical.choose (hex x h)).1 else ∅
    have hmap : Bc.image pick ⊆ Mc.image Subtype.val := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      dsimp only [pick]; rw [dif_pos hx]
      exact Finset.mem_image.mpr ⟨Classical.choose (hex x hx), (Classical.choose_spec (hex x hx)).1, rfl⟩
    have hpick_inj : Set.InjOn pick Bc := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ Bc := Finset.mem_coe.mp hx₁
      have hx₂' : x₂ ∈ Bc := Finset.mem_coe.mp hx₂
      dsimp only [pick] at heq
      rw [dif_pos hx₁', dif_pos hx₂'] at heq
      set A₁ := Classical.choose (hex x₁ hx₁')
      set A₂ := Classical.choose (hex x₂ hx₂')
      have hx1A : x₁ ∈ A₁.1 := (Classical.choose_spec (hex x₁ hx₁')).2
      have hx2A : x₂ ∈ A₁.1 := heq ▸ (Classical.choose_spec (hex x₂ hx₂')).2
      have hA1_LU := hLU'_sub A₁.2
      have hA1L : A₁.1 ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp hA1_LU).1
      have hA1b : A₁.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp hA1_LU).1).1
      have hle1 : (A₁.1 ∩ b).card ≤ 1 := hlin A₁.1 hA1L b hb hA1b
      exact Finset.card_le_one.mp hle1
        x₁ (Finset.mem_inter.mpr ⟨hx1A, (Finset.mem_filter.mp hx₁').1⟩)
        x₂ (Finset.mem_inter.mpr ⟨hx2A, (Finset.mem_filter.mp hx₂').1⟩)
    calc Bc.card = (Bc.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
      _ ≤ (Mc.image Subtype.val).card := Finset.card_le_card hmap
      _ ≤ Mc.card := Finset.card_image_le
  -- Blocks in Mc have pairwise-disjoint U-traces of size >= 2
  have hpw : (Mc : Set LU').PairwiseDisjoint (fun A => A.1 ∩ U) := by
    intro A₁ h₁ A₂ h₂ hne
    change Disjoint (A₁.1 ∩ U) (A₂.1 ∩ U)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hc1 : cU A₁ = γ := (Finset.mem_filter.mp h₁).2.1
    have hc2 : cU A₂ = γ := (Finset.mem_filter.mp h₂).2.1
    exact hcU A₁ A₂ hne ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩⟩
      (hc1.trans hc2.symm)
  have h2Mc : 2 * Mc.card ≤ U.card := by
    calc 2 * Mc.card = ∑ _A ∈ Mc, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Mc, (A.1 ∩ U).card := Finset.sum_le_sum fun A _ =>
          (Finset.mem_filter.mp (hLU'_sub A.2)).2
      _ = (Mc.biUnion (fun A => A.1 ∩ U)).card := (Finset.card_biUnion hpw).symm
      _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  have hBc_eq : Bc.card = (b.filter (fun x => γ ∈ (LU'.attach.filter (fun A => x ∈ A.1)).image cU)).card := rfl
  have hU_eq : U.card = (Finset.univ \ b).card := rfl
  omega

/-- Single-star Hall coloring lemma: given `N ⊆ b`, available palette `C ⊆ Fin m`, and forbidden
color sets `F : Fin n → Finset (Fin m)` with `∀ x ∈ N, (F x).card ≤ dmax`,
`∀ γ ∈ C, (N.filter (fun x => γ ∈ F x)).card ≤ covMax`, `N.card + 1 ≤ C.card`, and
`covMax + dmax < C.card`, there exists an injective map `f : N → Fin m` with `f x ∈ C \ F x`. -/
lemma hall_star_coloring {n m : ℕ} (N : Finset (Fin n)) (C : Finset (Fin m))
    (F : Fin n → Finset (Fin m)) (dmax covMax : ℕ)
    (hdmax : ∀ x ∈ N, (F x).card ≤ dmax)
    (hcovMax : ∀ γ ∈ C, (N.filter (fun x => γ ∈ F x)).card ≤ covMax)
    (hNC : N.card + 1 ≤ C.card)
    (hgap : covMax + dmax < C.card) :
    ∃ f : Fin n → Fin m,
      (∀ x ∈ N, f x ∈ C ∧ f x ∉ F x) ∧
      (∀ x₁ ∈ N, ∀ x₂ ∈ N, x₁ ≠ x₂ → f x₁ ≠ f x₂) := by
  let t : N → Finset (Fin m) := fun x => C \ F x.1
  have hhall : ∀ s : Finset N, s.card ≤ (s.biUnion t).card := by
    intro s
    let A : Finset (Fin n) := s.image Subtype.val
    have hAN : A ⊆ N := fun x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
    have hAs : A.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    by_cases hA0 : s.card = 0
    · omega
    · by_cases hsmall : s.card + dmax ≤ C.card
      · obtain ⟨x₀, hx₀s⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        have hsub : t x₀ ⊆ s.biUnion t := Finset.subset_biUnion_of_mem t hx₀s
        have ht_ge : C.card - dmax ≤ (t x₀).card := by
          have h1 := Finset.card_sdiff_add_card_inter C (F x₀.1)
          have h2 : (C ∩ F x₀.1).card ≤ (F x₀.1).card := Finset.card_le_card Finset.inter_subset_right
          have h3 := hdmax x₀.1 x₀.2
          dsimp only [t]; omega
        have := Finset.card_le_card hsub
        omega
      · have hbi_eq : s.biUnion t = C := by
          apply Finset.Subset.antisymm
          · exact Finset.biUnion_subset.mpr fun _ _ => Finset.sdiff_subset
          · intro γ hγC
            have hlt : (A.filter (fun x => γ ∈ F x)).card < A.card := by
              have hle1 : (A.filter (fun x => γ ∈ F x)).card ≤ (N.filter (fun x => γ ∈ F x)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ hAN)
              have hle2 := hcovMax γ hγC
              omega
            have hne : (A.filter (fun x => γ ∉ F x)).Nonempty := by
              have hsum : (A.filter (fun x => γ ∈ F x)).card + (A.filter (fun x => γ ∉ F x)).card = A.card := by
                have hd : Disjoint (A.filter (fun x => γ ∈ F x)) (A.filter (fun x => γ ∉ F x)) :=
                  Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
                rw [← Finset.card_union_of_disjoint hd]
                congr 1; ext x; by_cases h : γ ∈ F x <;> simp [h]
              exact Finset.card_pos.mp (by omega)
            obtain ⟨x, hx⟩ := hne
            have hx' := Finset.mem_filter.mp hx
            obtain ⟨y, hys, rfl⟩ := Finset.mem_image.mp hx'.1
            exact Finset.mem_biUnion.mpr ⟨y, hys, Finset.mem_sdiff.mpr ⟨hγC, hx'.2⟩⟩
        rw [hbi_eq]
        have := Finset.card_le_card hAN
        omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  have hm_pos : 0 < m := by
    have hle : C.card ≤ m := by
      have := Finset.card_le_univ C
      rwa [Fintype.card_fin] at this
    omega
  refine ⟨fun x => if h : x ∈ N then f ⟨x, h⟩ else ⟨0, hm_pos⟩, ?_, ?_⟩
  · intro x hx
    dsimp only; rw [dif_pos hx]
    exact Finset.mem_sdiff.mp (hfmem ⟨x, hx⟩)
  · intro x₁ h₁ x₂ h₂ hne heq
    dsimp only at heq; rw [dif_pos h₁, dif_pos h₂] at heq
    exact hne (Subtype.mk.inj (hfinj heq))

/-- Sequential Hall coloring of all stars in `S ⊆ U` inside `G`. -/
lemma color_stars_hall_seq {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
    {I₀ : Finset (Finset (Fin n))}
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hI₀_deg : ∀ y ∈ Finset.univ \ b,
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2)
    (cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1))
    (hcU : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (r : ℕ)
    (hr : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card ≤ r)
    (S : Finset (Fin n)) (hSU : S ⊆ Finset.univ \ b)
    (hgap : S.card = 0 ∨ (Finset.univ \ b).card / 2 + r + 2 * S.card ≤ b.card + 1) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let LU' := LU \ I₀
    let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    let GS := G.filter (fun p => p.2 ∈ S)
    let forbAt : Fin n → Finset (Fin (n - 1)) := fun v =>
      (LU'.attach.filter (fun A => v ∈ A.1)).image cU
    ∃ fS : Fin n × Fin n → Fin (n - 1),
      (∀ p ∈ GS, fS p ∉ forbAt p.1 ∧ fS p ∉ forbAt p.2) ∧
      (∀ p₁ ∈ GS, ∀ p₂ ∈ GS, p₁ ≠ p₂ → (p₁.1 = p₂.1 ∨ p₁.2 = p₂.2) → fS p₁ ≠ fS p₂) := by
  intro U LU LU' G GS forbAt
  have hbu : b.card + U.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U]; omega
  -- Helper bounds on forbAt
  have hforb_le : ∀ v, (forbAt v).card ≤ (LU'.filter (fun a => v ∈ a)).card := by
    intro v
    calc (forbAt v).card ≤ (LU'.attach.filter (fun A => v ∈ A.1)).card := Finset.card_image_le
      _ = (LU'.filter (fun a => v ∈ a)).card := by
          apply Finset.card_bij (fun A _ => A.1)
          · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
          · intro A₁ _ A₂ _ h; exact Subtype.ext h
          · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
  have hforb_x : ∀ x ∈ b, (forbAt x).card ≤ r := fun x hx =>
    (hforb_le x).trans ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hr x hx))
  have hforb_y_all : ∀ y ∈ U, (forbAt y).card ≤ U.card - 1 := by
    intro y hy
    refine (hforb_le y).trans ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans ?_)
    let Sy := LU.filter (fun a => y ∈ a)
    have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
      intro e₁ h₁ e₂ h₂ hne
      change Disjoint ((e₁ ∩ U).erase y) ((e₂ ∩ U).erase y)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h₁' := Finset.mem_filter.mp h₁
      have h₂' := Finset.mem_filter.mp h₂
      have he₁L : e₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp h₁'.1).1
      have he₂L : e₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp h₂'.1).1
      have hz1' := Finset.mem_erase.mp hz1
      have hz2' := Finset.mem_erase.mp hz2
      have hsub : ({y, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h₁'.2, h₂'.2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1'.2).1, (Finset.mem_inter.mp hz2'.2).1⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hz1'.1.symm] at h2
      have := hlin e₁ he₁L e₂ he₂L hne; omega
    have hsub : Sy.biUnion (fun e => (e ∩ U).erase y) ⊆ U.erase y := by
      intro z hz
      obtain ⟨e, _, hze⟩ := Finset.mem_biUnion.mp hz
      have h' := Finset.mem_erase.mp hze
      exact Finset.mem_erase.mpr ⟨h'.1, (Finset.mem_inter.mp h'.2).2⟩
    calc Sy.card = ∑ _e ∈ Sy, 1 := by simp
      _ ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := by
          refine Finset.sum_le_sum fun e he => ?_
          have h' := Finset.mem_filter.mp he
          have h2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp h'.1).2
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨h'.2, hy⟩)]; omega
      _ = (Sy.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (U.erase y).card := Finset.card_le_card hsub
      _ = U.card - 1 := Finset.card_erase_of_mem hy
  have hforb_y_dy0 : ∀ y ∈ U, (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 →
      (forbAt y).card ≤ U.card - 2 := by
    intro y hyU hdy0
    have hemp : LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) = ∅ := Finset.card_eq_zero.mp hdy0
    have hsub_disj : LU'.filter (fun a => y ∈ a) ⊆ LU'.filter (fun a => Disjoint a b ∧ y ∈ a) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨ha'.1, ?_, ha'.2⟩
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hmem : a ∈ LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha'.1).1, ha'.2, Finset.nonempty_iff_ne_empty.mpr hne⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    exact (hforb_le y).trans ((Finset.card_le_card hsub_disj).trans (hI₀_deg y hyU))
  -- Induct on S' ⊆ S
  have hmain : ∀ S' : Finset (Fin n), S' ⊆ S →
      ∃ fS' : Fin n × Fin n → Fin (n - 1),
        (∀ p ∈ G.filter (fun p => p.2 ∈ S'), fS' p ∉ forbAt p.1 ∧ fS' p ∉ forbAt p.2) ∧
        (∀ p₁ ∈ G.filter (fun p => p.2 ∈ S'), ∀ p₂ ∈ G.filter (fun p => p.2 ∈ S'),
          p₁ ≠ p₂ → (p₁.1 = p₂.1 ∨ p₁.2 = p₂.2) → fS' p₁ ≠ fS' p₂) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty =>
      intro _
      have hu2' : 2 ≤ U.card := hu2
      exact ⟨fun _ => ⟨0, by omega⟩,
        fun p hp => (Finset.notMem_empty _ (Finset.mem_filter.mp hp).2).elim,
        fun p₁ h₁ => (Finset.notMem_empty _ (Finset.mem_filter.mp h₁).2).elim⟩
    | @insert y T hyT ih =>
      intro hsub
      have hTS : T ⊆ S := (Finset.subset_insert y T).trans hsub
      obtain ⟨fT, hfT_forb, hfT_prop⟩ := ih hTS
      have hyS : y ∈ S := hsub (Finset.mem_insert_self y T)
      have hyU : y ∈ U := hSU hyS
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨y, hyS⟩
      have hgap' : U.card / 2 + r + 2 * S.card ≤ b.card + 1 := hgap.resolve_left (by omega)
      have hT_lt : T.card + 1 ≤ S.card := by
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hyT] at this
        omega
      let GT := G.filter (fun p => p.2 ∈ T)
      let Ny := (G.filter (fun p => p.2 = y)).image Prod.fst
      have hNy_sub_b : Ny ⊆ b := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      have hNy_iff : ∀ x, x ∈ Ny ↔ (x, y) ∈ G := by
        intro x
        constructor
        · intro hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          have hpy : p.2 = y := (Finset.mem_filter.mp hp).2
          have hpG : p ∈ G := (Finset.mem_filter.mp hp).1
          rwa [← hpy]
        · intro hxy
          exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxy, rfl⟩, rfl⟩
      have hNy_card : Ny.card = (G.filter (fun p => p.2 = y)).card := by
        apply Finset.card_image_of_injOn
        intro p₁ h₁ p₂ h₂ heq
        exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      let Cy : Finset (Fin (n - 1)) := Finset.univ \ forbAt y
      have hdy_eq : (G.filter (fun p => p.2 = y)).card +
          (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = b.card :=
        deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
      have hCy_card : Cy.card = (n - 1) - (forbAt y).card := by
        dsimp only [Cy]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hCy_ge_b : b.card ≤ Cy.card := by
        have h1 := hforb_y_all y hyU
        have hu1 : 1 ≤ U.card := Finset.card_pos.mpr ⟨y, hyU⟩
        omega
      have hNy_lt_Cy : Ny.card + 1 ≤ Cy.card := by
        have hu2' : 2 ≤ U.card := hu2
        by_cases hdy0 : (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0
        · have hfy := hforb_y_dy0 y hyU hdy0
          omega
        · have hfy := hforb_y_all y hyU
          omega
      let usedPrev : Fin n → Finset (Fin (n - 1)) := fun x =>
        (GT.filter (fun p => p.1 = x)).image fT
      let Fx : Fin n → Finset (Fin (n - 1)) := fun x => forbAt x ∪ usedPrev x
      have hFx_le : ∀ x ∈ Ny, (Fx x).card ≤ r + T.card := by
        intro x hx
        have hxb : x ∈ b := hNy_sub_b hx
        have h1 := hforb_x x hxb
        have h2 : (usedPrev x).card ≤ T.card := by
          calc (usedPrev x).card ≤ (GT.filter (fun p => p.1 = x)).card := Finset.card_image_le
            _ = ((GT.filter (fun p => p.1 = x)).image Prod.snd).card := by
                symm; apply Finset.card_image_of_injOn
                intro p₁ h₁ p₂ h₂ heq
                exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
            _ ≤ T.card := Finset.card_le_card fun z hz => by
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
                exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
      have hcov_le : ∀ γ ∈ Cy, (Ny.filter (fun x => γ ∈ Fx x)).card ≤ U.card / 2 + T.card := by
        intro γ _
        have hsub_u : Ny.filter (fun x => γ ∈ Fx x) ⊆
            b.filter (fun x => γ ∈ forbAt x) ∪
            (GT.filter (fun p => fT p = γ)).image Prod.fst := by
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          rcases Finset.mem_union.mp hx'.2 with hf | hu
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hNy_sub_b hx'.1, hf⟩)
          · obtain ⟨p, hp, hfp⟩ := Finset.mem_image.mp hu
            have hp' := Finset.mem_filter.mp hp
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨p, Finset.mem_filter.mpr ⟨hp'.1, hfp⟩, hp'.2⟩)
        have h1 : (b.filter (fun x => γ ∈ forbAt x)).card ≤ U.card / 2 :=
          card_b_cov_le_u_div_two L b hb hlin Finset.sdiff_subset cU hcU γ
        have h2 : ((GT.filter (fun p => fT p = γ)).image Prod.fst).card ≤ T.card := by
          calc ((GT.filter (fun p => fT p = γ)).image Prod.fst).card
              ≤ (GT.filter (fun p => fT p = γ)).card := Finset.card_image_le
            _ = ((GT.filter (fun p => fT p = γ)).image Prod.snd).card := by
                symm; apply Finset.card_image_of_injOn
                intro p₁ h₁ p₂ h₂ heq
                by_contra hne
                have h₁' := Finset.mem_filter.mp h₁
                have h₂' := Finset.mem_filter.mp h₂
                exact hfT_prop p₁ h₁'.1 p₂ h₂'.1 hne (Or.inr heq) (h₁'.2.trans h₂'.2.symm)
            _ ≤ T.card := Finset.card_le_card fun z hz => by
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
                exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact (Finset.card_le_card hsub_u).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
      have hgap_num : U.card / 2 + T.card + (r + T.card) < Cy.card := by
        have hU_eq : U.card = (Finset.univ \ b).card := rfl
        have hlt : U.card / 2 + T.card + (r + T.card) < b.card := by omega
        exact lt_of_lt_of_le hlt hCy_ge_b
      obtain ⟨fy, hfy_mem, hfy_inj⟩ := hall_star_coloring Ny Cy Fx (r + T.card) (U.card / 2 + T.card)
        hFx_le hcov_le hNy_lt_Cy hgap_num
      refine ⟨fun p => if p.2 = y then fy p.1 else fT p, ?_, ?_⟩
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        dsimp only
        by_cases hpy : p.2 = y
        · rw [if_pos hpy]
          have hpNy : p.1 ∈ Ny := (hNy_iff p.1).mpr (hpy ▸ hp'.1)
          have hmem := hfy_mem p.1 hpNy
          have hnotF : fy p.1 ∉ forbAt p.1 := fun h => hmem.2 (Finset.mem_union_left _ h)
          have hnotCy : fy p.1 ∉ forbAt y := (Finset.mem_sdiff.mp hmem.1).2
          exact ⟨hnotF, hpy ▸ hnotCy⟩
        · rw [if_neg hpy]
          have hpT : p ∈ GT := Finset.mem_filter.mpr ⟨hp'.1,
            (Finset.mem_insert.mp hp'.2).resolve_left hpy⟩
          exact hfT_forb p hpT
      · intro p₁ h₁ p₂ h₂ hne hshare
        have h₁' := Finset.mem_filter.mp h₁
        have h₂' := Finset.mem_filter.mp h₂
        dsimp only
        by_cases hy1 : p₁.2 = y <;> by_cases hy2 : p₂.2 = y
        · rw [if_pos hy1, if_pos hy2]
          have hxne : p₁.1 ≠ p₂.1 := fun hx => hne (Prod.ext hx (hy1.trans hy2.symm))
          exact hfy_inj p₁.1 ((hNy_iff p₁.1).mpr (hy1 ▸ h₁'.1))
            p₂.1 ((hNy_iff p₂.1).mpr (hy2 ▸ h₂'.1)) hxne
        · rw [if_pos hy1, if_neg hy2]
          have h12x : p₁.1 = p₂.1 := hshare.resolve_right (fun h => hy2 (h.symm.trans hy1))
          have hp2T : p₂ ∈ GT := Finset.mem_filter.mpr ⟨h₂'.1,
            (Finset.mem_insert.mp h₂'.2).resolve_left hy2⟩
          have hmem := hfy_mem p₁.1 ((hNy_iff p₁.1).mpr (hy1 ▸ h₁'.1))
          intro heq
          apply hmem.2
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p₂, ?_, heq.symm⟩)
          exact Finset.mem_filter.mpr ⟨hp2T, h12x.symm⟩
        · rw [if_neg hy1, if_pos hy2]
          have h12x : p₁.1 = p₂.1 := hshare.resolve_right (fun h => hy1 (h.trans hy2))
          have hp1T : p₁ ∈ GT := Finset.mem_filter.mpr ⟨h₁'.1,
            (Finset.mem_insert.mp h₁'.2).resolve_left hy1⟩
          have hmem := hfy_mem p₂.1 ((hNy_iff p₂.1).mpr (hy2 ▸ h₂'.1))
          intro heq
          apply hmem.2
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p₁, ?_, heq⟩)
          exact Finset.mem_filter.mpr ⟨hp1T, h12x⟩
        · rw [if_neg hy1, if_neg hy2]
          have hp1T : p₁ ∈ GT := Finset.mem_filter.mpr ⟨h₁'.1, (Finset.mem_insert.mp h₁'.2).resolve_left hy1⟩
          have hp2T : p₂ ∈ GT := Finset.mem_filter.mpr ⟨h₂'.1, (Finset.mem_insert.mp h₂'.2).resolve_left hy2⟩
          exact hfT_prop p₁ hp1T p₂ hp2T hne hshare
  exact hmain S (Finset.Subset.refl _)

set_option maxHeartbeats 400000 in
/-- Main `U_low` sequential Hall peeling + Multi-Tier Galvin closure theorem for ARBITRARY `D_b = r`:
given any `S ⊆ U` (`s = |S|`) with `∀ y ∈ U \ S, r + s ≤ d_y` and `s = 0 ∨ u / 2 + r + 2 * s ≤ |b| + 1`,
every `(n - 1)`-coloring of `LU \ I₀` extends to a proper `n`-coloring of `L`! -/
theorem color_of_Ulow_hall_peel {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hLUb_ne : ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty)
    (r : ℕ)
    (hr : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card ≤ r)
    (S : Finset (Fin n)) (hSU : S ⊆ Finset.univ \ b)
    (hdy_hi : ∀ y ∈ (Finset.univ \ b) \ S,
      r + S.card ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card)
    (hgap : S.card = 0 ∨ (Finset.univ \ b).card / 2 + r + 2 * S.card ≤ b.card + 1)
    (hI₀_ex : ∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ Finset.univ \ b,
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2))
    (hcU_all : ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hmultitier : ∀ (G : Finset (Fin n × Fin n)) (m : ℕ) (Bact : Finset (Fin n)),
      (∀ a, (G.filter (fun e => e.1 = a)).card ≤ m) →
      (∀ a ∈ Bact, (G.filter (fun e => e.1 = a)).card + 1 ≤ m) →
      ∀ (List : Fin n × Fin n → Finset (Fin (n - 1))),
      (∀ e ∈ G, max m ((G.filter (fun e' => e'.2 = e.2)).card + 1) - (if e.1 ∈ Bact then 1 else 0) ≤
        (List e).card) →
      ∃ f : G → Fin (n - 1),
        (∀ e : G, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  have hbu : b.card + U.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U]; omega
  have hu2 : 2 ≤ U.card := by
    obtain ⟨a, ha, _⟩ := hLUb_ne
    have h1 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp ha).2
    have h2 : (a ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hn_pos : 1 ≤ n := by omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  obtain ⟨I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hI₀_deg⟩ := hI₀_ex
  let LU' := LU \ I₀
  obtain ⟨cU, hcU⟩ := hcU_all I₀ hI₀_sub
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let GS : Finset (Fin n × Fin n) := G.filter (fun p => p.2 ∈ S)
  let GT : Finset (Fin n × Fin n) := G \ GS
  have hGS_sub : GS ⊆ G := Finset.filter_subset _ _
  have hGT_sub : GT ⊆ G := Finset.sdiff_subset
  let forbAt : Fin n → Finset (Fin (n - 1)) := fun v =>
    (LU'.attach.filter (fun A => v ∈ A.1)).image cU
  have hforb_le : ∀ v, (forbAt v).card ≤ (LU'.filter (fun a => v ∈ a)).card := by
    intro v
    calc (forbAt v).card ≤ (LU'.attach.filter (fun A => v ∈ A.1)).card := Finset.card_image_le
      _ = (LU'.filter (fun a => v ∈ a)).card := by
          apply Finset.card_bij (fun A _ => A.1)
          · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
          · intro A₁ _ A₂ _ h; exact Subtype.ext h
          · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
  have hforb_x : ∀ x ∈ b, (forbAt x).card ≤ (LU.filter (fun a => x ∈ a)).card := fun x _ =>
    (hforb_le x).trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
  have hforb_y_all : ∀ y ∈ U, (forbAt y).card ≤ U.card - 1 := by
    intro y hy
    refine (hforb_le y).trans ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans ?_)
    let Sy := LU.filter (fun a => y ∈ a)
    have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
      intro e₁ h₁ e₂ h₂ hne
      change Disjoint ((e₁ ∩ U).erase y) ((e₂ ∩ U).erase y)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h₁' := Finset.mem_filter.mp h₁
      have h₂' := Finset.mem_filter.mp h₂
      have he₁L : e₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp h₁'.1).1
      have he₂L : e₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp h₂'.1).1
      have hz1' := Finset.mem_erase.mp hz1
      have hz2' := Finset.mem_erase.mp hz2
      have hsub : ({y, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h₁'.2, h₂'.2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1'.2).1, (Finset.mem_inter.mp hz2'.2).1⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hz1'.1.symm] at h2
      have := hlin e₁ he₁L e₂ he₂L hne; omega
    have hsub : Sy.biUnion (fun e => (e ∩ U).erase y) ⊆ U.erase y := by
      intro z hz
      obtain ⟨e, _, hze⟩ := Finset.mem_biUnion.mp hz
      have h' := Finset.mem_erase.mp hze
      exact Finset.mem_erase.mpr ⟨h'.1, (Finset.mem_inter.mp h'.2).2⟩
    calc Sy.card = ∑ _e ∈ Sy, 1 := by simp
      _ ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := by
          refine Finset.sum_le_sum fun e he => ?_
          have h' := Finset.mem_filter.mp he
          have h2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp h'.1).2
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨h'.2, hy⟩)]; omega
      _ = (Sy.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (U.erase y).card := Finset.card_le_card hsub
      _ = U.card - 1 := Finset.card_erase_of_mem hy
  obtain ⟨fS, hfS_forb, hfS_prop⟩ :=
    color_stars_hall_seq L b hb hlin hcov h2b hu2 hI₀_sub hI₀_deg cU hcU r hr S hSU hgap
  let GTT : Finset (Fin n × Fin n) := GT.image Prod.swap
  have hswap_in : ∀ q : Fin n × Fin n, q ∈ GTT ↔ q.swap ∈ GT := by
    intro q; simp only [GTT, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa using hp
    · intro h; exact ⟨q.swap, h, by simp⟩
  have hdeg_T1 : ∀ y, (GTT.filter (fun q => q.1 = y)).card = (GT.filter (fun p => p.2 = y)).card := by
    intro y
    apply Finset.card_bij (fun q _ => q.swap)
    · intro q hq; have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(hswap_in q).mp hq'.1, hq'.2⟩
    · intro q₁ _ q₂ _ h; exact Prod.swap_injective h
    · intro p hp; have hp' := Finset.mem_filter.mp hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨(hswap_in p.swap).mpr (by simpa using hp'.1), hp'.2⟩, by simp⟩
  have hdeg_T2 : ∀ x, (GTT.filter (fun q => q.2 = x)).card = (GT.filter (fun p => p.1 = x)).card := by
    intro x
    apply Finset.card_bij (fun q _ => q.swap)
    · intro q hq; have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(hswap_in q).mp hq'.1, hq'.2⟩
    · intro q₁ _ q₂ _ h; exact Prod.swap_injective h
    · intro p hp; have hp' := Finset.mem_filter.mp hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨(hswap_in p.swap).mpr (by simpa using hp'.1), hp'.2⟩, by simp⟩
  have hdeg_split_x : ∀ x, (GT.filter (fun p => p.1 = x)).card + (GS.filter (fun p => p.1 = x)).card =
      (G.filter (fun p => p.1 = x)).card := by
    intro x
    have hd : Disjoint (GT.filter (fun p => p.1 = x)) (GS.filter (fun p => p.1 = x)) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext p
    simp only [GT, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨hpG, _⟩, hx⟩ | ⟨hpS, hx⟩)
      · exact ⟨hpG, hx⟩
      · exact ⟨hGS_sub hpS, hx⟩
    · rintro ⟨hpG, hx⟩
      by_cases hS : p ∈ GS
      · exact Or.inr ⟨hS, hx⟩
      · exact Or.inl ⟨⟨hpG, hS⟩, hx⟩
  have hGS_degx_le : ∀ x, (GS.filter (fun p => p.1 = x)).card ≤ S.card := by
    intro x
    calc (GS.filter (fun p => p.1 = x)).card
        = ((GS.filter (fun p => p.1 = x)).image Prod.snd).card := by
            symm; apply Finset.card_image_of_injOn
            intro p₁ h₁ p₂ h₂ heq
            exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
      _ ≤ S.card := Finset.card_le_card fun z hz => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  let usedSAt : Fin n → Finset (Fin (n - 1)) := fun x =>
    (GS.filter (fun p => p.1 = x)).image fS
  let List1 : Fin n × Fin n → Finset (Fin (n - 1)) := fun q =>
    Finset.univ \ (forbAt q.1 ∪ forbAt q.2 ∪ usedSAt q.2)
  let mT := b.card - r - S.card + 1
  let Bact := U \ S
  have hdeg_Bact : ∀ y ∈ Bact, (GTT.filter (fun q => q.1 = y)).card + 1 ≤ mT := by
    intro y hy
    rw [hdeg_T1 y]
    have hyU : y ∈ U := (Finset.mem_sdiff.mp hy).1
    have hle : (GT.filter (fun p => p.2 = y)).card ≤ (G.filter (fun p => p.2 = y)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hGT_sub)
    have hdy_eq : (G.filter (fun p => p.2 = y)).card +
        (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = b.card :=
      deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
    have hdy_lo : r + S.card ≤ (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card := hdy_hi y hy
    dsimp only [mT]; omega
  have hdeg_all : ∀ y, (GTT.filter (fun q => q.1 = y)).card ≤ mT := by
    intro y
    by_cases hy : y ∈ Bact
    · have := hdeg_Bact y hy; omega
    · have hemp : GTT.filter (fun q => q.1 = y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hpGT : q.swap ∈ GT := (hswap_in q).mp hq'.1
        have hpG : q.swap ∈ G := hGT_sub hpGT
        have hyU : y ∈ U := hq'.2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2
        have hynS : y ∉ S := fun hyS => by
          have hq2 : q.swap.2 = y := hq'.2
          exact (Finset.mem_sdiff.mp hpGT).2 (Finset.mem_filter.mpr ⟨hpG, hq2.symm ▸ hyS⟩)
        exact hy (Finset.mem_sdiff.mpr ⟨hyU, hynS⟩)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨fT, hfT_L, hfT_prop⟩ := hmultitier GTT mT Bact hdeg_all hdeg_Bact List1
    (fun q hq => by
      have hpGT : q.swap ∈ GT := (hswap_in q).mp hq
      have hpG : q.swap ∈ G := hGT_sub hpGT
      have hxb : q.2 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).1
      have hyU : q.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2
      have hynS : q.1 ∉ S := fun h => (Finset.mem_sdiff.mp hpGT).2 (Finset.mem_filter.mpr ⟨hpG, h⟩)
      have hyBact : q.1 ∈ Bact := Finset.mem_sdiff.mpr ⟨hyU, hynS⟩
      rw [if_pos hyBact, hdeg_T2 q.2]
      have hdy_eq : (G.filter (fun p => p.2 = q.1)).card +
          (LU.filter (fun a => q.1 ∈ a ∧ (a ∩ b).Nonempty)).card = b.card :=
        deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
      have hdy_lo : r + S.card ≤ (LU.filter (fun a => q.1 ∈ a ∧ (a ∩ b).Nonempty)).card :=
        hdy_hi q.1 hyBact
      have hdeg_x : (G.filter (fun p => p.1 = q.2)).card + 2 * (LU.filter (fun a => q.2 ∈ a)).card ≤ U.card :=
        deg_G_add_two_mul_deg_LU_le L b hlin hxb
      have hsplit := hdeg_split_x q.2
      have hGS_le := hGS_degx_le q.2
      have hrx : (LU.filter (fun a => q.2 ∈ a)).card ≤ r := hr q.2 hxb
      have hfx := hforb_x q.2 hxb
      have hfy := hforb_y_all q.1 hyU
      have hused : (usedSAt q.2).card ≤ (GS.filter (fun p => p.1 = q.2)).card := Finset.card_image_le
      have hList_card : (n - 1) - (forbAt q.1).card - (forbAt q.2).card - (usedSAt q.2).card ≤ (List1 q).card := by
        have h1 : (List1 q).card = (n - 1) - (forbAt q.1 ∪ forbAt q.2 ∪ usedSAt q.2).card := by
          dsimp only [List1]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have h2 : (forbAt q.1 ∪ forbAt q.2 ∪ usedSAt q.2).card ≤
            (forbAt q.1).card + (forbAt q.2).card + (usedSAt q.2).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        omega
      dsimp only [mT]
      omega)
  let fG : G → Fin (n - 1) := fun e =>
    if h : e.1 ∈ GS then fS e.1
    else fT ⟨e.1.swap, (hswap_in e.1.swap).mpr (by rw [Prod.swap_swap]; exact Finset.mem_sdiff.mpr ⟨e.2, h⟩)⟩
  have hfG_forb : ∀ e : G, fG e ∉ forbAt e.1.1 ∧ fG e ∉ forbAt e.1.2 := by
    intro e; dsimp only [fG]
    by_cases h : e.1 ∈ GS
    · rw [dif_pos h]; exact hfS_forb e.1 h
    · rw [dif_neg h]
      have hmem := hfT_L ⟨e.1.swap, (hswap_in e.1.swap).mpr (by rw [Prod.swap_swap]; exact Finset.mem_sdiff.mpr ⟨e.2, h⟩)⟩
      have hnot := (Finset.mem_sdiff.mp hmem).2
      exact ⟨fun h1 => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h1)),
             fun h2 => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h2))⟩
  have hfG_prop : ∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → fG e₁ ≠ fG e₂ := by
    intro e₁ e₂ hne hshare; dsimp only [fG]
    by_cases h1 : e₁.1 ∈ GS <;> by_cases h2 : e₂.1 ∈ GS
    · rw [dif_pos h1, dif_pos h2]
      exact hfS_prop e₁.1 h1 e₂.1 h2 (fun h => hne (Subtype.ext h)) hshare
    · rw [dif_pos h1, dif_neg h2]
      intro heq
      have h1y : e₁.1.2 ∈ S := (Finset.mem_filter.mp h1).2
      have h2y : e₂.1.2 ∉ S := fun hy => h2 (Finset.mem_filter.mpr ⟨e₂.2, hy⟩)
      have h12x : e₁.1.1 = e₂.1.1 := hshare.resolve_right (fun h => h2y (h ▸ h1y))
      have hmem := hfT_L ⟨e₂.1.swap, (hswap_in e₂.1.swap).mpr (by rw [Prod.swap_swap]; exact Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩)⟩
      have hnot := (Finset.mem_sdiff.mp hmem).2
      apply hnot
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₁.1, ?_, heq⟩)
      exact Finset.mem_filter.mpr ⟨h1, h12x⟩
    · rw [dif_neg h1, dif_pos h2]
      intro heq
      have h2y : e₂.1.2 ∈ S := (Finset.mem_filter.mp h2).2
      have h1y : e₁.1.2 ∉ S := fun hy => h1 (Finset.mem_filter.mpr ⟨e₁.2, hy⟩)
      have h12x : e₁.1.1 = e₂.1.1 := hshare.resolve_right (fun h => h1y (h.symm ▸ h2y))
      have hmem := hfT_L ⟨e₁.1.swap, (hswap_in e₁.1.swap).mpr (by rw [Prod.swap_swap]; exact Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩)⟩
      have hnot := (Finset.mem_sdiff.mp hmem).2
      apply hnot
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₂.1, ?_, heq.symm⟩)
      exact Finset.mem_filter.mpr ⟨h2, h12x.symm⟩
    · rw [dif_neg h1, dif_neg h2]
      refine hfT_prop _ _ (fun h => hne (Subtype.ext (Prod.swap_injective (Subtype.mk.inj h)))) ?_
      rcases hshare with h | h
      · exact Or.inr h
      · exact Or.inl h
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ p ∈ G, a = ({p.1, p.2} : Finset (Fin n)) := by
    intro a ha hab haLU
    have hUle1 : (a ∩ U).card ≤ 1 := by
      by_contra hge2; exact haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, by omega⟩)
    have hble1 : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hsum : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    have hb1 : (a ∩ b).card = 1 := by omega
    have hU1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hU1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hxa : x ∈ a := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    have hya : y ∈ a := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).1
    have heq : a = ({x, y} : Finset (Fin n)) := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair (hne_bU x hxb y hyU)]; omega)).symm
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, heq ▸ ha⟩, heq⟩
  let topColor : Fin n := ⟨n - 1, by omega⟩
  let liftC : Fin (n - 1) → Fin n := fun c => ⟨c.val, by omega⟩
  have hlift_ne_top : ∀ c : Fin (n - 1), liftC c ≠ topColor := fun c h => by
    have hval : (liftC c).val = topColor.val := congrArg Fin.val h
    have := c.isLt; dsimp only [liftC, topColor] at hval; omega
  have hlift_inj : Function.Injective liftC := fun c₁ c₂ h =>
    Fin.ext (congrArg (fun x : Fin n => x.val) h)
  let col : L → Fin n := fun A =>
    if h1 : A.1 = b ∨ A.1 ∈ I₀ then topColor
    else if h2 : A.1 ∈ LU' then liftC (cU ⟨A.1, h2⟩)
    else
      have hGex : ∃ p ∈ G, A.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass A.1 A.2 (fun hb' => h1 (Or.inl hb'))
          (fun hLU => h2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => h1 (Or.inr hI)⟩))
      liftC (fG ⟨Classical.choose hGex, (Classical.choose_spec hGex).1⟩)
  refine ⟨col, fun A B hne hmeet => ?_⟩
  dsimp only [col]
  by_cases hA1 : A.1 = b ∨ A.1 ∈ I₀ <;> by_cases hB1 : B.1 = b ∨ B.1 ∈ I₀
  · exfalso
    rcases hA1 with rfl | hAI <;> rcases hB1 with hBb | hBI
    · exact hne (Subtype.ext hBb.symm)
    · obtain ⟨v, hv⟩ := hmeet
      exact Finset.disjoint_left.mp (hI₀_disj_b B.1 hBI) (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1
    · obtain ⟨v, hv⟩ := hmeet
      exact Finset.disjoint_left.mp (hI₀_disj_b A.1 hAI) (Finset.mem_inter.mp hv).1 (hBb ▸ (Finset.mem_inter.mp hv).2)
    · obtain ⟨v, hv⟩ := hmeet
      exact Finset.disjoint_left.mp (hI₀_pw A.1 hAI B.1 hBI (fun h => hne (Subtype.ext h)))
        (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
  · rw [dif_pos hA1, dif_neg hB1]
    by_cases hB2 : B.1 ∈ LU'
    · rw [dif_pos hB2]; exact (hlift_ne_top _).symm
    · rw [dif_neg hB2]; exact (hlift_ne_top _).symm
  · rw [dif_neg hA1, dif_pos hB1]
    by_cases hA2 : A.1 ∈ LU'
    · rw [dif_pos hA2]; exact hlift_ne_top _
    · rw [dif_neg hA2]; exact hlift_ne_top _
  · rw [dif_neg hA1, dif_neg hB1]
    by_cases hA2 : A.1 ∈ LU' <;> by_cases hB2 : B.1 ∈ LU'
    · rw [dif_pos hA2, dif_pos hB2]
      exact fun heq => hcU ⟨A.1, hA2⟩ ⟨B.1, hB2⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (hlift_inj heq)
    · rw [dif_pos hA2, dif_neg hB2]
      intro heq
      have hGexB : ∃ p ∈ G, B.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass B.1 B.2 (fun hb' => hB1 (Or.inl hb'))
          (fun hLU => hB2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hB1 (Or.inr hI)⟩))
      set pB := Classical.choose hGexB
      have hpBG : pB ∈ G := (Classical.choose_spec hGexB).1
      have hpBeq : B.1 = ({pB.1, pB.2} : Finset (Fin n)) := (Classical.choose_spec hGexB).2
      have hfc : cU ⟨A.1, hA2⟩ = fG ⟨pB, hpBG⟩ := hlift_inj heq
      have hforb := hfG_forb ⟨pB, hpBG⟩
      obtain ⟨v, hv⟩ := hmeet
      have hvA : v ∈ A.1 := (Finset.mem_inter.mp hv).1
      have hvB : v ∈ ({pB.1, pB.2} : Finset (Fin n)) := hpBeq ▸ (Finset.mem_inter.mp hv).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
      rcases hvB with rfl | rfl
      · exact hforb.1 (Finset.mem_image.mpr ⟨⟨A.1, hA2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvA⟩, hfc⟩)
      · exact hforb.2 (Finset.mem_image.mpr ⟨⟨A.1, hA2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvA⟩, hfc⟩)
    · rw [dif_neg hA2, dif_pos hB2]
      intro heq
      have hGexA : ∃ p ∈ G, A.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass A.1 A.2 (fun hb' => hA1 (Or.inl hb'))
          (fun hLU => hA2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hA1 (Or.inr hI)⟩))
      set pA := Classical.choose hGexA
      have hpAG : pA ∈ G := (Classical.choose_spec hGexA).1
      have hpAeq : A.1 = ({pA.1, pA.2} : Finset (Fin n)) := (Classical.choose_spec hGexA).2
      have hfc : fG ⟨pA, hpAG⟩ = cU ⟨B.1, hB2⟩ := hlift_inj heq
      have hforb := hfG_forb ⟨pA, hpAG⟩
      obtain ⟨v, hv⟩ := hmeet
      have hvB : v ∈ B.1 := (Finset.mem_inter.mp hv).2
      have hvA : v ∈ ({pA.1, pA.2} : Finset (Fin n)) := hpAeq ▸ (Finset.mem_inter.mp hv).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
      rcases hvA with rfl | rfl
      · exact hforb.1 (Finset.mem_image.mpr ⟨⟨B.1, hB2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvB⟩, hfc.symm⟩)
      · exact hforb.2 (Finset.mem_image.mpr ⟨⟨B.1, hB2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvB⟩, hfc.symm⟩)
    · rw [dif_neg hA2, dif_neg hB2]
      intro heq
      have hGexA : ∃ p ∈ G, A.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass A.1 A.2 (fun hb' => hA1 (Or.inl hb'))
          (fun hLU => hA2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hA1 (Or.inr hI)⟩))
      have hGexB : ∃ p ∈ G, B.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass B.1 B.2 (fun hb' => hB1 (Or.inl hb'))
          (fun hLU => hB2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hB1 (Or.inr hI)⟩))
      set pA := Classical.choose hGexA
      set pB := Classical.choose hGexB
      have hpAG : pA ∈ G := (Classical.choose_spec hGexA).1
      have hpBG : pB ∈ G := (Classical.choose_spec hGexB).1
      have hpAeq : A.1 = ({pA.1, pA.2} : Finset (Fin n)) := (Classical.choose_spec hGexA).2
      have hpBeq : B.1 = ({pB.1, pB.2} : Finset (Fin n)) := (Classical.choose_spec hGexB).2
      have hpne : (⟨pA, hpAG⟩ : G) ≠ ⟨pB, hpBG⟩ := fun h => by
        have hval : pA = pB := Subtype.mk.inj h
        exact hne (Subtype.ext (hpAeq.trans (hval ▸ hpBeq.symm)))
      obtain ⟨v, hv⟩ := hmeet
      have hvA : v ∈ ({pA.1, pA.2} : Finset (Fin n)) := hpAeq ▸ (Finset.mem_inter.mp hv).1
      have hvB : v ∈ ({pB.1, pB.2} : Finset (Fin n)) := hpBeq ▸ (Finset.mem_inter.mp hv).2
      have hpAb : pA.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).1
      have hpAU : pA.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).2
      have hpBb : pB.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).1
      have hpBU : pB.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).2
      rw [Finset.mem_insert, Finset.mem_singleton] at hvA hvB
      have hshare : pA.1 = pB.1 ∨ pA.2 = pB.2 := by
        rcases hvA with rfl | rfl <;> rcases hvB with h | h
        · exact Or.inl h
        · exact (Finset.disjoint_left.mp hbu_disj hpAb (h ▸ hpBU)).elim
        · exact (Finset.disjoint_left.mp hbu_disj (h ▸ hpBb) hpAU).elim
        · exact Or.inr h
      exact hfG_prop ⟨pA, hpAG⟩ ⟨pB, hpBG⟩ hpne hshare (hlift_inj heq)

end E19UlowHall

end

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 5 * b.card + 5 < 3 * n ∧
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
      let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
      let B₀ := b.filter (fun x => dx x = 0)
      let B₁ := b.filter (fun x => dx x = 1)
      let B₂ := b.filter (fun x => dx x = 2)
      let B₃ := b.filter (fun x => 3 ≤ dx x)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      let Ule1 := U.filter (fun y => dy y ≤ 1)
      let U2 := U.filter (fun y => dy y = 2)
      (∃ x ∈ b, 3 ≤ dx x) ∧ (∀ x ∈ b, dx x ≤ 3) ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      B₀.card + 2 ≤ U.card ∧ B₀.card + B₁.card + 1 ≤ U.card ∧
      (∃ y ∈ U, dy y ≤ 2) ∧ 2 ≤ (U.filter (fun y => dy y ≤ 3)).card ∧
      ¬ ((Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card) ∧
        ((Ule1.card = 0 ∧ U2.card ≤ 3 * B₀.card) ∨
          2 * Ule1.card + U2.card + 4 ≤ 3 * B₀.card + 2 * B₁.card + B₂.card)) ∧
      ¬ ((∀ y ∈ U, ((G.filter (fun p => p.1 ∈ B₃)).filter (fun p => p.2 = y)).card ≤ b.card - U.card) ∧
        (Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    3 ≤ (L.filter fun a => 3 ≤ a.card).card →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, 5 * b.card + 5 < 3 * n) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
      let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
      let B₀ := b.filter (fun x => dx x = 0)
      let B₁ := b.filter (fun x => dx x = 1)
      let B₂ := b.filter (fun x => dx x = 2)
      let Bge3 := b.filter (fun x => 3 ≤ dx x)
      let Bge4 := b.filter (fun x => 4 ≤ dx x)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      let Ule1 := U.filter (fun y => dy y ≤ 1)
      let U2 := U.filter (fun y => dy y = 2)
      8 ≤ U.card ∧ (∃ x ∈ b, 4 ≤ dx x) ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      ((U.card ≤ 17 ∨ ∀ x ∈ b, dx x ≤ (U.card + 5) / 3) →
        B₀.card + 2 ≤ U.card ∧
        ¬ ((∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge3)).filter (fun p => p.2 = y)).card ≤ b.card - U.card) ∧
          (Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card)) ∧
        ¬ ((∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge4)).filter (fun p => p.2 = y)).card ≤ b.card - U.card) ∧
          (Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card) ∧
          ((Ule1.card = 0 ∧ U2.card ≤ 3 * B₀.card) ∨
            2 * Ule1.card + U2.card + 4 ≤ 3 * B₀.card + 2 * B₁.card + B₂.card)))) →
    (∃ b ∈ L, n ≤ 2 * b.card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2 n L hn14 hsize hlin hcov hS hge3 hno6 hlow hbig_all hbig
  have hu_eq : ∀ b : Finset (Fin n), (Finset.univ \ b).card = n - b.card := fun b => by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hu7_all : ∀ b ∈ L, 7 ≤ (Finset.univ \ b).card := fun b hb => by
    have hbu := hu_eq b
    have hnot : ¬ (n ≤ b.card + 6) := fun h => hno6 ⟨b, hb, h⟩
    omega
  have hkonig_fin : ∀ (H : Finset (Fin n × Fin n)) (d : ℕ), 1 ≤ d →
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ d) →
      (∀ b', (H.filter (fun e => e.2 = b')).card ≤ d) →
      ∃ c : Fin n × Fin n → Fin d,
        ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂ := by
    intro H d hd hL hR
    obtain ⟨c, hcL, hcR⟩ := E19AsympBlock.bipartite_edge_coloring H d hL hR
    refine ⟨fun e => if h : e ∈ H then c ⟨e, h⟩ else ⟨0, by omega⟩, fun e₁ h₁ e₂ h₂ hne hshare => ?_⟩
    dsimp only; rw [dif_pos h₁, dif_pos h₂]
    rcases hshare with h | h
    · exact hcL ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ (fun heq => hne (Subtype.mk.inj heq)) h
    · exact hcR ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ (fun heq => hne (Subtype.mk.inj heq)) h
  have hveq : ∀ (E : Finset (Fin n × Fin n)) (D : ℕ),
      1 ≤ D →
      (∀ a : Fin n, (E.filter (fun e => e.1 = a)).card ≤ D) →
      ∃ c : E → Fin D,
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
        (∀ y : Fin n, ∀ γ : Fin D,
          (E.filter (fun e => e.2 = y)).card / D ≤
            (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ∧
          (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ≤
            (E.filter (fun e => e.2 = y)).card / D + 1) :=
    fun E D hD hL => E19RankSum.vertex_equitable_bipartite_coloring E D hD hL
      (fun _ _ _ _ _ _ H d h1 h2 => E19AsympBlock.bipartite_edge_coloring H d h1 h2)
  have hranksum : ∀ (H : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ H, rL e + rR e < (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂) :=
    fun H List rL rR hL hR hlt => E19RankSum.galvin_ranksum_list_coloring H List rL rR hL hR hlt
      (fun G rA rB hiA hiB => E19MultiTier.exists_bipartite_kernel G rA rB hiA hiB)
  have hright_sort : ∀ (H : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (H.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ H, rL e + rR e < B e) :=
    fun H rL B hbud => E19RankSum.exists_right_rank_of_budget_bound H rL B hbud
  have hgalvin_mt : ∀ (H : Finset (Fin n × Fin n)) (m : ℕ)
      (List : Fin n × Fin n → Finset (Fin (n - 1))),
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ m) →
      (∀ e ∈ H, max m ((H.filter (fun e' => e'.2 = e.2)).card + 1) ≤ (List e).card) →
      ∃ f : H → Fin (n - 1),
        (∀ e : H, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂) :=
    fun H m List hL hlist => E19MultiTier.galvin_multitier_list_coloring H m ∅ hL
      (fun _ h => (Finset.notMem_empty _ h).elim) List
      (fun e he => by simpa using hlist e he) hkonig_fin
  have hcU_reg : ∀ b ∈ L, n ≤ 2 * b.card →
      ((Finset.univ \ b).card ≤ 17 ∨
        ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
          ((Finset.univ \ b).card + 5) / 3) →
      ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
          ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
    intro b hb h2b hreg I₀ _
    have hu7 := hu7_all b hb
    have hbu := hu_eq b
    have h2u_le : 2 * (Finset.univ \ b).card - 1 ≤ n - 1 := by omega
    have hex_2u : ∃ c : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) →
        Fin (2 * (Finset.univ \ b).card - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
      rcases hreg with h17 | hdb3
      · have hdb_triv : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
            (fun e => x ∈ e)).card ≤ ((Finset.univ \ b).card - 2) / 2 + 1 := by
          intro x hxb
          have hcard_le : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
              (fun e => x ∈ e)).card ≤ (Finset.univ \ b).card / 2 := by
            refine E19ChangLawlerSharpPlus.card_le_div_of_pairwiseDisjoint_subset
              (f := fun e => e ∩ (Finset.univ \ b)) (k := 2) (by omega)
              (fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
              (fun _ _ => Finset.inter_subset_right) ?_
            intro e₁ h₁ e₂ h₂ hne
            have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
            have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
            exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
              have hwx : w ≠ x := fun h =>
                Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b (Finset.univ \ b)) hxb
                  (h ▸ (Finset.mem_inter.mp hw₁).2)
              have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := fun v hv => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
              have h2 := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
              have := hlin e₁ he1L e₂ he2L hne; omega
          omega
        exact E19ChangLawlerSharpPlus.color_LU_two_u_sub_one_plus L b hb hlin hdb_triv (by omega) (Or.inl h17)
      · exact E19ChangLawlerSharpPlus.color_LU_two_u_sub_one_plus
          (db := ((Finset.univ \ b).card + 2) / 3) L b hb hlin
          (fun x hxb => by have := hdb3 x hxb; omega) (by omega) (Or.inr le_rfl)
    obtain ⟨c, hc⟩ := hex_2u
    exact ⟨fun A => ⟨(c ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).val,
        lt_of_lt_of_le (c ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).isLt h2u_le⟩,
      fun A B hne hmeet heq => hc ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
        (Fin.ext (by simpa using congrArg Fin.val heq))⟩
  -- 1. Close B_{>=3}-gap + C_1 in the regime
  by_cases hno_g3 : ∀ b ∈ L, n ≤ 2 * b.card →
      ((Finset.univ \ b).card ≤ 17 ∨
        ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
          ((Finset.univ \ b).card + 5) / 3) →
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let Bge3 := b.filter (fun x => 3 ≤ (LU.filter (fun a => x ∈ a)).card)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
      ¬ ((∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge3)).filter (fun p => p.2 = y)).card ≤ b.card - U.card) ∧
        (Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card))
  swap
  · have hex : ∃ b ∈ L, n ≤ 2 * b.card ∧
        ((Finset.univ \ b).card ≤ 17 ∨
          ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
            ((Finset.univ \ b).card + 5) / 3) ∧
        let U := Finset.univ \ b
        let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
        let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
        let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
        let Bge3 := b.filter (fun x => 3 ≤ (LU.filter (fun a => x ∈ a)).card)
        let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
        let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
        (∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge3)).filter (fun p => p.2 = y)).card ≤ b.card - U.card) ∧
        (Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card) := by
      by_contra hno
      exact hno_g3 (fun b hb h2b hreg hp => hno ⟨b, hb, h2b, hreg, hp⟩)
    obtain ⟨b, hb, h2b, hreg, hgap3, hC1⟩ := hex
    have hu7 := hu7_all b hb
    have hhit := (hbig_all b hb h2b).2.2.1
    exact E19H1Db3ShiftedRank.color_of_Bge3_le_gap_and_C2 L b hb hsize hlin hcov h2b (by omega)
      hgap3 hC1 (E19MultiTier.exists_matching_cover_W L b hb hsize hlin hcov hhit)
      (hcU_reg b hb h2b hreg) hveq hgalvin_mt hranksum hright_sort
  -- 2. Close B_{>=4}-gap + C_1 + C_2 in the regime
  by_cases hno_g4 : ∀ b ∈ L, n ≤ 2 * b.card →
      ((Finset.univ \ b).card ≤ 17 ∨
        ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
          ((Finset.univ \ b).card + 5) / 3) →
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let B₂ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 2)
      let Bge4 := b.filter (fun x => 4 ≤ (LU.filter (fun a => x ∈ a)).card)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
      let U2 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 2)
      ¬ ((∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge4)).filter (fun p => p.2 = y)).card ≤ b.card - U.card) ∧
        (Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card) ∧
        ((Ule1.card = 0 ∧ U2.card ≤ 3 * B₀.card) ∨
          2 * Ule1.card + U2.card + 4 ≤ 3 * B₀.card + 2 * B₁.card + B₂.card))
  swap
  · have hex : ∃ b ∈ L, n ≤ 2 * b.card ∧
        ((Finset.univ \ b).card ≤ 17 ∨
          ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
            ((Finset.univ \ b).card + 5) / 3) ∧
        let U := Finset.univ \ b
        let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
        let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
        let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
        let B₂ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 2)
        let Bge4 := b.filter (fun x => 4 ≤ (LU.filter (fun a => x ∈ a)).card)
        let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
        let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
        let U2 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 2)
        (∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge4)).filter (fun p => p.2 = y)).card ≤ b.card - U.card) ∧
        (Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card) ∧
        ((Ule1.card = 0 ∧ U2.card ≤ 3 * B₀.card) ∨
          2 * Ule1.card + U2.card + 4 ≤ 3 * B₀.card + 2 * B₁.card + B₂.card) := by
      by_contra hno
      exact hno_g4 (fun b hb h2b hreg ht => hno ⟨b, hb, h2b, hreg, ht⟩)
    obtain ⟨b, hb, h2b, hreg, hgap4, hC1, hC2⟩ := hex
    have hu7 := hu7_all b hb
    have hhit := (hbig_all b hb h2b).2.2.1
    exact E19H1Db3ShiftedRank.color_of_Bge4_le_gap_and_C3 L b hb hsize hlin hcov h2b (by omega)
      hgap4 hC1 hC2 (E19MultiTier.exists_matching_cover_W L b hb hsize hlin hcov hhit)
      (hcU_reg b hb h2b hreg) hveq hgalvin_mt hranksum hright_sort
  -- 3. Split D_b = 3 vs D_b >= 4
  by_cases hdb4 : ∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 4 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card
  · have hu8_all : ∀ b ∈ L, n ≤ 2 * b.card → 8 ≤ (Finset.univ \ b).card := by
      intro b hb h2b
      obtain ⟨x, hxb, hx4⟩ := hdb4 b hb h2b
      have hcard_le : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun e => x ∈ e)).card ≤ (Finset.univ \ b).card / 2 := by
        refine E19ChangLawlerSharpPlus.card_le_div_of_pairwiseDisjoint_subset
          (f := fun e => e ∩ (Finset.univ \ b)) (k := 2) (by omega)
          (fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
          (fun _ _ => Finset.inter_subset_right) ?_
        intro e₁ h₁ e₂ h₂ hne
        have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
        have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
        exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b (Finset.univ \ b)) hxb
              (h ▸ (Finset.mem_inter.mp hw₁).2)
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := fun v hv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
          have h2 := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e₁ he1L e₂ he2L hne; omega
      omega
    exact hH2 n L hn14 hsize hlin hcov hS hge3 hno6 hlow
      (fun b hb h2b => by
        refine ⟨hu8_all b hb h2b, hdb4 b hb h2b, (hbig_all b hb h2b).2.1, fun hreg => ?_⟩
        have hB0_u := ((hbig_all b hb h2b).2.2.2 hreg).1
        have hB0_eq : b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0) =
            b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), x ∉ a) := by
          ext x; simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          exact ⟨fun ⟨hxb, h⟩ => ⟨hxb, fun a ha hxa => h a ⟨ha, hxa⟩⟩,
                 fun ⟨hxb, h⟩ => ⟨hxb, fun a ⟨ha, hxa⟩ => h a ha hxa⟩⟩
        exact ⟨by dsimp only; rw [hB0_eq]; exact hB0_u, hno_g3 b hb h2b hreg, hno_g4 b hb h2b hreg⟩)
      hbig
  · push Not at hdb4
    obtain ⟨b, hb, h2b, hdb3_lt⟩ := hdb4
    have hdb3 : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 3 :=
      fun x hx => by have := hdb3_lt x hx; omega
    have hu7 := hu7_all b hb
    have hbu := hu_eq b
    have hreg : (Finset.univ \ b).card ≤ 17 ∨
        ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
          ((Finset.univ \ b).card + 5) / 3 :=
      Or.inr (fun x hxb => by have := hdb3 x hxb; omega)
    have hhit := (hbig_all b hb h2b).2.2.1
    have hI₀_ex := E19MultiTier.exists_matching_cover_W L b hb hsize hlin hcov hhit
    -- UlowHall s = 0, r = 3
    by_cases hdy_le2 : ∃ y ∈ Finset.univ \ b,
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 2
    swap
    · push Not at hdy_le2
      exact E19UlowHall.color_of_Ulow_hall_peel L b hb hsize hlin hcov h2b hhit 3 hdb3
        ∅ (Finset.empty_subset _)
        (fun y hy => by have := hdy_le2 y (Finset.mem_sdiff.mp hy).1; simp; omega)
        (Or.inl Finset.card_empty) hI₀_ex (hcU_reg b hb h2b hreg)
        (fun G m Bact hL hB List hlist => E19MultiTier.galvin_multitier_list_coloring G m Bact hL hB List
          (fun e he => by have := hlist e he; split_ifs at this ⊢ <;> omega) hkonig_fin)
    -- UlowHall s = 1, r = 3 (u/2 + 3 + 2 <= |b| + 1 holds for ALL u >= 7 with u <= |b|!)
    by_cases hdy_le3 : 2 ≤ ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 3)).card
    swap
    · let S1 := (Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 3)
      have hS1_le1 : S1.card ≤ 1 := by change ¬ (2 ≤ S1.card) at hdy_le3; omega
      exact E19UlowHall.color_of_Ulow_hall_peel L b hb hsize hlin hcov h2b hhit 3 hdb3
        S1 (Finset.filter_subset _ _)
        (fun y hy => by
          have hyU := (Finset.mem_sdiff.mp hy).1
          have hnot : ¬ ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 3) :=
            fun hle => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyU, hle⟩)
          omega)
        (Or.inr (by omega)) hI₀_ex (hcU_reg b hb h2b hreg)
        (fun G m Bact hL hB List hlist => E19MultiTier.galvin_multitier_list_coloring G m Bact hL hB List
          (fun e he => by have := hlist e he; split_ifs at this ⊢ <;> omega) hkonig_fin)
    -- Close D_b = 3 with C_1 /\ C_2
    by_cases hno_C12 :
        let U := Finset.univ \ b
        let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
        let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
        let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
        let B₂ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 2)
        let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
        let U2 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 2)
        ¬ ((Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card) ∧
          ((Ule1.card = 0 ∧ U2.card ≤ 3 * B₀.card) ∨
            2 * Ule1.card + U2.card + 4 ≤ 3 * B₀.card + 2 * B₁.card + B₂.card))
    swap
    · have hC12 := Classical.not_not.mp hno_C12
      exact E19H1Db3ShiftedRank.color_of_db3_C3_cover L b hb hsize hlin hcov h2b (by omega) hdb3
        hC12.1 hC12.2 hI₀_ex (hcU_reg b hb h2b hreg) hveq hgalvin_mt hranksum hright_sort
    -- Derive B₀ and B₀ + B₁ bounds from hbig_all
    obtain ⟨hB0_u, hgap⟩ := (hbig_all b hb h2b).2.2.2 hreg
    have hB0_eq : b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0) =
        b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), x ∉ a) := by
      ext x; simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact ⟨fun ⟨hxb, h⟩ => ⟨hxb, fun a ha hxa => h a ⟨ha, hxa⟩⟩,
             fun ⟨hxb, h⟩ => ⟨hxb, fun a ⟨ha, hxa⟩ => h a ha hxa⟩⟩
    have hB0_le : (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card + 2 ≤ (Finset.univ \ b).card := by
      rw [hB0_eq]; exact hB0_u
    have hB01_le : (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
        (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card + 1 ≤ (Finset.univ \ b).card := by
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let Bge2 := b.filter (fun x => 2 ≤ (LU.filter (fun a => x ∈ a)).card)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      let Gge2 := G.filter (fun p => p.1 ∈ Bge2)
      obtain ⟨y, hyU, hygt⟩ := hgap
      have hGge2_le : (Gge2.filter (fun p => p.2 = y)).card ≤ Bge2.card := by
        have hinj : Set.InjOn Prod.fst (Gge2.filter (fun p => p.2 = y) : Set (Fin n × Fin n)) := by
          intro p₁ h₁ p₂ h₂ h
          exact Prod.ext h ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card fun x hx => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hpart : B₀.card + B₁.card + Bge2.card = b.card := by
        have hd01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
          have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
        have hd012 : Disjoint (B₀ ∪ B₁) Bge2 := Finset.disjoint_left.mpr fun x h01 h2 => by
          have := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h01 with h0 | h1
          · have := (Finset.mem_filter.mp h0).2; omega
          · have := (Finset.mem_filter.mp h1).2; omega
        rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
        congr 1; ext x; simp only [B₀, B₁, Bge2, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by rcases h with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h,
               fun hxb => by
                 by_cases h0 : (LU.filter (fun a => x ∈ a)).card = 0
                 · exact Or.inl (Or.inl ⟨hxb, h0⟩)
                 · by_cases h1 : (LU.filter (fun a => x ∈ a)).card = 1
                   · exact Or.inl (Or.inr ⟨hxb, h1⟩)
                   · exact Or.inr ⟨hxb, by omega⟩⟩
      change (b.card - (if (b.filter (fun x => ∀ a ∈ LU, x ∉ a)).Nonempty then U.card else U.card - 1)) +
          (if (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0) <
          (Gge2.filter (fun p => p.2 = y)).card at hygt
      change B₀.card + B₁.card + 1 ≤ U.card
      by_cases hne : (b.filter (fun x => ∀ a ∈ LU, x ∉ a)).Nonempty
      · rw [if_pos hne] at hygt; omega
      · rw [if_neg hne] at hygt; omega
    exact hH1 n L hn14 hsize hlin hcov hno6 ⟨b, hb, h2b, hlow b hb,
      (hbig_all b hb h2b).1, hdb3, (hbig_all b hb h2b).2.1, hB0_le, hB01_le,
      hdy_le2, hdy_le3, hno_C12, hno_g3 b hb h2b hreg⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
