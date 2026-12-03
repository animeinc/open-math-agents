import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1` (`D_b = 2` with `|U_0| <= 2|B_0| + |B_1|` on `H2`)

Closes `H1` completely via `E19U0Elim.color_of_U0_le_two_B0_add_B1` combined with
`E19ChangLawlerSharpPlus.color_LU_two_u_sub_one_plus`.
-/

section

open Finset
open scoped Classical BigOperators

namespace E19U0Elim

/- ## Section 1: Incidence & Matching Helpers -/

lemma deg_G_add_two_mul_deg_LU_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {x : Fin n} (hxb : x ∈ b) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    (G.filter (fun p => p.1 = x)).card + 2 * (LU.filter (fun a => x ∈ a)).card ≤ U.card := by
  intro U LU G
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  let Gx := G.filter (fun p => p.1 = x)
  let LUx := LU.filter (fun a => x ∈ a)
  let S_pair : Finset (Fin n) := Gx.image Prod.snd
  let S_LU : Finset (Fin n) := LUx.biUnion (fun a => a ∩ U)
  have hSpair_card : S_pair.card = Gx.card := by
    apply Finset.card_image_of_injOn
    intro p₁ h₁ p₂ h₂ heq
    exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
  have hpw_LU : (LUx : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
    intro a₁ h₁ a₂ h₂ hne
    have h1' := Finset.mem_filter.mp h₁
    have h2' := Finset.mem_filter.mp h₂
    have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp h1'.1).1).2
    have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp h2'.1).1).2
    exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have hwx : w ≠ x := fun h =>
        Finset.disjoint_left.mp hbu_disj hxb (h ▸ (Finset.mem_inter.mp hw1).2)
      have hsub : ({w, x} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩
        · exact Finset.mem_inter.mpr ⟨h1'.2, h2'.2⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
      have := hlin a₁ ha1L a₂ ha2L hne
      omega
  have hSLU_ge : 2 * LUx.card ≤ S_LU.card := by
    rw [Finset.card_biUnion hpw_LU]
    calc 2 * LUx.card = ∑ _a ∈ LUx, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ LUx, (a ∩ U).card :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hdisj_S : Disjoint S_pair S_LU := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨a, ha, hyaU⟩ := Finset.mem_biUnion.mp hy2
    have hp1 : p.1 = x := (Finset.mem_filter.mp hp).2
    have hpL : ({x, p.2} : Finset (Fin n)) ∈ L := hp1 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hyU : p.2 ∈ U := (Finset.mem_inter.mp hyaU).2
    have hya : p.2 ∈ a := (Finset.mem_inter.mp hyaU).1
    have hxa : x ∈ a := (Finset.mem_filter.mp ha).2
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hxy : x ≠ p.2 := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
    have hne_a : ({x, p.2} : Finset (Fin n)) ≠ a := fun h => by
      have hsub1 : ({x, p.2} ∩ U : Finset (Fin n)) ⊆ {p.2} := by
        intro z hz
        have hz1 := Finset.mem_inter.mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
        rcases hz1.1 with rfl | rfl
        · exact (Finset.disjoint_left.mp hbu_disj hxb hz1.2).elim
        · rfl
      have hle1 : ({x, p.2} ∩ U : Finset (Fin n)).card ≤ 1 :=
        (Finset.card_le_card hsub1).trans (by simp)
      rw [h] at hle1; omega
    have hsub2 : ({x, p.2} : Finset (Fin n)) ⊆ ({x, p.2} : Finset (Fin n)) ∩ a := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hxa⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hya⟩
    have h2 : 2 ≤ (({x, p.2} : Finset (Fin n)) ∩ a).card :=
      (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub2
    have := hlin _ hpL a haL hne_a
    omega
  have hunion_sub : S_pair ∪ S_LU ⊆ U := by
    refine Finset.union_subset ?_ ?_
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    · exact Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_S, hSpair_card] at hle
  change Gx.card + 2 * LUx.card ≤ U.card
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
  let Gy := G.filter (fun p => p.2 = y)
  let Ty := LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let B_G : Finset (Fin n) := Gy.image Prod.fst
  let B_T : Finset (Fin n) := Ty.biUnion (fun a => a ∩ b)
  have hBG_card : B_G.card = Gy.card := by
    apply Finset.card_image_of_injOn
    intro p₁ h₁ p₂ h₂ heq
    exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  have hBT_card : B_T.card = Ty.card := by
    have hpw : (Ty : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ b) := by
      intro a₁ h₁ a₂ h₂ hne
      have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
      have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
      have hy1 : y ∈ a₁ := (Finset.mem_filter.mp h₁).2.1
      have hy2 : y ∈ a₂ := (Finset.mem_filter.mp h₂).2.1
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        have hxy : x ≠ y := fun h =>
          Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp hx1).2 (h ▸ hyU)
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx2).1⟩
          · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
        have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
        have := hlin a₁ ha1L a₂ ha2L hne
        omega
    rw [Finset.card_biUnion hpw]
    calc ∑ a ∈ Ty, (a ∩ b).card = ∑ _a ∈ Ty, 1 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have h1 := Finset.mem_filter.mp ha
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp h1.1).1).2
          have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp h1.1).1).1
          have hle1 : (a ∩ b).card ≤ 1 := hlin a haL b hb hab
          have hpos : 0 < (a ∩ b).card := Finset.card_pos.mpr h1.2.2
          omega
      _ = Ty.card := by simp
  have hdisj : Disjoint B_G B_T := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨a, ha, hxab⟩ := Finset.mem_biUnion.mp hx2
    have hxb : p.1 ∈ b := (Finset.mem_inter.mp hxab).2
    have hxa : p.1 ∈ a := (Finset.mem_inter.mp hxab).1
    have hp2 : p.2 = y := (Finset.mem_filter.mp hp).2
    have hpL : ({p.1, y} : Finset (Fin n)) ∈ L := hp2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hya : y ∈ a := (Finset.mem_filter.mp ha).2.1
    have hxy : p.1 ≠ y := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
    have hne_a : ({p.1, y} : Finset (Fin n)) ≠ a := fun h => by
      have hsub1 : ({p.1, y} ∩ U : Finset (Fin n)) ⊆ {y} := by
        intro z hz
        have hz1 := Finset.mem_inter.mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
        rcases hz1.1 with rfl | rfl
        · exact (Finset.disjoint_left.mp hbu_disj hxb hz1.2).elim
        · rfl
      have hle1 : ({p.1, y} ∩ U : Finset (Fin n)).card ≤ 1 :=
        (Finset.card_le_card hsub1).trans (by simp)
      rw [h] at hle1; omega
    have hsub2 : ({p.1, y} : Finset (Fin n)) ⊆ ({p.1, y} : Finset (Fin n)) ∩ a := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hxa⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hya⟩
    have h2 : 2 ≤ (({p.1, y} : Finset (Fin n)) ∩ a).card :=
      (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub2
    have := hlin _ hpL a haL hne_a
    omega
  have hunion : B_G ∪ B_T = b := by
    ext x; constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      · obtain ⟨a, _, hxab⟩ := Finset.mem_biUnion.mp h2
        exact (Finset.mem_inter.mp hxab).2
    · intro hxb
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
      obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
      have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
      by_cases heU2 : 2 ≤ (e ∩ U).card
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, heU2⟩, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩
      · have hble1 : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
        have hsum : (e ∩ b).card + (e ∩ U).card = e.card := by
          have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
            Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
          have hu : (e ∩ b) ∪ (e ∩ U) = e := by ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hcard_e : e.card = 2 := by
          have := Finset.card_le_card hsub2; rw [Finset.card_pair hxy] at this; omega
        have he_eq : e = {x, y} :=
          (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_e, Finset.card_pair hxy])).symm
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, he_eq ▸ heL⟩, rfl⟩
  have := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hBG_card, hBT_card] at this
  exact this

lemma mem_G_of_mem_B0 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x y : Fin n} (hxb : x ∈ b) (hyU : y ∈ Finset.univ \ b)
    (hx0 : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), x ∉ a) :
    (x, y) ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) := by
  let U := Finset.univ \ b
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
  obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
  have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
  have hUle1 : (e ∩ U).card ≤ 1 := by
    by_contra hge2
    have hUeq : (e ∩ (Finset.univ \ b)).card = (e ∩ U).card := rfl
    exact hx0 e (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, by omega⟩) hxe
  have hble1 : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
  have hsum : (e ∩ b).card + (e ∩ U).card = e.card := by
    have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hu : (e ∩ b) ∪ (e ∩ U) = e := by ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard_e : e.card = 2 := by
    have := Finset.card_le_card hsub2; rw [Finset.card_pair hxy] at this; omega
  have he_eq : e = {x, y} :=
    (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_e, Finset.card_pair hxy])).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, he_eq ▸ heL⟩

/-- Every `y ∈ U₀` (`d_y = 0`) is adjacent in `G` to EVERY `x ∈ b`. -/
lemma mem_G_of_dy_zero {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x y : Fin n} (hxb : x ∈ b) (hyU : y ∈ Finset.univ \ b)
    (hdy0 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0) :
    (x, y) ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) := by
  let U := Finset.univ \ b
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
  obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
  have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
  have hUle1 : (e ∩ U).card ≤ 1 := by
    by_contra hge2
    have hmem : e ∈ ((L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, by omega⟩,
        hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩
    have hpos : 0 < (((L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card := Finset.card_pos.mpr ⟨e, hmem⟩
    have hdy0' : (((L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 := hdy0
    omega
  have hble1 : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
  have hsum : (e ∩ b).card + (e ∩ U).card = e.card := by
    have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hu : (e ∩ b) ∪ (e ∩ U) = e := by ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard_e : e.card = 2 := by
    have := Finset.card_le_card hsub2; rw [Finset.card_pair hxy] at this; omega
  have he_eq : e = {x, y} :=
    (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_e, Finset.card_pair hxy])).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, he_eq ▸ heL⟩

lemma deg_LU_at_y_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {y : Fin n} (hyU : y ∈ Finset.univ \ b) :
    (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => y ∈ a)).card ≤
      (Finset.univ \ b).card - 1 := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let Sy := LU.filter (fun a => y ∈ a)
  have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
    intro e₁ h₁ e₂ h₂ hne
    have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
    have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
    exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have hwy : w ≠ y := (Finset.mem_erase.mp hw1).1
      have hsub : ({w, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw1).2).1,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hw2).2).1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
      have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have := hlin e₁ he1L e₂ he2L hne
      omega
  have hsub : Sy.biUnion (fun e => (e ∩ U).erase y) ⊆ U.erase y :=
    Finset.biUnion_subset.mpr fun e _ w hw =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩
  have hyU' : y ∈ U := hyU
  calc Sy.card = ∑ _e ∈ Sy, 1 := by simp
    _ ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := Finset.sum_le_sum fun e he => by
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU'⟩)]
        omega
    _ = (Sy.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
    _ ≤ (U.erase y).card := Finset.card_le_card hsub
    _ = U.card - 1 := Finset.card_erase_of_mem hyU'

/-- If a vertex `y ∈ U` has full `LU`-degree `|U| - 1`, then every `a ∈ LU` containing `y`
has `|a ∩ U| = 2`. -/
lemma inter_U_card_eq_two_of_full_deg {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {y : Fin n} (hyU : y ∈ Finset.univ \ b)
    (hfull : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => y ∈ a)).card =
      (Finset.univ \ b).card - 1)
    {a : Finset (Fin n)}
    (haLU : a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hya : y ∈ a) :
    (a ∩ (Finset.univ \ b)).card = 2 := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let Sy := LU.filter (fun e => y ∈ e)
  have haSy : a ∈ Sy := Finset.mem_filter.mpr ⟨haLU, hya⟩
  have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
    intro e₁ h₁ e₂ h₂ hne
    have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
    have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
    exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have hwy : w ≠ y := (Finset.mem_erase.mp hw1).1
      have hsub : ({w, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw1).2).1,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hw2).2).1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
      have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have := hlin e₁ he1L e₂ he2L hne
      omega
  have hsub : Sy.biUnion (fun e => (e ∩ U).erase y) ⊆ U.erase y :=
    Finset.biUnion_subset.mpr fun e _ w hw =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩
  have hyU' : y ∈ U := hyU
  have hsum_le : ∑ e ∈ Sy, ((e ∩ U).erase y).card ≤ U.card - 1 := by
    rw [← Finset.card_biUnion hpw]
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hyU'])
  have hsum_split : ∑ e ∈ Sy, ((e ∩ U).erase y).card =
      ((a ∩ U).erase y).card + ∑ e ∈ Sy.erase a, ((e ∩ U).erase y).card :=
    (Finset.add_sum_erase Sy (fun e => ((e ∩ U).erase y).card) haSy).symm
  have her_ge : (Sy.erase a).card ≤ ∑ e ∈ Sy.erase a, ((e ∩ U).erase y).card := by
    calc (Sy.erase a).card = ∑ _e ∈ Sy.erase a, 1 := by simp
      _ ≤ ∑ e ∈ Sy.erase a, ((e ∩ U).erase y).card := Finset.sum_le_sum fun e he => by
          have heSy := (Finset.mem_erase.mp he).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp heSy).1).2
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp heSy).2, hyU'⟩)]
          omega
  have hcard_er : (Sy.erase a).card = Sy.card - 1 := Finset.card_erase_of_mem haSy
  have ha_er : ((a ∩ U).erase y).card = (a ∩ U).card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hyU'⟩)
  have ha2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
  have hSy_eq : Sy.card = U.card - 1 := hfull
  change (a ∩ U).card = 2
  omega

/- ## Section 2: Universal Maximal `I₀`-Matching Eliminating `U₁` (`d_y = 1`) -/

/-- Theorem 1 (`exists_I0_cover_Vfull_Ule1`): For ANY complete linear space `(L, b)` of ARBITRARY
`D_b` with `2 ≤ |U|` and `2 ≤ |U_{≥2}|`, there exists a pairwise-disjoint matching `I₀ ⊆ LU_disj`
such that EVERY `y ∈ U` with `d_y ≤ 1` satisfies `((LU \ I₀).filter (y ∈ ·)).card ≤ |U| - 2`. -/
theorem exists_I0_cover_Vfull_Ule1 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hu2 : 2 ≤ (Finset.univ \ b).card)
    (hUge2 : 2 ≤ ((Finset.univ \ b).filter (fun y =>
      2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card)).card) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ I₀ ⊆ LU,
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ U, (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1 →
        ((LU \ I₀).filter (fun a => y ∈ a)).card ≤ U.card - 2) := by
  intro U LU
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let A : Finset (Fin n) := U.filter (fun y => dy y ≤ 1 ∧ (LU.filter (fun a => y ∈ a)).card = U.card - 1)
  let LU_disj : Finset (Finset (Fin n)) := LU.filter (fun a => Disjoint a b)
  let Matchings : Finset (Finset (Finset (Fin n))) :=
    LU_disj.powerset.filter (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
  have hMatch_ne : Matchings.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  let covA (M : Finset (Finset (Fin n))) : Finset (Fin n) := A.filter (fun y => ∃ e ∈ M, y ∈ e)
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image Matchings (fun M => (covA M).card) hMatch_ne
  have hI₀_sub_disj : I₀ ⊆ LU_disj := Finset.mem_powerset.mp (Finset.mem_filter.mp hI₀_mem).1
  have hI₀_sub_LU : I₀ ⊆ LU := hI₀_sub_disj.trans (Finset.filter_subset _ _)
  have hI₀_disj_b : ∀ e ∈ I₀, Disjoint e b := fun e he => (Finset.mem_filter.mp (hI₀_sub_disj he)).2
  have hI₀_pw : ∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂ := (Finset.mem_filter.mp hI₀_mem).2
  -- Key claim: I₀ covers EVERY vertex of A!
  have hcov_all_A : ∀ v ∈ A, ∃ e ∈ I₀, v ∈ e := by
    intro v hvA
    by_contra hv_uncov
    have hvU : v ∈ U := (Finset.mem_filter.mp hvA).1
    have hv_dy1 : dy v ≤ 1 := (Finset.mem_filter.mp hvA).2.1
    have hv_full : (LU.filter (fun a => v ∈ a)).card = U.card - 1 := (Finset.mem_filter.mp hvA).2.2
    -- Every w ∈ U \ {v} except at most one w_v forms a 2-block {v, w} ∈ LU_disj
    have hdisj_ex : ∃ w_v ∈ U, ∀ w ∈ U, w ≠ v → w ≠ w_v → ({v, w} : Finset (Fin n)) ∈ LU_disj := by
      have hpair_of_disj : ∀ w ∈ U, w ≠ v → ∀ a ∈ LU, v ∈ a → w ∈ a → Disjoint a b →
          ({v, w} : Finset (Fin n)) ∈ LU_disj := by
        intro w hwU hwv a haLU hva hwa haDisj
        have haU2 : (a ∩ U).card = 2 := inter_U_card_eq_two_of_full_deg L b hlin hvU hv_full haLU hva
        have haSubU : a ⊆ U := fun z hz => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ z, Finset.disjoint_left.mp haDisj hz⟩
        have ha_eq_aU : a ∩ U = a := Finset.inter_eq_left.mpr haSubU
        have hsub2 : ({v, w} : Finset (Fin n)) ⊆ a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have ha_eq : a = {v, w} :=
          (Finset.eq_of_subset_of_card_le hsub2 (by rw [← ha_eq_aU, haU2, Finset.card_pair hwv.symm])).symm
        exact Finset.mem_filter.mpr ⟨ha_eq ▸ haLU, ha_eq ▸ haDisj⟩
      by_cases hdy0 : dy v = 0
      · refine ⟨v, hvU, fun w hwU hwv _ => ?_⟩
        obtain ⟨a, haL, hva, hwa⟩ := hcov v w hwv.symm
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff (h ▸ hva) hvU
        have haU2 : 2 ≤ (a ∩ U).card := by
          have hsub : ({v, w} : Finset (Fin n)) ⊆ a ∩ U := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hva, hvU⟩
            · exact Finset.mem_inter.mpr ⟨hwa, hwU⟩
          exact (Finset.card_pair hwv.symm).symm ▸ Finset.card_le_card hsub
        have haLU : a ∈ LU := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, haU2⟩
        have haDisj : Disjoint a b := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hne
          have hmem : a ∈ LU.filter (fun a => v ∈ a ∧ (a ∩ b).Nonempty) :=
            Finset.mem_filter.mpr ⟨haLU, hva, Finset.nonempty_iff_ne_empty.mpr hne⟩
          have : 0 < dy v := Finset.card_pos.mpr ⟨a, hmem⟩
          omega
        exact hpair_of_disj w hwU hwv a haLU hva hwa haDisj
      · have hdy1 : dy v = 1 := by omega
        obtain ⟨av, hav_eq⟩ := Finset.card_eq_one.mp hdy1
        have hav_mem : av ∈ LU.filter (fun a => v ∈ a ∧ (a ∩ b).Nonempty) :=
          hav_eq ▸ Finset.mem_singleton_self av
        have havLU : av ∈ LU := (Finset.mem_filter.mp hav_mem).1
        have hv_av : v ∈ av := (Finset.mem_filter.mp hav_mem).2.1
        have havU2 : (av ∩ U).card = 2 := inter_U_card_eq_two_of_full_deg L b hlin hvU hv_full havLU hv_av
        have her_pos : 0 < ((av ∩ U).erase v).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hv_av, hvU⟩)]; omega
        obtain ⟨w_v, hw_v⟩ := Finset.card_pos.mp her_pos
        have hwv_ne : w_v ≠ v := (Finset.mem_erase.mp hw_v).1
        have hwv_av : w_v ∈ av := (Finset.mem_inter.mp (Finset.mem_erase.mp hw_v).2).1
        have hwv_U : w_v ∈ U := (Finset.mem_inter.mp (Finset.mem_erase.mp hw_v).2).2
        have havU_pair : av ∩ U = {v, w_v} := by
          symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [havU2, Finset.card_pair hwv_ne.symm])
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hv_av, hvU⟩
          · exact Finset.mem_inter.mpr ⟨hwv_av, hwv_U⟩
        refine ⟨w_v, hwv_U, fun w hwU hwv hwwv => ?_⟩
        obtain ⟨a, haL, hva, hwa⟩ := hcov v w hwv.symm
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff (h ▸ hva) hvU
        have haU2 : 2 ≤ (a ∩ U).card := by
          have hsub : ({v, w} : Finset (Fin n)) ⊆ a ∩ U := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hva, hvU⟩
            · exact Finset.mem_inter.mpr ⟨hwa, hwU⟩
          exact (Finset.card_pair hwv.symm).symm ▸ Finset.card_le_card hsub
        have haLU : a ∈ LU := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, haU2⟩
        have haDisj : Disjoint a b := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hne
          have hmem : a ∈ LU.filter (fun a => v ∈ a ∧ (a ∩ b).Nonempty) :=
            Finset.mem_filter.mpr ⟨haLU, hva, Finset.nonempty_iff_ne_empty.mpr hne⟩
          rw [hav_eq, Finset.mem_singleton] at hmem
          have hwin : w ∈ av ∩ U := Finset.mem_inter.mpr ⟨hmem ▸ hwa, hwU⟩
          rw [havU_pair, Finset.mem_insert, Finset.mem_singleton] at hwin
          rcases hwin with rfl | rfl <;> contradiction
        exact hpair_of_disj w hwU hwv a haLU hva hwa haDisj
    obtain ⟨w_v, hw_vU, hpair_disj⟩ := hdisj_ex
    -- Helper: every w ∈ U \ {v, w_v} is covered by some e ∈ I₀
    have hcov_w : ∀ w ∈ U, w ≠ v → w ≠ w_v → ∃ e ∈ I₀, w ∈ e := by
      intro w hwU hwv hwwv
      by_contra hw_uncov
      let p : Finset (Fin n) := {v, w}
      have hp_disj : p ∈ LU_disj := hpair_disj w hwU hwv hwwv
      let I₁ := insert p I₀
      have hI₁_mem : I₁ ∈ Matchings := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset hp_disj hI₀_sub_disj), ?_⟩
        intro e₁ h₁ e₂ h₂ hne
        rw [Finset.mem_insert] at h₁ h₂
        rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
        · exact (hne rfl).elim
        · exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
            simp only [p, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact hv_uncov ⟨e₂, h₂, hz2⟩
            · exact hw_uncov ⟨e₂, h₂, hz2⟩
        · exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
            simp only [p, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases hz2 with rfl | rfl
            · exact hv_uncov ⟨e₁, h₁, hz1⟩
            · exact hw_uncov ⟨e₁, h₁, hz1⟩
        · exact hI₀_pw e₁ h₁ e₂ h₂ hne
      have hlt : (covA I₀).card < (covA I₁).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => by
          have hy' := Finset.mem_filter.mp hy
          obtain ⟨e, he, hye⟩ := hy'.2
          exact Finset.mem_filter.mpr ⟨hy'.1, ⟨e, Finset.mem_insert_of_mem he, hye⟩⟩, fun heq => ?_⟩
        have hv_in : v ∈ covA I₁ := Finset.mem_filter.mpr
          ⟨hvA, ⟨p, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
        rw [← heq] at hv_in
        exact hv_uncov (Finset.mem_filter.mp hv_in).2
      have hle := hI₀_max I₁ hI₁_mem
      omega
    -- Helper: any e ∈ I₀ containing some w ∈ U \ {v, w_v} with w ∉ A MUST equal {w_v, w} with w_v ∈ A!
    have hforce_wv : ∀ w ∈ U, w ≠ v → w ≠ w_v → w ∉ A →
        ∃ e ∈ I₀, w_v ∈ e ∧ w ∈ e ∧ w_v ∈ A ∧ e = {w_v, w} := by
      intro w hwU hwv hwwv hwnA
      obtain ⟨e, heI₀, hwe⟩ := hcov_w w hwU hwv hwwv
      have heLU : e ∈ LU := hI₀_sub_LU heI₀
      have heDisj : Disjoint e b := hI₀_disj_b e heI₀
      -- Helper to test swapping e with {v, u0}
      have hno_swap : ∀ u0 ∈ e, u0 ∈ U → u0 ≠ v → u0 ≠ w_v →
          (∀ y ∈ e ∩ A, y = u0) → False := by
        intro u0 hu0e hu0U hu0v hu0wv hall
        let p : Finset (Fin n) := {v, u0}
        have hp_disj : p ∈ LU_disj := hpair_disj u0 hu0U hu0v hu0wv
        let I₁ := insert p (I₀.erase e)
        have hI₁_mem : I₁ ∈ Matchings := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hp_disj ((Finset.erase_subset _ _).trans hI₀_sub_disj)), ?_⟩
          intro e₁ h₁ e₂ h₂ hne
          rw [Finset.mem_insert] at h₁ h₂
          rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
          · exact (hne rfl).elim
          · exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
              simp only [p, Finset.mem_insert, Finset.mem_singleton] at hz1
              rcases hz1 with rfl | rfl
              · exact hv_uncov ⟨e₂, (Finset.mem_erase.mp h₂).2, hz2⟩
              · exact Finset.disjoint_left.mp (hI₀_pw e heI₀ e₂ (Finset.mem_erase.mp h₂).2
                  (Finset.mem_erase.mp h₂).1.symm) hu0e hz2
          · exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
              simp only [p, Finset.mem_insert, Finset.mem_singleton] at hz2
              rcases hz2 with rfl | rfl
              · exact hv_uncov ⟨e₁, (Finset.mem_erase.mp h₁).2, hz1⟩
              · exact Finset.disjoint_left.mp (hI₀_pw e heI₀ e₁ (Finset.mem_erase.mp h₁).2
                  (Finset.mem_erase.mp h₁).1.symm) hu0e hz1
          · exact hI₀_pw e₁ (Finset.mem_erase.mp h₁).2 e₂ (Finset.mem_erase.mp h₂).2 hne
        have hlt : (covA I₀).card < (covA I₁).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => ?_, fun heq => ?_⟩
          · have hy' := Finset.mem_filter.mp hy
            obtain ⟨e', he', hye'⟩ := hy'.2
            by_cases hee' : e' = e
            · have hy_eq : y = u0 := hall y (Finset.mem_inter.mpr ⟨hee' ▸ hye', hy'.1⟩)
              exact Finset.mem_filter.mpr ⟨hy'.1, ⟨p, Finset.mem_insert_self _ _,
                hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
            · exact Finset.mem_filter.mpr ⟨hy'.1, ⟨e', Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hee', he'⟩), hye'⟩⟩
          · have hv_in : v ∈ covA I₁ := Finset.mem_filter.mpr
              ⟨hvA, ⟨p, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
            rw [← heq] at hv_in
            exact hv_uncov (Finset.mem_filter.mp hv_in).2
        have hle := hI₀_max I₁ hI₁_mem
        omega
      -- Subcase 2a: e ∩ A = ∅ -> impossible by swapping e with {v, w}!
      have heA_ne : (e ∩ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hno_swap w hwe hwU hwv hwwv (fun y hy => by rw [hemp] at hy; exact (Finset.notMem_empty _ hy).elim)
      -- Every element a₁ ∈ e ∩ A forces e.card = 2 (since a₁ ∈ V_full and e ⊆ U)!
      obtain ⟨a₁, ha₁⟩ := heA_ne
      have ha₁e : a₁ ∈ e := (Finset.mem_inter.mp ha₁).1
      have ha₁A : a₁ ∈ A := (Finset.mem_inter.mp ha₁).2
      have ha₁U : a₁ ∈ U := (Finset.mem_filter.mp ha₁A).1
      have ha₁_full : (LU.filter (fun a => a₁ ∈ a)).card = U.card - 1 := (Finset.mem_filter.mp ha₁A).2.2
      have heU2 : (e ∩ U).card = 2 := inter_U_card_eq_two_of_full_deg L b hlin ha₁U ha₁_full heLU ha₁e
      have heSubU : e ⊆ U := fun z hz => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ z, Finset.disjoint_left.mp heDisj hz⟩
      have he_card2 : e.card = 2 := by rw [← Finset.inter_eq_left.mpr heSubU]; exact heU2
      have ha₁_ne_w : a₁ ≠ w := fun h => hwnA (h ▸ ha₁A)
      have he_eq : e = {a₁, w} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [he_card2, Finset.card_pair ha₁_ne_w])
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      -- Therefore e ∩ A = {a₁} (since w ∉ A)!
      have ha₁_eq_wv : a₁ = w_v := by
        by_contra hne_wv
        have ha₁_ne_v : a₁ ≠ v := fun h => hv_uncov ⟨e, heI₀, h ▸ ha₁e⟩
        exact hno_swap a₁ ha₁e ha₁U ha₁_ne_v hne_wv fun y hy => by
          have hye : y ∈ e := (Finset.mem_inter.mp hy).1
          have hyA : y ∈ A := (Finset.mem_inter.mp hy).2
          rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with rfl | rfl
          · rfl
          · exact (hwnA hyA).elim
      exact ⟨e, heI₀, ha₁_eq_wv ▸ ha₁e, hwe, ha₁_eq_wv ▸ ha₁A, ha₁_eq_wv ▸ he_eq⟩
    -- Now contradict hUge2: U_{≥2} ⊆ U \ A has ≥ 2 distinct elements z₁, z₂!
    have hsub_UA : U.filter (fun y => 2 ≤ dy y) ⊆ U \ A := fun z hz => by
      have hz' := Finset.mem_filter.mp hz
      refine Finset.mem_sdiff.mpr ⟨hz'.1, fun hzA => ?_⟩
      have := (Finset.mem_filter.mp hzA).2.1
      omega
    have hUge2' : 2 ≤ (U.filter (fun y => 2 ≤ dy y)).card := hUge2
    have h1lt : 1 < (U \ A).card := lt_of_lt_of_le (by omega) (Finset.card_le_card hsub_UA)
    obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp h1lt
    have hz1U : z₁ ∈ U := (Finset.mem_sdiff.mp hz₁).1
    have hz1nA : z₁ ∉ A := (Finset.mem_sdiff.mp hz₁).2
    have hz2U : z₂ ∈ U := (Finset.mem_sdiff.mp hz₂).1
    have hz2nA : z₂ ∉ A := (Finset.mem_sdiff.mp hz₂).2
    have hz1v : z₁ ≠ v := fun h => hz1nA (h ▸ hvA)
    have hz2v : z₂ ≠ v := fun h => hz2nA (h ▸ hvA)
    by_cases h1w : z₁ = w_v
    · have h2w : z₂ ≠ w_v := fun h => hz12 (h1w.trans h.symm)
      obtain ⟨_, _, _, _, hwvA, _⟩ := hforce_wv z₂ hz2U hz2v h2w hz2nA
      exact hz1nA (h1w ▸ hwvA)
    · by_cases h2w : z₂ = w_v
      · obtain ⟨_, _, _, _, hwvA, _⟩ := hforce_wv z₁ hz1U hz1v h1w hz1nA
        exact hz2nA (h2w ▸ hwvA)
      · obtain ⟨e₁, he1, hwv1, hz1e, _, he1eq⟩ := hforce_wv z₁ hz1U hz1v h1w hz1nA
        obtain ⟨e₂, he2, hwv2, hz2e, _, he2eq⟩ := hforce_wv z₂ hz2U hz2v h2w hz2nA
        have he12 : e₁ = e₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hI₀_pw e₁ he1 e₂ he2 hne) hwv1 hwv2
        have hmem : z₁ ∈ ({w_v, z₂} : Finset (Fin n)) := he2eq ▸ he12 ▸ hz1e
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact h1w h
        · exact hz12 h
  refine ⟨I₀, hI₀_sub_LU, hI₀_disj_b, hI₀_pw, ?_⟩
  intro y hyU hdy1
  have hle_all : (LU.filter (fun a => y ∈ a)).card ≤ U.card - 1 := deg_LU_at_y_le L b hlin hyU
  by_cases hfull : (LU.filter (fun a => y ∈ a)).card = U.card - 1
  · have hyA : y ∈ A := Finset.mem_filter.mpr ⟨hyU, hdy1, hfull⟩
    obtain ⟨e, heI₀, hye⟩ := hcov_all_A y hyA
    have hsub : (LU \ I₀).filter (fun a => y ∈ a) ⊆ (LU.filter (fun a => y ∈ a)).erase e := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have haSD := Finset.mem_sdiff.mp ha'.1
      exact Finset.mem_erase.mpr ⟨fun h => haSD.2 (h ▸ heI₀), Finset.mem_filter.mpr ⟨haSD.1, ha'.2⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hI₀_sub_LU heI₀, hye⟩)] at hle
    omega
  · have hsub : (LU \ I₀).filter (fun a => y ∈ a) ⊆ LU.filter (fun a => y ∈ a) := fun a ha => by
      have ha' := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha'.1).1, ha'.2⟩
    have hle := Finset.card_le_card hsub
    omega

/-- Theorem 2 (`exists_I0_cover_Vfull_U0`): For ANY complete linear space `(L, b)` of ARBITRARY
`D_b` with `2 ≤ |U|` and `(LU_b).Nonempty`, there exists a pairwise-disjoint `I₀ ⊆ LU_disj`
such that EVERY `y ∈ U₀` (`d_y = 0`) satisfies `((LU \ I₀).filter (y ∈ ·)).card ≤ |U| - 2`. -/
theorem exists_I0_cover_Vfull_U0 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hu2 : 2 ≤ (Finset.univ \ b).card)
    (hLUb_ne : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => (a ∩ b).Nonempty)).Nonempty) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ I₀ ⊆ LU,
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ U, (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 →
        ((LU \ I₀).filter (fun a => y ∈ a)).card ≤ U.card - 2) := by
  intro U LU
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let A : Finset (Fin n) := U.filter (fun y => dy y = 0 ∧ (LU.filter (fun a => y ∈ a)).card = U.card - 1)
  let LU_disj : Finset (Finset (Fin n)) := LU.filter (fun a => Disjoint a b)
  let Matchings : Finset (Finset (Finset (Fin n))) :=
    LU_disj.powerset.filter (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
  have hMatch_ne : Matchings.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  let covA (M : Finset (Finset (Fin n))) : Finset (Fin n) := A.filter (fun y => ∃ e ∈ M, y ∈ e)
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image Matchings (fun M => (covA M).card) hMatch_ne
  have hI₀_sub_disj : I₀ ⊆ LU_disj := Finset.mem_powerset.mp (Finset.mem_filter.mp hI₀_mem).1
  have hI₀_sub_LU : I₀ ⊆ LU := hI₀_sub_disj.trans (Finset.filter_subset _ _)
  have hI₀_disj_b : ∀ e ∈ I₀, Disjoint e b := fun e he => (Finset.mem_filter.mp (hI₀_sub_disj he)).2
  have hI₀_pw : ∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂ := (Finset.mem_filter.mp hI₀_mem).2
  -- There exists z ∈ U \ A (from any block in LU_b)
  have hz_ex : ∃ z ∈ U, z ∉ A := by
    obtain ⟨a0, ha0⟩ := hLUb_ne
    have ha0LU : a0 ∈ LU := (Finset.mem_filter.mp ha0).1
    have ha0b : (a0 ∩ b).Nonempty := (Finset.mem_filter.mp ha0).2
    have ha0U2 : 2 ≤ (a0 ∩ U).card := (Finset.mem_filter.mp ha0LU).2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (a0 ∩ U).card)
    refine ⟨z, (Finset.mem_inter.mp hz).2, fun hzA => ?_⟩
    have hdy0 : dy z = 0 := (Finset.mem_filter.mp hzA).2.1
    have hpos : 0 < dy z := Finset.card_pos.mpr ⟨a0, Finset.mem_filter.mpr ⟨ha0LU, (Finset.mem_inter.mp hz).1, ha0b⟩⟩
    omega
  have hcov_all_A : ∀ v ∈ A, ∃ e ∈ I₀, v ∈ e := by
    intro v hvA
    by_contra hv_uncov
    have hvU : v ∈ U := (Finset.mem_filter.mp hvA).1
    have hv_dy0 : dy v = 0 := (Finset.mem_filter.mp hvA).2.1
    have hv_full : (LU.filter (fun a => v ∈ a)).card = U.card - 1 := (Finset.mem_filter.mp hvA).2.2
    have hpair_disj : ∀ w ∈ U, w ≠ v → ({v, w} : Finset (Fin n)) ∈ LU_disj := by
      intro w hwU hwv
      obtain ⟨a, haL, hva, hwa⟩ := hcov v w hwv.symm
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff (h ▸ hva) hvU
      have haU2' : 2 ≤ (a ∩ U).card := by
        have hsub : ({v, w} : Finset (Fin n)) ⊆ a ∩ U := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hva, hvU⟩
          · exact Finset.mem_inter.mpr ⟨hwa, hwU⟩
        exact (Finset.card_pair hwv.symm).symm ▸ Finset.card_le_card hsub
      have haLU : a ∈ LU := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, haU2'⟩
      have haDisj : Disjoint a b := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        have hpos : 0 < dy v := Finset.card_pos.mpr
          ⟨a, Finset.mem_filter.mpr ⟨haLU, hva, Finset.nonempty_iff_ne_empty.mpr hne⟩⟩
        omega
      have haU2 : (a ∩ U).card = 2 := inter_U_card_eq_two_of_full_deg L b hlin hvU hv_full haLU hva
      have haSubU : a ⊆ U := fun z hz => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ z, Finset.disjoint_left.mp haDisj hz⟩
      have hsub2 : ({v, w} : Finset (Fin n)) ⊆ a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have ha_eq : a = {v, w} :=
        (Finset.eq_of_subset_of_card_le hsub2
          (by rw [← Finset.inter_eq_left.mpr haSubU, haU2, Finset.card_pair hwv.symm])).symm
      exact Finset.mem_filter.mpr ⟨ha_eq ▸ haLU, ha_eq ▸ haDisj⟩
    obtain ⟨z, hzU, hznA⟩ := hz_ex
    have hzv : z ≠ v := fun h => hznA (h ▸ hvA)
    -- z must be covered by some e ∈ I₀
    have hz_cov : ∃ e ∈ I₀, z ∈ e := by
      by_contra hz_uncov
      let p : Finset (Fin n) := {v, z}
      let I₁ := insert p I₀
      have hI₁_mem : I₁ ∈ Matchings := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset (hpair_disj z hzU hzv) hI₀_sub_disj), ?_⟩
        intro e₁ h₁ e₂ h₂ hne
        rw [Finset.mem_insert] at h₁ h₂
        rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
        · exact (hne rfl).elim
        · exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
            simp only [p, Finset.mem_insert, Finset.mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact hv_uncov ⟨e₂, h₂, hw2⟩
            · exact hz_uncov ⟨e₂, h₂, hw2⟩
        · exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
            simp only [p, Finset.mem_insert, Finset.mem_singleton] at hw2
            rcases hw2 with rfl | rfl
            · exact hv_uncov ⟨e₁, h₁, hw1⟩
            · exact hz_uncov ⟨e₁, h₁, hw1⟩
        · exact hI₀_pw e₁ h₁ e₂ h₂ hne
      have hlt : (covA I₀).card < (covA I₁).card := by
        apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => by
          have hy' := Finset.mem_filter.mp hy
          obtain ⟨e, he, hye⟩ := hy'.2
          exact Finset.mem_filter.mpr ⟨hy'.1, ⟨e, Finset.mem_insert_of_mem he, hye⟩⟩, fun heq => ?_⟩
        have hv_in : v ∈ covA I₁ := Finset.mem_filter.mpr
          ⟨hvA, ⟨p, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
        rw [← heq] at hv_in; exact hv_uncov (Finset.mem_filter.mp hv_in).2
      have := hI₀_max I₁ hI₁_mem; omega
    obtain ⟨e, heI₀, hze⟩ := hz_cov
    have hno_swap : ∀ u0 ∈ e, u0 ∈ U → u0 ≠ v → (∀ y ∈ e ∩ A, y = u0) → False := by
      intro u0 hu0e hu0U hu0v hall
      let p : Finset (Fin n) := {v, u0}
      let I₁ := insert p (I₀.erase e)
      have hI₁_mem : I₁ ∈ Matchings := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset (hpair_disj u0 hu0U hu0v) ((Finset.erase_subset _ _).trans hI₀_sub_disj)), ?_⟩
        intro e₁ h₁ e₂ h₂ hne
        rw [Finset.mem_insert] at h₁ h₂
        rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
        · exact (hne rfl).elim
        · exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
            simp only [p, Finset.mem_insert, Finset.mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact hv_uncov ⟨e₂, (Finset.mem_erase.mp h₂).2, hw2⟩
            · exact Finset.disjoint_left.mp (hI₀_pw e heI₀ e₂ (Finset.mem_erase.mp h₂).2
                (Finset.mem_erase.mp h₂).1.symm) hu0e hw2
        · exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
            simp only [p, Finset.mem_insert, Finset.mem_singleton] at hw2
            rcases hw2 with rfl | rfl
            · exact hv_uncov ⟨e₁, (Finset.mem_erase.mp h₁).2, hw1⟩
            · exact Finset.disjoint_left.mp (hI₀_pw e heI₀ e₁ (Finset.mem_erase.mp h₁).2
                (Finset.mem_erase.mp h₁).1.symm) hu0e hw1
        · exact hI₀_pw e₁ (Finset.mem_erase.mp h₁).2 e₂ (Finset.mem_erase.mp h₂).2 hne
      have hlt : (covA I₀).card < (covA I₁).card := by
        apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => ?_, fun heq => ?_⟩
        · have hy' := Finset.mem_filter.mp hy
          obtain ⟨e', he', hye'⟩ := hy'.2
          by_cases hee' : e' = e
          · have hy_eq : y = u0 := hall y (Finset.mem_inter.mpr ⟨hee' ▸ hye', hy'.1⟩)
            exact Finset.mem_filter.mpr ⟨hy'.1, ⟨p, Finset.mem_insert_self _ _,
              hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
          · exact Finset.mem_filter.mpr ⟨hy'.1, ⟨e', Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hee', he'⟩), hye'⟩⟩
        · have hv_in : v ∈ covA I₁ := Finset.mem_filter.mpr
            ⟨hvA, ⟨p, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
          rw [← heq] at hv_in; exact hv_uncov (Finset.mem_filter.mp hv_in).2
      have := hI₀_max I₁ hI₁_mem; omega
    by_cases heA_ne : (e ∩ A).Nonempty
    · obtain ⟨a₁, ha₁⟩ := heA_ne
      have ha₁e : a₁ ∈ e := (Finset.mem_inter.mp ha₁).1
      have ha₁A : a₁ ∈ A := (Finset.mem_inter.mp ha₁).2
      have ha₁U : a₁ ∈ U := (Finset.mem_filter.mp ha₁A).1
      have ha₁_full : (LU.filter (fun a => a₁ ∈ a)).card = U.card - 1 := (Finset.mem_filter.mp ha₁A).2.2
      have heU2 : (e ∩ U).card = 2 := inter_U_card_eq_two_of_full_deg L b hlin ha₁U ha₁_full (hI₀_sub_LU heI₀) ha₁e
      have heSubU : e ⊆ U := fun w hw => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ w, Finset.disjoint_left.mp (hI₀_disj_b e heI₀) hw⟩
      have he_card2 : e.card = 2 := by rw [← Finset.inter_eq_left.mpr heSubU]; exact heU2
      have ha₁_ne_z : a₁ ≠ z := fun h => hznA (h ▸ ha₁A)
      have he_eq : e = {a₁, z} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [he_card2, Finset.card_pair ha₁_ne_z])
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have ha₁_ne_v : a₁ ≠ v := fun h => hv_uncov ⟨e, heI₀, h ▸ ha₁e⟩
      exact hno_swap a₁ ha₁e ha₁U ha₁_ne_v fun y hy => by
        have hye : y ∈ e := (Finset.mem_inter.mp hy).1
        have hyA : y ∈ A := (Finset.mem_inter.mp hy).2
        rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hye
        rcases hye with rfl | rfl
        · rfl
        · exact (hznA hyA).elim
    · have hemp : e ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp heA_ne
      exact hno_swap z hze hzU hzv (fun y hy => by rw [hemp] at hy; exact (Finset.notMem_empty _ hy).elim)
  refine ⟨I₀, hI₀_sub_LU, hI₀_disj_b, hI₀_pw, ?_⟩
  intro y hyU hdy0
  have hle_all : (LU.filter (fun a => y ∈ a)).card ≤ U.card - 1 := deg_LU_at_y_le L b hlin hyU
  by_cases hfull : (LU.filter (fun a => y ∈ a)).card = U.card - 1
  · have hyA : y ∈ A := Finset.mem_filter.mpr ⟨hyU, hdy0, hfull⟩
    obtain ⟨e, heI₀, hye⟩ := hcov_all_A y hyA
    have hsub : (LU \ I₀).filter (fun a => y ∈ a) ⊆ (LU.filter (fun a => y ∈ a)).erase e := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have haSD := Finset.mem_sdiff.mp ha'.1
      exact Finset.mem_erase.mpr ⟨fun h => haSD.2 (h ▸ heI₀), Finset.mem_filter.mpr ⟨haSD.1, ha'.2⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hI₀_sub_LU heI₀, hye⟩)] at hle
    omega
  · have hsub : (LU \ I₀).filter (fun a => y ∈ a) ⊆ LU.filter (fun a => y ∈ a) := fun a ha => by
      have ha' := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha'.1).1, ha'.2⟩
    have hle := Finset.card_le_card hsub
    omega

/- ## Section 3: Shifted-Rank Bridge with Arbitrary Per-Column `bonus` & Equitable Tail -/

/-- Master shifted-rank bridge with arbitrary per-column `bonus : Fin n → ℕ`
satisfying `∀ y ∈ U, ((LU \ I₀).filter (y ∈ ·)).card + bonus y ≤ U.card - 1`. -/
theorem color_of_shifted_phi_bonus {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ e ∈ I₀, Disjoint e b)
    (hI₀_pw : ∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1))
    (hcU : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (bonus : Fin n → ℕ)
    (hbonus : ∀ y ∈ Finset.univ \ b,
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => y ∈ a)).card + bonus y ≤ (Finset.univ \ b).card - 1)
    (φ : Fin n × Fin n → ℕ)
    (hφ_lo :
      ∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card ≤ φ e ∧
        φ e < (Finset.univ \ b).card)
    (hφ_inj :
      ∀ e₁ ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
      ∀ e₂ ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
        e₁ ≠ e₂ → e₁.1 = e₂.1 → φ e₁ ≠ φ e₂)
    (hφ_cov :
      ∀ y ∈ Finset.univ \ b, ∀ j : ℕ, 1 ≤ j → j ≤ (Finset.univ \ b).card →
        j ≤ (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
              (fun e => e.2 = y ∧ φ e < j)).card +
            (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y)
    (hranksum : ∀ (G : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ G, rL e + rR e < (List e).card) →
      ∃ f : G → Fin (n - 1),
        (∀ e : G, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hright_sort : ∀ (G : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (G.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ G, rL e + rR e < B e)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU' := LU \ I₀
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hu2' : 2 ≤ U.card := hu2
  have hb_add_u : b.card + U.card = n := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hne_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hxb y hyU h =>
    Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
  let forbAt : Fin n → Finset (Fin (n - 1)) :=
    fun v => (LU'.attach.filter (fun A => v ∈ A.1)).image cU
  let List0 : Fin n × Fin n → Finset (Fin (n - 1)) :=
    fun p => Finset.univ \ (forbAt p.1 ∪ forbAt p.2)
  have hforb_le : ∀ v : Fin n, (forbAt v).card ≤ (LU'.filter (fun a => v ∈ a)).card := fun v => by
    calc (forbAt v).card ≤ (LU'.attach.filter (fun A => v ∈ A.1)).card := Finset.card_image_le
      _ = (LU'.filter (fun a => v ∈ a)).card := by
          apply Finset.card_bij (fun A _ => A.1)
          · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
          · intro A₁ _ A₂ _ h; exact Subtype.ext h
          · intro a ha
            have ha' := Finset.mem_filter.mp ha
            exact ⟨⟨a, ha'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ha'.2⟩, rfl⟩
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  have hforb_x : ∀ x : Fin n, (forbAt x).card ≤ dx x := fun x =>
    (hforb_le x).trans (Finset.card_le_card fun a ha => by
      have ha' := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha'.1).1, ha'.2⟩)
  let rL : Fin n × Fin n → ℕ := fun e => φ e - dx e.1
  let Bnd : Fin n × Fin n → ℕ := fun e => b.card - dx e.1 + bonus e.2
  have hB_le_List : ∀ e ∈ G, Bnd e ≤ (List0 e).card := by
    intro e he
    have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have hyU : e.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    have h1 : (List0 e).card = (n - 1) - (forbAt e.1 ∪ forbAt e.2).card := by
      dsimp only [List0]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : (forbAt e.1 ∪ forbAt e.2).card ≤ (forbAt e.1).card + (forbAt e.2).card :=
      Finset.card_union_le _ _
    have hfx : (forbAt e.1).card ≤ dx e.1 := hforb_x e.1
    have hdegx : (G.filter (fun p => p.1 = e.1)).card + 2 * dx e.1 ≤ U.card :=
      deg_G_add_two_mul_deg_LU_le L b hlin hxb
    have hfy : (forbAt e.2).card + bonus e.2 ≤ U.card - 1 :=
      (Nat.add_le_add_right (hforb_le e.2) _).trans (hbonus e.2 hyU)
    dsimp only [Bnd]
    omega
  have hrL_inj : ∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂ := by
    intro e₁ h₁ e₂ h₂ hne h1 heq
    have hlo1 : dx e₁.1 ≤ φ e₁ := (hφ_lo e₁ h₁).1
    have hlo2 : dx e₂.1 ≤ φ e₂ := (hφ_lo e₂ h₂).1
    dsimp only [rL] at heq
    have hφeq : φ e₁ = φ e₂ := by rw [h1] at hlo1 heq; omega
    exact hφ_inj e₁ h₁ e₂ h₂ hne h1 hφeq
  have hbud : ∀ y : Fin n, ∀ t : ℕ, (G.filter (fun e => e.2 = y ∧ Bnd e - rL e ≤ t)).card ≤ t := by
    intro y t
    by_cases hyU : y ∈ U
    · have hdy_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card :=
        deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
      by_cases htbig : b.card + bonus y ≤ t
      · have hle : (G.filter (fun e => e.2 = y ∧ Bnd e - rL e ≤ t)).card ≤
            (G.filter (fun e => e.2 = y)).card :=
          Finset.card_le_card fun e he => by
            have he' := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨he'.1, he'.2.1⟩
        omega
      · set j := b.card + bonus y - t with hj_def
        have hj1 : 1 ≤ j := by omega
        have hpart : (G.filter (fun e => e.2 = y ∧ φ e < j)).card +
            (G.filter (fun e => e.2 = y ∧ j ≤ φ e)).card = (G.filter (fun e => e.2 = y)).card := by
          have hd : Disjoint (G.filter (fun e => e.2 = y ∧ φ e < j))
              (G.filter (fun e => e.2 = y ∧ j ≤ φ e)) :=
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
        have hsub : G.filter (fun e => e.2 = y ∧ Bnd e - rL e ≤ t) ⊆
            G.filter (fun e => e.2 = y ∧ j ≤ φ e) := by
          intro e he
          have he' := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨he'.1, he'.2.1, ?_⟩
          have hlo : dx e.1 ≤ φ e := (hφ_lo e he'.1).1
          have hhi : φ e < U.card := (hφ_lo e he'.1).2
          have hkey := he'.2.2
          dsimp only [Bnd, rL] at hkey
          rw [he'.2.1] at hkey
          omega
        have hcov_j : j ≤ (G.filter (fun e => e.2 = y ∧ φ e < j)).card + dy y + bonus y := by
          by_cases hju : j ≤ U.card
          · exact hφ_cov y hyU j hj1 hju
          · have hall : G.filter (fun e => e.2 = y ∧ φ e < j) = G.filter (fun e => e.2 = y) := by
              ext e; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩
                have hltU : φ e < U.card := (hφ_lo e h1).2
                exact ⟨h1, h2, by omega⟩
            rw [hall]; omega
        have hle := Finset.card_le_card hsub
        omega
    · have hemp : G.filter (fun e => e.2 = y ∧ Bnd e - rL e ≤ t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have he' := Finset.mem_filter.mp he
        exact hyU (he'.2.1 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp he'.1).1).2)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨rR, hrR_inj, hsum_B⟩ := hright_sort G rL Bnd hbud
  obtain ⟨fG, hfGL, hfGprop⟩ := hranksum G List0 rL rR hrL_inj hrR_inj
    (fun e he => lt_of_lt_of_le (hsum_B e he) (hB_le_List e he))
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ p ∈ G, a = ({p.1, p.2} : Finset (Fin n)) := by
    intro a ha hab haLU
    have hUle1 : (a ∩ U).card ≤ 1 := by
      by_contra hge2; exact haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, by omega⟩)
    have hble1 : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hsum : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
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
      have hnot := (Finset.mem_sdiff.mp (hfGL ⟨pB, hpBG⟩)).2
      obtain ⟨v, hv⟩ := hmeet
      have hvA : v ∈ A.1 := (Finset.mem_inter.mp hv).1
      have hvB : v ∈ ({pB.1, pB.2} : Finset (Fin n)) := hpBeq ▸ (Finset.mem_inter.mp hv).2
      rw [Finset.mem_insert, Finset.mem_singleton] at hvB
      rcases hvB with rfl | rfl
      · exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨A.1, hA2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvA⟩, hfc⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨A.1, hA2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvA⟩, hfc⟩))
    · rw [dif_neg hA2, dif_pos hB2]
      intro heq
      have hGexA : ∃ p ∈ G, A.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass A.1 A.2 (fun hb' => hA1 (Or.inl hb'))
          (fun hLU => hA2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hA1 (Or.inr hI)⟩))
      set pA := Classical.choose hGexA
      have hpAG : pA ∈ G := (Classical.choose_spec hGexA).1
      have hpAeq : A.1 = ({pA.1, pA.2} : Finset (Fin n)) := (Classical.choose_spec hGexA).2
      have hfc : fG ⟨pA, hpAG⟩ = cU ⟨B.1, hB2⟩ := hlift_inj heq
      have hnot := (Finset.mem_sdiff.mp (hfGL ⟨pA, hpAG⟩)).2
      obtain ⟨v, hv⟩ := hmeet
      have hvB : v ∈ B.1 := (Finset.mem_inter.mp hv).2
      have hvA : v ∈ ({pA.1, pA.2} : Finset (Fin n)) := hpAeq ▸ (Finset.mem_inter.mp hv).1
      rw [Finset.mem_insert, Finset.mem_singleton] at hvA
      rcases hvA with rfl | rfl
      · exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨B.1, hB2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvB⟩, hfc.symm⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨B.1, hB2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvB⟩, hfc.symm⟩))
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
      exact hfGprop ⟨pA, hpAG⟩ ⟨pB, hpBG⟩ hpne hshare (hlift_inj heq)

/-- General Equitable-Tail Closure (`color_of_E01_tail`): for any `D_b ≤ 2` large-block space
(`3 ≤ |U| ≤ |b|`), any `(I₀, cU, bonus)` and ANY early allocation `(E01, φ01)` on `G` with:
- `E01 ⊆ G`, left-injective `φ01` on `E01` with `dx e.1 ≤ φ01 e < 2`,
- residual left degrees `≤ |U| - 2` in `G \ E01`,
- `∀ y ∈ U, 1 ≤ dy y + bonus y` and `2 ≤ (E01.filter (·.2 = y)).card + dy y + bonus y`,
vertex-equitable `(|U| - 2)`-coloring on `G \ E01` yields a full proper `n`-coloring of `L`. -/
theorem color_of_E01_tail {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu3 : 3 ≤ (Finset.univ \ b).card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ e ∈ I₀, Disjoint e b)
    (hI₀_pw : ∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1))
    (hcU : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (bonus : Fin n → ℕ)
    (hbonus : ∀ y ∈ Finset.univ \ b,
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => y ∈ a)).card + bonus y ≤ (Finset.univ \ b).card - 1)
    (E01 : Finset (Fin n × Fin n)) (φ01 : Fin n × Fin n → ℕ)
    (hE01_sub : E01 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hφ01_rng : ∀ e ∈ E01,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card ≤ φ01 e ∧
      φ01 e < 2)
    (hφ01_inj : ∀ e₁ ∈ E01, ∀ e₂ ∈ E01, e₁ ≠ e₂ → e₁.1 = e₂.1 → φ01 e₁ ≠ φ01 e₂)
    (hL_rem : ∀ a : Fin n,
      ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ E01).filter
        (fun e => e.1 = a)).card ≤ (Finset.univ \ b).card - 2)
    (hcov1 : ∀ y ∈ Finset.univ \ b,
      1 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y)
    (hcov2 : ∀ y ∈ Finset.univ \ b,
      2 ≤ (E01.filter (fun e => e.2 = y)).card +
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y)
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
    (hranksum : ∀ (G : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ G, rL e + rR e < (List e).card) →
      ∃ f : G → Fin (n - 1),
        (∀ e : G, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hright_sort : ∀ (G : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (G.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ G, rL e + rR e < B e)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let G' : Finset (Fin n × Fin n) := G \ E01
  have hu_ge3 : 3 ≤ u := hu3
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  obtain ⟨c', hc'_inj, hc'_eq⟩ := hveq G' (u - 2) (by omega) hL_rem
  let φ : Fin n × Fin n → ℕ := fun e =>
    if e ∈ E01 then φ01 e else if hG' : e ∈ G' then (c' ⟨e, hG'⟩).val + 2 else 0
  refine color_of_shifted_phi_bonus L b hb hsize hlin hcov h2b (by omega) I₀ hI₀_sub hI₀_disj_b hI₀_pw
    cU hcU bonus hbonus φ ?_ ?_ ?_ hranksum hright_sort
  · intro e he
    dsimp only [φ]
    by_cases hE : e ∈ E01
    · rw [if_pos hE]
      have h1 : dx e.1 ≤ φ01 e ∧ φ01 e < 2 := hφ01_rng e hE
      change dx e.1 ≤ φ01 e ∧ φ01 e < u; omega
    · rw [if_neg hE]
      have hG' : e ∈ G' := Finset.mem_sdiff.mpr ⟨he, hE⟩
      rw [dif_pos hG']
      have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
      have hdx2 : dx e.1 ≤ 2 := hdb e.1 hxb
      have hcLt : (c' ⟨e, hG'⟩).val < u - 2 := (c' ⟨e, hG'⟩).isLt
      change dx e.1 ≤ _ ∧ _ < u; omega
  · intro e₁ h₁ e₂ h₂ hne h1eq heq
    dsimp only [φ] at heq
    by_cases hE1 : e₁ ∈ E01 <;> by_cases hE2 : e₂ ∈ E01
    · rw [if_pos hE1, if_pos hE2] at heq; exact hφ01_inj e₁ hE1 e₂ hE2 hne h1eq heq
    · rw [if_pos hE1, if_neg hE2] at heq
      have hG'2 : e₂ ∈ G' := Finset.mem_sdiff.mpr ⟨h₂, hE2⟩
      rw [dif_pos hG'2] at heq; have := (hφ01_rng e₁ hE1).2; omega
    · rw [if_neg hE1, if_pos hE2] at heq
      have hG'1 : e₁ ∈ G' := Finset.mem_sdiff.mpr ⟨h₁, hE1⟩
      rw [dif_pos hG'1] at heq; have := (hφ01_rng e₂ hE2).2; omega
    · rw [if_neg hE1, if_neg hE2] at heq
      have hG'1 : e₁ ∈ G' := Finset.mem_sdiff.mpr ⟨h₁, hE1⟩
      have hG'2 : e₂ ∈ G' := Finset.mem_sdiff.mpr ⟨h₂, hE2⟩
      rw [dif_pos hG'1, dif_pos hG'2] at heq
      exact hc'_inj ⟨e₁, hG'1⟩ ⟨e₂, hG'2⟩ (fun h => hne (Subtype.mk.inj h)) h1eq (Fin.ext (by omega))
  · intro y hyU j hj1 hju
    have hju' : j ≤ u := hju
    change j ≤ (G.filter (fun e => e.2 = y ∧ φ e < j)).card + dy y + bonus y
    by_cases hj2 : j = 1
    · have h1 : 1 ≤ dy y + bonus y := hcov1 y hyU
      subst hj2; change 1 ≤ _ + dy y + bonus y; omega
    · have hj_ge2 : 2 ≤ j := by omega
      let c01 := (E01.filter (fun e => e.2 = y)).card
      let Dy := (G'.filter (fun e => e.2 = y)).card
      have hc01_ge : 2 ≤ c01 + dy y + bonus y := hcov2 y hyU
      have hG_split_y : c01 + Dy = (G.filter (fun e => e.2 = y)).card := by
        have hd : Disjoint (E01.filter (fun e => e.2 = y)) (G'.filter (fun e => e.2 = y)) :=
          Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
        dsimp only [c01, Dy]
        rw [← Finset.card_union_of_disjoint hd]
        congr 1; ext e
        simp only [Finset.mem_union, Finset.mem_filter, G', Finset.mem_sdiff]
        constructor
        · rintro (⟨hE, hy⟩ | ⟨⟨hG, _⟩, hy⟩)
          · exact ⟨hE01_sub hE, hy⟩
          · exact ⟨hG, hy⟩
        · rintro ⟨hG, hy⟩
          by_cases hE : e ∈ E01
          · exact Or.inl ⟨hE, hy⟩
          · exact Or.inr ⟨⟨hG, hE⟩, hy⟩
      have hdy_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card :=
        deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
      let countLt := (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 2)).card
      let countGe := (G'.attach.filter (fun e => e.1.2 = y ∧ j - 2 ≤ (c' e).val)).card
      have hcount_sum : countLt + countGe = Dy := by
        have hd : Disjoint (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 2))
            (G'.attach.filter (fun e => e.1.2 = y ∧ j - 2 ≤ (c' e).val)) :=
          Finset.disjoint_left.mpr fun e h1 h2 => by
            have a := (Finset.mem_filter.mp h1).2.2
            have b := (Finset.mem_filter.mp h2).2.2
            omega
        dsimp only [countLt, countGe, Dy]
        rw [← Finset.card_union_of_disjoint hd]
        have hun : (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 2)) ∪
            (G'.attach.filter (fun e => e.1.2 = y ∧ j - 2 ≤ (c' e).val)) =
            G'.attach.filter (fun e => e.1.2 = y) := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            rcases lt_or_ge (c' e).val (j - 2) with h | h
            · exact Or.inl ⟨h1, h2, h⟩
            · exact Or.inr ⟨h1, h2, h⟩
        rw [hun]
        apply Finset.card_bij (fun e _ => e.1)
        · intro e he; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          have he' := Finset.mem_filter.mp he
          exact ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he'.2⟩, rfl⟩
      have hlt_le_phi : c01 + countLt ≤ (G.filter (fun e => e.2 = y ∧ φ e < j)).card := by
        let A := E01.filter (fun e => e.2 = y)
        let Bset := (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 2)).image Subtype.val
        have hBcard : Bset.card = countLt := Finset.card_image_of_injective _ Subtype.val_injective
        have hAB_disj : Disjoint A Bset := Finset.disjoint_left.mpr fun e hA hB => by
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
          exact (Finset.mem_sdiff.mp z.2).2 (Finset.mem_filter.mp hA).1
        have hAB_sub : A ∪ Bset ⊆ G.filter (fun e => e.2 = y ∧ φ e < j) := by
          intro e he
          rcases Finset.mem_union.mp he with hA | hB
          · have hA' := Finset.mem_filter.mp hA
            refine Finset.mem_filter.mpr ⟨hE01_sub hA'.1, hA'.2, ?_⟩
            dsimp only [φ]; rw [if_pos hA'.1]; have := (hφ01_rng e hA'.1).2; omega
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hB
            have hz' := Finset.mem_filter.mp hz
            have hnotE : z.1 ∉ E01 := (Finset.mem_sdiff.mp z.2).2
            refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hz'.2.1, ?_⟩
            dsimp only [φ]; rw [if_neg hnotE, dif_pos z.2]
            have hz_eta : (⟨z.1, z.2⟩ : G') = z := Subtype.eta z z.2
            rw [hz_eta]
            have hltc : (c' z).val < j - 2 := hz'.2.2
            omega
        calc c01 + countLt = A.card + Bset.card := by rw [hBcard]
          _ = (A ∪ Bset).card := (Finset.card_union_of_disjoint hAB_disj).symm
          _ ≤ (G.filter (fun e => e.2 = y ∧ φ e < j)).card := Finset.card_le_card hAB_sub
      let Slt : Finset (Fin (u - 2)) := Finset.univ.filter (fun γ => γ.val < j - 2)
      let Sge : Finset (Fin (u - 2)) := Finset.univ.filter (fun γ => j - 2 ≤ γ.val)
      have hSlt_card : Slt.card = j - 2 := by
        rw [← Finset.card_range (j - 2)]
        apply Finset.card_bij (fun γ _ => γ.val)
        · intro γ hγ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hγ).2
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      have hSge_card : Sge.card = u - j := by
        have hd : Disjoint Slt Sge := Finset.disjoint_left.mpr fun γ h1 h2 => by
          have a := (Finset.mem_filter.mp h1).2
          have b := (Finset.mem_filter.mp h2).2
          omega
        have hun : Slt ∪ Sge = Finset.univ := by
          ext γ; simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact lt_or_ge γ.val (j - 2)
        have htot := Finset.card_union_of_disjoint hd
        rw [hun, Finset.card_univ, Fintype.card_fin, hSlt_card] at htot
        omega
      let fib : Fin (u - 2) → Finset G' := fun γ => G'.attach.filter (fun e => e.1.2 = y ∧ c' e = γ)
      have hfib_pw : ∀ S : Finset (Fin (u - 2)), Set.PairwiseDisjoint (S : Set (Fin (u - 2))) fib :=
        fun _ γ₁ _ γ₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      have hcountLt_eq : countLt = ∑ γ ∈ Slt, (fib γ).card := by
        dsimp only [countLt]
        rw [← Finset.card_biUnion (hfib_pw Slt)]
        congr 1; ext e
        simp only [Finset.mem_biUnion, Slt, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach]
        constructor
        · rintro ⟨hy, hlt⟩; exact ⟨c' e, hlt, hy, rfl⟩
        · rintro ⟨γ, hlt, hy, rfl⟩; exact ⟨hy, hlt⟩
      have hcountGe_eq : countGe = ∑ γ ∈ Sge, (fib γ).card := by
        dsimp only [countGe]
        rw [← Finset.card_biUnion (hfib_pw Sge)]
        congr 1; ext e
        simp only [Finset.mem_biUnion, Sge, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach]
        constructor
        · rintro ⟨hy, hge⟩; exact ⟨c' e, hge, hy, rfl⟩
        · rintro ⟨γ, hge, hy, rfl⟩; exact ⟨hy, hge⟩
      by_cases hDy : u - 2 ≤ Dy
      · have hdiv1 : 1 ≤ Dy / (u - 2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hlt_ge : j - 2 ≤ countLt := by
          rw [hcountLt_eq]
          calc j - 2 = ∑ _γ ∈ Slt, 1 := by simp [hSlt_card]
            _ ≤ ∑ γ ∈ Slt, (fib γ).card := Finset.sum_le_sum fun γ _ => le_trans hdiv1 (hc'_eq y γ).1
        omega
      · have hdiv0 : Dy / (u - 2) = 0 := Nat.div_eq_of_lt (by omega)
        have hge_le : countGe ≤ u - j := by
          rw [hcountGe_eq]
          calc ∑ γ ∈ Sge, (fib γ).card ≤ ∑ _γ ∈ Sge, 1 := Finset.sum_le_sum fun γ _ => by
                have := (hc'_eq y γ).2
                rw [show (G'.filter (fun e => e.2 = y)).card = Dy from rfl, hdiv0] at this
                omega
            _ = u - j := by simp [hSge_card]
        omega

/- ## Section 4: Complete `|U₀| ≤ 2|B₀| + |B₁|` and `U₀ = ∅` Closure for `D_b ≤ 2` -/

lemma exists_matching_of_nonadj_le_one {n : ℕ}
    (B₁ Urem : Finset (Fin n)) (G : Finset (Fin n × Fin n))
    (hcard : Urem.card = 0 ∨ Urem.card + 1 ≤ B₁.card)
    (hnonadj : ∀ y ∈ Urem, (B₁.filter (fun x => (x, y) ∉ G)).card ≤ 1) :
    ∃ f : Fin n → Fin n,
      (∀ y ∈ Urem, f y ∈ B₁ ∧ (f y, y) ∈ G) ∧
      (∀ y₁ ∈ Urem, ∀ y₂ ∈ Urem, y₁ ≠ y₂ → f y₁ ≠ f y₂) := by
  induction Urem using Finset.induction_on with
  | empty =>
    exact ⟨id, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert y S hyS ih =>
    have hcard_ins : (insert y S).card = S.card + 1 := Finset.card_insert_of_notMem hyS
    have hS_bound : S.card + 2 ≤ B₁.card := by rcases hcard with h0 | hle <;> omega
    obtain ⟨f', hf'_mem, hf'_inj⟩ := ih (Or.inr (by omega))
      (fun z hz => hnonadj z (Finset.mem_insert_of_mem hz))
    let used : Finset (Fin n) := S.image f'
    let bad : Finset (Fin n) := B₁.filter (fun x => (x, y) ∉ G)
    have hused_card : used.card ≤ S.card := Finset.card_image_le
    have hbad_card : bad.card ≤ 1 := hnonadj y (Finset.mem_insert_self y S)
    have hub_card : (used ∪ bad).card < B₁.card := by
      have := Finset.card_union_le used bad; omega
    have hne : (B₁ \ (used ∪ bad)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    obtain ⟨x, hx⟩ := hne
    have hxB1 : x ∈ B₁ := (Finset.mem_sdiff.mp hx).1
    have hxnot : x ∉ used ∪ bad := (Finset.mem_sdiff.mp hx).2
    have hxyG : (x, y) ∈ G := by
      by_contra hnot
      exact hxnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB1, hnot⟩))
    refine ⟨fun z => if z = y then x else f' z, ?_, ?_⟩
    · intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hzS
      · simp [hxB1, hxyG]
      · have hne_zy : z ≠ y := fun h => hyS (h ▸ hzS)
        simp [hne_zy, hf'_mem z hzS]
    · intro y₁ h₁ y₂ h₂ hne12
      rw [Finset.mem_insert] at h₁ h₂
      rcases h₁ with rfl | h₁S <;> rcases h₂ with rfl | h₂S
      · exact (hne12 rfl).elim
      · have hne2 : y₂ ≠ y₁ := fun h => hyS (h ▸ h₂S)
        simp only [ite_true, if_neg hne2]
        intro heq
        exact hxnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y₂, h₂S, heq.symm⟩))
      · have hne1 : y₁ ≠ y₂ := fun h => hyS (h ▸ h₁S)
        simp only [if_neg hne1, ite_true]
        intro heq
        exact hxnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y₁, h₁S, heq⟩))
      · have hne1 : y₁ ≠ y := fun h => hyS (h ▸ h₁S)
        have hne2 : y₂ ≠ y := fun h => hyS (h ▸ h₂S)
        simp only [if_neg hne1, if_neg hne2]
        exact hf'_inj y₁ h₁S y₂ h₂S hne12

/-- Double counting: in `D_b ≤ 2` with `|U| ≤ |b|`, if `|U_{≥2}| ≤ 1` then
`|U_{≤1}| + 1 ≤ 2 * |B₀| + |B₁|`. -/
lemma two_B0_add_B1_gt_Ule1_of_Uge2_le_one {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (h2b : n ≤ 2 * b.card)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (hUge2_le : ((Finset.univ \ b).filter (fun y =>
      2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card)).card ≤ 1) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
    let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
    let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
    Ule1.card + 1 ≤ 2 * B₀.card + B₁.card := by
  intro U LU B₀ B₁ Ule1
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let LU_b := LU.filter (fun a => (a ∩ b).Nonempty)
  let B₂ := b.filter (fun x => dx x = 2)
  have hu2' : 2 ≤ U.card := hu2
  have hu2' : 2 ≤ U.card := hu2
  have hb_add_u : b.card + U.card = n := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  -- 1. ∑ x ∈ b, dx x = LU_b.card
  have hsum_dx : ∑ x ∈ b, dx x = LU_b.card := by
    have hswap : ∑ x ∈ b, (LU_b.filter (fun a => x ∈ a)).card =
        ∑ a ∈ LU_b, (b.filter (fun x => x ∈ a)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hdx_eq : ∀ x ∈ b, dx x = (LU_b.filter (fun a => x ∈ a)).card := fun x hxb => by
      dsimp only [dx]; congr 1; ext a; simp only [LU_b, Finset.mem_filter]
      constructor
      · rintro ⟨haLU, hxa⟩; exact ⟨⟨haLU, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩⟩, hxa⟩
      · rintro ⟨⟨haLU, _⟩, hxa⟩; exact ⟨haLU, hxa⟩
    have ha_one : ∀ a ∈ LU_b, (b.filter (fun x => x ∈ a)).card = 1 := fun a ha => by
      have haLU : a ∈ LU := (Finset.mem_filter.mp ha).1
      have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
      have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).1
      have heq : b.filter (fun x => x ∈ a) = a ∩ b := by ext x; simp [and_comm]
      rw [heq]
      have h1 : (a ∩ b).card ≤ 1 := hlin a haL b hb hab
      have hpos : 0 < (a ∩ b).card := Finset.card_pos.mpr (Finset.mem_filter.mp ha).2
      omega
    calc ∑ x ∈ b, dx x = ∑ x ∈ b, (LU_b.filter (fun a => x ∈ a)).card := Finset.sum_congr rfl hdx_eq
      _ = ∑ a ∈ LU_b, (b.filter (fun x => x ∈ a)).card := hswap
      _ = ∑ _a ∈ LU_b, 1 := Finset.sum_congr rfl ha_one
      _ = LU_b.card := by simp
  -- 2. ∑ x ∈ b, dx x = B₁.card + 2 * B₂.card and B₀.card + B₁.card + B₂.card = b.card
  have hd01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
    have ha : dx x = 0 := (Finset.mem_filter.mp h0).2
    have hb' : dx x = 1 := (Finset.mem_filter.mp h1).2
    omega
  have hd012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.mpr fun x h01 h2 => by
    have hc : dx x = 2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have ha : dx x = 0 := (Finset.mem_filter.mp h0).2; omega
    · have hb' : dx x = 1 := (Finset.mem_filter.mp h1).2; omega
  have hunB : (B₀ ∪ B₁) ∪ B₂ = b := by
    ext x; simp only [B₀, B₁, B₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h2 : dx x ≤ 2 := hdb x hx
      by_cases h0 : dx x = 0
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · by_cases h1 : dx x = 1
        · exact Or.inl (Or.inr ⟨hx, h1⟩)
        · exact Or.inr ⟨hx, by omega⟩
  have hB_sum : B₀.card + B₁.card + B₂.card = b.card := by
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hunB]
  have hdx_val : ∑ x ∈ b, dx x = B₁.card + 2 * B₂.card := by
    rw [← hunB, Finset.sum_union hd012, Finset.sum_union hd01]
    have s0 : ∑ x ∈ B₀, dx x = 0 := Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2
    have s1 : ∑ x ∈ B₁, dx x = B₁.card := by
      calc ∑ x ∈ B₁, dx x = ∑ _x ∈ B₁, 1 := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = B₁.card := by simp
    have s2 : ∑ x ∈ B₂, dx x = 2 * B₂.card := by
      calc ∑ x ∈ B₂, dx x = ∑ _x ∈ B₂, 2 := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = 2 * B₂.card := by simp [mul_comm]
    omega
  -- 3. 2 * LU_b.card ≤ ∑ y ∈ U, dy y
  have h2LUb : 2 * LU_b.card ≤ ∑ y ∈ U, dy y := by
    have hswap : ∑ y ∈ U, (LU_b.filter (fun a => y ∈ a)).card =
        ∑ a ∈ LU_b, (U.filter (fun y => y ∈ a)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hdy_eq : ∀ y ∈ U, dy y = (LU_b.filter (fun a => y ∈ a)).card := fun y _ => by
      dsimp only [dy]; congr 1; ext a; simp only [LU_b, Finset.mem_filter]; tauto
    calc 2 * LU_b.card = ∑ _a ∈ LU_b, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ LU_b, (U.filter (fun y => y ∈ a)).card := Finset.sum_le_sum fun a ha => by
          have heq : U.filter (fun y => y ∈ a) = a ∩ U := by ext y; simp [and_comm]
          rw [heq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      _ = ∑ y ∈ U, (LU_b.filter (fun a => y ∈ a)).card := hswap.symm
      _ = ∑ y ∈ U, dy y := Finset.sum_congr rfl fun y hy => (hdy_eq y hy).symm
  -- 4. ∑ y ∈ U, dy y ≤ 2 * (U.card - 1) from |U_{≥2}| ≤ 1
  let Uge2 := U.filter (fun y => 2 ≤ dy y)
  have hsum_dy_le : ∑ y ∈ U, dy y ≤ 2 * (U.card - 1) := by
    have hd : Disjoint Ule1 Uge2 := Finset.disjoint_left.mpr fun y h1 h2 => by
      have ha : dy y ≤ 1 := (Finset.mem_filter.mp h1).2
      have hb' : 2 ≤ dy y := (Finset.mem_filter.mp h2).2
      omega
    have hun : Ule1 ∪ Uge2 = U := by
      ext y; simp only [Ule1, Uge2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hy; by_cases h1 : dy y ≤ 1
        · exact Or.inl ⟨hy, h1⟩
        · exact Or.inr ⟨hy, by omega⟩
    have hsum_split : ∑ y ∈ U, dy y = ∑ y ∈ Ule1, dy y + ∑ y ∈ Uge2, dy y := by
      rw [← hun, Finset.sum_union hd]
    have h1 : ∑ y ∈ Ule1, dy y ≤ Ule1.card := by
      calc ∑ y ∈ Ule1, dy y ≤ ∑ _y ∈ Ule1, 1 := Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
        _ = Ule1.card := by simp
    have h2 : ∑ y ∈ Uge2, dy y ≤ Uge2.card * (U.card - 1) := by
      calc ∑ y ∈ Uge2, dy y ≤ ∑ _y ∈ Uge2, (U.card - 1) := Finset.sum_le_sum fun y hy => by
            have hsub : LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) ⊆ LU.filter (fun a => y ∈ a) :=
              fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩
            exact (Finset.card_le_card hsub).trans (deg_LU_at_y_le L b hlin (Finset.mem_filter.mp hy).1)
        _ = Uge2.card * (U.card - 1) := by simp
    have hcard_un : Ule1.card + Uge2.card = U.card := by rw [← Finset.card_union_of_disjoint hd, hun]
    have hge2_le1 : Uge2.card ≤ 1 := hUge2_le
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hge2_le1 with h0 | h1'
    · rw [h0] at h2 hcard_un; omega
    · rw [h1'] at h2 hcard_un; omega
  have hUle1_le : Ule1.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

set_option maxHeartbeats 600000 in
/-- Theorem 5 (`color_of_U0_le_two_B0_add_B1`): closes EVERY `D_b ≤ 2` large-block complete linear
space (`3 ≤ |U| ≤ |b|`, `LU_b` nonempty, given ANY proper `(n - 1)`-coloring of `LU`) whenever
`|U₀| ≤ 2 * |B₀| + |B₁|` — INCLUDING tight equality with ZERO exceptions! -/
theorem color_of_U0_le_two_B0_add_B1 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu3 : 3 ≤ (Finset.univ \ b).card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (hLUb_ne : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => (a ∩ b).Nonempty)).Nonempty)
    (hU0_le :
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let U₀ := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
      U₀.card ≤ 2 * B₀.card + B₁.card)
    (hcU_LU : ∃ cU : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) → Fin (n - 1),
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
    (hranksum : ∀ (G : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ G, rL e + rR e < (List e).card) →
      ∃ f : G → Fin (n - 1),
        (∀ e : G, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hright_sort : ∀ (G : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (G.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ G, rL e + rR e < B e)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  let U₀ := U.filter (fun y => dy y = 0)
  let Ule1 := U.filter (fun y => dy y ≤ 1)
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hu_ge3 : 3 ≤ u := hu3
  have hu_pos : 0 < u := by omega
  obtain ⟨cU_all, hcU_all⟩ := hcU_LU
  -- Helper: build E01_0 from B₀ covering a prefix of any target subset T ⊆ U
  have hbuild_E01 : ∀ (T : Finset (Fin n)), T ⊆ U →
      (T.card ≤ 2 * B₀.card ∨ T.card + 1 ≤ 2 * B₀.card + B₁.card ∨ (T ⊆ U₀ ∧ T.card ≤ 2 * B₀.card + B₁.card)) →
      (∀ y ∈ T, dy y ≤ 1) →
      ∃ (E01 : Finset (Fin n × Fin n)) (φ01 : Fin n × Fin n → ℕ),
        E01 ⊆ G ∧
        (∀ e ∈ E01, dx e.1 ≤ φ01 e ∧ φ01 e < 2) ∧
        (∀ e₁ ∈ E01, ∀ e₂ ∈ E01, e₁ ≠ e₂ → e₁.1 = e₂.1 → φ01 e₁ ≠ φ01 e₂) ∧
        (∀ a : Fin n, ((G \ E01).filter (fun e => e.1 = a)).card ≤ u - 2) ∧
        (∀ y ∈ T, 1 ≤ (E01.filter (fun e => e.2 = y)).card) := by
    intro T hTU hTcond hTdy1
    have hU_split : T.card + (U \ T).card = u := by
      rw [Finset.card_sdiff_of_subset hTU]; have := Finset.card_le_card hTU; omega
    let e1 : T ≃ Fin T.card := T.equivFin
    let e2 : ↑(U \ T) ≃ Fin (U \ T).card := (U \ T).equivFin
    let yOf : Fin u → Fin n := fun idx =>
      if h : idx.val < T.card then (e1.symm ⟨idx.val, h⟩).1
      else (e2.symm ⟨idx.val - T.card, by have := idx.isLt; omega⟩).1
    have hyOf_mem : ∀ idx : Fin u, yOf idx ∈ U := fun idx => by
      dsimp only [yOf]; split_ifs with h
      · exact hTU (e1.symm ⟨idx.val, h⟩).2
      · exact (Finset.mem_sdiff.mp (e2.symm ⟨idx.val - T.card, by have := idx.isLt; omega⟩).2).1
    have hyOf_inj : Function.Injective yOf := by
      intro i j heq
      dsimp only [yOf] at heq
      by_cases hi : i.val < T.card <;> by_cases hj : j.val < T.card
      · rw [dif_pos hi, dif_pos hj] at heq
        exact Fin.ext (Fin.mk.inj (e1.symm.injective (Subtype.ext heq)))
      · rw [dif_pos hi, dif_neg hj] at heq
        exact ((Finset.mem_sdiff.mp (e2.symm ⟨j.val - T.card, by have := j.isLt; omega⟩).2).2
          (heq ▸ (e1.symm ⟨i.val, hi⟩).2)).elim
      · rw [dif_neg hi, dif_pos hj] at heq
        exact ((Finset.mem_sdiff.mp (e2.symm ⟨i.val - T.card, by have := i.isLt; omega⟩).2).2
          (heq.symm ▸ (e1.symm ⟨j.val, hj⟩).2)).elim
      · rw [dif_neg hi, dif_neg hj] at heq
        have hfin := Fin.mk.inj (e2.symm.injective
          (Subtype.ext heq : (e2.symm ⟨i.val - T.card, by have := i.isLt; omega⟩ : ↑(U \ T)) =
            e2.symm ⟨j.val - T.card, by have := j.isLt; omega⟩))
        exact Fin.ext (by omega)
    let eB0 : B₀ ≃ Fin B₀.card := B₀.equivFin
    let y0 : B₀ → Fin n := fun x => yOf ⟨(2 * (eB0 x).val) % u, Nat.mod_lt _ hu_pos⟩
    let y1 : B₀ → Fin n := fun x => yOf ⟨(2 * (eB0 x).val + 1) % u, Nat.mod_lt _ hu_pos⟩
    have hy0_ne_y1 : ∀ x : B₀, y0 x ≠ y1 x := fun x heq => by
      have hfin := Fin.mk.inj (hyOf_inj heq)
      have hrem : (2 * (eB0 x).val) % u < u := Nat.mod_lt _ hu_pos
      have h1 : (2 * (eB0 x).val + 1) % u = ((2 * (eB0 x).val) % u + 1) % u := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < u by omega)]
      rw [h1] at hfin
      by_cases hlt : (2 * (eB0 x).val) % u + 1 < u
      · rw [Nat.mod_eq_of_lt hlt] at hfin; omega
      · have hequ : (2 * (eB0 x).val) % u + 1 = u := by omega
        rw [hequ, Nat.mod_self] at hfin; omega
    let E01_0 : Finset (Fin n × Fin n) := B₀.attach.biUnion (fun x => {(x.1, y0 x), (x.1, y1 x)})
    have hE01_0_sub : E01_0 ⊆ G := by
      intro e he
      obtain ⟨x, _, hmem⟩ := Finset.mem_biUnion.mp he
      have hxB0 := Finset.mem_filter.mp x.2
      have hx0 : ∀ a ∈ LU, x.1 ∉ a := fun a ha hxa => by
        have hpos : 0 < dx x.1 := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hxa⟩⟩
        have hx0' : dx x.1 = 0 := hxB0.2
        omega
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact mem_G_of_mem_B0 L b hb hlin hcov hxB0.1 (hyOf_mem _) hx0
      · exact mem_G_of_mem_B0 L b hb hlin hcov hxB0.1 (hyOf_mem _) hx0
    let Urem : Finset (Fin n) := T.attach.filter (fun y => 2 * B₀.card ≤ (e1 y).val) |>.image Subtype.val
    have hUrem_sub : Urem ⊆ T := fun y hy => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy; exact z.2
    have hUrem_card : Urem.card = T.card - 2 * B₀.card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have hbij : (T.attach.filter (fun y => 2 * B₀.card ≤ (e1 y).val)).card =
          ((Finset.univ : Finset (Fin T.card)).filter (fun i => 2 * B₀.card ≤ i.val)).card := by
        apply Finset.card_bij (fun y _ => e1 y)
        · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        · intro a _ b _ h; exact e1.injective h
        · intro i hi
          refine ⟨e1.symm i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, e1.apply_symm_apply i⟩
          rw [e1.apply_symm_apply]; exact (Finset.mem_filter.mp hi).2
      rw [hbij]
      have htot : ((Finset.univ : Finset (Fin T.card)).filter (fun i => i.val < 2 * B₀.card)).card +
          ((Finset.univ : Finset (Fin T.card)).filter (fun i => 2 * B₀.card ≤ i.val)).card = T.card := by
        have hd : Disjoint ((Finset.univ : Finset (Fin T.card)).filter (fun i => i.val < 2 * B₀.card))
            ((Finset.univ : Finset (Fin T.card)).filter (fun i => 2 * B₀.card ≤ i.val)) :=
          Finset.disjoint_left.mpr fun i h1 h2 => by
            have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
        rw [← Finset.card_union_of_disjoint hd]
        have hun : ((Finset.univ : Finset (Fin T.card)).filter (fun i => i.val < 2 * B₀.card)) ∪
            ((Finset.univ : Finset (Fin T.card)).filter (fun i => 2 * B₀.card ≤ i.val)) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact lt_or_ge i.val (2 * B₀.card)
        rw [hun, Finset.card_univ, Fintype.card_fin]
      have hlt_card : ((Finset.univ : Finset (Fin T.card)).filter (fun i => i.val < 2 * B₀.card)).card =
          min T.card (2 * B₀.card) := by
        rw [← Finset.card_range (min T.card (2 * B₀.card))]
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi; exact Finset.mem_range.mpr (lt_min i.isLt (Finset.mem_filter.mp hi).2)
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_of_lt_of_le hk' (min_le_left _ _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hk' (min_le_right _ _)⟩, rfl⟩
      omega
    -- Construct matching fM : Urem → B₁ along G!
    have hfM_ex : ∃ fM : Fin n → Fin n,
        (∀ y ∈ Urem, fM y ∈ B₁ ∧ (fM y, y) ∈ G) ∧
        (∀ y₁ ∈ Urem, ∀ y₂ ∈ Urem, y₁ ≠ y₂ → fM y₁ ≠ fM y₂) := by
      rcases hTcond with hle | hlt | ⟨hTU0, hleB⟩
      · refine exists_matching_of_nonadj_le_one B₁ Urem G (Or.inl (by omega)) (fun y hy => ?_)
        have : Urem.card = 0 := by omega
        rw [Finset.card_eq_zero.mp this] at hy; exact (Finset.notMem_empty _ hy).elim
      · refine exists_matching_of_nonadj_le_one B₁ Urem G
          (by
            by_cases h0 : Urem.card = 0
            · exact Or.inl h0
            · exact Or.inr (by omega)) ?_
        intro y hy
        have hyT : y ∈ T := hUrem_sub hy
        have hyU : y ∈ U := hTU hyT
        have hdy1 : dy y ≤ 1 := hTdy1 y hyT
        have hdeg_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card :=
          deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
        have hG_eq : (G.filter (fun e => e.2 = y)).card = (b.filter (fun x => (x, y) ∈ G)).card := by
          apply Finset.card_bij (fun e _ => e.1)
          · intro e he
            have he' := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he'.1).1).1,
              he'.2 ▸ he'.1⟩
          · intro e₁ h₁ e₂ h₂ h1
            exact Prod.ext h1 ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
          · intro x hx; exact ⟨(x, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩
        have hb_part : (b.filter (fun x => (x, y) ∈ G)).card + (b.filter (fun x => (x, y) ∉ G)).card = b.card := by
          have hd : Disjoint (b.filter (fun x => (x, y) ∈ G)) (b.filter (fun x => (x, y) ∉ G)) :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hsub : B₁.filter (fun x => (x, y) ∉ G) ⊆ b.filter (fun x => (x, y) ∉ G) := fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
        have hle' := Finset.card_le_card hsub
        omega
      · -- Complete bipartite case: T ⊆ U₀, so every y ∈ Urem is adjacent to EVERY x ∈ B₁!
        have hcard_le : Urem.card ≤ B₁.card := by omega
        obtain ⟨B₁', hB₁'_sub, hB₁'_card⟩ := Finset.exists_subset_card_eq hcard_le
        let eRem : Urem ≃ Fin Urem.card := Urem.equivFin
        let eB1' : B₁' ≃ Fin Urem.card := B₁'.equivFin.trans (finCongr hB₁'_card)
        let fM : Fin n → Fin n := fun y => if hy : y ∈ Urem then (eB1'.symm (eRem ⟨y, hy⟩)).1 else y
        refine ⟨fM, ?_, ?_⟩
        · intro y hy
          dsimp only [fM]; rw [dif_pos hy]
          have hxB1 : (eB1'.symm (eRem ⟨y, hy⟩)).1 ∈ B₁ := hB₁'_sub (eB1'.symm (eRem ⟨y, hy⟩)).2
          have hyU0 : y ∈ U₀ := hTU0 (hUrem_sub hy)
          exact ⟨hxB1, mem_G_of_dy_zero L b hb hlin hcov (Finset.mem_filter.mp hxB1).1
            (Finset.mem_filter.mp hyU0).1 (Finset.mem_filter.mp hyU0).2⟩
        · intro y₁ h₁ y₂ h₂ hne heq
          dsimp only [fM] at heq; rw [dif_pos h₁, dif_pos h₂] at heq
          have hsub : eB1'.symm (eRem ⟨y₁, h₁⟩) = eB1'.symm (eRem ⟨y₂, h₂⟩) := Subtype.ext heq
          exact hne (Subtype.mk.inj (eRem.injective (eB1'.symm.injective hsub)))
    obtain ⟨fM, hfM_mem, hfM_inj⟩ := hfM_ex
    let E01_1 : Finset (Fin n × Fin n) := Urem.image (fun y => (fM y, y))
    have hE01_1_sub : E01_1 ⊆ G := fun e he => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hfM_mem y hy).2
    have hE01_0_left : ∀ e (he : e ∈ E01_0), e.1 ∈ B₀ ∧
        (e.2 = y0 ⟨e.1, by obtain ⟨x, _, hm⟩ := Finset.mem_biUnion.mp he; rw [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> exact x.2⟩ ∨
         e.2 = y1 ⟨e.1, by obtain ⟨x, _, hm⟩ := Finset.mem_biUnion.mp he; rw [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> exact x.2⟩) := by
      intro e he
      obtain ⟨x, _, hm⟩ := Finset.mem_biUnion.mp he
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ⟨x.2, Or.inl rfl⟩
      · exact ⟨x.2, Or.inr rfl⟩
    let E01 : Finset (Fin n × Fin n) := E01_0 ∪ E01_1
    have hE01_sub : E01 ⊆ G := Finset.union_subset hE01_0_sub hE01_1_sub
    let φ01 : Fin n × Fin n → ℕ := fun e =>
      if h0 : e ∈ E01_0 then
        if hB0 : e.1 ∈ B₀ then (if e.2 = y0 ⟨e.1, hB0⟩ then 0 else 1) else 0
      else 1
    refine ⟨E01, φ01, hE01_sub, ?_, ?_, ?_, ?_⟩
    · intro e he
      dsimp only [φ01]
      by_cases h0 : e ∈ E01_0
      · rw [dif_pos h0]
        have hB0 : e.1 ∈ B₀ := (hE01_0_left e h0).1
        rw [dif_pos hB0]
        have hdx0 : dx e.1 = 0 := (Finset.mem_filter.mp hB0).2
        split_ifs <;> omega
      · rw [dif_neg h0]
        have h1 : e ∈ E01_1 := (Finset.mem_union.mp he).resolve_left h0
        obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp h1
        have hB1 : e.1 ∈ B₁ := (congrArg Prod.fst hyEq).symm ▸ (hfM_mem y hy).1
        have hdx1 : dx e.1 = 1 := (Finset.mem_filter.mp hB1).2
        omega
    · intro e₁ h₁ e₂ h₂ hne h1eq heq
      have h2ne : e₁.2 ≠ e₂.2 := fun h => hne (Prod.ext h1eq h)
      dsimp only [φ01] at heq
      by_cases h01 : e₁ ∈ E01_0 <;> by_cases h02 : e₂ ∈ E01_0
      · rw [dif_pos h01, dif_pos h02] at heq
        have hB01 : e₁.1 ∈ B₀ := (hE01_0_left e₁ h01).1
        have hB02 : e₂.1 ∈ B₀ := (hE01_0_left e₂ h02).1
        rw [dif_pos hB01, dif_pos hB02] at heq
        have hsub : (⟨e₁.1, hB01⟩ : B₀) = ⟨e₂.1, hB02⟩ := Subtype.ext h1eq
        have hor1 := (hE01_0_left e₁ h01).2
        have hor2 := (hE01_0_left e₂ h02).2
        by_cases hy1' : e₁.2 = y0 ⟨e₁.1, hB01⟩ <;> by_cases hy2' : e₂.2 = y0 ⟨e₂.1, hB02⟩
        · exact h2ne (hy1'.trans (hsub ▸ hy2'.symm))
        · rw [if_pos hy1', if_neg hy2'] at heq; omega
        · rw [if_neg hy1', if_pos hy2'] at heq; omega
        · exact h2ne ((hor1.resolve_left hy1').trans (hsub ▸ (hor2.resolve_left hy2').symm))
      · have hB01 : e₁.1 ∈ B₀ := (hE01_0_left e₁ h01).1
        have h12 : e₂ ∈ E01_1 := (Finset.mem_union.mp h₂).resolve_left h02
        obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp h12
        have hB12 : e₂.1 ∈ B₁ := (congrArg Prod.fst hyEq).symm ▸ (hfM_mem y hy).1
        have h0' : dx e₁.1 = 0 := (Finset.mem_filter.mp hB01).2
        have h1' : dx e₁.1 = 1 := h1eq ▸ (Finset.mem_filter.mp hB12).2
        omega
      · have hB02 : e₂.1 ∈ B₀ := (hE01_0_left e₂ h02).1
        have h11 : e₁ ∈ E01_1 := (Finset.mem_union.mp h₁).resolve_left h01
        obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp h11
        have hB11 : e₁.1 ∈ B₁ := (congrArg Prod.fst hyEq).symm ▸ (hfM_mem y hy).1
        have h0' : dx e₂.1 = 0 := (Finset.mem_filter.mp hB02).2
        have h1' : dx e₂.1 = 1 := h1eq.symm ▸ (Finset.mem_filter.mp hB11).2
        omega
      · have h11 : e₁ ∈ E01_1 := (Finset.mem_union.mp h₁).resolve_left h01
        have h12 : e₂ ∈ E01_1 := (Finset.mem_union.mp h₂).resolve_left h02
        obtain ⟨y₁, hy₁, hEq1⟩ := Finset.mem_image.mp h11
        obtain ⟨y₂, hy₂, hEq2⟩ := Finset.mem_image.mp h12
        have hfEq : fM y₁ = fM y₂ :=
          (congrArg Prod.fst hEq1).trans (h1eq.trans (congrArg Prod.fst hEq2).symm)
        have hyEq : y₁ = y₂ := by by_contra hyne; exact hfM_inj y₁ hy₁ y₂ hy₂ hyne hfEq
        exact hne (hEq1.symm.trans (hyEq ▸ hEq2))
    · intro a
      by_cases hab : a ∈ b
      · have hdegG : (G.filter (fun e => e.1 = a)).card + 2 * dx a ≤ u :=
          deg_G_add_two_mul_deg_LU_le L b hlin hab
        by_cases hdx0 : dx a = 0
        · have haB0 : a ∈ B₀ := Finset.mem_filter.mpr ⟨hab, hdx0⟩
          have hsub2 : ({(a, y0 ⟨a, haB0⟩), (a, y1 ⟨a, haB0⟩)} : Finset (Fin n × Fin n)) ⊆
              E01.filter (fun e => e.1 = a) := by
            intro e he
            rw [Finset.mem_insert, Finset.mem_singleton] at he
            refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨⟨a, haB0⟩, Finset.mem_attach _ _,
                by rcases he with rfl | rfl <;> simp⟩), by rcases he with rfl | rfl <;> rfl⟩
          have hcard2 : 2 ≤ (E01.filter (fun e => e.1 = a)).card := by
            have := Finset.card_le_card hsub2
            rw [Finset.card_pair (fun h => hy0_ne_y1 ⟨a, haB0⟩ (congrArg Prod.snd h))] at this
            exact this
          have hpart : ((G \ E01).filter (fun e => e.1 = a)).card + (E01.filter (fun e => e.1 = a)).card =
              (G.filter (fun e => e.1 = a)).card := by
            have hd : Disjoint ((G \ E01).filter (fun e => e.1 = a)) (E01.filter (fun e => e.1 = a)) :=
              Finset.disjoint_left.mpr fun e h1 h2 =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
            rw [← Finset.card_union_of_disjoint hd]
            congr 1; ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro (⟨⟨heG, _⟩, hea⟩ | ⟨heE, hea⟩)
              · exact ⟨heG, hea⟩
              · exact ⟨hE01_sub heE, hea⟩
            · rintro ⟨heG, hea⟩
              by_cases heE : e ∈ E01
              · exact Or.inr ⟨heE, hea⟩
              · exact Or.inl ⟨⟨heG, heE⟩, hea⟩
          omega
        · have hle := Finset.card_le_card (show (G \ E01).filter (fun e => e.1 = a) ⊆ G.filter (fun e => e.1 = a) from
            fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1,
              (Finset.mem_filter.mp he).2⟩)
          omega
      · have hemp : (G \ E01).filter (fun e => e.1 = a) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          exact hab ((Finset.mem_filter.mp he).2 ▸
            (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · intro y hyT
      by_cases hyRem : y ∈ Urem
      · exact Finset.card_pos.mpr ⟨(fM y, y), Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyRem, rfl⟩), rfl⟩⟩
      · have hidx_lt : (e1 ⟨y, hyT⟩).val < 2 * B₀.card := by
          by_contra hge
          exact hyRem (Finset.mem_image.mpr ⟨⟨y, hyT⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by omega⟩, rfl⟩)
        let idx := (e1 ⟨y, hyT⟩).val
        have hidx_u : idx < u := lt_of_lt_of_le (e1 ⟨y, hyT⟩).isLt (Finset.card_le_card hTU)
        let i0 := idx / 2
        have hi0_lt : i0 < B₀.card := by omega
        let x0 : B₀ := eB0.symm ⟨i0, hi0_lt⟩
        have heB0_x0 : (eB0 x0).val = i0 := congrArg Fin.val (eB0.apply_symm_apply ⟨i0, hi0_lt⟩)
        have hyOf_idx : yOf ⟨idx, hidx_u⟩ = y := by
          dsimp only [yOf]; rw [dif_pos (e1 ⟨y, hyT⟩).isLt]
          have hfin : (⟨idx, (e1 ⟨y, hyT⟩).isLt⟩ : Fin T.card) = e1 ⟨y, hyT⟩ := Fin.ext rfl
          rw [hfin, e1.symm_apply_apply]
        by_cases heven : idx % 2 = 0
        · have h2i : 2 * (eB0 x0).val = idx := by omega
          have hy0_eq : y0 x0 = y := by
            dsimp only [y0]; rw [h2i]
            have hfin : (⟨idx % u, Nat.mod_lt _ hu_pos⟩ : Fin u) = ⟨idx, hidx_u⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hidx_u)
            rw [hfin]; exact hyOf_idx
          refine Finset.card_pos.mpr ⟨(x0.1, y), Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x0, Finset.mem_attach _ _, ?_⟩), rfl⟩⟩
          rw [← hy0_eq]; exact Finset.mem_insert_self _ _
        · have h2i1 : 2 * (eB0 x0).val + 1 = idx := by omega
          have hy1_eq : y1 x0 = y := by
            dsimp only [y1]; rw [h2i1]
            have hfin : (⟨idx % u, Nat.mod_lt _ hu_pos⟩ : Fin u) = ⟨idx, hidx_u⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hidx_u)
            rw [hfin]; exact hyOf_idx
          refine Finset.card_pos.mpr ⟨(x0.1, y), Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x0, Finset.mem_attach _ _, ?_⟩), rfl⟩⟩
          rw [← hy1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- Main branch: 2 ≤ |U_{≥2}| (eliminate U₁ via I₀!) vs |U_{≥2}| ≤ 1 (2|B₀|+|B₁| ≥ |Ule1|+1!)
  by_cases hUge2 : 2 ≤ (U.filter (fun y => 2 ≤ dy y)).card
  · obtain ⟨I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hI₀_deg⟩ :=
      exists_I0_cover_Vfull_Ule1 L b hlin hcov (by omega) hUge2
    let bonus : Fin n → ℕ := fun y => if dy y ≤ 1 then 1 else 0
    have hU0_le' : U₀.card ≤ 2 * B₀.card + B₁.card := hU0_le
    obtain ⟨E01, φ01, hE01_sub, hφ01_rng, hφ01_inj, hL_rem, hE01_cov⟩ :=
      hbuild_E01 U₀ (Finset.filter_subset _ _) (Or.inr (Or.inr ⟨Finset.Subset.refl _, hU0_le'⟩))
        (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
    refine color_of_E01_tail L b hb hsize hlin hcov h2b hu3 hdb I₀ hI₀_sub hI₀_disj_b hI₀_pw
      (fun A => cU_all ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩)
      (fun A B hne hmeet => hcU_all ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet)
      bonus ?_ E01 φ01 hE01_sub hφ01_rng hφ01_inj hL_rem ?_ ?_ hveq hranksum hright_sort
    · intro y hyU
      dsimp only [bonus]
      by_cases h1 : dy y ≤ 1
      · rw [if_pos h1]
        have hdeg : ((LU \ I₀).filter (fun a => y ∈ a)).card ≤ u - 2 := hI₀_deg y hyU h1
        change ((LU \ I₀).filter (fun a => y ∈ a)).card + 1 ≤ u - 1; omega
      · rw [if_neg h1]
        have hsub : (LU \ I₀).filter (fun a => y ∈ a) ⊆ LU.filter (fun a => y ∈ a) := fun a ha =>
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
        have hdeg : ((LU \ I₀).filter (fun a => y ∈ a)).card ≤ u - 1 :=
          (Finset.card_le_card hsub).trans (deg_LU_at_y_le L b hlin hyU)
        change ((LU \ I₀).filter (fun a => y ∈ a)).card + 0 ≤ u - 1; omega
    · intro y _
      dsimp only [bonus]; change 1 ≤ dy y + (if dy y ≤ 1 then 1 else 0); split_ifs <;> omega
    · intro y hyU
      dsimp only [bonus]; change 2 ≤ (E01.filter (fun e => e.2 = y)).card + dy y + (if dy y ≤ 1 then 1 else 0)
      by_cases h0 : dy y = 0
      · rw [if_pos (by omega)]; have := hE01_cov y (Finset.mem_filter.mpr ⟨hyU, h0⟩); omega
      · by_cases h1 : dy y ≤ 1
        · rw [if_pos h1]; omega
        · rw [if_neg h1]; omega
  · have hUge2_le : (U.filter (fun y => 2 ≤ dy y)).card ≤ 1 := by omega
    have hsurplus : Ule1.card + 1 ≤ 2 * B₀.card + B₁.card :=
      two_B0_add_B1_gt_Ule1_of_Uge2_le_one L b hb hlin h2b (by omega) hdb hUge2_le
    obtain ⟨I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hI₀_deg⟩ :=
      exists_I0_cover_Vfull_U0 L b hlin hcov (by omega) hLUb_ne
    let bonus : Fin n → ℕ := fun y => if dy y = 0 then 1 else 0
    obtain ⟨E01, φ01, hE01_sub, hφ01_rng, hφ01_inj, hL_rem, hE01_cov⟩ :=
      hbuild_E01 Ule1 (Finset.filter_subset _ _) (Or.inr (Or.inl hsurplus))
        (fun y hy => (Finset.mem_filter.mp hy).2)
    refine color_of_E01_tail L b hb hsize hlin hcov h2b hu3 hdb I₀ hI₀_sub hI₀_disj_b hI₀_pw
      (fun A => cU_all ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩)
      (fun A B hne hmeet => hcU_all ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet)
      bonus ?_ E01 φ01 hE01_sub hφ01_rng hφ01_inj hL_rem ?_ ?_ hveq hranksum hright_sort
    · intro y hyU
      dsimp only [bonus]
      by_cases h0 : dy y = 0
      · rw [if_pos h0]
        have hdeg : ((LU \ I₀).filter (fun a => y ∈ a)).card ≤ u - 2 := hI₀_deg y hyU h0
        change ((LU \ I₀).filter (fun a => y ∈ a)).card + 1 ≤ u - 1; omega
      · rw [if_neg h0]
        have hsub : (LU \ I₀).filter (fun a => y ∈ a) ⊆ LU.filter (fun a => y ∈ a) := fun a ha =>
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
        have hdeg : ((LU \ I₀).filter (fun a => y ∈ a)).card ≤ u - 1 :=
          (Finset.card_le_card hsub).trans (deg_LU_at_y_le L b hlin hyU)
        change ((LU \ I₀).filter (fun a => y ∈ a)).card + 0 ≤ u - 1; omega
    · intro y _
      dsimp only [bonus]; change 1 ≤ dy y + (if dy y = 0 then 1 else 0); split_ifs <;> omega
    · intro y hyU
      dsimp only [bonus]; change 2 ≤ (E01.filter (fun e => e.2 = y)).card + dy y + (if dy y = 0 then 1 else 0)
      by_cases h1 : dy y ≤ 1
      · have := hE01_cov y (Finset.mem_filter.mpr ⟨hyU, h1⟩); split_ifs <;> omega
      · rw [if_neg (by omega)]; omega

/-- Corollary 6 (`color_of_no_U0`): closes 100% of `D_b ≤ 2` large-block complete linear spaces
(`3 ≤ |U| ≤ |b|`, any `(n - 1)`-coloring of `LU`) with `U₀ = ∅` (`∀ y ∈ U, 1 ≤ d_y`),
EVEN WHEN `B₀ = B₁ = ∅` (`B₂ = b`)! -/
theorem color_of_no_U0 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu3 : 3 ≤ (Finset.univ \ b).card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (hnoU0 : ∀ y ∈ Finset.univ \ b,
      1 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card)
    (hcU_LU : ∃ cU : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) → Fin (n - 1),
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
    (hranksum : ∀ (G : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ G, rL e + rR e < (List e).card) →
      ∃ f : G → Fin (n - 1),
        (∀ e : G, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂))
    (hright_sort : ∀ (G : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (G.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ G, rL e + rR e < B e)) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hLUb_ne : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => (a ∩ b).Nonempty)).Nonempty := by
    obtain ⟨y, hyU⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ b).card)
    have hpos : 0 < (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card := by have := hnoU0 y hyU; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩⟩
  have hU0_empty : ((Finset.univ \ b).filter (fun y =>
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    have h1 := hnoU0 y (Finset.mem_filter.mp hy).1
    have h0 := (Finset.mem_filter.mp hy).2
    omega
  exact color_of_U0_le_two_B0_add_B1 L b hb hsize hlin hcov h2b hu3 hdb hLUb_ne
    (by dsimp only; rw [hU0_empty]; exact Nat.zero_le _) hcU_LU hveq hranksum hright_sort

end E19U0Elim

end

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n L _hn14 hsize hlin hcov hno6 hbex
  obtain ⟨b, hb, h2b, hge2_ex, hdb, hU0_le⟩ := hbex
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  have hbu : b.card + U.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U]; omega
  have hu7 : 7 ≤ U.card := by
    have hnot : ¬ (n ≤ b.card + 6) := fun h => hno6 ⟨b, hb, h⟩
    omega
  have hLUb_ne : (LU.filter (fun a => (a ∩ b).Nonempty)).Nonempty := by
    obtain ⟨x, hxb, hx2⟩ := hge2_ex
    change 2 ≤ (LU.filter (fun e => x ∈ e)).card at hx2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (LU.filter (fun e => x ∈ e)).card)
    exact ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, hxb⟩⟩⟩⟩
  have hcU_LU : ∃ cU : ↑LU → Fin (n - 1), ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
    obtain ⟨c, hc⟩ := E19ChangLawlerSharpPlus.color_LU_two_u_sub_one_plus (db := 1) L b hb hlin
      (fun x hxb => by have := hdb x hxb; omega) (by change 2 ≤ U.card; omega)
      (Or.inr (by change 1 ≤ (U.card + 2) / 3; omega))
    have h2u_le : 2 * U.card - 1 ≤ n - 1 := by omega
    exact ⟨fun A => ⟨(c A).val, lt_of_lt_of_le (c A).isLt h2u_le⟩,
      fun A B hne hmeet heq => hc A B hne hmeet (Fin.ext (by simpa using congrArg Fin.val heq))⟩
  exact E19U0Elim.color_of_U0_le_two_B0_add_B1 L b hb hsize hlin hcov h2b (by change 3 ≤ U.card; omega) hdb
    hLUb_ne hU0_le hcU_LU
    (fun E D hD hL => E19RankSum.vertex_equitable_bipartite_coloring E D hD hL
      (fun _ _ _ _ _ _ H d h1 h2 => E19AsympBlock.bipartite_edge_coloring H d h1 h2))
    (fun G List rL rR hL hR hlt => E19RankSum.galvin_ranksum_list_coloring G List rL rR hL hR hlt
      (fun H rA rB hiA hiB => E19MultiTier.exists_bipartite_kernel H rA rB hiA hiB))
    (fun G rL B hbud => E19RankSum.exists_right_rank_of_budget_bound G rL B hbud)
