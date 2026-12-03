import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reduction `R1` of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1` (Complete `D_b = 2` Reduction on `H1`)

Exports `E19Db2I0`, `E19EdgeOverlapBase`, `E19Db2SlackF0`, and `E19Db2SmallT`, closes:
- `|T_all| <= C` and `|T_all| = C + 1` (`E19Db2SmallT`),
- `7 <= u <= 17` and `2 <= t <= s + |U_high|` (`E19Db2SlackF0`, noting `t <= F` automatically
  holds on `H1` since `3 * u <= 2 * |b| + 5` gives `F >= u - 3 > u - 4 >= t`),
and splits the remaining `D_b = 2` cases cleanly into 3 completely-proved leaves:
- `H1`: `|U_0| <= 2|B_0| + |B_1|` (closed by `E19U0Elim`),
- `H2`: `18 <= u`, `(3 * (u - |T_full|)) / 2 <= |T_full| - 1` (closed by `E19Db2LargeT`),
- `H3`: `18 <= u`, `|T_full| - 1 < (3 * (u - |T_full|)) / 2`, `s + |U_high| < t`
  (closed by `E19Db2LayerPeel` + `E19Db2LayerPeelH1`).
-/

section

open Finset
open scoped Classical BigOperators

namespace E19Db2I0

/- ## Section 1: Lexicographic `I₀`-Matching & Tight-Zero Structural Trichotomy -/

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
      have := hlin e₁ he1L e₂ he2L hne; omega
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
      have := hlin e₁ he1L e₂ he2L hne; omega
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

/-- Exact partition sum identity: at any `y ∈ U`, `∑_{e ∈ LU, y ∈ e} ((e ∩ U).card - 1) = U.card - 1`. -/
lemma sum_inter_U_sub_one_eq {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hyU : y ∈ Finset.univ \ b) :
    ∑ e ∈ ((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => y ∈ a),
      ((e ∩ (Finset.univ \ b)).card - 1) = (Finset.univ \ b).card - 1 := by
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
      have := hlin e₁ he1L e₂ he2L hne; omega
  have heq_bi : Sy.biUnion (fun e => (e ∩ U).erase y) = U.erase y := by
    ext w; constructor
    · intro hw
      obtain ⟨e, _, hwe⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwe).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hwe).2).2⟩
    · intro hw
      have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
      have hwU : w ∈ U := (Finset.mem_erase.mp hw).2
      obtain ⟨e, heL, hye, hwe⟩ := hcov y w hwy.symm
      have heb : e ≠ b := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff (h ▸ hye) hyU
      have heU2 : 2 ≤ (e ∩ U).card := by
        have hsub : ({y, w} : Finset (Fin n)) ⊆ e ∩ U := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hye, hyU⟩
          · exact Finset.mem_inter.mpr ⟨hwe, hwU⟩
        exact (Finset.card_pair hwy.symm).symm ▸ Finset.card_le_card hsub
      have heSy : e ∈ Sy := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, heU2⟩, hye⟩
      exact Finset.mem_biUnion.mpr ⟨e, heSy, Finset.mem_erase.mpr ⟨hwy, Finset.mem_inter.mpr ⟨hwe, hwU⟩⟩⟩
  have hcard : (Sy.biUnion (fun e => (e ∩ U).erase y)).card = (U.erase y).card := congrArg Finset.card heq_bi
  rw [Finset.card_biUnion hpw, Finset.card_erase_of_mem hyU] at hcard
  rw [← hcard]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU⟩)]

/-- If `y ∈ U` has `deg_{LU}(y) = U.card - 2`, then there exists a UNIQUE block `e* ∈ LU` through `y`
with `(e* ∩ U).card = 3`, and EVERY other block `e ∈ LU` through `y` has `(e ∩ U).card = 2`. -/
lemma unique_three_block_of_deg_sub_two {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hyU : y ∈ Finset.univ \ b)
    (hdeg : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => y ∈ a)).card =
      (Finset.univ \ b).card - 2)
    (hu2 : 2 ≤ (Finset.univ \ b).card) :
    ∃ e3 ∈ ((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => y ∈ a),
      (e3 ∩ (Finset.univ \ b)).card = 3 ∧
      ∀ e ∈ ((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => y ∈ a),
        e ≠ e3 → (e ∩ (Finset.univ \ b)).card = 2 := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let Sy := LU.filter (fun a => y ∈ a)
  have hu2' : 2 ≤ U.card := hu2
  have hsum : ∑ e ∈ Sy, ((e ∩ U).card - 1) = U.card - 1 := sum_inter_U_sub_one_eq L b hlin hcov hyU
  have hge1 : ∀ e ∈ Sy, 1 ≤ (e ∩ U).card - 1 := fun e he => by
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2; omega
  have hex3 : ∃ e3 ∈ Sy, 2 ≤ (e3 ∩ U).card - 1 := by
    by_contra hno
    push Not at hno
    have hle : ∑ e ∈ Sy, ((e ∩ U).card - 1) ≤ ∑ _e ∈ Sy, 1 :=
      Finset.sum_le_sum fun e he => by have := hno e he; omega
    have hsum1 : ∑ _e ∈ Sy, 1 = Sy.card := by simp
    have hdeg' : Sy.card = U.card - 2 := hdeg
    omega
  obtain ⟨e3, he3Sy, he3_ge2⟩ := hex3
  have hsplit : ∑ e ∈ Sy, ((e ∩ U).card - 1) =
      ((e3 ∩ U).card - 1) + ∑ e ∈ Sy.erase e3, ((e ∩ U).card - 1) :=
    (Finset.add_sum_erase Sy (fun e => (e ∩ U).card - 1) he3Sy).symm
  have her_ge : (Sy.erase e3).card ≤ ∑ e ∈ Sy.erase e3, ((e ∩ U).card - 1) := by
    calc (Sy.erase e3).card = ∑ _e ∈ Sy.erase e3, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun e he => hge1 e (Finset.mem_erase.mp he).2
  have hcard_er : (Sy.erase e3).card = Sy.card - 1 := Finset.card_erase_of_mem he3Sy
  have hdeg' : Sy.card = U.card - 2 := hdeg
  have he3_eq3 : (e3 ∩ U).card = 3 := by
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he3Sy).1).2
    omega
  refine ⟨e3, he3Sy, he3_eq3, fun e heSy hne => ?_⟩
  have he_er : e ∈ Sy.erase e3 := Finset.mem_erase.mpr ⟨hne, heSy⟩
  have hsplit2 : ∑ a ∈ Sy.erase e3, ((a ∩ U).card - 1) =
      ((e ∩ U).card - 1) + ∑ a ∈ (Sy.erase e3).erase e, ((a ∩ U).card - 1) :=
    (Finset.add_sum_erase (Sy.erase e3) (fun a => (a ∩ U).card - 1) he_er).symm
  have her2_ge : ((Sy.erase e3).erase e).card ≤ ∑ a ∈ (Sy.erase e3).erase e, ((a ∩ U).card - 1) := by
    calc ((Sy.erase e3).erase e).card = ∑ _a ∈ (Sy.erase e3).erase e, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun a ha => hge1 a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2
  have hcard_er2 : ((Sy.erase e3).erase e).card = (Sy.erase e3).card - 1 := Finset.card_erase_of_mem he_er
  have hpos_er : 0 < (Sy.erase e3).card := Finset.card_pos.mpr ⟨e, he_er⟩
  have he2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp heSy).1).2
  change (e ∩ U).card = 2
  omega

/-- Theorem 1 (`exists_I0_cover_A1_A2`, arbitrary `D_b`):
There exists a pairwise-disjoint matching `I₀ ⊆ LU_disj` such that:
1. Every `y ∈ U` with `dy y ≤ 1` satisfies `deg_{LU \ I₀}(y) ≤ U.card - 2`,
2. `T_tri := {y ∈ U₀ : deg_{LU \ I₀}(y) = U.card - 2 ∧ ¬ ∃ e ∈ I₀, y ∈ e}` satisfies `T_tri.card ≤ 2`,
3. Every `p ∈ T_full := {y ∈ U₀ : deg_{LU \ I₀}(y) = U.card - 2 ∧ ∃ e ∈ I₀, y ∈ e}` has ONLY
   2-blocks in `LU` (all disjoint from `b`). -/
theorem exists_I0_cover_A1_A2 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
    (hUge2 : 2 ≤ ((Finset.univ \ b).filter (fun y =>
      2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card)).card) :
    ∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ Finset.univ \ b,
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1 →
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card ≤ (Finset.univ \ b).card - 2) ∧
      (((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2 ∧
        ¬ ∃ e ∈ I₀, y ∈ e)).card ≤ 2) ∧
      (∀ p ∈ Finset.univ \ b,
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => p ∈ a ∧ (a ∩ b).Nonempty)).card = 0 →
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => p ∈ a)).card = (Finset.univ \ b).card - 2 →
        (∃ e ∈ I₀, p ∈ e) →
        ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
          p ∈ a → a.card = 2 ∧ Disjoint a b) := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let A1 : Finset (Fin n) := U.filter (fun y => dy y ≤ 1 ∧ (LU.filter (fun a => y ∈ a)).card = U.card - 1)
  let A2 : Finset (Fin n) := U.filter (fun y => dy y = 0 ∧ (LU.filter (fun a => y ∈ a)).card = U.card - 2)
  let LU_disj : Finset (Finset (Fin n)) := LU.filter (fun a => Disjoint a b)
  let Matchings : Finset (Finset (Finset (Fin n))) :=
    LU_disj.powerset.filter (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
  have hMatch_ne : Matchings.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  let covA1 (M : Finset (Finset (Fin n))) : Finset (Fin n) := A1.filter (fun y => ∃ e ∈ M, y ∈ e)
  let covA2 (M : Finset (Finset (Fin n))) : Finset (Fin n) := A2.filter (fun y => ∃ e ∈ M, y ∈ e)
  let score (M : Finset (Finset (Fin n))) : ℕ := (U.card + 1) * (covA1 M).card + (covA2 M).card
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image Matchings score hMatch_ne
  have hI₀_sub_disj : I₀ ⊆ LU_disj := Finset.mem_powerset.mp (Finset.mem_filter.mp hI₀_mem).1
  have hI₀_sub_LU : I₀ ⊆ LU := hI₀_sub_disj.trans (Finset.filter_subset _ _)
  have hI₀_disj_b : ∀ e ∈ I₀, Disjoint e b := fun e he => (Finset.mem_filter.mp (hI₀_sub_disj he)).2
  have hI₀_pw : ∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂ := (Finset.mem_filter.mp hI₀_mem).2
  have hcovA2_le : ∀ M, (covA2 M).card ≤ U.card := fun M =>
    Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hI₀_maxA1 : ∀ M ∈ Matchings, (covA1 M).card ≤ (covA1 I₀).card := by
    intro M hM
    have hsc := hI₀_max M hM
    have h2M := hcovA2_le M
    have h2I := hcovA2_le I₀
    dsimp only [score] at hsc
    by_contra hgt
    have hge : (covA1 I₀).card + 1 ≤ (covA1 M).card := by omega
    have hmul : (U.card + 1) * ((covA1 I₀).card + 1) ≤ (U.card + 1) * (covA1 M).card :=
      Nat.mul_le_mul_left _ hge
    have hexp : (U.card + 1) * ((covA1 I₀).card + 1) = (U.card + 1) * (covA1 I₀).card + (U.card + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  -- Part 1: Every v ∈ A1 is covered by I₀
  have hcov_all_A1 : ∀ v ∈ A1, ∃ e ∈ I₀, v ∈ e := by
    intro v hvA
    by_contra hv_uncov
    have hvU : v ∈ U := (Finset.mem_filter.mp hvA).1
    have hv_dy1 : dy v ≤ 1 := (Finset.mem_filter.mp hvA).2.1
    have hv_full : (LU.filter (fun a => v ∈ a)).card = U.card - 1 := (Finset.mem_filter.mp hvA).2.2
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
    obtain ⟨w_v, _, hpair_disj⟩ := hdisj_ex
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
      have hlt : (covA1 I₀).card < (covA1 I₁).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => by
          have hy' := Finset.mem_filter.mp hy
          obtain ⟨e, he, hye⟩ := hy'.2
          exact Finset.mem_filter.mpr ⟨hy'.1, ⟨e, Finset.mem_insert_of_mem he, hye⟩⟩, fun heq => ?_⟩
        have hv_in : v ∈ covA1 I₁ := Finset.mem_filter.mpr
          ⟨hvA, ⟨p, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
        rw [← heq] at hv_in
        exact hv_uncov (Finset.mem_filter.mp hv_in).2
      have hle := hI₀_maxA1 I₁ hI₁_mem
      omega
    have hforce_wv : ∀ w ∈ U, w ≠ v → w ≠ w_v → w ∉ A1 →
        ∃ e ∈ I₀, w_v ∈ e ∧ w ∈ e ∧ w_v ∈ A1 ∧ e = {w_v, w} := by
      intro w hwU hwv hwwv hwnA
      obtain ⟨e, heI₀, hwe⟩ := hcov_w w hwU hwv hwwv
      have heLU : e ∈ LU := hI₀_sub_LU heI₀
      have heDisj : Disjoint e b := hI₀_disj_b e heI₀
      have hno_swap : ∀ u0 ∈ e, u0 ∈ U → u0 ≠ v → u0 ≠ w_v →
          (∀ y ∈ e ∩ A1, y = u0) → False := by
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
        have hlt : (covA1 I₀).card < (covA1 I₁).card := by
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
          · have hv_in : v ∈ covA1 I₁ := Finset.mem_filter.mpr
              ⟨hvA, ⟨p, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
            rw [← heq] at hv_in
            exact hv_uncov (Finset.mem_filter.mp hv_in).2
        have hle := hI₀_maxA1 I₁ hI₁_mem
        omega
      have heA_ne : (e ∩ A1).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hno_swap w hwe hwU hwv hwwv (fun y hy => by rw [hemp] at hy; exact (Finset.notMem_empty _ hy).elim)
      obtain ⟨a₁, ha₁⟩ := heA_ne
      have ha₁e : a₁ ∈ e := (Finset.mem_inter.mp ha₁).1
      have ha₁A : a₁ ∈ A1 := (Finset.mem_inter.mp ha₁).2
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
      have ha₁_eq_wv : a₁ = w_v := by
        by_contra hne_wv
        have ha₁_ne_v : a₁ ≠ v := fun h => hv_uncov ⟨e, heI₀, h ▸ ha₁e⟩
        exact hno_swap a₁ ha₁e ha₁U ha₁_ne_v hne_wv fun y hy => by
          have hye : y ∈ e := (Finset.mem_inter.mp hy).1
          have hyA : y ∈ A1 := (Finset.mem_inter.mp hy).2
          rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with rfl | rfl
          · rfl
          · exact (hwnA hyA).elim
      exact ⟨e, heI₀, ha₁_eq_wv ▸ ha₁e, hwe, ha₁_eq_wv ▸ ha₁A, ha₁_eq_wv ▸ he_eq⟩
    -- Contradict hUge2
    let Uge2 := U.filter (fun y => 2 ≤ dy y)
    have hUge2_card : 2 ≤ Uge2.card := hUge2
    obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < Uge2.card)
    have hz1U : z₁ ∈ U := (Finset.mem_filter.mp hz₁).1
    have hz2U : z₂ ∈ U := (Finset.mem_filter.mp hz₂).1
    have hz1_dy : 2 ≤ dy z₁ := (Finset.mem_filter.mp hz₁).2
    have hz2_dy : 2 ≤ dy z₂ := (Finset.mem_filter.mp hz₂).2
    have hz1_nA : z₁ ∉ A1 := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
    have hz2_nA : z₂ ∉ A1 := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
    have hz1_nev : z₁ ≠ v := fun h => hz1_nA (h ▸ hvA)
    have hz2_nev : z₂ ≠ v := fun h => hz2_nA (h ▸ hvA)
    by_cases h1wv : z₁ = w_v
    · have h2wv : z₂ ≠ w_v := fun h => hz12 (h1wv.trans h.symm)
      obtain ⟨_, _, _, _, hwvA, _⟩ := hforce_wv z₂ hz2U hz2_nev h2wv hz2_nA
      exact hz1_nA (h1wv ▸ hwvA)
    · by_cases h2wv : z₂ = w_v
      · obtain ⟨_, _, _, _, hwvA, _⟩ := hforce_wv z₁ hz1U hz1_nev h1wv hz1_nA
        exact hz2_nA (h2wv ▸ hwvA)
      · obtain ⟨e₁, he1I, hwve1, hz1e1, _, he1eq⟩ := hforce_wv z₁ hz1U hz1_nev h1wv hz1_nA
        obtain ⟨e₂, he2I, hwve2, hz2e2, _, he2eq⟩ := hforce_wv z₂ hz2U hz2_nev h2wv hz2_nA
        have he12 : e₁ = e₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hI₀_pw e₁ he1I e₂ he2I hne) hwve1 hwve2
        rw [he12, he2eq] at hz1e1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1e1
        rcases hz1e1 with h | h
        · exact h1wv h
        · exact hz12 h
  -- Assemble all 5 conclusions
  refine ⟨I₀, hI₀_sub_LU, hI₀_disj_b, hI₀_pw, ?_, ?_, ?_⟩
  · -- (1) Every y ∈ U with dy y ≤ 1 has deg_{LU \ I₀}(y) ≤ U.card - 2
    intro y hyU hdy1
    change dy y ≤ 1 at hdy1
    change ((LU \ I₀).filter (fun a => y ∈ a)).card ≤ U.card - 2
    have hdeg_le : (LU.filter (fun a => y ∈ a)).card ≤ U.card - 1 := deg_LU_at_y_le L b hlin hyU
    by_cases hfull : (LU.filter (fun a => y ∈ a)).card = U.card - 1
    · have hyA1 : y ∈ A1 := Finset.mem_filter.mpr ⟨hyU, hdy1, hfull⟩
      obtain ⟨e, heI, hye⟩ := hcov_all_A1 y hyA1
      have hssub : (LU \ I₀).filter (fun a => y ∈ a) ⊂ LU.filter (fun a => y ∈ a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun a ha => Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩, fun heq => ?_⟩
        have hmem : e ∈ LU.filter (fun a => y ∈ a) := Finset.mem_filter.mpr ⟨hI₀_sub_LU heI, hye⟩
        rw [← heq] at hmem
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 heI
      have := Finset.card_lt_card hssub; omega
    · have hle : ((LU \ I₀).filter (fun a => y ∈ a)).card ≤ (LU.filter (fun a => y ∈ a)).card :=
        Finset.card_le_card fun a ha =>
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
      omega
  · -- (2) T_tri.card ≤ 2
    let T_tri := U.filter (fun y => dy y = 0 ∧ ((LU \ I₀).filter (fun a => y ∈ a)).card = U.card - 2 ∧
      ¬ ∃ e ∈ I₀, y ∈ e)
    change T_tri.card ≤ 2
    by_cases hTne : T_tri.Nonempty
    · obtain ⟨v₁, hv₁⟩ := hTne
      have hv₁' := Finset.mem_filter.mp hv₁
      have hv1U : v₁ ∈ U := hv₁'.1
      have hv1_dy0 : dy v₁ = 0 := hv₁'.2.1
      have hv1_deg' : ((LU \ I₀).filter (fun a => v₁ ∈ a)).card = U.card - 2 := hv₁'.2.2.1
      have hv1_uncov : ¬ ∃ e ∈ I₀, v₁ ∈ e := hv₁'.2.2.2
      have hdeg_eq : ∀ v ∈ T_tri, (LU.filter (fun a => v ∈ a)).card = U.card - 2 := fun v hv => by
        have hv' := Finset.mem_filter.mp hv
        have heq_f : (LU \ I₀).filter (fun a => v ∈ a) = LU.filter (fun a => v ∈ a) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hI => hv'.2.2.2 ⟨a, hI, h.2⟩⟩, h.2⟩⟩
        rw [← heq_f]; exact hv'.2.2.1
      have hsub_A2 : ∀ v ∈ T_tri, v ∈ A2 := fun v hv => by
        have hv' := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hv'.1, hv'.2.1, hdeg_eq v hv⟩
      have hdisj_b_of_dy0 : ∀ v ∈ T_tri, ∀ a ∈ LU, v ∈ a → Disjoint a b := fun v hv a haLU hva => by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        have hmem : a ∈ LU.filter (fun e => v ∈ e ∧ (e ∩ b).Nonempty) :=
          Finset.mem_filter.mpr ⟨haLU, hva, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have hpos : 0 < dy v := Finset.card_pos.mpr ⟨a, hmem⟩
        have h0 : dy v = 0 := (Finset.mem_filter.mp hv).2.1
        omega
      obtain ⟨e3, he3Sy, he3U3, he3_uniq⟩ :=
        unique_three_block_of_deg_sub_two L b hlin hcov hv1U (hdeg_eq v₁ hv₁) hu2
      have he3LU : e3 ∈ LU := (Finset.mem_filter.mp he3Sy).1
      have hv1_e3 : v₁ ∈ e3 := (Finset.mem_filter.mp he3Sy).2
      have he3_disj_b : Disjoint e3 b := hdisj_b_of_dy0 v₁ hv₁ e3 he3LU hv1_e3
      have he3_subU : e3 ⊆ U := fun z hz => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ z, Finset.disjoint_left.mp he3_disj_b hz⟩
      have he3_card3 : e3.card = 3 := by
        rw [← Finset.inter_eq_left.mpr he3_subU]; exact he3U3
      -- Helper: inserting any block a ∈ LU_disj disjoint from all of I₀ that contains some v ∈ T_tri contradicts hI₀_max!
      have hno_ins : ∀ a ∈ LU_disj, (∀ e ∈ I₀, Disjoint a e) → (∃ v ∈ T_tri, v ∈ a) → False := by
        intro a haD hdisjI ⟨v, hvT, hva⟩
        let I₁ := insert a I₀
        have hI₁_mem : I₁ ∈ Matchings := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset haD hI₀_sub_disj), ?_⟩
          intro e₁ h₁ e₂ h₂ hne
          rw [Finset.mem_insert] at h₁ h₂
          rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
          · exact (hne rfl).elim
          · exact hdisjI e₂ h₂
          · exact (hdisjI e₁ h₁).symm
          · exact hI₀_pw e₁ h₁ e₂ h₂ hne
        have hA1_le : (covA1 I₀).card ≤ (covA1 I₁).card := Finset.card_le_card fun y hy => by
          have hy' := Finset.mem_filter.mp hy
          obtain ⟨e, he, hye⟩ := hy'.2
          exact Finset.mem_filter.mpr ⟨hy'.1, ⟨e, Finset.mem_insert_of_mem he, hye⟩⟩
        have hA2_lt : (covA2 I₀).card < (covA2 I₁).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => by
            have hy' := Finset.mem_filter.mp hy
            obtain ⟨e, he, hye⟩ := hy'.2
            exact Finset.mem_filter.mpr ⟨hy'.1, ⟨e, Finset.mem_insert_of_mem he, hye⟩⟩, fun heq => ?_⟩
          have hv_in : v ∈ covA2 I₁ := Finset.mem_filter.mpr
            ⟨hsub_A2 v hvT, ⟨a, Finset.mem_insert_self _ _, hva⟩⟩
          rw [← heq] at hv_in
          exact (Finset.mem_filter.mp hvT).2.2.2 (Finset.mem_filter.mp hv_in).2
        have hsc := hI₀_max I₁ hI₁_mem
        dsimp only [score] at hsc
        have hmul : (U.card + 1) * (covA1 I₀).card ≤ (U.card + 1) * (covA1 I₁).card :=
          Nat.mul_le_mul_left _ hA1_le
        omega
      -- Every v ∈ T_tri belongs to e3!
      have hT_sub_e3 : T_tri ⊆ e3 := by
        intro v hvT
        by_cases hvv1 : v = v₁
        · exact hvv1 ▸ hv1_e3
        · have hvU : v ∈ U := (Finset.mem_filter.mp hvT).1
          obtain ⟨a, haL, hv1a, hva⟩ := hcov v₁ v (Ne.symm hvv1)
          have hab : a ≠ b := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff (h ▸ hva) hvU
          have haU2 : 2 ≤ (a ∩ U).card := by
            have hsub : ({v₁, v} : Finset (Fin n)) ⊆ a ∩ U := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hv1a, hv1U⟩
              · exact Finset.mem_inter.mpr ⟨hva, hvU⟩
            exact (Finset.card_pair (Ne.symm hvv1)).symm ▸ Finset.card_le_card hsub
          have haLU : a ∈ LU := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, haU2⟩
          have haSy : a ∈ LU.filter (fun e => v₁ ∈ e) := Finset.mem_filter.mpr ⟨haLU, hv1a⟩
          by_cases hae3 : a = e3
          · exact hae3 ▸ hva
          · exfalso
            have haU_eq2 : (a ∩ U).card = 2 := he3_uniq a haSy hae3
            have haDisj : Disjoint a b := hdisj_b_of_dy0 v₁ hv₁ a haLU hv1a
            have haSubU : a ⊆ U := fun z hz => Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ z, Finset.disjoint_left.mp haDisj hz⟩
            have ha_card2 : a.card = 2 := by rw [← Finset.inter_eq_left.mpr haSubU]; exact haU_eq2
            have ha_eq : a = {v₁, v} := by
              symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [ha_card2, Finset.card_pair (Ne.symm hvv1)])
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            refine hno_ins a (Finset.mem_filter.mpr ⟨haLU, haDisj⟩) (fun e heI => ?_) ⟨v₁, hv₁, hv1a⟩
            rw [ha_eq]
            exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
              rcases hz1 with rfl | rfl
              · exact hv1_uncov ⟨e, heI, hz2⟩
              · exact (Finset.mem_filter.mp hvT).2.2.2 ⟨e, heI, hz2⟩
      have hcard_le3 : T_tri.card ≤ 3 := he3_card3 ▸ Finset.card_le_card hT_sub_e3
      by_contra hgt2
      have hcard3 : T_tri.card = 3 := by omega
      have hTeq : T_tri = e3 := Finset.eq_of_subset_of_card_le hT_sub_e3 (by omega)
      refine hno_ins e3 (Finset.mem_filter.mpr ⟨he3LU, he3_disj_b⟩) (fun e heI => ?_) ⟨v₁, hv₁, hv1_e3⟩
      exact Finset.disjoint_left.mpr fun z hze3 hze =>
        (Finset.mem_filter.mp (hTeq ▸ hze3)).2.2.2 ⟨e, heI, hze⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      rw [hTne, Finset.card_empty]; omega
  · -- (3) Every p ∈ T_full has ONLY 2-blocks in LU, all disjoint from b
    intro p hpU hp_dy0 hp_deg' ⟨e₀, he₀I, hpe₀⟩ a haLU hpa
    change dy p = 0 at hp_dy0
    change ((LU \ I₀).filter (fun e => p ∈ e)).card = U.card - 2 at hp_deg'
    have hdeg_le : (LU.filter (fun e => p ∈ e)).card ≤ U.card - 1 := deg_LU_at_y_le L b hlin hpU
    have hssub : (LU \ I₀).filter (fun e => p ∈ e) ⊂ LU.filter (fun e => p ∈ e) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e he => Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩, fun heq => ?_⟩
      have hmem : e₀ ∈ LU.filter (fun e => p ∈ e) := Finset.mem_filter.mpr ⟨hI₀_sub_LU he₀I, hpe₀⟩
      rw [← heq] at hmem
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 he₀I
    have hlt := Finset.card_lt_card hssub
    have hp_full : (LU.filter (fun e => p ∈ e)).card = U.card - 1 := by omega
    have haU2 : (a ∩ U).card = 2 := inter_U_card_eq_two_of_full_deg L b hlin hpU hp_full haLU hpa
    have haDisj : Disjoint a b := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hmem : a ∈ LU.filter (fun e => p ∈ e ∧ (e ∩ b).Nonempty) :=
        Finset.mem_filter.mpr ⟨haLU, hpa, Finset.nonempty_iff_ne_empty.mpr hne⟩
      have hpos : 0 < dy p := Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    have haSubU : a ⊆ U := fun z hz => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ z, Finset.disjoint_left.mp haDisj hz⟩
    exact ⟨by rw [← Finset.inter_eq_left.mpr haSubU]; exact haU2, haDisj⟩

end E19Db2I0

namespace E19EdgeOverlapBase

/- ## Section 1: Incidence Helpers -/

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

/- ## Section 2: Master Per-Edge Overlap Rank-Sum Bridge (Arbitrary `D_b`) -/

/-- Exact per-edge overlap shifted-rank bridge (arbitrary `D_b`):
given `I₀`, a proper `(n - 1)`-coloring `cU` of `LU \ I₀`, per-column `bonus y`,
left-injective `rL`, and per-edge overlap lower bound `ov e ≤ (forbAt e.1 ∩ forbAt e.2).card`,
if `φ e := rL e + dx e.1 - ov e` satisfies `φ e < |U|` and the prefix condition at every
`y ∈ U` and `j ∈ [1..|U|]`, then `L` admits a proper `n`-coloring. -/
theorem color_of_edge_overlap_phi {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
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
    (rL ov : Fin n × Fin n → ℕ)
    (hov_le_inter : ∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
      ov e ≤
        ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
            (fun A => e.1 ∈ A.1)).image cU) ∩
         (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
            (fun A => e.2 ∈ A.1)).image cU)).card)
    (hov_le_dx : ∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
      ov e ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card)
    (hrL_inj : ∀ e₁ ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
      ∀ e₂ ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
        e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂)
    (hφ_lt : ∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
      rL e + (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card - ov e <
        (Finset.univ \ b).card)
    (hφ_cov : ∀ y ∈ Finset.univ \ b, ∀ j : ℕ, 1 ≤ j → j ≤ (Finset.univ \ b).card →
      j ≤ (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
            (fun e => e.2 = y ∧
              rL e + (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                (fun a => e.1 ∈ a)).card - ov e < j)).card +
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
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
  let φ : Fin n × Fin n → ℕ := fun e => rL e + dx e.1 - ov e
  let Bnd : Fin n × Fin n → ℕ := fun e => b.card + bonus e.2 + ov e - dx e.1
  have hB_le_List : ∀ e ∈ G, Bnd e ≤ (List0 e).card := by
    intro e he
    have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have hyU : e.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    have h1 : (List0 e).card = (n - 1) - (forbAt e.1 ∪ forbAt e.2).card := by
      dsimp only [List0]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 := Finset.card_union_add_card_inter (forbAt e.1) (forbAt e.2)
    have hov : ov e ≤ (forbAt e.1 ∩ forbAt e.2).card := hov_le_inter e he
    have hfx : (forbAt e.1).card ≤ dx e.1 := hforb_x e.1
    have hdegx : (G.filter (fun p => p.1 = e.1)).card + 2 * dx e.1 ≤ U.card :=
      deg_G_add_two_mul_deg_LU_le L b hlin hxb
    have hfy : (forbAt e.2).card + bonus e.2 ≤ U.card - 1 :=
      (Nat.add_le_add_right (hforb_le e.2) _).trans (hbonus e.2 hyU)
    dsimp only [Bnd]
    omega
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
              have b' := (Finset.mem_filter.mp h2).2.2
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
          have hov_dx : ov e ≤ dx e.1 := hov_le_dx e he'.1
          have hhi : φ e < U.card := hφ_lt e he'.1
          have hkey := he'.2.2
          dsimp only [Bnd, φ] at hkey ⊢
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
                have hltU : φ e < U.card := hφ_lt e h1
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
        rcases hvA with rfl | rfl <;> rcases hvB with h1 | h2
        · exact Or.inl h1
        · exact (Finset.disjoint_left.mp hbu_disj hpAb (h2 ▸ hpBU)).elim
        · exact (Finset.disjoint_left.mp hbu_disj hpBb (h1.symm ▸ hpAU)).elim
        · exact Or.inr h2
      exact hfGprop ⟨pA, hpAG⟩ ⟨pB, hpBG⟩ hpne hshare (hlift_inj heq)

/- ## Section 3: Fiber Counting Helpers for Vertex-Equitable Colorings -/

lemma equitable_fiber_lt_ge {n D : ℕ} (hD : 1 ≤ D) (H : Finset (Fin n × Fin n))
    (c : H → Fin D)
    (heq : ∀ y : Fin n, ∀ γ : Fin D,
      (H.filter (fun e => e.2 = y)).card / D ≤
        (H.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ∧
      (H.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ≤
        (H.filter (fun e => e.2 = y)).card / D + 1)
    (y : Fin n) (m : ℕ) (hm : m ≤ D) :
    let Dy := (H.filter (fun e => e.2 = y)).card
    (D ≤ Dy → m ≤ (H.attach.filter (fun e => e.1.2 = y ∧ (c e).val < m)).card) ∧
    (Dy < D → Dy - (D - m) ≤ (H.attach.filter (fun e => e.1.2 = y ∧ (c e).val < m)).card) := by
  intro Dy
  let countLt := (H.attach.filter (fun e => e.1.2 = y ∧ (c e).val < m)).card
  let countGe := (H.attach.filter (fun e => e.1.2 = y ∧ m ≤ (c e).val)).card
  have hsum : countLt + countGe = Dy := by
    have hd : Disjoint (H.attach.filter (fun e => e.1.2 = y ∧ (c e).val < m))
        (H.attach.filter (fun e => e.1.2 = y ∧ m ≤ (c e).val)) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2.2
        have b := (Finset.mem_filter.mp h2).2.2
        omega
    dsimp only [countLt, countGe, Dy]
    rw [← Finset.card_union_of_disjoint hd]
    have hun : (H.attach.filter (fun e => e.1.2 = y ∧ (c e).val < m)) ∪
        (H.attach.filter (fun e => e.1.2 = y ∧ m ≤ (c e).val)) =
        H.attach.filter (fun e => e.1.2 = y) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases lt_or_ge (c e).val m with h | h
        · exact Or.inl ⟨h1, h2, h⟩
        · exact Or.inr ⟨h1, h2, h⟩
    rw [hun]
    apply Finset.card_bij (fun e _ => e.1)
    · intro e h; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp h).2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro e h
      have h' := Finset.mem_filter.mp h
      exact ⟨⟨e, h'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h'.2⟩, rfl⟩
  let Slt : Finset (Fin D) := Finset.univ.filter (fun γ => γ.val < m)
  let Sge : Finset (Fin D) := Finset.univ.filter (fun γ => m ≤ γ.val)
  have hSlt_card : Slt.card = m := by
    rw [← Finset.card_range m]
    apply Finset.card_bij (fun γ _ => γ.val)
    · intro γ hγ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hγ).2
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  have hSge_card : Sge.card = D - m := by
    have hd : Disjoint Slt Sge := Finset.disjoint_left.mpr fun γ h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hun : Slt ∪ Sge = Finset.univ := by
      ext γ; simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge γ.val m
    have htot := Finset.card_union_of_disjoint hd
    rw [hun, Finset.card_univ, Fintype.card_fin, hSlt_card] at htot
    omega
  let fib : Fin D → Finset H := fun γ => H.attach.filter (fun e => e.1.2 = y ∧ c e = γ)
  have hfib_pw : ∀ S : Finset (Fin D), Set.PairwiseDisjoint (S : Set (Fin D)) fib :=
    fun _ _ _ _ _ hne => Finset.disjoint_left.mpr fun e h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  have hcountLt_eq : countLt = ∑ γ ∈ Slt, (fib γ).card := by
    dsimp only [countLt]
    rw [← Finset.card_biUnion (hfib_pw Slt)]
    congr 1; ext e
    simp only [Finset.mem_biUnion, Slt, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach]
    constructor
    · rintro ⟨hy, hlt⟩; exact ⟨c e, hlt, hy, rfl⟩
    · rintro ⟨γ, hlt, hy, rfl⟩; exact ⟨hy, hlt⟩
  have hcountGe_eq : countGe = ∑ γ ∈ Sge, (fib γ).card := by
    dsimp only [countGe]
    rw [← Finset.card_biUnion (hfib_pw Sge)]
    congr 1; ext e
    simp only [Finset.mem_biUnion, Sge, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach]
    constructor
    · rintro ⟨hy, hge⟩; exact ⟨c e, hge, hy, rfl⟩
    · rintro ⟨γ, hge, hy, rfl⟩; exact ⟨hy, hge⟩
  constructor
  · intro hDy
    have hdiv1 : 1 ≤ Dy / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    change m ≤ countLt
    rw [hcountLt_eq]
    calc m = ∑ _γ ∈ Slt, 1 := by simp [hSlt_card]
      _ ≤ ∑ γ ∈ Slt, (fib γ).card := Finset.sum_le_sum fun γ _ => le_trans hdiv1 (heq y γ).1
  · intro hDy
    have hdiv0 : Dy / D = 0 := Nat.div_eq_of_lt hDy
    have hge_le : countGe ≤ D - m := by
      rw [hcountGe_eq]
      calc ∑ γ ∈ Sge, (fib γ).card ≤ ∑ _γ ∈ Sge, 1 := Finset.sum_le_sum fun γ _ => by
            have := (heq y γ).2
            rw [show (H.filter (fun e => e.2 = y)).card = Dy from rfl, hdiv0] at this
            omega
        _ = D - m := by simp [hSge_card]
    change Dy - (D - m) ≤ countLt
    omega

/- ## Section 5: Theorem 2 Engine (`D = u - 5` with `F₀` Overlap Matching + Top Peels) -/

/-- Theorem 2 Equitable Engine (`color_of_F0_peel_D_u_sub_5`):
In any `D_b ≤ 2` large-block space (`6 ≤ u ≤ |b|`), given `I₀`, `cU`, `bonus`,
pairwise-disjoint edge sets `E01, M_top1, M_top2, F₀ ⊆ G` where:
- `E01` uses `φ01 ∈ [dx, 2)` (so `B₀` gets `0, 1`, `B₁` gets `1`),
- `M_top1` covers `B₀` at `rL = u - 1` (`φ = u - 1`) and lands ONLY on `U₀_cov` (`e01 + bonus ≥ 2`),
- `M_top2` covers `B₀ ∪ B₁` at `φ = u - 2` (`rL = u - 2` on `B₀`, `u - 3` on `B₁`) and lands ONLY on `U₀` (`bonus ≥ 1`),
- `F₀` has left degree `≤ 1`, covers every `x` with `deg_{G''}(x) = u - 4` (so `G''' = G'' \ F₀` has left degree `≤ u - 5`!),
- every `y ∈ U` satisfies ONE of:
  (i) `1 ≤ dy y + bonus y`, `2 ≤ deg_{F₀}(y)` and `∃ e ∈ F₀, e.2 = y ∧ 1 ≤ (forbAt e.1 ∩ forbAt e.2).card` and `deg_{M_top1}(y) + deg_{M_top2}(y) ≤ bonus y + 2`, `deg_{M_top1}(y) ≤ bonus y + 1`; OR
  (ii) `2 ≤ deg_{E01}(y) + dy y + bonus y`, `1 ≤ deg_{F₀}(y)`, `deg_{M_top1}(y) + deg_{M_top2}(y) ≤ bonus y + 2`, and `deg_{M_top1}(y) ≤ bonus y`; OR
  (iii) `3 ≤ deg_{E01}(y) + dy y + bonus y` and `deg_{M_top1}(y) = 0`, `deg_{M_top2}(y) = 0`.
Then `L` admits a proper `n`-coloring! -/
theorem color_of_F0_peel_D_u_sub_5 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu6 : 6 ≤ (Finset.univ \ b).card)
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
    (hdy_bonus1 : ∀ y ∈ Finset.univ \ b,
      1 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y)
    (E01 M_top1 M_top2 F₀ : Finset (Fin n × Fin n))
    (φ01 : Fin n × Fin n → ℕ)
    (hE01_sub : E01 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hM1_sub : M_top1 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hM2_sub : M_top2 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hF0_sub : F₀ ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hdisj_EM1 : Disjoint E01 M_top1)
    (hdisj_EM2 : Disjoint E01 M_top2)
    (hdisj_EF0 : Disjoint E01 F₀)
    (hdisj_M1M2 : Disjoint M_top1 M_top2)
    (hdisj_M1F0 : Disjoint M_top1 F₀)
    (hdisj_M2F0 : Disjoint M_top2 F₀)
    (hφ01_rng : ∀ e ∈ E01,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card ≤ φ01 e ∧
      φ01 e < 2)
    (hφ01_inj : ∀ e₁ ∈ E01, ∀ e₂ ∈ E01, e₁ ≠ e₂ → e₁.1 = e₂.1 → φ01 e₁ ≠ φ01 e₂)
    (hM1_B0 : ∀ e ∈ M_top1,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0)
    (hM1_degL : ∀ x : Fin n, (M_top1.filter (fun e => e.1 = x)).card ≤ 1)
    (hM2_degL : ∀ x : Fin n, (M_top2.filter (fun e => e.1 = x)).card ≤ 1)
    (hF0_degL : ∀ x : Fin n, (F₀.filter (fun e => e.1 = x)).card ≤ 1)
    (hrem_L : ∀ x : Fin n,
      ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
        (E01 ∪ M_top1 ∪ M_top2 ∪ F₀)).filter (fun e => e.1 = x)).card ≤ (Finset.univ \ b).card - 5)
    (hy_cases : ∀ y ∈ Finset.univ \ b,
      (1 ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
        2 ≤ (F₀.filter (fun e => e.2 = y)).card ∧
        (∃ e ∈ F₀, e.2 = y ∧
          1 ≤
            ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                (fun A => e.1 ∈ A.1)).image cU) ∩
             (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                (fun A => e.2 ∈ A.1)).image cU)).card) ∧
        (M_top1.filter (fun e => e.2 = y)).card + (M_top2.filter (fun e => e.2 = y)).card ≤ bonus y + 2 ∧
        (M_top1.filter (fun e => e.2 = y)).card ≤ bonus y + 1) ∨
      (2 ≤ (E01.filter (fun e => e.2 = y)).card +
            (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
        1 ≤ (F₀.filter (fun e => e.2 = y)).card ∧
        (M_top1.filter (fun e => e.2 = y)).card + (M_top2.filter (fun e => e.2 = y)).card ≤ bonus y + 2 ∧
        (M_top1.filter (fun e => e.2 = y)).card ≤ bonus y) ∨
      (3 ≤ (E01.filter (fun e => e.2 = y)).card +
            (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
        (M_top1.filter (fun e => e.2 = y)).card = 0 ∧
        (M_top2.filter (fun e => e.2 = y)).card = 0))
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
  let LU' := LU \ I₀
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let forbAt : Fin n → Finset (Fin (n - 1)) :=
    fun v => (LU'.attach.filter (fun A => v ∈ A.1)).image cU
  have hu6' : 6 ≤ u := hu6
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  let G3 : Finset (Fin n × Fin n) := G \ (E01 ∪ M_top1 ∪ M_top2 ∪ F₀)
  obtain ⟨c3, hc3_L, hc3_eq⟩ := hveq G3 (u - 5) (by omega) hrem_L
  -- Assign raw left ranks rL:
  --   E01: φ01 e - dx e.1  (so rL + dx = φ01 ∈ {0, 1})
  --   F₀:  2 - dx e.1      (so rL + dx = 2)
  --   G3:  (c3 e) + 3 - dx e.1  (so rL + dx = c3 + 3 ∈ {3, ..., u - 3})
  --   M_top2: (u - 2) - dx e.1  (so rL + dx = u - 2)
  --   M_top1: u - 1             (dx = 0, so rL + dx = u - 1)
  let rL : Fin n × Fin n → ℕ := fun e =>
    if e ∈ E01 then φ01 e - dx e.1
    else if e ∈ F₀ then 2 - dx e.1
    else if hG3 : e ∈ G3 then (c3 ⟨e, hG3⟩).val + 3 - dx e.1
    else if e ∈ M_top2 then (u - 2) - dx e.1
    else u - 1
  let ov : Fin n × Fin n → ℕ := fun e =>
    if 1 ≤ (forbAt e.1 ∩ forbAt e.2).card ∧ 1 ≤ dx e.1 then 1 else 0
  have hdx_le2 : ∀ e ∈ G, dx e.1 ≤ 2 := fun e he =>
    hdb e.1 (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  -- Clean exact formula for base φ_base e = rL e + dx e.1
  have hbase_E01 : ∀ e ∈ E01, rL e + dx e.1 = φ01 e := fun e hE => by
    dsimp only [rL]; rw [if_pos hE]; have := (hφ01_rng e hE).1; change dx e.1 ≤ φ01 e at this; omega
  have hbase_F0 : ∀ e ∈ F₀, rL e + dx e.1 = 2 := fun e hF => by
    have hnotE : e ∉ E01 := fun h => Finset.disjoint_left.mp hdisj_EF0 h hF
    have hdx := hdx_le2 e (hF0_sub hF)
    dsimp only [rL]; rw [if_neg hnotE, if_pos hF]; omega
  have hbase_G3 : ∀ (e : G3), rL e.1 + dx e.1.1 = (c3 e).val + 3 := fun e => by
    have hG : e.1 ∈ G := (Finset.mem_sdiff.mp e.2).1
    have hnotU : e.1 ∉ E01 ∪ M_top1 ∪ M_top2 ∪ F₀ := (Finset.mem_sdiff.mp e.2).2
    have hnotE : e.1 ∉ E01 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hnotF : e.1 ∉ F₀ := fun h => hnotU (Finset.mem_union_right _ h)
    have hdx := hdx_le2 e.1 hG
    dsimp only [rL]; rw [if_neg hnotE, if_neg hnotF, dif_pos e.2, Subtype.eta e e.2]; omega
  have hbase_M2 : ∀ e ∈ M_top2, rL e + dx e.1 = u - 2 := fun e hM2 => by
    have hnotE : e ∉ E01 := fun h => Finset.disjoint_left.mp hdisj_EM2 h hM2
    have hnotF : e ∉ F₀ := fun h => Finset.disjoint_left.mp hdisj_M2F0 hM2 h
    have hnotG3 : e ∉ G3 := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hM2))
    have hdx := hdx_le2 e (hM2_sub hM2)
    dsimp only [rL]; rw [if_neg hnotE, if_neg hnotF, dif_neg hnotG3, if_pos hM2]; omega
  have hbase_M1 : ∀ e ∈ M_top1, rL e + dx e.1 = u - 1 := fun e hM1 => by
    have hnotE : e ∉ E01 := fun h => Finset.disjoint_left.mp hdisj_EM1 h hM1
    have hnotF : e ∉ F₀ := fun h => Finset.disjoint_left.mp hdisj_M1F0 hM1 h
    have hnotG3 : e ∉ G3 := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hM1)))
    have hnotM2 : e ∉ M_top2 := fun h => Finset.disjoint_left.mp hdisj_M1M2 hM1 h
    have hdx0 : dx e.1 = 0 := hM1_B0 e hM1
    dsimp only [rL]; rw [if_neg hnotE, if_neg hnotF, dif_neg hnotG3, if_neg hnotM2]; omega
  -- Helper: every e ∈ G belongs to exactly one of E01, F₀, G3, M_top2, M_top1
  have hpart_G : ∀ e ∈ G, e ∈ E01 ∨ e ∈ F₀ ∨ e ∈ G3 ∨ e ∈ M_top2 ∨ e ∈ M_top1 := by
    intro e he
    by_cases hE : e ∈ E01
    · exact Or.inl hE
    · by_cases hF : e ∈ F₀
      · exact Or.inr (Or.inl hF)
      · by_cases hM2 : e ∈ M_top2
        · exact Or.inr (Or.inr (Or.inr (Or.inl hM2)))
        · by_cases hM1 : e ∈ M_top1
          · exact Or.inr (Or.inr (Or.inr (Or.inr hM1)))
          · refine Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨he, fun h => ?_⟩)))
            simp only [Finset.mem_union] at h; tauto
  refine color_of_edge_overlap_phi L b hb hsize hlin hcov h2b (le_trans (by decide) hu6) I₀ hI₀_sub hI₀_disj_b
    hI₀_pw cU hcU bonus hbonus rL ov ?_ ?_ ?_ ?_ ?_ hranksum hright_sort
  · intro e _; dsimp only [ov]; split_ifs with h
    · exact h.1
    · exact Nat.zero_le _
  · intro e _; dsimp only [ov]; split_ifs with h
    · exact h.2
    · exact Nat.zero_le _
  · -- Injectivity of rL on each star (equivalent to injectivity of rL + dx!)
    intro e₁ h₁ e₂ h₂ hne h1eq heq
    have hbase_eq : rL e₁ + dx e₁.1 = rL e₂ + dx e₂.1 := by rw [heq, h1eq]
    have huniq : ∀ (S : Finset (Fin n × Fin n)), (∀ x, (S.filter (fun e => e.1 = x)).card ≤ 1) →
        e₁ ∈ S → e₂ ∈ S → False := fun S hS hS1 hS2 => by
      have hsub : ({e₁, e₂} : Finset (Fin n × Fin n)) ⊆ S.filter (fun e => e.1 = e₁.1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hS1, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hS2, h1eq.symm⟩
      have := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
      have := hS e₁.1; omega
    rcases hpart_G e₁ h₁ with h1 | h1 | h1 | h1 | h1 <;>
    rcases hpart_G e₂ h₂ with h2 | h2 | h2 | h2 | h2
    · rw [hbase_E01 e₁ h1, hbase_E01 e₂ h2] at hbase_eq; exact hφ01_inj e₁ h1 e₂ h2 hne h1eq hbase_eq
    · rw [hbase_E01 e₁ h1, hbase_F0 e₂ h2] at hbase_eq; have := (hφ01_rng e₁ h1).2; omega
    · rw [hbase_E01 e₁ h1, hbase_G3 ⟨e₂, h2⟩] at hbase_eq; have := (hφ01_rng e₁ h1).2; omega
    · rw [hbase_E01 e₁ h1, hbase_M2 e₂ h2] at hbase_eq; have := (hφ01_rng e₁ h1).2; omega
    · rw [hbase_E01 e₁ h1, hbase_M1 e₂ h2] at hbase_eq; have := (hφ01_rng e₁ h1).2; omega
    · rw [hbase_F0 e₁ h1, hbase_E01 e₂ h2] at hbase_eq; have := (hφ01_rng e₂ h2).2; omega
    · exact huniq F₀ hF0_degL h1 h2
    · rw [hbase_F0 e₁ h1, hbase_G3 ⟨e₂, h2⟩] at hbase_eq; omega
    · rw [hbase_F0 e₁ h1, hbase_M2 e₂ h2] at hbase_eq; omega
    · rw [hbase_F0 e₁ h1, hbase_M1 e₂ h2] at hbase_eq; omega
    · rw [hbase_G3 ⟨e₁, h1⟩, hbase_E01 e₂ h2] at hbase_eq; have := (hφ01_rng e₂ h2).2; omega
    · rw [hbase_G3 ⟨e₁, h1⟩, hbase_F0 e₂ h2] at hbase_eq; omega
    · rw [hbase_G3 ⟨e₁, h1⟩, hbase_G3 ⟨e₂, h2⟩] at hbase_eq
      exact hc3_L ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (Subtype.mk.inj h)) h1eq (Fin.ext (by omega))
    · rw [hbase_G3 ⟨e₁, h1⟩, hbase_M2 e₂ h2] at hbase_eq; have := (c3 ⟨e₁, h1⟩).isLt; omega
    · rw [hbase_G3 ⟨e₁, h1⟩, hbase_M1 e₂ h2] at hbase_eq; have := (c3 ⟨e₁, h1⟩).isLt; omega
    · rw [hbase_M2 e₁ h1, hbase_E01 e₂ h2] at hbase_eq; have := (hφ01_rng e₂ h2).2; omega
    · rw [hbase_M2 e₁ h1, hbase_F0 e₂ h2] at hbase_eq; omega
    · rw [hbase_M2 e₁ h1, hbase_G3 ⟨e₂, h2⟩] at hbase_eq; have := (c3 ⟨e₂, h2⟩).isLt; omega
    · exact huniq M_top2 hM2_degL h1 h2
    · rw [hbase_M2 e₁ h1, hbase_M1 e₂ h2] at hbase_eq; omega
    · rw [hbase_M1 e₁ h1, hbase_E01 e₂ h2] at hbase_eq; have := (hφ01_rng e₂ h2).2; omega
    · rw [hbase_M1 e₁ h1, hbase_F0 e₂ h2] at hbase_eq; omega
    · rw [hbase_M1 e₁ h1, hbase_G3 ⟨e₂, h2⟩] at hbase_eq; have := (c3 ⟨e₂, h2⟩).isLt; omega
    · rw [hbase_M1 e₁ h1, hbase_M2 e₂ h2] at hbase_eq; omega
    · exact huniq M_top1 hM1_degL h1 h2
  · -- rL e + dx e.1 - ov e < u
    intro e he
    change rL e + dx e.1 - ov e < u
    rcases hpart_G e he with h | h | h | h | h
    · have := hbase_E01 e h; have := (hφ01_rng e h).2; omega
    · have := hbase_F0 e h; omega
    · have := hbase_G3 ⟨e, h⟩; dsimp only at this; have := (c3 ⟨e, h⟩).isLt; omega
    · have := hbase_M2 e h; omega
    · have := hbase_M1 e h; omega
  · -- Prefix coverage at every y ∈ U and 1 ≤ j ≤ u
    intro y hyU j hj1 hju
    change j ≤ u at hju
    change j ≤ (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card + dy y + bonus y
    have hdy_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card :=
      deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
    let GyE := E01.filter (fun e => e.2 = y)
    let GyF := F₀.filter (fun e => e.2 = y)
    let Gy3 := G3.filter (fun e => e.2 = y)
    let GyM2 := M_top2.filter (fun e => e.2 = y)
    let GyM1 := M_top1.filter (fun e => e.2 = y)
    -- Exact 5-way partition of G.filter (e.2 = y)
    have hpart_y : GyE.card + GyF.card + Gy3.card + GyM2.card + GyM1.card =
        (G.filter (fun e => e.2 = y)).card := by
      have hd1 : Disjoint GyE GyF := Finset.disjoint_left.mpr fun e h1 h2 =>
        Finset.disjoint_left.mp hdisj_EF0 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have hd2 : Disjoint (GyE ∪ GyF) Gy3 := Finset.disjoint_left.mpr fun e h1 h2 => by
        have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
        rcases Finset.mem_union.mp h1 with hE | hF
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hE).1)))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mp hF).1)
      have hd3 : Disjoint (GyE ∪ GyF ∪ Gy3) GyM2 := Finset.disjoint_left.mpr fun e h1 h2 => by
        have hM2 := (Finset.mem_filter.mp h2).1
        simp only [Finset.mem_union] at h1
        rcases h1 with (hE | hF) | h3
        · exact Finset.disjoint_left.mp hdisj_EM2 (Finset.mem_filter.mp hE).1 hM2
        · exact Finset.disjoint_left.mp hdisj_M2F0 hM2 (Finset.mem_filter.mp hF).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).1).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hM2))
      have hd4 : Disjoint (GyE ∪ GyF ∪ Gy3 ∪ GyM2) GyM1 := Finset.disjoint_left.mpr fun e h1 h2 => by
        have hM1 := (Finset.mem_filter.mp h2).1
        simp only [Finset.mem_union] at h1
        rcases h1 with ((hE | hF) | h3) | hM2
        · exact Finset.disjoint_left.mp hdisj_EM1 (Finset.mem_filter.mp hE).1 hM1
        · exact Finset.disjoint_left.mp hdisj_M1F0 hM1 (Finset.mem_filter.mp hF).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hM1)))
        · exact Finset.disjoint_left.mp hdisj_M1M2 hM1 (Finset.mem_filter.mp hM2).1
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
          ← Finset.card_union_of_disjoint hd3, ← Finset.card_union_of_disjoint hd4]
      congr 1; ext e
      simp only [GyE, GyF, Gy3, GyM2, GyM1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((((⟨h, hy⟩ | ⟨h, hy⟩) | ⟨h, hy⟩) | ⟨h, hy⟩) | ⟨h, hy⟩)
        · exact ⟨hE01_sub h, hy⟩
        · exact ⟨hF0_sub h, hy⟩
        · exact ⟨(Finset.mem_sdiff.mp h).1, hy⟩
        · exact ⟨hM2_sub h, hy⟩
        · exact ⟨hM1_sub h, hy⟩
      · rintro ⟨hG, hy⟩
        rcases hpart_G e hG with h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hy⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hy⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨h, hy⟩))
        · exact Or.inl (Or.inr ⟨h, hy⟩)
        · exact Or.inr ⟨h, hy⟩
    -- Helper: for any m ≤ u - 5 with 3 ≤ j and m ≤ j - 3, GyE ∪ GyF ∪ {c3 < m} ⊆ {φ < j}
    have hcount_EF3 : ∀ m : ℕ, m ≤ u - 5 → 3 ≤ j → m + 3 ≤ j →
        GyE.card + GyF.card + (G3.attach.filter (fun e => e.1.2 = y ∧ (c3 e).val < m)).card ≤
          (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card := by
      intro m _ _ hm3
      let Bset := (G3.attach.filter (fun e => e.1.2 = y ∧ (c3 e).val < m)).image Subtype.val
      have hBcard : Bset.card = (G3.attach.filter (fun e => e.1.2 = y ∧ (c3 e).val < m)).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hdEF : Disjoint GyE GyF := Finset.disjoint_left.mpr fun e h1 h2 =>
        Finset.disjoint_left.mp hdisj_EF0 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have hdEFB : Disjoint (GyE ∪ GyF) Bset := Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h2
        have hnot := (Finset.mem_sdiff.mp z.2).2
        rcases Finset.mem_union.mp h1 with hE | hF
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hE).1)))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mp hF).1)
      have hsub : GyE ∪ GyF ∪ Bset ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
        intro e he
        rcases Finset.mem_union.mp he with hEF | hB
        · rcases Finset.mem_union.mp hEF with hE | hF
          · have hE' := Finset.mem_filter.mp hE
            have hb1 := hbase_E01 e hE'.1; have hlt := (hφ01_rng e hE'.1).2
            exact Finset.mem_filter.mpr ⟨hE01_sub hE'.1, hE'.2, by omega⟩
          · have hF' := Finset.mem_filter.mp hF
            have hb2 := hbase_F0 e hF'.1
            exact Finset.mem_filter.mpr ⟨hF0_sub hF'.1, hF'.2, by omega⟩
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hB
          have hz' := Finset.mem_filter.mp hz
          have hb3 := hbase_G3 z; have hltc : (c3 z).val < m := hz'.2.2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hz'.2.1, by omega⟩
      calc GyE.card + GyF.card + (G3.attach.filter (fun e => e.1.2 = y ∧ (c3 e).val < m)).card
          = GyE.card + GyF.card + Bset.card := by rw [hBcard]
        _ = (GyE ∪ GyF ∪ Bset).card := by rw [Finset.card_union_of_disjoint hdEFB, Finset.card_union_of_disjoint hdEF]
        _ ≤ _ := Finset.card_le_card hsub
    -- Also for j = u - 1: everything except GyM1 has φ < u - 1!
    have hcount_um1 : j = u - 1 →
        (G.filter (fun e => e.2 = y)).card - GyM1.card ≤
          (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card := by
      intro hjm1
      have hsub : (G.filter (fun e => e.2 = y)) \ GyM1 ⊆
          G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
        intro e he
        have he1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
        have hnotM1 : e ∉ M_top1 := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨h, he1.2⟩)
        refine Finset.mem_filter.mpr ⟨he1.1, he1.2, ?_⟩
        rcases hpart_G e he1.1 with h | h | h | h | h
        · have := hbase_E01 e h; have := (hφ01_rng e h).2; omega
        · have := hbase_F0 e h; omega
        · have := hbase_G3 ⟨e, h⟩; dsimp only at this; have := (c3 ⟨e, h⟩).isLt; omega
        · have := hbase_M2 e h; omega
        · exact (hnotM1 h).elim
      have hsubM1 : GyM1 ⊆ G.filter (fun e => e.2 = y) := fun e he =>
        Finset.mem_filter.mpr ⟨hM1_sub (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
      have := Finset.card_sdiff_of_subset hsubM1 ▸ Finset.card_le_card hsub
      exact this
    -- And for j = u: ALL edges in G have φ < u!
    have hcount_u : j = u →
        (G.filter (fun e => e.2 = y)).card ≤
          (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card := by
      intro hju'
      have hall : G.filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
        intro e he
        have he' := Finset.mem_filter.mp he
        refine Finset.mem_filter.mpr ⟨he'.1, he'.2, ?_⟩
        rcases hpart_G e he'.1 with h | h | h | h | h
        · have := hbase_E01 e h; have := (hφ01_rng e h).2; omega
        · have := hbase_F0 e h; omega
        · have := hbase_G3 ⟨e, h⟩; dsimp only at this; have := (c3 ⟨e, h⟩).isLt; omega
        · have := hbase_M2 e h; omega
        · have := hbase_M1 e h; omega
      exact Finset.card_le_card hall
    -- Dispatch the 3 cases of hy_cases
    have h1_all : 1 ≤ dy y + bonus y := hdy_bonus1 y hyU
    have hGy3_eq : Gy3.card = (G3.filter (fun e => e.2 = y)).card := rfl
    rcases hy_cases y hyU with ⟨h1, hF2, ⟨eov, heovF, heovy, heov1⟩, hM10, hM21⟩ |
        ⟨h2, hF1, hM12le, hM1le⟩ | ⟨h3, hM10, hM20⟩
    · -- Case (i): needy y ∈ T_need (2 ≤ GyF, ∃ overlap edge in F₀)
      change 1 ≤ dy y + bonus y at h1
      change 2 ≤ GyF.card at hF2
      change 1 ≤ (forbAt eov.1 ∩ forbAt eov.2).card at heov1
      change GyM1.card + GyM2.card ≤ bonus y + 2 at hM10
      change GyM1.card ≤ bonus y + 1 at hM21
      by_cases hj1' : j = 1
      · omega
      · by_cases hj2' : j = 2
        · have hmem : eov ∈ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
            refine Finset.mem_filter.mpr ⟨hF0_sub heovF, heovy, ?_⟩
            have hbF := hbase_F0 eov heovF
            have hdx_pos : 1 ≤ dx eov.1 := by
              by_contra h0
              have hfx0 : (forbAt eov.1).card = 0 := by
                have hle := Finset.card_image_le (f := cU) (s := LU'.attach.filter (fun A => eov.1 ∈ A.1))
                have hbij : (LU'.attach.filter (fun A => eov.1 ∈ A.1)).card ≤ dx eov.1 := by
                  have h1' : (LU'.attach.filter (fun A => eov.1 ∈ A.1)).card =
                      (LU'.filter (fun a => eov.1 ∈ a)).card := by
                    apply Finset.card_bij (fun A _ => A.1)
                    · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
                    · intro A₁ _ A₂ _ h; exact Subtype.ext h
                    · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
                  rw [h1']; exact Finset.card_le_card fun a ha =>
                    Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
                change (forbAt eov.1).card ≤ _ at hle
                omega
              have : (forbAt eov.1 ∩ forbAt eov.2).card ≤ (forbAt eov.1).card :=
                Finset.card_le_card Finset.inter_subset_left
              omega
            have hov1 : ov eov = 1 := by dsimp only [ov]; rw [if_pos ⟨heov1, hdx_pos⟩]
            omega
          have hpos : 1 ≤ (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card :=
            Finset.card_pos.mpr ⟨eov, hmem⟩
          omega
        · by_cases hjum2 : j ≤ u - 2
          · have hle := hcount_EF3 (j - 3) (by omega) (by omega) (by omega)
            have hfib := equitable_fiber_lt_ge (by omega) G3 c3 hc3_eq y (j - 3) (by omega)
            by_cases hDy : u - 5 ≤ Gy3.card
            · have := hfib.1 hDy; omega
            · have := hfib.2 (by omega); omega
          · by_cases hjum1 : j = u - 1
            · have := hcount_um1 hjum1; omega
            · have := hcount_u (by omega); omega
    · -- Case (ii): y ∈ U₀_cov ∪ U₁ ∪ U₂ (2 ≤ GyE + dy + bonus, 1 ≤ GyF)
      change 2 ≤ GyE.card + dy y + bonus y at h2
      change 1 ≤ GyF.card at hF1
      change GyM1.card + GyM2.card ≤ bonus y + 2 at hM12le
      change GyM1.card ≤ bonus y at hM1le
      by_cases hj1' : j = 1
      · omega
      · by_cases hj2 : j = 2
        · have hEsub : GyE ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := fun e he => by
            have he' := Finset.mem_filter.mp he
            have hb1 := hbase_E01 e he'.1; have hlt := (hφ01_rng e he'.1).2
            exact Finset.mem_filter.mpr ⟨hE01_sub he'.1, he'.2, by omega⟩
          have := Finset.card_le_card hEsub; omega
        · by_cases hjum2 : j ≤ u - 2
          · have hle := hcount_EF3 (j - 3) (by omega) (by omega) (by omega)
            have hfib := equitable_fiber_lt_ge (by omega) G3 c3 hc3_eq y (j - 3) (by omega)
            by_cases hDy : u - 5 ≤ Gy3.card
            · have := hfib.1 hDy; omega
            · have := hfib.2 (by omega); omega
          · by_cases hjum1 : j = u - 1
            · have := hcount_um1 hjum1; omega
            · have := hcount_u (by omega); omega
    · -- Case (iii): y ∈ U_{≥3} (3 ≤ GyE + dy + bonus, GyM1 = GyM2 = 0)
      change 3 ≤ GyE.card + dy y + bonus y at h3
      change GyM1.card = 0 at hM10
      change GyM2.card = 0 at hM20
      by_cases hj1' : j = 1
      · omega
      · by_cases hj3 : j ≤ 3
        · have hEsub : GyE ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := fun e he => by
            have he' := Finset.mem_filter.mp he
            have hb1 := hbase_E01 e he'.1; have hlt := (hφ01_rng e he'.1).2
            exact Finset.mem_filter.mpr ⟨hE01_sub he'.1, he'.2, by omega⟩
          have := Finset.card_le_card hEsub; omega
        · by_cases hjum2 : j ≤ u - 2
          · have hle := hcount_EF3 (j - 3) (by omega) (by omega) (by omega)
            have hfib := equitable_fiber_lt_ge (by omega) G3 c3 hc3_eq y (j - 3) (by omega)
            by_cases hDy : u - 5 ≤ Gy3.card
            · have := hfib.1 hDy; omega
            · have := hfib.2 (by omega); omega
          · by_cases hjum1 : j = u - 1
            · have := hcount_um1 hjum1; omega
            · have := hcount_u (by omega); omega

end E19EdgeOverlapBase

namespace E19Db2SlackF0

/- ## Section 1: Incidence & Small-Block Helpers -/

lemma deg_G_add_two_mul_deg_LU_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {x : Fin n} (hxb : x ∈ b) :
    (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
      (fun p => p.1 = x)).card +
    2 * (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card ≤ (Finset.univ \ b).card := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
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
      have := hlin a₁ ha1L a₂ ha2L hne; omega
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
    have := hlin _ hpL a haL hne_a; omega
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
    (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
      (fun p => p.2 = y)).card +
    (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = b.card := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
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
        have := hlin a₁ ha1L a₂ ha2L hne; omega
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
    have := hlin _ hpL a haL hne_a; omega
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
      have := hlin e₁ he1L e₂ he2L hne; omega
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
    have hmem : e ∈ ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, by omega⟩,
        hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩
    have hpos : 0 < (((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card := Finset.card_pos.mpr ⟨e, hmem⟩
    have h0 : (((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter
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

lemma mem_G_of_dx_zero {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x y : Fin n} (hxb : x ∈ b) (hyU : y ∈ Finset.univ \ b)
    (hdx0 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card = 0) :
    (x, y) ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) := by
  let U := Finset.univ \ b
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
  obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
  have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
  have hUle1 : (e ∩ U).card ≤ 1 := by
    by_contra hge2
    have hmem : e ∈ ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter (fun a => x ∈ a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, by omega⟩, hxe⟩
    have hpos : 0 < (((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter (fun a => x ∈ a)).card :=
      Finset.card_pos.mpr ⟨e, hmem⟩
    have h0 : (((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter (fun a => x ∈ a)).card = 0 := hdx0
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

/-- Every `x ∈ B₂` has a `LU_b`-line `a_x ∈ LU` through `x` with `(a_x ∩ U).card ≤ U.card / 2`. -/
lemma exists_small_LUb_of_B2 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {x : Fin n} (hxb : x ∈ b)
    (hdx2 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card = 2) :
    ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      x ∈ a ∧ (a ∩ (Finset.univ \ b)).card ≤ (Finset.univ \ b).card / 2 := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  obtain ⟨a₁, a₂, ha12, ha_eq⟩ := Finset.card_eq_two.mp hdx2
  have ha1_m : a₁ ∈ LU.filter (fun a => x ∈ a) := ha_eq ▸ Finset.mem_insert_self _ _
  have ha2_m : a₂ ∈ LU.filter (fun a => x ∈ a) := ha_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha1_LU : a₁ ∈ LU := (Finset.mem_filter.mp ha1_m).1
  have ha2_LU : a₂ ∈ LU := (Finset.mem_filter.mp ha2_m).1
  have hx1 : x ∈ a₁ := (Finset.mem_filter.mp ha1_m).2
  have hx2 : x ∈ a₂ := (Finset.mem_filter.mp ha2_m).2
  have ha1_L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha1_LU).1).2
  have ha2_L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha2_LU).1).2
  have hdisj : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun z hz1 hz2 => by
    have hzx : z ≠ x := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ (Finset.mem_inter.mp hz1).2)
    have hsub : ({z, x} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (Finset.mem_inter.mp hz2).1⟩
      · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
    have h2 := (Finset.card_pair hzx).symm ▸ Finset.card_le_card hsub
    have := hlin a₁ ha1_L a₂ ha2_L ha12; omega
  have hsum : (a₁ ∩ U).card + (a₂ ∩ U).card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  by_cases h1 : (a₁ ∩ U).card ≤ U.card / 2
  · exact ⟨a₁, ha1_LU, hx1, h1⟩
  · exact ⟨a₂, ha2_LU, hx2, by change (a₂ ∩ U).card ≤ U.card / 2; omega⟩

/- ## Section 2: Hall Selection of Distinct Disjoint Lines `e_v ∈ LU \ I₀` -/

/-- Hall matching for overlap recoloring (`u ≥ 7`):
Given `T_need ⊆ T_full ∪ T_tri` (every `v ∈ T_need` has `dy v = 0`, `deg_{LU'}(v) = u - 2`,
`T_tri.card ≤ 2`, every `LU`-block at `T_full` has card `2`) and a family `a_of : Fin n → Finset (Fin n)`
with `(a_of v ∩ U).card ≤ u / 2` and `v ∉ a_of v` for `v ∈ T_need`, there exists an injective map
`e_of : T_need → Finset (Fin n)` with `e_of v ∈ LU \ I₀`, `v.1 ∈ e_of v`, and `Disjoint (e_of v) (a_of v.1)`. -/
theorem exists_distinct_disj_lines_T {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu7 : 7 ≤ (Finset.univ \ b).card)
    (I₀ : Finset (Finset (Fin n)))
    (T_need T_full T_tri : Finset (Fin n))
    (hT_sub : T_need ⊆ T_full ∪ T_tri)
    (hT_dy0 : ∀ v ∈ T_need,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => v ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
    (hT_deg : ∀ v ∈ T_need,
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => v ∈ a)).card = (Finset.univ \ b).card - 2)
    (hTtri_le2 : T_tri.card ≤ 2)
    (hTf_card2 : ∀ p ∈ T_full,
      ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), p ∈ a → a.card = 2)
    (a_of : Fin n → Finset (Fin n))
    (ha_small : ∀ v ∈ T_need, (a_of v ∩ (Finset.univ \ b)).card ≤ (Finset.univ \ b).card / 2)
    (ha_notv : ∀ v ∈ T_need, v ∉ a_of v) :
    ∃ e_of : T_need → Finset (Fin n),
      Function.Injective e_of ∧
      (∀ v : T_need,
        e_of v ∈ ((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀ ∧
        v.1 ∈ e_of v ∧
        Disjoint (e_of v) (a_of v.1)) := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU' := LU \ I₀
  have hu7' : 7 ≤ u := hu7
  let avail : T_need → Finset (Finset (Fin n)) := fun v =>
    LU'.filter (fun e => v.1 ∈ e ∧ Disjoint e (a_of v.1))
  -- Left degree lower bound: ∀ v : T_need, 2 ≤ (avail v).card!
  have hleft_ge2 : ∀ v : T_need, 2 ≤ (avail v).card := by
    intro v
    let Ev := LU'.filter (fun e => v.1 ∈ e)
    let Bad := Ev.filter (fun e => ¬ Disjoint e (a_of v.1))
    have hEv_card : Ev.card = u - 2 := hT_deg v.1 v.2
    have hsub_U : ∀ e ∈ Ev, e ⊆ U := fun e he => by
      have heLU : e ∈ LU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
      have hve : v.1 ∈ e := (Finset.mem_filter.mp he).2
      have hdisj_b : Disjoint e b := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        have hpos : 0 < (LU.filter (fun a => v.1 ∈ a ∧ (a ∩ b).Nonempty)).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heLU, hve, Finset.nonempty_iff_ne_empty.mpr hne⟩⟩
        have h0 := hT_dy0 v.1 v.2
        change (LU.filter (fun a => v.1 ∈ a ∧ (a ∩ b).Nonempty)).card = 0 at h0
        omega
      exact fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.disjoint_left.mp hdisj_b hz⟩
    -- Every e ∈ Bad hits a_of v.1 ∩ U at some vertex w ≠ v.1, pairwise disjoint across Bad!
    have hBad_le : Bad.card ≤ (a_of v.1 ∩ U).card := by
      have hpw : (Bad : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e ∩ (a_of v.1 ∩ U)) := by
        intro e₁ h₁ e₂ h₂ hne
        have he1Ev := (Finset.mem_filter.mp h₁).1
        have he2Ev := (Finset.mem_filter.mp h₂).1
        have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1Ev).1).1).1).2
        have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he2Ev).1).1).1).2
        have hv1 : v.1 ∈ e₁ := (Finset.mem_filter.mp he1Ev).2
        have hv2 : v.1 ∈ e₂ := (Finset.mem_filter.mp he2Ev).2
        exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
          have hwv : w ≠ v.1 := fun h => ha_notv v.1 v.2 (h ▸ (Finset.mem_inter.mp (Finset.mem_inter.mp hw1).2).1)
          have hsub : ({w, v.1} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩
            · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
          have h2 := (Finset.card_pair hwv).symm ▸ Finset.card_le_card hsub
          have := hlin e₁ he1L e₂ he2L hne; omega
      calc Bad.card = ∑ _e ∈ Bad, 1 := by simp
        _ ≤ ∑ e ∈ Bad, (e ∩ (a_of v.1 ∩ U)).card := Finset.sum_le_sum fun e he => by
            have he' := Finset.mem_filter.mp he
            have hnotd := he'.2
            rw [Finset.not_disjoint_iff] at hnotd
            obtain ⟨w, hwe, hwa⟩ := hnotd
            exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwe, Finset.mem_inter.mpr ⟨hwa, hsub_U e he'.1 hwe⟩⟩⟩
        _ = (Bad.biUnion (fun e => e ∩ (a_of v.1 ∩ U))).card := (Finset.card_biUnion hpw).symm
        _ ≤ (a_of v.1 ∩ U).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    have hsplit : (avail v).card + Bad.card = Ev.card := by
      have hd : Disjoint (avail v) Bad := Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext e
      simp only [avail, Bad, Ev, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨⟨h1, h2⟩, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hd' : Disjoint e (a_of v.1)
        · exact Or.inl ⟨h1, h2, hd'⟩
        · exact Or.inr ⟨⟨h1, h2⟩, hd'⟩
    have hsm := ha_small v.1 v.2
    change (a_of v.1 ∩ U).card ≤ u / 2 at hsm
    omega
  -- Right degree upper bound: every e ∈ LU' contains ≤ 2 vertices of T_need!
  have hright_le2 : ∀ e ∈ LU', (T_need.filter (fun v => v ∈ e)).card ≤ 2 := by
    intro e heLU'
    have heLU : e ∈ LU := (Finset.mem_sdiff.mp heLU').1
    by_cases hhit : ∃ p ∈ T_full, p ∈ e
    · obtain ⟨p, hpT, hpe⟩ := hhit
      have he2 : e.card = 2 := hTf_card2 p hpT e heLU hpe
      exact (Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2).trans (by omega)
    · push Not at hhit
      have hsub_tri : T_need.filter (fun v => v ∈ e) ⊆ T_tri := by
        intro v hv
        have hv' := Finset.mem_filter.mp hv
        rcases Finset.mem_union.mp (hT_sub hv'.1) with hTf | hTt
        · exact (hhit v hTf hv'.2).elim
        · exact hTt
      exact (Finset.card_le_card hsub_tri).trans hTtri_le2
  -- Hall condition by double-counting 2 * s.card ≤ ∑_{v ∈ s} |avail v| ≤ 2 * (s.biUnion avail).card!
  have hhall : ∀ s : Finset T_need, s.card ≤ (s.biUnion avail).card := by
    intro s
    let N := s.biUnion avail
    let P := (s ×ˢ N).filter (fun p => p.2 ∈ avail p.1)
    have hP_ge : 2 * s.card ≤ P.card := by
      have hP1 : P.card = ∑ v ∈ s, (avail v).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [← Finset.card_eq_sum_ones]
        apply Finset.card_bij (fun p _ => p.2)
        · intro p hp
          have hp1 := Finset.mem_filter.mp hp
          have hp2 := Finset.mem_filter.mp hp1.1
          exact hp1.2 ▸ hp2.2
        · intro p₁ h₁ p₂ h₂ heq
          exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
        · intro e he
          exact ⟨(v, e), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_biUnion.mpr ⟨v, hv, he⟩⟩, he⟩, rfl⟩, rfl⟩
      rw [hP1]
      calc 2 * s.card = ∑ _v ∈ s, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ s, (avail v).card := Finset.sum_le_sum fun v _ => hleft_ge2 v
    have hP_le : P.card ≤ 2 * N.card := by
      have hP2 : P.card = ∑ e ∈ N, (s.filter (fun v => e ∈ avail v)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.card_eq_sum_ones]
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp
          have hp1 := Finset.mem_filter.mp hp
          have hp2 := Finset.mem_filter.mp hp1.1
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp2.1).1, hp1.2 ▸ hp2.2⟩
        · intro p₁ h₁ p₂ h₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        · intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact ⟨(v, e), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hv'.1, he⟩, hv'.2⟩, rfl⟩, rfl⟩
      rw [hP2]
      calc ∑ e ∈ N, (s.filter (fun v => e ∈ avail v)).card
          ≤ ∑ _e ∈ N, 2 := Finset.sum_le_sum fun e he => by
            obtain ⟨v₀, _, hv0⟩ := Finset.mem_biUnion.mp he
            have heLU' : e ∈ LU' := (Finset.mem_filter.mp hv0).1
            have hsub_im : (s.filter (fun v => e ∈ avail v)).image Subtype.val ⊆ T_need.filter (fun v => v ∈ e) := by
              intro w hw
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
              exact Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2.1⟩
            have him := Finset.card_image_of_injective (s.filter (fun v => e ∈ avail v)) Subtype.val_injective
            exact (him.symm ▸ Finset.card_le_card hsub_im).trans (hright_le2 e heLU')
        _ = 2 * N.card := by simp [mul_comm]
    change s.card ≤ N.card
    omega
  obtain ⟨e_of, he_inj, he_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail).mp hhall
  refine ⟨e_of, he_inj, fun v => ?_⟩
  have hm := Finset.mem_filter.mp (he_mem v)
  exact ⟨hm.1, hm.2.1, hm.2.2⟩

/- ## Section 3: Hall Matching `Y_rem → b \ b_ov` Avoiding `E01 ∪ M_top1 ∪ M_top2` -/

/-- Hall matching for `F₀` second pass (`exists_F0_matching`):
Given `T_all = T_cov ⊔ T_need` (`T_all ⊆ U₀`, `T_cov.card = 2 * B₀.card + B₁.card`, `3 ≤ T_need.card`),
`b_ov ⊆ B₂`, `b_rem = b \ b_ov`, `Y_rem ⊆ U` with `T_all ⊆ Y_rem`, `Y_rem.card ≤ b_rem.card`,
`∀ y ∈ Y_rem \ T_all, dy y ≤ 2`, and `E01, M_top1, M_top2 ⊆ G` supported on `B₀ ∪ B₁` on the left and
`T_all` on the right with standard degree caps (`deg_{E01} ≤ 2` on `B₀`, `≤ 1` on `B₁`;
`deg_{M1} ≤ 1` on `B₀`, `0` on `B₁`; `deg_{M2} ≤ 1` on `B₀ ∪ B₁`; right caps `≤ 1` on `T_cov`,
`0` for `E01` on `T_need`, `≤ 1` for `M1, M2` on `T_all`),
there exists an injective map `f_rem : Y_rem → Fin n` landing in `b_rem` along edges of
`G \ (E01 ∪ M_top1 ∪ M_top2)`. -/
theorem exists_F0_matching {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (T_cov T_need Y_rem b_ov : Finset (Fin n))
    (hTdisj : Disjoint T_cov T_need)
    (hTall_sub_Y : T_cov ∪ T_need ⊆ Y_rem)
    (hY_U : Y_rem ⊆ Finset.univ \ b)
    (hTall_dy0 : ∀ y ∈ T_cov ∪ T_need,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
    (hY_dy2 : ∀ y ∈ Y_rem, y ∉ T_cov ∪ T_need →
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 2)
    (hTcov_card : T_cov.card =
      2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card)
    (hTneed_ge2 : 2 ≤ T_need.card)
    (h5_or_ge3 : 5 ≤ (b \ b_ov).card ∨ 3 ≤ T_need.card)
    (hY_le_brem : Y_rem.card ≤ (b \ b_ov).card)
    (E01 M_top1 M_top2 : Finset (Fin n × Fin n))
    (hForb_B01 : ∀ e ∈ E01 ∪ M_top1 ∪ M_top2,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card ≤ 1)
    (hForb_Tall : ∀ e ∈ E01 ∪ M_top1 ∪ M_top2, e.2 ∈ T_cov ∪ T_need)
    (hForb_degL_B0 : ∀ x ∈ b,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0 →
      ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x)).card ≤ 4)
    (hForb_degL_B1 : ∀ x ∈ b,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1 →
      ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x)).card ≤ 2)
    (hForb_degR_cov : ∀ y ∈ T_cov,
      ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.2 = y)).card ≤ 2)
    (hForb_degR_need : ∀ y ∈ T_need,
      ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.2 = y)).card ≤ 1)
    (hForb_inter_B0 : ∀ x₁ ∈ b,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x₁ ∈ a)).card = 0 →
      ∀ x₂ ∈ b,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x₂ ∈ a)).card = 0 →
      x₁ ≠ x₂ →
      (((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₁)).image Prod.snd ∩
       ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₂)).image Prod.snd).card ≤ 2) :
    ∃ f_rem : Y_rem → Fin n,
      Function.Injective f_rem ∧
      (∀ y : Y_rem,
        f_rem y ∈ b \ b_ov ∧
        (f_rem y, y.1) ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) ∧
        (f_rem y, y.1) ∉ E01 ∪ M_top1 ∪ M_top2) := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  let T_all := T_cov ∪ T_need
  let b_rem := b \ b_ov
  let Forb := E01 ∪ M_top1 ∪ M_top2
  let H : Y_rem → Finset (Fin n) := fun y =>
    b_rem.filter (fun x => (x, y.1) ∈ G ∧ (x, y.1) ∉ Forb)
  have hTall_card : T_all.card = T_cov.card + T_need.card := Finset.card_union_of_disjoint hTdisj
  have hTcov_card' : T_cov.card = 2 * B₀.card + B₁.card := hTcov_card
  -- Helper: miss-count at each y : Y_rem
  have hmiss_notTall : ∀ y : Y_rem, y.1 ∉ T_all → (b_rem \ H y).card ≤ 2 := by
    intro y hy_nT
    have hmiss_sub : b_rem \ H y ⊆ b \ ((G.filter (fun e => e.2 = y.1)).image Prod.fst) := by
      intro x hx
      have hx_rem := (Finset.mem_sdiff.mp hx).1
      have hxb : x ∈ b := (Finset.mem_sdiff.mp hx_rem).1
      refine Finset.mem_sdiff.mpr ⟨hxb, fun hmem => (Finset.mem_sdiff.mp hx).2 ?_⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
      have hp' := Finset.mem_filter.mp hp
      have hG : (p.1, y.1) ∈ G := hp'.2 ▸ hp'.1
      have hnotF : (p.1, y.1) ∉ Forb := fun hF => hy_nT (hForb_Tall (p.1, y.1) hF)
      exact Finset.mem_filter.mpr ⟨hx_rem, hG, hnotF⟩
    have hdegG := deg_G_add_deg_LUb_eq L b hb hlin hcov (hY_U y.2)
    change (G.filter (fun e => e.2 = y.1)).card + dy y.1 = b.card at hdegG
    have him_card : ((G.filter (fun e => e.2 = y.1)).image Prod.fst).card = (G.filter (fun e => e.2 = y.1)).card := by
      apply Finset.card_image_of_injOn
      intro p₁ h₁ p₂ h₂ heq
      exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
    have him_sub : (G.filter (fun e => e.2 = y.1)).image Prod.fst ⊆ b := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    have hle1 := Finset.card_le_card hmiss_sub
    rw [Finset.card_sdiff_of_subset him_sub, him_card] at hle1
    have hdy2 := hY_dy2 y.1 y.2 hy_nT
    change dy y.1 ≤ 2 at hdy2
    omega
  have hmiss_Tall : ∀ y : Y_rem, y.1 ∈ T_all →
      (b_rem \ H y).card ≤ (Forb.filter (fun e => e.2 = y.1)).card := by
    intro y hyT
    have hsub : b_rem \ H y ⊆ (Forb.filter (fun e => e.2 = y.1)).image Prod.fst := by
      intro x hx
      have hx_rem := (Finset.mem_sdiff.mp hx).1
      have hxb : x ∈ b := (Finset.mem_sdiff.mp hx_rem).1
      have hG : (x, y.1) ∈ G := mem_G_of_dy_zero L b hb hlin hcov hxb (hY_U y.2) (hTall_dy0 y.1 hyT)
      have hF : (x, y.1) ∈ Forb := by
        by_contra hnotF
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hx_rem, hG, hnotF⟩)
      exact Finset.mem_image.mpr ⟨(x, y.1), Finset.mem_filter.mpr ⟨hF, rfl⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Check Hall's condition ∀ s : Finset Y_rem, s.card ≤ (s.biUnion H).card!
  have hhall : ∀ s : Finset Y_rem, s.card ≤ (s.biUnion H).card := by
    intro s
    by_contra hlt
    push Not at hlt
    let N := s.biUnion H
    have hN_sub : N ⊆ b_rem := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    let M := b_rem \ N
    have hM_card : M.card = b_rem.card - N.card := Finset.card_sdiff_of_subset hN_sub
    let S : Finset (Fin n) := s.image Subtype.val
    have hS_sub_Y : S ⊆ Y_rem := fun y hy => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy; exact z.2
    have hS_card : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hYdiff_card : (Y_rem \ S).card = Y_rem.card - S.card := Finset.card_sdiff_of_subset hS_sub_Y
    have hS_le_Y : S.card ≤ Y_rem.card := Finset.card_le_card hS_sub_Y
    have hY_le_brem' : Y_rem.card ≤ b_rem.card := hY_le_brem
    have hN_lt_s : N.card < s.card := hlt
    have hM_ge_Ydiff : (Y_rem \ S).card + 1 ≤ M.card := by omega
    have hS_pos : 0 < s.card := by omega
    -- Step A: S cannot be disjoint from T_all!
    have hS_hits_Tall : ∃ y : Y_rem, y ∈ s ∧ y.1 ∈ T_all := by
      by_contra hno
      push Not at hno
      obtain ⟨y₀, hy0s⟩ := Finset.card_pos.mp hS_pos
      have hmiss2 : (b_rem \ H y₀).card ≤ 2 := hmiss_notTall y₀ (hno y₀ hy0s)
      have hH_sub_N : H y₀ ⊆ N := Finset.subset_biUnion_of_mem H hy0s
      have hH_sub_b : H y₀ ⊆ b_rem := Finset.filter_subset _ _
      have hN_ge : b_rem.card - 2 ≤ N.card := by
        have h1 := Finset.card_sdiff_of_subset hH_sub_b
        have h2 := Finset.card_le_card hH_sub_N
        omega
      have hdisjST : Disjoint S T_all := Finset.disjoint_left.mpr fun w hwS hwT => by
        obtain ⟨z, hzs, rfl⟩ := Finset.mem_image.mp hwS
        exact hno z hzs hwT
      have hS_le : S.card + T_all.card ≤ Y_rem.card := by
        rw [← Finset.card_union_of_disjoint hdisjST]
        exact Finset.card_le_card (Finset.union_subset hS_sub_Y hTall_sub_Y)
      omega
    -- Step B: S cannot be contained in T_cov!
    have hS_hits_notcov : ∃ y : Y_rem, y ∈ s ∧ y.1 ∉ T_cov := by
      by_contra hno
      push Not at hno
      obtain ⟨y₀, hy0s⟩ := Finset.card_pos.mp hS_pos
      have hy0_cov : y₀.1 ∈ T_cov := hno y₀ hy0s
      have hmiss2 : (b_rem \ H y₀).card ≤ 2 :=
        (hmiss_Tall y₀ (Finset.mem_union_left _ hy0_cov)).trans (hForb_degR_cov y₀.1 hy0_cov)
      have hH_sub_N : H y₀ ⊆ N := Finset.subset_biUnion_of_mem H hy0s
      have hH_sub_b : H y₀ ⊆ b_rem := Finset.filter_subset _ _
      have hN_ge : b_rem.card - 2 ≤ N.card := by
        have h1 := Finset.card_sdiff_of_subset hH_sub_b
        have h2 := Finset.card_le_card hH_sub_N
        omega
      have hdisjSn : Disjoint S T_need := Finset.disjoint_left.mpr fun w hwS hwN => by
        obtain ⟨z, hzs, rfl⟩ := Finset.mem_image.mp hwS
        exact Finset.disjoint_left.mp hTdisj (hno z hzs) hwN
      have hS_le : S.card + T_need.card ≤ Y_rem.card := by
        rw [← Finset.card_union_of_disjoint hdisjSn]
        exact Finset.card_le_card (Finset.union_subset hS_sub_Y
          ((Finset.subset_union_right : T_need ⊆ T_all).trans hTall_sub_Y))
      omega
    obtain ⟨yT, hyTs, hyT_all⟩ := hS_hits_Tall
    obtain ⟨yN, hyNs, hyN_notcov⟩ := hS_hits_notcov
    -- Step C: M.card ≤ 2 (from yN ∉ T_cov!)
    have hM_le2 : M.card ≤ 2 := by
      have hsub : M ⊆ b_rem \ H yN := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun hH =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨yN, hyNs, hH⟩)⟩
      have hle := Finset.card_le_card hsub
      by_cases hyN_all : yN.1 ∈ T_all
      · have hyN_need : yN.1 ∈ T_need := by
          rcases Finset.mem_union.mp hyN_all with h | h
          · exact (hyN_notcov h).elim
          · exact h
        exact hle.trans (((hmiss_Tall yN hyN_all).trans (hForb_degR_need yN.1 hyN_need)).trans (by decide))
      · exact hle.trans (hmiss_notTall yN hyN_all)
    -- Step D: Every x ∈ M satisfies x ∈ b ∧ dx x ≤ 1 (since yT ∈ T_all hits all x ∈ b_rem with dx x > 1!)
    have hM_sub_B01 : ∀ x ∈ M, x ∈ b ∧ dx x ≤ 1 := by
      intro x hxM
      have hx_rem : x ∈ b_rem := (Finset.mem_sdiff.mp hxM).1
      have hxb : x ∈ b := (Finset.mem_sdiff.mp hx_rem).1
      have hx_notH : x ∉ H yT := fun hH =>
        (Finset.mem_sdiff.mp hxM).2 (Finset.mem_biUnion.mpr ⟨yT, hyTs, hH⟩)
      have hG : (x, yT.1) ∈ G := mem_G_of_dy_zero L b hb hlin hcov hxb (hY_U yT.2) (hTall_dy0 yT.1 hyT_all)
      have hF : (x, yT.1) ∈ Forb := by
        by_contra hnotF
        exact hx_notH (Finset.mem_filter.mpr ⟨hx_rem, hG, hnotF⟩)
      exact ⟨hxb, hForb_B01 (x, yT.1) hF⟩
    -- Helper: for any x ∈ M, EVERY y ∈ S ∩ T_all has (x, y) ∈ Forb!
    have hM_all_Forb : ∀ x ∈ M, (S ∩ T_all).card ≤ (Forb.filter (fun e => e.1 = x)).card := by
      intro x hxM
      have hxb : x ∈ b := (hM_sub_B01 x hxM).1
      have hx_rem : x ∈ b_rem := (Finset.mem_sdiff.mp hxM).1
      have hsub : S ∩ T_all ⊆ (Forb.filter (fun e => e.1 = x)).image Prod.snd := by
        intro y hy
        obtain ⟨z, hzs, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
        have hzT : z.1 ∈ T_all := (Finset.mem_inter.mp hy).2
        have hG : (x, z.1) ∈ G := mem_G_of_dy_zero L b hb hlin hcov hxb (hY_U z.2) (hTall_dy0 z.1 hzT)
        have hF : (x, z.1) ∈ Forb := by
          by_contra hnotF
          exact (Finset.mem_sdiff.mp hxM).2 (Finset.mem_biUnion.mpr ⟨z, hzs, Finset.mem_filter.mpr ⟨hx_rem, hG, hnotF⟩⟩)
        exact Finset.mem_image.mpr ⟨(x, z.1), Finset.mem_filter.mpr ⟨hF, rfl⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    -- Also T_all.card ≤ (S ∩ T_all).card + (Y_rem \ S).card!
    have hTall_split : T_all.card ≤ (S ∩ T_all).card + (Y_rem \ S).card := by
      have hsub : T_all ⊆ (S ∩ T_all) ∪ (Y_rem \ S) := fun y hy => by
        by_cases hyS : y ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyS, hy⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hTall_sub_Y hy, hyS⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    -- Step E: Rule out any x ∈ M with dx x = 1, then rule out M ⊆ B₀ (1 ≤ M.card ≤ 2)!
    have hM_le_B01 : M.card ≤ B₀.card + B₁.card := by
      have hsub : M ⊆ B₀ ∪ B₁ := fun x hxM => by
        obtain ⟨hxb, hdx1⟩ := hM_sub_B01 x hxM
        by_cases h0 : dx x = 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxb, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxb, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hM_sub_B0 : M ⊆ B₀ := by
      intro x hxM
      obtain ⟨hxb, hdx1⟩ := hM_sub_B01 x hxM
      by_cases hdx0 : dx x = 0
      · exact Finset.mem_filter.mpr ⟨hxb, hdx0⟩
      · exfalso
        have hdx_eq1 : dx x = 1 := by omega
        have hle2 := (hM_all_Forb x hxM).trans (hForb_degL_B1 x hxb hdx_eq1)
        omega
    have hM_le_B0 : M.card ≤ B₀.card := Finset.card_le_card hM_sub_B0
    -- For ANY x ∈ M ⊆ B₀, EVERY y ∈ S satisfies (x, y) ∈ Forb (since dx x = 0 ⇒ (x, y) ∈ G)!
    have hS_sub_Forb_B0 : ∀ x ∈ M, S ⊆ (Forb.filter (fun e => e.1 = x)).image Prod.snd := by
      intro x hxM y hyS
      obtain ⟨z, hzs, rfl⟩ := Finset.mem_image.mp hyS
      have hx0 := Finset.mem_filter.mp (hM_sub_B0 hxM)
      have hx_rem : x ∈ b_rem := (Finset.mem_sdiff.mp hxM).1
      have hG : (x, z.1) ∈ G := mem_G_of_dx_zero L b hb hlin hcov hx0.1 (hY_U z.2) hx0.2
      have hF : (x, z.1) ∈ Forb := by
        by_contra hnotF
        exact (Finset.mem_sdiff.mp hxM).2 (Finset.mem_biUnion.mpr ⟨z, hzs, Finset.mem_filter.mpr ⟨hx_rem, hG, hnotF⟩⟩)
      exact Finset.mem_image.mpr ⟨(x, z.1), Finset.mem_filter.mpr ⟨hF, rfl⟩, rfl⟩
    by_cases hM1 : M.card = 1
    · obtain ⟨x₀, hx0M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
      have hx0B0 := Finset.mem_filter.mp (hM_sub_B0 hx0M)
      have hS_le4 : S.card ≤ 4 :=
        ((Finset.card_le_card (hS_sub_Forb_B0 x₀ hx0M)).trans Finset.card_image_le).trans
          (hForb_degL_B0 x₀ hx0B0.1 hx0B0.2)
      have hTall_le_Y : T_all.card ≤ Y_rem.card := Finset.card_le_card hTall_sub_Y
      have hN_le_brem : N.card ≤ b_rem.card := Finset.card_le_card hN_sub
      rcases h5_or_ge3 with h5 | h3
      · change 5 ≤ b_rem.card at h5; omega
      · omega
    · have hM_gt1 : 1 < M.card := by omega
      obtain ⟨x₀, hx0M, x₁, hx1M, hne01⟩ := Finset.one_lt_card.mp hM_gt1
      have hx0B0 := Finset.mem_filter.mp (hM_sub_B0 hx0M)
      have hx1B0 := Finset.mem_filter.mp (hM_sub_B0 hx1M)
      have hS_le2 : S.card ≤ 2 :=
        (Finset.card_le_card (Finset.subset_inter (hS_sub_Forb_B0 x₀ hx0M) (hS_sub_Forb_B0 x₁ hx1M))).trans
          (hForb_inter_B0 x₀ hx0B0.1 hx0B0.2 x₁ hx1B0.1 hx1B0.2 hne01)
      have hTall_le_Y : T_all.card ≤ Y_rem.card := Finset.card_le_card hTall_sub_Y
      omega
  obtain ⟨f_rem, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' H).mp hhall
  refine ⟨f_rem, hf_inj, fun y => ?_⟩
  have hm := Finset.mem_filter.mp (hf_mem y)
  exact ⟨hm.1, hm.2.1, hm.2.2⟩


lemma exists_E01_Mtop_of_T_all {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (T_all : Finset (Fin n))
    (hTall_U : T_all ⊆ Finset.univ \ b)
    (hTall_dy0 : ∀ y ∈ T_all,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
    (fT : Fin T_all.card ≃ T_all)
    (ht_ge2 :
      2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card + 2 ≤
      T_all.card)
    (T_cov T_need : Finset (Fin n))
    (hTcov_def : T_cov = (Finset.univ : Finset (Fin (2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card + (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card))).image (fun i => (fT ⟨i.val, by omega⟩).1))
    (hTdisj : Disjoint T_cov T_need)
    (hTunion : T_cov ∪ T_need = T_all) :
    ∃ (E01 M_top1 M_top2 : Finset (Fin n × Fin n)) (φ01 : Fin n × Fin n → ℕ),
      E01 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) ∧
      M_top1 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) ∧
      M_top2 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) ∧
      Disjoint E01 M_top1 ∧
      Disjoint E01 M_top2 ∧
      Disjoint M_top1 M_top2 ∧
      (∀ y : Fin n, (E01.filter (fun e => e.2 = y)).card ≤ 1) ∧
      (∀ y ∈ T_cov, 1 ≤ (E01.filter (fun e => e.2 = y)).card) ∧
      (∀ y ∈ T_need, (E01.filter (fun e => e.2 = y)).card = 0) ∧
      (∀ y : Fin n, (M_top1.filter (fun e => e.2 = y)).card ≤ 1) ∧
      (∀ y : Fin n, (M_top2.filter (fun e => e.2 = y)).card ≤ 1) ∧
      (∀ x : Fin n, (M_top1.filter (fun e => e.1 = x)).card ≤ 1) ∧
      (∀ x : Fin n, (M_top2.filter (fun e => e.1 = x)).card ≤ 1) ∧
      (∀ e ∈ E01 ∪ M_top1 ∪ M_top2, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card ≤ 1) ∧
      (∀ e ∈ E01 ∪ M_top1 ∪ M_top2, e.2 ∈ T_cov ∪ T_need) ∧
      (∀ x ∈ b, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0 → (E01.filter (fun e => e.1 = x)).card = 2) ∧
      (∀ x ∈ b, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1 → (E01.filter (fun e => e.1 = x)).card = 1) ∧
      (∀ x ∈ b, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0 → (M_top1.filter (fun e => e.1 = x)).card = 1) ∧
      (∀ x ∈ b, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1 → (M_top1.filter (fun e => e.1 = x)).card = 0) ∧
      (∀ x ∈ b, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 1 → (M_top2.filter (fun e => e.1 = x)).card = 1) ∧
      (∀ y : Fin n, (M_top1.filter (fun e => e.2 = y)).card + (M_top2.filter (fun e => e.2 = y)).card ≤ 1) ∧
      (∀ x₁ ∈ b, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x₁ ∈ a)).card = 0 →
        ∀ x₂ ∈ b, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x₂ ∈ a)).card = 0 →
        x₁ ≠ x₂ →
        (((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₁)).image Prod.snd ∩
         ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₂)).image Prod.snd).card ≤ 2) ∧
      (∀ e ∈ E01, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card ≤ φ01 e ∧ φ01 e < 2) ∧
      (∀ e₁ ∈ E01, ∀ e₂ ∈ E01, e₁ ≠ e₂ → e₁.1 = e₂.1 → φ01 e₁ ≠ φ01 e₂) ∧
      (∀ e ∈ M_top1, (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0) := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  set C := 2 * B₀.card + B₁.card with hC_def
  have ht_ge2' : C + 2 ≤ T_all.card := ht_ge2
  change T_cov = (Finset.univ : Finset (Fin C)).image (fun i => (fT ⟨i.val, by omega⟩).1) at hTcov_def
  have hB0_equiv : Nonempty (Fin B₀.card ≃ B₀) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  have hB1_equiv : Nonempty (Fin B₁.card ≃ B₁) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let fB0 : Fin B₀.card ≃ B₀ := Classical.choice hB0_equiv
  let fB1 : Fin B₁.card ≃ B₁ := Classical.choice hB1_equiv
  let E01_0 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, (fT ⟨2 * i.val, by omega⟩).1))
  let E01_1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, (fT ⟨2 * i.val + 1, by omega⟩).1))
  let E01_B1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₁.card)).image (fun j => ((fB1 j).1, (fT ⟨2 * B₀.card + j.val, by omega⟩).1))
  let E01 : Finset (Fin n × Fin n) := E01_0 ∪ E01_1 ∪ E01_B1
  let φ01 : Fin n × Fin n → ℕ := fun e => if e ∈ E01_0 then 0 else 1
  let M_top1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, (fT ⟨2 * i.val + 2, by omega⟩).1))
  let M_top2_B0 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, (fT ⟨2 * i.val + 3, by omega⟩).1))
  let M_top2_B1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₁.card)).image (fun j => ((fB1 j).1, (fT ⟨2 * B₀.card + j.val + 2, by omega⟩).1))
  let M_top2 : Finset (Fin n × Fin n) := M_top2_B0 ∪ M_top2_B1
  have hB0_disj_B1 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hmem_G_T : ∀ x ∈ b, ∀ k : Fin T_all.card, (x, (fT k).1) ∈ G := fun x hxb k =>
    mem_G_of_dy_zero L b hb hlin hcov hxb (hTall_U (fT k).2) (hTall_dy0 _ (fT k).2)
  -- Disjointness & basic properties of E01, M_top1, M_top2 (by exact index arithmetic!)
  have hE01_sub : E01 ⊆ G := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB0 i).2).1 _
    · intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB0 i).2).1 _
    · intro e he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB1 j).2).1 _
  have hM1_sub : M_top1 ⊆ G := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB0 i).2).1 _
  have hM2_sub : M_top2 ⊆ G := Finset.union_subset
    (fun e he => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB0 i).2).1 _)
    (fun e he => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB1 j).2).1 _)
  have hdisj_E0E1 : Disjoint E01_0 E01_1 := Finset.disjoint_left.mpr fun e h0 h1 => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
    have hij : j = i := fB0.injective (Subtype.ext (congrArg Prod.fst hj))
    have hidx := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd hj))); dsimp at hidx; subst hij; omega
  have hdisj_EM1 : Disjoint E01 M_top1 := Finset.disjoint_left.mpr fun e hE hM => by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hM
    rcases Finset.mem_union.mp hE with h01 | hB1
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
        have hik : k = i := fB0.injective (Subtype.ext (congrArg Prod.fst hk))
        have hidx := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd hk))); dsimp at hidx; subst hik; omega
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        have hik : k = i := fB0.injective (Subtype.ext (congrArg Prod.fst hk))
        have hidx := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd hk))); dsimp at hidx; subst hik; omega
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
      have hfst : (fB0 k).1 = (fB1 j).1 := congrArg Prod.fst hk
      exact Finset.disjoint_left.mp hB0_disj_B1 (hfst ▸ (fB0 k).2) (fB1 j).2
  have hdisj_EM2 : Disjoint E01 M_top2 := Finset.disjoint_left.mpr fun e hE hM => by
    rcases Finset.mem_union.mp hM with hM0 | hM1
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hM0
      rcases Finset.mem_union.mp hE with h01 | hB1
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
          have hik : k = i := fB0.injective (Subtype.ext (congrArg Prod.fst hk))
          have hidx := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd hk))); dsimp at hidx; subst hik; omega
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          have hik : k = i := fB0.injective (Subtype.ext (congrArg Prod.fst hk))
          have hidx := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd hk))); dsimp at hidx; subst hik; omega
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
        have hfst : (fB0 k).1 = (fB1 j).1 := congrArg Prod.fst hk
        exact Finset.disjoint_left.mp hB0_disj_B1 (hfst ▸ (fB0 k).2) (fB1 j).2
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hM1
      rcases Finset.mem_union.mp hE with h01 | hB1
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
          have hfst : (fB1 k).1 = (fB0 i).1 := congrArg Prod.fst hk
          exact Finset.disjoint_left.mp hB0_disj_B1 (fB0 i).2 (hfst ▸ (fB1 k).2)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          have hfst : (fB1 k).1 = (fB0 i).1 := congrArg Prod.fst hk
          exact Finset.disjoint_left.mp hB0_disj_B1 (fB0 i).2 (hfst ▸ (fB1 k).2)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
        have hjk : k = j := fB1.injective (Subtype.ext (congrArg Prod.fst hk))
        have hidx := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd hk))); dsimp at hidx; subst hjk; omega
  have hdisj_M1M2 : Disjoint M_top1 M_top2 := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    rcases Finset.mem_union.mp h2 with hM0 | hM1
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hM0
      have hik : k = i := fB0.injective (Subtype.ext (congrArg Prod.fst hk))
      have hidx := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd hk))); dsimp at hidx; subst hik; omega
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hM1
      have hfst : (fB1 k).1 = (fB0 i).1 := congrArg Prod.fst hk
      exact Finset.disjoint_left.mp hB0_disj_B1 (fB0 i).2 (hfst ▸ (fB1 k).2)
  -- Right degree ≤ 1 for E01 (0 on T_need, = 1 on T_cov), M_top1 (≤ 1 on T_all), M_top2 (≤ 1 on T_all)!
  have hE01_degR_le1 : ∀ y : Fin n, (E01.filter (fun e => e.2 = y)).card ≤ 1 := by
    intro y
    refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    have hE_idx : ∀ e ∈ E01.filter (fun e => e.2 = y),
        ∃ k : Fin C, (fT ⟨k.val, by omega⟩).1 = y ∧
          ((∃ i : Fin B₀.card, e = ((fB0 i).1, y) ∧ k.val = 2 * i.val) ∨
           (∃ i : Fin B₀.card, e = ((fB0 i).1, y) ∧ k.val = 2 * i.val + 1) ∨
           (∃ j : Fin B₁.card, e = ((fB1 j).1, y) ∧ k.val = 2 * B₀.card + j.val)) := by
      intro e he
      have hy : e.2 = y := (Finset.mem_filter.mp he).2
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with h01 | hB1
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
          exact ⟨⟨2 * i.val, by omega⟩, hy, Or.inl ⟨i, Prod.ext rfl hy, rfl⟩⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          exact ⟨⟨2 * i.val + 1, by omega⟩, hy, Or.inr (Or.inl ⟨i, Prod.ext rfl hy, rfl⟩)⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
        exact ⟨⟨2 * B₀.card + j.val, by omega⟩, hy, Or.inr (Or.inr ⟨j, Prod.ext rfl hy, rfl⟩)⟩
    obtain ⟨k₁, hk1y, hcase1⟩ := hE_idx e₁ h₁
    obtain ⟨k₂, hk2y, hcase2⟩ := hE_idx e₂ h₂
    have hk12 : k₁.val = k₂.val := by
      have := congrArg Fin.val (fT.injective (Subtype.ext (hk1y.trans hk2y.symm))); exact this
    rcases hcase1 with ⟨i₁, rfl, h1v⟩ | ⟨i₁, rfl, h1v⟩ | ⟨j₁, rfl, h1v⟩ <;>
    rcases hcase2 with ⟨i₂, rfl, h2v⟩ | ⟨i₂, rfl, h2v⟩ | ⟨j₂, rfl, h2v⟩
    · have : i₁ = i₂ := Fin.ext (by omega); rw [this]
    · omega
    · have := i₁.isLt; omega
    · omega
    · have : i₁ = i₂ := Fin.ext (by omega); rw [this]
    · have := i₁.isLt; omega
    · have := i₂.isLt; omega
    · have := i₂.isLt; omega
    · have : j₁ = j₂ := Fin.ext (by omega); rw [this]
  have hE01_cov_ge1 : ∀ y ∈ T_cov, 1 ≤ (E01.filter (fun e => e.2 = y)).card := by
    intro y hy
    rw [hTcov_def] at hy; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hk2 : k.val < 2 * B₀.card
    · by_cases hpar : k.val % 2 = 0
      · let i : Fin B₀.card := ⟨k.val / 2, by omega⟩
        have heq : (⟨2 * i.val, by omega⟩ : Fin T_all.card) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        refine Finset.card_pos.mpr ⟨((fB0 i).1, (fT ⟨k.val, by omega⟩).1), Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [heq]⟩)), rfl⟩⟩
      · let i : Fin B₀.card := ⟨k.val / 2, by omega⟩
        have heq : (⟨2 * i.val + 1, by omega⟩ : Fin T_all.card) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        refine Finset.card_pos.mpr ⟨((fB0 i).1, (fT ⟨k.val, by omega⟩).1), Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [heq]⟩)), rfl⟩⟩
    · let j : Fin B₁.card := ⟨k.val - 2 * B₀.card, by have := k.isLt; omega⟩
      have heq : (⟨2 * B₀.card + j.val, by omega⟩ : Fin T_all.card) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      refine Finset.card_pos.mpr ⟨((fB1 j).1, (fT ⟨k.val, by omega⟩).1), Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [heq]⟩), rfl⟩⟩
  have hE01_need_zero : ∀ y ∈ T_need, (E01.filter (fun e => e.2 = y)).card = 0 := by
    intro y hy
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    have hy' : e.2 = y := (Finset.mem_filter.mp he).2
    have hE_cov : e.2 ∈ T_cov := by
      rw [hTcov_def]
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with h01 | hB1
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
          exact Finset.mem_image.mpr ⟨⟨2 * i.val, by omega⟩, Finset.mem_univ _, rfl⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_image.mpr ⟨⟨2 * i.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
        exact Finset.mem_image.mpr ⟨⟨2 * B₀.card + j.val, by omega⟩, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp hTdisj (hy' ▸ hE_cov) hy
  have hM1_degR_le1 : ∀ y : Fin n, (M_top1.filter (fun e => e.2 = y)).card ≤ 1 := by
    intro y; refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
    have hidx := congrArg Fin.val (fT.injective (Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)))
    dsimp at hidx; have : i₁ = i₂ := Fin.ext (by omega); rw [this]
  have hM2_degR_le1 : ∀ y : Fin n, (M_top2.filter (fun e => e.2 = y)).card ≤ 1 := by
    intro y; refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    rcases Finset.mem_union.mp (Finset.mem_filter.mp h₁).1 with h10 | h11 <;>
    rcases Finset.mem_union.mp (Finset.mem_filter.mp h₂).1 with h20 | h21
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h10
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h20
      have hidx := congrArg Fin.val (fT.injective (Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)))
      dsimp at hidx; have : i₁ = i₂ := Fin.ext (by omega); rw [this]
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h10
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h21
      have hidx := congrArg Fin.val (fT.injective (Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)))
      dsimp at hidx; have := i₁.isLt; omega
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h11
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h20
      have hidx := congrArg Fin.val (fT.injective (Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)))
      dsimp at hidx; have := i₂.isLt; omega
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h11
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h21
      have hidx := congrArg Fin.val (fT.injective (Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)))
      dsimp at hidx; have : j₁ = j₂ := Fin.ext (by omega); rw [this]
  have hM1_degL_le1 : ∀ x : Fin n, (M_top1.filter (fun e => e.1 = x)).card ≤ 1 := by
    intro x; refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
    have : i₁ = i₂ := fB0.injective (Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
    rw [this]
  have hM2_degL_le1 : ∀ x : Fin n, (M_top2.filter (fun e => e.1 = x)).card ≤ 1 := by
    intro x; refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    rcases Finset.mem_union.mp (Finset.mem_filter.mp h₁).1 with h10 | h11 <;>
    rcases Finset.mem_union.mp (Finset.mem_filter.mp h₂).1 with h20 | h21
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h10
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h20
      have : i₁ = i₂ := fB0.injective (Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
      rw [this]
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h10
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h21
      have h12 : (fB0 i₁).1 = (fB1 j₂).1 := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      exact (Finset.disjoint_left.mp hB0_disj_B1 (fB0 i₁).2 (h12 ▸ (fB1 j₂).2)).elim
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h11
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h20
      have h12 : (fB1 j₁).1 = (fB0 i₂).1 := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      exact (Finset.disjoint_left.mp hB0_disj_B1 (h12 ▸ (fB0 i₂).2) (fB1 j₁).2).elim
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h11
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h21
      have : j₁ = j₂ := fB1.injective (Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
      rw [this]
  have hForb_B01 : ∀ e ∈ E01 ∪ M_top1 ∪ M_top2, dx e.1 ≤ 1 := by
    intro e he
    rcases Finset.mem_union.mp he with hEM | hM2
    · rcases Finset.mem_union.mp hEM with hE | hM1
      · rcases Finset.mem_union.mp hE with h01 | hB1
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0; have := (Finset.mem_filter.mp (fB0 i).2).2; dsimp; omega
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; have := (Finset.mem_filter.mp (fB0 i).2).2; dsimp; omega
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1; have := (Finset.mem_filter.mp (fB1 j).2).2; dsimp; omega
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM1; have := (Finset.mem_filter.mp (fB0 i).2).2; dsimp; omega
    · rcases Finset.mem_union.mp hM2 with hM0 | hM1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM0; have := (Finset.mem_filter.mp (fB0 i).2).2; dsimp; omega
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hM1; have := (Finset.mem_filter.mp (fB1 j).2).2; dsimp; omega
  have hForb_Tall : ∀ e ∈ E01 ∪ M_top1 ∪ M_top2, e.2 ∈ T_cov ∪ T_need := by
    intro e he; rw [hTunion]
    rcases Finset.mem_union.mp he with hEM | hM2
    · rcases Finset.mem_union.mp hEM with hE | hM1
      · rcases Finset.mem_union.mp hE with h01 | hB1
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0; exact (fT _).2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact (fT _).2
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1; exact (fT _).2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM1; exact (fT _).2
    · rcases Finset.mem_union.mp hM2 with hM0 | hM1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM0; exact (fT _).2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hM1; exact (fT _).2
  -- Exact left-degrees of E01, M_top1, M_top2 on B₀ and B₁
  have hE01_degL_B0 : ∀ x ∈ B₀, (E01.filter (fun e => e.1 = x)).card = 2 := by
    intro x hx
    let i0 := fB0.symm ⟨x, hx⟩
    have hfx : (fB0 i0).1 = x := congrArg Subtype.val (fB0.apply_symm_apply ⟨x, hx⟩)
    have hne : ((x, (fT ⟨2 * i0.val, by omega⟩).1) : Fin n × Fin n) ≠ (x, (fT ⟨2 * i0.val + 1, by omega⟩).1) := fun h => by
      have := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd h))); dsimp at this; omega
    have heq : E01.filter (fun e => e.1 = x) =
        {(x, (fT ⟨2 * i0.val, by omega⟩).1), (x, (fT ⟨2 * i0.val + 1, by omega⟩).1)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hE, hx1⟩
        rcases Finset.mem_union.mp hE with h01 | hB1
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
            have hii0 : i = i0 := (fB0.symm_apply_eq.mpr (Subtype.ext hx1.symm)).symm
            left; rw [hii0, hfx]
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
            have hii0 : i = i0 := (fB0.symm_apply_eq.mpr (Subtype.ext hx1.symm)).symm
            right; rw [hii0, hfx]
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
          have h1' : (fB1 j).1 = x := hx1
          exact (Finset.disjoint_left.mp hB0_disj_B1 (h1' ▸ hx) (fB1 j).2).elim
      · rintro (rfl | rfl)
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩)), rfl⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩)), rfl⟩
    rw [heq, Finset.card_pair hne]
  have hE01_degL_B1 : ∀ x ∈ B₁, (E01.filter (fun e => e.1 = x)).card = 1 := by
    intro x hx
    let j0 := fB1.symm ⟨x, hx⟩
    have hfx : (fB1 j0).1 = x := congrArg Subtype.val (fB1.apply_symm_apply ⟨x, hx⟩)
    have heq : E01.filter (fun e => e.1 = x) = {(x, (fT ⟨2 * B₀.card + j0.val, by omega⟩).1)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hE, hx1⟩
        rcases Finset.mem_union.mp hE with h01 | hB1
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
            have h1' : (fB0 i).1 = x := hx1
            exact (Finset.disjoint_left.mp hB0_disj_B1 (fB0 i).2 (h1' ▸ hx)).elim
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
            have h1' : (fB0 i).1 = x := hx1
            exact (Finset.disjoint_left.mp hB0_disj_B1 (fB0 i).2 (h1' ▸ hx)).elim
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
          have hjj0 : j = j0 := (fB1.symm_apply_eq.mpr (Subtype.ext hx1.symm)).symm
          rw [hjj0, hfx]
      · rintro rfl
        exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, by rw [hfx]⟩), rfl⟩
    rw [heq, Finset.card_singleton]
  have hM1_degL_B0 : ∀ x ∈ B₀, (M_top1.filter (fun e => e.1 = x)).card = 1 := by
    intro x hx
    let i0 := fB0.symm ⟨x, hx⟩
    have hfx : (fB0 i0).1 = x := congrArg Subtype.val (fB0.apply_symm_apply ⟨x, hx⟩)
    have hpos : 1 ≤ (M_top1.filter (fun e => e.1 = x)).card :=
      Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩, rfl⟩⟩
    have hle := hM1_degL_le1 x; omega
  have hM1_degL_B1 : ∀ x ∈ B₁, (M_top1.filter (fun e => e.1 = x)).card = 0 := by
    intro x hx; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
    have h1' : (fB0 i).1 = x := (Finset.mem_filter.mp he).2
    exact Finset.disjoint_left.mp hB0_disj_B1 (fB0 i).2 (h1' ▸ hx)
  have hM2_degL_B01 : ∀ x ∈ B₀ ∪ B₁, (M_top2.filter (fun e => e.1 = x)).card = 1 := by
    intro x hx
    have hpos : 1 ≤ (M_top2.filter (fun e => e.1 = x)).card := by
      rcases Finset.mem_union.mp hx with h0 | h1
      · let i0 := fB0.symm ⟨x, h0⟩
        have hfx : (fB0 i0).1 = x := congrArg Subtype.val (fB0.apply_symm_apply ⟨x, h0⟩)
        exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩), rfl⟩⟩
      · let j0 := fB1.symm ⟨x, h1⟩
        have hfx : (fB1 j0).1 = x := congrArg Subtype.val (fB1.apply_symm_apply ⟨x, h1⟩)
        exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, by rw [hfx]⟩), rfl⟩⟩
    have hle := hM2_degL_le1 x; omega
  have hM1_M2_disjR : ∀ y : Fin n,
      (M_top1.filter (fun e => e.2 = y)).card + (M_top2.filter (fun e => e.2 = y)).card ≤ 1 := by
    intro y
    have h1 := hM1_degR_le1 y
    have h2 := hM2_degR_le1 y
    by_contra hgt
    have hpos1 : 0 < (M_top1.filter (fun e => e.2 = y)).card := by omega
    have hpos2 : 0 < (M_top2.filter (fun e => e.2 = y)).card := by omega
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hpos1
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp hpos2
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he₁).1
    have hy1 : (fT ⟨2 * i₁.val + 2, by omega⟩).1 = y := (Finset.mem_filter.mp he₁).2
    rcases Finset.mem_union.mp (Finset.mem_filter.mp he₂).1 with h20 | h21
    · obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h20
      have hy2 : (fT ⟨2 * i₂.val + 3, by omega⟩).1 = y := (Finset.mem_filter.mp he₂).2
      have hidx := congrArg Fin.val (fT.injective (Subtype.ext (hy1.trans hy2.symm)))
      dsimp at hidx; omega
    · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h21
      have hy2 : (fT ⟨2 * B₀.card + j₂.val + 2, by omega⟩).1 = y := (Finset.mem_filter.mp he₂).2
      have hidx := congrArg Fin.val (fT.injective (Subtype.ext (hy1.trans hy2.symm)))
      dsimp at hidx; have := i₁.isLt; omega
  have hForb_inter_B0 : ∀ x₁ ∈ b, dx x₁ = 0 → ∀ x₂ ∈ b, dx x₂ = 0 → x₁ ≠ x₂ →
      (((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₁)).image Prod.snd ∩
       ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₂)).image Prod.snd).card ≤ 2 := by
    intro x₁ hx1 hdx1 x₂ hx2 hdx2 hne12
    have hmem_idx : ∀ (i : Fin B₀.card) (y : Fin n),
        y ∈ ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = (fB0 i).1)).image Prod.snd →
        ∃ k : Fin T_all.card, (fT k).1 = y ∧ 2 * i.val ≤ k.val ∧ k.val ≤ 2 * i.val + 3 := by
      intro i y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      have hx : e.1 = (fB0 i).1 := (Finset.mem_filter.mp he).2
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with hEM | hM2
      · rcases Finset.mem_union.mp hEM with hE | hM1
        · rcases Finset.mem_union.mp hE with h01 | hB1
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp h0
              have hi' : i' = i := fB0.injective (Subtype.ext hx)
              subst i'; exact ⟨⟨2 * i.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
            · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp h1
              have hi' : i' = i := fB0.injective (Subtype.ext hx)
              subst i'; exact ⟨⟨2 * i.val + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
          · obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hB1
            dsimp at hx
            exact (Finset.disjoint_left.mp hB0_disj_B1 (hx ▸ (fB0 i).2) (fB1 j').2).elim
        · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hM1
          have hi' : i' = i := fB0.injective (Subtype.ext hx)
          subst i'; exact ⟨⟨2 * i.val + 2, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
      · rcases Finset.mem_union.mp hM2 with hM20 | hM21
        · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hM20
          have hi' : i' = i := fB0.injective (Subtype.ext hx)
          subst i'; exact ⟨⟨2 * i.val + 3, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
        · obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hM21
          dsimp at hx
          exact (Finset.disjoint_left.mp hB0_disj_B1 (hx ▸ (fB0 i).2) (fB1 j').2).elim
    let i₁ : Fin B₀.card := fB0.symm ⟨x₁, Finset.mem_filter.mpr ⟨hx1, hdx1⟩⟩
    let i₂ : Fin B₀.card := fB0.symm ⟨x₂, Finset.mem_filter.mpr ⟨hx2, hdx2⟩⟩
    have hfx1 : (fB0 i₁).1 = x₁ := congrArg Subtype.val (fB0.apply_symm_apply ⟨x₁, Finset.mem_filter.mpr ⟨hx1, hdx1⟩⟩)
    have hfx2 : (fB0 i₂).1 = x₂ := congrArg Subtype.val (fB0.apply_symm_apply ⟨x₂, Finset.mem_filter.mpr ⟨hx2, hdx2⟩⟩)
    have hne_i : i₁.val ≠ i₂.val := fun h => hne12 (hfx1 ▸ hfx2 ▸ congrArg (fun k => (fB0 k).1) (Fin.ext h))
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · have hsub : ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₁)).image Prod.snd ∩
          ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₂)).image Prod.snd ⊆
          {(fT ⟨2 * i₂.val, by omega⟩).1, (fT ⟨2 * i₂.val + 1, by omega⟩).1} := by
        intro y hy
        obtain ⟨k₁, hk1y, hk1lo, hk1hi⟩ := hmem_idx i₁ y (hfx1.symm ▸ (Finset.mem_inter.mp hy).1)
        obtain ⟨k₂, hk2y, hk2lo, hk2hi⟩ := hmem_idx i₂ y (hfx2.symm ▸ (Finset.mem_inter.mp hy).2)
        have hkeq : k₁.val = k₂.val := congrArg Fin.val (fT.injective (Subtype.ext (hk1y.trans hk2y.symm)))
        have hcases : k₂.val = 2 * i₂.val ∨ k₂.val = 2 * i₂.val + 1 := by omega
        rcases hcases with h0 | h1
        · have hk2_eq : k₂ = ⟨2 * i₂.val, by omega⟩ := Fin.ext h0
          rw [← hk2y, hk2_eq]; exact Finset.mem_insert_self _ _
        · have hk2_eq : k₂ = ⟨2 * i₂.val + 1, by omega⟩ := Fin.ext h1
          rw [← hk2y, hk2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₁)).image Prod.snd ∩
          ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x₂)).image Prod.snd ⊆
          {(fT ⟨2 * i₁.val, by omega⟩).1, (fT ⟨2 * i₁.val + 1, by omega⟩).1} := by
        intro y hy
        obtain ⟨k₁, hk1y, hk1lo, hk1hi⟩ := hmem_idx i₁ y (hfx1.symm ▸ (Finset.mem_inter.mp hy).1)
        obtain ⟨k₂, hk2y, hk2lo, hk2hi⟩ := hmem_idx i₂ y (hfx2.symm ▸ (Finset.mem_inter.mp hy).2)
        have hkeq : k₁.val = k₂.val := congrArg Fin.val (fT.injective (Subtype.ext (hk1y.trans hk2y.symm)))
        have hcases : k₁.val = 2 * i₁.val ∨ k₁.val = 2 * i₁.val + 1 := by omega
        rcases hcases with h0 | h1
        · have hk1_eq : k₁ = ⟨2 * i₁.val, by omega⟩ := Fin.ext h0
          rw [← hk1y, hk1_eq]; exact Finset.mem_insert_self _ _
        · have hk1_eq : k₁ = ⟨2 * i₁.val + 1, by omega⟩ := Fin.ext h1
          rw [← hk1y, hk1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hφ01_rng : ∀ e ∈ E01, dx e.1 ≤ φ01 e ∧ φ01 e < 2 := by
    intro e hE; dsimp only [φ01]
    by_cases h0 : e ∈ E01_0
    · rw [if_pos h0]; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
      have := (Finset.mem_filter.mp (fB0 i).2).2; change dx (fB0 i).1 ≤ 0 ∧ 0 < 2; omega
    · rw [if_neg h0]
      have := hForb_B01 e (Finset.mem_union_left _ (Finset.mem_union_left _ hE))
      change dx e.1 ≤ 1 ∧ 1 < 2; omega
  have hφ01_inj : ∀ e₁ ∈ E01, ∀ e₂ ∈ E01, e₁ ≠ e₂ → e₁.1 = e₂.1 → φ01 e₁ ≠ φ01 e₂ := by
    intro e₁ h₁ e₂ h₂ hne h1eq heq
    dsimp only [φ01] at heq
    by_cases h10 : e₁ ∈ E01_0 <;> by_cases h20 : e₂ ∈ E01_0
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h10
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h20
      exact hne (by have : i₁ = i₂ := fB0.injective (Subtype.ext h1eq); rw [this])
    · rw [if_pos h10, if_neg h20] at heq; omega
    · rw [if_neg h10, if_pos h20] at heq; omega
    · have h1' : e₁ ∈ E01_1 ∨ e₁ ∈ E01_B1 := by
        rcases Finset.mem_union.mp h₁ with h01 | hB1
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact (h10 h0).elim
          · exact Or.inl h1
        · exact Or.inr hB1
      have h2' : e₂ ∈ E01_1 ∨ e₂ ∈ E01_B1 := by
        rcases Finset.mem_union.mp h₂ with h01 | hB1
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact (h20 h0).elim
          · exact Or.inl h1
        · exact Or.inr hB1
      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2'
        exact hne (by have : i₁ = i₂ := fB0.injective (Subtype.ext h1eq); rw [this])
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h2'
        have h1' : (fB0 i₁).1 = (fB1 j₂).1 := h1eq
        exact Finset.disjoint_left.mp hB0_disj_B1 (fB0 i₁).2 (h1' ▸ (fB1 j₂).2)
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2'
        have h1' : (fB1 j₁).1 = (fB0 i₂).1 := h1eq
        exact Finset.disjoint_left.mp hB0_disj_B1 (h1' ▸ (fB0 i₂).2) (fB1 j₁).2
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h2'
        exact hne (by have : j₁ = j₂ := fB1.injective (Subtype.ext h1eq); rw [this])
  have hM1_B0 : ∀ e ∈ M_top1, dx e.1 = 0 := by
    intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (fB0 i).2).2
  refine ⟨E01, M_top1, M_top2, φ01, hE01_sub, hM1_sub, hM2_sub, hdisj_EM1, hdisj_EM2, hdisj_M1M2,
    hE01_degR_le1, hE01_cov_ge1, hE01_need_zero, hM1_degR_le1, hM2_degR_le1, hM1_degL_le1, hM2_degL_le1,
    hForb_B01, hForb_Tall,
    fun x hxb h0 => hE01_degL_B0 x (Finset.mem_filter.mpr ⟨hxb, h0⟩),
    fun x hxb h1 => hE01_degL_B1 x (Finset.mem_filter.mpr ⟨hxb, h1⟩),
    fun x hxb h0 => hM1_degL_B0 x (Finset.mem_filter.mpr ⟨hxb, h0⟩),
    fun x hxb h1 => hM1_degL_B1 x (Finset.mem_filter.mpr ⟨hxb, h1⟩),
    fun x hxb hle1 => hM2_degL_B01 x (by
      by_cases h0 : dx x = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxb, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxb, by change dx x ≤ 1 at hle1; omega⟩)),
    hM1_M2_disjR, hForb_inter_B0, hφ01_rng, hφ01_inj, hM1_B0⟩

/- ## Section 4: Complete Theorem 2 Closure (`color_of_slack_F0_of_I0`) -/

/-- Complete Theorem 2 Closure (`color_of_slack_F0_of_I0`):
Closes EVERY `D_b ≤ 2` large-block complete linear space (`7 ≤ u ≤ |b|`) for which an admissible
matching `I₀ ⊆ LU_disj` gives `T_tri.card ≤ 2`, `deg_{LU \ I₀}(y) ≤ u - 2` for `dy y ≤ 1`,
2-blocks at `T_full`, and `3 ≤ t ≤ min ((n - 1) - (3 * u) / 2) ((b.card - u) + |U_high|)`
where `t = |T_full ∪ T_tri| - (2 * |B₀| + |B₁|)` and `U_high = {y ∈ U \ T_all : 3 ≤ dy y + bonus y}`. -/
theorem color_of_slack_F0_of_I0 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu7 : 7 ≤ (Finset.univ \ b).card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_disj_b : ∀ e ∈ I₀, Disjoint e b)
    (hUle1_deg : ∀ y ∈ Finset.univ \ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1 →
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => y ∈ a)).card ≤ (Finset.univ \ b).card - 2)
    (hTtri_le2 : ((Finset.univ \ b).filter (fun y =>
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2 ∧
      ¬ ∃ e ∈ I₀, y ∈ e)).card ≤ 2)
    (hTf_card2 : ∀ p ∈ Finset.univ \ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => p ∈ a ∧ (a ∩ b).Nonempty)).card = 0 →
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => p ∈ a)).card = (Finset.univ \ b).card - 2 →
      (∃ e ∈ I₀, p ∈ e) →
      ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), p ∈ a → a.card = 2)
    (ht_ge2 :
      2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card + 2 ≤
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2)).card)
    (ht_slack :
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2)).card -
      (2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
       (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card) ≤
      (n - 1) - (3 * (Finset.univ \ b).card) / 2)
    (ht_cap :
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2)).card -
      (2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
       (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card) ≤
      (b.card - (Finset.univ \ b).card) +
      ((Finset.univ \ b).filter (fun y =>
        3 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card +
            (((Finset.univ \ b).card - 1) -
              ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
                (fun a => y ∈ a)).card))).card)
    (hchang_sharp : ∀ (db q : ℕ),
      (∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun e => x ∈ e)).card ≤ db + 1) →
      2 ≤ (Finset.univ \ b).card →
      3 * (((Finset.univ \ b).card - 3) / 2) + min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q →
      3 * (Finset.univ \ b).card - 6 + 2 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q →
      6 * (Finset.univ \ b).card - 9 + 5 * min db (((Finset.univ \ b).card - 2) / 2) < 4 * q →
      (9 * (Finset.univ \ b).card - 16 + 4 * min db (((Finset.univ \ b).card - 2) / 2) < 5 * q ∨
        3 * (Finset.univ \ b).card - 5 + 3 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q) →
      ∃ c : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) → Fin q,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hF0_peel :
      ∀ (cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1)),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) →
      ∀ (bonus : Fin n → ℕ),
        (∀ y ∈ Finset.univ \ b,
          ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
            (fun a => y ∈ a)).card + bonus y ≤ (Finset.univ \ b).card - 1) →
        (∀ y ∈ Finset.univ \ b,
          1 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
            (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y) →
      ∀ (E01 M_top1 M_top2 F₀ : Finset (Fin n × Fin n)) (φ01 : Fin n × Fin n → ℕ),
        E01 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) →
        M_top1 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) →
        M_top2 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) →
        F₀ ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) →
        Disjoint E01 M_top1 →
        Disjoint E01 M_top2 →
        Disjoint E01 F₀ →
        Disjoint M_top1 M_top2 →
        Disjoint M_top1 F₀ →
        Disjoint M_top2 F₀ →
        (∀ e ∈ E01,
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card ≤ φ01 e ∧
          φ01 e < 2) →
        (∀ e₁ ∈ E01, ∀ e₂ ∈ E01, e₁ ≠ e₂ → e₁.1 = e₂.1 → φ01 e₁ ≠ φ01 e₂) →
        (∀ e ∈ M_top1,
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0) →
        (∀ x : Fin n, (M_top1.filter (fun e => e.1 = x)).card ≤ 1) →
        (∀ x : Fin n, (M_top2.filter (fun e => e.1 = x)).card ≤ 1) →
        (∀ x : Fin n, (F₀.filter (fun e => e.1 = x)).card ≤ 1) →
        (∀ x : Fin n,
          ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
            (E01 ∪ M_top1 ∪ M_top2 ∪ F₀)).filter (fun e => e.1 = x)).card ≤ (Finset.univ \ b).card - 5) →
        (∀ y ∈ Finset.univ \ b,
          (1 ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                  (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
            2 ≤ (F₀.filter (fun e => e.2 = y)).card ∧
            (∃ e ∈ F₀, e.2 = y ∧
              1 ≤
                ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                    (fun A => e.1 ∈ A.1)).image cU) ∩
                 (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                    (fun A => e.2 ∈ A.1)).image cU)).card) ∧
            (M_top1.filter (fun e => e.2 = y)).card + (M_top2.filter (fun e => e.2 = y)).card ≤ bonus y + 2 ∧
            (M_top1.filter (fun e => e.2 = y)).card ≤ bonus y + 1) ∨
          (2 ≤ (E01.filter (fun e => e.2 = y)).card +
                (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                  (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
            1 ≤ (F₀.filter (fun e => e.2 = y)).card ∧
            (M_top1.filter (fun e => e.2 = y)).card + (M_top2.filter (fun e => e.2 = y)).card ≤ bonus y + 2 ∧
            (M_top1.filter (fun e => e.2 = y)).card ≤ bonus y) ∨
          (3 ≤ (E01.filter (fun e => e.2 = y)).card +
                (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                  (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
            (M_top1.filter (fun e => e.2 = y)).card = 0 ∧
            (M_top2.filter (fun e => e.2 = y)).card = 0)) →
        ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU' := LU \ I₀
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let bonus : Fin n → ℕ := fun y => (u - 1) - (LU'.filter (fun a => y ∈ a)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  let B₂ := b.filter (fun x => dx x = 2)
  let T_all := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2)
  let T_full := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ∃ e ∈ I₀, y ∈ e)
  let T_tri := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ¬ ∃ e ∈ I₀, y ∈ e)
  let U_high := U.filter (fun y => 3 ≤ dy y + bonus y)
  have hu7' : 7 ≤ u := hu7
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  have hbonus : ∀ y ∈ U, (LU'.filter (fun a => y ∈ a)).card + bonus y ≤ u - 1 := fun y hyU => by
    have hle : (LU'.filter (fun a => y ∈ a)).card ≤ (LU.filter (fun a => y ∈ a)).card :=
      Finset.card_le_card fun a ha =>
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
    have hdeg := deg_LU_at_y_le L b hlin hyU
    change (LU.filter (fun a => y ∈ a)).card ≤ u - 1 at hdeg
    dsimp only [bonus]; omega
  have hdy_bonus1 : ∀ y ∈ U, 1 ≤ dy y + bonus y := fun y hyU => by
    by_cases hdy1 : dy y ≤ 1
    · have := hUle1_deg y hyU hdy1
      change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at this
      dsimp only [bonus]; omega
    · omega
  have hTall_eq_union : T_all = T_full ∪ T_tri := by
    ext y; simp only [T_all, T_full, T_tri, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; by_cases hI : ∃ e ∈ I₀, y ∈ e
      · exact Or.inl ⟨h1, h2, h3, hI⟩
      · exact Or.inr ⟨h1, h2, h3, hI⟩
    · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
  have hTall_disj_Uhigh : Disjoint T_all U_high := Finset.disjoint_left.mpr fun y hT hH => by
    have hT' := Finset.mem_filter.mp hT
    have hH' := Finset.mem_filter.mp hH
    have : bonus y = 1 := by dsimp only [bonus]; omega
    omega
  have hTall_Uhigh_le : T_all.card + U_high.card ≤ u := by
    rw [← Finset.card_union_of_disjoint hTall_disj_Uhigh]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  -- Exact partition of b into B₀ ⊔ B₁ ⊔ B₂!
  have hb_part : B₀.card + B₁.card + B₂.card = b.card := by
    have hd01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h0 | h1'
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1').2; omega
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
    congr 1; ext x
    simp only [B₀, B₁, B₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxb
      have h2 := hdb x hxb; change dx x ≤ 2 at h2
      by_cases h0 : dx x = 0
      · exact Or.inl (Or.inl ⟨hxb, h0⟩)
      · by_cases h1 : dx x = 1
        · exact Or.inl (Or.inr ⟨hxb, h1⟩)
        · exact Or.inr ⟨hxb, by omega⟩
  set C := 2 * B₀.card + B₁.card with hC_def
  set t := T_all.card - C with ht_def
  have ht_ge2' : 2 ≤ t := by
    have h1 : C + 2 ≤ T_all.card := ht_ge2; omega
  have ht_slack' : t ≤ (n - 1) - (3 * u) / 2 := ht_slack
  have ht_cap' : t ≤ (b.card - u) + U_high.card := ht_cap
  have h2t_le_B2 : 2 * t + B₀.card ≤ B₂.card := by omega
  have ht_le_B2 : t ≤ B₂.card := by omega
  -- Step 1: Color LU (hence LU') in q = (3 * u) / 2 colors via hchang_sharp!
  set q := (3 * u) / 2 with hq_def
  have hmin1 : min 1 ((u - 3) / 3) ≤ 1 := min_le_left _ _
  have hmin2 : min 1 ((u - 2) / 2) = 1 := min_eq_left (by omega)
  obtain ⟨cLU, hcLU_prop⟩ := hchang_sharp 1 q hdb (by omega)
    (by change 3 * ((u - 3) / 2) + min 1 ((u - 3) / 3) + 1 ≤ q; omega)
    (by change 3 * u - 6 + 2 * min 1 ((u - 2) / 2) < 2 * q; rw [hmin2]; omega)
    (by change 6 * u - 9 + 5 * min 1 ((u - 2) / 2) < 4 * q; rw [hmin2]; omega)
    (Or.inr (by change 3 * u - 5 + 3 * min 1 ((u - 2) / 2) < 2 * q; rw [hmin2]; omega))
  -- Step 2: Enumerate B₀, B₁, B₂, and T_all (splitting T_all = T_cov ⊔ T_need!)
  have hB2_equiv : Nonempty (Fin B₂.card ≃ B₂) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  have hTall_equiv : Nonempty (Fin T_all.card ≃ T_all) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let fB2 : Fin B₂.card ≃ B₂ := Classical.choice hB2_equiv
  let fT : Fin T_all.card ≃ T_all := Classical.choice hTall_equiv
  let T_cov : Finset (Fin n) := (Finset.univ : Finset (Fin C)).image (fun i => (fT ⟨i.val, by omega⟩).1)
  let T_need : Finset (Fin n) := (Finset.univ : Finset (Fin t)).image (fun i => (fT ⟨C + i.val, by omega⟩).1)
  have hTcov_card : T_cov.card = C := by
    rw [Finset.card_image_of_injective _ (fun i j h => by
      have := congrArg Fin.val (fT.injective (Subtype.ext h)); dsimp at this; exact Fin.ext this)]
    simp
  have hTneed_card : T_need.card = t := by
    rw [Finset.card_image_of_injective _ (fun i j h => by
      have := congrArg Fin.val (fT.injective (Subtype.ext h)); dsimp at this; exact Fin.ext (by omega))]
    simp
  have hTdisj : Disjoint T_cov T_need := Finset.disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    have := congrArg Fin.val (fT.injective (Subtype.ext (hi.trans hj.symm))); dsimp at this; omega
  have hTunion : T_cov ∪ T_need = T_all := by
    ext y; constructor
    · intro hy; rcases Finset.mem_union.mp hy with h1 | h2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact (fT _).2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact (fT _).2
    · intro hyT
      let k := fT.symm ⟨y, hyT⟩
      have hfk : (fT k).1 = y := congrArg Subtype.val (fT.apply_symm_apply ⟨y, hyT⟩)
      by_cases hkC : k.val < C
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨k.val, hkC⟩, Finset.mem_univ _, hfk⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨k.val - C, by have := k.isLt; omega⟩, Finset.mem_univ _, ?_⟩)
        have heq : (⟨C + (k.val - C), by have := k.isLt; omega⟩ : Fin T_all.card) = k := Fin.ext (by dsimp; omega)
        rw [heq]; exact hfk
  -- Step 3: Pick t distinct vertices b_ov ⊆ B₂ paired with T_need, pick small a_i for each x_i,
  -- and apply Hall (Section 2) to get pairwise-distinct e_i ∈ LU' disjoint from a_i!
  let xOv : Fin t → Fin n := fun i => (fB2 ⟨i.val, by omega⟩).1
  let vOv : Fin t → Fin n := fun i => (fT ⟨C + i.val, by omega⟩).1
  have hxOv_inj : Function.Injective xOv := fun i j h => by
    have := congrArg Fin.val (fB2.injective (Subtype.ext h)); dsimp at this; exact Fin.ext this
  have hvOv_inj : Function.Injective vOv := fun i j h => by
    have := congrArg Fin.val (fT.injective (Subtype.ext h)); dsimp at this; exact Fin.ext (by omega)
  have hxOv_B2 : ∀ i : Fin t, xOv i ∈ b ∧ dx (xOv i) = 2 := fun i => Finset.mem_filter.mp (fB2 ⟨i.val, by omega⟩).2
  have hvOv_need : ∀ i : Fin t, vOv i ∈ T_need := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hvOv_Tall : ∀ i : Fin t, vOv i ∈ T_all := fun i => (fT ⟨C + i.val, by omega⟩).2
  let b_ov : Finset (Fin n) := (Finset.univ : Finset (Fin t)).image xOv
  have hbov_card : b_ov.card = t := by rw [Finset.card_image_of_injective _ hxOv_inj]; simp
  have hbov_sub_b : b_ov ⊆ b := Finset.image_subset_iff.mpr fun i _ => (hxOv_B2 i).1
  -- For each i : Fin t, choose small LU_b-line aOv i containing xOv i with (aOv i ∩ U).card ≤ u / 2!
  have haOv_ex : ∀ i : Fin t, ∃ a ∈ LU, xOv i ∈ a ∧ (a ∩ U).card ≤ u / 2 := fun i =>
    exists_small_LUb_of_B2 L b hlin (hxOv_B2 i).1 (hxOv_B2 i).2
  let aOv : Fin t → Finset (Fin n) := fun i => Classical.choose (haOv_ex i)
  have haOv_LU : ∀ i : Fin t, aOv i ∈ LU := fun i => (Classical.choose_spec (haOv_ex i)).1
  have haOv_x : ∀ i : Fin t, xOv i ∈ aOv i := fun i => (Classical.choose_spec (haOv_ex i)).2.1
  have haOv_small : ∀ i : Fin t, (aOv i ∩ U).card ≤ u / 2 := fun i => (Classical.choose_spec (haOv_ex i)).2.2
  have haOv_LU' : ∀ i : Fin t, aOv i ∈ LU' := fun i =>
    Finset.mem_sdiff.mpr ⟨haOv_LU i, fun hI => Finset.disjoint_left.mp (hI₀_disj_b (aOv i) hI) (haOv_x i) (hxOv_B2 i).1⟩
  have haOv_inj : Function.Injective aOv := by
    intro i j heq
    by_contra hne
    have hxi : xOv i ∈ aOv i := haOv_x i
    have hxj : xOv j ∈ aOv i := heq ▸ haOv_x j
    have hsub : ({xOv i, xOv j} : Finset (Fin n)) ⊆ aOv i ∩ b := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxi, (hxOv_B2 i).1⟩
      · exact Finset.mem_inter.mpr ⟨hxj, (hxOv_B2 j).1⟩
    have h2 := (Finset.card_pair (fun h => hne (hxOv_inj h))).symm ▸ Finset.card_le_card hsub
    have haL : aOv i ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (haOv_LU i)).1).2
    have hab : aOv i ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (haOv_LU i)).1).1
    have := hlin (aOv i) haL b hb hab; omega
  -- Define a_of : Fin n → Finset (Fin n) sending vOv i ↦ aOv i
  have hv_ex_idx : ∀ v ∈ T_need, ∃ i : Fin t, vOv i = v := fun v hv => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv; exact ⟨i, hi⟩
  let a_of : Fin n → Finset (Fin n) := fun v =>
    if h : v ∈ T_need then aOv (Classical.choose (hv_ex_idx v h)) else ∅
  have ha_of_eq : ∀ i : Fin t, a_of (vOv i) = aOv i := fun i => by
    dsimp only [a_of]; rw [dif_pos (hvOv_need i)]
    have hspec := Classical.choose_spec (hv_ex_idx (vOv i) (hvOv_need i))
    rw [hvOv_inj hspec]
  obtain ⟨e_of, he_inj, he_spec⟩ := exists_distinct_disj_lines_T L b hlin hu7 I₀ T_need T_full T_tri
    (by rw [← hTall_eq_union, ← hTunion]; exact Finset.subset_union_right)
    (fun v hv => (Finset.mem_filter.mp (hTunion ▸ Finset.mem_union_right _ hv)).2.1)
    (fun v hv => (Finset.mem_filter.mp (hTunion ▸ Finset.mem_union_right _ hv)).2.2)
    hTtri_le2
    (fun p hp => hTf_card2 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1
      (Finset.mem_filter.mp hp).2.2.1 (Finset.mem_filter.mp hp).2.2.2)
    a_of
    (fun v hv => by
      obtain ⟨i, rfl⟩ := hv_ex_idx v hv
      rw [ha_of_eq i]; exact haOv_small i)
    (fun v hv hv_in => by
      obtain ⟨i, rfl⟩ := hv_ex_idx v hv
      rw [ha_of_eq i] at hv_in
      have hpos : 0 < dy (vOv i) := Finset.card_pos.mpr ⟨aOv i,
        Finset.mem_filter.mpr ⟨haOv_LU i, hv_in, ⟨xOv i, Finset.mem_inter.mpr ⟨haOv_x i, (hxOv_B2 i).1⟩⟩⟩⟩
      have h0 : dy (vOv i) = 0 := (Finset.mem_filter.mp (hvOv_Tall i)).2.1
      omega)
  let eOv : Fin t → Finset (Fin n) := fun i => e_of ⟨vOv i, hvOv_need i⟩
  have heOv_inj : Function.Injective eOv := fun i j h =>
    hvOv_inj (by have := congrArg Subtype.val (he_inj h); exact this)
  have heOv_LU' : ∀ i : Fin t, eOv i ∈ LU' := fun i => (he_spec ⟨vOv i, hvOv_need i⟩).1
  have heOv_v : ∀ i : Fin t, vOv i ∈ eOv i := fun i => (he_spec ⟨vOv i, hvOv_need i⟩).2.1
  have heOv_disj_a : ∀ i : Fin t, Disjoint (eOv i) (aOv i) := fun i => by
    have h := (he_spec ⟨vOv i, hvOv_need i⟩).2.2
    rwa [ha_of_eq i] at h
  have heOv_disj_b : ∀ i : Fin t, Disjoint (eOv i) b := fun i => by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hLU : eOv i ∈ LU := (Finset.mem_sdiff.mp (heOv_LU' i)).1
    have hpos : 0 < dy (vOv i) := Finset.card_pos.mpr
      ⟨eOv i, Finset.mem_filter.mpr ⟨hLU, heOv_v i, Finset.nonempty_iff_ne_empty.mpr hne⟩⟩
    have h0 : dy (vOv i) = 0 := (Finset.mem_filter.mp (hvOv_Tall i)).2.1
    omega
  have haOv_ne_eOv : ∀ i j : Fin t, aOv i ≠ eOv j := fun i j h =>
    Finset.disjoint_left.mp (heOv_disj_b j) (h ▸ haOv_x i) (hxOv_B2 i).1
  -- Step 4: Recolor {aOv i, eOv i} to fresh slack color cS i := q + i ∈ Fin (n - 1)!
  let cS : Fin t → Fin (n - 1) := fun i => ⟨q + i.val, by have := i.isLt; omega⟩
  have hcS_inj : Function.Injective cS := fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [cS] at this; omega)
  obtain ⟨cU, hcU_aOv, hcU_eOv, hcU_prop⟩ :
      ∃ cU : ↑LU' → Fin (n - 1),
        (∀ i : Fin t, cU ⟨aOv i, haOv_LU' i⟩ = cS i) ∧
        (∀ j : Fin t, cU ⟨eOv j, heOv_LU' j⟩ = cS j) ∧
        (∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) := by
    let cU : ↑LU' → Fin (n - 1) := fun A =>
      if h1 : ∃ i : Fin t, A.1 = aOv i then cS (Classical.choose h1)
      else if h2 : ∃ j : Fin t, A.1 = eOv j then cS (Classical.choose h2)
      else ⟨(cLU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).val, by have := (cLU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).isLt; omega⟩
    have hcU_aOv : ∀ i : Fin t, cU ⟨aOv i, haOv_LU' i⟩ = cS i := fun i => by
      dsimp only [cU]
      have hex : ∃ k : Fin t, aOv i = aOv k := ⟨i, rfl⟩
      rw [dif_pos hex]
      have hspec : aOv i = aOv (Classical.choose hex) := Classical.choose_spec hex
      exact congrArg cS (haOv_inj hspec).symm
    have hcU_eOv : ∀ j : Fin t, cU ⟨eOv j, heOv_LU' j⟩ = cS j := fun j => by
      dsimp only [cU]
      have hnot1 : ¬ ∃ i : Fin t, eOv j = aOv i := fun ⟨i, hi⟩ => haOv_ne_eOv i j hi.symm
      have hex : ∃ k : Fin t, eOv j = eOv k := ⟨j, rfl⟩
      rw [dif_neg hnot1, dif_pos hex]
      have hspec : eOv j = eOv (Classical.choose hex) := Classical.choose_spec hex
      exact congrArg cS (heOv_inj hspec).symm
    have hcU_prop : ∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
      intro A B hne hmeet heq
      have hc_base_ne_cS : ∀ (X : ↑LU') (i : Fin t),
          (⟨(cLU ⟨X.1, (Finset.mem_sdiff.mp X.2).1⟩).val,
            by have := (cLU ⟨X.1, (Finset.mem_sdiff.mp X.2).1⟩).isLt; omega⟩ : Fin (n - 1)) ≠ cS i := fun X i h => by
        have hv := congrArg Fin.val h; dsimp [cS] at hv
        have hlt := (cLU ⟨X.1, (Finset.mem_sdiff.mp X.2).1⟩).isLt; omega
      dsimp only [cU] at heq
      by_cases hA1 : ∃ i : Fin t, A.1 = aOv i <;> by_cases hB1 : ∃ i : Fin t, B.1 = aOv i
      · rw [dif_pos hA1, dif_pos hB1] at heq
        have hk := hcS_inj heq
        have heqAB : A.1 = B.1 := (Classical.choose_spec hA1).trans (hk ▸ (Classical.choose_spec hB1).symm)
        exact hne (Subtype.ext heqAB)
      · rw [dif_pos hA1, dif_neg hB1] at heq
        by_cases hB2 : ∃ j : Fin t, B.1 = eOv j
        · rw [dif_pos hB2] at heq
          have hk := hcS_inj heq
          obtain ⟨z, hz⟩ := hmeet
          have h1 : z ∈ aOv (Classical.choose hA1) := (Classical.choose_spec hA1) ▸ (Finset.mem_inter.mp hz).1
          have h2 : z ∈ eOv (Classical.choose hA1) := (hk ▸ Classical.choose_spec hB2) ▸ (Finset.mem_inter.mp hz).2
          exact Finset.disjoint_left.mp (heOv_disj_a _) h2 h1
        · rw [dif_neg hB2] at heq; exact hc_base_ne_cS B _ heq.symm
      · rw [dif_neg hA1, dif_pos hB1] at heq
        by_cases hA2 : ∃ j : Fin t, A.1 = eOv j
        · rw [dif_pos hA2] at heq
          have hk := hcS_inj heq
          obtain ⟨z, hz⟩ := hmeet
          have h1 : z ∈ eOv (Classical.choose hA2) := (Classical.choose_spec hA2) ▸ (Finset.mem_inter.mp hz).1
          have h2 : z ∈ aOv (Classical.choose hA2) := (hk ▸ Classical.choose_spec hB1) ▸ (Finset.mem_inter.mp hz).2
          exact Finset.disjoint_left.mp (heOv_disj_a _) h1 h2
        · rw [dif_neg hA2] at heq; exact hc_base_ne_cS A _ heq
      · rw [dif_neg hA1, dif_neg hB1] at heq
        by_cases hA2 : ∃ j : Fin t, A.1 = eOv j <;> by_cases hB2 : ∃ j : Fin t, B.1 = eOv j
        · rw [dif_pos hA2, dif_pos hB2] at heq
          have hk := hcS_inj heq
          have heqAB : A.1 = B.1 := (Classical.choose_spec hA2).trans (hk ▸ (Classical.choose_spec hB2).symm)
          exact hne (Subtype.ext heqAB)
        · rw [dif_pos hA2, dif_neg hB2] at heq; exact hc_base_ne_cS B _ heq.symm
        · rw [dif_neg hA2, dif_pos hB2] at heq; exact hc_base_ne_cS A _ heq
        · rw [dif_neg hA2, dif_neg hB2] at heq
          have hval : (cLU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).val = (cLU ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩).val := by
            have := congrArg Fin.val heq; exact this
          exact hcLU_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
            (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext hval)
    exact ⟨cU, hcU_aOv, hcU_eOv, hcU_prop⟩
  -- Step 5: Construct zero-collision E01, M_top1, M_top2 on B₀ ∪ B₁ × T_all via helper!
  obtain ⟨E01, M_top1, M_top2, φ01, hE01_sub, hM1_sub, hM2_sub, hdisj_EM1, hdisj_EM2, hdisj_M1M2,
    hE01_degR_le1, hE01_cov_ge1, hE01_need_zero, hM1_degR_le1, hM2_degR_le1, hM1_degL_le1, hM2_degL_le1,
    hForb_B01, hForb_Tall, hE01_degL_B0', hE01_degL_B1', hM1_degL_B0', hM1_degL_B1', hM2_degL_B01',
    hM1_M2_disjR, hForb_inter_B0, hφ01_rng, hφ01_inj, hM1_B0⟩ :=
    exists_E01_Mtop_of_T_all L b hb hlin hcov T_all
      (fun y hy => (Finset.mem_filter.mp hy).1)
      (fun y hy => (Finset.mem_filter.mp hy).2.1)
      fT (by omega) T_cov T_need rfl hTdisj hTunion
  have hE01_degL_B0 : ∀ x ∈ B₀, (E01.filter (fun e => e.1 = x)).card = 2 := fun x hx =>
    hE01_degL_B0' x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hE01_degL_B1 : ∀ x ∈ B₁, (E01.filter (fun e => e.1 = x)).card = 1 := fun x hx =>
    hE01_degL_B1' x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hM1_degL_B0 : ∀ x ∈ B₀, (M_top1.filter (fun e => e.1 = x)).card = 1 := fun x hx =>
    hM1_degL_B0' x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hM1_degL_B1 : ∀ x ∈ B₁, (M_top1.filter (fun e => e.1 = x)).card = 0 := fun x hx =>
    hM1_degL_B1' x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hM2_degL_B01 : ∀ x ∈ B₀ ∪ B₁, (M_top2.filter (fun e => e.1 = x)).card = 1 := fun x hx => by
    rcases Finset.mem_union.mp hx with h0 | h1
    · exact hM2_degL_B01' x (Finset.mem_filter.mp h0).1 (by have := (Finset.mem_filter.mp h0).2; change dx x ≤ 1; omega)
    · exact hM2_degL_B01' x (Finset.mem_filter.mp h1).1 (by have := (Finset.mem_filter.mp h1).2; change dx x ≤ 1; omega)
  -- Step 6: Run Section 3 Hall matching for Y_rem := U \ U_high → b \ b_ov!
  let Y_rem : Finset (Fin n) := U \ U_high
  have hY_card : Y_rem.card = u - U_high.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hbrem_card : (b \ b_ov).card = b.card - t := by rw [Finset.card_sdiff_of_subset hbov_sub_b, hbov_card]
  obtain ⟨f_rem, hfrem_inj, hfrem_spec⟩ := exists_F0_matching L b hb hlin hcov T_cov T_need Y_rem b_ov
    hTdisj
    (fun y hy => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (hTunion ▸ hy)).1,
      Finset.disjoint_left.mp hTall_disj_Uhigh (hTunion ▸ hy)⟩)
    Finset.sdiff_subset
    (fun y hy => (Finset.mem_filter.mp (hTunion ▸ hy)).2.1)
    (fun y hy hnotT => by
      have hyU : y ∈ U := (Finset.mem_sdiff.mp hy).1
      have hnotH : ¬ (3 ≤ dy y + bonus y) := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyU, h⟩)
      change dy y ≤ 2; omega)
    hTcov_card (by omega)
    (if ht2 : t = 2 then Or.inl (by omega) else Or.inr (by omega))
    (by omega)
    E01 M_top1 M_top2 hForb_B01 hForb_Tall
    (fun x hxb hdx0 => by
      have hx0 : x ∈ B₀ := Finset.mem_filter.mpr ⟨hxb, hdx0⟩
      rw [Finset.filter_union, Finset.filter_union]
      have h1 := Finset.card_union_le (E01.filter (fun e => e.1 = x) ∪ M_top1.filter (fun e => e.1 = x)) (M_top2.filter (fun e => e.1 = x))
      have h2 := Finset.card_union_le (E01.filter (fun e => e.1 = x)) (M_top1.filter (fun e => e.1 = x))
      have := hE01_degL_B0 x hx0; have := hM1_degL_B0 x hx0; have := hM2_degL_B01 x (Finset.mem_union_left _ hx0)
      omega)
    (fun x hxb hdx1 => by
      have hx1 : x ∈ B₁ := Finset.mem_filter.mpr ⟨hxb, hdx1⟩
      rw [Finset.filter_union, Finset.filter_union]
      have h1 := Finset.card_union_le (E01.filter (fun e => e.1 = x) ∪ M_top1.filter (fun e => e.1 = x)) (M_top2.filter (fun e => e.1 = x))
      have h2 := Finset.card_union_le (E01.filter (fun e => e.1 = x)) (M_top1.filter (fun e => e.1 = x))
      have := hE01_degL_B1 x hx1; have := hM1_degL_B1 x hx1; have := hM2_degL_B01 x (Finset.mem_union_right _ hx1)
      omega)
    (fun y _ => by
      rw [Finset.filter_union, Finset.filter_union]
      have h1 := Finset.card_union_le (E01.filter (fun e => e.2 = y) ∪ M_top1.filter (fun e => e.2 = y)) (M_top2.filter (fun e => e.2 = y))
      have h2 := Finset.card_union_le (E01.filter (fun e => e.2 = y)) (M_top1.filter (fun e => e.2 = y))
      have := hE01_degR_le1 y; have := hM1_M2_disjR y; omega)
    (fun y hy => by
      rw [Finset.filter_union, Finset.filter_union]
      have h1 := Finset.card_union_le (E01.filter (fun e => e.2 = y) ∪ M_top1.filter (fun e => e.2 = y)) (M_top2.filter (fun e => e.2 = y))
      have h2 := Finset.card_union_le (E01.filter (fun e => e.2 = y)) (M_top1.filter (fun e => e.2 = y))
      have := hE01_need_zero y hy; have := hM1_M2_disjR y; omega)
    hForb_inter_B0
  -- Step 7: Assemble F₀ := F₀_ov ∪ F₀_rem ∪ F₀_ext (greedy cover of every leftover x with deg_{G''}(x) ≥ 1)!
  let G2 : Finset (Fin n × Fin n) := G \ (E01 ∪ M_top1 ∪ M_top2)
  let F₀_ov : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin t)).image (fun i => (xOv i, vOv i))
  let F₀_rem : Finset (Fin n × Fin n) := Y_rem.attach.image (fun y => (f_rem y, y.1))
  let F₀_core : Finset (Fin n × Fin n) := F₀_ov ∪ F₀_rem
  let b_ext : Finset (Fin n) :=
    b.filter (fun x => (F₀_core.filter (fun e => e.1 = x)).card = 0 ∧ (G2.filter (fun e => e.1 = x)).Nonempty)
  let F₀_ext : Finset (Fin n × Fin n) :=
    b_ext.attach.image (fun x => Classical.choose (Finset.mem_filter.mp x.2).2.2)
  let F₀ : Finset (Fin n × Fin n) := F₀_core ∪ F₀_ext
  have hF0ov_G2 : F₀_ov ⊆ G2 := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_sdiff.mpr ⟨mem_G_of_dy_zero L b hb hlin hcov (hxOv_B2 i).1
      (Finset.mem_filter.mp (hvOv_Tall i)).1 (Finset.mem_filter.mp (hvOv_Tall i)).2.1, fun hF => ?_⟩
    have h1 := hForb_B01 (xOv i, vOv i) hF; change dx (xOv i) ≤ 1 at h1; have := (hxOv_B2 i).2; omega
  have hF0rem_G2 : F₀_rem ⊆ G2 := fun e he => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_sdiff.mpr ⟨(hfrem_spec y).2.1, (hfrem_spec y).2.2⟩
  have hF0ext_G2 : F₀_ext ⊆ G2 := fun e he => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_filter.mp x.2).2.2)).1
  have hF0_G2 : F₀ ⊆ G2 := Finset.union_subset (Finset.union_subset hF0ov_G2 hF0rem_G2) hF0ext_G2
  have hF0_sub : F₀ ⊆ G := hF0_G2.trans Finset.sdiff_subset
  have hF0_degL_core : ∀ x : Fin n, (F₀_core.filter (fun e => e.1 = x)).card ≤ 1 := by
    intro x; refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    rcases Finset.mem_union.mp (Finset.mem_filter.mp h₁).1 with h1a | h1b <;>
    rcases Finset.mem_union.mp (Finset.mem_filter.mp h₂).1 with h2a | h2b
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1a
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2a
      have : i₁ = i₂ := hxOv_inj ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      rw [this]
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1a
      obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp h2b
      have h12 : xOv i₁ = f_rem y₂ := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      exact ((Finset.mem_sdiff.mp (hfrem_spec y₂).1).2 (h12 ▸ Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩)).elim
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp h1b
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2a
      have h12 : f_rem y₁ = xOv i₂ := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      exact ((Finset.mem_sdiff.mp (hfrem_spec y₁).1).2 (h12 ▸ Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩)).elim
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp h1b
      obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp h2b
      have : y₁ = y₂ := hfrem_inj ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      rw [this]
  have hF0_degL : ∀ x : Fin n, (F₀.filter (fun e => e.1 = x)).card ≤ 1 := by
    intro x; refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    rcases Finset.mem_union.mp (Finset.mem_filter.mp h₁).1 with h1c | h1e <;>
    rcases Finset.mem_union.mp (Finset.mem_filter.mp h₂).1 with h2c | h2e
    · exact Finset.card_le_one.mp (hF0_degL_core x) e₁ (Finset.mem_filter.mpr ⟨h1c, (Finset.mem_filter.mp h₁).2⟩)
        e₂ (Finset.mem_filter.mpr ⟨h2c, (Finset.mem_filter.mp h₂).2⟩)
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h2e
      have hz1 : (Classical.choose (Finset.mem_filter.mp z.2).2.2).1 = z.1 :=
        (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_filter.mp z.2).2.2)).2
      have hzx : z.1 = x := hz1.symm.trans (Finset.mem_filter.mp h₂).2
      have hpos : 0 < (F₀_core.filter (fun e => e.1 = x)).card :=
        Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨h1c, (Finset.mem_filter.mp h₁).2⟩⟩
      have h0 : (F₀_core.filter (fun e => e.1 = z.1)).card = 0 := (Finset.mem_filter.mp z.2).2.1
      rw [hzx] at h0; omega
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h1e
      have hz1 : (Classical.choose (Finset.mem_filter.mp z.2).2.2).1 = z.1 :=
        (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_filter.mp z.2).2.2)).2
      have hzx : z.1 = x := hz1.symm.trans (Finset.mem_filter.mp h₁).2
      have hpos : 0 < (F₀_core.filter (fun e => e.1 = x)).card :=
        Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨h2c, (Finset.mem_filter.mp h₂).2⟩⟩
      have h0 : (F₀_core.filter (fun e => e.1 = z.1)).card = 0 := (Finset.mem_filter.mp z.2).2.1
      rw [hzx] at h0; omega
    · obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp h1e
      obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp h2e
      have hz1 : (Classical.choose (Finset.mem_filter.mp z₁.2).2.2).1 = z₁.1 :=
        (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_filter.mp z₁.2).2.2)).2
      have hz2 : (Classical.choose (Finset.mem_filter.mp z₂.2).2.2).1 = z₂.1 :=
        (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_filter.mp z₂.2).2.2)).2
      have hzeq : z₁ = z₂ := Subtype.ext (hz1.symm.trans ((Finset.mem_filter.mp h₁).2.trans ((Finset.mem_filter.mp h₂).2.symm.trans hz2)))
      subst hzeq; rfl
  -- Step 8: Invoke hF0_peel (E19EdgeOverlap.color_of_F0_peel_D_u_sub_5)!
  refine hF0_peel cU hcU_prop bonus hbonus hdy_bonus1 E01 M_top1 M_top2 F₀ φ01
    hE01_sub hM1_sub hM2_sub hF0_sub hdisj_EM1 hdisj_EM2
    (Finset.disjoint_left.mpr fun e hE hF => (Finset.mem_sdiff.mp (hF0_G2 hF)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hE)))
    hdisj_M1M2
    (Finset.disjoint_left.mpr fun e hM1 hF => (Finset.mem_sdiff.mp (hF0_G2 hF)).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hM1)))
    (Finset.disjoint_left.mpr fun e hM2 hF => (Finset.mem_sdiff.mp (hF0_G2 hF)).2 (Finset.mem_union_right _ hM2))
    hφ01_rng hφ01_inj hM1_B0 hM1_degL_le1 hM2_degL_le1 hF0_degL ?_ ?_
  · -- hrem_L: ∀ x, deg_{G \ (E01 ∪ M_top1 ∪ M_top2 ∪ F₀)}(x) ≤ u - 5
    intro x
    have hsdiff_eq : G \ (E01 ∪ M_top1 ∪ M_top2 ∪ F₀) = G2 \ F₀ := by
      ext e; simp only [G2, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hG, hnot⟩
        exact ⟨⟨hG, fun h => hnot (Or.inl h)⟩, fun h => hnot (Or.inr h)⟩
      · rintro ⟨⟨hG, hnot1⟩, hnot2⟩
        exact ⟨hG, fun h => h.elim hnot1 hnot2⟩
    rw [hsdiff_eq]
    by_cases hxb : x ∈ b
    · have hdegG := deg_G_add_two_mul_deg_LU_le L b hlin hxb
      change (G.filter (fun p => p.1 = x)).card + 2 * dx x ≤ u at hdegG
      have hG2_le : (G2.filter (fun e => e.1 = x)).card ≤ u - 4 := by
        have hpart : (G2.filter (fun e => e.1 = x)).card +
            ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x)).card = (G.filter (fun e => e.1 = x)).card := by
          have hd : Disjoint (G2.filter (fun e => e.1 = x)) ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x)) :=
            Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext e; simp only [G2, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨hG, _⟩, hx⟩ | ⟨hF, hx⟩)
            · exact ⟨hG, hx⟩
            · exact ⟨(Finset.union_subset (Finset.union_subset hE01_sub hM1_sub) hM2_sub) (by
                rcases hF with (h | h) | h
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
                · exact Finset.mem_union_right _ h), hx⟩
          · rintro ⟨hG, hx⟩
            by_cases hF : e ∈ E01 ∪ M_top1 ∪ M_top2
            · exact Or.inr ⟨by simp only [Finset.mem_union] at hF; exact hF, hx⟩
            · exact Or.inl ⟨⟨hG, by simp only [Finset.mem_union] at hF; exact hF⟩, hx⟩
        have hdisj_all : ((E01 ∪ M_top1 ∪ M_top2).filter (fun e => e.1 = x)).card =
            (E01.filter (fun e => e.1 = x)).card + (M_top1.filter (fun e => e.1 = x)).card +
            (M_top2.filter (fun e => e.1 = x)).card := by
          rw [Finset.filter_union, Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 => by
                rcases Finset.mem_union.mp h1 with hE | hM1
                · exact Finset.disjoint_left.mp hdisj_EM2 (Finset.mem_filter.mp hE).1 (Finset.mem_filter.mp h2).1
                · exact Finset.disjoint_left.mp hdisj_M1M2 (Finset.mem_filter.mp hM1).1 (Finset.mem_filter.mp h2).1),
              Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 =>
                Finset.disjoint_left.mp hdisj_EM1 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)]
        by_cases h0 : dx x = 0
        · have hx0 : x ∈ B₀ := Finset.mem_filter.mpr ⟨hxb, h0⟩
          have := hE01_degL_B0 x hx0; have := hM1_degL_B0 x hx0; have := hM2_degL_B01 x (Finset.mem_union_left _ hx0)
          omega
        · by_cases h1 : dx x = 1
          · have hx1 : x ∈ B₁ := Finset.mem_filter.mpr ⟨hxb, h1⟩
            have := hE01_degL_B1 x hx1; have := hM1_degL_B1 x hx1; have := hM2_degL_B01 x (Finset.mem_union_right _ hx1)
            omega
          · have h2 := hdb x hxb; change dx x ≤ 2 at h2; omega
      by_cases hG2ne : (G2.filter (fun e => e.1 = x)).Nonempty
      · have hF0_hits : ∃ e ∈ F₀, e ∈ G2.filter (fun e => e.1 = x) := by
          by_cases hcore : (F₀_core.filter (fun e => e.1 = x)).card = 0
          · have hx_ext : x ∈ b_ext := Finset.mem_filter.mpr ⟨hxb, hcore, hG2ne⟩
            let e₀ := Classical.choose (Finset.mem_filter.mp hx_ext).2.2
            exact ⟨e₀, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨x, hx_ext⟩, Finset.mem_attach _ _, rfl⟩),
              Classical.choose_spec (Finset.mem_filter.mp hx_ext).2.2⟩
          · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (F₀_core.filter (fun e => e.1 = x)).card)
            have he0' := Finset.mem_filter.mp he₀
            exact ⟨e₀, Finset.mem_union_left _ he0'.1,
              Finset.mem_filter.mpr ⟨hF0_G2 (Finset.mem_union_left _ he0'.1), he0'.2⟩⟩
        obtain ⟨e₀, he0F, he0G2⟩ := hF0_hits
        have hsub : (G2 \ F₀).filter (fun e => e.1 = x) ⊆ (G2.filter (fun e => e.1 = x)).erase e₀ := by
          intro e he
          have he' := Finset.mem_filter.mp he
          exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp he'.1).2 (h ▸ he0F),
            Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he'.1).1, he'.2⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he0G2] at hle
        change ((G2 \ F₀).filter (fun e => e.1 = x)).card ≤ u - 5
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hG2ne
        have hemp : (G2 \ F₀).filter (fun e => e.1 = x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          have he' := Finset.mem_filter.mp he
          have : e ∈ G2.filter (fun e => e.1 = x) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he'.1).1, he'.2⟩
          rw [hG2ne] at this; exact Finset.notMem_empty _ this
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hemp : (G2 \ F₀).filter (fun e => e.1 = x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        exact hxb ((Finset.mem_filter.mp he).2 ▸
          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1).1)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · -- hy_cases: dispatch y ∈ T_need (Case i), y ∈ U_high (Case iii), or y ∈ Y_rem \ T_need (Case ii)!
    have hM_zero_outside : ∀ y : Fin n, y ∉ T_all →
        (M_top1.filter (fun e => e.2 = y)).card = 0 ∧ (M_top2.filter (fun e => e.2 = y)).card = 0 := by
      intro y hynT
      constructor
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
        have hyT := hForb_Tall e (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp he).1))
        rw [hTunion, (Finset.mem_filter.mp he).2] at hyT; exact hynT hyT
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
        have hyT := hForb_Tall e (Finset.mem_union_right _ (Finset.mem_filter.mp he).1)
        rw [hTunion, (Finset.mem_filter.mp he).2] at hyT; exact hynT hyT
    intro y hyU
    by_cases hyH : y ∈ U_high
    · -- Case (iii): y ∈ U_high (3 ≤ dy y + bonus y, M_top1 = M_top2 = 0!)
      right; right
      have h3 : 3 ≤ dy y + bonus y := (Finset.mem_filter.mp hyH).2
      have hynT : y ∉ T_all := fun h => Finset.disjoint_left.mp hTall_disj_Uhigh h hyH
      obtain ⟨hM10, hM20⟩ := hM_zero_outside y hynT
      exact ⟨by change 3 ≤ (E01.filter (fun e => e.2 = y)).card + dy y + bonus y; omega, hM10, hM20⟩
    · have hyY : y ∈ Y_rem := Finset.mem_sdiff.mpr ⟨hyU, hyH⟩
      have hfrem_in : (f_rem ⟨y, hyY⟩, y) ∈ F₀.filter (fun e => e.2 = y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨y, hyY⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
      by_cases hyN : y ∈ T_need
      · -- Case (i): y ∈ T_need (2 ≤ deg_{F₀}(y), overlap edge (xOv i, vOv i) ∈ F₀, M1 ≤ 1, M1 + M2 ≤ 2 ≤ bonus + 2!)
        left
        obtain ⟨i, hi_eq⟩ := hv_ex_idx y hyN
        have hFov_in : (xOv i, y) ∈ F₀.filter (fun e => e.2 = y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hi_eq]⟩)), rfl⟩
        have hne_pair : ((xOv i, y) : Fin n × Fin n) ≠ (f_rem ⟨y, hyY⟩, y) := fun h => by
          have hfst : xOv i = f_rem ⟨y, hyY⟩ := congrArg Prod.fst h
          exact (Finset.mem_sdiff.mp (hfrem_spec ⟨y, hyY⟩).1).2
            (hfst ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        have hF2 : 2 ≤ (F₀.filter (fun e => e.2 = y)).card := by
          have hsub : ({(xOv i, y), (f_rem ⟨y, hyY⟩, y)} : Finset (Fin n × Fin n)) ⊆ F₀.filter (fun e => e.2 = y) := by
            intro e he
            rcases Finset.mem_insert.mp he with rfl | h2
            · exact hFov_in
            · rw [Finset.mem_singleton.mp h2]; exact hfrem_in
          exact (Finset.card_pair hne_pair).symm ▸ Finset.card_le_card hsub
        have hov1 : 1 ≤ (((LU'.attach.filter (fun A => xOv i ∈ A.1)).image cU) ∩
            ((LU'.attach.filter (fun A => y ∈ A.1)).image cU)).card := by
          refine Finset.card_pos.mpr ⟨cS i, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_image.mpr ⟨⟨aOv i, haOv_LU' i⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, haOv_x i⟩, hcU_aOv i⟩
          · exact Finset.mem_image.mpr ⟨⟨eOv i, heOv_LU' i⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi_eq ▸ heOv_v i⟩, hcU_eOv i⟩
        have hM1 := hM1_degR_le1 y
        have hM2 := hM2_degR_le1 y
        have h1 := hdy_bonus1 y hyU
        exact ⟨h1, hF2, ⟨(xOv i, y), (Finset.mem_filter.mp hFov_in).1, rfl, hov1⟩,
          by omega, by omega⟩
      · -- Case (ii): y ∈ Y_rem \ T_need (= T_cov ∪ (Y_rem \ T_all))
        right; left
        have hF1 : 1 ≤ (F₀.filter (fun e => e.2 = y)).card := Finset.card_pos.mpr ⟨_, hfrem_in⟩
        have hM1 := hM1_degR_le1 y
        have hM2 := hM2_degR_le1 y
        by_cases hyC : y ∈ T_cov
        · have hyTall : y ∈ T_all := hTunion ▸ Finset.mem_union_left _ hyC
          have hE1 := hE01_cov_ge1 y hyC
          have hb1 : 1 ≤ bonus y := by
            have := (Finset.mem_filter.mp hyTall).2.2; dsimp only [bonus]; omega
          exact ⟨by change 2 ≤ (E01.filter (fun e => e.2 = y)).card + dy y + bonus y; omega,
            hF1, by omega, by omega⟩
        · have hynT : y ∉ T_all := fun h => by
            rw [← hTunion] at h
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hyC h1
            · exact hyN h2
          obtain ⟨hM10, hM20⟩ := hM_zero_outside y hynT
          have hdy_b2 : 2 ≤ dy y + bonus y := by
            by_cases hdy2 : 2 ≤ dy y
            · omega
            · by_cases hdy1 : dy y = 1
              · have := hUle1_deg y hyU (by change dy y ≤ 1; omega)
                change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at this
                dsimp only [bonus]; omega
              · have hdy0 : dy y = 0 := by omega
                have hle := hUle1_deg y hyU (by change dy y ≤ 1; omega)
                change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at hle
                have hne : (LU'.filter (fun a => y ∈ a)).card ≠ u - 2 := fun h =>
                  hynT (Finset.mem_filter.mpr ⟨hyU, hdy0, h⟩)
                dsimp only [bonus]; omega
          exact ⟨by change 2 ≤ (E01.filter (fun e => e.2 = y)).card + dy y + bonus y; omega,
            hF1, by omega, by omega⟩

end E19Db2SlackF0

namespace E19Db2SmallT

/- ## Section 1: Incidence & Equitable Prefix Helpers -/

lemma deg_G_add_two_mul_deg_LU_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {x : Fin n} (hxb : x ∈ b) :
    (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
      (fun p => p.1 = x)).card +
    2 * (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card ≤ (Finset.univ \ b).card := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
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
    have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
    have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
    exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have hwx : w ≠ x := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ (Finset.mem_inter.mp hw1).2)
      have hsub : ({w, x} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
      have h2 := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
      have := hlin a₁ ha1L a₂ ha2L hne; omega
  have hSLU_ge : 2 * LUx.card ≤ S_LU.card := by
    rw [Finset.card_biUnion hpw_LU]
    calc 2 * LUx.card = ∑ _a ∈ LUx, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ LUx, (a ∩ U).card := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hdisj_S : Disjoint S_pair S_LU := Finset.disjoint_left.mpr fun y hy1 hy2 => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨a, ha, hyaU⟩ := Finset.mem_biUnion.mp hy2
    have hp1 : p.1 = x := (Finset.mem_filter.mp hp).2
    have hpL : ({x, p.2} : Finset (Fin n)) ∈ L := hp1 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hyU : p.2 ∈ U := (Finset.mem_inter.mp hyaU).2
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hxy : x ≠ p.2 := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
    have hne_a : ({x, p.2} : Finset (Fin n)) ≠ a := fun h => by
      have hsub1 : ({x, p.2} ∩ U : Finset (Fin n)) ⊆ {p.2} := fun z hz => by
        have hz1 := Finset.mem_inter.mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
        rcases hz1.1 with rfl | rfl
        · exact (Finset.disjoint_left.mp hbu_disj hxb hz1.2).elim
        · rfl
      have hle1 : ({x, p.2} ∩ U : Finset (Fin n)).card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
      rw [h] at hle1; omega
    have hsub2 : ({x, p.2} : Finset (Fin n)) ⊆ ({x, p.2} : Finset (Fin n)) ∩ a := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, (Finset.mem_filter.mp ha).2⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (Finset.mem_inter.mp hyaU).1⟩
    have h2 := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub2
    have := hlin _ hpL a haL hne_a; omega
  have hunion_sub : S_pair ∪ S_LU ⊆ U := Finset.union_subset
    (fun y hy => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy; exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2)
    (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_S, hSpair_card] at hle
  change Gx.card + 2 * LUx.card ≤ U.card; omega

lemma deg_G_add_deg_LUb_eq {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hyU : y ∈ Finset.univ \ b) :
    (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
      (fun p => p.2 = y)).card +
    (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = b.card := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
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
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp hx1).2 (h ▸ hyU)
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
        have h2 := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
        have := hlin a₁ ha1L a₂ ha2L hne; omega
    rw [Finset.card_biUnion hpw]
    calc ∑ a ∈ Ty, (a ∩ b).card = ∑ _a ∈ Ty, 1 := Finset.sum_congr rfl fun a ha => by
          have h1 := Finset.mem_filter.mp ha
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp h1.1).1).2
          have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp h1.1).1).1
          have hle1 : (a ∩ b).card ≤ 1 := hlin a haL b hb hab
          have hge1 : 1 ≤ (a ∩ b).card := Finset.card_pos.mpr h1.2.2
          omega
      _ = Ty.card := by simp
  have hdisj : Disjoint B_G B_T := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx2
    have hp2 : p.2 = y := (Finset.mem_filter.mp hp).2
    have hxb : p.1 ∈ b := (Finset.mem_inter.mp hxa).2
    have hpL : ({p.1, y} : Finset (Fin n)) ∈ L := hp2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hxy : p.1 ≠ y := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
    have hne_a : ({p.1, y} : Finset (Fin n)) ≠ a := fun h => by
      have hsub1 : ({p.1, y} ∩ U : Finset (Fin n)) ⊆ {y} := fun z hz => by
        have hz1 := Finset.mem_inter.mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
        rcases hz1.1 with rfl | rfl
        · exact (Finset.disjoint_left.mp hbu_disj hxb hz1.2).elim
        · rfl
      have hle1 : ({p.1, y} ∩ U : Finset (Fin n)).card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
      rw [h] at hle1; omega
    have hsub2 : ({p.1, y} : Finset (Fin n)) ⊆ ({p.1, y} : Finset (Fin n)) ∩ a := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, (Finset.mem_inter.mp hxa).1⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (Finset.mem_filter.mp ha).2.1⟩
    have h2 := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub2
    have := hlin _ hpL a haL hne_a; omega
  have hunion : B_G ∪ B_T = b := by
    ext x; constructor
    · intro hx; rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      · obtain ⟨_, _, hxa⟩ := Finset.mem_biUnion.mp h2; exact (Finset.mem_inter.mp hxa).2
    · intro hxb
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
      obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
      have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
      by_cases hU2 : 2 ≤ (e ∩ U).card
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, hU2⟩,
          hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩
      · have hble1 : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
        have hsum : (e ∩ b).card + (e ∩ U).card = e.card := by
          have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
            Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
          have hu : (e ∩ b) ∪ (e ∩ U) = e := by ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hcard_e : e.card = 2 := by have := Finset.card_le_card hsub2; rw [Finset.card_pair hxy] at this; omega
        have he_eq : e = {x, y} := (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_e, Finset.card_pair hxy])).symm
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, he_eq ▸ heL⟩, rfl⟩, rfl⟩)
  have := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hBG_card, hBT_card] at this
  exact this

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
    have hmem : e ∈ ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, by omega⟩,
        hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩
    have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
    have h0 : (((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 := hdy0
    omega
  have hble1 : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
  have hsum : (e ∩ b).card + (e ∩ U).card = e.card := by
    have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hu : (e ∩ b) ∪ (e ∩ U) = e := by ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard_e : e.card = 2 := by have := Finset.card_le_card hsub2; rw [Finset.card_pair hxy] at this; omega
  have he_eq : e = {x, y} := (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_e, Finset.card_pair hxy])).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, he_eq ▸ heL⟩

lemma mem_G_of_dx_zero {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x y : Fin n} (hxb : x ∈ b) (hyU : y ∈ Finset.univ \ b)
    (hdx0 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card = 0) :
    (x, y) ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) := by
  let U := Finset.univ \ b
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
  obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
  have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
  have hUle1 : (e ∩ U).card ≤ 1 := by
    by_contra hge2
    have hmem : e ∈ ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter (fun a => x ∈ a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, by omega⟩, hxe⟩
    have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
    have h0 : (((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)).filter (fun a => x ∈ a)).card = 0 := hdx0
    omega
  have hble1 : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
  have hsum : (e ∩ b).card + (e ∩ U).card = e.card := by
    have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hu : (e ∩ b) ∪ (e ∩ U) = e := by ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard_e : e.card = 2 := by have := Finset.card_le_card hsub2; rw [Finset.card_pair hxy] at this; omega
  have he_eq : e = {x, y} := (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_e, Finset.card_pair hxy])).symm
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
      have hsub : ({w, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw1).2).1,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hw2).2).1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
      have h2 := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have := hlin e₁ he1L e₂ he2L hne; omega
  have hsub : Sy.biUnion (fun e => (e ∩ U).erase y) ⊆ U.erase y :=
    Finset.biUnion_subset.mpr fun _ _ w hw =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩
  have hyU' : y ∈ U := hyU
  calc Sy.card = ∑ _e ∈ Sy, 1 := by simp
    _ ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := Finset.sum_le_sum fun e he => by
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU'⟩)]; omega
    _ = (Sy.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
    _ ≤ (U.erase y).card := Finset.card_le_card hsub
    _ = U.card - 1 := Finset.card_erase_of_mem hyU'

lemma exists_small_LUb_of_B2 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {x : Fin n} (hxb : x ∈ b)
    (hdx2 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun a => x ∈ a)).card = 2) :
    ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      x ∈ a ∧ (a ∩ (Finset.univ \ b)).card ≤ (Finset.univ \ b).card / 2 := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LUx := LU.filter (fun a => x ∈ a)
  have h1lt : 1 < LUx.card := by change LUx.card = 2 at hdx2; omega
  obtain ⟨a₁, ha1, a₂, ha2, hne⟩ := Finset.one_lt_card.mp h1lt
  have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1).2
  have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).1).2
  have hdisj : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    have hwx : w ≠ x := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff hxb (h ▸ (Finset.mem_inter.mp hw1).2)
    have hsub : ({w, x} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp ha2).2⟩
    have h2 := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
    have := hlin a₁ ha1L a₂ ha2L hne; omega
  have hsum : (a₁ ∩ U).card + (a₂ ∩ U).card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  by_cases h1 : (a₁ ∩ U).card ≤ U.card / 2
  · exact ⟨a₁, (Finset.mem_filter.mp ha1).1, (Finset.mem_filter.mp ha1).2, h1⟩
  · exact ⟨a₂, (Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2, by change (a₂ ∩ U).card ≤ U.card / 2; omega⟩

lemma equitable_prefix_ge {n D : ℕ} (E : Finset (Fin n × Fin n))
    (hD : 1 ≤ D) (c : ↑E → Fin D)
    (hc_eq : ∀ y : Fin n, ∀ γ : Fin D,
      (E.filter (fun e => e.2 = y)).card / D ≤ (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ∧
      (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card ≤ (E.filter (fun e => e.2 = y)).card / D + 1)
    (y : Fin n) (k : ℕ) (hk : k ≤ D) :
    (D ≤ (E.filter (fun e => e.2 = y)).card →
      k ≤ (E.attach.filter (fun e => e.1.2 = y ∧ (c e).val < k)).card) ∧
    ((E.filter (fun e => e.2 = y)).card < D →
      (E.filter (fun e => e.2 = y)).card - (D - k) ≤
        (E.attach.filter (fun e => e.1.2 = y ∧ (c e).val < k)).card) := by
  let S_lt := E.attach.filter (fun e => e.1.2 = y ∧ (c e).val < k)
  let S_ge := E.attach.filter (fun e => e.1.2 = y ∧ k ≤ (c e).val)
  let Γ_lt : Finset (Fin D) := Finset.univ.filter (fun γ : Fin D => γ.val < k)
  let Γ_ge : Finset (Fin D) := Finset.univ.filter (fun γ : Fin D => k ≤ γ.val)
  have hΓlt_card : Γ_lt.card = k := by
    have heq : Γ_lt = (Finset.univ : Finset (Fin k)).image (fun i => ⟨i.val, by have := i.isLt; omega⟩) := by
      ext γ; simp only [Γ_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt; exact ⟨⟨γ.val, hlt⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    have hinj : Function.Injective (fun i : Fin k => (⟨i.val, by have := i.isLt; omega⟩ : Fin D)) :=
      fun i j h => Fin.ext (by have := congrArg (Fin.val : Fin D → ℕ) h; exact this)
    rw [heq, Finset.card_image_of_injective _ hinj]; simp
  have hΓge_card : Γ_ge.card = D - k := by
    have hd : Disjoint Γ_lt Γ_ge := Finset.disjoint_left.mpr fun γ h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : Γ_lt ∪ Γ_ge = Finset.univ := by
      ext γ; simp only [Γ_lt, Γ_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin, hΓlt_card] at this; omega
  have hSlt_eq : S_lt = Γ_lt.biUnion (fun γ => E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)) := by
    ext e; simp only [S_lt, Γ_lt, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨c e, h3, h1, h2, rfl⟩
    · rintro ⟨γ, hγ, h1, h2, hce⟩; exact ⟨h1, h2, hce ▸ hγ⟩
  have hSge_eq : S_ge = Γ_ge.biUnion (fun γ => E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)) := by
    ext e; simp only [S_ge, Γ_ge, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨c e, h3, h1, h2, rfl⟩
    · rintro ⟨γ, hγ, h1, h2, hce⟩; exact ⟨h1, h2, hce ▸ hγ⟩
  have hpw : ∀ (Γ : Finset (Fin D)),
      (Γ : Set (Fin D)).PairwiseDisjoint (fun γ => E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)) :=
    fun _ γ₁ _ γ₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  constructor
  · intro hDle
    have hdiv1 : 1 ≤ (E.filter (fun e => e.2 = y)).card / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    change k ≤ S_lt.card
    rw [hSlt_eq, Finset.card_biUnion (hpw Γ_lt)]
    calc k = ∑ _γ ∈ Γ_lt, 1 := by simp [hΓlt_card]
      _ ≤ ∑ γ ∈ Γ_lt, (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card :=
          Finset.sum_le_sum fun γ _ => hdiv1.trans (hc_eq y γ).1
  · intro hltD
    have hdiv0 : (E.filter (fun e => e.2 = y)).card / D = 0 := Nat.div_eq_of_lt hltD
    have hSge_le : S_ge.card ≤ D - k := by
      rw [hSge_eq, Finset.card_biUnion (hpw Γ_ge)]
      calc ∑ γ ∈ Γ_ge, (E.attach.filter (fun e => e.1.2 = y ∧ c e = γ)).card
          ≤ ∑ _γ ∈ Γ_ge, 1 := Finset.sum_le_sum fun γ _ => by have := (hc_eq y γ).2; omega
        _ = D - k := by simp [hΓge_card]
    have hd_part : S_lt.card + S_ge.card = (E.filter (fun e => e.2 = y)).card := by
      have hd : Disjoint S_lt S_ge := Finset.disjoint_left.mpr fun e h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
      rw [← Finset.card_union_of_disjoint hd]
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp h1).2.1⟩
        · exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp h2).2.1⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        have he' := Finset.mem_filter.mp he
        refine ⟨⟨e, he'.1⟩, ?_, rfl⟩
        by_cases hlt : (c ⟨e, he'.1⟩).val < k
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he'.2, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he'.2, by omega⟩)
    change (E.filter (fun e => e.2 = y)).card - (D - k) ≤ S_lt.card; omega

/-- Closes every `D_b ≤ 2` linear space (`5 ≤ u ≤ |b|`, `C < u`, `|T_all| ≤ C`) via `D = u - 3`
equitable peeling with 0 slack colors and 0 Hall matchings. -/
theorem color_of_T_all_le_C {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu5 : 5 ≤ (Finset.univ \ b).card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (I₀ : Finset (Finset (Fin n)))
    (hUle1_deg : ∀ y ∈ Finset.univ \ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1 →
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => y ∈ a)).card ≤ (Finset.univ \ b).card - 2)
    (hC_lt_u :
      2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card <
      (Finset.univ \ b).card)
    (hTall_le_C :
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2)).card ≤
      2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card)
    (hchang_sharp : ∀ (db q : ℕ),
      (∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ db + 1) →
      2 ≤ (Finset.univ \ b).card →
      3 * (((Finset.univ \ b).card - 3) / 2) + min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q →
      3 * (Finset.univ \ b).card - 6 + 2 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q →
      6 * (Finset.univ \ b).card - 9 + 5 * min db (((Finset.univ \ b).card - 2) / 2) < 4 * q →
      (9 * (Finset.univ \ b).card - 16 + 4 * min db (((Finset.univ \ b).card - 2) / 2) < 5 * q ∨
       3 * (Finset.univ \ b).card - 5 + 3 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q) →
      ∃ c : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) → Fin q,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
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
    (hcolor_ov :
      ∀ (cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1)),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) →
        ∀ (bonus : Fin n → ℕ),
          (∀ y ∈ Finset.univ \ b,
            ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
              (fun a => y ∈ a)).card + bonus y ≤ (Finset.univ \ b).card - 1) →
          ∀ (rL ov : Fin n × Fin n → ℕ),
            (∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
              ov e ≤
                ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                    (fun A => e.1 ∈ A.1)).image cU) ∩
                 (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                    (fun A => e.2 ∈ A.1)).image cU)).card) →
            (∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
              ov e ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card) →
            (∀ e₁ ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
              ∀ e₂ ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
                e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
            (∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
              rL e + (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card - ov e <
                (Finset.univ \ b).card) →
            (∀ y ∈ Finset.univ \ b, ∀ j : ℕ, 1 ≤ j → j ≤ (Finset.univ \ b).card →
              j ≤ (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
                    (fun e => e.2 = y ∧
                      rL e + (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                        (fun a => e.1 ∈ a)).card - ov e < j)).card +
                  (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                    (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y) →
            ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU' := LU \ I₀
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let bonus : Fin n → ℕ := fun y => (u - 1) - (LU'.filter (fun a => y ∈ a)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  let T_all := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2)
  have hu5' : 5 ≤ u := hu5
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  have hB0_disj_B1 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  set C := 2 * B₀.card + B₁.card with hC_def
  have hC_lt : C < u := hC_lt_u
  have hTall_le : T_all.card ≤ C := hTall_le_C
  have hbonus : ∀ y ∈ U, (LU'.filter (fun a => y ∈ a)).card + bonus y ≤ u - 1 := fun y hyU => by
    have hle1 : (LU'.filter (fun a => y ∈ a)).card ≤ (LU.filter (fun a => y ∈ a)).card :=
      Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
    have hle2 := deg_LU_at_y_le L b hlin hyU
    change (LU.filter (fun a => y ∈ a)).card ≤ u - 1 at hle2
    dsimp only [bonus]; omega
  -- Step 1: Color LU' into Fin (n - 1) via hchang_sharp (q = (3 * u) / 2 ≤ n - 1)
  set q := (3 * u) / 2 with hq_def
  have hmin1 : min 1 ((u - 3) / 3) ≤ 1 := min_le_left _ _
  have hmin2 : min 1 ((u - 2) / 2) = 1 := min_eq_left (by omega)
  obtain ⟨cLU, hcLU_prop⟩ := hchang_sharp 1 q hdb (by omega)
    (by change 3 * ((u - 3) / 2) + min 1 ((u - 3) / 3) + 1 ≤ q; omega)
    (by change 3 * u - 6 + 2 * min 1 ((u - 2) / 2) < 2 * q; rw [hmin2]; omega)
    (by change 6 * u - 9 + 5 * min 1 ((u - 2) / 2) < 4 * q; rw [hmin2]; omega)
    (Or.inr (by change 3 * u - 5 + 3 * min 1 ((u - 2) / 2) < 2 * q; rw [hmin2]; omega))
  let cU : ↑LU' → Fin (n - 1) := fun A =>
    ⟨(cLU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).val, by have := (cLU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).isLt; omega⟩
  have hcU_prop : ∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := fun A B hne hmeet heq =>
    hcLU_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext (by have := congrArg Fin.val heq; dsimp [cU] at this; exact this))
  -- Step 2: Order U with T_all first (0 .. T_all.card - 1), then U \ T_all!
  let R := U \ T_all
  have hR_card : R.card = u - T_all.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  let fB0 : Fin B₀.card ≃ B₀ := Classical.choice ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let fB1 : Fin B₁.card ≃ B₁ := Classical.choice ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let fT : Fin T_all.card ≃ T_all := Classical.choice ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let fR : Fin R.card ≃ R := Classical.choice ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let uAt : Fin u → Fin n := fun k =>
    if h : k.val < T_all.card then (fT ⟨k.val, h⟩).1
    else (fR ⟨k.val - T_all.card, by have := k.isLt; omega⟩).1
  have huAt_U : ∀ k : Fin u, uAt k ∈ U := fun k => by
    dsimp only [uAt]; split_ifs with h
    · exact (Finset.mem_filter.mp (fT ⟨k.val, h⟩).2).1
    · exact (Finset.mem_sdiff.mp (fR _).2).1
  have huAt_inj : Function.Injective uAt := fun k₁ k₂ heq => by
    dsimp only [uAt] at heq
    by_cases h1 : k₁.val < T_all.card <;> by_cases h2 : k₂.val < T_all.card
    · rw [dif_pos h1, dif_pos h2] at heq
      have := congrArg Fin.val (fT.injective (Subtype.ext heq)); exact Fin.ext this
    · rw [dif_pos h1, dif_neg h2] at heq
      exact ((Finset.mem_sdiff.mp (fR _).2).2 (heq ▸ (fT ⟨k₁.val, h1⟩).2)).elim
    · rw [dif_neg h1, dif_pos h2] at heq
      exact ((Finset.mem_sdiff.mp (fR _).2).2 (heq.symm ▸ (fT ⟨k₂.val, h2⟩).2)).elim
    · rw [dif_neg h1, dif_neg h2] at heq
      have := congrArg Fin.val (fR.injective (Subtype.ext heq)); dsimp at this; exact Fin.ext (by omega)
  -- Step 3: Build E01_0, E01_1, E01_B1 (on B₀ ∪ B₁) and M_top (on B₀, modulo u)!
  let E01_0 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, uAt ⟨2 * i.val, by omega⟩))
  let E01_1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, uAt ⟨2 * i.val + 1, by omega⟩))
  let B1_idx_cov : Finset (Fin B₁.card) := Finset.univ.filter (fun j => 2 * B₀.card + j.val < T_all.card)
  let B1_idx_ext : Finset (Fin B₁.card) := Finset.univ.filter (fun j =>
    T_all.card ≤ 2 * B₀.card + j.val ∧ (G.filter (fun e => e.1 = (fB1 j).1)).Nonempty)
  let E01_B1_cov : Finset (Fin n × Fin n) :=
    B1_idx_cov.attach.image (fun j => ((fB1 j.1).1, uAt ⟨2 * B₀.card + j.1.val, by have := j.1.isLt; omega⟩))
  let E01_B1_ext : Finset (Fin n × Fin n) :=
    B1_idx_ext.attach.image (fun j => Classical.choose (Finset.mem_filter.mp j.2).2.2)
  let E01_B1 : Finset (Fin n × Fin n) := E01_B1_cov ∪ E01_B1_ext
  let E01 : Finset (Fin n × Fin n) := E01_0 ∪ E01_1 ∪ E01_B1
  let M_top : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, uAt ⟨(2 * i.val + 2) % u, Nat.mod_lt _ (by omega)⟩))
  have hE01_0_sub : E01_0 ⊆ G := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_G_of_dx_zero L b hb hlin hcov (Finset.mem_filter.mp (fB0 i).2).1 (huAt_U _) (Finset.mem_filter.mp (fB0 i).2).2
  have hE01_1_sub : E01_1 ⊆ G := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_G_of_dx_zero L b hb hlin hcov (Finset.mem_filter.mp (fB0 i).2).1 (huAt_U _) (Finset.mem_filter.mp (fB0 i).2).2
  have hE01_B1_sub : E01_B1 ⊆ G := Finset.union_subset
    (fun e he => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      have hjlt : 2 * B₀.card + j.1.val < T_all.card := (Finset.mem_filter.mp j.2).2
      have hTmem : uAt ⟨2 * B₀.card + j.1.val, by have := j.1.isLt; omega⟩ ∈ T_all := by
        dsimp only [uAt]; rw [dif_pos hjlt]; exact (fT _).2
      exact mem_G_of_dy_zero L b hb hlin hcov (Finset.mem_filter.mp (fB1 j.1).2).1
        (Finset.mem_filter.mp hTmem).1 (Finset.mem_filter.mp hTmem).2.1)
    (fun e he => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_filter.mp j.2).2.2)).1)
  have hE01_sub : E01 ⊆ G := Finset.union_subset (Finset.union_subset hE01_0_sub hE01_1_sub) hE01_B1_sub
  have hMtop_sub : M_top ⊆ G := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_G_of_dx_zero L b hb hlin hcov (Finset.mem_filter.mp (fB0 i).2).1 (huAt_U _) (Finset.mem_filter.mp (fB0 i).2).2
  have hE01_B1_in_B1 : ∀ e ∈ E01_B1, e.1 ∈ B₁ := fun e he => by
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; exact (fB1 j.1).2
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
      have hfst := (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_filter.mp j.2).2.2)).2
      rw [hfst]; exact (fB1 j.1).2
  have hE01_B1_degL : ∀ x : Fin n, (E01_B1.filter (fun e => e.1 = x)).card ≤ 1 := by
    intro x; refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    have hj_of : ∀ e ∈ E01_B1.filter (fun e => e.1 = x),
        ∃ j : Fin B₁.card, (fB1 j).1 = x ∧
          ((e ∈ E01_B1_cov ∧ 2 * B₀.card + j.val < T_all.card ∧
              e = ((fB1 j).1, uAt ⟨2 * B₀.card + j.val, by have := j.isLt; omega⟩)) ∨
           (∃ hj : j ∈ B1_idx_ext, e = Classical.choose (Finset.mem_filter.mp hj).2.2)) := by
      intro e he
      have hx : e.1 = x := (Finset.mem_filter.mp he).2
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with h1 | h2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨j.1, hx, Or.inl ⟨Finset.mem_image.mpr ⟨j, Finset.mem_attach _ _, rfl⟩, (Finset.mem_filter.mp j.2).2, rfl⟩⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
        have hfst := (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_filter.mp j.2).2.2)).2
        exact ⟨j.1, hfst.symm.trans hx, Or.inr ⟨j.2, rfl⟩⟩
    obtain ⟨j₁, hj1x, hc1⟩ := hj_of e₁ h₁
    obtain ⟨j₂, hj2x, hc2⟩ := hj_of e₂ h₂
    have hj12 : j₁ = j₂ := fB1.injective (Subtype.ext (hj1x.trans hj2x.symm))
    subst hj12
    rcases hc1 with ⟨_, hlt1, rfl⟩ | ⟨hj1, rfl⟩ <;> rcases hc2 with ⟨_, hlt2, rfl⟩ | ⟨hj2, rfl⟩
    · rfl
    · have := (Finset.mem_filter.mp hj2).2.1; omega
    · have := (Finset.mem_filter.mp hj1).2.1; omega
    · rfl
  have hdisj_E0E1 : Disjoint E01_0 E01_1 := Finset.disjoint_left.mpr fun e h0 h1 => by
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨i₂, _, hi2⟩ := Finset.mem_image.mp h1
    have hi : i₂ = i₁ := fB0.injective (Subtype.ext (congrArg Prod.fst hi2))
    have hidx := congrArg Fin.val (huAt_inj (congrArg Prod.snd hi2)); dsimp at hidx; subst hi; omega
  have hdisj_EM : Disjoint E01 M_top := Finset.disjoint_left.mpr fun e hE hM => by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hM
    rcases Finset.mem_union.mp hE with h01 | hB1
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
        have hik : k = i := fB0.injective (Subtype.ext (congrArg Prod.fst hk))
        have hidx := congrArg Fin.val (huAt_inj (congrArg Prod.snd hk)); dsimp at hidx
        have hi_lt := i.isLt; subst hik
        by_cases hlt : 2 * k.val + 2 < u
        · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
        · have heq : 2 * k.val + 2 = u := by omega
          rw [heq, Nat.mod_self] at hidx; omega
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        have hik : k = i := fB0.injective (Subtype.ext (congrArg Prod.fst hk))
        have hidx := congrArg Fin.val (huAt_inj (congrArg Prod.snd hk)); dsimp at hidx
        have hi_lt := i.isLt; subst hik
        by_cases hlt : 2 * k.val + 2 < u
        · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
        · have heq : 2 * k.val + 2 = u := by omega
          rw [heq, Nat.mod_self] at hidx; omega
    · have h1B1 : e.1 ∈ B₁ := hE01_B1_in_B1 e hB1
      have h1B0 : e.1 ∈ B₀ := (congrArg Prod.fst hk) ▸ (fB0 k).2
      exact Finset.disjoint_left.mp hB0_disj_B1 h1B0 h1B1
  have hMtop_degR : ∀ y : Fin n, (M_top.filter (fun e => e.2 = y)).card ≤ 1 := by
    intro y; refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
    have hidx := congrArg Fin.val (huAt_inj ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
    dsimp at hidx
    have h1lt := i₁.isLt; have h2lt := i₂.isLt
    have hi_eq : i₁.val = i₂.val := by
      by_cases h1 : 2 * i₁.val + 2 < u <;> by_cases h2 : 2 * i₂.val + 2 < u
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hidx; omega
      · have he2 : 2 * i₂.val + 2 = u := by omega
        rw [Nat.mod_eq_of_lt h1, he2, Nat.mod_self] at hidx; omega
      · have he1 : 2 * i₁.val + 2 = u := by omega
        rw [he1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hidx; omega
      · omega
    have : i₁ = i₂ := Fin.ext hi_eq; rw [this]
  have hE01_cov_Tall : ∀ y ∈ T_all, 1 ≤ (E01.filter (fun e => e.2 = y)).card := by
    intro y hyT
    let k := fT.symm ⟨y, hyT⟩
    have hfk : (fT k).1 = y := congrArg Subtype.val (fT.apply_symm_apply ⟨y, hyT⟩)
    have hku : k.val < u := by have := k.isLt; omega
    have huAt_k : uAt ⟨k.val, hku⟩ = y := by dsimp only [uAt]; rw [dif_pos k.isLt]; exact hfk
    by_cases hk2 : k.val < 2 * B₀.card
    · by_cases hpar : k.val % 2 = 0
      · let i : Fin B₀.card := ⟨k.val / 2, by omega⟩
        have heq : (⟨2 * i.val, by omega⟩ : Fin u) = ⟨k.val, hku⟩ := Fin.ext (by dsimp [i]; omega)
        exact Finset.card_pos.mpr ⟨((fB0 i).1, y), Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [heq, huAt_k]⟩)), rfl⟩⟩
      · let i : Fin B₀.card := ⟨k.val / 2, by omega⟩
        have heq : (⟨2 * i.val + 1, by omega⟩ : Fin u) = ⟨k.val, hku⟩ := Fin.ext (by dsimp [i]; omega)
        exact Finset.card_pos.mpr ⟨((fB0 i).1, y), Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [heq, huAt_k]⟩)), rfl⟩⟩
    · let j : Fin B₁.card := ⟨k.val - 2 * B₀.card, by have := k.isLt; omega⟩
      have hjmem : j ∈ B1_idx_cov := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j]; have := k.isLt; omega⟩
      have heq : (⟨2 * B₀.card + j.val, by have := j.isLt; omega⟩ : Fin u) = ⟨k.val, hku⟩ :=
        Fin.ext (by dsimp [j]; omega)
      exact Finset.card_pos.mpr ⟨((fB1 j).1, y), Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨j, hjmem⟩, Finset.mem_attach _ _, by rw [heq, huAt_k]⟩)), rfl⟩⟩
  -- Step 4: Equitable (u - 3)-coloring of G' := G \ (E01 ∪ M_top)
  let G' : Finset (Fin n × Fin n) := G \ (E01 ∪ M_top)
  have hG'_L : ∀ x : Fin n, (G'.filter (fun e => e.1 = x)).card ≤ u - 3 := by
    intro x
    by_cases hxb : x ∈ b
    · have hdegG := deg_G_add_two_mul_deg_LU_le L b hlin hxb
      change (G.filter (fun p => p.1 = x)).card + 2 * dx x ≤ u at hdegG
      have hpart : (G'.filter (fun e => e.1 = x)).card +
          ((E01 ∪ M_top).filter (fun e => e.1 = x)).card = (G.filter (fun e => e.1 = x)).card := by
        have hd : Disjoint (G'.filter (fun e => e.1 = x)) ((E01 ∪ M_top).filter (fun e => e.1 = x)) :=
          Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
        rw [← Finset.card_union_of_disjoint hd]
        congr 1; ext e; simp only [G', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (⟨⟨hG, _⟩, hx⟩ | ⟨hEM, hx⟩)
          · exact ⟨hG, hx⟩
          · exact ⟨(Finset.union_subset hE01_sub hMtop_sub) (Finset.mem_union.mpr hEM), hx⟩
        · rintro ⟨hG, hx⟩
          by_cases hEM : e ∈ E01 ∪ M_top
          · exact Or.inr ⟨Finset.mem_union.mp hEM, hx⟩
          · exact Or.inl ⟨⟨hG, fun h => hEM (Finset.mem_union.mpr h)⟩, hx⟩
      by_cases hdx0 : dx x = 0
      · have hx0 : x ∈ B₀ := Finset.mem_filter.mpr ⟨hxb, hdx0⟩
        let i0 := fB0.symm ⟨x, hx0⟩
        have hfx : (fB0 i0).1 = x := congrArg Subtype.val (fB0.apply_symm_apply ⟨x, hx0⟩)
        have he0_in : (x, uAt ⟨2 * i0.val, by omega⟩) ∈ (E01 ∪ M_top).filter (fun e => e.1 = x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩))), rfl⟩
        have he1_in : (x, uAt ⟨2 * i0.val + 1, by omega⟩) ∈ (E01 ∪ M_top).filter (fun e => e.1 = x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩))), rfl⟩
        have hm_in : (x, uAt ⟨(2 * i0.val + 2) % u, Nat.mod_lt _ (by omega)⟩) ∈ (E01 ∪ M_top).filter (fun e => e.1 = x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩), rfl⟩
        have hne01 : ((x, uAt ⟨2 * i0.val, by omega⟩) : Fin n × Fin n) ≠ (x, uAt ⟨2 * i0.val + 1, by omega⟩) := fun h => by
          have := congrArg Fin.val (huAt_inj (congrArg Prod.snd h)); dsimp at this; omega
        have hne0m : ((x, uAt ⟨2 * i0.val, by omega⟩) : Fin n × Fin n) ≠ (x, uAt ⟨(2 * i0.val + 2) % u, Nat.mod_lt _ (by omega)⟩) := fun h => by
          have hidx := congrArg Fin.val (huAt_inj (congrArg Prod.snd h)); dsimp at hidx
          have hi_lt := i0.isLt
          by_cases hlt : 2 * i0.val + 2 < u
          · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
          · have heq : 2 * i0.val + 2 = u := by omega
            rw [heq, Nat.mod_self] at hidx; omega
        have hne1m : ((x, uAt ⟨2 * i0.val + 1, by omega⟩) : Fin n × Fin n) ≠ (x, uAt ⟨(2 * i0.val + 2) % u, Nat.mod_lt _ (by omega)⟩) := fun h => by
          have hidx := congrArg Fin.val (huAt_inj (congrArg Prod.snd h)); dsimp at hidx
          have hi_lt := i0.isLt
          by_cases hlt : 2 * i0.val + 2 < u
          · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
          · have heq : 2 * i0.val + 2 = u := by omega
            rw [heq, Nat.mod_self] at hidx; omega
        have hsub3 : ({(x, uAt ⟨2 * i0.val, by omega⟩), (x, uAt ⟨2 * i0.val + 1, by omega⟩),
            (x, uAt ⟨(2 * i0.val + 2) % u, Nat.mod_lt _ (by omega)⟩)} : Finset (Fin n × Fin n)) ⊆
            (E01 ∪ M_top).filter (fun e => e.1 = x) := fun e he => by
          rcases Finset.mem_insert.mp he with rfl | h2
          · exact he0_in
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact he1_in
            · rw [Finset.mem_singleton.mp h3]; exact hm_in
        have h3 : 3 ≤ ((E01 ∪ M_top).filter (fun e => e.1 = x)).card := by
          have := Finset.card_le_card hsub3
          rw [Finset.card_insert_of_notMem (by simp [hne01, hne0m]), Finset.card_pair hne1m] at this; exact this
        omega
      · by_cases hdx1 : dx x = 1
        · by_cases hneG : (G.filter (fun e => e.1 = x)).Nonempty
          · have hx1 : x ∈ B₁ := Finset.mem_filter.mpr ⟨hxb, hdx1⟩
            let j0 := fB1.symm ⟨x, hx1⟩
            have hfx : (fB1 j0).1 = x := congrArg Subtype.val (fB1.apply_symm_apply ⟨x, hx1⟩)
            have hge1 : 1 ≤ ((E01 ∪ M_top).filter (fun e => e.1 = x)).card := by
              by_cases hjlt : 2 * B₀.card + j0.val < T_all.card
              · have hjmem : j0 ∈ B1_idx_cov := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩
                exact Finset.card_pos.mpr ⟨((fB1 j0).1, uAt ⟨2 * B₀.card + j0.val, by have := j0.isLt; omega⟩),
                  Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨⟨j0, hjmem⟩, Finset.mem_attach _ _, rfl⟩))), hfx⟩⟩
              · have hjmem : j0 ∈ B1_idx_ext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hfx.symm ▸ hneG⟩
                have hfst := (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_filter.mp hjmem).2.2)).2
                exact Finset.card_pos.mpr ⟨Classical.choose (Finset.mem_filter.mp hjmem).2.2,
                  Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨⟨j0, hjmem⟩, Finset.mem_attach _ _, rfl⟩))), hfst.trans hfx⟩⟩
            omega
          · have h0 : (G.filter (fun e => e.1 = x)).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hneG)
            omega
        · omega
    · have hemp : G'.filter (fun e => e.1 = x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
        hxb ((Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨c', hc'_L, hc'_eq⟩ := hveq G' (u - 3) (by omega) hG'_L
  -- Step 5: Define rL (with ov ≡ 0) and invoke hcolor_ov!
  let rL : Fin n × Fin n → ℕ := fun e =>
    if e ∈ E01_0 then 0
    else if e ∈ E01_1 then 1
    else if e ∈ E01_B1 then 0
    else if e ∈ M_top then u - 1
    else if hG' : e ∈ G' then (c' ⟨e, hG'⟩).val + (2 - dx e.1)
    else 0
  refine hcolor_ov cU hcU_prop bonus hbonus rL (fun _ => 0)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) ?_ ?_ ?_
  · -- hrL_inj
    intro e₁ h₁ e₂ h₂ hne h1eq heq
    have hE0_inj : e₁ ∈ E01_0 → e₂ ∈ E01_0 → False := fun ha hb => by
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hb
      have : i₁ = i₂ := fB0.injective (Subtype.ext h1eq); subst this; exact hne rfl
    have hE1_inj : e₁ ∈ E01_1 → e₂ ∈ E01_1 → False := fun ha hb => by
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hb
      have : i₁ = i₂ := fB0.injective (Subtype.ext h1eq); subst this; exact hne rfl
    have hEB1_inj : e₁ ∈ E01_B1 → e₂ ∈ E01_B1 → False := fun ha hb => by
      have hsub : ({e₁, e₂} : Finset (Fin n × Fin n)) ⊆ E01_B1.filter (fun e => e.1 = e₁.1) := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | h2
        · exact Finset.mem_filter.mpr ⟨ha, rfl⟩
        · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨hb, h1eq.symm⟩
      have h2 := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
      have := hE01_B1_degL e₁.1; omega
    have hM_inj : e₁ ∈ M_top → e₂ ∈ M_top → False := fun ha hb => by
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hb
      have : i₁ = i₂ := fB0.injective (Subtype.ext h1eq); subst this; exact hne rfl
    have hE0_dx : ∀ e ∈ E01_0, dx e.1 = 0 := fun e he => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (fB0 i).2).2
    have hE1_dx : ∀ e ∈ E01_1, dx e.1 = 0 := fun e he => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (fB0 i).2).2
    have hEB1_dx : ∀ e ∈ E01_B1, dx e.1 = 1 := fun e he => (Finset.mem_filter.mp (hE01_B1_in_B1 e he)).2
    have hM_dx : ∀ e ∈ M_top, dx e.1 = 0 := fun e he => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (fB0 i).2).2
    have hG'_of : ∀ e ∈ G, e ∉ E01_0 → e ∉ E01_1 → e ∉ E01_B1 → e ∉ M_top → e ∈ G' := fun e he h0 h1 hB1 hM =>
      Finset.mem_sdiff.mpr ⟨he, fun hU => by
        rcases Finset.mem_union.mp hU with hE | hM'
        · rcases Finset.mem_union.mp hE with h01 | hB1'
          · rcases Finset.mem_union.mp h01 with h0' | h1'
            · exact h0 h0'
            · exact h1 h1'
          · exact hB1 hB1'
        · exact hM hM'⟩
    dsimp only [rL] at heq
    by_cases h10 : e₁ ∈ E01_0 <;> by_cases h20 : e₂ ∈ E01_0
    · exact hE0_inj h10 h20
    · rw [if_pos h10, if_neg h20] at heq
      have hdx0 : dx e₂.1 = 0 := h1eq ▸ hE0_dx e₁ h10
      by_cases h21 : e₂ ∈ E01_1
      · rw [if_pos h21] at heq; omega
      · rw [if_neg h21] at heq
        by_cases h2B1 : e₂ ∈ E01_B1
        · have := hEB1_dx e₂ h2B1; omega
        · rw [if_neg h2B1] at heq
          by_cases h2M : e₂ ∈ M_top
          · rw [if_pos h2M] at heq; omega
          · rw [if_neg h2M, dif_pos (hG'_of e₂ h₂ h20 h21 h2B1 h2M)] at heq; omega
    · rw [if_neg h10, if_pos h20] at heq
      have hdx0 : dx e₁.1 = 0 := h1eq.symm ▸ hE0_dx e₂ h20
      by_cases h11 : e₁ ∈ E01_1
      · rw [if_pos h11] at heq; omega
      · rw [if_neg h11] at heq
        by_cases h1B1 : e₁ ∈ E01_B1
        · have := hEB1_dx e₁ h1B1; omega
        · rw [if_neg h1B1] at heq
          by_cases h1M : e₁ ∈ M_top
          · rw [if_pos h1M] at heq; omega
          · rw [if_neg h1M, dif_pos (hG'_of e₁ h₁ h10 h11 h1B1 h1M)] at heq; omega
    · rw [if_neg h10, if_neg h20] at heq
      by_cases h11 : e₁ ∈ E01_1 <;> by_cases h21 : e₂ ∈ E01_1
      · exact hE1_inj h11 h21
      · rw [if_pos h11, if_neg h21] at heq
        have hdx0 : dx e₂.1 = 0 := h1eq ▸ hE1_dx e₁ h11
        by_cases h2B1 : e₂ ∈ E01_B1
        · have := hEB1_dx e₂ h2B1; omega
        · rw [if_neg h2B1] at heq
          by_cases h2M : e₂ ∈ M_top
          · rw [if_pos h2M] at heq; omega
          · rw [if_neg h2M, dif_pos (hG'_of e₂ h₂ h20 h21 h2B1 h2M)] at heq; omega
      · rw [if_neg h11, if_pos h21] at heq
        have hdx0 : dx e₁.1 = 0 := h1eq.symm ▸ hE1_dx e₂ h21
        by_cases h1B1 : e₁ ∈ E01_B1
        · have := hEB1_dx e₁ h1B1; omega
        · rw [if_neg h1B1] at heq
          by_cases h1M : e₁ ∈ M_top
          · rw [if_pos h1M] at heq; omega
          · rw [if_neg h1M, dif_pos (hG'_of e₁ h₁ h10 h11 h1B1 h1M)] at heq; omega
      · rw [if_neg h11, if_neg h21] at heq
        by_cases h1B1 : e₁ ∈ E01_B1 <;> by_cases h2B1 : e₂ ∈ E01_B1
        · exact hEB1_inj h1B1 h2B1
        · rw [if_pos h1B1, if_neg h2B1] at heq
          have hdx1 : dx e₂.1 = 1 := h1eq ▸ hEB1_dx e₁ h1B1
          by_cases h2M : e₂ ∈ M_top
          · have := hM_dx e₂ h2M; omega
          · rw [if_neg h2M, dif_pos (hG'_of e₂ h₂ h20 h21 h2B1 h2M)] at heq; omega
        · rw [if_neg h1B1, if_pos h2B1] at heq
          have hdx1 : dx e₁.1 = 1 := h1eq.symm ▸ hEB1_dx e₂ h2B1
          by_cases h1M : e₁ ∈ M_top
          · have := hM_dx e₁ h1M; omega
          · rw [if_neg h1M, dif_pos (hG'_of e₁ h₁ h10 h11 h1B1 h1M)] at heq; omega
        · rw [if_neg h1B1, if_neg h2B1] at heq
          by_cases h1M : e₁ ∈ M_top <;> by_cases h2M : e₂ ∈ M_top
          · exact hM_inj h1M h2M
          · rw [if_pos h1M, if_neg h2M, dif_pos (hG'_of e₂ h₂ h20 h21 h2B1 h2M)] at heq
            have hdx0 : dx e₂.1 = 0 := h1eq ▸ hM_dx e₁ h1M
            have hlt := (c' ⟨e₂, hG'_of e₂ h₂ h20 h21 h2B1 h2M⟩).isLt; omega
          · rw [if_neg h1M, if_pos h2M, dif_pos (hG'_of e₁ h₁ h10 h11 h1B1 h1M)] at heq
            have hdx0 : dx e₁.1 = 0 := h1eq.symm ▸ hM_dx e₂ h2M
            have hlt := (c' ⟨e₁, hG'_of e₁ h₁ h10 h11 h1B1 h1M⟩).isLt; omega
          · have hG'1 := hG'_of e₁ h₁ h10 h11 h1B1 h1M
            have hG'2 := hG'_of e₂ h₂ h20 h21 h2B1 h2M
            rw [if_neg h1M, if_neg h2M, dif_pos hG'1, dif_pos hG'2, h1eq] at heq
            exact hc'_L ⟨e₁, hG'1⟩ ⟨e₂, hG'2⟩ (fun h => hne (Subtype.mk.inj h)) h1eq (Fin.ext (by omega))
  · -- hφ_lt
    intro e he
    have hdx2 : dx e.1 ≤ 2 := hdb e.1 (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    change rL e + dx e.1 - 0 < u
    dsimp only [rL]
    by_cases h0 : e ∈ E01_0
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
      have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos h0]; omega
    · rw [if_neg h0]
      by_cases h1 : e ∈ E01_1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos h1]; omega
      · rw [if_neg h1]
        by_cases hB1 : e ∈ E01_B1
        · have := (Finset.mem_filter.mp (hE01_B1_in_B1 e hB1)).2; rw [if_pos hB1]; omega
        · rw [if_neg hB1]
          by_cases hM : e ∈ M_top
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM
            have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos hM]; dsimp; omega
          · have hG'e : e ∈ G' := Finset.mem_sdiff.mpr ⟨he, fun hU => by
              rcases Finset.mem_union.mp hU with hE | hM'
              · rcases Finset.mem_union.mp hE with h01 | hB1'
                · rcases Finset.mem_union.mp h01 with h0' | h1'
                  · exact h0 h0'
                  · exact h1 h1'
                · exact hB1 hB1'
              · exact hM hM'⟩
            rw [if_neg hM, dif_pos hG'e]; have hlt := (c' ⟨e, hG'e⟩).isLt; omega
  · -- hφ_cov
    intro y hyU j hj1 hju
    change j ≤ u at hju
    change j ≤ (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - 0 < j)).card + dy y + bonus y
    have hdy_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card := deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
    have hdy_b1 : 1 ≤ dy y + bonus y := by
      by_cases hdy1 : 1 ≤ dy y
      · omega
      · have hle := hUle1_deg y hyU (by change dy y ≤ 1; omega)
        change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at hle; dsimp only [bonus]; omega
    have he01_dy_b2 : 2 ≤ (E01.filter (fun e => e.2 = y)).card + dy y + bonus y := by
      by_cases hyT : y ∈ T_all
      · have hE1 := hE01_cov_Tall y hyT; omega
      · by_cases hdy2 : 2 ≤ dy y
        · omega
        · by_cases hdy1 : dy y = 1
          · have hle := hUle1_deg y hyU (by change dy y ≤ 1; omega)
            change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at hle; dsimp only [bonus]; omega
          · have hdy0 : dy y = 0 := by omega
            have hle := hUle1_deg y hyU (by change dy y ≤ 1; omega)
            change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at hle
            have hne : (LU'.filter (fun a => y ∈ a)).card ≠ u - 2 := fun h => hyT (Finset.mem_filter.mpr ⟨hyU, hdy0, h⟩)
            dsimp only [bonus]; omega
    have hE01_phi_le1 : ∀ e ∈ E01, rL e + dx e.1 - 0 ≤ 1 := fun e he => by
      dsimp only [rL]
      by_cases h0 : e ∈ E01_0
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
        have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos h0]; dsimp; omega
      · rw [if_neg h0]
        by_cases h1 : e ∈ E01_1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos h1]; dsimp; omega
        · rw [if_neg h1]
          have hB1 : e ∈ E01_B1 := by
            rcases Finset.mem_union.mp he with h01 | hB1'
            · rcases Finset.mem_union.mp h01 with h0' | h1'
              · exact (h0 h0').elim
              · exact (h1 h1').elim
            · exact hB1'
          have := (Finset.mem_filter.mp (hE01_B1_in_B1 e hB1)).2; rw [if_pos hB1]; omega
    have hG'_phi : ∀ (e : ↑G'), rL e.1 + dx e.1.1 - 0 = (c' e).val + 2 := fun e => by
      have hnotEM := (Finset.mem_sdiff.mp e.2).2
      have hnot0 : e.1 ∉ E01_0 := fun h => hnotEM (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hnot1 : e.1 ∉ E01_1 := fun h => hnotEM (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotB1 : e.1 ∉ E01_B1 := fun h => hnotEM (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotM : e.1 ∉ M_top := fun h => hnotEM (Finset.mem_union_right _ h)
      have hdx2 : dx e.1.1 ≤ 2 := hdb e.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp e.2).1).1).1
      dsimp only [rL]; rw [if_neg hnot0, if_neg hnot1, if_neg hnotB1, if_neg hnotM, dif_pos e.2]
      have hce : c' ⟨e.1, e.2⟩ = c' e := rfl
      rw [hce]; omega
    have hGy_part : (G'.filter (fun e => e.2 = y)).card + (E01.filter (fun e => e.2 = y)).card +
        (M_top.filter (fun e => e.2 = y)).card = (G.filter (fun e => e.2 = y)).card := by
      have hd1 : Disjoint (G'.filter (fun e => e.2 = y)) ((E01 ∪ M_top).filter (fun e => e.2 = y)) :=
        Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      have hd2 : Disjoint (E01.filter (fun e => e.2 = y)) (M_top.filter (fun e => e.2 = y)) :=
        Finset.disjoint_left.mpr fun e h1 h2 => Finset.disjoint_left.mp hdisj_EM (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have hEM : ((E01 ∪ M_top).filter (fun e => e.2 = y)).card =
          (E01.filter (fun e => e.2 = y)).card + (M_top.filter (fun e => e.2 = y)).card := by
        rw [Finset.filter_union, Finset.card_union_of_disjoint hd2]
      rw [add_assoc, ← hEM, ← Finset.card_union_of_disjoint hd1]
      congr 1; ext e; simp only [G', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨hG, _⟩, hy⟩ | ⟨hEM, hy⟩)
        · exact ⟨hG, hy⟩
        · exact ⟨(Finset.union_subset hE01_sub hMtop_sub) (Finset.mem_union.mpr hEM), hy⟩
      · rintro ⟨hG, hy⟩
        by_cases hEM : e ∈ E01 ∪ M_top
        · exact Or.inr ⟨Finset.mem_union.mp hEM, hy⟩
        · exact Or.inl ⟨⟨hG, fun h => hEM (Finset.mem_union.mpr h)⟩, hy⟩
    by_cases hj1' : j = 1
    · omega
    · by_cases hj2' : j = 2
      · have hsub : E01.filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - 0 < 2) := fun e he => by
          have he' := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨hE01_sub he'.1, he'.2, by have := hE01_phi_le1 e he'.1; omega⟩
        have hle := Finset.card_le_card hsub; subst hj2'; omega
      · by_cases hju' : j = u
        · have hall : G.filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - 0 < u) := fun e he => by
            have he' := Finset.mem_filter.mp he
            have hdx2 : dx e.1 ≤ 2 := hdb e.1 (Finset.mem_product.mp (Finset.mem_filter.mp he'.1).1).1
            refine Finset.mem_filter.mpr ⟨he'.1, he'.2, ?_⟩
            by_cases hE : e ∈ E01
            · have := hE01_phi_le1 e hE; omega
            · by_cases hM : e ∈ M_top
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM
                have hnot0 : ((fB0 i).1, uAt ⟨(2 * i.val + 2) % u, Nat.mod_lt _ (by omega)⟩) ∉ E01_0 :=
                  fun h => hE (Finset.mem_union_left _ (Finset.mem_union_left _ h))
                have hnot1 : ((fB0 i).1, uAt ⟨(2 * i.val + 2) % u, Nat.mod_lt _ (by omega)⟩) ∉ E01_1 :=
                  fun h => hE (Finset.mem_union_left _ (Finset.mem_union_right _ h))
                have hnotB1 : ((fB0 i).1, uAt ⟨(2 * i.val + 2) % u, Nat.mod_lt _ (by omega)⟩) ∉ E01_B1 :=
                  fun h => hE (Finset.mem_union_right _ h)
                dsimp only [rL]; rw [if_neg hnot0, if_neg hnot1, if_neg hnotB1, if_pos hM]
                have := (Finset.mem_filter.mp (fB0 i).2).2; omega
              · have hG'e : e ∈ G' := Finset.mem_sdiff.mpr ⟨he'.1, fun h => by
                  rcases Finset.mem_union.mp h with h1 | h2
                  · exact hE h1
                  · exact hM h2⟩
                have hphi := hG'_phi ⟨e, hG'e⟩; dsimp only at hphi; have hlt := (c' ⟨e, hG'e⟩).isLt; omega
          have hle := Finset.card_le_card hall; subst hju'; omega
        · -- 3 ≤ j ≤ u - 1: k := j - 2 ∈ [1 .. u - 3]
          let k := j - 2
          have hk_le : k ≤ u - 3 := by omega
          let A_E := E01.filter (fun e => e.2 = y)
          let A_G := (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < k)).image Subtype.val
          have hAG_card : A_G.card = (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < k)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          have hdisj_AG : Disjoint A_E A_G := Finset.disjoint_left.mpr fun e h1 h2 => by
            obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h2
            exact (Finset.mem_sdiff.mp z.2).2 (Finset.mem_union_left _ (Finset.mem_filter.mp h1).1)
          have hsub_j : A_E ∪ A_G ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - 0 < j) := fun e he => by
            rcases Finset.mem_union.mp he with h1 | h2
            · have h1' := Finset.mem_filter.mp h1
              exact Finset.mem_filter.mpr ⟨hE01_sub h1'.1, h1'.2, by have := hE01_phi_le1 e h1'.1; omega⟩
            · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
              have hz' := Finset.mem_filter.mp hz
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hz'.2.1, by have := hG'_phi z; omega⟩
          have hcount : (E01.filter (fun e => e.2 = y)).card + (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < k)).card ≤
              (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - 0 < j)).card := by
            have := Finset.card_le_card hsub_j
            rw [Finset.card_union_of_disjoint hdisj_AG, hAG_card] at this; exact this
          have hpref := equitable_prefix_ge G' (by omega) c' hc'_eq y k hk_le
          have hM1 := hMtop_degR y
          by_cases hd_ge : u - 3 ≤ (G'.filter (fun e => e.2 = y)).card
          · have h1 := hpref.1 hd_ge; omega
          · have h2 := hpref.2 (by omega); omega

/- ## Section 3: `t = 1` Closure (`|T_all| = C + 1`, `5 ≤ u ≤ |b|`, `D = u - 3` + 1 Slack Color) -/

/-- Closes every `D_b ≤ 2` linear space (`5 ≤ u ≤ |b|`, `|T_all| = C + 1`) via `D = u - 3`
equitable peeling on `G' \ star(x₁)` and 1 slack color `q = (3 * u) / 2` on `{a₁, e₁}` for a single
vertex `x₁ ∈ B₂` and the unique vertex `v₁ ∈ T_need`. -/
theorem color_of_T_all_eq_C_add_1 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu5 : 5 ≤ (Finset.univ \ b).card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_disj_b : ∀ e ∈ I₀, Disjoint e b)
    (hUle1_deg : ∀ y ∈ Finset.univ \ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1 →
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => y ∈ a)).card ≤ (Finset.univ \ b).card - 2)
    (hTall_eq :
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2)).card =
      2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card + 1)
    (hchang_sharp : ∀ (db q : ℕ),
      (∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ db + 1) →
      2 ≤ (Finset.univ \ b).card →
      3 * (((Finset.univ \ b).card - 3) / 2) + min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q →
      3 * (Finset.univ \ b).card - 6 + 2 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q →
      6 * (Finset.univ \ b).card - 9 + 5 * min db (((Finset.univ \ b).card - 2) / 2) < 4 * q →
      (9 * (Finset.univ \ b).card - 16 + 4 * min db (((Finset.univ \ b).card - 2) / 2) < 5 * q ∨
       3 * (Finset.univ \ b).card - 5 + 3 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q) →
      ∃ c : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) → Fin q,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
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
    (hcolor_ov :
      ∀ (cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1)),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) →
        ∀ (bonus : Fin n → ℕ),
          (∀ y ∈ Finset.univ \ b,
            ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
              (fun a => y ∈ a)).card + bonus y ≤ (Finset.univ \ b).card - 1) →
          ∀ (rL ov : Fin n × Fin n → ℕ),
            (∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
              ov e ≤
                ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                    (fun A => e.1 ∈ A.1)).image cU) ∩
                 (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                    (fun A => e.2 ∈ A.1)).image cU)).card) →
            (∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
              ov e ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card) →
            (∀ e₁ ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
              ∀ e₂ ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
                e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
            (∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
              rL e + (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card - ov e <
                (Finset.univ \ b).card) →
            (∀ y ∈ Finset.univ \ b, ∀ j : ℕ, 1 ≤ j → j ≤ (Finset.univ \ b).card →
              j ≤ (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
                    (fun e => e.2 = y ∧
                      rL e + (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                        (fun a => e.1 ∈ a)).card - ov e < j)).card +
                  (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                    (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y) →
            ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU' := LU \ I₀
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let bonus : Fin n → ℕ := fun y => (u - 1) - (LU'.filter (fun a => y ∈ a)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  let B₂ := b.filter (fun x => dx x = 2)
  let T_all := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2)
  have hu5' : 5 ≤ u := hu5
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  have hb_part : B₀.card + B₁.card + B₂.card = b.card := by
    have hd01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hd012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.mpr fun x h01 h2 => by
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
    congr 1; ext x; simp only [B₀, B₁, B₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxb
      have h2 := hdb x hxb; change dx x ≤ 2 at h2
      by_cases h0 : dx x = 0
      · exact Or.inl (Or.inl ⟨hxb, h0⟩)
      · by_cases h1 : dx x = 1
        · exact Or.inl (Or.inr ⟨hxb, h1⟩)
        · exact Or.inr ⟨hxb, by omega⟩
  have hB0_disj_B1 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  set C := 2 * B₀.card + B₁.card with hC_def
  have hTall_eq' : T_all.card = C + 1 := hTall_eq
  have hTall_le_u : T_all.card ≤ u := Finset.card_le_card (Finset.filter_subset _ _)
  have hB2_pos : 0 < B₂.card := by omega
  have hbonus : ∀ y ∈ U, (LU'.filter (fun a => y ∈ a)).card + bonus y ≤ u - 1 := fun y hyU => by
    have hle1 : (LU'.filter (fun a => y ∈ a)).card ≤ (LU.filter (fun a => y ∈ a)).card :=
      Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
    have hle2 := deg_LU_at_y_le L b hlin hyU
    change (LU.filter (fun a => y ∈ a)).card ≤ u - 1 at hle2
    dsimp only [bonus]; omega
  -- Step 1: Pick x₁ ∈ B₂, small a₁ ∈ LU', v₁ = fT[C], and disjoint e₁ ∈ LU' through v₁!
  let fB0 : Fin B₀.card ≃ B₀ := Classical.choice ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let fB1 : Fin B₁.card ≃ B₁ := Classical.choice ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let fT : Fin T_all.card ≃ T_all := Classical.choice ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨x₁, hx1B2⟩ := Finset.card_pos.mp hB2_pos
  have hx1_b : x₁ ∈ b := (Finset.mem_filter.mp hx1B2).1
  have hx1_dx : dx x₁ = 2 := (Finset.mem_filter.mp hx1B2).2
  obtain ⟨a₁, ha1_LU, hx1_a1, ha1_small⟩ := exists_small_LUb_of_B2 L b hlin hx1_b hx1_dx
  have ha1_LU' : a₁ ∈ LU' :=
    Finset.mem_sdiff.mpr ⟨ha1_LU, fun hI => Finset.disjoint_left.mp (hI₀_disj_b a₁ hI) hx1_a1 hx1_b⟩
  let v₁ : Fin n := (fT ⟨C, by omega⟩).1
  have hv1_Tall : v₁ ∈ T_all := (fT ⟨C, by omega⟩).2
  have hv1_U : v₁ ∈ U := (Finset.mem_filter.mp hv1_Tall).1
  have hv1_dy0 : dy v₁ = 0 := (Finset.mem_filter.mp hv1_Tall).2.1
  have hv1_deg : (LU'.filter (fun e => v₁ ∈ e)).card = u - 2 := (Finset.mem_filter.mp hv1_Tall).2.2
  have hv1_not_a1 : v₁ ∉ a₁ := fun h => by
    have hpos : 0 < dy v₁ := Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr ⟨ha1_LU, h, ⟨x₁, Finset.mem_inter.mpr ⟨hx1_a1, hx1_b⟩⟩⟩⟩
    omega
  -- At most (a₁ ∩ U).card ≤ u / 2 < u - 2 lines of LU' through v₁ meet a₁, so ∃ e₁ ∈ LU' disjoint from a₁!
  obtain ⟨e₁, he1_LU', hv1_e1, he1_disj_a1⟩ : ∃ e₁ ∈ LU', v₁ ∈ e₁ ∧ Disjoint e₁ a₁ := by
    let Lv := LU'.filter (fun e => v₁ ∈ e)
    let Lbad := Lv.filter (fun e => (e ∩ a₁).Nonempty)
    have hbad_le : Lbad.card ≤ (a₁ ∩ U).card := by
      have hsub_u : ∀ e ∈ Lbad, ∃ w ∈ a₁ ∩ U, w ∈ e := fun e he => by
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp he).2
        have hwe : w ∈ e := (Finset.mem_inter.mp hw).1
        have hwa : w ∈ a₁ := (Finset.mem_inter.mp hw).2
        have hw_not_b : w ∉ b := fun hwb => by
          have hLU : e ∈ LU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1
          have hpos : 0 < dy v₁ := Finset.card_pos.mpr
            ⟨e, Finset.mem_filter.mpr ⟨hLU, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2, ⟨w, Finset.mem_inter.mpr ⟨hwe, hwb⟩⟩⟩⟩
          omega
        exact ⟨w, Finset.mem_inter.mpr ⟨hwa, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_not_b⟩⟩, hwe⟩
      let pick : ↑Lbad → Fin n := fun e => Classical.choose (hsub_u e.1 e.2)
      have hpick_mem : ∀ e : ↑Lbad, pick e ∈ a₁ ∩ U := fun e => (Classical.choose_spec (hsub_u e.1 e.2)).1
      have hpick_e : ∀ e : ↑Lbad, pick e ∈ e.1 := fun e => (Classical.choose_spec (hsub_u e.1 e.2)).2
      have hpick_inj : Function.Injective pick := fun e₁ e₂ heq => by
        by_contra hne
        have hw_ne_v1 : pick e₁ ≠ v₁ := fun h => hv1_not_a1 (h ▸ (Finset.mem_inter.mp (hpick_mem e₁)).1)
        have hsub2 : ({pick e₁, v₁} : Finset (Fin n)) ⊆ e₁.1 ∩ e₂.1 := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hpick_e e₁, heq ▸ hpick_e e₂⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp e₁.2).1).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp e₂.2).1).2⟩
        have h2 := (Finset.card_pair hw_ne_v1).symm ▸ Finset.card_le_card hsub2
        have h1L : e₁.1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e₁.2).1).1).1).1).2
        have h2L : e₂.1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e₂.2).1).1).1).1).2
        have := hlin e₁.1 h1L e₂.1 h2L (fun h => hne (Subtype.ext h)); omega
      have him_sub : Lbad.attach.image pick ⊆ a₁ ∩ U := Finset.image_subset_iff.mpr fun e _ => hpick_mem e
      calc Lbad.card = Lbad.attach.card := Finset.card_attach.symm
        _ = (Lbad.attach.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
        _ ≤ (a₁ ∩ U).card := Finset.card_le_card him_sub
    have hgood_pos : 0 < (Lv \ Lbad).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      have hsmall : (a₁ ∩ U).card ≤ u / 2 := ha1_small
      change 0 < (LU'.filter (fun e => v₁ ∈ e)).card - Lbad.card; omega
    obtain ⟨e₁, he1⟩ := Finset.card_pos.mp hgood_pos
    have h1 := Finset.mem_sdiff.mp he1
    have h2 := Finset.mem_filter.mp h1.1
    refine ⟨e₁, h2.1, h2.2, Finset.disjoint_iff_inter_eq_empty.mpr ?_⟩
    by_contra hne
    exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, Finset.nonempty_iff_ne_empty.mpr hne⟩)
  -- Step 2: Color LU' with q = (3 * u) / 2 colors and recolor {a₁, e₁} ↦ q! (opaque cU)
  set q := (3 * u) / 2 with hq_def
  have hq_lt : q < n - 1 := by omega
  have hmin1 : min 1 ((u - 3) / 3) ≤ 1 := min_le_left _ _
  have hmin2 : min 1 ((u - 2) / 2) = 1 := min_eq_left (by omega)
  obtain ⟨cLU, hcLU_prop⟩ := hchang_sharp 1 q hdb (by omega)
    (by change 3 * ((u - 3) / 2) + min 1 ((u - 3) / 3) + 1 ≤ q; omega)
    (by change 3 * u - 6 + 2 * min 1 ((u - 2) / 2) < 2 * q; rw [hmin2]; omega)
    (by change 6 * u - 9 + 5 * min 1 ((u - 2) / 2) < 4 * q; rw [hmin2]; omega)
    (Or.inr (by change 3 * u - 5 + 3 * min 1 ((u - 2) / 2) < 2 * q; rw [hmin2]; omega))
  let cS : Fin (n - 1) := ⟨q, hq_lt⟩
  obtain ⟨cU, hcU_a1, hcU_e1, hcU_prop⟩ :
      ∃ cU : ↑LU' → Fin (n - 1),
        cU ⟨a₁, ha1_LU'⟩ = cS ∧ cU ⟨e₁, he1_LU'⟩ = cS ∧
        (∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) := by
    let cU : ↑LU' → Fin (n - 1) := fun A =>
      if A.1 = a₁ ∨ A.1 = e₁ then cS
      else ⟨(cLU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).val, by have := (cLU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).isLt; omega⟩
    refine ⟨cU, by dsimp [cU]; rw [if_pos (Or.inl rfl)], by dsimp [cU]; rw [if_pos (Or.inr rfl)], ?_⟩
    intro A B hne hmeet heq
    dsimp only [cU] at heq
    by_cases hA : A.1 = a₁ ∨ A.1 = e₁ <;> by_cases hB : B.1 = a₁ ∨ B.1 = e₁
    · rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
      · exact hne (Subtype.ext (hA1.trans hB1.symm))
      · obtain ⟨w, hw⟩ := hmeet
        exact Finset.disjoint_left.mp he1_disj_a1 (hB2 ▸ (Finset.mem_inter.mp hw).2) (hA1 ▸ (Finset.mem_inter.mp hw).1)
      · obtain ⟨w, hw⟩ := hmeet
        exact Finset.disjoint_left.mp he1_disj_a1 (hA2 ▸ (Finset.mem_inter.mp hw).1) (hB1 ▸ (Finset.mem_inter.mp hw).2)
      · exact hne (Subtype.ext (hA2.trans hB2.symm))
    · rw [if_pos hA, if_neg hB] at heq
      have hval := congrArg Fin.val heq; dsimp [cS] at hval
      have hlt := (cLU ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩).isLt; omega
    · rw [if_neg hA, if_pos hB] at heq
      have hval := congrArg Fin.val heq; dsimp [cS] at hval
      have hlt := (cLU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).isLt; omega
    · rw [if_neg hA, if_neg hB] at heq
      exact hcLU_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; exact this))
  -- Step 3: Build E01 (on B₀ ∪ B₁ → T_cov), M_top (on B₀ → T_all), F_ov = {(x₁, v₁)}!
  let E01_0 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, (fT ⟨2 * i.val, by omega⟩).1))
  let E01_1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, (fT ⟨2 * i.val + 1, by omega⟩).1))
  let E01_B1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₁.card)).image (fun j => ((fB1 j).1, (fT ⟨2 * B₀.card + j.val, by omega⟩).1))
  let E01 : Finset (Fin n × Fin n) := E01_0 ∪ E01_1 ∪ E01_B1
  let M_top : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, (fT ⟨2 * i.val + 2, by omega⟩).1))
  let e_ov : Fin n × Fin n := (x₁, v₁)
  let F_ov : Finset (Fin n × Fin n) := {e_ov}
  have hmem_G_T : ∀ x ∈ b, ∀ k : Fin T_all.card, (x, (fT k).1) ∈ G := fun x hxb k =>
    mem_G_of_dy_zero L b hb hlin hcov hxb (Finset.mem_filter.mp (fT k).2).1 (Finset.mem_filter.mp (fT k).2).2.1
  have hE01_sub : E01 ⊆ G := Finset.union_subset (Finset.union_subset
    (fun e he => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB0 i).2).1 _)
    (fun e he => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB0 i).2).1 _))
    (fun e he => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB1 j).2).1 _)
  have hMtop_sub : M_top ⊆ G := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hmem_G_T _ (Finset.mem_filter.mp (fB0 i).2).1 _
  have heov_G : e_ov ∈ G := hmem_G_T x₁ hx1_b ⟨C, by omega⟩
  have hFov_sub : F_ov ⊆ G := Finset.singleton_subset_iff.mpr heov_G
  have hE01_dx_le1 : ∀ e ∈ E01, dx e.1 ≤ 1 := fun e he => by
    rcases Finset.mem_union.mp he with h01 | hB1
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0; have := (Finset.mem_filter.mp (fB0 i).2).2; dsimp; omega
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; have := (Finset.mem_filter.mp (fB0 i).2).2; dsimp; omega
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1; have := (Finset.mem_filter.mp (fB1 j).2).2; dsimp; omega
  have hMtop_dx0 : ∀ e ∈ M_top, dx e.1 = 0 := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (fB0 i).2).2
  have hdisj_EM : Disjoint E01 M_top := Finset.disjoint_left.mpr fun e hE hM => by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hM
    rcases Finset.mem_union.mp hE with h01 | hB1
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
        have hik : k = i := fB0.injective (Subtype.ext (congrArg Prod.fst hk))
        have hidx := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd hk))); dsimp at hidx; subst hik; omega
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        have hik : k = i := fB0.injective (Subtype.ext (congrArg Prod.fst hk))
        have hidx := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd hk))); dsimp at hidx; subst hik; omega
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
      have h1 : (fB0 k).1 = (fB1 j).1 := congrArg Prod.fst hk
      exact Finset.disjoint_left.mp hB0_disj_B1 (h1 ▸ (fB0 k).2) (fB1 j).2
  have hdisj_EF : Disjoint E01 F_ov := Finset.disjoint_left.mpr fun e hE hF => by
    rw [Finset.mem_singleton.mp hF] at hE; have := hE01_dx_le1 e_ov hE; dsimp [e_ov] at this; omega
  have hdisj_MF : Disjoint M_top F_ov := Finset.disjoint_left.mpr fun e hM hF => by
    rw [Finset.mem_singleton.mp hF] at hM; have := hMtop_dx0 e_ov hM; dsimp [e_ov] at this; omega
  have hMtop_degR : ∀ y : Fin n, (M_top.filter (fun e => e.2 = y)).card ≤ 1 := by
    intro y; refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
    have hidx := congrArg Fin.val (fT.injective (Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)))
    dsimp at hidx; have : i₁ = i₂ := Fin.ext (by omega); rw [this]
  have hMtop_zero_outside : ∀ y : Fin n, y ∉ T_all → (M_top.filter (fun e => e.2 = y)).card = 0 := fun y hynT => by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
    exact hynT ((Finset.mem_filter.mp he).2 ▸ (fT ⟨2 * i.val + 2, by omega⟩).2)
  have hEF_degR_eq1_Tall : ∀ y ∈ T_all, ((E01 ∪ F_ov).filter (fun e => e.2 = y)).card = 1 := by
    intro y hyT
    let k := fT.symm ⟨y, hyT⟩
    have hfk : (fT k).1 = y := congrArg Subtype.val (fT.apply_symm_apply ⟨y, hyT⟩)
    have hle1 : ((E01 ∪ F_ov).filter (fun e => e.2 = y)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
      have hidx_of : ∀ e ∈ (E01 ∪ F_ov).filter (fun e => e.2 = y),
          ∃ m : Fin T_all.card, (fT m).1 = y ∧
            ((∃ i : Fin B₀.card, e = ((fB0 i).1, y) ∧ m.val = 2 * i.val) ∨
             (∃ i : Fin B₀.card, e = ((fB0 i).1, y) ∧ m.val = 2 * i.val + 1) ∨
             (∃ j : Fin B₁.card, e = ((fB1 j).1, y) ∧ m.val = 2 * B₀.card + j.val) ∨
             (e = (x₁, y) ∧ m.val = C)) := by
        intro e he
        have hy : e.2 = y := (Finset.mem_filter.mp he).2
        rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with hE | hF
        · rcases Finset.mem_union.mp hE with h01 | hB1
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
              exact ⟨⟨2 * i.val, by omega⟩, hy, Or.inl ⟨i, Prod.ext rfl hy, rfl⟩⟩
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
              exact ⟨⟨2 * i.val + 1, by omega⟩, hy, Or.inr (Or.inl ⟨i, Prod.ext rfl hy, rfl⟩)⟩
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
            exact ⟨⟨2 * B₀.card + j.val, by omega⟩, hy, Or.inr (Or.inr (Or.inl ⟨j, Prod.ext rfl hy, rfl⟩))⟩
        · rw [Finset.mem_singleton.mp hF] at hy ⊢
          exact ⟨⟨C, by omega⟩, hy, Or.inr (Or.inr (Or.inr ⟨Prod.ext rfl hy, rfl⟩))⟩
      obtain ⟨m₁, hm1y, hc1⟩ := hidx_of e₁ h₁
      obtain ⟨m₂, hm2y, hc2⟩ := hidx_of e₂ h₂
      have hm12 : m₁.val = m₂.val := congrArg Fin.val (fT.injective (Subtype.ext (hm1y.trans hm2y.symm)))
      rcases hc1 with ⟨i₁, rfl, h1v⟩ | ⟨i₁, rfl, h1v⟩ | ⟨j₁, rfl, h1v⟩ | ⟨rfl, h1v⟩ <;>
      rcases hc2 with ⟨i₂, rfl, h2v⟩ | ⟨i₂, rfl, h2v⟩ | ⟨j₂, rfl, h2v⟩ | ⟨rfl, h2v⟩
      · have : i₁ = i₂ := Fin.ext (by omega); rw [this]
      · omega
      · have := i₁.isLt; omega
      · have := i₁.isLt; omega
      · omega
      · have : i₁ = i₂ := Fin.ext (by omega); rw [this]
      · have := i₁.isLt; omega
      · have := i₁.isLt; omega
      · have := i₂.isLt; omega
      · have := i₂.isLt; omega
      · have : j₁ = j₂ := Fin.ext (by omega); rw [this]
      · have := j₁.isLt; omega
      · have := i₂.isLt; omega
      · have := i₂.isLt; omega
      · have := j₂.isLt; omega
      · rfl
    have hge1 : 1 ≤ ((E01 ∪ F_ov).filter (fun e => e.2 = y)).card := by
      by_cases hkC : k.val = C
      · have hy_v1 : v₁ = y := (congrArg (fun m => (fT m).1) (Fin.ext hkC.symm : ⟨C, by omega⟩ = k)).trans hfk
        exact Finset.card_pos.mpr ⟨e_ov, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), hy_v1⟩⟩
      · by_cases hk2 : k.val < 2 * B₀.card
        · by_cases hpar : k.val % 2 = 0
          · let i : Fin B₀.card := ⟨k.val / 2, by omega⟩
            have heq : (⟨2 * i.val, by omega⟩ : Fin T_all.card) = k := Fin.ext (by dsimp [i]; omega)
            exact Finset.card_pos.mpr ⟨((fB0 i).1, y), Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [heq, hfk]⟩))), rfl⟩⟩
          · let i : Fin B₀.card := ⟨k.val / 2, by omega⟩
            have heq : (⟨2 * i.val + 1, by omega⟩ : Fin T_all.card) = k := Fin.ext (by dsimp [i]; omega)
            exact Finset.card_pos.mpr ⟨((fB0 i).1, y), Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [heq, hfk]⟩))), rfl⟩⟩
        · let j : Fin B₁.card := ⟨k.val - 2 * B₀.card, by have := k.isLt; omega⟩
          have heq : (⟨2 * B₀.card + j.val, by omega⟩ : Fin T_all.card) = k := Fin.ext (by dsimp [j]; omega)
          exact Finset.card_pos.mpr ⟨((fB1 j).1, y), Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [heq, hfk]⟩)), rfl⟩⟩
    omega
  -- Step 4: Equitable (u - 3)-coloring of G'' := (G \ (E01 ∪ M_top ∪ F_ov)).filter (e.1 ≠ x₁),
  -- and distinct ranks {1 .. deg ≤ u - 5} on G'_x1 := (G \ (E01 ∪ M_top ∪ F_ov)).filter (e.1 = x₁)!
  let G' : Finset (Fin n × Fin n) := G \ (E01 ∪ M_top ∪ F_ov)
  let G'' : Finset (Fin n × Fin n) := G'.filter (fun e => e.1 ≠ x₁)
  let G'_x1 : Finset (Fin n × Fin n) := G'.filter (fun e => e.1 = x₁)
  have hG'x1_card : G'_x1.card ≤ u - 5 := by
    have hdegG := deg_G_add_two_mul_deg_LU_le L b hlin hx1_b
    change (G.filter (fun p => p.1 = x₁)).card + 2 * dx x₁ ≤ u at hdegG
    have hsub : G'_x1 ⊆ (G.filter (fun e => e.1 = x₁)).erase e_ov := fun e he => by
      have he' := Finset.mem_filter.mp he
      have hne : e ≠ e_ov := fun h => (Finset.mem_sdiff.mp he'.1).2 (Finset.mem_union_right _ (h ▸ Finset.mem_singleton_self _))
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he'.1).1, he'.2⟩⟩
    have hle := Finset.card_le_card hsub
    have heov_mem : e_ov ∈ G.filter (fun e => e.1 = x₁) := Finset.mem_filter.mpr ⟨heov_G, rfl⟩
    rw [Finset.card_erase_of_mem heov_mem] at hle; omega
  have hG''_L : ∀ x : Fin n, (G''.filter (fun e => e.1 = x)).card ≤ u - 3 := by
    intro x
    by_cases hx_eq : x = x₁
    · have hemp : G''.filter (fun e => e.1 = x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 ((Finset.mem_filter.mp he).2.trans hx_eq)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hle_G' : (G''.filter (fun e => e.1 = x)).card ≤ (G'.filter (fun e => e.1 = x)).card :=
        Finset.card_le_card fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
      by_cases hxb : x ∈ b
      · have hdegG := deg_G_add_two_mul_deg_LU_le L b hlin hxb
        change (G.filter (fun p => p.1 = x)).card + 2 * dx x ≤ u at hdegG
        have hpart : (G'.filter (fun e => e.1 = x)).card +
            ((E01 ∪ M_top ∪ F_ov).filter (fun e => e.1 = x)).card = (G.filter (fun e => e.1 = x)).card := by
          have hd : Disjoint (G'.filter (fun e => e.1 = x)) ((E01 ∪ M_top ∪ F_ov).filter (fun e => e.1 = x)) :=
            Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext e; simp only [G', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨hG, _⟩, hx⟩ | ⟨hU, hx⟩)
            · exact ⟨hG, hx⟩
            · exact ⟨(Finset.union_subset (Finset.union_subset hE01_sub hMtop_sub) hFov_sub) (by
                rcases hU with (h | h) | h
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
                · exact Finset.mem_union_right _ h), hx⟩
          · rintro ⟨hG, hx⟩
            by_cases hU : e ∈ E01 ∪ M_top ∪ F_ov
            · exact Or.inr ⟨by simp only [Finset.mem_union] at hU; exact hU, hx⟩
            · exact Or.inl ⟨⟨hG, by simp only [Finset.mem_union] at hU; exact hU⟩, hx⟩
        by_cases hdx0 : dx x = 0
        · have hx0 : x ∈ B₀ := Finset.mem_filter.mpr ⟨hxb, hdx0⟩
          let i0 := fB0.symm ⟨x, hx0⟩
          have hfx : (fB0 i0).1 = x := congrArg Subtype.val (fB0.apply_symm_apply ⟨x, hx0⟩)
          have he0 : (x, (fT ⟨2 * i0.val, by omega⟩).1) ∈ (E01 ∪ M_top ∪ F_ov).filter (fun e => e.1 = x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩)))), rfl⟩
          have he1 : (x, (fT ⟨2 * i0.val + 1, by omega⟩).1) ∈ (E01 ∪ M_top ∪ F_ov).filter (fun e => e.1 = x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩)))), rfl⟩
          have hm1 : (x, (fT ⟨2 * i0.val + 2, by omega⟩).1) ∈ (E01 ∪ M_top ∪ F_ov).filter (fun e => e.1 = x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hfx]⟩)), rfl⟩
          have hne01 : ((x, (fT ⟨2 * i0.val, by omega⟩).1) : Fin n × Fin n) ≠ (x, (fT ⟨2 * i0.val + 1, by omega⟩).1) := fun h => by
            have := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd h))); dsimp at this; omega
          have hne0m : ((x, (fT ⟨2 * i0.val, by omega⟩).1) : Fin n × Fin n) ≠ (x, (fT ⟨2 * i0.val + 2, by omega⟩).1) := fun h => by
            have := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd h))); dsimp at this; omega
          have hne1m : ((x, (fT ⟨2 * i0.val + 1, by omega⟩).1) : Fin n × Fin n) ≠ (x, (fT ⟨2 * i0.val + 2, by omega⟩).1) := fun h => by
            have := congrArg Fin.val (fT.injective (Subtype.ext (congrArg Prod.snd h))); dsimp at this; omega
          have hsub3 : ({(x, (fT ⟨2 * i0.val, by omega⟩).1), (x, (fT ⟨2 * i0.val + 1, by omega⟩).1),
              (x, (fT ⟨2 * i0.val + 2, by omega⟩).1)} : Finset (Fin n × Fin n)) ⊆
              (E01 ∪ M_top ∪ F_ov).filter (fun e => e.1 = x) := fun e he => by
            rcases Finset.mem_insert.mp he with rfl | h2
            · exact he0
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact he1
              · rw [Finset.mem_singleton.mp h3]; exact hm1
          have h3 : 3 ≤ ((E01 ∪ M_top ∪ F_ov).filter (fun e => e.1 = x)).card := by
            have := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hne01, hne0m]), Finset.card_pair hne1m] at this; exact this
          omega
        · by_cases hdx1 : dx x = 1
          · have hx1 : x ∈ B₁ := Finset.mem_filter.mpr ⟨hxb, hdx1⟩
            let j0 := fB1.symm ⟨x, hx1⟩
            have hfx : (fB1 j0).1 = x := congrArg Subtype.val (fB1.apply_symm_apply ⟨x, hx1⟩)
            have hge1 : 1 ≤ ((E01 ∪ M_top ∪ F_ov).filter (fun e => e.1 = x)).card :=
              Finset.card_pos.mpr ⟨(x, (fT ⟨2 * B₀.card + j0.val, by omega⟩).1),
                Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, by rw [hfx]⟩))), rfl⟩⟩
            omega
          · omega
      · have hemp : G'.filter (fun e => e.1 = x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
          hxb ((Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1)
        rw [hemp, Finset.card_empty] at hle_G'; omega
  obtain ⟨c'', hc''_L, hc''_eq⟩ := hveq G'' (u - 3) (by omega) hG''_L
  let fx1 : Fin G'_x1.card ≃ G'_x1 := Classical.choice ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  -- Step 5: Define rL and ov (1 on e_ov, 0 elsewhere) and invoke hcolor_ov!
  let rL : Fin n × Fin n → ℕ := fun e =>
    if e ∈ E01_0 then 0
    else if e ∈ E01_1 then 1
    else if e ∈ E01_B1 then 0
    else if e ∈ M_top then u - 1
    else if e = e_ov then 0
    else if h1 : e ∈ G'_x1 then 1 + (fx1.symm ⟨e, h1⟩).val
    else if h2 : e ∈ G'' then (c'' ⟨e, h2⟩).val + (2 - dx e.1)
    else 0
  let ov : Fin n × Fin n → ℕ := fun e => if e = e_ov then 1 else 0
  refine hcolor_ov cU hcU_prop bonus hbonus rL ov ?_ ?_ ?_ ?_ ?_
  · -- hov_le_inter
    intro e _
    dsimp only [ov]; split_ifs with he
    · subst he
      refine Finset.card_pos.mpr ⟨cS, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨⟨a₁, ha1_LU'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx1_a1⟩, hcU_a1⟩
      · exact Finset.mem_image.mpr ⟨⟨e₁, he1_LU'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv1_e1⟩, hcU_e1⟩
    · exact Nat.zero_le _
  · -- hov_le_dx
    intro e _
    dsimp only [ov]; split_ifs with he
    · subst he; change 1 ≤ dx x₁; omega
    · exact Nat.zero_le _
  · -- hrL_inj
    intro e₁ h₁ e₂ h₂ hne h1eq heq
    have hE0_dx : ∀ e ∈ E01_0, dx e.1 = 0 := fun e he => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (fB0 i).2).2
    have hE1_dx : ∀ e ∈ E01_1, dx e.1 = 0 := fun e he => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (fB0 i).2).2
    have hEB1_dx : ∀ e ∈ E01_B1, dx e.1 = 1 := fun e he => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (fB1 j).2).2
    have hM_dx : ∀ e ∈ M_top, dx e.1 = 0 := fun e he => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (fB0 i).2).2
    have hG'_of : ∀ e ∈ G, e ∉ E01_0 → e ∉ E01_1 → e ∉ E01_B1 → e ∉ M_top → e ≠ e_ov → e ∈ G' := fun e he h0 h1 hB1 hM hF =>
      Finset.mem_sdiff.mpr ⟨he, fun hU => by
        rcases Finset.mem_union.mp hU with hEM | hF'
        · rcases Finset.mem_union.mp hEM with hE | hM'
          · rcases Finset.mem_union.mp hE with h01 | hB1'
            · rcases Finset.mem_union.mp h01 with h0' | h1'
              · exact h0 h0'
              · exact h1 h1'
            · exact hB1 hB1'
          · exact hM hM'
        · exact hF (Finset.mem_singleton.mp hF')⟩
    dsimp only [rL] at heq
    by_cases h10 : e₁ ∈ E01_0 <;> by_cases h20 : e₂ ∈ E01_0
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h10; obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h20
      have : i₁ = i₂ := fB0.injective (Subtype.ext h1eq); subst this; exact hne rfl
    · rw [if_pos h10, if_neg h20] at heq
      have hdx0 : dx e₂.1 = 0 := h1eq ▸ hE0_dx e₁ h10
      by_cases h21 : e₂ ∈ E01_1
      · rw [if_pos h21] at heq; omega
      · rw [if_neg h21] at heq
        by_cases h2B1 : e₂ ∈ E01_B1
        · have := hEB1_dx e₂ h2B1; omega
        · rw [if_neg h2B1] at heq
          by_cases h2M : e₂ ∈ M_top
          · rw [if_pos h2M] at heq; omega
          · rw [if_neg h2M] at heq
            by_cases h2F : e₂ = e_ov
            · rw [h2F] at hdx0; dsimp [e_ov] at hdx0; omega
            · have hG'2 := hG'_of e₂ h₂ h20 h21 h2B1 h2M h2F
              have hne_x1 : e₂.1 ≠ x₁ := fun h => by rw [h] at hdx0; omega
              have hnot_x1 : e₂ ∉ G'_x1 := fun h => hne_x1 (Finset.mem_filter.mp h).2
              have hG''2 : e₂ ∈ G'' := Finset.mem_filter.mpr ⟨hG'2, hne_x1⟩
              rw [if_neg h2F, dif_neg hnot_x1, dif_pos hG''2] at heq; omega
    · rw [if_neg h10, if_pos h20] at heq
      have hdx0 : dx e₁.1 = 0 := h1eq.symm ▸ hE0_dx e₂ h20
      by_cases h11 : e₁ ∈ E01_1
      · rw [if_pos h11] at heq; omega
      · rw [if_neg h11] at heq
        by_cases h1B1 : e₁ ∈ E01_B1
        · have := hEB1_dx e₁ h1B1; omega
        · rw [if_neg h1B1] at heq
          by_cases h1M : e₁ ∈ M_top
          · rw [if_pos h1M] at heq; omega
          · rw [if_neg h1M] at heq
            by_cases h1F : e₁ = e_ov
            · rw [h1F] at hdx0; dsimp [e_ov] at hdx0; omega
            · have hG'1 := hG'_of e₁ h₁ h10 h11 h1B1 h1M h1F
              have hne_x1 : e₁.1 ≠ x₁ := fun h => by rw [h] at hdx0; omega
              have hnot_x1 : e₁ ∉ G'_x1 := fun h => hne_x1 (Finset.mem_filter.mp h).2
              have hG''1 : e₁ ∈ G'' := Finset.mem_filter.mpr ⟨hG'1, hne_x1⟩
              rw [if_neg h1F, dif_neg hnot_x1, dif_pos hG''1] at heq; omega
    · rw [if_neg h10, if_neg h20] at heq
      by_cases h11 : e₁ ∈ E01_1 <;> by_cases h21 : e₂ ∈ E01_1
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h11; obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h21
        have : i₁ = i₂ := fB0.injective (Subtype.ext h1eq); subst this; exact hne rfl
      · rw [if_pos h11, if_neg h21] at heq
        have hdx0 : dx e₂.1 = 0 := h1eq ▸ hE1_dx e₁ h11
        by_cases h2B1 : e₂ ∈ E01_B1
        · have := hEB1_dx e₂ h2B1; omega
        · rw [if_neg h2B1] at heq
          by_cases h2M : e₂ ∈ M_top
          · rw [if_pos h2M] at heq; omega
          · rw [if_neg h2M] at heq
            by_cases h2F : e₂ = e_ov
            · rw [h2F] at hdx0; dsimp [e_ov] at hdx0; omega
            · have hG'2 := hG'_of e₂ h₂ h20 h21 h2B1 h2M h2F
              have hne_x1 : e₂.1 ≠ x₁ := fun h => by rw [h] at hdx0; omega
              have hnot_x1 : e₂ ∉ G'_x1 := fun h => hne_x1 (Finset.mem_filter.mp h).2
              have hG''2 : e₂ ∈ G'' := Finset.mem_filter.mpr ⟨hG'2, hne_x1⟩
              rw [if_neg h2F, dif_neg hnot_x1, dif_pos hG''2] at heq; omega
      · rw [if_neg h11, if_pos h21] at heq
        have hdx0 : dx e₁.1 = 0 := h1eq.symm ▸ hE1_dx e₂ h21
        by_cases h1B1 : e₁ ∈ E01_B1
        · have := hEB1_dx e₁ h1B1; omega
        · rw [if_neg h1B1] at heq
          by_cases h1M : e₁ ∈ M_top
          · rw [if_pos h1M] at heq; omega
          · rw [if_neg h1M] at heq
            by_cases h1F : e₁ = e_ov
            · rw [h1F] at hdx0; dsimp [e_ov] at hdx0; omega
            · have hG'1 := hG'_of e₁ h₁ h10 h11 h1B1 h1M h1F
              have hne_x1 : e₁.1 ≠ x₁ := fun h => by rw [h] at hdx0; omega
              have hnot_x1 : e₁ ∉ G'_x1 := fun h => hne_x1 (Finset.mem_filter.mp h).2
              have hG''1 : e₁ ∈ G'' := Finset.mem_filter.mpr ⟨hG'1, hne_x1⟩
              rw [if_neg h1F, dif_neg hnot_x1, dif_pos hG''1] at heq; omega
      · rw [if_neg h11, if_neg h21] at heq
        by_cases h1B1 : e₁ ∈ E01_B1 <;> by_cases h2B1 : e₂ ∈ E01_B1
        · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1B1; obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h2B1
          have : j₁ = j₂ := fB1.injective (Subtype.ext h1eq); subst this; exact hne rfl
        · rw [if_pos h1B1, if_neg h2B1] at heq
          have hdx1 : dx e₂.1 = 1 := h1eq ▸ hEB1_dx e₁ h1B1
          by_cases h2M : e₂ ∈ M_top
          · have := hM_dx e₂ h2M; omega
          · rw [if_neg h2M] at heq
            by_cases h2F : e₂ = e_ov
            · rw [h2F] at hdx1; dsimp [e_ov] at hdx1; omega
            · have hG'2 := hG'_of e₂ h₂ h20 h21 h2B1 h2M h2F
              have hne_x1 : e₂.1 ≠ x₁ := fun h => by rw [h] at hdx1; omega
              have hnot_x1 : e₂ ∉ G'_x1 := fun h => hne_x1 (Finset.mem_filter.mp h).2
              have hG''2 : e₂ ∈ G'' := Finset.mem_filter.mpr ⟨hG'2, hne_x1⟩
              rw [if_neg h2F, dif_neg hnot_x1, dif_pos hG''2] at heq; omega
        · rw [if_neg h1B1, if_pos h2B1] at heq
          have hdx1 : dx e₁.1 = 1 := h1eq.symm ▸ hEB1_dx e₂ h2B1
          by_cases h1M : e₁ ∈ M_top
          · have := hM_dx e₁ h1M; omega
          · rw [if_neg h1M] at heq
            by_cases h1F : e₁ = e_ov
            · rw [h1F] at hdx1; dsimp [e_ov] at hdx1; omega
            · have hG'1 := hG'_of e₁ h₁ h10 h11 h1B1 h1M h1F
              have hne_x1 : e₁.1 ≠ x₁ := fun h => by rw [h] at hdx1; omega
              have hnot_x1 : e₁ ∉ G'_x1 := fun h => hne_x1 (Finset.mem_filter.mp h).2
              have hG''1 : e₁ ∈ G'' := Finset.mem_filter.mpr ⟨hG'1, hne_x1⟩
              rw [if_neg h1F, dif_neg hnot_x1, dif_pos hG''1] at heq; omega
        · rw [if_neg h1B1, if_neg h2B1] at heq
          by_cases h1M : e₁ ∈ M_top <;> by_cases h2M : e₂ ∈ M_top
          · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1M; obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2M
            have : i₁ = i₂ := fB0.injective (Subtype.ext h1eq); subst this; exact hne rfl
          · rw [if_pos h1M, if_neg h2M] at heq
            have hdx0 : dx e₂.1 = 0 := h1eq ▸ hM_dx e₁ h1M
            by_cases h2F : e₂ = e_ov
            · rw [h2F] at hdx0; dsimp [e_ov] at hdx0; omega
            · have hG'2 := hG'_of e₂ h₂ h20 h21 h2B1 h2M h2F
              have hne_x1 : e₂.1 ≠ x₁ := fun h => by rw [h] at hdx0; omega
              have hnot_x1 : e₂ ∉ G'_x1 := fun h => hne_x1 (Finset.mem_filter.mp h).2
              have hG''2 : e₂ ∈ G'' := Finset.mem_filter.mpr ⟨hG'2, hne_x1⟩
              rw [if_neg h2F, dif_neg hnot_x1, dif_pos hG''2] at heq
              have hlt := (c'' ⟨e₂, hG''2⟩).isLt; omega
          · rw [if_neg h1M, if_pos h2M] at heq
            have hdx0 : dx e₁.1 = 0 := h1eq.symm ▸ hM_dx e₂ h2M
            by_cases h1F : e₁ = e_ov
            · rw [h1F] at hdx0; dsimp [e_ov] at hdx0; omega
            · have hG'1 := hG'_of e₁ h₁ h10 h11 h1B1 h1M h1F
              have hne_x1 : e₁.1 ≠ x₁ := fun h => by rw [h] at hdx0; omega
              have hnot_x1 : e₁ ∉ G'_x1 := fun h => hne_x1 (Finset.mem_filter.mp h).2
              have hG''1 : e₁ ∈ G'' := Finset.mem_filter.mpr ⟨hG'1, hne_x1⟩
              rw [if_neg h1F, dif_neg hnot_x1, dif_pos hG''1] at heq
              have hlt := (c'' ⟨e₁, hG''1⟩).isLt; omega
          · rw [if_neg h1M, if_neg h2M] at heq
            by_cases h1F : e₁ = e_ov <;> by_cases h2F : e₂ = e_ov
            · exact hne (h1F.trans h2F.symm)
            · have hG'2 := hG'_of e₂ h₂ h20 h21 h2B1 h2M h2F
              have hx2_eq : e₂.1 = x₁ := h1eq.symm.trans (h1F ▸ rfl)
              have h2x1 : e₂ ∈ G'_x1 := Finset.mem_filter.mpr ⟨hG'2, hx2_eq⟩
              rw [if_pos h1F, if_neg h2F, dif_pos h2x1] at heq; omega
            · have hG'1 := hG'_of e₁ h₁ h10 h11 h1B1 h1M h1F
              have hx1_eq : e₁.1 = x₁ := h1eq.trans (h2F ▸ rfl)
              have h1x1 : e₁ ∈ G'_x1 := Finset.mem_filter.mpr ⟨hG'1, hx1_eq⟩
              rw [if_neg h1F, dif_pos h1x1, if_pos h2F] at heq; omega
            · have hG'1 := hG'_of e₁ h₁ h10 h11 h1B1 h1M h1F
              have hG'2 := hG'_of e₂ h₂ h20 h21 h2B1 h2M h2F
              rw [if_neg h1F, if_neg h2F] at heq
              by_cases hx : e₁.1 = x₁
              · have h1x1 : e₁ ∈ G'_x1 := Finset.mem_filter.mpr ⟨hG'1, hx⟩
                have h2x1 : e₂ ∈ G'_x1 := Finset.mem_filter.mpr ⟨hG'2, h1eq.symm.trans hx⟩
                rw [dif_pos h1x1, dif_pos h2x1] at heq
                have hsym : fx1.symm ⟨e₁, h1x1⟩ = fx1.symm ⟨e₂, h2x1⟩ := Fin.ext (by omega)
                exact hne (Subtype.mk.inj (fx1.symm.injective hsym))
              · have hnot1 : e₁ ∉ G'_x1 := fun h => hx (Finset.mem_filter.mp h).2
                have hnot2 : e₂ ∉ G'_x1 := fun h => hx (h1eq.trans (Finset.mem_filter.mp h).2)
                have hG''1 : e₁ ∈ G'' := Finset.mem_filter.mpr ⟨hG'1, hx⟩
                have hG''2 : e₂ ∈ G'' := Finset.mem_filter.mpr ⟨hG'2, fun h => hx (h1eq.trans h)⟩
                rw [dif_neg hnot1, dif_pos hG''1, dif_neg hnot2, dif_pos hG''2, h1eq] at heq
                exact hc''_L ⟨e₁, hG''1⟩ ⟨e₂, hG''2⟩ (fun h => hne (Subtype.mk.inj h)) h1eq (Fin.ext (by omega))
  · -- hφ_lt
    intro e he
    have hdx2 : dx e.1 ≤ 2 := hdb e.1 (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    change rL e + dx e.1 - ov e < u
    dsimp only [rL, ov]
    by_cases h0 : e ∈ E01_0
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
      have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos h0]; omega
    · rw [if_neg h0]
      by_cases h1 : e ∈ E01_1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos h1]; omega
      · rw [if_neg h1]
        by_cases hB1 : e ∈ E01_B1
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1
          have := (Finset.mem_filter.mp (fB1 j).2).2; rw [if_pos hB1]; omega
        · rw [if_neg hB1]
          by_cases hM : e ∈ M_top
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM
            have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos hM]; dsimp; omega
          · rw [if_neg hM]
            by_cases hF : e = e_ov
            · rw [if_pos hF, if_pos hF]; subst hF; dsimp [e_ov]; omega
            · have hG'e : e ∈ G' := Finset.mem_sdiff.mpr ⟨he, fun hU => by
                rcases Finset.mem_union.mp hU with hEM | hF'
                · rcases Finset.mem_union.mp hEM with hE | hM'
                  · rcases Finset.mem_union.mp hE with h01 | hB1'
                    · rcases Finset.mem_union.mp h01 with h0' | h1'
                      · exact h0 h0'
                      · exact h1 h1'
                    · exact hB1 hB1'
                  · exact hM hM'
                · exact hF (Finset.mem_singleton.mp hF')⟩
              rw [if_neg hF, if_neg hF]
              by_cases hx : e.1 = x₁
              · have hx1m : e ∈ G'_x1 := Finset.mem_filter.mpr ⟨hG'e, hx⟩
                rw [dif_pos hx1m]; have hlt := (fx1.symm ⟨e, hx1m⟩).isLt; omega
              · have hnot : e ∉ G'_x1 := fun h => hx (Finset.mem_filter.mp h).2
                have hG''e : e ∈ G'' := Finset.mem_filter.mpr ⟨hG'e, hx⟩
                rw [dif_neg hnot, dif_pos hG''e]; have hlt := (c'' ⟨e, hG''e⟩).isLt; omega
  · -- hφ_cov
    intro y hyU j hj1 hju
    change j ≤ u at hju
    change j ≤ (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card + dy y + bonus y
    have hdy_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card := deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
    have hdy_b1 : 1 ≤ dy y + bonus y := by
      by_cases hdy1 : 1 ≤ dy y
      · omega
      · have hle := hUle1_deg y hyU (by change dy y ≤ 1; omega)
        change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at hle; dsimp only [bonus]; omega
    have hEF_dy_b2 : 2 ≤ ((E01 ∪ F_ov).filter (fun e => e.2 = y)).card + dy y + bonus y := by
      by_cases hyT : y ∈ T_all
      · have := hEF_degR_eq1_Tall y hyT; omega
      · by_cases hdy2 : 2 ≤ dy y
        · omega
        · by_cases hdy1 : dy y = 1
          · have hle := hUle1_deg y hyU (by change dy y ≤ 1; omega)
            change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at hle; dsimp only [bonus]; omega
          · have hdy0 : dy y = 0 := by omega
            have hle := hUle1_deg y hyU (by change dy y ≤ 1; omega)
            change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at hle
            have hne : (LU'.filter (fun a => y ∈ a)).card ≠ u - 2 := fun h => hyT (Finset.mem_filter.mpr ⟨hyU, hdy0, h⟩)
            dsimp only [bonus]; omega
    have hEF_phi_le1 : ∀ e ∈ E01 ∪ F_ov, rL e + dx e.1 - ov e ≤ 1 := fun e he => by
      dsimp only [rL, ov]
      rcases Finset.mem_union.mp he with hE | hF
      · have hneF : e ≠ e_ov := fun h => Finset.disjoint_left.mp hdisj_EF hE (h ▸ Finset.mem_singleton_self _)
        rw [if_neg hneF]
        by_cases h0 : e ∈ E01_0
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0; have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos h0]; dsimp; omega
        · rw [if_neg h0]
          by_cases h1 : e ∈ E01_1
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; have := (Finset.mem_filter.mp (fB0 i).2).2; rw [if_pos h1]; dsimp; omega
          · rw [if_neg h1]
            have hB1 : e ∈ E01_B1 := by
              rcases Finset.mem_union.mp hE with h01 | hB1'
              · rcases Finset.mem_union.mp h01 with h0' | h1'
                · exact (h0 h0').elim
                · exact (h1 h1').elim
              · exact hB1'
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB1; have := (Finset.mem_filter.mp (fB1 j).2).2; rw [if_pos hB1]; dsimp; omega
      · have heq : e = e_ov := Finset.mem_singleton.mp hF
        have hnotE : e ∉ E01 := fun h => Finset.disjoint_left.mp hdisj_EF h hF
        have hnotM : e ∉ M_top := fun h => Finset.disjoint_left.mp hdisj_MF h hF
        have hnot0 : e ∉ E01_0 := fun h => hnotE (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hnot1 : e ∉ E01_1 := fun h => hnotE (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hnotB1 : e ∉ E01_B1 := fun h => hnotE (Finset.mem_union_right _ h)
        rw [if_neg hnot0, if_neg hnot1, if_neg hnotB1, if_neg hnotM, if_pos heq, if_pos heq]
        subst heq; dsimp [e_ov]; omega
    have hG''_phi : ∀ (e : ↑G''), rL e.1 + dx e.1.1 - ov e.1 = (c'' e).val + 2 := fun e => by
      have hG'e : e.1 ∈ G' := (Finset.mem_filter.mp e.2).1
      have hne_x1 : e.1.1 ≠ x₁ := (Finset.mem_filter.mp e.2).2
      have hnotU := (Finset.mem_sdiff.mp hG'e).2
      have hnot0 : e.1 ∉ E01_0 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
      have hnot1 : e.1 ∉ E01_1 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
      have hnotB1 : e.1 ∉ E01_B1 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotM : e.1 ∉ M_top := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotF : e.1 ≠ e_ov := fun h => hnotU (Finset.mem_union_right _ (h ▸ Finset.mem_singleton_self _))
      have hnotx1 : e.1 ∉ G'_x1 := fun h => hne_x1 (Finset.mem_filter.mp h).2
      have hdx2 : dx e.1.1 ≤ 2 := hdb e.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hG'e).1).1).1
      dsimp only [rL, ov]
      rw [if_neg hnot0, if_neg hnot1, if_neg hnotB1, if_neg hnotM, if_neg hnotF, if_neg hnotF, dif_neg hnotx1, dif_pos e.2]
      have hce : c'' ⟨e.1, e.2⟩ = c'' e := rfl
      rw [hce]; omega
    have hGx1_phi_le : ∀ e ∈ G'_x1, rL e + dx e.1 - ov e ≤ u - 3 := fun e he => by
      have hG'e : e ∈ G' := (Finset.mem_filter.mp he).1
      have hx_eq : e.1 = x₁ := (Finset.mem_filter.mp he).2
      have hnotU := (Finset.mem_sdiff.mp hG'e).2
      have hnot0 : e ∉ E01_0 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
      have hnot1 : e ∉ E01_1 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
      have hnotB1 : e ∉ E01_B1 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotM : e ∉ M_top := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotF : e ≠ e_ov := fun h => hnotU (Finset.mem_union_right _ (h ▸ Finset.mem_singleton_self _))
      dsimp only [rL, ov]
      rw [if_neg hnot0, if_neg hnot1, if_neg hnotB1, if_neg hnotM, if_neg hnotF, if_neg hnotF, dif_pos he]
      have hlt := (fx1.symm ⟨e, he⟩).isLt; rw [hx_eq]; omega
    have hpx1_le1 : (G'_x1.filter (fun e => e.2 = y)).card ≤ 1 := Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ =>
      Prod.ext ((Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.trans (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.symm)
        ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
    have hGy_part : (G''.filter (fun e => e.2 = y)).card + (G'_x1.filter (fun e => e.2 = y)).card +
        ((E01 ∪ F_ov).filter (fun e => e.2 = y)).card + (M_top.filter (fun e => e.2 = y)).card =
        (G.filter (fun e => e.2 = y)).card := by
      have hd_x : Disjoint (G''.filter (fun e => e.2 = y)) (G'_x1.filter (fun e => e.2 = y)) :=
        Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hG'_eq : (G''.filter (fun e => e.2 = y)).card + (G'_x1.filter (fun e => e.2 = y)).card =
          (G'.filter (fun e => e.2 = y)).card := by
        rw [← Finset.card_union_of_disjoint hd_x]
        congr 1; ext e; simp only [G'', G'_x1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨⟨h, _⟩, hy⟩ | ⟨⟨h, _⟩, hy⟩) <;> exact ⟨h, hy⟩
        · rintro ⟨h, hy⟩; by_cases hx : e.1 = x₁
          · exact Or.inr ⟨⟨h, hx⟩, hy⟩
          · exact Or.inl ⟨⟨h, hx⟩, hy⟩
      have hd_EFM : Disjoint ((E01 ∪ F_ov).filter (fun e => e.2 = y)) (M_top.filter (fun e => e.2 = y)) :=
        Finset.disjoint_left.mpr fun e h1 h2 => by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp h1).1 with hE | hF
          · exact Finset.disjoint_left.mp hdisj_EM hE (Finset.mem_filter.mp h2).1
          · exact Finset.disjoint_left.mp hdisj_MF (Finset.mem_filter.mp h2).1 hF
      have hd_top : Disjoint (G'.filter (fun e => e.2 = y)) (((E01 ∪ F_ov) ∪ M_top).filter (fun e => e.2 = y)) :=
        Finset.disjoint_left.mpr fun e h1 h2 => by
          have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
          rcases Finset.mem_union.mp (Finset.mem_filter.mp h2).1 with hEF | hM
          · rcases Finset.mem_union.mp hEF with hE | hF
            · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hE))
            · exact hnot (Finset.mem_union_right _ hF)
          · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hM))
      have hU_eq : ((E01 ∪ F_ov).filter (fun e => e.2 = y)).card + (M_top.filter (fun e => e.2 = y)).card =
          (((E01 ∪ F_ov) ∪ M_top).filter (fun e => e.2 = y)).card := by
        rw [← Finset.card_union_of_disjoint hd_EFM, ← Finset.filter_union]
      rw [hG'_eq, add_assoc, hU_eq, ← Finset.card_union_of_disjoint hd_top]
      congr 1; ext e; simp only [G', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨hG, _⟩, hy⟩ | ⟨hU, hy⟩)
        · exact ⟨hG, hy⟩
        · rcases hU with (hE | hF) | hM
          · exact ⟨hE01_sub hE, hy⟩
          · exact ⟨hFov_sub hF, hy⟩
          · exact ⟨hMtop_sub hM, hy⟩
      · rintro ⟨hG, hy⟩
        by_cases hU : e ∈ E01 ∪ M_top ∪ F_ov
        · refine Or.inr ⟨?_, hy⟩
          rcases Finset.mem_union.mp hU with hEM | hF
          · rcases Finset.mem_union.mp hEM with hE | hM
            · exact Or.inl (Or.inl hE)
            · exact Or.inr hM
          · exact Or.inl (Or.inr hF)
        · exact Or.inl ⟨⟨hG, fun h => hU (by
            rcases h with (h | h) | h
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
            · exact Finset.mem_union_right _ h)⟩, hy⟩
    by_cases hj1' : j = 1
    · omega
    · by_cases hj2' : j = 2
      · have hsub : (E01 ∪ F_ov).filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < 2) := fun e he => by
          have he' := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨(Finset.union_subset hE01_sub hFov_sub) he'.1, he'.2, by have := hEF_phi_le1 e he'.1; omega⟩
        have hle := Finset.card_le_card hsub; subst hj2'; omega
      · by_cases hju' : j = u
        · have hall : G.filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < u) := fun e he => by
            have he' := Finset.mem_filter.mp he
            refine Finset.mem_filter.mpr ⟨he'.1, he'.2, ?_⟩
            by_cases hEF : e ∈ E01 ∪ F_ov
            · have := hEF_phi_le1 e hEF; omega
            · by_cases hM : e ∈ M_top
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM
                have hnot0 : ((fB0 i).1, (fT ⟨2 * i.val + 2, by omega⟩).1) ∉ E01_0 :=
                  fun h => hEF (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
                have hnot1 : ((fB0 i).1, (fT ⟨2 * i.val + 2, by omega⟩).1) ∉ E01_1 :=
                  fun h => hEF (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
                have hnotB1 : ((fB0 i).1, (fT ⟨2 * i.val + 2, by omega⟩).1) ∉ E01_B1 :=
                  fun h => hEF (Finset.mem_union_left _ (Finset.mem_union_right _ h))
                dsimp only [rL, ov]; rw [if_neg hnot0, if_neg hnot1, if_neg hnotB1, if_pos hM]
                have := (Finset.mem_filter.mp (fB0 i).2).2; omega
              · have hG'e : e ∈ G' := Finset.mem_sdiff.mpr ⟨he'.1, fun h => by
                  rcases Finset.mem_union.mp h with hEM | hF
                  · rcases Finset.mem_union.mp hEM with hE | hM'
                    · exact hEF (Finset.mem_union_left _ hE)
                    · exact hM hM'
                  · exact hEF (Finset.mem_union_right _ hF)⟩
                by_cases hx : e.1 = x₁
                · have := hGx1_phi_le e (Finset.mem_filter.mpr ⟨hG'e, hx⟩); omega
                · have hphi := hG''_phi ⟨e, Finset.mem_filter.mpr ⟨hG'e, hx⟩⟩
                  dsimp only at hphi
                  have hlt := (c'' ⟨e, Finset.mem_filter.mpr ⟨hG'e, hx⟩⟩).isLt; omega
          have hle := Finset.card_le_card hall; subst hju'; omega
        · by_cases hju1 : j = u - 1
          · -- j = u - 1: EVERY edge of G \ M_top (= E01 ∪ F_ov ∪ G'_x1 ∪ G'') has φ ≤ u - 2 < u - 1!
            have hsub : (G \ M_top).filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < u - 1) := fun e he => by
              have he' := Finset.mem_filter.mp he
              have hGe := (Finset.mem_sdiff.mp he'.1).1
              have hnotM := (Finset.mem_sdiff.mp he'.1).2
              refine Finset.mem_filter.mpr ⟨hGe, he'.2, ?_⟩
              by_cases hEF : e ∈ E01 ∪ F_ov
              · have := hEF_phi_le1 e hEF; omega
              · have hG'e : e ∈ G' := Finset.mem_sdiff.mpr ⟨hGe, fun h => by
                  rcases Finset.mem_union.mp h with hEM | hF
                  · rcases Finset.mem_union.mp hEM with hE | hM'
                    · exact hEF (Finset.mem_union_left _ hE)
                    · exact hnotM hM'
                  · exact hEF (Finset.mem_union_right _ hF)⟩
                by_cases hx : e.1 = x₁
                · have := hGx1_phi_le e (Finset.mem_filter.mpr ⟨hG'e, hx⟩); omega
                · have hphi := hG''_phi ⟨e, Finset.mem_filter.mpr ⟨hG'e, hx⟩⟩
                  dsimp only at hphi
                  have hlt := (c'' ⟨e, Finset.mem_filter.mpr ⟨hG'e, hx⟩⟩).isLt; omega
            have hpartM : ((G \ M_top).filter (fun e => e.2 = y)).card + (M_top.filter (fun e => e.2 = y)).card =
                (G.filter (fun e => e.2 = y)).card := by
              have hd : Disjoint ((G \ M_top).filter (fun e => e.2 = y)) (M_top.filter (fun e => e.2 = y)) :=
                Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
              rw [← Finset.card_union_of_disjoint hd]
              congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
              constructor
              · rintro (⟨⟨hG, _⟩, hy⟩ | ⟨hM, hy⟩)
                · exact ⟨hG, hy⟩
                · exact ⟨hMtop_sub hM, hy⟩
              · rintro ⟨hG, hy⟩; by_cases hM : e ∈ M_top
                · exact Or.inr ⟨hM, hy⟩
                · exact Or.inl ⟨⟨hG, hM⟩, hy⟩
            have hle := Finset.card_le_card hsub
            have hM1 := hMtop_degR y
            subst hju1; omega
          · -- 3 ≤ j ≤ u - 2: k := j - 2 ∈ [1 .. u - 4]
            let k := j - 2
            have hk_le : k ≤ u - 3 := by omega
            let A_EF := (E01 ∪ F_ov).filter (fun e => e.2 = y)
            let A_G := (G''.attach.filter (fun e => e.1.2 = y ∧ (c'' e).val < k)).image Subtype.val
            have hAG_card : A_G.card = (G''.attach.filter (fun e => e.1.2 = y ∧ (c'' e).val < k)).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            have hdisj_AG : Disjoint A_EF A_G := Finset.disjoint_left.mpr fun e h1 h2 => by
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h2
              have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp z.2).1).2
              rcases Finset.mem_union.mp (Finset.mem_filter.mp h1).1 with hE | hF
              · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hE))
              · exact hnot (Finset.mem_union_right _ hF)
            have hsub_j : A_EF ∪ A_G ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := fun e he => by
              rcases Finset.mem_union.mp he with h1 | h2
              · have h1' := Finset.mem_filter.mp h1
                exact Finset.mem_filter.mpr ⟨(Finset.union_subset hE01_sub hFov_sub) h1'.1, h1'.2, by have := hEF_phi_le1 e h1'.1; omega⟩
              · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
                have hz' := Finset.mem_filter.mp hz
                exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp z.2).1).1, hz'.2.1, by have := hG''_phi z; omega⟩
            have hcount : ((E01 ∪ F_ov).filter (fun e => e.2 = y)).card + (G''.attach.filter (fun e => e.1.2 = y ∧ (c'' e).val < k)).card ≤
                (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card := by
              have := Finset.card_le_card hsub_j
              rw [Finset.card_union_of_disjoint hdisj_AG, hAG_card] at this; exact this
            have hpref := equitable_prefix_ge G'' (by omega) c'' hc''_eq y k hk_le
            have hM1 := hMtop_degR y
            by_cases hd_ge : u - 3 ≤ (G''.filter (fun e => e.2 = y)).card
            · have h1 := hpref.1 hd_ge; omega
            · -- d'' < u - 3 forces y ∉ T_all, so M_top(y) = 0, and p(y) ≤ 1 gives d'' - (u - 1 - j) + (u - d'' - 1 + bonus) ≥ j!
              have hynT : y ∉ T_all := fun hyT => by
                have hdy0 : dy y = 0 := (Finset.mem_filter.mp hyT).2.1
                have hEF1 := hEF_degR_eq1_Tall y hyT
                omega
              have hM0 := hMtop_zero_outside y hynT
              have h2 := hpref.2 (by omega)
              omega

/- ## Section 4: Double-Counting `LU_b`-Incidences & Unconditional `7 ≤ u ≤ 17` Closure -/

/-- Double-counting `LU_b`-incidences for `D_b ≤ 2`:
`4 * b.card ≤ 2 * C + 2 * (u - T_all.card - U_high.card) + (u - T_all.card - 1) * U_high.card`. -/
theorem double_count_db2_Uhigh {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (I₀ : Finset (Finset (Fin n))) :
    let U := Finset.univ \ b
    let u := U.card
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let LU' := LU \ I₀
    let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
    let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
    let bonus : Fin n → ℕ := fun y => (u - 1) - (LU'.filter (fun a => y ∈ a)).card
    let B₀ := b.filter (fun x => dx x = 0)
    let B₁ := b.filter (fun x => dx x = 1)
    let C := 2 * B₀.card + B₁.card
    let T_all := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2)
    let U_high := U.filter (fun y => 3 ≤ dy y + bonus y)
    4 * b.card ≤ 2 * C + 2 * (u - T_all.card - U_high.card) + (u - T_all.card - 1) * U_high.card := by
  intro U u LU LU' dx dy bonus B₀ B₁ C T_all U_high
  let B₂ := b.filter (fun x => dx x = 2)
  let LU_b := LU.filter (fun a => (a ∩ b).Nonempty)
  have hb_part : B₀.card + B₁.card + B₂.card = b.card := by
    have hd01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hd012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.mpr fun x h01 h2 => by
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
    congr 1; ext x; simp only [B₀, B₁, B₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxb
      have h2 := hdb x hxb; change dx x ≤ 2 at h2
      by_cases h0 : dx x = 0
      · exact Or.inl (Or.inl ⟨hxb, h0⟩)
      · by_cases h1 : dx x = 1
        · exact Or.inl (Or.inr ⟨hxb, h1⟩)
        · exact Or.inr ⟨hxb, by omega⟩
  -- Step 1: |LU_b| = ∑_{x ∈ b} dx x = B₁.card + 2 * B₂.card = 2 * b.card - C!
  have hLUb_card : LU_b.card = ∑ x ∈ b, dx x := by
    have hsum1 : ∑ a ∈ LU_b, (a ∩ b).card = LU_b.card := by
      calc ∑ a ∈ LU_b, (a ∩ b).card = ∑ _a ∈ LU_b, 1 := Finset.sum_congr rfl fun a ha => by
            have ha1 := Finset.mem_filter.mp ha
            have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha1.1).1).2
            have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp ha1.1).1).1
            have hle1 : (a ∩ b).card ≤ 1 := hlin a haL b hb hab
            have hge1 : 1 ≤ (a ∩ b).card := Finset.card_pos.mpr ha1.2
            omega
        _ = LU_b.card := by simp
    rw [← hsum1]
    have h1 : ∀ a ∈ LU_b, (a ∩ b).card = ∑ x ∈ b, if x ∈ a then 1 else 0 := fun a _ => by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext x; simp [and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hxb => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext a; simp only [LU_b, Finset.mem_filter]
    constructor
    · rintro ⟨⟨haLU, _⟩, hxa⟩; exact ⟨haLU, hxa⟩
    · rintro ⟨haLU, hxa⟩; exact ⟨⟨haLU, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩⟩, hxa⟩
  have hsum_dx : ∑ x ∈ b, dx x = B₁.card + 2 * B₂.card := by
    have hd01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hd012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.mpr fun x h01 h2 => by
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    have hb_eq : b = B₀ ∪ B₁ ∪ B₂ := by
      ext x; simp only [B₀, B₁, B₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hxb; have h2 := hdb x hxb; change dx x ≤ 2 at h2
        by_cases h0 : dx x = 0
        · exact Or.inl (Or.inl ⟨hxb, h0⟩)
        · by_cases h1 : dx x = 1
          · exact Or.inl (Or.inr ⟨hxb, h1⟩)
          · exact Or.inr ⟨hxb, by omega⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    conv_lhs => rw [hb_eq]
    rw [Finset.sum_union hd012, Finset.sum_union hd01]
    have s0 : ∑ x ∈ B₀, dx x = 0 := Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2
    have s1 : ∑ x ∈ B₁, dx x = B₁.card := by
      calc ∑ x ∈ B₁, dx x = ∑ _x ∈ B₁, 1 := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = B₁.card := by simp
    have s2 : ∑ x ∈ B₂, dx x = 2 * B₂.card := by
      calc ∑ x ∈ B₂, dx x = ∑ _x ∈ B₂, 2 := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = 2 * B₂.card := by simp [mul_comm]
    omega
  -- Step 2: 2 * |LU_b| ≤ ∑_{a ∈ LU_b} (a ∩ U).card = ∑_{y ∈ U} dy y!
  have hsum_dy_ge : 2 * LU_b.card ≤ ∑ y ∈ U, dy y := by
    have h1 : 2 * LU_b.card ≤ ∑ a ∈ LU_b, (a ∩ U).card := by
      calc 2 * LU_b.card = ∑ _a ∈ LU_b, 2 := by simp [mul_comm]
        _ ≤ ∑ a ∈ LU_b, (a ∩ U).card := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have h2 : ∑ a ∈ LU_b, (a ∩ U).card = ∑ y ∈ U, dy y := by
      have ha_eq : ∀ a ∈ LU_b, (a ∩ U).card = ∑ y ∈ U, if y ∈ a then 1 else 0 := fun a _ => by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y; simp [and_comm]
      rw [Finset.sum_congr rfl ha_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext a
      simp only [LU_b, Finset.mem_filter]; tauto
    omega
  -- Step 3: Upper bound dy y for y ∈ T_all (= 0), y ∈ U \ (T_all ∪ U_high) (≤ 2), and y ∈ U_high (≤ u - |T_all| - 1)!
  have hdy_max : ∀ y ∈ U \ T_all, dy y ≤ u - T_all.card - 1 := fun y hy => by
    have hyU : y ∈ U := (Finset.mem_sdiff.mp hy).1
    let Sy := LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
    have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U).erase y) := by
      intro a₁ h₁ a₂ h₂ hne
      have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
      have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
      exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw1).1
        have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw1).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw2).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
        have h2 := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
        have := hlin a₁ ha1L a₂ ha2L hne; omega
    have hsub : Sy.biUnion (fun a => (a ∩ U).erase y) ⊆ (U \ T_all).erase y :=
      Finset.biUnion_subset.mpr fun a ha w hw => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
        have hwa : w ∈ a := (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).1
        have hwU : w ∈ U := (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2
        have hwnT : w ∉ T_all := fun hwT => by
          have h0 : dy w = 0 := (Finset.mem_filter.mp hwT).2.1
          have hpos : 0 < dy w := Finset.card_pos.mpr
            ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hwa, (Finset.mem_filter.mp ha).2.2⟩⟩
          omega
        exact Finset.mem_erase.mpr ⟨hwy, Finset.mem_sdiff.mpr ⟨hwU, hwnT⟩⟩
    calc dy y = ∑ _a ∈ Sy, 1 := by simp [Sy, dy]
      _ ≤ ∑ a ∈ Sy, ((a ∩ U).erase y).card := Finset.sum_le_sum fun a ha => by
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2.1, hyU⟩)]; omega
      _ = (Sy.biUnion (fun a => (a ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
      _ ≤ ((U \ T_all).erase y).card := Finset.card_le_card hsub
      _ = (U \ T_all).card - 1 := Finset.card_erase_of_mem hy
      _ = u - T_all.card - 1 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have hTall_disj_Uhigh : Disjoint T_all U_high := Finset.disjoint_left.mpr fun y hT hH => by
    have h1 := (Finset.mem_filter.mp hT).2; have h2 := (Finset.mem_filter.mp hH).2
    dsimp only [bonus] at h2; omega
  let U_mid := (U \ T_all) \ U_high
  have hU_eq : U = T_all ∪ U_high ∪ U_mid := by
    ext y; simp only [U_mid, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hy
      by_cases hT : y ∈ T_all
      · exact Or.inl (Or.inl hT)
      · by_cases hH : y ∈ U_high
        · exact Or.inl (Or.inr hH)
        · exact Or.inr ⟨⟨hy, hT⟩, hH⟩
    · rintro ((hT | hH) | ⟨⟨hy, _⟩, _⟩)
      · exact (Finset.mem_filter.mp hT).1
      · exact (Finset.mem_filter.mp hH).1
      · exact hy
  have hd_mid : Disjoint (T_all ∪ U_high) U_mid := Finset.disjoint_left.mpr fun y h1 h2 => by
    rcases Finset.mem_union.mp h1 with hT | hH
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 hT
    · exact (Finset.mem_sdiff.mp h2).2 hH
  have hUmid_card : U_mid.card = u - T_all.card - U_high.card := by
    have hsub : U_high ⊆ U \ T_all := fun y hH =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hH).1, fun hT => Finset.disjoint_left.mp hTall_disj_Uhigh hT hH⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have hsum_dy_le : ∑ y ∈ U, dy y ≤ 2 * (u - T_all.card - U_high.card) + (u - T_all.card - 1) * U_high.card := by
    conv_lhs => rw [hU_eq]
    rw [Finset.sum_union hd_mid, Finset.sum_union hTall_disj_Uhigh]
    have sT : ∑ y ∈ T_all, dy y = 0 := Finset.sum_eq_zero fun y hy => (Finset.mem_filter.mp hy).2.1
    have sH : ∑ y ∈ U_high, dy y ≤ (u - T_all.card - 1) * U_high.card := by
      calc ∑ y ∈ U_high, dy y ≤ ∑ _y ∈ U_high, (u - T_all.card - 1) :=
            Finset.sum_le_sum fun y hy => hdy_max y (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).1,
              fun hT => Finset.disjoint_left.mp hTall_disj_Uhigh hT hy⟩)
        _ = (u - T_all.card - 1) * U_high.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have sM : ∑ y ∈ U_mid, dy y ≤ 2 * (u - T_all.card - U_high.card) := by
      calc ∑ y ∈ U_mid, dy y ≤ ∑ _y ∈ U_mid, 2 := Finset.sum_le_sum fun y hy => by
            have hyU : y ∈ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
            have hnotH : ¬ (3 ≤ dy y + bonus y) := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyU, h⟩)
            omega
        _ = 2 * U_mid.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (u - T_all.card - U_high.card) := by rw [hUmid_card]
    omega
  omega

/-- For any `D_b ≤ 2` linear space with `4 ≤ u ≤ b.card`, at least 4 vertices of `U` lie outside
`T_all` (hence `4 ≤ u - T_full.card` as well). -/
lemma four_le_u_sub_Tall {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (h2b : n ≤ 2 * b.card)
    (hu4 : 4 ≤ (Finset.univ \ b).card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (I₀ : Finset (Finset (Fin n)))
    (hC_le_Tall :
      2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card ≤
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2)).card) :
    4 ≤ (Finset.univ \ b).card -
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2)).card := by
  have hdc := double_count_db2_Uhigh L b hb hlin hdb I₀
  dsimp only at hdc
  set U := Finset.univ \ b
  set u := U.card
  set LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  set LU' := LU \ I₀
  set dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  set dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  set bonus : Fin n → ℕ := fun y => (u - 1) - (LU'.filter (fun a => y ∈ a)).card
  set C := 2 * (b.filter (fun x => dx x = 0)).card + (b.filter (fun x => dx x = 1)).card
  set T_all := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2)
  set U_high := U.filter (fun y => 3 ≤ dy y + bonus y)
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  have hdisj : Disjoint T_all U_high := Finset.disjoint_left.mpr fun y hT hH => by
    have h1 := (Finset.mem_filter.mp hT).2; have h2 := (Finset.mem_filter.mp hH).2
    dsimp only [bonus] at h2; omega
  have hsum_le : T_all.card + U_high.card ≤ u := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  set r := u - T_all.card
  set h := U_high.card
  have hC_le : C ≤ T_all.card := hC_le_Tall
  have hr_le3 : ¬ (r ≤ 3) := fun hr3 => by
    have hprod : (r - 1) * h ≤ 2 * h := Nat.mul_le_mul_right h (by omega)
    have h2 : 2 * (r - h) + (r - 1) * h ≤ 2 * r := by omega
    omega
  omega

private lemma aux_u17_arith (u s C t r h : ℕ)
    (hu7 : 7 ≤ u) (hu17 : u ≤ 17) (hr4 : 4 ≤ r) (hhr : h ≤ r)
    (hsum : C + t + r = u)
    (hdc : 4 * (u + s) + 3 * h ≤ 2 * C + (h + 2) * r) :
    (t ≤ (u + s + u - 1) - (3 * u) / 2) ∧ (t ≤ s + h) := by
  have hdc_z : 4 * ((u : ℤ) + (s : ℤ)) ≤ 2 * (C : ℤ) + ((h : ℤ) + 2) * (r : ℤ) - 3 * (h : ℤ) := by
    zify at hdc; linarith
  constructor
  · by_contra hgt
    set m := u / 2
    have hm_le8 : m ≤ 8 := by omega
    have hu_ge2m : 2 * m ≤ u := by omega
    have hF_eq : (u + s + u - 1) - (3 * u) / 2 = s + (u - m - 1) := by omega
    have hr_le : r + C + s ≤ m := by omega
    have hquad : 4 * ((u : ℤ) + (s : ℤ)) ≤ 2 * (C : ℤ) + (r : ℤ) * ((r : ℤ) - 1) := by
      have : ((h : ℤ) + 2) * (r : ℤ) - 3 * (h : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 1) := by
        nlinarith [show (h : ℤ) ≤ (r : ℤ) by exact_mod_cast hhr,
                   show (4 : ℤ) ≤ (r : ℤ) by exact_mod_cast hr4]
      linarith
    have hrm : (r : ℤ) + (C : ℤ) + (s : ℤ) ≤ (m : ℤ) := by exact_mod_cast hr_le
    have hm8 : (m : ℤ) ≤ 8 := by exact_mod_cast hm_le8
    have hu2m : 2 * (m : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu_ge2m
    have hr4z : (4 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr4
    nlinarith
  · by_contra hgt
    have hr_le : (r : ℤ) ≤ (u : ℤ) - (C : ℤ) - (s : ℤ) - (h : ℤ) - 1 := by
      have : r + C + s + h + 1 ≤ u := by omega
      omega
    have hsub1 : ((h : ℤ) + 2) * (r : ℤ) ≤ ((h : ℤ) + 2) * ((u : ℤ) - (C : ℤ) - (s : ℤ) - (h : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hr_le (by omega)
    have h1 : 0 ≤ ((h : ℤ) - 2) * (u : ℤ) - (h : ℤ) * (C : ℤ) - ((h : ℤ) + 6) * (s : ℤ) -
        (h : ℤ) * (h : ℤ) - 6 * (h : ℤ) - 2 := by
      nlinarith
    by_cases hh2 : 2 ≤ h
    · have hu17z : (u : ℤ) ≤ 17 := by exact_mod_cast hu17
      have h2 : ((h : ℤ) - 2) * (u : ℤ) ≤ ((h : ℤ) - 2) * 17 :=
        mul_le_mul_of_nonneg_left hu17z (by omega)
      nlinarith [sq_nonneg (2 * (h : ℤ) - 11)]
    · have h2 : ((h : ℤ) - 2) * (u : ℤ) ≤ 0 := by nlinarith
      nlinarith

/-- Unconditional arithmetic closure for `7 ≤ u ≤ 17`:
whenever `D_b ≤ 2`, `7 ≤ u ≤ 17`, `u ≤ b.card`, and `C ≤ |T_all|`, BOTH slack and `U_high`
capacity inequalities of `E19Db2SlackF0.color_of_slack_F0_of_I0` hold automatically! -/
theorem t_le_slack_and_cap_of_u_le_17 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (h2b : n ≤ 2 * b.card)
    (hu7 : 7 ≤ (Finset.univ \ b).card)
    (hu17 : (Finset.univ \ b).card ≤ 17)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (I₀ : Finset (Finset (Fin n)))
    (hC_le_Tall :
      2 * (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card ≤
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2)).card) :
    let U := Finset.univ \ b
    let u := U.card
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let LU' := LU \ I₀
    let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
    let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
    let bonus : Fin n → ℕ := fun y => (u - 1) - (LU'.filter (fun a => y ∈ a)).card
    let C := 2 * (b.filter (fun x => dx x = 0)).card + (b.filter (fun x => dx x = 1)).card
    let T_all := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2)
    let U_high := U.filter (fun y => 3 ≤ dy y + bonus y)
    (T_all.card - C ≤ (n - 1) - (3 * u) / 2) ∧
    (T_all.card - C ≤ (b.card - u) + U_high.card) := by
  intro U u LU LU' dx dy bonus C T_all U_high
  have hdc := double_count_db2_Uhigh L b hb hlin hdb I₀
  dsimp only at hdc
  have hr4 := four_le_u_sub_Tall L b hb hlin h2b (by omega) hdb I₀ hC_le_Tall
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  have hdisj : Disjoint T_all U_high := Finset.disjoint_left.mpr fun y hT hH => by
    have h1 := (Finset.mem_filter.mp hT).2; have h2 := (Finset.mem_filter.mp hH).2
    dsimp only [bonus] at h2; omega
  have hsum_le : T_all.card + U_high.card ≤ u := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  set r := u - T_all.card
  set h := U_high.card
  set s := b.card - u
  set t := T_all.card - C
  have hC_le : C ≤ T_all.card := hC_le_Tall
  have hTall_le_u : T_all.card ≤ u := Finset.card_le_card (Finset.filter_subset _ _)
  have hnat : 4 * (u + s) + 3 * h ≤ 2 * C + (h + 2) * r := by
    have hh_le_r : h ≤ r := by omega
    have h1 : 2 * (r - h) + (r - 1) * h + 3 * h = (h + 2) * r := by
      zify [hh_le_r, (by omega : 1 ≤ r)]; ring
    have hdc' : 4 * b.card ≤ 2 * C + 2 * (r - h) + (r - 1) * h := hdc
    have hbs : b.card = u + s := by omega
    omega
  have hres := aux_u17_arith u s C t r h hu7 hu17 hr4 (by omega) (by omega) hnat
  have hn_eq : u + s + u = n := by omega
  rw [hn_eq] at hres
  exact hres

end E19Db2SmallT

end

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 3 * n ≤ 5 * b.card + 5 ∧
      (∃ x ∈ b, 2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) ∧
      (∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 2) ∧
      (let U := Finset.univ \ b
       let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
       let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
       let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
       let U₀ := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
       U₀.card ≤ 2 * B₀.card + B₁.card)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 3 * n ≤ 5 * b.card + 5 ∧
      18 ≤ (Finset.univ \ b).card ∧
      (∃ x ∈ b, 2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) ∧
      (∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 2) ∧
      (let U := Finset.univ \ b
       let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
       let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
       let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
       let U₀ := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
       2 * B₀.card + B₁.card + 1 ≤ U₀.card) ∧
      (∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        (∀ e ∈ I₀, Disjoint e b) ∧
        (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (let U := Finset.univ \ b
         let u := U.card
         let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
         let LU' := LU \ I₀
         let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
         let T_full := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ∃ e ∈ I₀, y ∈ e)
         let T_tri := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ¬ ∃ e ∈ I₀, y ∈ e)
         (∀ y ∈ U, dy y ≤ 1 → (LU'.filter (fun a => y ∈ a)).card ≤ u - 2) ∧
         T_tri.card ≤ 2 ∧
         (∀ p ∈ T_full, ∀ a ∈ LU, p ∈ a → a.card = 2 ∧ Disjoint a b) ∧
         (3 * (u - T_full.card)) / 2 ≤ T_full.card - 1))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 3 * n ≤ 5 * b.card + 5 ∧
      18 ≤ (Finset.univ \ b).card ∧
      (∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 2) ∧
      (∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        (∀ e ∈ I₀, Disjoint e b) ∧
        (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (let U := Finset.univ \ b
         let u := U.card
         let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
         let LU' := LU \ I₀
         let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
         let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
         let bonus : Fin n → ℕ := fun y => (u - 1) - (LU'.filter (fun a => y ∈ a)).card
         let C := 2 * (b.filter (fun x => dx x = 0)).card + (b.filter (fun x => dx x = 1)).card
         let T_all := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2)
         let T_full := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ∃ e ∈ I₀, y ∈ e)
         let T_tri := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ¬ ∃ e ∈ I₀, y ∈ e)
         let U_high := U.filter (fun y => 3 ≤ dy y + bonus y)
         (∀ y ∈ U, dy y ≤ 1 → (LU'.filter (fun a => y ∈ a)).card ≤ u - 2) ∧
         T_tri.card ≤ 2 ∧
         (∀ p ∈ T_full, ∀ a ∈ LU, p ∈ a → a.card = 2 ∧ Disjoint a b) ∧
         C + 2 ≤ T_all.card ∧
         4 ≤ u - T_all.card ∧
         T_full.card - 1 < (3 * (u - T_full.card)) / 2 ∧
         (b.card - u) + U_high.card < T_all.card - C))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro hH1 hH2 hH3 n L hn14 hsize hlin hcov hno6 hbex
  obtain ⟨b, hb, h2b, h35, hge2_ex, hdb⟩ := hbex
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  let B₂ := b.filter (fun x => dx x = 2)
  let U₀ := U.filter (fun y => dy y = 0)
  set C := 2 * B₀.card + B₁.card
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu7 : 7 ≤ u := by
    have hnot : ¬ (n ≤ b.card + 6) := fun h => hno6 ⟨b, hb, h⟩
    omega
  have hu_le_b : u ≤ b.card := by omega
  have hH1_u : 3 * u ≤ 2 * b.card + 5 := by omega
  -- 1. Dispatch |U₀| <= 2|B₀| + |B₁| to H1
  by_cases hU0_le : U₀.card ≤ C
  · exact hH1 n L hn14 hsize hlin hcov hno6 ⟨b, hb, h2b, h35, hge2_ex, hdb, hU0_le⟩
  have hC_lt_U0 : C + 1 ≤ U₀.card := by omega
  have hC_lt_u : C < u := by
    have hU0_le_u : U₀.card ≤ u := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- 2. Prove 2 <= |{y in U : 2 <= dy y}| so E19Db2I0.exists_I0_cover_A1_A2 applies
  have hUge2 : 2 ≤ (U.filter (fun y => 2 ≤ dy y)).card := by
    by_contra hlt2
    let Uge2 := U.filter (fun y => 2 ≤ dy y)
    let LU_b := LU.filter (fun a => (a ∩ b).Nonempty)
    have hLUb_ge : 2 * b.card - C ≤ LU_b.card := by
      have hb_part : B₀.card + B₁.card + B₂.card = b.card := by
        have hd01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
          have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
        have hd012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.mpr fun x h01 h2 => by
          have := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h01 with h0 | h1
          · have := (Finset.mem_filter.mp h0).2; omega
          · have := (Finset.mem_filter.mp h1).2; omega
        rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
        congr 1; ext x; simp only [B₀, B₁, B₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hxb; have h2 := hdb x hxb; change dx x ≤ 2 at h2
          by_cases h0 : dx x = 0
          · exact Or.inl (Or.inl ⟨hxb, h0⟩)
          · by_cases h1 : dx x = 1
            · exact Or.inl (Or.inr ⟨hxb, h1⟩)
            · exact Or.inr ⟨hxb, by omega⟩
      have hsum1 : ∑ a ∈ LU_b, (a ∩ b).card = LU_b.card := by
        calc ∑ a ∈ LU_b, (a ∩ b).card = ∑ _a ∈ LU_b, 1 := Finset.sum_congr rfl fun a ha => by
              have ha1 := Finset.mem_filter.mp ha
              have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha1.1).1).2
              have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp ha1.1).1).1
              have hle1 := hlin a haL b hb hab; have hge1 := Finset.card_pos.mpr ha1.2; omega
          _ = LU_b.card := by simp
      have hsum_eq : LU_b.card = ∑ x ∈ b, dx x := by
        rw [← hsum1]
        have h1 : ∀ a ∈ LU_b, (a ∩ b).card = ∑ x ∈ b, if x ∈ a then 1 else 0 := fun a _ => by
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext x; simp [and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hxb => ?_
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext a; simp only [LU_b, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, ⟨x, Finset.mem_inter.mpr ⟨h2, hxb⟩⟩⟩, h2⟩⟩
      have hdx_sum : ∑ x ∈ b, dx x = B₁.card + 2 * B₂.card := by
        have hd01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
          have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
        have hd012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.mpr fun x h01 h2 => by
          have := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h01 with h0 | h1
          · have := (Finset.mem_filter.mp h0).2; omega
          · have := (Finset.mem_filter.mp h1).2; omega
        have hb_eq : b = B₀ ∪ B₁ ∪ B₂ := by
          ext x; simp only [B₀, B₁, B₂, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hxb; have h2 := hdb x hxb; change dx x ≤ 2 at h2
            by_cases h0 : dx x = 0
            · exact Or.inl (Or.inl ⟨hxb, h0⟩)
            · by_cases h1 : dx x = 1
              · exact Or.inl (Or.inr ⟨hxb, h1⟩)
              · exact Or.inr ⟨hxb, by omega⟩
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        conv_lhs => rw [hb_eq]
        rw [Finset.sum_union hd012, Finset.sum_union hd01]
        have s0 : ∑ x ∈ B₀, dx x = 0 := Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2
        have s1 : ∑ x ∈ B₁, dx x = B₁.card := by
          calc ∑ x ∈ B₁, dx x = ∑ _x ∈ B₁, 1 := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
            _ = B₁.card := by simp
        have s2 : ∑ x ∈ B₂, dx x = 2 * B₂.card := by
          calc ∑ x ∈ B₂, dx x = ∑ _x ∈ B₂, 2 := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
            _ = 2 * B₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      omega
    have hsum_dy_ge : 2 * LU_b.card ≤ ∑ y ∈ U, dy y := by
      have h1 : 2 * LU_b.card ≤ ∑ a ∈ LU_b, (a ∩ U).card := by
        calc 2 * LU_b.card = ∑ _a ∈ LU_b, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ LU_b, (a ∩ U).card := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have h2 : ∑ a ∈ LU_b, (a ∩ U).card = ∑ y ∈ U, dy y := by
        have ha_eq : ∀ a ∈ LU_b, (a ∩ U).card = ∑ y ∈ U, if y ∈ a then 1 else 0 := fun a _ => by
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y; simp [and_comm]
        rw [Finset.sum_congr rfl ha_eq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext a; simp only [LU_b, Finset.mem_filter]; tauto
      omega
    have hsum_dy_le : ∑ y ∈ U, dy y ≤ (u - 1) * Uge2.card + u := by
      have hU_eq : U = Uge2 ∪ (U \ Uge2) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [hU_eq]
      rw [Finset.sum_union Finset.disjoint_sdiff]
      have s1 : ∑ y ∈ Uge2, dy y ≤ (u - 1) * Uge2.card := by
        calc ∑ y ∈ Uge2, dy y ≤ ∑ _y ∈ Uge2, (u - 1) := Finset.sum_le_sum fun y hy => by
              have hyU : y ∈ U := (Finset.mem_filter.mp hy).1
              have hle1 : dy y ≤ (LU.filter (fun a => y ∈ a)).card :=
                Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩
              exact hle1.trans (E19Db2SmallT.deg_LU_at_y_le L b hlin hyU)
          _ = (u - 1) * Uge2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have s2 : ∑ y ∈ U \ Uge2, dy y ≤ u := by
        calc ∑ y ∈ U \ Uge2, dy y ≤ ∑ _y ∈ U \ Uge2, 1 := Finset.sum_le_sum fun y hy => by
              have hnot2 : ¬ (2 ≤ dy y) := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, h⟩)
              omega
          _ = (U \ Uge2).card := by simp
          _ ≤ u := Finset.card_le_card Finset.sdiff_subset
      omega
    have hge2_le1 : Uge2.card ≤ 1 := by change ¬ (2 ≤ Uge2.card) at hlt2; omega
    have hmul_le : (u - 1) * Uge2.card ≤ u - 1 := by
      calc (u - 1) * Uge2.card ≤ (u - 1) * 1 := Nat.mul_le_mul_left _ hge2_le1
        _ = u - 1 := Nat.mul_one _
    omega
  -- 3. Obtain canonical matching I₀
  obtain ⟨I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hUle1_deg, hTtri_le2, hTf_pair⟩ :=
    E19Db2I0.exists_I0_cover_A1_A2 L b hlin hcov (by change 2 ≤ u; omega) hUge2
  let LU' := LU \ I₀
  let bonus : Fin n → ℕ := fun y => (u - 1) - (LU'.filter (fun a => y ∈ a)).card
  let T_all := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2)
  let T_full := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ∃ e ∈ I₀, y ∈ e)
  let U_high := U.filter (fun y => 3 ≤ dy y + bonus y)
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
  have hranksum : ∀ (G : Finset (Fin n × Fin n)) (List : Fin n × Fin n → Finset (Fin (n - 1)))
      (rL rR : Fin n × Fin n → ℕ),
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂) →
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) →
      (∀ e ∈ G, rL e + rR e < (List e).card) →
      ∃ f : G → Fin (n - 1),
        (∀ e : G, f e ∈ List e.1) ∧
        (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂) :=
    fun G List rL rR hL hR hlt => E19RankSum.galvin_ranksum_list_coloring G List rL rR hL hR hlt
      (fun H rA rB hiA hiB => E19MultiTier.exists_bipartite_kernel H rA rB hiA hiB)
  have hright_sort : ∀ (G : Finset (Fin n × Fin n)) (rL B : Fin n × Fin n → ℕ),
      (∀ y : Fin n, ∀ t : ℕ, (G.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) →
      ∃ rR : Fin n × Fin n → ℕ,
        (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
        (∀ e ∈ G, rL e + rR e < B e) :=
    fun G rL B hbud => E19RankSum.exists_right_rank_of_budget_bound G rL B hbud
  have hchang : ∀ (db q : ℕ),
      (∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ db + 1) →
      2 ≤ (Finset.univ \ b).card →
      3 * (((Finset.univ \ b).card - 3) / 2) + min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q →
      3 * (Finset.univ \ b).card - 6 + 2 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q →
      6 * (Finset.univ \ b).card - 9 + 5 * min db (((Finset.univ \ b).card - 2) / 2) < 4 * q →
      (9 * (Finset.univ \ b).card - 16 + 4 * min db (((Finset.univ \ b).card - 2) / 2) < 5 * q ∨
        3 * (Finset.univ \ b).card - 5 + 3 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q) →
      ∃ c : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) → Fin q,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
    fun db q hdb' hu2 h1 h2 h3 h4 => E19ChangLawlerSharp.color_LU_sharp L b hb hlin hdb' hu2 h1 h2 h3 h4
  -- 4. Close |T_all| <= C and |T_all| = C + 1
  by_cases hTall_le_C : T_all.card ≤ C
  · exact E19Db2SmallT.color_of_T_all_le_C L b hb hlin hcov h2b (by change 5 ≤ u; omega) hdb I₀ hUle1_deg
      hC_lt_u hTall_le_C hchang hveq
      (fun cU hcU bon hbon rL ov hov1 hov2 hrL hlt hcov' =>
        E19EdgeOverlapBase.color_of_edge_overlap_phi L b hb hsize hlin hcov h2b (by change 2 ≤ u; omega)
          I₀ hI₀_sub hI₀_disj_b hI₀_pw cU hcU bon hbon rL ov hov1 hov2 hrL hlt hcov' hranksum hright_sort)
  by_cases hTall_eq_C1 : T_all.card = C + 1
  · exact E19Db2SmallT.color_of_T_all_eq_C_add_1 L b hb hlin hcov h2b (by change 5 ≤ u; omega) hdb I₀ hI₀_disj_b hUle1_deg
      hTall_eq_C1 hchang hveq
      (fun cU hcU bon hbon rL ov hov1 hov2 hrL hlt hcov' =>
        E19EdgeOverlapBase.color_of_edge_overlap_phi L b hb hsize hlin hcov h2b (by change 2 ≤ u; omega)
          I₀ hI₀_sub hI₀_disj_b hI₀_pw cU hcU bon hbon rL ov hov1 hov2 hrL hlt hcov' hranksum hright_sort)
  have ht_ge2 : C + 2 ≤ T_all.card := by omega
  have hr4 : 4 ≤ u - T_all.card :=
    E19Db2SmallT.four_le_u_sub_Tall L b hb hlin h2b (by change 4 ≤ u; omega) hdb I₀ (by change C ≤ T_all.card; omega)
  -- On H1 (3*u <= 2*|b| + 5), t <= T_all <= u - 4 < u - 3 <= F holds AUTOMATICALLY!
  have ht_le_F : T_all.card - C ≤ (n - 1) - (3 * u) / 2 := by
    have hTall_le_u : T_all.card ≤ u := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- 5. Close 2 <= t <= s + |U_high| (which also closes ALL 7 <= u <= 17!)
  by_cases hcap : T_all.card - C ≤ (b.card - u) + U_high.card
  · exact E19Db2SlackF0.color_of_slack_F0_of_I0 L b hb hlin hcov h2b hu7 hdb I₀ hI₀_disj_b
      hUle1_deg hTtri_le2 (fun p hp hdy0 hdeg hI a ha hpa => (hTf_pair p hp hdy0 hdeg hI a ha hpa).1)
      ht_ge2 ht_le_F hcap hchang
      (fun cU hcU bon hbon hdyb1 E01 M1 M2 F0 φ01 hE hM1 hM2 hF hd1 hd2 hd3 hd4 hd5 hd6 hφ1 hφ2 hM1B hM1L hM2L hFL hrem hyc =>
        E19EdgeOverlapBase.color_of_F0_peel_D_u_sub_5 L b hb hsize hlin hcov h2b (by change 6 ≤ u; omega) hdb
          I₀ hI₀_sub hI₀_disj_b hI₀_pw cU hcU bon hbon hdyb1 E01 M1 M2 F0 φ01
          hE hM1 hM2 hF hd1 hd2 hd3 hd4 hd5 hd6 hφ1 hφ2 hM1B hM1L hM2L hFL hrem hyc hveq hranksum hright_sort)
  have hu18 : 18 ≤ u := by
    by_contra hlt18
    have hboth := E19Db2SmallT.t_le_slack_and_cap_of_u_le_17 L b hb hlin h2b hu7 (by change u ≤ 17; omega) hdb I₀ (by change C ≤ T_all.card; omega)
    exact hcap hboth.2
  -- 6. Split 18 <= u cleanly into H2 (LargeT) and H3 (middle band, L = 2 layer peel)
  by_cases hlarge : (3 * (u - T_full.card)) / 2 ≤ T_full.card - 1
  · exact hH2 n L hn14 hsize hlin hcov ⟨b, hb, h2b, h35, hu18, hge2_ex, hdb, hC_lt_U0,
      I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hUle1_deg, hTtri_le2,
      (fun p hp a ha hpa => by
        have hp' := Finset.mem_filter.mp hp
        exact hTf_pair p hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2 a ha hpa),
      hlarge⟩
  · exact hH3 n L hn14 hsize hlin hcov ⟨b, hb, h2b, h35, hu18, hdb,
      I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hUle1_deg, hTtri_le2,
      (fun p hp a ha hpa => by
        have hp' := Finset.mem_filter.mp hp
        exact hTf_pair p hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2 a ha hpa),
      ht_ge2, hr4, Nat.lt_of_not_ge hlarge, Nat.lt_of_not_ge hcap⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
