import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3` (`D_b = 2`, `18 <= u`, `3 * n <= 5 * |b| + 5` Closure on `H1`)

Closes `H3` unconditionally for ALL `u >= 18` to infinity via:
1. `E19ChangLawlerSharp.color_LU_sharp` (`q = (3 * u) / 2 <= |b| + 2` for `D_b <= 2` on `H1`),
2. `E19SmallOutsidePlus2.color_of_k_eq_b_add_two_standalone` + `arith_plus2_standalone_H1`
   (closing `k = |b| + 2` for all `u >= 14` in `H1`, together with `E19AsympBlock.color_of_small_outside`
   and `E19SmallOutsidePlus` for `k <= |b| + 1`).
-/

section

open Finset
open scoped Classical BigOperators

namespace E19SmallOutsidePlus2

/- ## Section 1: Cyclic-Strip `r`-Distinct Bin Assignment -/

private def prefixSum {k : ℕ} (cap : Fin k → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => prefixSum cap j + if h : j < k then cap ⟨j, h⟩ else 0

private lemma prefixSum_mono {k : ℕ} (cap : Fin k → ℕ) :
    ∀ a b : ℕ, a ≤ b → prefixSum cap a ≤ prefixSum cap b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    dsimp only [prefixSum]
    omega

private lemma prefixSum_eq_sum {k : ℕ} (cap : Fin k → ℕ) :
    ∀ j ≤ k, prefixSum cap j =
      ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < j), cap c := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [prefixSum]
  | succ j ih =>
    intro hj
    have hjlt : j < k := by omega
    have hsplit : Finset.univ.filter (fun c : Fin k => c.val < j + 1) =
        insert ⟨j, hjlt⟩ (Finset.univ.filter (fun c : Fin k => c.val < j)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨j, hjlt⟩ : Fin k) ∉ Finset.univ.filter (fun c : Fin k => c.val < j) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ← ih (by omega)]
    simp [prefixSum, dif_pos hjlt, add_comm]

private lemma prefixSum_full {k : ℕ} (cap : Fin k → ℕ) :
    prefixSum cap k = ∑ c : Fin k, cap c := by
  rw [prefixSum_eq_sum cap k le_rfl]
  congr 1
  ext c
  simp

private lemma exists_prefix_bin {k : ℕ} (cap : Fin k → ℕ) :
    ∀ j ≤ k, ∀ t < prefixSum cap j,
      ∃ c : Fin k, c.val < j ∧ prefixSum cap c.val ≤ t ∧ t < prefixSum cap (c.val + 1) := by
  intro j
  induction j with
  | zero =>
    intro _ t ht
    simp [prefixSum] at ht
  | succ j ih =>
    intro hj t ht
    by_cases hlt : t < prefixSum cap j
    · obtain ⟨c, hcj, h1, h2⟩ := ih (by omega) t hlt
      exact ⟨c, by omega, h1, h2⟩
    · refine ⟨⟨j, by omega⟩, by dsimp; omega, by dsimp; omega, ht⟩

/-- Cyclic-strip `r`-distinct bin assignment: given `r * m <= sum_c cap c` and `cap c <= m`,
assigns each item `i : Fin m` to `r` pairwise distinct bins respecting capacities `cap`. -/
lemma exists_bin_assign_r {k : ℕ} (r m : ℕ) (cap : Fin k → ℕ)
    (hm : r * m ≤ ∑ c : Fin k, cap c)
    (hcap : ∀ c : Fin k, cap c ≤ m) :
    ∃ f : Fin r → Fin m → Fin k,
      (∀ i : Fin m, ∀ a₁ a₂ : Fin r, a₁ ≠ a₂ → f a₁ i ≠ f a₂ i) ∧
      (∀ c : Fin k, (Finset.univ.filter (fun i : Fin m => ∃ a : Fin r, f a i = c)).card ≤ cap c) := by
  have hPfull : r * m ≤ prefixSum cap k := (prefixSum_full cap).symm ▸ hm
  have hpos_lt : ∀ (a : Fin r) (i : Fin m), a.val * m + i.val < prefixSum cap k := by
    intro a i
    have h1 : a.val * m + i.val < (a.val + 1) * m := by
      have := i.isLt; nlinarith
    have h2 : (a.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m (by have := a.isLt; omega)
    omega
  let f : Fin r → Fin m → Fin k := fun a i =>
    (exists_prefix_bin cap k le_rfl (a.val * m + i.val) (hpos_lt a i)).choose
  have hf_spec : ∀ (a : Fin r) (i : Fin m),
      prefixSum cap (f a i).val ≤ a.val * m + i.val ∧
      a.val * m + i.val < prefixSum cap ((f a i).val + 1) := by
    intro a i
    have hs := (exists_prefix_bin cap k le_rfl (a.val * m + i.val) (hpos_lt a i)).choose_spec
    exact ⟨hs.2.1, hs.2.2⟩
  refine ⟨f, ?_, ?_⟩
  · intro i a₁ a₂ hne heq
    have h1 := hf_spec a₁ i
    have h2 := hf_spec a₂ i
    rw [heq] at h1
    set c := f a₂ i
    have hstep : prefixSum cap (c.val + 1) = prefixSum cap c.val + cap c := by
      simp [prefixSum]
    have hcap_le : cap c ≤ m := hcap c
    have hval_ne : a₁.val ≠ a₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hmul : (a₁.val + 1) * m ≤ a₂.val * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    · have hmul : (a₂.val + 1) * m ≤ a₁.val * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
  · intro c
    let S := Finset.univ.filter (fun i : Fin m => ∃ a : Fin r, f a i = c)
    let pos : Fin m → ℕ := fun i =>
      if h : ∃ a : Fin r, f a i = c then h.choose.val * m + i.val else 0
    have hmap : S.image pos ⊆ Finset.Ico (prefixSum cap c.val) (prefixSum cap (c.val + 1)) := by
      intro t ht
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp ht
      have hex : ∃ a : Fin r, f a i = c := (Finset.mem_filter.mp hiS).2
      dsimp only [pos]
      rw [dif_pos hex]
      have hs := hf_spec hex.choose i
      rw [hex.choose_spec] at hs
      exact Finset.mem_Ico.mpr hs
    have hinj : Set.InjOn pos (S : Set (Fin m)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hex1 : ∃ a : Fin r, f a i₁ = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
      have hex2 : ∃ a : Fin r, f a i₂ = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
      dsimp only [pos] at heq
      rw [dif_pos hex1, dif_pos hex2] at heq
      have hmpos : 0 < m := Fin.pos i₁
      have hmod1 : (hex1.choose.val * m + i₁.val) % m = i₁.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₁.isLt]
      have hmod2 : (hex2.choose.val * m + i₂.val) % m = i₂.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₂.isLt]
      exact Fin.ext (by rw [← hmod1, heq, hmod2])
    have hstep : prefixSum cap (c.val + 1) = prefixSum cap c.val + cap c := by
      simp [prefixSum]
    calc S.card = (S.image pos).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico (prefixSum cap c.val) (prefixSum cap (c.val + 1))).card :=
          Finset.card_le_card hmap
      _ = cap c := by rw [Nat.card_Ico, hstep]; omega

/- ## Section 2: Basic Incidence & Color-Class Lemmas -/

lemma sum_Ucov_le {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    ∑ c : Fin k, ((LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion
      (fun a => a ∩ U)).card ≤ U.card * (U.card - 1) := by
  intro U LU'
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_inter.mp h2).2
  have hswap : ∑ c : Fin k, (Ucov c).card =
      ∑ y ∈ U, (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card := by
    calc ∑ c : Fin k, (Ucov c).card
        = ∑ c : Fin k, ∑ y ∈ U, if y ∈ Ucov c then 1 else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext y; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hUcov_sub c h, h⟩, fun h => h.2⟩
      _ = ∑ y ∈ U, ∑ c : Fin k, if y ∈ Ucov c then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ U, (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
  rw [hswap]
  calc ∑ y ∈ U, (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card
      ≤ ∑ _y ∈ U, (U.card - 1) := by
        refine Finset.sum_le_sum fun y hyU => ?_
        have hcol_le : (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card ≤
            (LU'.filter (fun a => y ∈ a)).card := by
          have hsub : Finset.univ.filter (fun c : Fin k => y ∈ Ucov c) ⊆
              (LU'.attach.filter (fun A => y ∈ A.1)).image cU := by
            intro c hc
            obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp haC
            exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_inter.mp hya).1⟩,
              (Finset.mem_filter.mp hA).2⟩
          calc (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card
              ≤ ((LU'.attach.filter (fun A => y ∈ A.1)).image cU).card := Finset.card_le_card hsub
            _ ≤ (LU'.attach.filter (fun A => y ∈ A.1)).card := Finset.card_image_le
            _ = (LU'.filter (fun a => y ∈ a)).card := by
                apply Finset.card_bij (fun A _ => A.1)
                · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
                · intro A₁ _ A₂ _ h; exact Subtype.ext h
                · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
        have hdeg_le : (LU'.filter (fun a => y ∈ a)).card ≤ U.card - 1 := by
          let Sy := LU'.filter (fun a => y ∈ a)
          have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U).erase y) := by
            intro a₁ h₁ a₂ h₂ hne
            have h1' := Finset.mem_filter.mp h₁
            have h2' := Finset.mem_filter.mp h₂
            have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1'.1).1).1).2
            have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2'.1).1).1).2
            exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
              have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
              have hsub2 : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
                    (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
                · exact Finset.mem_inter.mpr ⟨h1'.2, h2'.2⟩
              have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub2
              have := hlin a₁ ha1L a₂ ha2L hne; omega
          calc Sy.card = ∑ _a ∈ Sy, 1 := by simp
            _ ≤ ∑ a ∈ Sy, ((a ∩ U).erase y).card := Finset.sum_le_sum fun a ha => by
                have ha' := Finset.mem_filter.mp ha
                have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha'.1).1).2
                rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨ha'.2, hyU⟩)]
                dsimp only [U] at h2 ⊢; omega
            _ = (Sy.biUnion (fun a => (a ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
            _ ≤ (U.erase y).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ w hw =>
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
            _ = U.card - 1 := Finset.card_erase_of_mem hyU
        exact hcol_le.trans hdeg_le
    _ = U.card * (U.card - 1) := by simp

lemma deg_LU'_y_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n))) {y : Fin n} (hyU : y ∈ Finset.univ \ b) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    (LU'.filter (fun a => y ∈ a)).card ≤ U.card - 1 := by
  intro U LU'
  let Sy := LU'.filter (fun a => y ∈ a)
  have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U).erase y) := by
    intro a₁ h₁ a₂ h₂ hne
    have h1' := Finset.mem_filter.mp h₁
    have h2' := Finset.mem_filter.mp h₂
    have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1'.1).1).1).2
    have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2'.1).1).1).2
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
      have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
      have hsub2 : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
        · exact Finset.mem_inter.mpr ⟨h1'.2, h2'.2⟩
      have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub2
      have := hlin a₁ ha1L a₂ ha2L hne; omega
  calc Sy.card = ∑ _a ∈ Sy, 1 := by simp
    _ ≤ ∑ a ∈ Sy, ((a ∩ U).erase y).card := Finset.sum_le_sum fun a ha => by
        have ha' := Finset.mem_filter.mp ha
        have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha'.1).1).2
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨ha'.2, hyU⟩)]
        dsimp only [U] at h2 ⊢; omega
    _ = (Sy.biUnion (fun a => (a ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
    _ ≤ (U.erase y).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ w hw =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
    _ = U.card - 1 := Finset.card_erase_of_mem hyU

lemma deg_G_add_two_mul_deg_LU'_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    {x : Fin n} (hxb : x ∈ b) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    (G.filter (fun p => p.1 = x)).card + 2 * (LU'.filter (fun a => x ∈ a)).card ≤ U.card := by
  intro U LU' G
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  let Gx := G.filter (fun p => p.1 = x)
  let Sx := LU'.filter (fun a => x ∈ a)
  let Gy := Gx.image Prod.snd
  have hGy_card : Gy.card = Gx.card := Finset.card_image_of_injOn fun p₁ h₁ p₂ h₂ heq =>
    Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
  have hpw : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
    intro a₁ h₁ a₂ h₂ hne
    have h1' := Finset.mem_filter.mp h₁
    have h2' := Finset.mem_filter.mp h₂
    have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1'.1).1).1).2
    have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2'.1).1).1).2
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
      have hwx : w ≠ x := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
      have hsub2 : ({w, x} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
        · exact Finset.mem_inter.mpr ⟨h1'.2, h2'.2⟩
      have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub2
      have := hlin a₁ ha1L a₂ ha2L hne; omega
  have hdisj : Disjoint Gy (Sx.biUnion (fun a => a ∩ U)) := by
    rw [Finset.disjoint_left]
    intro y hyG hyB
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hyG
    obtain ⟨a, haSx, hyaU⟩ := Finset.mem_biUnion.mp hyB
    have hpx : p.1 = x := (Finset.mem_filter.mp hp).2
    have hpG := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hpL : ({x, p.2} : Finset (Fin n)) ∈ L := hpx ▸ hpG.2
    have hyU : p.2 ∈ U := (Finset.mem_product.mp hpG.1).2
    have hxy : x ≠ p.2 := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
    have ha' := Finset.mem_filter.mp haSx
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha'.1).1).1).2
    have ha2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha'.1).1).2
    have hne : ({x, p.2} : Finset (Fin n)) ≠ a := fun h => by
      have hsub1 : ({x, p.2} ∩ U : Finset (Fin n)) ⊆ {p.2} := by
        intro z hz; have hz' := Finset.mem_inter.mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
        rcases hz'.1 with rfl | rfl
        · exact (Finset.disjoint_left.mp hbu_disj hxb hz'.2).elim
        · rfl
      have h1 : (({x, p.2} : Finset (Fin n)) ∩ U).card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
      rw [h] at h1; omega
    have hsub2 : ({x, p.2} : Finset (Fin n)) ⊆ ({x, p.2} : Finset (Fin n)) ∩ a := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, ha'.2⟩
      · exact Finset.mem_inter.mpr ⟨by simp, (Finset.mem_inter.mp hyaU).1⟩
    have h2le : 2 ≤ (({x, p.2} : Finset (Fin n)) ∩ a).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub2
    have := hlin _ hpL a haL hne; omega
  have hbi_ge : 2 * Sx.card ≤ (Sx.biUnion (fun a => a ∩ U)).card := by
    rw [Finset.card_biUnion hpw]
    calc 2 * Sx.card = ∑ _a ∈ Sx, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ Sx, (a ∩ U).card := Finset.sum_le_sum fun a ha =>
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1).2
  have hunion_sub : Gy ∪ Sx.biUnion (fun a => a ∩ U) ⊆ U := by
    refine Finset.union_subset ?_ (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, hGy_card] at hle
  change Gx.card + 2 * Sx.card ≤ U.card
  omega

lemma two_mul_Bcov_le_Ucov {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (c : Fin k) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    let cls := LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
    2 * (cls.biUnion (fun a => a ∩ b)).card ≤ (cls.biUnion (fun a => a ∩ U)).card := by
  intro U LU' cls
  have hB_le : (cls.biUnion (fun a => a ∩ b)).card ≤ cls.card := by
    calc (cls.biUnion (fun a => a ∩ b)).card
        ≤ ∑ a ∈ cls, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ cls, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          have hmem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).1
          exact hlin A.1 (Finset.mem_erase.mp hmem).2 b hb (Finset.mem_erase.mp hmem).1
      _ = cls.card := by simp
  have hU_ge : 2 * cls.card ≤ (cls.biUnion (fun a => a ∩ U)).card := by
    have hpw : (cls : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
      intro a₁ h₁ a₂ h₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂
      have hdisj : Disjoint A₁.1 A₂.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
        by_contra hne_int
        exact hcU_prop A₁ A₂ (fun h => hne (congrArg Subtype.val h))
          (Finset.nonempty_iff_ne_empty.mpr hne_int)
          ((Finset.mem_filter.mp hA₁).2.trans (Finset.mem_filter.mp hA₂).2.symm))
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
    rw [Finset.card_biUnion hpw]
    calc 2 * cls.card = ∑ _a ∈ cls, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ cls, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2
  omega

lemma bad_class_characterization {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hsurj : ∀ c : Fin k, ∃ A, cU A = c)
    (c : Fin k)
    (hbad :
      let U := Finset.univ \ b
      let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
      let cls := LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
      (cls.biUnion (fun a => a ∩ U)).card < (cls.biUnion (fun a => a ∩ b)).card + 2) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    let cls := LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
    ∃ A : LU', cU A = c ∧ cls = {A.1} ∧ (A.1 ∩ b).Nonempty ∧ (A.1 ∩ U).card = 2 ∧
      (cls.biUnion (fun a => a ∩ U)) = A.1 ∩ U ∧
      (cls.biUnion (fun a => a ∩ b)).card = 1 := by
  intro U LU' cls
  have hU_pw : (cls : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
    intro a₁ h₁ a₂ h₂ hne
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂
    have hdisj : Disjoint A₁.1 A₂.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
      by_contra hne_int
      exact hcU_prop A₁ A₂ (fun h => hne (congrArg Subtype.val h))
        (Finset.nonempty_iff_ne_empty.mpr hne_int)
        ((Finset.mem_filter.mp hA₁).2.trans (Finset.mem_filter.mp hA₂).2.symm))
    exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
  have hB_le : (cls.biUnion (fun a => a ∩ b)).card ≤ cls.card := by
    calc (cls.biUnion (fun a => a ∩ b)).card
        ≤ ∑ a ∈ cls, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ cls, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          have hmem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).1
          exact hlin A.1 (Finset.mem_erase.mp hmem).2 b hb (Finset.mem_erase.mp hmem).1
      _ = cls.card := by simp
  have hU_ge : 2 * cls.card ≤ (cls.biUnion (fun a => a ∩ U)).card := by
    rw [Finset.card_biUnion hU_pw]
    calc 2 * cls.card = ∑ _a ∈ cls, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ cls, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2
  obtain ⟨A, hAc⟩ := hsurj c
  have hAcls : A.1 ∈ cls := Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hAc⟩, rfl⟩
  have hcls_pos : 1 ≤ cls.card := Finset.card_pos.mpr ⟨A.1, hAcls⟩
  have hbad' : (cls.biUnion (fun a => a ∩ U)).card < (cls.biUnion (fun a => a ∩ b)).card + 2 := hbad
  have hcls_eq1 : cls.card = 1 := by omega
  obtain ⟨a₀, hcls_sing⟩ := Finset.card_eq_one.mp hcls_eq1
  have hAa0 : A.1 = a₀ := Finset.mem_singleton.mp (hcls_sing ▸ hAcls)
  rw [← hAa0] at hcls_sing
  have hU_eq : cls.biUnion (fun a => a ∩ U) = A.1 ∩ U := by rw [hcls_sing]; simp
  have hB_eq : cls.biUnion (fun a => a ∩ b) = A.1 ∩ b := by rw [hcls_sing]; simp
  have hAU2 : 2 ≤ (A.1 ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2
  have hmem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).1
  have hAb1 : (A.1 ∩ b).card ≤ 1 := hlin A.1 (Finset.mem_erase.mp hmem).2 b hb (Finset.mem_erase.mp hmem).1
  rw [hU_eq, hB_eq] at hbad'
  have hUcard : (A.1 ∩ U).card = 2 := by omega
  have hBcard : (A.1 ∩ b).card = 1 := by omega
  exact ⟨A, hAc, hcls_sing, Finset.card_pos.mp (by omega), hUcard, hU_eq, hB_eq ▸ hBcard⟩

/- ## Section 3: Right-Skip Hall Assignment for `t = 2` -/

/-- Unconditional Hall construction of `Skip : Fin k -> Finset (Fin n)` for `t = 2`,
given `I_0` covering all full-`LU_0`-degree vertices of `U`. -/
theorem exists_skip_plus2 {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_deg : ∀ y ∈ Finset.univ \ b,
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hsurj : ∀ c : Fin k, ∃ A, cU A = c)
    (hu3 : 3 ≤ (Finset.univ \ b).card) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
      LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
    let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
    let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
    let Bad : Finset (Fin k) := Finset.univ.filter (fun c => (Ucov c).card < (Bcov c).card + 2)
    ∃ Skip : Fin k → Finset (Fin n),
      (∀ c : Fin k, Skip c ⊆ U \ Ucov c) ∧
      (∀ c : Fin k, (Skip c).card = if c ∈ Bad then 1 else 0) ∧
      (∀ c : Fin k, (Bcov c).card + 2 ≤ (Ucov c).card + (Skip c).card) ∧
      (∀ y ∈ U, (Finset.univ.filter (fun c : Fin k => y ∈ Skip c)).card ≤
        (U.card - 1) - (LU'.filter (fun a => Disjoint a b ∧ y ∈ a)).card) := by
  intro U LU' classC Ucov Bcov Bad
  let slack : Fin n → ℕ := fun y => (U.card - 1) - (LU'.filter (fun a => Disjoint a b ∧ y ∈ a)).card
  have hslack_ge1 : ∀ y ∈ U, 1 ≤ slack y := fun y hyU => by
    have h1 : (LU'.filter (fun a => Disjoint a b ∧ y ∈ a)).card ≤ U.card - 2 := hI₀_deg y hyU
    have hu3' : 3 ≤ U.card := hu3
    dsimp only [slack]; omega
  have hslack_ge_dy : ∀ y ∈ U,
      (LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ slack y := by
    intro y hyU
    let T1 := LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
    let T0 := LU'.filter (fun a => Disjoint a b ∧ y ∈ a)
    have hdisj : Disjoint T1 T0 := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2
        (Finset.mem_filter.mp h2).2.1
    have hsub : T1 ∪ T0 ⊆ LU'.filter (fun a => y ∈ a) := by
      intro a ha
      rcases Finset.mem_union.mp ha with h1 | h2
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2.1⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.2⟩
    have hle : (T1 ∪ T0).card ≤ U.card - 1 := (Finset.card_le_card hsub).trans (deg_LU'_y_le L b hlin I₀ hyU)
    rw [Finset.card_union_of_disjoint hdisj] at hle
    dsimp only [slack, T1, T0] at hle ⊢
    omega
  have hbad_char : ∀ c ∈ Bad,
      ∃ A : LU', cU A = c ∧ classC c = {A.1} ∧ (A.1 ∩ b).Nonempty ∧ (A.1 ∩ U).card = 2 ∧
        Ucov c = A.1 ∩ U ∧ (Bcov c).card = 1 :=
    fun c hc => bad_class_characterization L b hb hlin I₀ cU hcU_prop hsurj c (Finset.mem_filter.mp hc).2
  let avail : Bad → Finset (Fin n × ℕ) := fun c =>
    (U \ Ucov c.1).biUnion (fun y => (Finset.range (slack y)).image (fun i => (y, i)))
  have hhall : ∀ S : Finset Bad, S.card ≤ (S.biUnion avail).card := by
    intro S
    let NU : Finset (Fin n) := S.biUnion (fun c => U \ Ucov c.1)
    have hNU_sub : NU ⊆ U := Finset.biUnion_subset.mpr fun _ _ => Finset.sdiff_subset
    have hbi_eq : S.biUnion avail =
        NU.biUnion (fun y => (Finset.range (slack y)).image (fun i => (y, i))) := by
      ext p
      simp only [Finset.mem_biUnion, avail, NU]
      constructor
      · rintro ⟨c, hcS, y, hyU, hp⟩
        exact ⟨y, ⟨c, hcS, hyU⟩, hp⟩
      · rintro ⟨y, ⟨c, hcS, hyU⟩, hp⟩
        exact ⟨c, hcS, y, hyU, hp⟩
    have hpw_y : (NU : Set (Fin n)).PairwiseDisjoint
        (fun y => (Finset.range (slack y)).image (fun i => (y, i))) := by
      intro y₁ _ y₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (Prod.mk.inj heq).1.symm
    have hcard_rhs : (S.biUnion avail).card = ∑ y ∈ NU, slack y := by
      rw [hbi_eq, Finset.card_biUnion hpw_y]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
    rw [hcard_rhs]
    by_cases hS0 : S.card = 0
    · omega
    · by_cases hS1 : S.card = 1
      · obtain ⟨c₀, rfl⟩ := Finset.card_eq_one.mp hS1
        obtain ⟨A₀, _, _, _, hAU2, hUcov_eq, _⟩ := hbad_char c₀.1 c₀.2
        have hNU_eq : NU = U \ Ucov c₀.1 := by simp [NU]
        have hNU_card : NU.card = U.card - 2 := by
          rw [hNU_eq, hUcov_eq, Finset.card_sdiff_of_subset Finset.inter_subset_right, hAU2]
        have hu3' : 3 ≤ U.card := hu3
        calc ({c₀} : Finset Bad).card = 1 := Finset.card_singleton c₀
          _ ≤ NU.card := by omega
          _ = ∑ _y ∈ NU, 1 := by simp
          _ ≤ ∑ y ∈ NU, slack y := Finset.sum_le_sum fun y hy => hslack_ge1 y (hNU_sub hy)
      · have hSge2 : 1 < S.card := by omega
        obtain ⟨c₁, hc₁S, c₂, hc₂S, hc12⟩ := Finset.one_lt_card.mp hSge2
        obtain ⟨A₁, hA₁c, _, _, _, hU₁_eq, _⟩ := hbad_char c₁.1 c₁.2
        obtain ⟨A₂, hA₂c, _, _, _, hU₂_eq, _⟩ := hbad_char c₂.1 c₂.2
        have hA12 : A₁.1 ≠ A₂.1 := fun h => hc12 (Subtype.ext (hA₁c.symm.trans ((congrArg cU (Subtype.ext h)).trans hA₂c)))
        have hA1L : A₁.1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp A₁.2).1).1).2
        have hA2L : A₂.1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp A₂.2).1).1).2
        have hinter_le1 : (Ucov c₁.1 ∩ Ucov c₂.1).card ≤ 1 := by
          have hsub : Ucov c₁.1 ∩ Ucov c₂.1 ⊆ A₁.1 ∩ A₂.1 := by
            rw [hU₁_eq, hU₂_eq]
            exact Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left
          exact (Finset.card_le_card hsub).trans (hlin A₁.1 hA1L A₂.1 hA2L hA12)
        have hU_sdiff_NU_le1 : (U \ NU).card ≤ 1 := by
          have hsub : U \ NU ⊆ Ucov c₁.1 ∩ Ucov c₂.1 := by
            intro y hy
            have hyU := (Finset.mem_sdiff.mp hy).1
            have hynNU := (Finset.mem_sdiff.mp hy).2
            refine Finset.mem_inter.mpr ⟨?_, ?_⟩
            · by_contra hn1
              exact hynNU (Finset.mem_biUnion.mpr ⟨c₁, hc₁S, Finset.mem_sdiff.mpr ⟨hyU, hn1⟩⟩)
            · by_contra hn2
              exact hynNU (Finset.mem_biUnion.mpr ⟨c₂, hc₂S, Finset.mem_sdiff.mpr ⟨hyU, hn2⟩⟩)
          exact (Finset.card_le_card hsub).trans hinter_le1
        have hcov_ge1 : ∀ c ∈ S, 1 ≤ (Ucov c.1 ∩ NU).card := by
          intro c _
          obtain ⟨A, _, _, _, hAU2, hUc_eq, _⟩ := hbad_char c.1 c.2
          have hUc_sub : Ucov c.1 ⊆ U := hUc_eq ▸ Finset.inter_subset_right
          have hpart : (Ucov c.1 ∩ NU).card + (Ucov c.1 \ NU).card = (Ucov c.1).card := by
            rw [add_comm]; exact Finset.card_sdiff_add_card_inter _ _
          have hsdiff_le : (Ucov c.1 \ NU).card ≤ (U \ NU).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff hUc_sub (Finset.Subset.refl _))
          have hUc2 : (Ucov c.1).card = 2 := by rw [hUc_eq, hAU2]
          omega
        have hdouble : ∑ c ∈ S, (Ucov c.1 ∩ NU).card =
            ∑ y ∈ NU, (S.filter (fun c => y ∈ Ucov c.1)).card := by
          calc ∑ c ∈ S, (Ucov c.1 ∩ NU).card
              = ∑ c ∈ S, ∑ y ∈ NU, if y ∈ Ucov c.1 then 1 else 0 := by
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext y; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
            _ = ∑ y ∈ NU, ∑ c ∈ S, if y ∈ Ucov c.1 then 1 else 0 := Finset.sum_comm
            _ = ∑ y ∈ NU, (S.filter (fun c => y ∈ Ucov c.1)).card := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_boole, Nat.cast_id]
        have hdeg_y : ∀ y ∈ NU, (S.filter (fun c => y ∈ Ucov c.1)).card ≤ slack y := by
          intro y hyNU
          let pickA : Bad → Finset (Fin n) := fun c => (hbad_char c.1 c.2).choose.1
          have hmap : (S.filter (fun c => y ∈ Ucov c.1)).image pickA ⊆
              LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) := by
            intro a ha
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
            have hspec := (hbad_char c.1 c.2).choose_spec
            have hyUc : y ∈ Ucov c.1 := (Finset.mem_filter.mp hc).2
            rw [hspec.2.2.2.2.1] at hyUc
            exact Finset.mem_filter.mpr ⟨(hbad_char c.1 c.2).choose.2, (Finset.mem_inter.mp hyUc).1, hspec.2.2.1⟩
          have hinj : Set.InjOn pickA ((S.filter (fun c => y ∈ Ucov c.1)) : Set Bad) := by
            intro c₁ _ c₂ _ heq
            have h1 := (hbad_char c₁.1 c₁.2).choose_spec.1
            have h2 := (hbad_char c₂.1 c₂.2).choose_spec.1
            have hsubeq : (hbad_char c₁.1 c₁.2).choose = (hbad_char c₂.1 c₂.2).choose := Subtype.ext heq
            exact Subtype.ext (h1.symm.trans ((congrArg cU hsubeq).trans h2))
          calc (S.filter (fun c => y ∈ Ucov c.1)).card
              = ((S.filter (fun c => y ∈ Ucov c.1)).image pickA).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card := Finset.card_le_card hmap
            _ ≤ slack y := hslack_ge_dy y (hNU_sub hyNU)
        calc S.card = ∑ _c ∈ S, 1 := by simp
          _ ≤ ∑ c ∈ S, (Ucov c.1 ∩ NU).card := Finset.sum_le_sum hcov_ge1
          _ = ∑ y ∈ NU, (S.filter (fun c => y ∈ Ucov c.1)).card := hdouble
          _ ≤ ∑ y ∈ NU, slack y := Finset.sum_le_sum hdeg_y
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail).mp hhall
  let Skip : Fin k → Finset (Fin n) := fun c =>
    if h : c ∈ Bad then {(f ⟨c, h⟩).1} else ∅
  refine ⟨Skip, ?_, ?_, ?_, ?_⟩
  · intro c
    dsimp only [Skip]
    split_ifs with h
    · obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.mp (hfmem ⟨c, h⟩)
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp
      have hfst : (f ⟨c, h⟩).1 = y := (Prod.mk.inj heq).1.symm
      rw [hfst]
      exact Finset.singleton_subset_iff.mpr hy
    · exact Finset.empty_subset _
  · intro c
    dsimp only [Skip]
    split_ifs <;> simp
  · intro c
    dsimp only [Skip]
    by_cases h : c ∈ Bad
    · rw [dif_pos h, Finset.card_singleton]
      obtain ⟨_, _, _, _, hAU2, hUc_eq, hBc1⟩ := hbad_char c h
      rw [hUc_eq, hAU2, hBc1]
    · rw [dif_neg h, Finset.card_empty]
      have hnot : ¬ (Ucov c).card < (Bcov c).card + 2 := fun hlt =>
        h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      omega
  · intro y _
    let C_y := Finset.univ.filter (fun c : Fin k => y ∈ Skip c)
    let toIdx : Fin k → ℕ := fun c => if h : c ∈ Bad then (f ⟨c, h⟩).2 else 0
    have hmap : C_y.image toIdx ⊆ Finset.range (slack y) := by
      intro i hi
      obtain ⟨c, hcCy, rfl⟩ := Finset.mem_image.mp hi
      have hySkip : y ∈ Skip c := (Finset.mem_filter.mp hcCy).2
      have hcBad : c ∈ Bad := by
        by_contra hn; dsimp only [Skip] at hySkip; rw [dif_neg hn] at hySkip
        exact Finset.notMem_empty _ hySkip
      dsimp only [Skip] at hySkip; rw [dif_pos hcBad, Finset.mem_singleton] at hySkip
      dsimp only [toIdx]; rw [dif_pos hcBad]
      obtain ⟨y', _, hp⟩ := Finset.mem_biUnion.mp (hfmem ⟨c, hcBad⟩)
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hp
      have h1 : y' = (f ⟨c, hcBad⟩).1 := (Prod.mk.inj heq).1
      have h1' : y' = y := h1.trans hySkip.symm
      have h2 : j = (f ⟨c, hcBad⟩).2 := (Prod.mk.inj heq).2
      rw [← h2, ← h1']
      exact hj
    have hinj : Set.InjOn toIdx (C_y : Set (Fin k)) := by
      intro c₁ h₁ c₂ h₂ heq
      have hy1 : y ∈ Skip c₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have hy2 : y ∈ Skip c₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      have hb1 : c₁ ∈ Bad := by
        by_contra hn; dsimp only [Skip] at hy1; rw [dif_neg hn] at hy1; exact Finset.notMem_empty _ hy1
      have hb2 : c₂ ∈ Bad := by
        by_contra hn; dsimp only [Skip] at hy2; rw [dif_neg hn] at hy2; exact Finset.notMem_empty _ hy2
      dsimp only [Skip] at hy1 hy2
      rw [dif_pos hb1, Finset.mem_singleton] at hy1
      rw [dif_pos hb2, Finset.mem_singleton] at hy2
      dsimp only [toIdx] at heq
      rw [dif_pos hb1, dif_pos hb2] at heq
      have hfeq : f ⟨c₁, hb1⟩ = f ⟨c₂, hb2⟩ := Prod.ext (hy1.symm.trans hy2) heq
      exact congrArg Subtype.val (hfinj hfeq)
    calc C_y.card = (C_y.image toIdx).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (slack y)).card := Finset.card_le_card hmap
      _ = slack y := Finset.card_range _

/- ## Section 4: 1-Forbidden-Bin Hall Assignment for `B_1*` -/

/-- Assigns every vertex `x in B_1*` (degree 1 in `LU'`) to one color `c` with `x notin Bcov c`
respecting bin capacities `cap c`. -/
lemma exists_b1_assign {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (B1 : Finset (Fin n))
    (hB1_sub : B1 ⊆ b)
    (hB1_deg1 : ∀ x ∈ B1,
      ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => x ∈ a)).card = 1)
    (cap : Fin k → ℕ)
    (hcap_ub : ∀ c : Fin k, cap c ≤ (Finset.univ \ b).card - 2 -
      (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card)
    (hsum_B1 : B1.card ≤ ∑ c : Fin k, cap c)
    (hsum_u3 : (Finset.univ \ b).card - 3 ≤ ∑ c : Fin k, cap c) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    let Bcov : Fin k → Finset (Fin n) := fun c =>
      (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b)
    ∃ X₁ : Fin k → Finset (Fin n),
      (∀ c : Fin k, X₁ c ⊆ B1) ∧
      (∀ c : Fin k, ∀ x ∈ X₁ c, x ∉ Bcov c) ∧
      (∀ c : Fin k, (X₁ c).card ≤ cap c) ∧
      (∀ x ∈ B1, 1 ≤ (Finset.univ.filter (fun c : Fin k => x ∈ X₁ c)).card) ∧
      (∑ c : Fin k, (X₁ c).card = B1.card) := by
  intro U LU' Bcov
  let Ucov : Fin k → Finset (Fin n) := fun c =>
    (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ U)
  have hex_uniq : ∀ x ∈ B1, ∃ A : LU', x ∈ A.1 ∧ ∀ B : LU', x ∈ B.1 → B = A := by
    intro x hx
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (hB1_deg1 x hx)
    have ha_mem : a ∈ LU'.filter (fun e => x ∈ e) := ha_eq ▸ Finset.mem_singleton_self a
    have haLU' : a ∈ LU' := (Finset.mem_filter.mp ha_mem).1
    have hxa : x ∈ a := (Finset.mem_filter.mp ha_mem).2
    refine ⟨⟨a, haLU'⟩, hxa, fun B hxB => ?_⟩
    have hBmem : B.1 ∈ LU'.filter (fun e => x ∈ e) := Finset.mem_filter.mpr ⟨B.2, hxB⟩
    rw [ha_eq, Finset.mem_singleton] at hBmem
    exact Subtype.ext hBmem
  let forbCol : B1 → Fin k := fun x => cU (hex_uniq x.1 x.2).choose
  have hforb_prop : ∀ x : B1, ∀ c : Fin k, c ≠ forbCol x → x.1 ∉ Bcov c := by
    intro x c hne hxB
    obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxB
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp haC
    have hBc : cU B = c := (Finset.mem_filter.mp hB).2
    have hBeq := (hex_uniq x.1 x.2).choose_spec.2 B (Finset.mem_inter.mp hxa).1
    exact hne (hBc.symm.trans (congrArg cU hBeq))
  have hmem_Bcov : ∀ x : B1, x.1 ∈ Bcov (forbCol x) := by
    intro x
    set A := (hex_uniq x.1 x.2).choose
    have hxA : x.1 ∈ A.1 := (hex_uniq x.1 x.2).choose_spec.1
    exact Finset.mem_biUnion.mpr ⟨A.1, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩,
      Finset.mem_inter.mpr ⟨hxA, hB1_sub x.2⟩⟩
  let avail : B1 → Finset (Fin k × ℕ) := fun x =>
    (Finset.univ.erase (forbCol x)).biUnion (fun c => (Finset.range (cap c)).image (fun i => (c, i)))
  have hhall : ∀ S : Finset B1, S.card ≤ (S.biUnion avail).card := by
    intro S
    by_cases hS0 : S.card = 0
    · omega
    · obtain ⟨x₀, hx₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hpw_c : ∀ C : Finset (Fin k),
          (C : Set (Fin k)).PairwiseDisjoint (fun c => (Finset.range (cap c)).image (fun i => (c, i))) := by
        intro C c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (Prod.mk.inj heq).1.symm
      have hcard_C : ∀ C : Finset (Fin k),
          (C.biUnion (fun c => (Finset.range (cap c)).image (fun i => (c, i)))).card = ∑ c ∈ C, cap c := by
        intro C
        rw [Finset.card_biUnion (hpw_c C)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
      by_cases hdiff : ∃ x₁ ∈ S, forbCol x₁ ≠ forbCol x₀
      · obtain ⟨x₁, hx₁S, hne⟩ := hdiff
        have hsub : (Finset.univ : Finset (Fin k)).biUnion
            (fun c => (Finset.range (cap c)).image (fun i => (c, i))) ⊆ S.biUnion avail := by
          intro p hp
          obtain ⟨c, _, hpc⟩ := Finset.mem_biUnion.mp hp
          by_cases hc : c = forbCol x₀
          · exact Finset.mem_biUnion.mpr ⟨x₁, hx₁S, Finset.mem_biUnion.mpr
              ⟨c, Finset.mem_erase.mpr ⟨hc ▸ hne.symm, Finset.mem_univ _⟩, hpc⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨x₀, hx₀S, Finset.mem_biUnion.mpr
              ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩, hpc⟩⟩
        have hSle : S.card ≤ B1.card := by
          have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
        calc S.card ≤ B1.card := hSle
          _ ≤ ∑ c : Fin k, cap c := hsum_B1
          _ = ((Finset.univ : Finset (Fin k)).biUnion
              (fun c => (Finset.range (cap c)).image (fun i => (c, i)))).card := (hcard_C Finset.univ).symm
          _ ≤ (S.biUnion avail).card := Finset.card_le_card hsub
      · push Not at hdiff
        set c₀ := forbCol x₀
        have hsub : (Finset.univ.erase c₀).biUnion
            (fun c => (Finset.range (cap c)).image (fun i => (c, i))) ⊆ S.biUnion avail :=
          Finset.subset_biUnion_of_mem avail hx₀S
        have hS_le_Bcov : S.card ≤ (Bcov c₀).card := by
          have hmap : S.image Subtype.val ⊆ Bcov c₀ := by
            intro v hv
            obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hv
            have hfx : forbCol x = c₀ := hdiff x hxS
            exact hfx ▸ hmem_Bcov x
          calc S.card = (S.image Subtype.val).card := (Finset.card_image_of_injective S Subtype.val_injective).symm
            _ ≤ (Bcov c₀).card := Finset.card_le_card hmap
        have h2B := two_mul_Bcov_le_Ucov L b hb hlin I₀ cU hcU_prop c₀
        have hcap_c0 : cap c₀ ≤ U.card - 2 - (Ucov c₀).card := hcap_ub c₀
        have hsum_er : ∑ c ∈ Finset.univ.erase c₀, cap c + cap c₀ = ∑ c : Fin k, cap c := by
          rw [add_comm]; exact Finset.add_sum_erase Finset.univ cap (Finset.mem_univ c₀)
        have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hx₀S⟩
        have hS_le_B1 : S.card ≤ B1.card := by
          have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
        have hsum_u3' : U.card - 3 ≤ ∑ c : Fin k, cap c := hsum_u3
        have hle_er : S.card ≤ ∑ c ∈ Finset.univ.erase c₀, cap c := by
          change 2 * (Bcov c₀).card ≤ (Ucov c₀).card at h2B
          omega
        calc S.card ≤ ∑ c ∈ Finset.univ.erase c₀, cap c := hle_er
          _ = ((Finset.univ.erase c₀).biUnion
              (fun c => (Finset.range (cap c)).image (fun i => (c, i)))).card := (hcard_C _).symm
          _ ≤ (S.biUnion avail).card := Finset.card_le_card hsub
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail).mp hhall
  let X₁ : Fin k → Finset (Fin n) := fun c =>
    (Finset.univ.filter (fun x : B1 => (g x).1 = c)).image Subtype.val
  refine ⟨X₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro c v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2
  · intro c v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hgc : (g x).1 = c := (Finset.mem_filter.mp hx).2
    obtain ⟨c', hc', hgp⟩ := Finset.mem_biUnion.mp (hgmem x)
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hgp
    have hc'eq : c' = c := (Prod.mk.inj heq).1.trans hgc
    exact hforb_prop x c (hc'eq ▸ (Finset.mem_erase.mp hc').1)
  · intro c
    let Fc := Finset.univ.filter (fun x : B1 => (g x).1 = c)
    have hcard_eq : (X₁ c).card = Fc.card := Finset.card_image_of_injective Fc Subtype.val_injective
    have hmap : Fc.image (fun x => (g x).2) ⊆ Finset.range (cap c) := by
      intro i hi
      obtain ⟨x, hxFc, rfl⟩ := Finset.mem_image.mp hi
      have hgc : (g x).1 = c := (Finset.mem_filter.mp hxFc).2
      obtain ⟨c', _, hgp⟩ := Finset.mem_biUnion.mp (hgmem x)
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hgp
      have hc'eq : c' = c := (Prod.mk.inj heq).1.trans hgc
      have hjeq : j = (g x).2 := (Prod.mk.inj heq).2
      rw [← hjeq, ← hc'eq]; exact hj
    have hinj : Set.InjOn (fun x => (g x).2) (Fc : Set B1) := by
      intro x₁ h₁ x₂ h₂ heq
      have h1 : (g x₁).1 = c := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have h2 : (g x₂).1 = c := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      exact hginj (Prod.ext (h1.trans h2.symm) heq)
    rw [hcard_eq]
    calc Fc.card = (Fc.image (fun x => (g x).2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (cap c)).card := Finset.card_le_card hmap
      _ = cap c := Finset.card_range _
  · intro x hxB1
    refine Finset.card_pos.mpr ⟨(g ⟨x, hxB1⟩).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨⟨x, hxB1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · calc ∑ c : Fin k, (X₁ c).card
        = ∑ c : Fin k, (Finset.univ.filter (fun x : B1 => (g x).1 = c)).card :=
          Finset.sum_congr rfl fun c _ => Finset.card_image_of_injective _ Subtype.val_injective
      _ = (Finset.univ : Finset B1).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp
          · intro c₁ _ c₂ _ hne
            exact Finset.disjoint_left.mpr fun x h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ = B1.card := by rw [Finset.card_univ, Fintype.card_coe]

/- ## Section 5: Unified Stage 1 + Stage 2 Greedy Matching Engine (Arbitrary `t >= 1`) -/

set_option maxHeartbeats 800000 in
/-- Unified Stage 1 + Stage 2 matching extraction for arbitrary `t >= 1` (`k = |b| + t`,
`F = u - 1 - t`), given any right-skip assignment `Skip` and left-cover assignment `X`. -/
theorem exists_matchings_general_t {n k t : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hk : k = b.card + t)
    (_htu : t + 1 ≤ (Finset.univ \ b).card)
    (Skip : Fin k → Finset (Fin n))
    (hSkip_sub : ∀ c : Fin k, Skip c ⊆ (Finset.univ \ b) \
      (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))))
    (hSkip_gap : ∀ c : Fin k,
      (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b)).card + t ≤
      (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card +
      (Skip c).card)
    (hSkip_slack : ∀ y ∈ Finset.univ \ b,
      (Finset.univ.filter (fun c : Fin k => y ∈ Skip c)).card ≤
        ((Finset.univ \ b).card - 1) -
        ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => Disjoint a b ∧ y ∈ a)).card)
    (X : Fin k → Finset (Fin n))
    (hX_sub_b : ∀ c : Fin k, X c ⊆ b)
    (hX_avoid : ∀ c : Fin k, ∀ x ∈ X c,
      x ∉ (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b)))
    (hX_cap : ∀ c : Fin k, (X c).card ≤
      (((Finset.univ \ b) \
        (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b)))) \
        Skip c).card - t)
    (hX_cov : ∀ x ∈ b,
      (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
        (fun p => p.1 = x)).card - ((Finset.univ \ b).card - 1 - t) ≤
      (Finset.univ.filter (fun c : Fin k => x ∈ X c)).card) :
    ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c : Fin k, M c ⊆ (b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) ∧
      (∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c : Fin k, ∀ e ∈ M c,
        e.1 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b) ∧
        e.2 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))) ∧
      (∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ x : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.1 = x)).card ≤ n - 1 - k) ∧
      (∀ y : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.2 = y)).card ≤ n - 1 - k) := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' : Finset (Finset (Fin n)) := LU \ I₀
  let F : ℕ := n - 1 - k
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  let TargetU : Fin k → Finset (Fin n) := fun c => (U \ Ucov c) \ Skip c
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have hF_eq : F = u - 1 - t := by dsimp only [F]; omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  have hTarget_card : ∀ c : Fin k, (TargetU c).card + (Ucov c).card + (Skip c).card = u := by
    intro c
    have h1 := Finset.card_sdiff_add_card_eq_card (hSkip_sub c)
    have h2 := Finset.card_sdiff_add_card_eq_card (hUcov_sub c)
    change (TargetU c).card + (Skip c).card = (U \ Ucov c).card at h1
    change (U \ Ucov c).card + (Ucov c).card = u at h2
    omega
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ x ∈ b, ∃ y ∈ U, a = {x, y} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 =>
        haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    have hcb1 : (a ∩ b).card = 1 := by omega
    have hcu1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcu1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    refine ⟨x, hxb, y, hyU, ?_⟩
    ext z
    have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzb : z ∈ b <;> tauto
    rw [hunion, hx, hy]; simp
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => Disjoint a b ∧ y ∈ a)
  have hG_deg_y : ∀ y ∈ U, (G.filter (fun p => p.2 = y)).card + (Ty y).card = b.card := by
    intro y hyU
    let badX := b.filter (fun x => (x, y) ∉ G)
    let goodX := b.filter (fun x => (x, y) ∈ G)
    have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
    have hgood_eq : goodX.card = (G.filter (fun p => p.2 = y)).card := by
      rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      congr 1; ext ⟨x, y'⟩
      simp only [goodX, Finset.mem_image, Finset.mem_filter, hG_mem]
      constructor
      · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
      · rintro ⟨⟨hx', _, hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hyU, hL⟩, rfl⟩
    have hbad_eq : badX.card = (Ty y).card := by
      have hex_line : ∀ x ∈ badX, ∃ a ∈ Ty y, x ∈ a := by
        intro x hx
        have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
        have hnotG : (x, y) ∉ G := (Finset.mem_filter.mp hx).2
        obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
        have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
        have heLU : e ∈ LU := by
          by_contra hnotLU
          obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb hnotLU
          have hxx' : x = x' := by
            have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_right (hne_of_bU x hxb y' hy'U)
          have hyy' : y = y' := by
            have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
          exact hnotG ((hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩)
        have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩, hxe⟩
      let toLine : Fin n → Finset (Fin n) := fun x => if h : x ∈ badX then (hex_line x h).choose else ∅
      apply Finset.card_bij (fun x _ => toLine x)
      · intro x hx; dsimp only [toLine]; rw [dif_pos hx]; exact (hex_line x hx).choose_spec.1
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [toLine] at heq; rw [dif_pos hx₁, dif_pos hx₂] at heq
        set a := (hex_line x₁ hx₁).choose
        have ha1 := (hex_line x₁ hx₁).choose_spec
        have ha2 := (hex_line x₂ hx₂).choose_spec
        have hx1b : x₁ ∈ b := (Finset.mem_filter.mp hx₁).1
        have hx2b : x₂ ∈ b := (Finset.mem_filter.mp hx₂).1
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).1
        by_contra hne
        have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha1.2, hx1b⟩
          · exact Finset.mem_inter.mpr ⟨heq ▸ ha2.2, hx2b⟩
        have h2le : 2 ≤ (a ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        have := hlin a haL b hb hab; omega
      · intro a ha
        obtain ⟨haLU', hya, ⟨x, hxab⟩⟩ := Finset.mem_filter.mp ha
        obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
        have hx_bad : x ∈ badX := by
          refine Finset.mem_filter.mpr ⟨hxb, fun hxG => ?_⟩
          have hpairL : ({x, y} : Finset (Fin n)) ∈ L := ((hG_mem (x, y)).mp hxG).2.2
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
          have ha_card : 3 ≤ a.card := by
            have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).2
            have hx_nU : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
            have := Finset.card_le_card (Finset.insert_subset hxa (Finset.inter_subset_left : a ∩ U ⊆ a))
            rw [Finset.card_insert_of_notMem hx_nU] at this; omega
          have hne : a ≠ {x, y} := fun h => by rw [h, Finset.card_pair (hne_of_bU x hxb y hyU)] at ha_card; omega
          have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ {x, y} := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
          have h2le : 2 ≤ (a ∩ {x, y}).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
          have := hlin a haL {x, y} hpairL hne; omega
        refine ⟨x, hx_bad, ?_⟩
        dsimp only [toLine]; rw [dif_pos hx_bad]
        set a' := (hex_line x hx_bad).choose
        have ha'1 := (hex_line x hx_bad).choose_spec
        have ha'L : a' ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha'1.1).1).1).1).2
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
        by_contra hne
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a' ∩ a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha'1.2, hxa⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha'1.1).2.1, hya⟩
        have h2le : 2 ≤ (a' ∩ a).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
        have := hlin a' ha'L a haL hne; omega
    change goodX.card + badX.card = b.card at hpart
    omega
  let needL : Fin n → ℕ := fun x => (G.filter (fun p => p.1 = x)).card - F
  let needU : Fin n → ℕ := fun y => (b.card - (Ty y).card) - F
  have hex_M : ∀ j ≤ k, ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c, M c ⊆ G) ∧
      (∀ c, j ≤ c.val → M c = ∅) ∧
      (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ y ∈ U, min (needU y) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∈ TargetU c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card) ∧
      (∀ x ∈ b, min (needL x) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ x ∈ X c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c)).card) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, fun _ _ => by simp, fun _ _ => by simp⟩
    | succ j ih =>
      intro hj1
      obtain ⟨M, hMG, hMempty, hMmatch, hMavoid, hMdisj, hMneedU, hMneedB⟩ := ih (by omega)
      let c₀ : Fin k := ⟨j, by omega⟩
      let prevC : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => c.val < j)
      let prevE : Finset (Fin n × Fin n) := prevC.biUnion M
      let matchedU : Fin n → ℕ := fun y =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card
      let matchedB : Fin n → ℕ := fun x =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c)).card
      -- Stage 1: match NeedX = {x in X c₀ | matchedB x < needL x} into TargetU c₀
      let NeedX : Finset (Fin n) := (X c₀).filter (fun x => matchedB x < needL x)
      have hex_M1 : ∀ W ⊆ NeedX, ∃ M₁ : Finset (Fin n × Fin n),
          M₁ ⊆ G ∧ Disjoint M₁ prevE ∧
          (∀ e₁ ∈ M₁, ∀ e₂ ∈ M₁, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₁, e.1 ∈ W ∧ e.2 ∈ TargetU c₀) ∧
          (∀ x ∈ W, ∃ y, (x, y) ∈ M₁) ∧ M₁.card = W.card := by
        intro W
        induction W using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
            fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
        | @insert x W hxW ihW =>
          intro hsub
          have hxNeed : x ∈ NeedX := hsub (Finset.mem_insert_self x W)
          have hWsub : W ⊆ NeedX := (Finset.subset_insert x W).trans hsub
          obtain ⟨M₁', hM1G, hM1prev, hM1match, hM1dom, hM1cov, hM1card⟩ := ihW hWsub
          have hxXc0 : x ∈ X c₀ := (Finset.mem_filter.mp hxNeed).1
          have hxb : x ∈ b := hX_sub_b c₀ hxXc0
          have hxlt : matchedB x < needL x := (Finset.mem_filter.mp hxNeed).2
          let badY : Finset (Fin n) := U.filter (fun y => (x, y) ∉ G)
          let usedPrevY : Finset (Fin n) := (prevE.filter (fun p => p.1 = x)).image Prod.snd
          let usedCurY : Finset (Fin n) := M₁'.image Prod.snd
          let ForbY : Finset (Fin n) := badY ∪ usedPrevY ∪ usedCurY
          have hbadY_card : badY.card + (G.filter (fun p => p.1 = x)).card = u := by
            have hpart := Finset.card_filter_add_card_filter_not (s := U) (fun y => (x, y) ∈ G)
            have hgood : (U.filter (fun y => (x, y) ∈ G)).card = (G.filter (fun p => p.1 = x)).card := by
              rw [← Finset.card_image_of_injOn (f := fun y => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).2)]
              congr 1; ext ⟨x', y⟩
              simp only [Finset.mem_image, Finset.mem_filter, hG_mem]
              constructor
              · rintro ⟨y', ⟨hy', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hxb, hy', hL⟩, rfl⟩
              · rintro ⟨⟨_, hy', hL⟩, rfl⟩; exact ⟨y, ⟨hy', hxb, hy', hL⟩, rfl⟩
            change (U.filter (fun y => (x, y) ∈ G)).card + badY.card = u at hpart
            omega
          have hPrevY_le : usedPrevY.card ≤ matchedB x := by
            have hsubP : prevE.filter (fun p => p.1 = x) ⊆
                (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c)).attach.image
                  (fun c => (x, ((Finset.mem_filter.mp c.2).2.2).choose)) := by
              intro ⟨x', y'⟩ hp
              obtain ⟨hpE, rfl⟩ := Finset.mem_filter.mp hp
              obtain ⟨c, hcprev, hpc⟩ := Finset.mem_biUnion.mp hpE
              have hclt : c.val < j := (Finset.mem_filter.mp hcprev).2
              have hcmem : c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x', y) ∈ M c) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclt, y', hpc⟩
              refine Finset.mem_image.mpr ⟨⟨c, hcmem⟩, Finset.mem_attach _ _, ?_⟩
              have hspec := ((Finset.mem_filter.mp hcmem).2.2).choose_spec
              have hy_eq : ((Finset.mem_filter.mp hcmem).2.2).choose = y' := by
                by_contra hne
                exact (hMmatch c _ hspec _ hpc (fun h => hne (Prod.mk.inj h).2)).1 rfl
              exact Prod.ext rfl hy_eq
            exact Finset.card_image_le.trans
              ((Finset.card_le_card hsubP).trans (Finset.card_image_le.trans (by rw [Finset.card_attach])))
          have hCurY_le : usedCurY.card ≤ (X c₀).card - 1 := by
            have hW_er : W ⊆ (X c₀).erase x := fun w hw =>
              Finset.mem_erase.mpr ⟨fun h => hxW (h ▸ hw), (Finset.mem_filter.mp (hWsub hw)).1⟩
            have hle := Finset.card_le_card hW_er
            rw [Finset.card_erase_of_mem hxXc0] at hle
            exact Finset.card_image_le.trans (hM1card ▸ hle)
          have hForb_lt : ForbY.card < (TargetU c₀).card := by
            have hcap := hX_cap c₀
            change (X c₀).card ≤ (TargetU c₀).card - t at hcap
            have hXpos : 1 ≤ (X c₀).card := Finset.card_pos.mpr ⟨x, hxXc0⟩
            have hu_le : ForbY.card ≤ badY.card + usedPrevY.card + usedCurY.card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
            dsimp only [needL] at hxlt
            omega
          have hdiff_pos : 0 < ((TargetU c₀) \ ForbY).card := by
            have h1 := Finset.card_sdiff_add_card_inter (TargetU c₀) ForbY
            have h2 : ((TargetU c₀) ∩ ForbY).card ≤ ForbY.card := Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiff_pos
          have hyTar : y ∈ TargetU c₀ := (Finset.mem_sdiff.mp hy).1
          have hy_nForb : y ∉ ForbY := (Finset.mem_sdiff.mp hy).2
          have hyU : y ∈ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyTar).1).1
          have hxyG : (x, y) ∈ G := by
            by_contra hnG
            exact hy_nForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyU, hnG⟩)))
          have hxy_nPrev : (x, y) ∉ prevE := fun h =>
            hy_nForb (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)))
          have hxy_nM1 : (x, y) ∉ M₁' := fun h =>
            hy_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩))
          refine ⟨insert (x, y) M₁', Finset.insert_subset hxyG hM1G,
            Finset.disjoint_insert_left.mpr ⟨hxy_nPrev, hM1prev⟩, ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h1' <;> rcases Finset.mem_insert.mp h₂ with rfl | h2'
            · exact (hne rfl).elim
            · exact ⟨fun h => by dsimp only at h; exact hxW (h ▸ (hM1dom e₂ h2').1),
                fun h => hy_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₂, h2', h.symm⟩))⟩
            · exact ⟨fun h => by dsimp only at h; exact hxW (h.symm ▸ (hM1dom e₁ h1').1),
                fun h => hy_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₁, h1', h⟩))⟩
            · exact hM1match e₁ h1' e₂ h2' hne
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨Finset.mem_insert_self x W, hyTar⟩
            · exact ⟨Finset.mem_insert_of_mem (hM1dom e he').1, (hM1dom e he').2⟩
          · intro x' hx'
            rcases Finset.mem_insert.mp hx' with rfl | hx'W
            · exact ⟨y, Finset.mem_insert_self _ _⟩
            · obtain ⟨y', hy'⟩ := hM1cov x' hx'W
              exact ⟨y', Finset.mem_insert_of_mem hy'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM1, Finset.card_insert_of_notMem hxW, hM1card]
      obtain ⟨M₁, hM1G, hM1prev, hM1match, hM1dom, hM1cov, hM1card⟩ := hex_M1 NeedX (Finset.Subset.refl _)
      -- Stage 2: extend M₁ to cover NeedY = {y in TargetU c₀ \ U₁ | matchedU y < needU y}
      let U₁ : Finset (Fin n) := M₁.image Prod.snd
      have hU1_sub : U₁ ⊆ TargetU c₀ := fun y hy => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy; exact (hM1dom e he).2
      have hU1_card : U₁.card = M₁.card := Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq => by
        by_contra hne; exact (hM1match e₁ h₁ e₂ h₂ hne).2 heq
      let NeedY : Finset (Fin n) := (TargetU c₀ \ U₁).filter (fun y => matchedU y < needU y)
      have hex_M0 : ∀ W ⊆ NeedY, ∃ M₀ : Finset (Fin n × Fin n),
          M₁ ⊆ M₀ ∧ M₀ ⊆ G ∧ Disjoint M₀ prevE ∧
          (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₀, e.1 ∉ Bcov c₀ ∧ e.2 ∈ U₁ ∪ W) ∧
          (∀ y ∈ W, ∃ x, (x, y) ∈ M₀) ∧ M₀.card = M₁.card + W.card := by
        intro W
        induction W using Finset.induction_on with
        | empty =>
          intro _
          refine ⟨M₁, Finset.Subset.refl _, hM1G, hM1prev, hM1match, fun e he => ?_,
            fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
          exact ⟨hX_avoid c₀ e.1 (Finset.mem_filter.mp (hM1dom e he).1).1,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)⟩
        | @insert y W hyW ihW =>
          intro hsub
          have hyNeed : y ∈ NeedY := hsub (Finset.mem_insert_self y W)
          have hWsub : W ⊆ NeedY := (Finset.subset_insert y W).trans hsub
          obtain ⟨M₀', hM1sub, hM0G, hM0prev, hM0match, hM0dom, hM0cov, hM0card⟩ := ihW hWsub
          have hyTar : y ∈ TargetU c₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyNeed).1).1
          have hy_nU1 : y ∉ U₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyNeed).1).2
          have hyU : y ∈ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyTar).1).1
          have hylt : matchedU y < needU y := (Finset.mem_filter.mp hyNeed).2
          let badX : Finset (Fin n) := b.filter (fun x => (x, y) ∉ G)
          let usedPrevX : Finset (Fin n) := (prevE.filter (fun p => p.2 = y)).image Prod.fst
          let usedCurX : Finset (Fin n) := M₀'.image Prod.fst
          let ForbX : Finset (Fin n) := badX ∪ usedPrevX ∪ Bcov c₀ ∪ usedCurX
          have hbadX_card : badX.card = (Ty y).card := by
            have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
            have hgood : (b.filter (fun x => (x, y) ∈ G)).card = (G.filter (fun p => p.2 = y)).card := by
              rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
              congr 1; ext ⟨x, y'⟩
              simp only [Finset.mem_image, Finset.mem_filter, hG_mem]
              constructor
              · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
              · rintro ⟨⟨hx', _, hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hyU, hL⟩, rfl⟩
            have hGy := hG_deg_y y hyU
            change (b.filter (fun x => (x, y) ∈ G)).card + badX.card = b.card at hpart
            omega
          have hPrevX_le : usedPrevX.card ≤ matchedU y := by
            have hsubP : prevE.filter (fun p => p.2 = y) ⊆
                (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).attach.image
                  (fun c => (((Finset.mem_filter.mp c.2).2.2).choose, y)) := by
              intro ⟨x', y'⟩ hp
              obtain ⟨hpE, rfl⟩ := Finset.mem_filter.mp hp
              obtain ⟨c, hcprev, hpc⟩ := Finset.mem_biUnion.mp hpE
              have hclt : c.val < j := (Finset.mem_filter.mp hcprev).2
              have hcmem : c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y') ∈ M c) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclt, x', hpc⟩
              refine Finset.mem_image.mpr ⟨⟨c, hcmem⟩, Finset.mem_attach _ _, ?_⟩
              have hspec := ((Finset.mem_filter.mp hcmem).2.2).choose_spec
              have hx_eq : ((Finset.mem_filter.mp hcmem).2.2).choose = x' := by
                by_contra hne
                exact (hMmatch c _ hspec _ hpc (fun h => hne (Prod.mk.inj h).1)).2 rfl
              exact Prod.ext hx_eq rfl
            exact Finset.card_image_le.trans
              ((Finset.card_le_card hsubP).trans (Finset.card_image_le.trans (by rw [Finset.card_attach])))
          have hCurX_le : usedCurX.card ≤ (TargetU c₀).card - 1 := by
            have hUW_disj : Disjoint U₁ W := Finset.disjoint_left.mpr fun z h1 h2 =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hWsub h2)).1).2 h1
            have hUW_sub : U₁ ∪ W ⊆ (TargetU c₀).erase y := by
              intro z hz
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact Finset.mem_erase.mpr ⟨fun h => hy_nU1 (h ▸ h1), hU1_sub h1⟩
              · exact Finset.mem_erase.mpr ⟨fun h => hyW (h ▸ h2), (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hWsub h2)).1).1⟩
            have hle := Finset.card_le_card hUW_sub
            rw [Finset.card_union_of_disjoint hUW_disj, Finset.card_erase_of_mem hyTar, hU1_card] at hle
            exact Finset.card_image_le.trans (by omega)
          have hForb_lt : ForbX.card < b.card := by
            have htar := hTarget_card c₀
            have hgap := hSkip_gap c₀
            change (Bcov c₀).card + t ≤ (Ucov c₀).card + (Skip c₀).card at hgap
            have hu_le : ForbX.card ≤ badX.card + usedPrevX.card + (Bcov c₀).card + usedCurX.card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
            have hTpos : 1 ≤ (TargetU c₀).card := Finset.card_pos.mpr ⟨y, hyTar⟩
            dsimp only [needU] at hylt
            omega
          have hdiff_pos : 0 < (b \ ForbX).card := by
            have h1 := Finset.card_sdiff_add_card_inter b ForbX
            have h2 : (b ∩ ForbX).card ≤ ForbX.card := Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
          have hxb : x ∈ b := (Finset.mem_sdiff.mp hx).1
          have hx_nForb : x ∉ ForbX := (Finset.mem_sdiff.mp hx).2
          have hxyG : (x, y) ∈ G := by
            by_contra hnG
            exact hx_nForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hxb, hnG⟩))))
          have hxy_nPrev : (x, y) ∉ prevE := fun h =>
            hx_nForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩))))
          have hx_nBcov : x ∉ Bcov c₀ := fun h =>
            hx_nForb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hx_nCur : x ∉ usedCurX := fun h => hx_nForb (Finset.mem_union_right _ h)
          have hxy_nM0 : (x, y) ∉ M₀' := fun h => hx_nCur (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩)
          refine ⟨insert (x, y) M₀', hM1sub.trans (Finset.subset_insert _ _),
            Finset.insert_subset hxyG hM0G, Finset.disjoint_insert_left.mpr ⟨hxy_nPrev, hM0prev⟩,
            ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h1' <;> rcases Finset.mem_insert.mp h₂ with rfl | h2'
            · exact (hne rfl).elim
            · exact ⟨fun h => hx_nCur (Finset.mem_image.mpr ⟨e₂, h2', h.symm⟩),
                fun h => by
                  dsimp only at h
                  rcases Finset.mem_union.mp (hM0dom e₂ h2').2 with hU1 | hW
                  · exact hy_nU1 (h ▸ hU1)
                  · exact hyW (h ▸ hW)⟩
            · exact ⟨fun h => hx_nCur (Finset.mem_image.mpr ⟨e₁, h1', h⟩),
                fun h => by
                  dsimp only at h
                  rcases Finset.mem_union.mp (hM0dom e₁ h1').2 with hU1 | hW
                  · exact hy_nU1 (h.symm ▸ hU1)
                  · exact hyW (h.symm ▸ hW)⟩
            · exact hM0match e₁ h1' e₂ h2' hne
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨hx_nBcov, Finset.mem_union_right _ (Finset.mem_insert_self y W)⟩
            · exact ⟨(hM0dom e he').1, by
                rcases Finset.mem_union.mp (hM0dom e he').2 with h1 | h2
                · exact Finset.mem_union_left _ h1
                · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)⟩
          · intro y' hy'
            rcases Finset.mem_insert.mp hy' with rfl | hy'W
            · exact ⟨x, Finset.mem_insert_self _ _⟩
            · obtain ⟨x', hx'⟩ := hM0cov y' hy'W
              exact ⟨x', Finset.mem_insert_of_mem hx'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM0, Finset.card_insert_of_notMem hyW, hM0card]; omega
      obtain ⟨M₀, hM1sub, hM0G, hM0prev, hM0match, hM0dom, hM0cov, _⟩ := hex_M0 NeedY (Finset.Subset.refl _)
      let M' : Fin k → Finset (Fin n × Fin n) := fun c => if c = c₀ then M₀ else M c
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [M']; split_ifs with h; exact hM0G; exact hMG c
      · intro c hc; dsimp only [M']; rw [if_neg (fun h => by subst h; dsimp only [c₀] at hc; omega)]
        exact hMempty c (by omega)
      · intro c; dsimp only [M']; split_ifs with h; exact hM0match; exact hMmatch c
      · intro c e he; dsimp only [M'] at he; split_ifs at he with h
        · subst h
          refine ⟨(hM0dom e he).1, ?_⟩
          rcases Finset.mem_union.mp (hM0dom e he).2 with h1 | h2
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hU1_sub h1)).1).2
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1).2
        · exact hMavoid c e he
      · intro c₁ c₂ hne; dsimp only [M']
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · exact (hne (h1.trans h2.symm)).elim
        · rw [if_pos h1, if_neg h2]
          by_cases hlt : c₂.val < j
          · exact Finset.disjoint_left.mpr fun e he1 he2 =>
              Finset.disjoint_left.mp hM0prev he1 (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, he2⟩)
          · rw [hMempty c₂ (by omega)]; exact Finset.disjoint_empty_right _
        · rw [if_neg h1, if_pos h2]
          by_cases hlt : c₁.val < j
          · exact Finset.disjoint_left.mpr fun e he1 he2 =>
              Finset.disjoint_left.mp hM0prev he2 (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, he1⟩)
          · rw [hMempty c₁ (by omega)]; exact Finset.disjoint_empty_left _
        · rw [if_neg h1, if_neg h2]; exact hMdisj c₁ c₂ hne
      · intro y hyU
        have hstep_avail : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∈ TargetU c)).card =
            (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∈ TargetU c)).card +
            if y ∈ TargetU c₀ then 1 else 0 := by
          by_cases hyT : y ∈ TargetU c₀
          · rw [if_pos hyT]
            have heq : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∈ TargetU c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∈ TargetU c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hyc⟩; by_cases hcj : c.val = j; exact Or.inl hcj; exact Or.inr ⟨by omega, hyc⟩
              · rintro (hcj | ⟨hlt, hyc⟩)
                · have hc0 : c = c₀ := Fin.ext hcj; exact ⟨by omega, hc0 ▸ hyT⟩
                · exact ⟨by omega, hyc⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hyT, add_zero]
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hyc⟩
              refine ⟨?_, hyc⟩
              by_contra hge
              have hc0 : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
              exact hyT (hc0 ▸ hyc)
            · rintro ⟨hlt, hyc⟩; exact ⟨by omega, hyc⟩
        have hstep_match : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c)).card =
            matchedU y + if ∃ x, (x, y) ∈ M₀ then 1 else 0 := by
          have hprev_eq : Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M' c) =
              Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M']
            constructor <;> rintro ⟨hlt, hex⟩ <;> refine ⟨hlt, ?_⟩
            · rwa [if_neg (fun h => by subst h; dsimp only [c₀] at hlt; omega)] at hex
            · rwa [if_neg (fun h => by subst h; dsimp only [c₀] at hlt; omega)]
          by_cases hex0 : ∃ x, (x, y) ∈ M₀
          · rw [if_pos hex0]
            have heq : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M' c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, h⟩; by_cases hcj : c.val = j; exact Or.inl hcj; exact Or.inr ⟨by omega, h⟩
              · rintro (hcj | ⟨hlt, h⟩)
                · have hc0 : c = c₀ := Fin.ext hcj; exact ⟨by omega, by rw [hc0]; dsimp only [M']; rw [if_pos rfl]; exact hex0⟩
                · exact ⟨by omega, h⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [c₀]), hprev_eq]
          · rw [if_neg hex0, add_zero]
            change (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c)).card =
              (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card
            rw [← hprev_eq]
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, h⟩; refine ⟨?_, h⟩; by_contra hge
              have hc0 : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
              rw [hc0] at h; dsimp only [M'] at h; rw [if_pos rfl] at h; exact hex0 h
            · rintro ⟨hlt, h⟩; exact ⟨by omega, h⟩
        have hprev : min (needU y) (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∈ TargetU c)).card ≤
            matchedU y := hMneedU y hyU
        rw [hstep_avail, hstep_match]
        by_cases hdone : needU y ≤ matchedU y
        · omega
        · by_cases hyT : y ∈ TargetU c₀
          · have hcov_y : ∃ x, (x, y) ∈ M₀ := by
              by_cases hyU1 : y ∈ U₁
              · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hyU1
                exact ⟨e.1, hM1sub he⟩
              · exact hM0cov y (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyT, hyU1⟩, by omega⟩)
            rw [if_pos hyT, if_pos hcov_y]; omega
          · rw [if_neg hyT]; omega
      · intro x hxb
        have hstep_X : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ x ∈ X c)).card =
            (Finset.univ.filter (fun c : Fin k => c.val < j ∧ x ∈ X c)).card +
            if x ∈ X c₀ then 1 else 0 := by
          by_cases hxX : x ∈ X c₀
          · rw [if_pos hxX]
            have heq : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ x ∈ X c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ x ∈ X c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, h⟩; by_cases hcj : c.val = j; exact Or.inl hcj; exact Or.inr ⟨by omega, h⟩
              · rintro (hcj | ⟨hlt, h⟩)
                · have hc0 : c = c₀ := Fin.ext hcj; exact ⟨by omega, hc0 ▸ hxX⟩
                · exact ⟨by omega, h⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hxX, add_zero]
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, h⟩; refine ⟨?_, h⟩; by_contra hge
              have hc0 : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
              exact hxX (hc0 ▸ h)
            · rintro ⟨hlt, h⟩; exact ⟨by omega, h⟩
        have hstep_match : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ y, (x, y) ∈ M' c)).card =
            matchedB x + if ∃ y, (x, y) ∈ M₀ then 1 else 0 := by
          have hprev_eq : Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M' c) =
              Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M']
            constructor <;> rintro ⟨hlt, hex⟩ <;> refine ⟨hlt, ?_⟩
            · rwa [if_neg (fun h => by subst h; dsimp only [c₀] at hlt; omega)] at hex
            · rwa [if_neg (fun h => by subst h; dsimp only [c₀] at hlt; omega)]
          by_cases hex0 : ∃ y, (x, y) ∈ M₀
          · rw [if_pos hex0]
            have heq : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ y, (x, y) ∈ M' c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M' c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, h⟩; by_cases hcj : c.val = j; exact Or.inl hcj; exact Or.inr ⟨by omega, h⟩
              · rintro (hcj | ⟨hlt, h⟩)
                · have hc0 : c = c₀ := Fin.ext hcj; exact ⟨by omega, by rw [hc0]; dsimp only [M']; rw [if_pos rfl]; exact hex0⟩
                · exact ⟨by omega, h⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [c₀]), hprev_eq]
          · rw [if_neg hex0, add_zero]
            change (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ y, (x, y) ∈ M' c)).card =
              (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c)).card
            rw [← hprev_eq]
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, h⟩; refine ⟨?_, h⟩; by_contra hge
              have hc0 : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
              rw [hc0] at h; dsimp only [M'] at h; rw [if_pos rfl] at h; exact hex0 h
            · rintro ⟨hlt, h⟩; exact ⟨by omega, h⟩
        have hprev : min (needL x) (Finset.univ.filter (fun c : Fin k => c.val < j ∧ x ∈ X c)).card ≤
            matchedB x := hMneedB x hxb
        rw [hstep_X, hstep_match]
        by_cases hdone : needL x ≤ matchedB x
        · omega
        · by_cases hxX : x ∈ X c₀
          · obtain ⟨y, hy⟩ := hM1cov x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)
            rw [if_pos hxX, if_pos ⟨y, hM1sub hy⟩]; omega
          · rw [if_neg hxX]; omega
  obtain ⟨M, hMG, _, hMmatch, hMavoid, hMdisj, hMneedU, hMneedB⟩ := hex_M k le_rfl
  refine ⟨M, hMG, hMmatch, hMavoid, hMdisj, ?_, ?_⟩
  · -- Left residual degree <= F
    intro x
    by_cases hxb : x ∈ b
    · have hcov_x := hX_cov x hxb
      have hneed_x := hMneedB x hxb
      have hfilt_X : Finset.univ.filter (fun c : Fin k => c.val < k ∧ x ∈ X c) =
          Finset.univ.filter (fun c : Fin k => x ∈ X c) := by
        ext c; simp
      rw [hfilt_X] at hneed_x
      have hmin_eq : min (needL x) (Finset.univ.filter (fun c : Fin k => x ∈ X c)).card = needL x := by
        exact min_eq_left (by dsimp only [needL]; rw [hF_eq]; exact hcov_x)
      rw [hmin_eq] at hneed_x
      have hsub_M : (Finset.univ.biUnion M).filter (fun p => p.1 = x) ⊆ G.filter (fun p => p.1 = x) :=
        Finset.filter_subset_filter _ (Finset.biUnion_subset.mpr fun c _ => hMG c)
      have hpart : ((G \ Finset.univ.biUnion M).filter (fun p => p.1 = x)).card +
          ((Finset.univ.biUnion M).filter (fun p => p.1 = x)).card = (G.filter (fun p => p.1 = x)).card := by
        have h1 : (G \ Finset.univ.biUnion M).filter (fun p => p.1 = x) =
            (G.filter (fun p => p.1 = x)) \ ((Finset.univ.biUnion M).filter (fun p => p.1 = x)) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [h1]; exact Finset.card_sdiff_add_card_eq_card hsub_M
      have hM_ge : (Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ y, (x, y) ∈ M c)).card ≤
          ((Finset.univ.biUnion M).filter (fun p => p.1 = x)).card := by
        let Cs := Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ y, (x, y) ∈ M c)
        let pick : Fin k → Fin n × Fin n := fun c =>
          if h : c ∈ Cs then (x, (Finset.mem_filter.mp h).2.2.choose) else (x, x)
        have hmap : Cs.image pick ⊆ (Finset.univ.biUnion M).filter (fun p => p.1 = x) := by
          intro p hp
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
          dsimp only [pick]; rw [dif_pos hc]
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, (Finset.mem_filter.mp hc).2.2.choose_spec⟩, rfl⟩
        have hinj : Set.InjOn pick (Cs : Set (Fin k)) := by
          intro c₁ h₁ c₂ h₂ heq
          have h1' : c₁ ∈ Cs := Finset.mem_coe.mp h₁
          have h2' : c₂ ∈ Cs := Finset.mem_coe.mp h₂
          dsimp only [pick] at heq; rw [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hMdisj c₁ c₂ hne)
            (Finset.mem_filter.mp h1').2.2.choose_spec
            (heq ▸ (Finset.mem_filter.mp h2').2.2.choose_spec)
        calc Cs.card = (Cs.image pick).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.univ.biUnion M).filter (fun p => p.1 = x)).card := Finset.card_le_card hmap
      change ((G \ Finset.univ.biUnion M).filter (fun p => p.1 = x)).card ≤ F
      dsimp only [needL] at hneed_x
      omega
    · have hemp : (G \ Finset.univ.biUnion M).filter (fun p => p.1 = x) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
        intro hp hpx; exact hxb (hpx ▸ ((hG_mem p).mp hp.1).1)
      change ((G \ Finset.univ.biUnion M).filter (fun p => p.1 = x)).card ≤ F
      rw [hemp]; simp
  · -- Right residual degree <= F
    intro y
    by_cases hyU : y ∈ U
    · have hGy := hG_deg_y y hyU
      have hneed_y := hMneedU y hyU
      have hfilt_T : Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∈ TargetU c) =
          Finset.univ.filter (fun c : Fin k => y ∈ TargetU c) := by
        ext c; simp
      rw [hfilt_T] at hneed_y
      -- Lower bound #{c : y in TargetU c} >= needU y
      have hcov_y : needU y ≤ (Finset.univ.filter (fun c : Fin k => y ∈ TargetU c)).card := by
        have hpart : (Finset.univ.filter (fun c : Fin k => y ∈ TargetU c)).card +
            (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c ∨ y ∈ Skip c)).card = k := by
          have hd : Disjoint (Finset.univ.filter (fun c : Fin k => y ∈ TargetU c))
              (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c ∨ y ∈ Skip c)) :=
            Finset.disjoint_left.mpr fun c h1 h2 => by
              have h1' := (Finset.mem_filter.mp h1).2
              have h2' := (Finset.mem_filter.mp h2).2
              dsimp only [TargetU] at h1'
              rcases h2' with hU | hS
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1').1).2 hU
              · exact (Finset.mem_sdiff.mp h1').2 hS
          have hun : (Finset.univ.filter (fun c : Fin k => y ∈ TargetU c)) ∪
              (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c ∨ y ∈ Skip c)) = Finset.univ := by
            ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, TargetU,
              Finset.mem_sdiff]
            by_cases h1 : y ∈ Ucov c
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : y ∈ Skip c
              · exact Or.inr (Or.inr h2)
              · exact Or.inl ⟨⟨hyU, h1⟩, h2⟩
          rw [← Finset.card_union_of_disjoint hd, hun, Finset.card_univ, Fintype.card_fin]
        have hun_le : (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c ∨ y ∈ Skip c)).card ≤
            (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card +
            (Finset.univ.filter (fun c : Fin k => y ∈ Skip c)).card := by
          have hsub : Finset.univ.filter (fun c : Fin k => y ∈ Ucov c ∨ y ∈ Skip c) ⊆
              Finset.univ.filter (fun c : Fin k => y ∈ Ucov c) ∪
              Finset.univ.filter (fun c : Fin k => y ∈ Skip c) := by
            intro c hc; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hUcov_y_le : (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card ≤ (Ty y).card + (Sy y).card := by
          have hsub : Finset.univ.filter (fun c : Fin k => y ∈ Ucov c) ⊆
              (LU'.attach.filter (fun A => y ∈ A.1)).image cU := by
            intro c hc
            obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp haC
            exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_inter.mp hya).1⟩,
              (Finset.mem_filter.mp hA).2⟩
          have h1 : (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card ≤ (LU'.filter (fun a => y ∈ a)).card := by
            calc (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card
                ≤ ((LU'.attach.filter (fun A => y ∈ A.1)).image cU).card := Finset.card_le_card hsub
              _ ≤ (LU'.attach.filter (fun A => y ∈ A.1)).card := Finset.card_image_le
              _ = (LU'.filter (fun a => y ∈ a)).card := by
                  apply Finset.card_bij (fun A _ => A.1)
                  · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
                  · intro A₁ _ A₂ _ h; exact Subtype.ext h
                  · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
          have h2 : LU'.filter (fun a => y ∈ a) = Ty y ∪ Sy y := by
            ext a; simp only [Ty, Sy, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨ha, hya⟩
              by_cases hne : (a ∩ b).Nonempty
              · exact Or.inl ⟨ha, hya, hne⟩
              · exact Or.inr ⟨ha, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne), hya⟩
            · rintro (⟨ha, hya, _⟩ | ⟨ha, _, hya⟩) <;> exact ⟨ha, hya⟩
          have hd : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
          rw [h2, Finset.card_union_of_disjoint hd] at h1
          exact h1
        have hskip_y := hSkip_slack y hyU
        change (Finset.univ.filter (fun c : Fin k => y ∈ Skip c)).card ≤ (u - 1) - (Sy y).card at hskip_y
        have hSy_le : (Sy y).card ≤ u - 1 := by
          have hsub : Sy y ⊆ LU'.filter (fun a => y ∈ a) := fun a ha =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩
          exact (Finset.card_le_card hsub).trans (deg_LU'_y_le L b hlin I₀ hyU)
        dsimp only [needU]
        omega
      have hmin_eq : min (needU y) (Finset.univ.filter (fun c : Fin k => y ∈ TargetU c)).card = needU y :=
        min_eq_left hcov_y
      rw [hmin_eq] at hneed_y
      have hsub_M : (Finset.univ.biUnion M).filter (fun p => p.2 = y) ⊆ G.filter (fun p => p.2 = y) :=
        Finset.filter_subset_filter _ (Finset.biUnion_subset.mpr fun c _ => hMG c)
      have hpart : ((G \ Finset.univ.biUnion M).filter (fun p => p.2 = y)).card +
          ((Finset.univ.biUnion M).filter (fun p => p.2 = y)).card = (G.filter (fun p => p.2 = y)).card := by
        have h1 : (G \ Finset.univ.biUnion M).filter (fun p => p.2 = y) =
            (G.filter (fun p => p.2 = y)) \ ((Finset.univ.biUnion M).filter (fun p => p.2 = y)) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [h1]; exact Finset.card_sdiff_add_card_eq_card hsub_M
      have hM_ge : (Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)).card ≤
          ((Finset.univ.biUnion M).filter (fun p => p.2 = y)).card := by
        let Cs := Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)
        let pick : Fin k → Fin n × Fin n := fun c =>
          if h : c ∈ Cs then ((Finset.mem_filter.mp h).2.2.choose, y) else (y, y)
        have hmap : Cs.image pick ⊆ (Finset.univ.biUnion M).filter (fun p => p.2 = y) := by
          intro p hp
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
          dsimp only [pick]; rw [dif_pos hc]
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, (Finset.mem_filter.mp hc).2.2.choose_spec⟩, rfl⟩
        have hinj : Set.InjOn pick (Cs : Set (Fin k)) := by
          intro c₁ h₁ c₂ h₂ heq
          have h1' : c₁ ∈ Cs := Finset.mem_coe.mp h₁
          have h2' : c₂ ∈ Cs := Finset.mem_coe.mp h₂
          dsimp only [pick] at heq; rw [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hMdisj c₁ c₂ hne)
            (Finset.mem_filter.mp h1').2.2.choose_spec
            (heq ▸ (Finset.mem_filter.mp h2').2.2.choose_spec)
        calc Cs.card = (Cs.image pick).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.univ.biUnion M).filter (fun p => p.2 = y)).card := Finset.card_le_card hmap
      change ((G \ Finset.univ.biUnion M).filter (fun p => p.2 = y)).card ≤ F
      dsimp only [needU] at hneed_y
      omega
    · have hemp : (G \ Finset.univ.biUnion M).filter (fun p => p.2 = y) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
        intro hp hpy; exact hyU (hpy ▸ ((hG_mem p).mp hp.1).2.1)
      change ((G \ Finset.univ.biUnion M).filter (fun p => p.2 = y)).card ≤ F
      rw [hemp]; simp

/- ## Section 6: Matching Extraction & Coloring Theorems for `k = |b| + 2` -/

/-- Exact `k = |b| + 2` matching extraction (arbitrary `D_b`) given a single capacity lower bound
`(u - 4) * N_need <= (u - 5) * ((|b| + 2) * (u - 2) - u * (u - 1))`. -/
theorem exists_matchings_plus2 {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_deg : ∀ y ∈ Finset.univ \ b,
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hsurj : ∀ c : Fin k, ∃ A, cU A = c)
    (hk : k = b.card + 2)
    (hu6 : 6 ≤ (Finset.univ \ b).card)
    (N_need : ℕ)
    (hN_u3 : (Finset.univ \ b).card - 3 ≤ N_need)
    (hN_stepB :
      let U := Finset.univ \ b
      let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
      let B₀ := b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)
      3 * B₀.card + B₁.card ≤ N_need ∧
      2 * B₀.card + B₁.card + (U.card - 4) ≤ N_need ∧
      B₀.card + B₁.card + 2 * (U.card - 4) ≤ N_need)
    (hpoly : ((Finset.univ \ b).card - 4) * N_need +
        ((Finset.univ \ b).card - 5) * ((Finset.univ \ b).card * ((Finset.univ \ b).card - 1)) ≤
        ((Finset.univ \ b).card - 5) * ((b.card + 2) * ((Finset.univ \ b).card - 2))) :
    ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c : Fin k, M c ⊆ (b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) ∧
      (∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c : Fin k, ∀ e ∈ M c,
        e.1 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b) ∧
        e.2 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
          (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))) ∧
      (∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ x : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.1 = x)).card ≤ n - 1 - k) ∧
      (∀ y : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
        (fun p => p.2 = y)).card ≤ n - 1 - k) := by
  let U := Finset.univ \ b
  let u := U.card
  let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  let Bad : Finset (Fin k) := Finset.univ.filter (fun c => (Ucov c).card < (Bcov c).card + 2)
  obtain ⟨Skip, hSkip_sub, hSkip_card, hSkip_gap, hSkip_slack⟩ :=
    exists_skip_plus2 L b hb hlin I₀ hI₀_deg cU hcU_prop hsurj (by omega)
  let TargetU : Fin k → Finset (Fin n) := fun c => (U \ Ucov c) \ Skip c
  let cap : Fin k → ℕ := fun c => (TargetU c).card - 2
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  have hTarget_eq : ∀ c : Fin k, (TargetU c).card + (Ucov c).card + (Skip c).card = u := by
    intro c
    have h1 := Finset.card_sdiff_add_card_eq_card (hSkip_sub c)
    have h2 := Finset.card_sdiff_add_card_eq_card (hUcov_sub c)
    change (TargetU c).card + (Skip c).card = (U \ Ucov c).card at h1
    change (U \ Ucov c).card + (Ucov c).card = u at h2
    omega
  have hUcov_ge2 : ∀ c : Fin k, 2 ≤ (Ucov c).card := by
    intro c
    obtain ⟨A, hAc⟩ := hsurj c
    have hsub : A.1 ∩ U ⊆ Ucov c := Finset.subset_biUnion_of_mem (fun a => a ∩ U)
      (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hAc⟩, rfl⟩)
    exact ((Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2).trans (Finset.card_le_card hsub)
  have hcap_le_u4 : ∀ c : Fin k, cap c ≤ u - 4 := fun c => by
    have := hTarget_eq c; have := hUcov_ge2 c; dsimp only [cap]; omega
  have hcap_ub : ∀ c : Fin k, cap c ≤ u - 2 - (Ucov c).card := fun c => by
    have := hTarget_eq c; dsimp only [cap]; omega
  -- Convex combination capacity lower bound: (u - 4) * sum_c cap c >= (u - 5) * (k*(u - 2) - u*(u - 1))
  have hcap_bad : ∀ c ∈ Bad, cap c = u - 5 := by
    intro c hc
    obtain ⟨A, _, _, _, hAU2, hUc_eq, _⟩ :=
      bad_class_characterization L b hb hlin I₀ cU hcU_prop hsurj c (Finset.mem_filter.mp hc).2
    have htar := hTarget_eq c
    have hsc := hSkip_card c
    rw [if_pos hc] at hsc
    have hUcard : (Ucov c).card = 2 := by
      dsimp only [Ucov, classC, LU', U]
      rw [hUc_eq, hAU2]
    dsimp only [cap]; omega
  have hI1 : Bad.card * (u - 5) ≤ ∑ c : Fin k, cap c := by
    calc Bad.card * (u - 5) = ∑ _c ∈ Bad, (u - 5) := by simp
      _ = ∑ c ∈ Bad, cap c := Finset.sum_congr rfl fun c hc => (hcap_bad c hc).symm
      _ ≤ ∑ c : Fin k, cap c := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hI2 : k * (u - 2) ≤ (∑ c : Fin k, cap c) + Bad.card + u * (u - 1) := by
    have hpt : ∀ c : Fin k, u - 2 ≤ cap c + (Ucov c).card + (if c ∈ Bad then 1 else 0) := by
      intro c
      have htar := hTarget_eq c
      have hsc : (Skip c).card = if c ∈ Bad then 1 else 0 := hSkip_card c
      dsimp only [cap]
      omega
    have hsum_pt : k * (u - 2) ≤ (∑ c : Fin k, cap c) + (∑ c : Fin k, (Ucov c).card) + Bad.card := by
      calc k * (u - 2) = ∑ _c : Fin k, (u - 2) := by simp
        _ ≤ ∑ c : Fin k, (cap c + (Ucov c).card + (if c ∈ Bad then 1 else 0)) :=
            Finset.sum_le_sum fun c _ => hpt c
        _ = (∑ c : Fin k, cap c) + (∑ c : Fin k, (Ucov c).card) +
            ∑ c : Fin k, (if c ∈ Bad then 1 else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = (∑ c : Fin k, cap c) + (∑ c : Fin k, (Ucov c).card) + Bad.card := by
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; congr 1; ext c; simp
    have hUsum : ∑ c : Fin k, (Ucov c).card ≤ u * (u - 1) := sum_Ucov_le L b hlin I₀ cU
    omega
  have hu6' : 6 ≤ u := hu6
  have hsum_cap_ge_N : N_need ≤ ∑ c : Fin k, cap c := by
    have hcomb : (u - 5) * (k * (u - 2)) ≤
        (u - 4) * (∑ c : Fin k, cap c) + (u - 5) * (u * (u - 1)) := by
      have hmul2 := Nat.mul_le_mul_left (u - 5) hI2
      have hmul1 : (u - 5) * Bad.card ≤ ∑ c : Fin k, cap c := by rw [mul_comm]; exact hI1
      have hu5 : u - 4 = (u - 5) + 1 := by omega
      rw [hu5]
      nlinarith
    have hpoly' : (u - 4) * N_need + (u - 5) * (u * (u - 1)) ≤ (u - 5) * (k * (u - 2)) := by
      rw [hk]; exact hpoly
    have hlt : (u - 4) * N_need ≤ (u - 4) * (∑ c : Fin k, cap c) := by omega
    exact Nat.le_of_mul_le_mul_left hlt (by omega)
  let B₀ := b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)
  let B₁ := b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)
  have hB01_disj : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2
    have := (Finset.mem_filter.mp h1).2
    omega
  have hB_h0 : 3 * B₀.card + B₁.card ≤ N_need := hN_stepB.1
  have hB_h1 : 2 * B₀.card + B₁.card + (u - 4) ≤ N_need := hN_stepB.2.1
  have hB_h2 : B₀.card + B₁.card + 2 * (u - 4) ≤ N_need := hN_stepB.2.2
  -- Step A: assign B₁ first via 1-forbidden-bin Hall
  obtain ⟨X₁, hX1_sub, hX1_avoid, hX1_cap, hX1_cov, hX1_sum⟩ :=
    exists_b1_assign L b hb hlin I₀ cU hcU_prop B₁ (Finset.filter_subset _ _)
      (fun x hx => (Finset.mem_filter.mp hx).2) cap hcap_ub
      (by omega) (hN_u3.trans hsum_cap_ge_N)
  -- Step B: assign B₀ into rem c := cap c - (X₁ c).card (3 distinct colors per x in B₀)
  let rem : Fin k → ℕ := fun c => cap c - (X₁ c).card
  let cap₀ : Fin k → ℕ := fun c => min (rem c) B₀.card
  have hrem_sum : ∑ c : Fin k, rem c + B₁.card = ∑ c : Fin k, cap c := by
    rw [← hX1_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hX1_cap c)
  have hsum_cap0 : 3 * B₀.card ≤ ∑ c : Fin k, cap₀ c := by
    let High := Finset.univ.filter (fun c : Fin k => B₀.card ≤ rem c)
    let Low := Finset.univ \ High
    have hdisj : Disjoint High Low := Finset.disjoint_sdiff
    have hunion : High ∪ Low = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hsplit : ∑ c : Fin k, cap₀ c = (∑ c ∈ High, cap₀ c) + ∑ c ∈ Low, cap₀ c := by
      rw [← hunion, Finset.sum_union hdisj]
    have hH_val : ∑ c ∈ High, cap₀ c = High.card * B₀.card := by
      calc ∑ c ∈ High, cap₀ c = ∑ _c ∈ High, B₀.card :=
            Finset.sum_congr rfl fun c hc => min_eq_right (Finset.mem_filter.mp hc).2
        _ = High.card * B₀.card := by simp
    by_cases hH3 : 3 ≤ High.card
    · have := Nat.mul_le_mul_right B₀.card hH3
      omega
    · have hL_val : ∑ c ∈ Low, cap₀ c = ∑ c ∈ Low, rem c := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hnotH : c ∉ High := (Finset.mem_sdiff.mp hc).2
        have hlt : rem c < B₀.card := by
          by_contra hge; exact hnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        exact min_eq_left (by omega)
      have hrem_split : ∑ c : Fin k, rem c = (∑ c ∈ High, rem c) + ∑ c ∈ Low, rem c := by
        rw [← hunion, Finset.sum_union hdisj]
      have hH_rem_le : ∑ c ∈ High, rem c ≤ High.card * (u - 4) := by
        calc ∑ c ∈ High, rem c ≤ ∑ _c ∈ High, (u - 4) :=
              Finset.sum_le_sum fun c _ => (Nat.sub_le _ _).trans (hcap_le_u4 c)
          _ = High.card * (u - 4) := by simp
      have hcase : High.card = 0 ∨ High.card = 1 ∨ High.card = 2 := by omega
      rcases hcase with h0 | h1 | h2
      · rw [h0, zero_mul] at hH_val hH_rem_le; omega
      · rw [h1, one_mul] at hH_val hH_rem_le; omega
      · rw [h2] at hH_val hH_rem_le; omega
  obtain ⟨f, hf_ne, hf_bd⟩ := exists_bin_assign_r 3 B₀.card cap₀ hsum_cap0 (fun c => min_le_right _ _)
  let eB : B₀ ≃ Fin B₀.card := B₀.equivFin
  let X₀ : Fin k → Finset (Fin n) := fun c =>
    (B₀.attach.filter (fun x => ∃ a : Fin 3, f a (eB x) = c)).image Subtype.val
  have hX0_sub : ∀ c : Fin k, X₀ c ⊆ B₀ := fun c v hv => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2
  have hX0_cap : ∀ c : Fin k, (X₀ c).card ≤ rem c := fun c => by
    calc (X₀ c).card
        = (B₀.attach.filter (fun x => ∃ a : Fin 3, f a (eB x) = c)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
      _ = (Finset.univ.filter (fun i : Fin B₀.card => ∃ a : Fin 3, f a i = c)).card := by
            apply Finset.card_bij (fun x _ => eB x)
            · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
            · intro x₁ _ x₂ _ h; exact eB.injective h
            · intro i hi
              refine ⟨eB.symm i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
              rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hi).2
      _ ≤ cap₀ c := hf_bd c
      _ ≤ rem c := min_le_left _ _
  have hX0_cov : ∀ x ∈ B₀, 3 ≤ (Finset.univ.filter (fun c : Fin k => x ∈ X₀ c)).card := by
    intro x hxB0
    let S3 := (Finset.univ : Finset (Fin 3)).image (fun a => f a (eB ⟨x, hxB0⟩))
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ heq => by
        by_contra hne; exact hf_ne (eB ⟨x, hxB0⟩) a₁ a₂ hne heq)]
      simp
    have hS3_sub : S3 ⊆ Finset.univ.filter (fun c : Fin k => x ∈ X₀ c) := by
      intro c hc
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨⟨x, hxB0⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ⟨a, rfl⟩⟩, rfl⟩⟩
    exact hS3_card ▸ Finset.card_le_card hS3_sub
  let X : Fin k → Finset (Fin n) := fun c => X₀ c ∪ X₁ c
  refine exists_matchings_general_t (t := 2) L b hb hsize hlin hcov I₀ hI₀_disj_b cU hk (by omega)
    Skip hSkip_sub hSkip_gap hSkip_slack X ?_ ?_ ?_ ?_
  · intro c
    exact Finset.union_subset ((hX0_sub c).trans (Finset.filter_subset _ _))
      ((hX1_sub c).trans (Finset.filter_subset _ _))
  · intro c x hx
    rcases Finset.mem_union.mp hx with h0 | h1
    · intro hxB
      obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxB
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp haC
      have h0' := (Finset.mem_filter.mp (hX0_sub c h0)).2
      have hpos : 0 < (LU'.filter (fun e => x ∈ e)).card :=
        Finset.card_pos.mpr ⟨A.1, Finset.mem_filter.mpr ⟨A.2, (Finset.mem_inter.mp hxa).1⟩⟩
      omega
    · exact hX1_avoid c x h1
  · intro c
    have hdisj01 : Disjoint (X₀ c) (X₁ c) := Finset.disjoint_left.mpr fun x h0 h1 =>
      Finset.disjoint_left.mp hB01_disj (hX0_sub c h0) (hX1_sub c h1)
    change (X₀ c ∪ X₁ c).card ≤ (TargetU c).card - 2
    rw [Finset.card_union_of_disjoint hdisj01]
    have h0 := hX0_cap c
    have h1 := hX1_cap c
    dsimp only [rem, cap] at h0 h1
    omega
  · intro x hxb
    have hdeg := deg_G_add_two_mul_deg_LU'_le L b hlin I₀ hxb
    change (G.filter (fun p => p.1 = x)).card + 2 * (LU'.filter (fun a => x ∈ a)).card ≤ u at hdeg
    by_cases h0 : (LU'.filter (fun a => x ∈ a)).card = 0
    · have hxB0 : x ∈ B₀ := Finset.mem_filter.mpr ⟨hxb, h0⟩
      have h3 := hX0_cov x hxB0
      have hsub : Finset.univ.filter (fun c : Fin k => x ∈ X₀ c) ⊆
          Finset.univ.filter (fun c : Fin k => x ∈ X c) := fun c hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_filter.mp hc).2⟩
      have := Finset.card_le_card hsub
      change (G.filter (fun p => p.1 = x)).card - (u - 1 - 2) ≤ _
      omega
    · by_cases h1 : (LU'.filter (fun a => x ∈ a)).card = 1
      · have hxB1 : x ∈ B₁ := Finset.mem_filter.mpr ⟨hxb, h1⟩
        have hge1 := hX1_cov x hxB1
        have hsub : Finset.univ.filter (fun c : Fin k => x ∈ X₁ c) ⊆
            Finset.univ.filter (fun c : Fin k => x ∈ X c) := fun c hc =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_filter.mp hc).2⟩
        have := Finset.card_le_card hsub
        change (G.filter (fun p => p.1 = x)).card - (u - 1 - 2) ≤ _
        omega
      · change (G.filter (fun p => p.1 = x)).card - (u - 1 - 2) ≤ _
        omega

/- ## Section 7: Full Coloring Assembly & Clean Corollaries -/

/-- Assemble a full `n`-coloring of `L` from `I_0`, `cU`, `M`, and a bipartite edge-coloring callback. -/
theorem assemble_of_matchings {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkn : k + 1 ≤ n)
    (M : Fin k → Finset (Fin n × Fin n))
    (_hM_sub_G : ∀ c : Fin k, M c ⊆ (b ×ˢ (Finset.univ \ b)).filter
      (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hM_match : ∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hM_avoid : ∀ c : Fin k, ∀ e ∈ M c,
      e.1 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b) ∧
      e.2 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b)))
    (_hM_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂))
    (hG'_degL : ∀ x : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
      (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
      (fun p => p.1 = x)).card ≤ n - 1 - k)
    (hG'_degR : ∀ y : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
      (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
      (fun p => p.2 = y)).card ≤ n - 1 - k)
    (hkonig : ∀ (H : Finset (Fin n × Fin n)) (d : ℕ),
      (∀ x, (H.filter (fun p => p.1 = x)).card ≤ d) →
      (∀ y, (H.filter (fun p => p.2 = y)).card ≤ d) →
      ∃ c : H → Fin d, ∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → c e₁ ≠ c e₂) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' := LU \ I₀
  let F := n - 1 - k
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let M_all := Finset.univ.biUnion M
  let G' := G \ M_all
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  obtain ⟨fG', hfG'⟩ := hkonig G' F hG'_degL hG'_degR
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ p ∈ G, a = {p.1, p.2} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 => haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (a ∩ b).card = 1)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : (a ∩ U).card = 1)
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    have heq : a = {x, y} := by
      ext z
      have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
        simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      rw [hunion, hx, hy]; simp
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, heq ▸ ha⟩, heq⟩
  let topColor : Fin n := ⟨n - 1, by omega⟩
  let colU : Fin k → Fin n := fun c => ⟨c.val, by have := c.isLt; omega⟩
  let colF : Fin F → Fin n := fun c => ⟨k + c.val, by have := c.isLt; dsimp only [F] at *; omega⟩
  let colG : G → Fin n := fun p =>
    if h : p.1 ∈ M_all then colU (Finset.mem_biUnion.mp h).choose
    else colF (fG' ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, h⟩⟩)
  let col : L → Fin n := fun A =>
    if h1 : A.1 = b ∨ A.1 ∈ I₀ then topColor
    else if h2 : A.1 ∈ LU' then colU (cU ⟨A.1, h2⟩)
    else
      have hGex : ∃ p ∈ G, A.1 = {p.1, p.2} :=
        hclass A.1 A.2 (fun h => h1 (Or.inl h)) (fun hLU => h2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => h1 (Or.inr hI)⟩))
      colG ⟨hGex.choose, hGex.choose_spec.1⟩
  have hcolU_ne_top : ∀ c : Fin k, colU c ≠ topColor := fun c h => by
    have hv := congrArg Fin.val h; have := c.isLt; dsimp only [colU, topColor] at hv; omega
  have hcolF_ne_top : ∀ c : Fin F, colF c ≠ topColor := fun c h => by
    have hv := congrArg Fin.val h; have := c.isLt; dsimp only [colF, topColor, F] at hv; omega
  have hcolU_ne_F : ∀ (c₁ : Fin k) (c₂ : Fin F), colU c₁ ≠ colF c₂ := fun c₁ c₂ h => by
    have hv := congrArg Fin.val h; have := c₁.isLt; dsimp only [colU, colF] at hv; omega
  have hcolU_inj : Function.Injective colU := fun c₁ c₂ h =>
    Fin.ext (congrArg (fun z : Fin n => z.val) h)
  have hcolF_inj : Function.Injective colF := fun c₁ c₂ h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only [colF] at hv; omega)
  have hcolG_ne_top : ∀ p : G, colG p ≠ topColor := fun p => by
    dsimp only [colG]; split_ifs
    · exact hcolU_ne_top _
    · exact hcolF_ne_top _
  refine ⟨col, fun A B hne hmeet => ?_⟩
  dsimp only [col]
  by_cases hA1 : A.1 = b ∨ A.1 ∈ I₀ <;> by_cases hB1 : B.1 = b ∨ B.1 ∈ I₀
  · exfalso
    obtain ⟨v, hv⟩ := hmeet
    have hvA := (Finset.mem_inter.mp hv).1
    have hvB := (Finset.mem_inter.mp hv).2
    rcases hA1 with hAb | hAI <;> rcases hB1 with hBb | hBI
    · exact hne (Subtype.ext (hAb.trans hBb.symm))
    · exact Finset.disjoint_left.mp (hI₀_disj_b B.1 hBI) hvB (hAb ▸ hvA)
    · exact Finset.disjoint_left.mp (hI₀_disj_b A.1 hAI) hvA (hBb ▸ hvB)
    · exact Finset.disjoint_left.mp (hI₀_pw A.1 hAI B.1 hBI (fun h => hne (Subtype.ext h))) hvA hvB
  · rw [dif_pos hA1, dif_neg hB1]
    split_ifs
    · exact (hcolU_ne_top _).symm
    · exact (hcolG_ne_top _).symm
  · rw [dif_neg hA1, dif_pos hB1]
    split_ifs
    · exact hcolU_ne_top _
    · exact hcolG_ne_top _
  · rw [dif_neg hA1, dif_neg hB1]
    by_cases hA2 : A.1 ∈ LU' <;> by_cases hB2 : B.1 ∈ LU'
    · rw [dif_pos hA2, dif_pos hB2]
      intro heq
      have hce : cU ⟨A.1, hA2⟩ = cU ⟨B.1, hB2⟩ := hcolU_inj heq
      exact hcU_prop ⟨A.1, hA2⟩ ⟨B.1, hB2⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet hce
    · rw [dif_pos hA2, dif_neg hB2]
      have hGexB : ∃ p ∈ G, B.1 = {p.1, p.2} :=
        hclass B.1 B.2 (fun h => hB1 (Or.inl h)) (fun hLU => hB2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hB1 (Or.inr hI)⟩))
      set pB := hGexB.choose
      have hpBG : pB ∈ G := hGexB.choose_spec.1
      have hpBeq : B.1 = {pB.1, pB.2} := hGexB.choose_spec.2
      dsimp only [colG]
      split_ifs with hM
      · intro heq
        set c := (Finset.mem_biUnion.mp hM).choose
        have hpMc : pB ∈ M c := (Finset.mem_biUnion.mp hM).choose_spec.2
        have hce : cU ⟨A.1, hA2⟩ = c := hcolU_inj heq
        have hav := hM_avoid c pB hpMc
        obtain ⟨v, hv⟩ := hmeet
        have hvA := (Finset.mem_inter.mp hv).1
        have hvB := hpBeq ▸ (Finset.mem_inter.mp hv).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
        have hpBb : pB.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).1
        have hpBU : pB.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).2
        have hAcls : A.1 ∈ (LU'.attach.filter (fun X => cU X = c) |>.image Subtype.val) :=
          Finset.mem_image.mpr ⟨⟨A.1, hA2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hce⟩, rfl⟩
        rcases hvB with rfl | rfl
        · exact hav.1 (Finset.mem_biUnion.mpr ⟨A.1, hAcls, Finset.mem_inter.mpr ⟨hvA, hpBb⟩⟩)
        · exact hav.2 (Finset.mem_biUnion.mpr ⟨A.1, hAcls, Finset.mem_inter.mpr ⟨hvA, hpBU⟩⟩)
      · exact hcolU_ne_F _ _
    · rw [dif_neg hA2, dif_pos hB2]
      have hGexA : ∃ p ∈ G, A.1 = {p.1, p.2} :=
        hclass A.1 A.2 (fun h => hA1 (Or.inl h)) (fun hLU => hA2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hA1 (Or.inr hI)⟩))
      set pA := hGexA.choose
      have hpAG : pA ∈ G := hGexA.choose_spec.1
      have hpAeq : A.1 = {pA.1, pA.2} := hGexA.choose_spec.2
      dsimp only [colG]
      split_ifs with hM
      · intro heq
        set c := (Finset.mem_biUnion.mp hM).choose
        have hpMc : pA ∈ M c := (Finset.mem_biUnion.mp hM).choose_spec.2
        have hce : cU ⟨B.1, hB2⟩ = c := Fin.ext (congrArg Fin.val heq).symm
        have hav := hM_avoid c pA hpMc
        obtain ⟨v, hv⟩ := hmeet
        have hvB := (Finset.mem_inter.mp hv).2
        have hvA := hpAeq ▸ (Finset.mem_inter.mp hv).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
        have hpAb : pA.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).1
        have hpAU : pA.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).2
        have hBcls : B.1 ∈ (LU'.attach.filter (fun X => cU X = c) |>.image Subtype.val) :=
          Finset.mem_image.mpr ⟨⟨B.1, hB2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hce⟩, rfl⟩
        rcases hvA with rfl | rfl
        · exact hav.1 (Finset.mem_biUnion.mpr ⟨B.1, hBcls, Finset.mem_inter.mpr ⟨hvB, hpAb⟩⟩)
        · exact hav.2 (Finset.mem_biUnion.mpr ⟨B.1, hBcls, Finset.mem_inter.mpr ⟨hvB, hpAU⟩⟩)
      · exact (hcolU_ne_F _ _).symm
    · rw [dif_neg hA2, dif_neg hB2]
      have hGexA : ∃ p ∈ G, A.1 = {p.1, p.2} :=
        hclass A.1 A.2 (fun h => hA1 (Or.inl h)) (fun hLU => hA2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hA1 (Or.inr hI)⟩))
      have hGexB : ∃ p ∈ G, B.1 = {p.1, p.2} :=
        hclass B.1 B.2 (fun h => hB1 (Or.inl h)) (fun hLU => hB2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => hB1 (Or.inr hI)⟩))
      set pA := hGexA.choose
      set pB := hGexB.choose
      have hpAG : pA ∈ G := hGexA.choose_spec.1
      have hpAeq : A.1 = {pA.1, pA.2} := hGexA.choose_spec.2
      have hpBG : pB ∈ G := hGexB.choose_spec.1
      have hpBeq : B.1 = {pB.1, pB.2} := hGexB.choose_spec.2
      have hpne : pA ≠ pB := fun h => hne (Subtype.ext (hpAeq.trans (h ▸ hpBeq.symm)))
      have hshare : pA.1 = pB.1 ∨ pA.2 = pB.2 := by
        obtain ⟨v, hv⟩ := hmeet
        have hvA := hpAeq ▸ (Finset.mem_inter.mp hv).1
        have hvB := hpBeq ▸ (Finset.mem_inter.mp hv).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvA hvB
        have hpAb : pA.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).1
        have hpAU : pA.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).2
        have hpBb : pB.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).1
        have hpBU : pB.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).2
        rcases hvA with rfl | rfl <;> rcases hvB with h | h
        · exact Or.inl h
        · exact (Finset.disjoint_left.mp hbu_disj hpAb (h ▸ hpBU)).elim
        · exact (Finset.disjoint_left.mp hbu_disj (h ▸ hpBb) hpAU).elim
        · exact Or.inr h
      dsimp only [colG]
      by_cases hMA : pA ∈ M_all <;> by_cases hMB : pB ∈ M_all
      · rw [dif_pos hMA, dif_pos hMB]
        intro heq
        have hc_eq : (Finset.mem_biUnion.mp hMA).choose = (Finset.mem_biUnion.mp hMB).choose :=
          hcolU_inj heq
        have hA_in : pA ∈ M (Finset.mem_biUnion.mp hMA).choose := (Finset.mem_biUnion.mp hMA).choose_spec.2
        have hB_in : pB ∈ M (Finset.mem_biUnion.mp hMA).choose := hc_eq ▸ (Finset.mem_biUnion.mp hMB).choose_spec.2
        have hnm := hM_match _ pA hA_in pB hB_in hpne
        rcases hshare with h | h
        · exact hnm.1 h
        · exact hnm.2 h
      · rw [dif_pos hMA, dif_neg hMB]; exact hcolU_ne_F _ _
      · rw [dif_neg hMA, dif_pos hMB]; exact (hcolU_ne_F _ _).symm
      · rw [dif_neg hMA, dif_neg hMB]
        intro heq
        have hf_eq := hcolF_inj heq
        exact hfG' _ _ (fun h => hpne (Subtype.mk.inj h)) hshare hf_eq

/-- Obstruction-boosted `k = |b| + 2` coloring closure (`|B_0| <= u - 2`, `|B_0| + |B_1| <= u - 1`).
Closes ALL `u >= 10` in `H1` (`3*u - 5 <= 2*|b|`), plus `(u = 8, |b| = 12)` and `(u = 9, |b| in {13, 14})`. -/
theorem color_of_k_eq_b_add_two_of_B0_B1 {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (hI₀_deg : ∀ y ∈ Finset.univ \ b,
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hsurj : ∀ c : Fin k, ∃ A, cU A = c)
    (hk : k = b.card + 2)
    (hu6 : 6 ≤ (Finset.univ \ b).card)
    (hB0_le :
      (b.filter (fun x => (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
        (fun a => x ∈ a)).card = 0)).card ≤ (Finset.univ \ b).card - 2)
    (hB01_le :
      (b.filter (fun x => (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
        (fun a => x ∈ a)).card ≤ 1)).card ≤ (Finset.univ \ b).card - 1)
    (hpoly : ((Finset.univ \ b).card - 4) * (3 * (Finset.univ \ b).card - 5) +
        ((Finset.univ \ b).card - 5) * ((Finset.univ \ b).card * ((Finset.univ \ b).card - 1)) ≤
        ((Finset.univ \ b).card - 5) * ((b.card + 2) * ((Finset.univ \ b).card - 2)))
    (hkonig : ∀ (H : Finset (Fin n × Fin n)) (d : ℕ),
      (∀ x, (H.filter (fun p => p.1 = x)).card ≤ d) →
      (∀ y, (H.filter (fun p => p.2 = y)).card ≤ d) →
      ∃ c : H → Fin d, ∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → c e₁ ≠ c e₂) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' := LU \ I₀
  have hdeg_eq : ∀ x ∈ b, (LU'.filter (fun a => x ∈ a)).card = (LU.filter (fun a => x ∈ a)).card := by
    intro x hxb
    congr 1; ext a; simp only [LU', Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨haLU, _⟩, hxa⟩; exact ⟨haLU, hxa⟩
    · rintro ⟨haLU, hxa⟩
      exact ⟨⟨haLU, fun hI => Finset.disjoint_left.mp (hI₀_disj_b a hI) hxa hxb⟩, hxa⟩
  have hB0_eq : b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0) =
      b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0) := by
    ext x; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hxb, h⟩ <;> exact ⟨hxb, by rwa [hdeg_eq x hxb] at *⟩
  have hB01_eq : (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)).card =
      (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card ≤ 1)).card := by
    have hd : Disjoint (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0))
        (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)) :=
      Finset.disjoint_left.mpr fun x h0 h1 => by
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hxb, h0⟩ | ⟨hxb, h1⟩) <;> refine ⟨hxb, ?_⟩ <;> rw [← hdeg_eq x hxb] <;> omega
    · rintro ⟨hxb, hle⟩
      have hd := hdeg_eq x hxb
      by_cases h0 : (LU'.filter (fun a => x ∈ a)).card = 0
      · exact Or.inl ⟨hxb, h0⟩
      · exact Or.inr ⟨hxb, by omega⟩
  have hbu : b.card + U.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U]; omega
  have hu6' : 6 ≤ U.card := hu6
  have hB0_le' : (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)).card ≤ U.card - 2 := hB0_le
  have hB01_le' : (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card ≤ 1)).card ≤ U.card - 1 := hB01_le
  obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
    exists_matchings_plus2 L b hb hsize hlin hcov I₀ hI₀_disj_b hI₀_deg cU hcU_prop hsurj hk hu6
      (3 * U.card - 5) (by dsimp only [U] at hu6' ⊢; omega)
      (by
        change 3 * (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)).card +
            (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)).card ≤ 3 * U.card - 5 ∧
          2 * (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)).card +
            (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)).card + (U.card - 4) ≤ 3 * U.card - 5 ∧
          (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)).card +
            (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)).card + 2 * (U.card - 4) ≤ 3 * U.card - 5
        rw [hB0_eq] at hB01_eq ⊢
        omega)
      hpoly
  exact assemble_of_matchings L b hb hsize hlin I₀ hI₀_sub hI₀_disj_b hI₀_pw cU hcU_prop
    (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R hkonig

/-- Standalone `k = |b| + 2` coloring closure (ZERO `B_0`/`B_1` hypotheses needed).
Closes ALL `u >= 14` in `H1` (`3*u - 5 <= 2*|b|`), and ALL `u >= 10` at `|b| = q_11_5(u) - 2`. -/
theorem color_of_k_eq_b_add_two_standalone {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (hI₀_deg : ∀ y ∈ Finset.univ \ b,
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hsurj : ∀ c : Fin k, ∃ A, cU A = c)
    (hk : k = b.card + 2)
    (hu6 : 6 ≤ (Finset.univ \ b).card)
    (hub : (Finset.univ \ b).card ≤ b.card)
    (hpoly : ((Finset.univ \ b).card - 4) * (3 * b.card) +
        ((Finset.univ \ b).card - 5) * ((Finset.univ \ b).card * ((Finset.univ \ b).card - 1)) ≤
        ((Finset.univ \ b).card - 5) * ((b.card + 2) * ((Finset.univ \ b).card - 2)))
    (hkonig : ∀ (H : Finset (Fin n × Fin n)) (d : ℕ),
      (∀ x, (H.filter (fun p => p.1 = x)).card ≤ d) →
      (∀ y, (H.filter (fun p => p.2 = y)).card ≤ d) →
      ∃ c : H → Fin d, ∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → c e₁ ≠ c e₂) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
  have hbu : b.card + U.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U]; omega
  have hB01_le_b : (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)).card ≤ b.card := by
    have hd : Disjoint (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0))
        (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)) :=
      Finset.disjoint_left.mpr fun x h0 h1 => by
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hu6' : 6 ≤ U.card := hu6
  have hub' : U.card ≤ b.card := hub
  obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
    exists_matchings_plus2 L b hb hsize hlin hcov I₀ hI₀_disj_b hI₀_deg cU hcU_prop hsurj hk hu6
      (3 * b.card) (by omega)
      (by
        change 3 * (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)).card +
            (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)).card ≤ 3 * b.card ∧
          2 * (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)).card +
            (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)).card + (U.card - 4) ≤ 3 * b.card ∧
          (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 0)).card +
            (b.filter (fun x => (LU'.filter (fun a => x ∈ a)).card = 1)).card + 2 * (U.card - 4) ≤ 3 * b.card
        omega)
      hpoly
  exact assemble_of_matchings L b hb hsize hlin I₀ hI₀_sub hI₀_disj_b hI₀_pw cU hcU_prop
    (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R hkonig

/- ## Section 8: Ready-to-Use Arithmetic Corollaries for `H1` -/

/-- For ALL `u >= 10` and `3 * u - 5 <= 2 * b`, the obstruction-boosted `k = |b| + 2` inequality holds. -/
lemma arith_plus2_obs_H1 {u b : ℕ} (hu : 10 ≤ u) (hb : 3 * u - 5 ≤ 2 * b) :
    (u - 4) * (3 * u - 5) + (u - 5) * (u * (u - 1)) ≤ (u - 5) * ((b + 2) * (u - 2)) := by
  rcases Nat.exists_eq_add_of_le hu with ⟨m, rfl⟩
  cases m with
  | zero => omega
  | succ m =>
    have h1 : 10 + (m + 1) - 4 = m + 7 := by omega
    have h2 : 10 + (m + 1) - 5 = m + 6 := by omega
    have h3 : 10 + (m + 1) - 1 = m + 10 := by omega
    have h4 : 10 + (m + 1) - 2 = m + 9 := by omega
    have h5 : 3 * (10 + (m + 1)) - 5 = 3 * m + 28 := by omega
    rw [h1, h2, h3, h4, h5]
    rw [h5] at hb
    have hmul : (3 * m + 28) * ((m + 6) * (m + 9)) ≤ (2 * b) * ((m + 6) * (m + 9)) :=
      Nat.mul_le_mul_right _ hb
    have hdiff : (3 * m + 28) * ((m + 6) * (m + 9)) + 4 * ((m + 6) * (m + 9)) =
        2 * ((m + 7) * (3 * m + 28) + (m + 6) * ((10 + (m + 1)) * (m + 10))) +
        (m * m * m + 17 * m * m + 72 * m + 16) := by ring
    have hrhs : 2 * ((m + 6) * ((b + 2) * (m + 9))) =
        2 * b * ((m + 6) * (m + 9)) + 4 * ((m + 6) * (m + 9)) := by ring
    omega

/-- For ALL `u >= 14` and `3 * u - 5 <= 2 * b`, the standalone `k = |b| + 2` inequality holds. -/
lemma arith_plus2_standalone_H1 {u b : ℕ} (hu : 14 ≤ u) (hb : 3 * u - 5 ≤ 2 * b) :
    (u - 4) * (3 * b) + (u - 5) * (u * (u - 1)) ≤ (u - 5) * ((b + 2) * (u - 2)) := by
  rcases Nat.exists_eq_add_of_le hu with ⟨m, rfl⟩
  have h1 : 14 + m - 4 = m + 10 := by omega
  have h2 : 14 + m - 5 = m + 9 := by omega
  have h3 : 14 + m - 1 = m + 13 := by omega
  have h4 : 14 + m - 2 = m + 12 := by omega
  have h5 : 3 * (14 + m) - 5 = 3 * m + 37 := by omega
  rw [h1, h2, h3, h4]
  rw [h5] at hb
  have hcoeff : 3 * (m + 10) ≤ (m + 9) * (m + 12) := by nlinarith
  have hmul : (3 * m + 37) * ((m + 9) * (m + 12) - 3 * (m + 10)) ≤
      (2 * b) * ((m + 9) * (m + 12) - 3 * (m + 10)) := Nat.mul_le_mul_right _ hb
  have hcast : (m + 9) * (m + 12) - 3 * (m + 10) = m * m + 18 * m + 78 := by
    have : (m + 9) * (m + 12) = m * m + 18 * m + 78 + 3 * (m + 10) := by ring
    omega
  rw [hcast] at hmul
  have hpoly : 2 * ((m + 9) * ((14 + m) * (m + 13))) ≤
      (3 * m + 37) * (m * m + 18 * m + 78) + 4 * ((m + 9) * (m + 12)) := by
    nlinarith [sq_nonneg m]
  linarith

/-- For ALL `u >= 8` and `b >= q_11_5(u) - 2`, the obstruction-boosted `k = |b| + 2` inequality holds. -/
lemma arith_plus2_obs_eleven_fifths {u b : ℕ} (hu : 8 ≤ u)
    (hb : (9 * u - 18 + 4 * ((u - 2) / 2)) / 5 - 1 ≤ b) :
    (u - 4) * (3 * u - 5) + (u - 5) * (u * (u - 1)) ≤ (u - 5) * ((b + 2) * (u - 2)) := by
  by_cases h10 : 10 ≤ u
  · refine arith_plus2_obs_H1 h10 ?_
    omega
  · have hu89 : u = 8 ∨ u = 9 := by omega
    rcases hu89 with rfl | rfl <;> nlinarith

end E19SmallOutsidePlus2

end

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro n L _hn14 hsize hlin hcov hbex
  obtain ⟨b, hb, h2b, h35, hu18, hdb,
    I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hUle1_deg, _hTtri, _hTf_pair,
    _ht_ge2, _hr4, _hTf_small, _hcap_fail⟩ := hbex
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU' := LU \ I₀
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have hu18' : 18 ≤ u := hu18
  have h35u : 3 * u - 5 ≤ 2 * b.card := by omega
  have hq_le_b2 : (3 * u) / 2 ≤ b.card + 2 := by omega
  -- 1. Color LU with q = (3 * u) / 2 colors via Chang-Lawler (db = 1)
  have hmin1 : min 1 ((u - 3) / 3) = 1 := by omega
  have hmin2 : min 1 ((u - 2) / 2) = 1 := by omega
  obtain ⟨cU₀, hcU₀⟩ := E19ChangLawlerSharp.color_LU_sharp (db := 1) (q := (3 * u) / 2) L b hb hlin
    (fun x hxb => by have := hdb x hxb; omega)
    (by change 2 ≤ u; omega)
    (by change 3 * ((u - 3) / 2) + min 1 ((u - 3) / 3) + 1 ≤ (3 * u) / 2; rw [hmin1]; omega)
    (by change 3 * u - 6 + 2 * min 1 ((u - 2) / 2) < 2 * ((3 * u) / 2); rw [hmin2]; omega)
    (by change 6 * u - 9 + 5 * min 1 ((u - 2) / 2) < 4 * ((3 * u) / 2); rw [hmin2]; omega)
    (Or.inr (by change 3 * u - 5 + 3 * min 1 ((u - 2) / 2) < 2 * ((3 * u) / 2); rw [hmin2]; omega))
  -- 2. Verify hI₀_deg for I₀: every y in U has <= u - 2 blocks in LU' disjoint from b
  have hI₀_deg : ∀ y ∈ U, (LU'.filter (fun e => Disjoint e b ∧ y ∈ e)).card ≤ u - 2 := by
    intro y hyU
    by_cases hdy1 : (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1
    · have hsub : LU'.filter (fun e => Disjoint e b ∧ y ∈ e) ⊆ LU'.filter (fun a => y ∈ a) :=
        fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩
      exact (Finset.card_le_card hsub).trans (hUle1_deg y hyU hdy1)
    · have htot : (LU.filter (fun a => y ∈ a)).card ≤ u - 1 := E19Db2SmallT.deg_LU_at_y_le L b hlin hyU
      have hdisj : Disjoint (LU'.filter (fun e => Disjoint e b ∧ y ∈ e))
          (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.1
      have hsub : LU'.filter (fun e => Disjoint e b ∧ y ∈ e) ∪
          LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) ⊆ LU.filter (fun a => y ∈ a) :=
        Finset.union_subset
          (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2.2⟩)
          (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hle
      omega
  -- 3. Restrict cU₀ to LU' and shrink to a surjective coloring cU : LU' -> Fin k' (k' <= |b| + 2)
  let cU_res : ↑LU' → Fin ((3 * u) / 2) := fun A => cU₀ ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩
  have hcU_res : ∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU_res A ≠ cU_res B := fun A B hne hmeet =>
    hcU₀ ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
  obtain ⟨k', cU, hk'_le, hcU, hsurj⟩ :=
    E19SmallOutsidePlus.shrink_to_surjective (fun A B : ↑LU' => (A.1 ∩ B.1).Nonempty) cU_res hcU_res
  -- 4. Close k' <= |b| - 1, k' = |b|, k' = |b| + 1, k' = |b| + 2!
  by_cases hlt : k' + 1 ≤ b.card
  · exact E19AsympBlock.color_of_small_outside L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw ⟨cU, hcU⟩ hlt
  by_cases heq0 : k' = b.card
  · obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
      E19SmallOutsidePlus.exists_matchings_eq L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b
        cU hcU heq0 (by change 1 ≤ u; omega) (by change u ≤ b.card; omega)
    exact E19DeWerra.assemble_b_coloring L b hb hsize hlin I₀ hI₀_sub hI₀_disj_b hI₀_pw
      cU hcU (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R
  by_cases heq1 : k' = b.card + 1
  · obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
      E19SmallOutsidePlus.exists_matchings_plus1 L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b
        cU hcU hsurj heq1 (by change 3 ≤ u; omega) (by change u ≤ b.card; omega)
        (E19LargeBlockR2.quad_of_u7_b_ge_u_add2 (by change 7 ≤ u; omega) (by change u + 2 ≤ b.card; omega))
    exact E19DeWerra.assemble_b_coloring L b hb hsize hlin I₀ hI₀_sub hI₀_disj_b hI₀_pw
      cU hcU (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R
  have heq2 : k' = b.card + 2 := by omega
  exact E19SmallOutsidePlus2.color_of_k_eq_b_add_two_standalone L b hb hsize hlin hcov
    I₀ hI₀_sub hI₀_disj_b hI₀_pw hI₀_deg cU hcU hsurj heq2
    (by change 6 ≤ u; omega) (by change u ≤ b.card; omega)
    (E19SmallOutsidePlus2.arith_plus2_standalone_H1 (by change 14 ≤ u; omega) h35u)
    (fun H d hL hR => by
      obtain ⟨c, hcL, hcR⟩ := E19AsympBlock.bipartite_edge_coloring H d hL hR
      exact ⟨c, fun e₁ e₂ hne hsh => by rcases hsh with h | h; exact hcL e₁ e₂ hne h; exact hcR e₁ e₂ hne h⟩)
