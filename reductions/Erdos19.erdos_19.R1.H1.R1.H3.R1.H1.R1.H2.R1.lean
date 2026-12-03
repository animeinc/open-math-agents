import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Reduction `R1` of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H2` (`u <= |b| < (3*u - 5)/2` regime)

Exports `E19ChangLawlerSharpPlus` (`chi(LU) <= 2*u - 1` for ALL `u <= 17` or `D_b <= (u + 5)/3`),
`E19DeWerra`, `E19SmallOutsidePlus`, `E19SecondBlockHall`, `E19LargeBlockR2`, `E19MultiTier`,
`E19RankSum`, and `E19RankSumEFL`. Proves unconditionally on `H2`:
1. Every large block `b` (`n <= 2*|b|`) satisfies `|a cap U| + 3 <= u` for all `a in LU(b)`.
2. Closes `D_b <= 1` for ALL `u >= 7` (`chi(LU) <= (3*u - 3)/2 <= n - 1`).
3. Closes `|B_0| >= u - 1` and `B_{>=2}`-gap whenever `u <= 17` or `D_b <= (u + 5)/3`.
4. Splits cleanly into `H1` (`D_b = 2`) and `H2` (`D_b >= 3`).
-/

section

open Finset
open scoped Classical BigOperators

namespace E19ChangLawlerSharpPlus

lemma card_le_div_of_pairwiseDisjoint_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} {f : α → Finset β} {k : ℕ}
    (hk : 0 < k)
    (hsize : ∀ a ∈ S, k ≤ (f a).card)
    (hsub : ∀ a ∈ S, f a ⊆ T)
    (hpw : (S : Set α).PairwiseDisjoint f) :
    S.card ≤ T.card / k := by
  have hmul : S.card * k ≤ T.card := by
    calc S.card * k = ∑ _a ∈ S, k := by simp
      _ ≤ ∑ a ∈ S, (f a).card := Finset.sum_le_sum hsize
      _ = (S.biUnion f).card := (Finset.card_biUnion hpw).symm
      _ ≤ T.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
  exact Nat.le_div_iff_mul_le hk |>.mpr hmul

lemma deg_at_u_outside_block_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {F : Finset (Finset (Fin n))} (hFL : F ⊆ L)
    {a : Finset (Fin n)} (haL : a ∈ L)
    {s : ℕ} (hs : 2 ≤ s) (hmin : ∀ e ∈ F, s ≤ (e ∩ (Finset.univ \ b)).card)
    {y : Fin n} (hy : y ∈ a ∩ (Finset.univ \ b)) :
    ((F.erase a).filter (fun e => y ∈ e)).card ≤
      ((Finset.univ \ b).card - (a ∩ (Finset.univ \ b)).card) / (s - 1) := by
  let U := Finset.univ \ b
  have hUdiff : (U \ a).card = U.card - (a ∩ U).card := by
    have : U \ a = U \ (a ∩ U) := by ext z; simp
    rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]
  rw [← hUdiff]
  refine card_le_div_of_pairwiseDisjoint_subset (f := fun e => (e ∩ U).erase y) (k := s - 1)
    (by omega) ?_ ?_ ?_
  · intro e he
    have heF : e ∈ F := (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).2
    have hye : y ∈ e := (Finset.mem_filter.mp he).2
    have hyU : y ∈ U := (Finset.mem_inter.mp hy).2
    have hyin : y ∈ e ∩ U := Finset.mem_inter.mpr ⟨hye, hyU⟩
    rw [Finset.card_erase_of_mem hyin]
    have hmin_e : s ≤ (e ∩ U).card := hmin e heF
    omega
  · intro e he z hz
    have he1 := Finset.mem_filter.mp he
    have hea : e ≠ a := (Finset.mem_erase.mp he1.1).1
    have heL : e ∈ L := hFL (Finset.mem_erase.mp he1.1).2
    have hye : y ∈ e := he1.2
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hz_eU := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
    refine Finset.mem_sdiff.mpr ⟨hz_eU.2, fun hza => ?_⟩
    have hsub : ({z, y} : Finset (Fin n)) ⊆ a ∩ e := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hza, hz_eU.1⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hye⟩
    have h2 : 2 ≤ (a ∩ e).card := (Finset.card_pair hzy).symm ▸ Finset.card_le_card hsub
    have := hlin a haL e heL hea.symm
    omega
  · intro e₁ h₁ e₂ h₂ hne
    have he1L : e₁ ∈ L := hFL (Finset.mem_erase.mp (Finset.mem_filter.mp h₁).1).2
    have he2L : e₂ ∈ L := hFL (Finset.mem_erase.mp (Finset.mem_filter.mp h₂).1).2
    have hy1 : y ∈ e₁ := (Finset.mem_filter.mp h₁).2
    have hy2 : y ∈ e₂ := (Finset.mem_filter.mp h₂).2
    exact Finset.disjoint_left.mpr fun z hz₁ hz₂ => by
      have hzy : z ≠ y := (Finset.mem_erase.mp hz₁).1
      have hze1 : z ∈ e₁ := (Finset.mem_inter.mp (Finset.mem_erase.mp hz₁).2).1
      have hze2 : z ∈ e₂ := (Finset.mem_inter.mp (Finset.mem_erase.mp hz₂).2).1
      have hsub : ({z, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hze1, hze2⟩
        · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
      have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy).symm ▸ Finset.card_le_card hsub
      have := hlin e₁ he1L e₂ he2L hne
      omega

lemma deg_at_b_outside_block_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {F : Finset (Finset (Fin n))} (hFL : F ⊆ L)
    {a : Finset (Fin n)} (haL : a ∈ L) (hab : a ≠ b)
    {s : ℕ} (hs : 2 ≤ s) (hmin : ∀ e ∈ F, s ≤ (e ∩ (Finset.univ \ b)).card)
    {db : ℕ} (hdb : ∀ x ∈ b, (L.erase b |>.filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)
      |>.filter (fun e => x ∈ e)).card ≤ db + 1)
    (haU2 : 2 ≤ (a ∩ (Finset.univ \ b)).card)
    (hFLU : F ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) :
    let U := Finset.univ \ b
    (((F.erase a).filter (fun e => (a ∩ e).Nonempty)).filter
      (fun e => ¬ (a ∩ U ∩ e).Nonempty)).card ≤
      min db ((U.card - (a ∩ U).card) / s) := by
  intro U
  let N_b := ((F.erase a).filter (fun e => (a ∩ e).Nonempty)).filter
    (fun e => ¬ (a ∩ U ∩ e).Nonempty)
  by_cases hne : N_b.Nonempty
  · have hxb_ex : ∃ x ∈ a ∩ b, ∀ e ∈ N_b, x ∈ e := by
      obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨h1, hnoU⟩ := Finset.mem_filter.mp he₀
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨hxa, hxe₀⟩ := Finset.mem_inter.mp hx
      have hxb : x ∈ b := by
        by_contra hxnb
        exact hnoU ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨hxa, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnb⟩⟩, hxe₀⟩⟩
      refine ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩, fun e he => ?_⟩
      obtain ⟨he1, henoU⟩ := Finset.mem_filter.mp he
      obtain ⟨x', hx'⟩ := (Finset.mem_filter.mp he1).2
      obtain ⟨hx'a, hx'e⟩ := Finset.mem_inter.mp hx'
      have hx'b : x' ∈ b := by
        by_contra hx'nb
        exact henoU ⟨x', Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨hx'a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx'nb⟩⟩, hx'e⟩⟩
      have hxx' : x' = x := by
        by_contra hdiff
        have hsub : ({x, x'} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        have h2 : 2 ≤ (a ∩ b).card := (Finset.card_pair (Ne.symm hdiff)).symm ▸ Finset.card_le_card hsub
        have := hlin a haL b hb hab
        omega
      exact hxx' ▸ hx'e
    obtain ⟨x, hxab, hxall⟩ := hxb_ex
    have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
    have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
    refine le_min ?_ ?_
    · let LUx := ((L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)).filter (fun e => x ∈ e)
      have ha_LUx : a ∈ LUx := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, haU2⟩, hxa⟩
      have hsub : N_b ⊆ LUx.erase a := by
        intro e he
        have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he1).1,
          Finset.mem_filter.mpr ⟨hFLU (Finset.mem_erase.mp he1).2, hxall e he⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ha_LUx] at hle
      have hdbx := hdb x hxb
      change LUx.card ≤ db + 1 at hdbx
      change N_b.card ≤ db
      omega
    · have hUdiff : (U \ a).card = U.card - (a ∩ U).card := by
        have : U \ a = U \ (a ∩ U) := by ext z; simp
        rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]
      rw [← hUdiff]
      refine card_le_div_of_pairwiseDisjoint_subset (f := fun e => e ∩ U) (k := s) (by omega) ?_ ?_ ?_
      · intro e he
        exact hmin e (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
      · intro e he w hw
        obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw
        refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
        exact (Finset.mem_filter.mp he).2
          ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hwa, hwU⟩, hwe⟩⟩
      · intro e₁ h₁ e₂ h₂ hdiff
        have he1L : e₁ ∈ L := hFL (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
        have he2L : e₂ ∈ L := hFL (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
        exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
            · exact Finset.mem_inter.mpr ⟨hxall e₁ h₁, hxall e₂ h₂⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e₁ he1L e₂ he2L hdiff
          omega
  · have hemp : N_b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change N_b.card ≤ min db ((U.card - (a ∩ U).card) / s)
    rw [hemp]
    simp

lemma arith_ge3_u_bound (u s : ℕ) (hs : 3 ≤ s) (hsu : s ≤ u) :
    s * ((u - s) / (s - 1)) ≤ 3 * ((u - 3) / 2) := by
  by_cases hs3 : s = 3
  · subst hs3; rfl
  · have hs4 : 4 ≤ s := by omega
    set t := (u - s) / (s - 1)
    have hmul : (s - 1) * t ≤ u - s := Nat.mul_div_le (u - s) (s - 1)
    have h3t : 3 * t ≤ (s - 1) * t := Nat.mul_le_mul_right t (by omega)
    have h4mul : 3 * (s * t) ≤ 4 * (u - 4) := by
      have hst : s * t = (s - 1) * t + t := by
        have : s = (s - 1) + 1 := by omega
        calc s * t = ((s - 1) + 1) * t := by rw [← this]
          _ = (s - 1) * t + t := by ring
      omega
    omega

lemma arith_ge3_b_bound (u s : ℕ) (hs : 3 ≤ s) (hsu : s ≤ u) :
    (u - s) / s ≤ (u - 3) / 3 := by
  set t := (u - s) / s
  have hmul : s * t ≤ u - s := Nat.mul_div_le (u - s) s
  have h3t : 3 * t ≤ u - 3 := by
    have : 3 * t ≤ s * t := Nat.mul_le_mul_right t hs
    omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- Decreasing-size greedy coloring of `LU_{>=3} = {a in LU : 3 <= |a cap U|}`. -/
theorem color_LU_ge3 {n db q : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ db + 1)
    (hq : 3 * (((Finset.univ \ b).card - 3) / 2) +
      min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q) :
    let U := Finset.univ \ b
    let LU3 := (L.erase b).filter (fun e => 3 ≤ (e ∩ U).card)
    ∃ c : Finset (Fin n) → Fin q,
      ∀ a ∈ LU3, ∀ e ∈ LU3, a ≠ e → (a ∩ e).Nonempty → c a ≠ c e := by
  intro U LU3
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  have haux : ∀ m : ℕ, ∀ F : Finset (Finset (Fin n)), F.card ≤ m → F ⊆ LU3 →
      ∃ c : Finset (Fin n) → Fin q,
        ∀ a ∈ F, ∀ e ∈ F, a ≠ e → (a ∩ e).Nonempty → c a ≠ c e := by
    intro m
    induction m with
    | zero =>
      intro F hm _
      have hqpos : 0 < q := by omega
      refine ⟨fun _ => ⟨0, hqpos⟩, fun a ha => ?_⟩
      have := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    | succ m ih =>
      intro F hm hFsub
      by_cases hemp : F.Nonempty
      · obtain ⟨a, haF, hmin⟩ := Finset.exists_min_image F (fun e => (e ∩ U).card) hemp
        have hF'sub : F.erase a ⊆ LU3 := (Finset.erase_subset a F).trans hFsub
        have hF'card : (F.erase a).card ≤ m := by
          rw [Finset.card_erase_of_mem haF]
          have := Finset.card_pos.mpr ⟨a, haF⟩
          omega
        obtain ⟨c, hc⟩ := ih (F.erase a) hF'card hF'sub
        have haLU3 := hFsub haF
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU3).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU3).1).1
        have hs3 : 3 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU3).2
        have hsu : (a ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
        have hFL : F ⊆ L := fun e he => (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub he)).1).2
        have hFLU : F ⊆ LU := fun e he => by
          have h1 := Finset.mem_filter.mp (hFsub he)
          exact Finset.mem_filter.mpr ⟨h1.1, by omega⟩
        let nbrs := (F.erase a).filter (fun e => (a ∩ e).Nonempty)
        let N_U := nbrs.filter (fun e => (a ∩ U ∩ e).Nonempty)
        let N_b := nbrs.filter (fun e => ¬ (a ∩ U ∩ e).Nonempty)
        have hpart := Finset.card_filter_add_card_filter_not (s := nbrs) (fun e => (a ∩ U ∩ e).Nonempty)
        have hNU : N_U.card ≤ (a ∩ U).card * ((U.card - (a ∩ U).card) / ((a ∩ U).card - 1)) := by
          have hsub_bi : N_U ⊆ (a ∩ U).biUnion (fun y => (F.erase a).filter (fun e => y ∈ e)) := by
            intro e he
            obtain ⟨h1, ⟨y, hy⟩⟩ := Finset.mem_filter.mp he
            obtain ⟨hyAU, hye⟩ := Finset.mem_inter.mp hy
            exact Finset.mem_biUnion.mpr ⟨y, hyAU, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hye⟩⟩
          calc N_U.card
              ≤ ∑ y ∈ a ∩ U, ((F.erase a).filter (fun e => y ∈ e)).card :=
                (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
            _ ≤ ∑ _y ∈ a ∩ U, ((U.card - (a ∩ U).card) / ((a ∩ U).card - 1)) :=
                Finset.sum_le_sum fun y hy =>
                  deg_at_u_outside_block_le L b hlin hFL haL (by omega) hmin hy
            _ = (a ∩ U).card * ((U.card - (a ∩ U).card) / ((a ∩ U).card - 1)) := by simp
        have hNb : N_b.card ≤ min db ((U.card - (a ∩ U).card) / (a ∩ U).card) :=
          deg_at_b_outside_block_le L b hb hlin hFL haL hab (by omega) hmin hdb
            (show 2 ≤ (a ∩ U).card by omega) hFLU
        have hdeg : nbrs.card < q := by
          have h1 := arith_ge3_u_bound U.card (a ∩ U).card hs3 hsu
          have h2 := arith_ge3_b_bound U.card (a ∩ U).card hs3 hsu
          have h3 : min db ((U.card - (a ∩ U).card) / (a ∩ U).card) ≤ min db ((U.card - 3) / 3) :=
            min_le_min_left db h2
          have hq' : 3 * ((U.card - 3) / 2) + min db ((U.card - 3) / 3) + 1 ≤ q := hq
          change N_U.card + N_b.card = nbrs.card at hpart
          omega
        have hused_lt : (nbrs.image c).card < (Finset.univ : Finset (Fin q)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact Finset.card_image_le.trans_lt hdeg
        obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        refine ⟨fun e => if e = a then γ else c e, fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        by_cases he1 : e₁ = a <;> by_cases he2 : e₂ = a
        · exact (hne (he1.trans he2.symm)).elim
        · subst he1
          simp only [↓reduceIte, he2]
          intro heq
          apply hγ
          exact Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨he2, h₂⟩, hmeet⟩, heq.symm⟩
        · subst he2
          simp only [he1, ↓reduceIte]
          intro heq
          apply hγ
          exact Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨he1, h₁⟩, by rwa [Finset.inter_comm]⟩, heq⟩
        · simp only [he1, he2, ↓reduceIte]
          exact hc e₁ (Finset.mem_erase.mpr ⟨he1, h₁⟩) e₂ (Finset.mem_erase.mpr ⟨he2, h₂⟩) hne hmeet
      · have hqpos : 0 < q := by omega
        exact ⟨fun _ => ⟨0, hqpos⟩, fun a ha => (hemp ⟨a, ha⟩).elim⟩
  exact haux LU3.card LU3 le_rfl (Finset.Subset.refl _)

/-- Venn inequality 1 (Case 0): `2 * q <= |A1| + |A2| + 2 * |A3| + |C11| + |C12|`. -/
lemma venn_three_cover {q : ℕ} (A1 A2 A3 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ) :
    2 * q ≤ A1.card + A2.card + 2 * A3.card +
      (A1 \ (A2 ∪ A3)).card + (A2 \ (A1 ∪ A3)).card := by
  have hsum : ∑ _c : Fin q, 2 ≤
      ∑ c : Fin q, ((if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) +
        2 * (if c ∈ A3 then 1 else 0) +
        (if c ∈ A1 \ (A2 ∪ A3) then 1 else 0) +
        (if c ∈ A2 \ (A1 ∪ A3) then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      simp [Finset.mem_sdiff, h1, h2, h3] at hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3)).card = A3.card := by congr 1; ext x; simp
  have h4 : (Finset.univ.filter (· ∈ A1 \ (A2 ∪ A3))).card = (A1 \ (A2 ∪ A3)).card := by congr 1; ext x; simp
  have h5 : (Finset.univ.filter (· ∈ A2 \ (A1 ∪ A3))).card = (A2 \ (A1 ∪ A3)).card := by congr 1; ext x; simp
  rw [h1, h2, h3, h4, h5] at hsum
  omega

/-- Venn inequality 2 (Case 3, sharp with `C3`):
`2 * q <= |A1| + |A2| + |A3| + |C11| + |C12| + |C3|`. -/
lemma venn_three_cover_C3 {q : ℕ} (A1 A2 A3 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ) :
    2 * q ≤ A1.card + A2.card + A3.card +
      (A1 \ (A2 ∪ A3)).card + (A2 \ (A1 ∪ A3)).card + (A3 \ (A1 ∪ A2)).card := by
  have hsum : ∑ _c : Fin q, 2 ≤
      ∑ c : Fin q, ((if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) +
        (if c ∈ A3 then 1 else 0) +
        (if c ∈ A1 \ (A2 ∪ A3) then 1 else 0) +
        (if c ∈ A2 \ (A1 ∪ A3) then 1 else 0) +
        (if c ∈ A3 \ (A1 ∪ A2) then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      simp [Finset.mem_sdiff, h1, h2, h3] at hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3)).card = A3.card := by congr 1; ext x; simp
  have h4 : (Finset.univ.filter (· ∈ A1 \ (A2 ∪ A3))).card = (A1 \ (A2 ∪ A3)).card := by congr 1; ext x; simp
  have h5 : (Finset.univ.filter (· ∈ A2 \ (A1 ∪ A3))).card = (A2 \ (A1 ∪ A3)).card := by congr 1; ext x; simp
  have h6 : (Finset.univ.filter (· ∈ A3 \ (A1 ∪ A2))).card = (A3 \ (A1 ∪ A2)).card := by congr 1; ext x; simp
  rw [h1, h2, h3, h4, h5, h6] at hsum
  omega

/-- Venn inequality 3 (Case 3, `z in T` with `C3` instead of `A3`):
`2 * q <= |(univ \ A1) cup (univ \ A2)| + |A1| + |A2| + |C3|`. -/
lemma venn_missing_union_C3 {q : ℕ} (A1 A2 A3 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ) :
    2 * q ≤ ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card +
      A1.card + A2.card + (A3 \ (A1 ∪ A2)).card := by
  have hsum : ∑ _c : Fin q, 2 ≤
      ∑ c : Fin q, ((if c ∈ (Finset.univ \ A1) ∪ (Finset.univ \ A2) then 1 else 0) +
        (if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) +
        (if c ∈ A3 \ (A1 ∪ A2) then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      simp [Finset.mem_sdiff, h1, h2, h3] at hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum
  have h0 : (Finset.univ.filter (· ∈ (Finset.univ \ A1) ∪ (Finset.univ \ A2))).card =
      ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card := by congr 1; ext x; simp
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3 \ (A1 ∪ A2))).card = (A3 \ (A1 ∪ A2)).card := by congr 1; ext x; simp
  rw [h0, h1, h2, h3] at hsum
  omega

/-- Venn inequality 4 (Cases 1 and 2: `f3 = {w1, w2, x_a} in M3` with `w1 in T, w2 in S1`):
exact pointwise 32-case boolean identity giving `4 * q <= 6 * u - 9 + 5 * D`. -/
lemma venn_case_TS1 {q : ℕ} (A1 A2 A3 U1 U2 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ)
    (hf3 : Finset.univ \ A3 ⊆ U1 ∪ U2) :
    4 * q ≤ 2 * A1.card + A2.card + A3.card + 2 * U1.card + U2.card +
      2 * ((Finset.univ \ A1) \ U1).card + ((Finset.univ \ A2) \ U1).card +
      ((Finset.univ \ A1) \ U2).card := by
  have hsum : ∑ _c : Fin q, 4 ≤
      ∑ c : Fin q, (2 * (if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) +
        (if c ∈ A3 then 1 else 0) + 2 * (if c ∈ U1 then 1 else 0) + (if c ∈ U2 then 1 else 0) +
        2 * (if c ∈ (Finset.univ \ A1) \ U1 then 1 else 0) +
        (if c ∈ (Finset.univ \ A2) \ U1 then 1 else 0) +
        (if c ∈ (Finset.univ \ A1) \ U2 then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    have hf3c : c ∉ A3 → c ∈ U1 ∪ U2 := fun h => hf3 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, h⟩)
    simp only [Finset.mem_union] at hc hf3c
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      by_cases hu1 : c ∈ U1 <;> by_cases hu2 : c ∈ U2 <;>
      simp [Finset.mem_sdiff, h1, h2, h3, hu1, hu2] at hc hf3c ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3)).card = A3.card := by congr 1; ext x; simp
  have h4 : (Finset.univ.filter (· ∈ U1)).card = U1.card := by congr 1; ext x; simp
  have h5 : (Finset.univ.filter (· ∈ U2)).card = U2.card := by congr 1; ext x; simp
  have h6 : (Finset.univ.filter (· ∈ (Finset.univ \ A1) \ U1)).card = ((Finset.univ \ A1) \ U1).card := by
    congr 1; ext x; simp
  have h7 : (Finset.univ.filter (· ∈ (Finset.univ \ A2) \ U1)).card = ((Finset.univ \ A2) \ U1).card := by
    congr 1; ext x; simp
  have h8 : (Finset.univ.filter (· ∈ (Finset.univ \ A1) \ U2)).card = ((Finset.univ \ A1) \ U2).card := by
    congr 1; ext x; simp
  rw [h1, h2, h3, h4, h5, h6, h7, h8] at hsum
  omega

set_option maxHeartbeats 1200000 in
/-- Upgraded Chang-Lawler + 1-step `{y1, y2, x_a}` recoloring theorem with Case 3 `LU3_xa cap T`
refinement, proving `9 * u - 18 + 4 * D < 5 * q` (improving `9 * u - 16 + 4 * D` by `-2`). -/
theorem color_LU_sharp_plus {n db q : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ db + 1)
    (_hu2 : 2 ≤ (Finset.univ \ b).card)
    (hq_big : 3 * (((Finset.univ \ b).card - 3) / 2) +
      min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q)
    (hq_c0 : 3 * (Finset.univ \ b).card - 6 +
      2 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q)
    (hq_c12 : 6 * (Finset.univ \ b).card - 9 +
      5 * min db (((Finset.univ \ b).card - 2) / 2) < 4 * q)
    (hq_c3 :
      (9 * (Finset.univ \ b).card - 18 +
        4 * min db (((Finset.univ \ b).card - 2) / 2) < 5 * q ∧
       7 * (Finset.univ \ b).card - 13 +
        3 * min db (((Finset.univ \ b).card - 2) / 2) < 4 * q) ∨
      3 * (Finset.univ \ b).card - 5 +
        3 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin q, ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU
  let LU3 := (L.erase b).filter (fun e => 3 ≤ (e ∩ U).card)
  let LU2 := (L.erase b).filter (fun e => (e ∩ U).card = 2)
  have hLU_eq : LU = LU3 ∪ LU2 := by
    ext e
    simp only [LU, LU3, LU2, Finset.mem_union, Finset.mem_filter]
    by_cases h : e ∈ L.erase b
    · simp only [h, true_and]; omega
    · simp only [h, false_and, or_self]
  have hdisj32 : Disjoint LU3 LU2 := Finset.disjoint_left.mpr fun e h3 h2 => by
    have := (Finset.mem_filter.mp h3).2
    have := (Finset.mem_filter.mp h2).2
    omega
  -- Helper: number of blocks in S ⊆ LU containing a vertex z ∈ U
  have hdeg_z : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU → ∀ z ∈ U,
      (S.filter (fun e => z ∈ e)).card ≤ U.card - 1 := by
    intro S hS z hz
    have hcard_er : (U.erase z).card = U.card - 1 := Finset.card_erase_of_mem hz
    rw [← hcard_er]
    have h1 := card_le_div_of_pairwiseDisjoint_subset (S := S.filter (fun e => z ∈ e))
      (T := U.erase z) (f := fun e => (e ∩ U).erase z) (k := 1) (by omega)
      (fun e he => by
        have heLU := hS (Finset.mem_filter.mp he).1
        have hze := (Finset.mem_filter.mp he).2
        have h2 := (Finset.mem_filter.mp heLU).2
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hze, hz⟩)]; omega)
      (fun e he w hw => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
        (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
      (fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwz : w ≠ z := (Finset.mem_erase.mp hw₁).1
        have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
        have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
        have hsub : ({w, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwz).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ he1L e₂ he2L hne; omega)
    simpa using h1
  -- Tightened helper: if some e3 ∈ S with |e3 ∩ U| >= 3 contains z ∈ U, then deg_S(z) <= |U| - 2
  have hdeg_z_of_ge3 : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU → ∀ z ∈ U,
      ∀ e3 ∈ S, z ∈ e3 → 3 ≤ (e3 ∩ U).card →
      (S.filter (fun e => z ∈ e)).card ≤ U.card - 2 := by
    intro S hS z hz e3 he3S hze3 he3_ge3
    let Sz := S.filter (fun e => z ∈ e)
    have he3Sz : e3 ∈ Sz := Finset.mem_filter.mpr ⟨he3S, hze3⟩
    have hpw : (Sz : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase z) := by
      intro e₁ h₁ e₂ h₂ hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwz : w ≠ z := (Finset.mem_erase.mp hw₁).1
        have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
        have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
        have hsub : ({w, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwz).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ he1L e₂ he2L hne; omega
    have hsum_ge : Sz.card + 1 ≤ ∑ e ∈ Sz, ((e ∩ U).erase z).card := by
      rw [← Finset.add_sum_erase Sz (fun e => ((e ∩ U).erase z).card) he3Sz]
      have h1 : 2 ≤ ((e3 ∩ U).erase z).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hze3, hz⟩)]; omega
      have h2 : (Sz.erase e3).card ≤ ∑ e ∈ Sz.erase e3, ((e ∩ U).erase z).card := by
        calc (Sz.erase e3).card = ∑ _e ∈ Sz.erase e3, 1 := by simp
          _ ≤ ∑ e ∈ Sz.erase e3, ((e ∩ U).erase z).card := Finset.sum_le_sum fun e he => by
              have heSz := (Finset.mem_erase.mp he).2
              have heLU := hS (Finset.mem_filter.mp heSz).1
              have hze := (Finset.mem_filter.mp heSz).2
              have hge2 := (Finset.mem_filter.mp heLU).2
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hze, hz⟩)]; omega
      have hcard_er : (Sz.erase e3).card + 1 = Sz.card := by
        rw [Finset.card_erase_of_mem he3Sz]
        have := Finset.card_pos.mpr ⟨e3, he3Sz⟩
        omega
      omega
    have hsum_le : ∑ e ∈ Sz, ((e ∩ U).erase z).card ≤ U.card - 1 := by
      calc ∑ e ∈ Sz, ((e ∩ U).erase z).card
          = (Sz.biUnion (fun e => (e ∩ U).erase z)).card := (Finset.card_biUnion hpw).symm
        _ ≤ (U.erase z).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun e _ w hw =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
        _ = U.card - 1 := Finset.card_erase_of_mem hz
    change Sz.card ≤ U.card - 2
    omega
  -- Helper: number of blocks in S ⊆ LU \ {a} containing x ∈ a ∩ b (where a ∈ LU)
  have hdeg_x_erase : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU →
      ∀ a ∈ LU, ∀ x ∈ a ∩ b, a ∉ S →
      (S.filter (fun e => x ∈ e)).card ≤ min db ((U.card - 2) / 2) := by
    intro S hS a haLU x hxab ha_nS
    have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
    have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
    have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    refine le_min ?_ ?_
    · have hsub : S.filter (fun e => x ∈ e) ⊆ (LU.filter (fun e => x ∈ e)).erase a := by
        intro e he
        exact Finset.mem_erase.mpr ⟨fun h => ha_nS (h ▸ (Finset.mem_filter.mp he).1),
          Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨haLU, hxa⟩)] at hle
      have hdbx : (LU.filter (fun e => x ∈ e)).card ≤ db + 1 := hdb x hxb
      omega
    · have hUdiff : (U \ a).card ≤ U.card - 2 := by
        have : U \ a = U \ (a ∩ U) := by ext w; simp
        rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]
        omega
      have h1 := card_le_div_of_pairwiseDisjoint_subset (S := S.filter (fun e => x ∈ e))
        (T := U \ a) (f := fun e => e ∩ U) (k := 2) (by omega)
        (fun e he => (Finset.mem_filter.mp (hS (Finset.mem_filter.mp he).1)).2)
        (fun e he w hw => by
          obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw
          refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ hwU)
          have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp he).1)).1).2
          have hea : e ≠ a := fun h => ha_nS (h ▸ (Finset.mem_filter.mp he).1)
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hxa⟩
          have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e heL a haL hea; omega)
        (fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e₁ he1L e₂ he2L hne; omega)
      exact h1.trans (Nat.div_le_div_right hUdiff)
  -- Helper: weighted degree at y ∈ a ∩ U (where |a ∩ U| = 2) inside S = LU3 ∪ F
  have hdeg_y_weighted : ∀ (F : Finset (Finset (Fin n))), F ⊆ LU2 →
      ∀ a ∈ LU2, a ∉ F → ∀ y ∈ a ∩ U,
      ((LU3 ∪ F).filter (fun e => y ∈ e)).card + (LU3.filter (fun e => y ∈ e)).card ≤ U.card - 2 := by
    intro F hF a haLU2 ha_nF y hy
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).2
    have haU : (a ∩ U).card = 2 := (Finset.mem_filter.mp haLU2).2
    have hyU : y ∈ U := (Finset.mem_inter.mp hy).2
    have hya : y ∈ a := (Finset.mem_inter.mp hy).1
    let S := (LU3 ∪ F).filter (fun e => y ∈ e)
    let S3 := LU3.filter (fun e => y ∈ e)
    let S2 := F.filter (fun e => y ∈ e)
    have hSunion : S = S3 ∪ S2 := by ext e; simp [S, S3, S2, Finset.mem_union, Finset.mem_filter]; tauto
    have hSdisj : Disjoint S3 S2 := Finset.disjoint_left.mpr fun e h1 h2 =>
      Finset.disjoint_left.mp hdisj32 (Finset.mem_filter.mp h1).1 (hF (Finset.mem_filter.mp h2).1)
    have hScard : S.card = S3.card + S2.card := by rw [hSunion, Finset.card_union_of_disjoint hSdisj]
    have hUdiff : (U \ a).card = U.card - 2 := by
      have : U \ a = U \ (a ∩ U) := by ext w; simp
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, haU]
    have hSL : S ⊆ L := fun e he => by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with h | h
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hF h)).1).2
    have ha_nS : a ∉ S := fun haS => by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp haS).1 with h | h
      · exact Finset.disjoint_left.mp hdisj32 h haLU2
      · exact ha_nF h
    have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
      intro e₁ h₁ e₂ h₂ hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
        have hsub : ({w, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ (hSL h₁) e₂ (hSL h₂) hne; omega
    have hsubU : S.biUnion (fun e => (e ∩ U).erase y) ⊆ U \ a := by
      intro w hw
      obtain ⟨e, heS, hw'⟩ := Finset.mem_biUnion.mp hw
      have hwy : w ≠ y := (Finset.mem_erase.mp hw').1
      obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hw').2
      refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
      have hea : e ≠ a := fun h => ha_nS (h ▸ heS)
      have hsub : ({w, y} : Finset (Fin n)) ⊆ e ∩ a := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp heS).2, hya⟩
      have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have := hlin e (hSL heS) a haL hea; omega
    have hsum_le : 2 * S3.card + S2.card ≤ (U \ a).card := by
      calc 2 * S3.card + S2.card
          = ∑ _e ∈ S3, 2 + ∑ _e ∈ S2, 1 := by simp [mul_comm]
        _ ≤ ∑ e ∈ S3, ((e ∩ U).erase y).card + ∑ e ∈ S2, ((e ∩ U).erase y).card := by
            apply Nat.add_le_add
            · refine Finset.sum_le_sum fun e he => ?_
              have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU⟩)]; omega
            · refine Finset.sum_le_sum fun e he => ?_
              have h2 := (Finset.mem_filter.mp (hF (Finset.mem_filter.mp he).1)).2
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU⟩)]; omega
        _ = ∑ e ∈ S, ((e ∩ U).erase y).card := by rw [hSunion, Finset.sum_union hSdisj]
        _ = (S.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
        _ ≤ (U \ a).card := Finset.card_le_card hsubU
    change S.card + S3.card ≤ U.card - 2
    omega
  -- Inductive coloring of LU3 ∪ F for all F ⊆ LU2
  have hex_F : ∀ F : Finset (Finset (Fin n)), F ⊆ LU2 →
      ∃ c : Finset (Fin n) → Fin q,
        ∀ e₁ ∈ LU3 ∪ F, ∀ e₂ ∈ LU3 ∪ F, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨c, hc⟩ := color_LU_ge3 L b hb hlin hdb hq_big
      refine ⟨c, fun e₁ h₁ e₂ h₂ => ?_⟩
      rw [Finset.union_empty] at h₁ h₂
      exact hc e₁ h₁ e₂ h₂
    | @insert a F ha_nF ih =>
      intro hsub
      have haLU2 : a ∈ LU2 := hsub (Finset.mem_insert_self a F)
      have hFsub : F ⊆ LU2 := (Finset.subset_insert a F).trans hsub
      obtain ⟨c, hc⟩ := ih hFsub
      let S := LU3 ∪ F
      have hS_LU : S ⊆ LU := fun e he => by
        rw [hLU_eq]; rcases Finset.mem_union.mp he with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (hFsub h)
      have haLU : a ∈ LU := hLU_eq ▸ Finset.mem_union_right _ haLU2
      have ha_nS : a ∉ S := fun haS => by
        rcases Finset.mem_union.mp haS with h | h
        · exact Finset.disjoint_left.mp hdisj32 h haLU2
        · exact ha_nF h
      have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).2
      have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).1
      have haU_card : (a ∩ U).card = 2 := (Finset.mem_filter.mp haLU2).2
      -- Try direct coloring of a
      by_cases hfree : ∃ γ : Fin q, ∀ e ∈ S, (a ∩ e).Nonempty → c e ≠ γ
      · obtain ⟨γ, hγ⟩ := hfree
        refine ⟨fun e => if e = a then γ else c e, fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        have h1' : e₁ = a ∨ e₁ ∈ S := by
          simp only [S, Finset.mem_union, Finset.mem_insert] at h₁ ⊢; tauto
        have h2' : e₂ = a ∨ e₂ ∈ S := by
          simp only [S, Finset.mem_union, Finset.mem_insert] at h₂ ⊢; tauto
        rcases h1' with rfl | h1S <;> rcases h2' with rfl | h2S
        · exact (hne rfl).elim
        · simp only [↓reduceIte, show e₂ ≠ e₁ from hne.symm]
          exact fun h => hγ e₂ h2S hmeet h.symm
        · simp only [show e₁ ≠ e₂ from hne, ↓reduceIte]
          exact fun h => hγ e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1 : e₁ ≠ a := fun h => ha_nS (h ▸ h1S)
          have hne2 : e₂ ≠ a := fun h => ha_nS (h ▸ h2S)
          simp only [hne1, hne2, ↓reduceIte]
          exact hc e₁ h1S e₂ h2S hne hmeet
      -- Try 1-step recoloring of some f ∈ F
      by_cases hrec : ∃ f ∈ F, ∃ δ : Fin q,
          (∀ e ∈ S.erase f, (f ∩ e).Nonempty → c e ≠ δ) ∧
          (∀ e ∈ S.erase f, (a ∩ e).Nonempty → c e ≠ c f) ∧
          (δ ≠ c f)
      · obtain ⟨f, hfF, δ, hδ_free, hcf_free, hδne⟩ := hrec
        have hfa : f ≠ a := fun h => ha_nF (h ▸ hfF)
        let c' : Finset (Fin n) → Fin q := fun e =>
          if e = a then c f else if e = f then δ else c e
        refine ⟨c', fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        have h1' : e₁ = a ∨ e₁ = f ∨ e₁ ∈ S.erase f := by
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at h₁ ⊢
          by_cases h : e₁ = f <;> tauto
        have h2' : e₂ = a ∨ e₂ = f ∨ e₂ ∈ S.erase f := by
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at h₂ ⊢
          by_cases h : e₂ = f <;> tauto
        rcases h1' with h1a | h1f | h1S <;> rcases h2' with h2a | h2f | h2S
        · exact (hne (h1a.trans h2a.symm)).elim
        · rw [h1a, h2f]; simp [c', hfa, hδne.symm]
        · have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          rw [h1a] at hmeet ⊢
          simp only [c', ↓reduceIte, hne2a, hne2f]
          exact fun h => hcf_free e₂ h2S hmeet h.symm
        · rw [h1f, h2a]; simp [c', hfa, hδne]
        · exact (hne (h1f.trans h2f.symm)).elim
        · have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          rw [h1f] at hmeet ⊢
          simp only [c', hfa, ↓reduceIte, hne2a, hne2f]
          exact fun h => hδ_free e₂ h2S hmeet h.symm
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          rw [h2a] at hmeet ⊢
          simp only [c', hne1a, hne1f, ↓reduceIte]
          exact fun h => hcf_free e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          rw [h2f] at hmeet ⊢
          simp only [c', hne1a, hne1f, hfa, ↓reduceIte]
          exact fun h => hδ_free e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          simp only [c', hne1a, hne1f, hne2a, hne2f, ↓reduceIte]
          exact hc e₁ (Finset.mem_erase.mp h1S).2 e₂ (Finset.mem_erase.mp h2S).2 hne hmeet
      -- Contradiction from ¬hfree and ¬hrec
      exfalso
      obtain ⟨y1, y2, hy12, haU_eq⟩ := Finset.card_eq_two.mp haU_card
      have hy1_aU : y1 ∈ a ∩ U := haU_eq ▸ Finset.mem_insert_self y1 {y2}
      have hy2_aU : y2 ∈ a ∩ U := haU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y2)
      have hy1a : y1 ∈ a := (Finset.mem_inter.mp hy1_aU).1
      have hy2a : y2 ∈ a := (Finset.mem_inter.mp hy2_aU).1
      have hy1U : y1 ∈ U := (Finset.mem_inter.mp hy1_aU).2
      have hy2U : y2 ∈ U := (Finset.mem_inter.mp hy2_aU).2
      have hUdiff : (U \ a).card = U.card - 2 := by
        have : U \ a = U \ (a ∩ U) := by ext w; simp
        rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, haU_card]
      let D := min db ((U.card - 2) / 2)
      let Used (v : Fin n) : Finset (Fin q) := (S.filter (fun e => v ∈ e)).image c
      let A1 : Finset (Fin q) := Used y1
      let A2 : Finset (Fin q) := Used y2
      let A3 : Finset (Fin q) := (S.filter (fun e => (a ∩ b ∩ e).Nonempty)).image c
      have hcov : A1 ∪ A2 ∪ A3 = Finset.univ := by
        ext γ
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_contra hnot
        apply hfree
        refine ⟨γ, fun e heS hmeet hce => hnot ?_⟩
        obtain ⟨v, hv⟩ := hmeet
        obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
        by_cases hvb : v ∈ b
        · right
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
            ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩
        · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
          rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
          rcases hvU with rfl | rfl
          · left; left; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩
          · left; right; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩
      let g1 := (LU3.filter (fun e => y1 ∈ e)).card
      let g2 := (LU3.filter (fun e => y2 ∈ e)).card
      have hA1_le : A1.card + g1 ≤ U.card - 2 :=
        (Nat.add_le_add_right Finset.card_image_le g1).trans
          (hdeg_y_weighted F hFsub a haLU2 ha_nF y1 hy1_aU)
      have hA2_le : A2.card + g2 ≤ U.card - 2 :=
        (Nat.add_le_add_right Finset.card_image_le g2).trans
          (hdeg_y_weighted F hFsub a haLU2 ha_nF y2 hy2_aU)
      have hS_xa_le_D : (S.filter (fun e => (a ∩ b ∩ e).Nonempty)).card ≤ D := by
        by_cases hab_ne : (a ∩ b).Nonempty
        · obtain ⟨x, hxab⟩ := hab_ne
          have hsub3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) ⊆ S.filter (fun e => x ∈ e) := by
            intro e he
            obtain ⟨heS, ⟨x', hx'⟩⟩ := Finset.mem_filter.mp he
            obtain ⟨hx'ab, hx'e⟩ := Finset.mem_inter.mp hx'
            have hxx' : x' = x := Finset.card_le_one.mp (hlin a haL b hb hab) x' hx'ab x hxab
            exact Finset.mem_filter.mpr ⟨heS, hxx' ▸ hx'e⟩
          exact (Finset.card_le_card hsub3).trans (hdeg_x_erase S hS_LU a haLU x hxab ha_nS)
        · have hemp3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ ⟨x, hx⟩; exact hab_ne ⟨x, (Finset.mem_inter.mp hx).1⟩
          rw [hemp3]; simp
      have hA3_le : A3.card ≤ D := Finset.card_image_le.trans hS_xa_le_D
      let C11 := A1 \ (A2 ∪ A3)
      let C12 := A2 \ (A1 ∪ A3)
      let C3 := A3 \ (A1 ∪ A2)
      let S1 : Finset (Fin n) := (U \ a).filter (fun z => ∃ f ∈ F, y1 ∈ f ∧ z ∈ f ∧ c f ∈ C11)
      let S2 : Finset (Fin n) := (U \ a).filter (fun z => ∃ f ∈ F, y2 ∈ f ∧ z ∈ f ∧ c f ∈ C12)
      let T : Finset (Fin n) := S1 ∩ S2
      let F_xa := F.filter (fun f => (a ∩ b ∩ f).Nonempty)
      let LU3_xa := LU3.filter (fun e => (a ∩ b ∩ e).Nonempty)
      let M3 := F.filter (fun f => (a ∩ b ∩ f).Nonempty ∧ c f ∈ C3)
      have hM3_sub_Fxa : M3 ⊆ F_xa := fun f hf => by
        have hf' := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨hf'.1, hf'.2.1⟩
      have hM3_le_Fxa : M3.card ≤ F_xa.card := Finset.card_le_card hM3_sub_Fxa
      have hFxa_le_D : F_xa.card ≤ D := by
        have hsub : F_xa ⊆ S.filter (fun e => (a ∩ b ∩ e).Nonempty) := fun f hf => by
          have hf' := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hf'.1, hf'.2⟩
        exact (Finset.card_le_card hsub).trans hS_xa_le_D
      have hA3_le_sum : A3.card ≤ F_xa.card + LU3_xa.card := by
        have hsub : S.filter (fun e => (a ∩ b ∩ e).Nonempty) ⊆ F_xa ∪ LU3_xa := by
          intro e he
          have he' := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp he'.1 with h3 | hF
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h3, he'.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hF, he'.2⟩)
        exact Finset.card_image_le.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
      have hC3_le_sum : C3.card ≤ M3.card + LU3_xa.card := by
        have hsub : C3 ⊆ M3.image c ∪ LU3_xa.image c := by
          intro γ hγ
          obtain ⟨e, he, hce⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hγ).1
          obtain ⟨heS, hmeet⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heS with h3 | hF
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨h3, hmeet⟩, hce⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨e, Finset.mem_filter.mpr ⟨hF, hmeet, hce ▸ hγ⟩, hce⟩)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
      have hC3_le_D : C3.card ≤ D := (Finset.card_le_card Finset.sdiff_subset).trans hA3_le
      -- Unified pairwise-disjointness & U \ a containment for Xall = F_xa ∪ LU3_xa
      let Xall := F_xa ∪ LU3_xa
      have hdisj_FL : Disjoint F_xa LU3_xa := Finset.disjoint_left.mpr fun e h1 h2 =>
        Finset.disjoint_left.mp hdisj32 (Finset.mem_filter.mp h2).1 (hFsub (Finset.mem_filter.mp h1).1)
      have hXL : ∀ e ∈ Xall, e ∈ L ∧ e ≠ a ∧ (a ∩ b ∩ e).Nonempty := fun e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · have hf := Finset.mem_filter.mp h1
          exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf.1)).1).2,
            fun h => ha_nF (h ▸ hf.1), hf.2⟩
        · have h3 := Finset.mem_filter.mp h2
          exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h3.1).1).2,
            fun h => Finset.disjoint_left.mp hdisj32 (h ▸ h3.1) haLU2, h3.2⟩
      have hXall_pw : (Xall : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e ∩ U) := by
        intro e₁ h₁ e₂ h₂ hne
        obtain ⟨he1L, _, ⟨x₁, hx₁⟩⟩ := hXL e₁ h₁
        obtain ⟨he2L, _, ⟨x₂, hx₂⟩⟩ := hXL e₂ h₂
        have hxeq : x₁ = x₂ := Finset.card_le_one.mp (hlin a haL b hb hab) x₁
          (Finset.mem_inter.mp hx₁).1 x₂ (Finset.mem_inter.mp hx₂).1
        have hx1b : x₁ ∈ b := (Finset.mem_inter.mp (Finset.mem_inter.mp hx₁).1).2
        exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwx : w ≠ x₁ := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hx1b (h ▸ (Finset.mem_inter.mp hw₁).2)
          have hsub2 : ({w, x₁} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx₁).2, hxeq ▸ (Finset.mem_inter.mp hx₂).2⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub2
          have := hlin e₁ he1L e₂ he2L hne; omega
      have hXall_sub_Ua : ∀ e ∈ Xall, e ∩ U ⊆ U \ a := by
        intro e heX w hweU
        obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hweU
        obtain ⟨heL, hea, ⟨x, hx⟩⟩ := hXL e heX
        have hxab := (Finset.mem_inter.mp hx).1
        have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
        have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
        have hxe : x ∈ e := (Finset.mem_inter.mp hx).2
        refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
        have hwx : w ≠ x := fun h =>
          Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ hwU)
        have hsub2 : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
          · exact Finset.mem_inter.mpr ⟨hxe, hxa⟩
        have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub2
        have := hlin e heL a haL hea; omega
      have hpack_xa : 2 * F_xa.card + 3 * LU3_xa.card ≤ U.card - 2 := by
        calc 2 * F_xa.card + 3 * LU3_xa.card
            = ∑ _e ∈ F_xa, 2 + ∑ _e ∈ LU3_xa, 3 := by simp [mul_comm]
          _ ≤ ∑ e ∈ F_xa, (e ∩ U).card + ∑ e ∈ LU3_xa, (e ∩ U).card := by
              apply Nat.add_le_add
              · exact Finset.sum_le_sum fun e he => by
                  have h2 := (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp he).1)).2; omega
              · exact Finset.sum_le_sum fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          _ = ∑ e ∈ Xall, (e ∩ U).card := by rw [Finset.sum_union hdisj_FL]
          _ = (Xall.biUnion (fun e => e ∩ U)).card := (Finset.card_biUnion hXall_pw).symm
          _ ≤ (U \ a).card := Finset.card_le_card (Finset.biUnion_subset.mpr hXall_sub_Ua)
          _ = U.card - 2 := hUdiff
      -- Bounds |C11| <= |S1| + g1 and |C12| <= |S2| + g2
      have hC11_le : C11.card ≤ S1.card + g1 := by
        have hC11_sub : C11 ⊆ (S1.biUnion (fun z => (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c)) ∪
            (LU3.filter (fun e => y1 ∈ e)).image c := by
          intro γ hγ
          have hγA1 : γ ∈ A1 := (Finset.mem_sdiff.mp hγ).1
          obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hγA1
          obtain ⟨heS, hy1e⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heS with he3 | heF
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he3, hy1e⟩, hce⟩)
          · have heLU2 : e ∈ LU2 := hFsub heF
            have heU2 : (e ∩ U).card = 2 := (Finset.mem_filter.mp heLU2).2
            have hy1_eU : y1 ∈ e ∩ U := Finset.mem_inter.mpr ⟨hy1e, hy1U⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hy1_eU]; omega : 0 < ((e ∩ U).erase y1).card)
            have hzy1 : z ≠ y1 := (Finset.mem_erase.mp hz).1
            obtain ⟨hze, hzU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
            have hzna : z ∉ a := fun hza => by
              have hea : e ≠ a := fun h => ha_nF (h ▸ heF)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU2).1).2
              have hsub2 : ({z, y1} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hze, hza⟩
                · exact Finset.mem_inter.mpr ⟨hy1e, hy1a⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hzy1).symm ▸ Finset.card_le_card hsub2
              have := hlin e heL a haL hea; omega
            have hzS1 : z ∈ S1 := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzU, hzna⟩, ⟨e, heF, hy1e, hze, hce ▸ hγ⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨z, hzS1, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hy1e, hze⟩, hce⟩⟩)
        have hF_uniq : ∀ z ∈ S1, (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).card ≤ 1 := by
          intro z hz
          have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hzy1 : z ≠ y1 := fun h => hzna (h ▸ hy1a)
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₂).1)).1).2
          have hsub2 : ({z, y1} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy1).symm ▸ Finset.card_le_card hsub2
          have := hlin e₁ he1L e₂ he2L hne; omega
        calc C11.card
            ≤ (S1.biUnion (fun z => (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c)).card +
                ((LU3.filter (fun e => y1 ∈ e)).image c).card :=
              (Finset.card_le_card hC11_sub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ z ∈ S1, ((F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c).card) + g1 :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
          _ ≤ (∑ _z ∈ S1, 1) + g1 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun z hz => Finset.card_image_le.trans (hF_uniq z hz)) _
          _ = S1.card + g1 := by simp
      have hC12_le : C12.card ≤ S2.card + g2 := by
        have hC12_sub : C12 ⊆ (S2.biUnion (fun z => (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c)) ∪
            (LU3.filter (fun e => y2 ∈ e)).image c := by
          intro γ hγ
          have hγA2 : γ ∈ A2 := (Finset.mem_sdiff.mp hγ).1
          obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hγA2
          obtain ⟨heS, hy2e⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heS with he3 | heF
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he3, hy2e⟩, hce⟩)
          · have heLU2 : e ∈ LU2 := hFsub heF
            have heU2 : (e ∩ U).card = 2 := (Finset.mem_filter.mp heLU2).2
            have hy2_eU : y2 ∈ e ∩ U := Finset.mem_inter.mpr ⟨hy2e, hy2U⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hy2_eU]; omega : 0 < ((e ∩ U).erase y2).card)
            have hzy2 : z ≠ y2 := (Finset.mem_erase.mp hz).1
            obtain ⟨hze, hzU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
            have hzna : z ∉ a := fun hza => by
              have hea : e ≠ a := fun h => ha_nF (h ▸ heF)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU2).1).2
              have hsub2 : ({z, y2} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hze, hza⟩
                · exact Finset.mem_inter.mpr ⟨hy2e, hy2a⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hzy2).symm ▸ Finset.card_le_card hsub2
              have := hlin e heL a haL hea; omega
            have hzS2 : z ∈ S2 := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzU, hzna⟩, ⟨e, heF, hy2e, hze, hce ▸ hγ⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨z, hzS2, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hy2e, hze⟩, hce⟩⟩)
        have hF_uniq : ∀ z ∈ S2, (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).card ≤ 1 := by
          intro z hz
          have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hzy2 : z ≠ y2 := fun h => hzna (h ▸ hy2a)
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₂).1)).1).2
          have hsub2 : ({z, y2} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy2).symm ▸ Finset.card_le_card hsub2
          have := hlin e₁ he1L e₂ he2L hne; omega
        calc C12.card
            ≤ (S2.biUnion (fun z => (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c)).card +
                ((LU3.filter (fun e => y2 ∈ e)).image c).card :=
              (Finset.card_le_card hC12_sub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ z ∈ S2, ((F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c).card) + g2 :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
          _ ≤ (∑ _z ∈ S2, 1) + g2 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun z hz => Finset.card_image_le.trans (hF_uniq z hz)) _
          _ = S2.card + g2 := by simp
      -- Helper 1: 1-step recoloring failure for w ∈ S1
      have hrecolor_S1 : ∀ w ∈ S1, ∃ Bw : Finset (Fin q), Bw.card ≤ D ∧
          Finset.univ \ A1 ⊆ Used w ∪ Bw := by
        intro w hw
        have hwU : w ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
        have hwna : w ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
        obtain ⟨f1, hf1F, hy1f1, hwf1, hcf1⟩ := (Finset.mem_filter.mp hw).2
        have hf1LU : f1 ∈ LU := hLU_eq ▸ Finset.mem_union_right _ (hFsub hf1F)
        have hf1L : f1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf1F)).1).2
        have hf1b : f1 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf1F)).1).1
        have hwy1 : w ≠ y1 := fun h => hwna (h ▸ hy1a)
        have hf1U_eq : f1 ∩ U = {y1, w} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hy1f1, hy1U⟩
            · exact Finset.mem_inter.mpr ⟨hwf1, hwU⟩
          · rw [(Finset.mem_filter.mp (hFsub hf1F)).2, Finset.card_pair hwy1.symm]
        have hcf1_free : ∀ e ∈ S.erase f1, (a ∩ e).Nonempty → c e ≠ c f1 := by
          intro e he hmeet hce
          obtain ⟨hef1, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet
          obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
          by_cases hvb : v ∈ b
          · exact (Finset.mem_sdiff.mp hcf1).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩))
          · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with hvy1 | hvy2
            · exact hc e heS f1 (Finset.mem_union_right _ hf1F) hef1
                ⟨y1, Finset.mem_inter.mpr ⟨hvy1 ▸ hve, hy1f1⟩⟩ hce
            · exact (Finset.mem_sdiff.mp hcf1).2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy2 ▸ hve⟩, hce⟩))
        let B1 : Finset (Fin q) := ((S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty)).image c
        refine ⟨B1, ?_, ?_⟩
        · by_cases hne1 : (f1 ∩ b).Nonempty
          · obtain ⟨x', hx'⟩ := hne1
            have hsub1 : (S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty) ⊆
                (S.erase f1).filter (fun e => x' ∈ e) := by
              intro e he
              obtain ⟨he', ⟨x'', hx''⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx''b, hx''e⟩ := Finset.mem_inter.mp hx''
              have hxx : x'' = x' := Finset.card_le_one.mp (hlin f1 hf1L b hb hf1b) x'' hx''b x' hx'
              exact Finset.mem_filter.mpr ⟨he', hxx ▸ hx''e⟩
            exact Finset.card_image_le.trans ((Finset.card_le_card hsub1).trans
              (hdeg_x_erase (S.erase f1) ((Finset.erase_subset _ _).trans hS_LU) f1 hf1LU x' hx'
                (Finset.notMem_erase f1 S)))
          · have hemp1 : (S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ ⟨x', hx'⟩; exact hne1 ⟨x', (Finset.mem_inter.mp hx').1⟩
            change (Finset.image c ((S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty))).card ≤ _
            rw [hemp1]; simp
        · intro δ hδ
          have hδ_nA1 : δ ∉ A1 := (Finset.mem_sdiff.mp hδ).2
          have hδ_ne : δ ≠ c f1 := fun h => hδ_nA1 (h ▸ (Finset.mem_sdiff.mp hcf1).1)
          by_contra hnot
          apply hrec
          refine ⟨f1, hf1F, δ, ?_, hcf1_free, hδ_ne⟩
          intro e he hmeet hce
          obtain ⟨_, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet
          obtain ⟨hvf1, hve⟩ := Finset.mem_inter.mp hv
          apply hnot
          by_cases hvb : v ∈ b
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
              ⟨he, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvf1, hvb⟩, hve⟩⟩⟩, hce⟩)
          · have hvU : v ∈ f1 ∩ U := Finset.mem_inter.mpr ⟨hvf1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [hf1U_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with rfl | rfl
            · exact (hδ_nA1 (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)).elim
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
      -- Helper 2: 1-step recoloring failure for w ∈ S2
      have hrecolor_S2 : ∀ w ∈ S2, ∃ Bw : Finset (Fin q), Bw.card ≤ D ∧
          Finset.univ \ A2 ⊆ Used w ∪ Bw := by
        intro w hw
        have hwU : w ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
        have hwna : w ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
        obtain ⟨f2, hf2F, hy2f2, hwf2, hcf2⟩ := (Finset.mem_filter.mp hw).2
        have hf2LU : f2 ∈ LU := hLU_eq ▸ Finset.mem_union_right _ (hFsub hf2F)
        have hf2L : f2 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf2F)).1).2
        have hf2b : f2 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf2F)).1).1
        have hwy2 : w ≠ y2 := fun h => hwna (h ▸ hy2a)
        have hf2U_eq : f2 ∩ U = {y2, w} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hy2f2, hy2U⟩
            · exact Finset.mem_inter.mpr ⟨hwf2, hwU⟩
          · rw [(Finset.mem_filter.mp (hFsub hf2F)).2, Finset.card_pair hwy2.symm]
        have hcf2_free : ∀ e ∈ S.erase f2, (a ∩ e).Nonempty → c e ≠ c f2 := by
          intro e he hmeet hce
          obtain ⟨hef2, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet
          obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
          by_cases hvb : v ∈ b
          · exact (Finset.mem_sdiff.mp hcf2).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩))
          · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with hvy1 | hvy2
            · exact (Finset.mem_sdiff.mp hcf2).2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy1 ▸ hve⟩, hce⟩))
            · exact hc e heS f2 (Finset.mem_union_right _ hf2F) hef2
                ⟨y2, Finset.mem_inter.mpr ⟨hvy2 ▸ hve, hy2f2⟩⟩ hce
        let B2 : Finset (Fin q) := ((S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty)).image c
        refine ⟨B2, ?_, ?_⟩
        · by_cases hne2 : (f2 ∩ b).Nonempty
          · obtain ⟨x'', hx''⟩ := hne2
            have hsub2 : (S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty) ⊆
                (S.erase f2).filter (fun e => x'' ∈ e) := by
              intro e he
              obtain ⟨he', ⟨x0, hx0⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx0b, hx0e⟩ := Finset.mem_inter.mp hx0
              have hxx : x0 = x'' := Finset.card_le_one.mp (hlin f2 hf2L b hb hf2b) x0 hx0b x'' hx''
              exact Finset.mem_filter.mpr ⟨he', hxx ▸ hx0e⟩
            exact Finset.card_image_le.trans ((Finset.card_le_card hsub2).trans
              (hdeg_x_erase (S.erase f2) ((Finset.erase_subset _ _).trans hS_LU) f2 hf2LU x'' hx''
                (Finset.notMem_erase f2 S)))
          · have hemp2 : (S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ ⟨x'', hx''⟩; exact hne2 ⟨x'', (Finset.mem_inter.mp hx'').1⟩
            change (Finset.image c ((S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty))).card ≤ _
            rw [hemp2]; simp
        · intro δ hδ
          have hδ_nA2 : δ ∉ A2 := (Finset.mem_sdiff.mp hδ).2
          have hδ_ne : δ ≠ c f2 := fun h => hδ_nA2 (h ▸ (Finset.mem_sdiff.mp hcf2).1)
          by_contra hnot
          apply hrec
          refine ⟨f2, hf2F, δ, ?_, hcf2_free, hδ_ne⟩
          intro e he hmeet hce
          obtain ⟨_, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet
          obtain ⟨hvf2, hve⟩ := Finset.mem_inter.mp hv
          apply hnot
          by_cases hvb : v ∈ b
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
              ⟨he, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvf2, hvb⟩, hve⟩⟩⟩, hce⟩)
          · have hvU : v ∈ f2 ∩ U := Finset.mem_inter.mpr ⟨hvf2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [hf2U_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with rfl | rfl
            · exact (hδ_nA2 (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)).elim
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
      -- Helper 3: 1-step recoloring failure for f3 ∈ M3
      have hrecolor_M3 : ∀ f3 ∈ M3, ∀ w1 w2 : Fin n, f3 ∩ U = {w1, w2} →
          Finset.univ \ A3 ⊆ Used w1 ∪ Used w2 := by
        intro f3 hf3 w1 w2 hf3U_eq δ hδ
        have hf3' := Finset.mem_filter.mp hf3
        have hf3F : f3 ∈ F := hf3'.1
        obtain ⟨x_a, hx_a⟩ := hf3'.2.1
        have hx_aab : x_a ∈ a ∩ b := (Finset.mem_inter.mp hx_a).1
        have hx_af3 : x_a ∈ f3 := (Finset.mem_inter.mp hx_a).2
        have hx_ab : x_a ∈ b := (Finset.mem_inter.mp hx_aab).2
        have hcf3 : c f3 ∈ C3 := hf3'.2.2
        have hf3L : f3 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf3F)).1).2
        have hf3b : f3 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf3F)).1).1
        have hδ_nA3 : δ ∉ A3 := (Finset.mem_sdiff.mp hδ).2
        have hδ_ne : δ ≠ c f3 := fun h => hδ_nA3 (h ▸ (Finset.mem_sdiff.mp hcf3).1)
        have hcf3_free : ∀ e ∈ S.erase f3, (a ∩ e).Nonempty → c e ≠ c f3 := by
          intro e he hmeet hce
          obtain ⟨hef3, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet
          obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
          by_cases hvb : v ∈ b
          · have hvx : v = x_a := Finset.card_le_one.mp (hlin a haL b hb hab) v
              (Finset.mem_inter.mpr ⟨hva, hvb⟩) x_a hx_aab
            exact hc e heS f3 (Finset.mem_union_right _ hf3F) hef3
              ⟨x_a, Finset.mem_inter.mpr ⟨hvx ▸ hve, hx_af3⟩⟩ hce
          · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with hvy1 | hvy2
            · exact (Finset.mem_sdiff.mp hcf3).2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy1 ▸ hve⟩, hce⟩))
            · exact (Finset.mem_sdiff.mp hcf3).2 (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy2 ▸ hve⟩, hce⟩))
        by_contra hnot
        apply hrec
        refine ⟨f3, hf3F, δ, ?_, hcf3_free, hδ_ne⟩
        intro e he hmeet hce
        obtain ⟨_, heS⟩ := Finset.mem_erase.mp he
        obtain ⟨v, hv⟩ := hmeet
        obtain ⟨hvf3, hve⟩ := Finset.mem_inter.mp hv
        by_cases hvb : v ∈ b
        · have hvx : v = x_a := Finset.card_le_one.mp (hlin f3 hf3L b hb hf3b) v
            (Finset.mem_inter.mpr ⟨hvf3, hvb⟩) x_a (Finset.mem_inter.mpr ⟨hx_af3, hx_ab⟩)
          exact hδ_nA3 (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
            ⟨heS, ⟨x_a, Finset.mem_inter.mpr ⟨hx_aab, hvx ▸ hve⟩⟩⟩, hce⟩)
        · have hvU : v ∈ f3 ∩ U := Finset.mem_inter.mpr ⟨hvf3, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
          rw [hf3U_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
          apply hnot
          rcases hvU with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
      -- Case 0: Disjoint S1 S2
      by_cases hdisjS : Disjoint S1 S2
      · have hS12 : S1.card + S2.card ≤ U.card - 2 := by
          rw [← Finset.card_union_of_disjoint hdisjS, ← hUdiff]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hv : 2 * q ≤ A1.card + A2.card + 2 * A3.card + C11.card + C12.card :=
          venn_three_cover A1 A2 A3 hcov
        have hq0 : 3 * U.card - 6 + 2 * D < 2 * q := hq_c0
        omega
      -- Otherwise T = S1 ∩ S2 is nonempty
      have hT_ne : T.Nonempty := Finset.not_disjoint_iff.mp hdisjS |> fun ⟨z, h1, h2⟩ =>
        ⟨z, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
      -- Case 1: ∃ f3 ∈ M3 with f3 ∩ U = {w1, w2}, w1 ∈ T, w2 ∈ S1
      by_cases hcase1 : ∃ f3 ∈ M3, ∃ w1 w2 : Fin n, f3 ∩ U = {w1, w2} ∧ w1 ∈ T ∧ w2 ∈ S1
      · obtain ⟨f3, hf3, w1, w2, hf3U, hw1T, hw2S1⟩ := hcase1
        have hw1S1 : w1 ∈ S1 := (Finset.mem_inter.mp hw1T).1
        have hw1S2 : w1 ∈ S2 := (Finset.mem_inter.mp hw1T).2
        have hw1U : w1 ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1S1).1).1
        have hw2U : w2 ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2S1).1).1
        obtain ⟨B11, hB11_card, hB11_sub⟩ := hrecolor_S1 w1 hw1S1
        obtain ⟨B12, hB12_card, hB12_sub⟩ := hrecolor_S2 w1 hw1S2
        obtain ⟨B21, hB21_card, hB21_sub⟩ := hrecolor_S1 w2 hw2S1
        have hf3_cov : Finset.univ \ A3 ⊆ Used w1 ∪ Used w2 := hrecolor_M3 f3 hf3 w1 w2 hf3U
        have hU1_le : (Used w1).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU w1 hw1U)
        have hU2_le : (Used w2).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU w2 hw2U)
        have hd11 : ((Finset.univ \ A1) \ Used w1).card ≤ B11.card := Finset.card_le_card fun δ hδ => by
          have h1 := Finset.mem_sdiff.mp hδ
          exact (Finset.mem_union.mp (hB11_sub h1.1)).resolve_left h1.2
        have hd12 : ((Finset.univ \ A2) \ Used w1).card ≤ B12.card := Finset.card_le_card fun δ hδ => by
          have h1 := Finset.mem_sdiff.mp hδ
          exact (Finset.mem_union.mp (hB12_sub h1.1)).resolve_left h1.2
        have hd21 : ((Finset.univ \ A1) \ Used w2).card ≤ B21.card := Finset.card_le_card fun δ hδ => by
          have h1 := Finset.mem_sdiff.mp hδ
          exact (Finset.mem_union.mp (hB21_sub h1.1)).resolve_left h1.2
        have hv := venn_case_TS1 A1 A2 A3 (Used w1) (Used w2) hcov hf3_cov
        have hq12 : 6 * U.card - 9 + 5 * D < 4 * q := hq_c12
        omega
      -- Case 2: ∃ f3 ∈ M3 with f3 ∩ U = {w1, w2}, w1 ∈ T, w2 ∈ S2
      by_cases hcase2 : ∃ f3 ∈ M3, ∃ w1 w2 : Fin n, f3 ∩ U = {w1, w2} ∧ w1 ∈ T ∧ w2 ∈ S2
      · obtain ⟨f3, hf3, w1, w2, hf3U, hw1T, hw2S2⟩ := hcase2
        have hw1S1 : w1 ∈ S1 := (Finset.mem_inter.mp hw1T).1
        have hw1S2 : w1 ∈ S2 := (Finset.mem_inter.mp hw1T).2
        have hw1U : w1 ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1S1).1).1
        have hw2U : w2 ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2S2).1).1
        obtain ⟨B11, hB11_card, hB11_sub⟩ := hrecolor_S1 w1 hw1S1
        obtain ⟨B12, hB12_card, hB12_sub⟩ := hrecolor_S2 w1 hw1S2
        obtain ⟨B22, hB22_card, hB22_sub⟩ := hrecolor_S2 w2 hw2S2
        have hf3_cov : Finset.univ \ A3 ⊆ Used w1 ∪ Used w2 := hrecolor_M3 f3 hf3 w1 w2 hf3U
        have hU1_le : (Used w1).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU w1 hw1U)
        have hU2_le : (Used w2).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU w2 hw2U)
        have hd12 : ((Finset.univ \ A2) \ Used w1).card ≤ B12.card := Finset.card_le_card fun δ hδ => by
          have h1 := Finset.mem_sdiff.mp hδ
          exact (Finset.mem_union.mp (hB12_sub h1.1)).resolve_left h1.2
        have hd11 : ((Finset.univ \ A1) \ Used w1).card ≤ B11.card := Finset.card_le_card fun δ hδ => by
          have h1 := Finset.mem_sdiff.mp hδ
          exact (Finset.mem_union.mp (hB11_sub h1.1)).resolve_left h1.2
        have hd22 : ((Finset.univ \ A2) \ Used w2).card ≤ B22.card := Finset.card_le_card fun δ hδ => by
          have h1 := Finset.mem_sdiff.mp hδ
          exact (Finset.mem_union.mp (hB22_sub h1.1)).resolve_left h1.2
        have hcov_swap : A2 ∪ A1 ∪ A3 = Finset.univ := by rw [Finset.union_comm A2 A1]; exact hcov
        have hv := venn_case_TS1 A2 A1 A3 (Used w1) (Used w2) hcov_swap hf3_cov
        have hq12 : 6 * U.card - 9 + 5 * D < 4 * q := hq_c12
        omega
      -- Case 3: T ≠ ∅ and NO f3 ∈ M3 links T to S1 ∪ S2
      have hv_Z : 2 * q ≤ ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card + A1.card + A2.card + C3.card :=
        venn_missing_union_C3 A1 A2 A3 hcov
      have hv_V : 2 * q ≤ A1.card + A2.card + A3.card + C11.card + C12.card + C3.card :=
        venn_three_cover_C3 A1 A2 A3 hcov
      have hunion_z : ∀ z ∈ T, ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card ≤ (Used z).card + 2 * D := by
        intro z hzT
        obtain ⟨Bz1, hBz1_card, hBz1_sub⟩ := hrecolor_S1 z (Finset.mem_inter.mp hzT).1
        obtain ⟨Bz2, hBz2_card, hBz2_sub⟩ := hrecolor_S2 z (Finset.mem_inter.mp hzT).2
        have hunion_sub : (Finset.univ \ A1) ∪ (Finset.univ \ A2) ⊆ Used z ∪ Bz1 ∪ Bz2 := by
          intro δ hδ
          rcases Finset.mem_union.mp hδ with h | h
          · rcases Finset.mem_union.mp (hBz1_sub h) with hz' | hb'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb')
          · rcases Finset.mem_union.mp (hBz2_sub h) with hz' | hb'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
            · exact Finset.mem_union_right _ hb'
        have hle : ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card ≤
            (Used z).card + Bz1.card + Bz2.card :=
          (Finset.card_le_card hunion_sub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        omega
      -- Shared Case 3 packing machinery on M3
      let R0 : Finset (Fin n) := (U \ a) \ (S1 ∪ S2)
      let M3_T := M3.filter (fun f => (f ∩ T).Nonempty)
      let M3_out := M3.filter (fun f => ¬ (f ∩ T).Nonempty)
      have hM3_part : M3_T.card + M3_out.card = M3.card :=
        Finset.card_filter_add_card_filter_not (s := M3) (fun f => (f ∩ T).Nonempty)
      have hM3_sub_Xall : M3 ⊆ Xall := fun f hf => Finset.mem_union_left _ (hM3_sub_Fxa hf)
      have hM3_pw : (M3 : Set (Finset (Fin n))).PairwiseDisjoint (fun f => f ∩ U) :=
        fun f₁ h₁ f₂ h₂ hne => hXall_pw (hM3_sub_Xall h₁) (hM3_sub_Xall h₂) hne
      have hM3T_R0 : ∀ f ∈ M3_T, 1 ≤ ((f ∩ U) ∩ R0).card ∧ 1 ≤ ((f ∩ U) \ T).card := by
        intro f hf
        have hfM3 : f ∈ M3 := (Finset.mem_filter.mp hf).1
        have hfF : f ∈ F := (Finset.mem_filter.mp hfM3).1
        have hfU2 : (f ∩ U).card = 2 := (Finset.mem_filter.mp (hFsub hfF)).2
        obtain ⟨w1, w2, hw12, hfU_eq⟩ := Finset.card_eq_two.mp hfU2
        have hw1_fU : w1 ∈ f ∩ U := hfU_eq ▸ Finset.mem_insert_self w1 {w2}
        have hw2_fU : w2 ∈ f ∩ U := hfU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
        have hw1_Ua : w1 ∈ U \ a := hXall_sub_Ua f (hM3_sub_Xall hfM3) hw1_fU
        have hw2_Ua : w2 ∈ U \ a := hXall_sub_Ua f (hM3_sub_Xall hfM3) hw2_fU
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hf).2
        have hwT : w ∈ T := (Finset.mem_inter.mp hw).2
        have hwU : w ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hwT).1).1).1
        have hwfU : w ∈ f ∩ U := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwU⟩
        rw [hfU_eq, Finset.mem_insert, Finset.mem_singleton] at hwfU
        rcases hwfU with rfl | rfl
        · have hw2_nS : w2 ∉ S1 ∪ S2 := fun hmem => by
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact hcase1 ⟨f, hfM3, w, w2, hfU_eq, hwT, h1⟩
            · exact hcase2 ⟨f, hfM3, w, w2, hfU_eq, hwT, h2⟩
          have hw2_R0 : w2 ∈ R0 := Finset.mem_sdiff.mpr ⟨hw2_Ua, hw2_nS⟩
          have hw2_nT : w2 ∉ T := fun h => hw2_nS (Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
          exact ⟨Finset.card_pos.mpr ⟨w2, Finset.mem_inter.mpr ⟨hw2_fU, hw2_R0⟩⟩,
            Finset.card_pos.mpr ⟨w2, Finset.mem_sdiff.mpr ⟨hw2_fU, hw2_nT⟩⟩⟩
        · have hfU_swap : f ∩ U = {w, w1} := by rw [hfU_eq, Finset.pair_comm]
          have hw1_nS : w1 ∉ S1 ∪ S2 := fun hmem => by
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact hcase1 ⟨f, hfM3, w, w1, hfU_swap, hwT, h1⟩
            · exact hcase2 ⟨f, hfM3, w, w1, hfU_swap, hwT, h2⟩
          have hw1_R0 : w1 ∈ R0 := Finset.mem_sdiff.mpr ⟨hw1_Ua, hw1_nS⟩
          have hw1_nT : w1 ∉ T := fun h => hw1_nS (Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
          exact ⟨Finset.card_pos.mpr ⟨w1, Finset.mem_inter.mpr ⟨hw1_fU, hw1_R0⟩⟩,
            Finset.card_pos.mpr ⟨w1, Finset.mem_sdiff.mpr ⟨hw1_fU, hw1_nT⟩⟩⟩
      have hM3_out_card : ∀ f ∈ M3_out, ((f ∩ U) \ T).card = 2 := by
        intro f hf
        have hfM3 : f ∈ M3 := (Finset.mem_filter.mp hf).1
        have hnoT : ¬ (f ∩ T).Nonempty := (Finset.mem_filter.mp hf).2
        have hdisjT : Disjoint (f ∩ U) T := Finset.disjoint_left.mpr fun w hw1 hw2 =>
          hnoT ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, hw2⟩⟩
        rw [Finset.sdiff_eq_self_of_disjoint hdisjT]
        exact (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp hfM3).1)).2
      have hmT_le_R0 : M3_T.card ≤ R0.card := by
        have hpw1 : (M3_T : Set (Finset (Fin n))).PairwiseDisjoint (fun f => (f ∩ U) ∩ R0) :=
          fun f₁ h₁ f₂ h₂ hne => Finset.disjoint_left.mpr fun w hw1 hw2 =>
            Finset.disjoint_left.mp (hM3_pw (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne)
              (Finset.mem_inter.mp hw1).1 (Finset.mem_inter.mp hw2).1
        calc M3_T.card = ∑ _f ∈ M3_T, 1 := by simp
          _ ≤ ∑ f ∈ M3_T, ((f ∩ U) ∩ R0).card := Finset.sum_le_sum fun f hf => (hM3T_R0 f hf).1
          _ = (M3_T.biUnion (fun f => (f ∩ U) ∩ R0)).card := (Finset.card_biUnion hpw1).symm
          _ ≤ R0.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
      have hS12_sub : S1 ∪ S2 ⊆ U \ a :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hT_sub : T ⊆ U \ a := Finset.inter_subset_left.trans (Finset.filter_subset _ _)
      have hR0_card : R0.card = (U.card - 2) - (S1 ∪ S2).card := by
        dsimp only [R0]; rw [Finset.card_sdiff_of_subset hS12_sub, hUdiff]
      have hUaT_card : ((U \ a) \ T).card = (U.card - 2) - T.card := by
        rw [Finset.card_sdiff_of_subset hT_sub, hUdiff]
      have hS_inc : (S1 ∪ S2).card + T.card = S1.card + S2.card := Finset.card_union_add_card_inter S1 S2
      have hS12_le_u2 : (S1 ∪ S2).card ≤ U.card - 2 := hUdiff ▸ Finset.card_le_card hS12_sub
      have hT_le_u2 : T.card ≤ U.card - 2 := hUdiff ▸ Finset.card_le_card hT_sub
      have hq3 : (9 * U.card - 18 + 4 * D < 5 * q ∧ 7 * U.card - 13 + 3 * D < 4 * q) ∨
          3 * U.card - 5 + 3 * D < 2 * q := hq_c3
      -- NEW SPLIT: does any e3 ∈ LU3_xa meet T?
      by_cases hLU3_T : ∃ e3 ∈ LU3_xa, (e3 ∩ T).Nonempty
      · -- Branch 3b: some e3 ∈ LU3_xa hits z ∈ T => deg_S(z) <= u - 2 => 5 * q <= 9 * u - 18 + 4 * D
        obtain ⟨e3, he3_xa, ⟨z, hz⟩⟩ := hLU3_T
        have hze3 : z ∈ e3 := (Finset.mem_inter.mp hz).1
        have hzT : z ∈ T := (Finset.mem_inter.mp hz).2
        have hzU : z ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hzT).1).1).1
        have he3LU3 : e3 ∈ LU3 := (Finset.mem_filter.mp he3_xa).1
        have he3S : e3 ∈ S := Finset.mem_union_left _ he3LU3
        have he3_ge3 : 3 ≤ (e3 ∩ U).card := (Finset.mem_filter.mp he3LU3).2
        have hUz_le : (Used z).card ≤ U.card - 2 :=
          Finset.card_image_le.trans (hdeg_z_of_ge3 S hS_LU z hzU e3 he3S hze3 he3_ge3)
        have hunion_le := hunion_z z hzT
        have hM3_out_le : M3_T.card + 2 * M3_out.card ≤ ((U \ a) \ T).card := by
          have hpw2 : (M3 : Set (Finset (Fin n))).PairwiseDisjoint (fun f => (f ∩ U) \ T) :=
            fun f₁ h₁ f₂ h₂ hne => Finset.disjoint_left.mpr fun w hw1 hw2 =>
              Finset.disjoint_left.mp (hM3_pw h₁ h₂ hne)
                (Finset.mem_sdiff.mp hw1).1 (Finset.mem_sdiff.mp hw2).1
          have hdisj_To : Disjoint M3_T M3_out := Finset.disjoint_left.mpr fun f h1 h2 =>
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hun_To : M3_T ∪ M3_out = M3 := by
            ext f; simp only [M3_T, M3_out, Finset.mem_union, Finset.mem_filter]; tauto
          calc M3_T.card + 2 * M3_out.card
              = ∑ _f ∈ M3_T, 1 + ∑ _f ∈ M3_out, 2 := by simp [mul_comm]
            _ ≤ ∑ f ∈ M3_T, ((f ∩ U) \ T).card + ∑ f ∈ M3_out, ((f ∩ U) \ T).card := by
                apply Nat.add_le_add
                · exact Finset.sum_le_sum fun f hf => (hM3T_R0 f hf).2
                · exact Finset.sum_le_sum fun f hf => by rw [hM3_out_card f hf]
            _ = ∑ f ∈ M3, ((f ∩ U) \ T).card := by rw [← hun_To, Finset.sum_union hdisj_To]
            _ = (M3.biUnion (fun f => (f ∩ U) \ T)).card := (Finset.card_biUnion hpw2).symm
            _ ≤ ((U \ a) \ T).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun f hf =>
                Finset.sdiff_subset_sdiff (hXall_sub_Ua f (hM3_sub_Xall hf)) (Finset.Subset.refl T))
        have hS_M3 : S1.card + S2.card + 2 * M3.card ≤ 2 * (U.card - 2) := by omega
        rcases hq3 with ⟨hq5, _⟩ | hq2 <;> omega
      · -- Branch 3a: NO e3 ∈ LU3_xa meets T => |S1| + |S2| + 2*|M3| + 3*|LU3_xa| <= 2*(u - 2)
        -- => 4 * q <= 7 * u - 13 + 3 * D (and 2 * q <= 3 * u - 5 + 3 * D)
        obtain ⟨z, hzT⟩ := hT_ne
        have hzU : z ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hzT).1).1).1
        have hUz_le : (Used z).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU z hzU)
        have hunion_le := hunion_z z hzT
        have hM3_LU3_le : M3_T.card + 2 * M3_out.card + 3 * LU3_xa.card ≤ ((U \ a) \ T).card := by
          have hdisj_ML : Disjoint M3 LU3_xa := Finset.disjoint_left.mpr fun e h1 h2 =>
            Finset.disjoint_left.mp hdisj_FL (hM3_sub_Fxa h1) h2
          have hdisj_To : Disjoint M3_T M3_out := Finset.disjoint_left.mpr fun f h1 h2 =>
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hun_To : M3_T ∪ M3_out = M3 := by
            ext f; simp only [M3_T, M3_out, Finset.mem_union, Finset.mem_filter]; tauto
          have hML_sub_Xall : M3 ∪ LU3_xa ⊆ Xall :=
            Finset.union_subset hM3_sub_Xall Finset.subset_union_right
          have hpw2 : ((M3 ∪ LU3_xa : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
              (fun e => (e ∩ U) \ T) :=
            fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr fun w hw1 hw2 =>
              Finset.disjoint_left.mp (hXall_pw (hML_sub_Xall h₁) (hML_sub_Xall h₂) hne)
                (Finset.mem_sdiff.mp hw1).1 (Finset.mem_sdiff.mp hw2).1
          have hLU3_card : ∀ e ∈ LU3_xa, 3 ≤ ((e ∩ U) \ T).card := by
            intro e he
            have hnoT : ¬ (e ∩ T).Nonempty := fun h => hLU3_T ⟨e, he, h⟩
            have hdisjT : Disjoint (e ∩ U) T := Finset.disjoint_left.mpr fun w hw1 hw2 =>
              hnoT ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, hw2⟩⟩
            rw [Finset.sdiff_eq_self_of_disjoint hdisjT]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          calc M3_T.card + 2 * M3_out.card + 3 * LU3_xa.card
              = (∑ _f ∈ M3_T, 1 + ∑ _f ∈ M3_out, 2) + ∑ _e ∈ LU3_xa, 3 := by simp [mul_comm]
            _ ≤ (∑ f ∈ M3_T, ((f ∩ U) \ T).card + ∑ f ∈ M3_out, ((f ∩ U) \ T).card) +
                ∑ e ∈ LU3_xa, ((e ∩ U) \ T).card := by
                apply Nat.add_le_add
                · apply Nat.add_le_add
                  · exact Finset.sum_le_sum fun f hf => (hM3T_R0 f hf).2
                  · exact Finset.sum_le_sum fun f hf => by rw [hM3_out_card f hf]
                · exact Finset.sum_le_sum hLU3_card
            _ = ∑ e ∈ M3 ∪ LU3_xa, ((e ∩ U) \ T).card := by
                rw [← hun_To, ← Finset.sum_union hdisj_To, hun_To, Finset.sum_union hdisj_ML]
            _ = ((M3 ∪ LU3_xa).biUnion (fun e => (e ∩ U) \ T)).card := (Finset.card_biUnion hpw2).symm
            _ ≤ ((U \ a) \ T).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun e he =>
                Finset.sdiff_subset_sdiff (hXall_sub_Ua e (hML_sub_Xall he)) (Finset.Subset.refl T))
        have hS_M3_LU3 : S1.card + S2.card + 2 * M3.card + 3 * LU3_xa.card ≤ 2 * (U.card - 2) := by omega
        rcases hq3 with ⟨_, hq4⟩ | hq2 <;> omega
  obtain ⟨c, hc⟩ := hex_F LU2 (Finset.Subset.refl _)
  refine ⟨fun A => c A.1, fun A B hne hmeet => ?_⟩
  exact hc A.1 (hLU_eq ▸ A.2) B.1 (hLU_eq ▸ B.2) (fun h => hne (Subtype.ext h)) hmeet

/-- Upgraded unconditional `(11/5) u` chromatic bound on `LU` (`u >= 7`):
`q = (9 * u - 18 + 4 * ((u - 2) / 2)) / 5 + 1`.
Gives `q = 11` at `u = 7` (arbitrary `D_b`), and saves `-1` color at all `u = 0, 1, 3 (mod 5)`. -/
theorem color_LU_eleven_fifths_plus {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu7 : 7 ≤ (Finset.univ \ b).card) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let q := (9 * U.card - 18 + 4 * ((U.card - 2) / 2)) / 5 + 1
    ∃ c : LU → Fin q, ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU q
  have hdb : ∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ (U.card - 2) / 2 + 1 := by
    intro x hxb
    have hcard_le : (LU.filter (fun e => x ∈ e)).card ≤ U.card / 2 := by
      refine card_le_div_of_pairwiseDisjoint_subset (f := fun e => e ∩ U) (k := 2) (by omega)
        (fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
        (fun _ _ => Finset.inter_subset_right) ?_
      intro e₁ h₁ e₂ h₂ hne
      have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
      have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwx : w ≠ x := fun h =>
          Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
        have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ he1L e₂ he2L hne; omega
    omega
  refine color_LU_sharp_plus L b hb hlin hdb (by omega) ?_ ?_ ?_ ?_
  · have hmin1 : min ((U.card - 2) / 2) ((U.card - 3) / 3) ≤ (U.card - 3) / 3 := min_le_right _ _
    dsimp only [q, U] at hmin1 ⊢; omega
  · have hmin2 : min ((U.card - 2) / 2) ((U.card - 2) / 2) = (U.card - 2) / 2 := min_self _
    dsimp only [q, U] at hmin2 ⊢; rw [hmin2]; omega
  · have hmin2 : min ((U.card - 2) / 2) ((U.card - 2) / 2) = (U.card - 2) / 2 := min_self _
    dsimp only [q, U] at hmin2 ⊢; rw [hmin2]
    by_cases h10 : 10 ≤ (Finset.univ \ b).card
    · omega
    · have h789 : (Finset.univ \ b).card = 7 ∨ (Finset.univ \ b).card = 8 ∨ (Finset.univ \ b).card = 9 := by omega
      rcases h789 with h | h | h <;> rw [h] <;> decide
  · left
    have hmin2 : min ((U.card - 2) / 2) ((U.card - 2) / 2) = (U.card - 2) / 2 := min_self _
    dsimp only [q, U] at hmin2 ⊢; rw [hmin2]; constructor <;> omega

/-- Upgraded `chi(LU) <= 2 * |U| - 1` whenever EITHER `2 <= |U| <= 17` (ARBITRARY `D_b`!)
OR `2 <= |U|` and `D_b <= (|U| + 5) / 3` (`db <= (|U| + 2) / 3`). -/
theorem color_LU_two_u_sub_one_plus {n db : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ db + 1)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
    (hreg : (Finset.univ \ b).card ≤ 17 ∨ db ≤ ((Finset.univ \ b).card + 2) / 3) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin (2 * U.card - 1), ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU
  refine color_LU_sharp_plus L b hb hlin hdb hu2 ?_ ?_ ?_ ?_
  · have h1 : min db ((U.card - 3) / 3) ≤ (U.card - 3) / 3 := min_le_right _ _
    dsimp only [U] at h1 ⊢; omega
  · have h2 : min db ((U.card - 2) / 2) ≤ (U.card - 2) / 2 := min_le_right _ _
    dsimp only [U] at h2 ⊢; omega
  · rcases hreg with h17 | hdb_le
    · have h2 : min db ((U.card - 2) / 2) ≤ (U.card - 2) / 2 := min_le_right _ _
      dsimp only [U] at h2 ⊢; omega
    · have h2 : min db ((U.card - 2) / 2) ≤ db := min_le_left _ _
      dsimp only [U] at h2 ⊢; omega
  · rcases hreg with h17 | hdb_le
    · left
      have h2 : min db ((U.card - 2) / 2) ≤ (U.card - 2) / 2 := min_le_right _ _
      dsimp only [U] at h2 ⊢; constructor <;> omega
    · right
      have h2 : min db ((U.card - 2) / 2) ≤ db := min_le_left _ _
      dsimp only [U] at h2 ⊢; omega

end E19ChangLawlerSharpPlus

namespace E19DeWerra

/- ## Section 1: De Werra's equitable bipartite edge-coloring theorem -/

lemma exists_exit_step {γ : Type*} (S : Finset γ) (k : ℕ) (p : ℕ → γ)
    (h0 : p 0 ∈ S) (hk : p k ∉ S) :
    ∃ i < k, p i ∈ S ∧ p (i + 1) ∉ S := by
  induction k with
  | zero => exact (hk h0).elim
  | succ m ih =>
    by_cases hm : p m ∈ S
    · exact ⟨m, Nat.lt_succ_self m, hm, hk⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih hm
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩

lemma card_endpoints_le_edge_add_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset (α × β)) (v₀ : α ⊕ β)
    (hv₀ : v₀ ∈ H.image (fun e => Sum.inl e.1) ∪ H.image (fun e => Sum.inr e.2))
    (hconn : ∀ v ∈ H.image (fun e => Sum.inl e.1) ∪ H.image (fun e => Sum.inr e.2),
      Relation.ReflTransGen
        (fun u w : α ⊕ β =>
          (∃ a b, u = Sum.inl a ∧ w = Sum.inr b ∧ (a, b) ∈ H) ∨
          (∃ a b, u = Sum.inr b ∧ w = Sum.inl a ∧ (a, b) ∈ H)) v₀ v) :
    (H.image (fun e => Sum.inl e.1) ∪ H.image (fun e => Sum.inr e.2)).card ≤ H.card + 1 := by
  let V : Finset (α ⊕ β) := H.image (fun e => Sum.inl e.1) ∪ H.image (fun e => Sum.inr e.2)
  let adj : α ⊕ β → α ⊕ β → Prop := fun u w =>
    (∃ a b, u = Sum.inl a ∧ w = Sum.inr b ∧ (a, b) ∈ H) ∨
    (∃ a b, u = Sum.inr b ∧ w = Sum.inl a ∧ (a, b) ∈ H)
  have hstep : ∀ m : ℕ, ∀ S ⊆ V, v₀ ∈ S → (V \ S).card ≤ m →
      (∃ F ⊆ H, S.card ≤ F.card + 1 ∧ ∀ e ∈ F, Sum.inl e.1 ∈ S ∧ Sum.inr e.2 ∈ S) →
      V.card ≤ H.card + 1 := by
    intro m
    induction m with
    | zero =>
      intro S hSV _ hdiff ⟨F, hFH, hSF, _⟩
      have hemp : V \ S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hdiff)
      have hVS : V ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hcard : V.card ≤ S.card := Finset.card_le_card hVS
      have hFHc : F.card ≤ H.card := Finset.card_le_card hFH
      omega
    | succ m ih =>
      intro S hSV hv₀S hdiff ⟨F, hFH, hSF, hFend⟩
      by_cases hne : (V \ S).Nonempty
      · obtain ⟨v, hv⟩ := hne
        have hvV : v ∈ V := (Finset.mem_sdiff.mp hv).1
        have hv_nS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        obtain ⟨k, p, hp0, hpk, hp⟩ := E19AsympBlock.exists_walk_of_reflTransGen (hconn v hvV)
        obtain ⟨i, hi, hpiS, hpi1_nS⟩ := exists_exit_step S k p (hp0.symm ▸ hv₀S) (hpk.symm ▸ hv_nS)
        have hadj := hp i hi
        have hex_ew : ∃ e ∈ H, ∃ w ∈ V, w ∉ S ∧
            (Sum.inl e.1 = p i ∧ Sum.inr e.2 = w ∨ Sum.inr e.2 = p i ∧ Sum.inl e.1 = w) := by
          rcases hadj with ⟨a, b, h1, h2, hab⟩ | ⟨a, b, h1, h2, hab⟩
          · refine ⟨(a, b), hab, Sum.inr b,
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩),
              h2 ▸ hpi1_nS, Or.inl ⟨h1.symm, rfl⟩⟩
          · refine ⟨(a, b), hab, Sum.inl a,
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩),
              h2 ▸ hpi1_nS, Or.inr ⟨h1.symm, rfl⟩⟩
        obtain ⟨e, heH, w, hwV, hw_nS, hcases⟩ := hex_ew
        have he_nF : e ∉ F := by
          intro heF
          have hend := hFend e heF
          rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hw_nS (h2 ▸ hend.2)
          · exact hw_nS (h2 ▸ hend.1)
        have hS'sub : insert w S ⊆ V := Finset.insert_subset hwV hSV
        have hF'sub : insert e F ⊆ H := Finset.insert_subset heH hFH
        have hdiff' : (V \ insert w S).card ≤ m := by
          have heq : V \ insert w S = (V \ S).erase w := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hwV, hw_nS⟩)]
          have hpos := Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwV, hw_nS⟩⟩
          omega
        refine ih (insert w S) hS'sub (Finset.mem_insert_of_mem hv₀S) hdiff' ⟨insert e F, hF'sub, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hw_nS, Finset.card_insert_of_notMem he_nF]
          omega
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he'F
          · rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨Finset.mem_insert_of_mem (h1.symm ▸ hpiS), h2.symm ▸ Finset.mem_insert_self w S⟩
            · exact ⟨h2.symm ▸ Finset.mem_insert_self w S, Finset.mem_insert_of_mem (h1.symm ▸ hpiS)⟩
          · exact ⟨Finset.mem_insert_of_mem (hFend e' he'F).1,
              Finset.mem_insert_of_mem (hFend e' he'F).2⟩
      · have hemp : V \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hVS : V ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hcard : V.card ≤ S.card := Finset.card_le_card hVS
        have hFHc : F.card ≤ H.card := Finset.card_le_card hFH
        omega
  exact hstep (V \ {v₀}).card {v₀} (Finset.singleton_subset_iff.mpr hv₀)
    (Finset.mem_singleton_self v₀) le_rfl
    ⟨∅, Finset.empty_subset _, by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩

set_option maxHeartbeats 800000 in
/-- De Werra's theorem: any bipartite edge set `E ⊆ α × β` of maximum degree `≤ D` admits a
proper `D`-edge-coloring whose color classes differ in size by at most 1. -/
theorem equitable_bipartite_edge_coloring {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β]
    (E : Finset (α × β)) (D : ℕ)
    (hL : ∀ a : α, (E.filter (fun e => e.1 = a)).card ≤ D)
    (hR : ∀ b : β, (E.filter (fun e => e.2 = b)).card ≤ D) :
    ∃ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂) ∧
      (∀ γ₁ γ₂ : Fin D,
        (Finset.univ.filter (fun e : E => c e = γ₁)).card ≤
          (Finset.univ.filter (fun e : E => c e = γ₂)).card + 1) := by
  let cls : (E → Fin D) → Fin D → Finset E := fun c γ => Finset.univ.filter (fun e : E => c e = γ)
  let pot : (E → Fin D) → ℕ := fun c => ∑ γ : Fin D, (cls c γ).card * (cls c γ).card
  have hmain : ∀ M : ℕ, ∀ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂) →
      pot c = M →
      ∃ c' : E → Fin D,
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c' e₁ ≠ c' e₂) ∧
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c' e₁ ≠ c' e₂) ∧
        (∀ γ₁ γ₂ : Fin D, (cls c' γ₁).card ≤ (cls c' γ₂).card + 1) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro c hcL hcR hpot
      by_cases heq : ∀ γ₁ γ₂ : Fin D, (cls c γ₁).card ≤ (cls c γ₂).card + 1
      · exact ⟨c, hcL, hcR, heq⟩
      · push Not at heq
        obtain ⟨γ₁, γ₂, hgap⟩ := heq
        have hγne : γ₁ ≠ γ₂ := by intro h; subst h; omega
        let C₁ : Finset (α × β) := (cls c γ₁).image Subtype.val
        let C₂ : Finset (α × β) := (cls c γ₂).image Subtype.val
        let H : Finset (α × β) := C₁ ∪ C₂
        have hC1_card : C₁.card = (cls c γ₁).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hC2_card : C₂.card = (cls c γ₂).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hC12_disj : Disjoint C₁ C₂ := by
          refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
          obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp h2
          have : e₁ = e₂ := Subtype.ext heq.symm
          subst this
          exact hγne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
        have hHE : H ⊆ E := by
          intro p hp
          rcases Finset.mem_union.mp hp with h | h
          · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h; exact e.2
          · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h; exact e.2
        have hmemC1 : ∀ e : E, e.1 ∈ C₁ ↔ c e = γ₁ := by
          intro e; simp only [C₁, cls, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e', he', heq⟩; have := Subtype.ext heq; subst this; exact he'
          · intro h; exact ⟨e, h, rfl⟩
        have hmemC2 : ∀ e : E, e.1 ∈ C₂ ↔ c e = γ₂ := by
          intro e; simp only [C₂, cls, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e', he', heq⟩; have := Subtype.ext heq; subst this; exact he'
          · intro h; exact ⟨e, h, rfl⟩
        -- Symmetric adjacency relation on α ⊕ β induced by H
        let adj : α ⊕ β → α ⊕ β → Prop := fun u w =>
          (∃ a b, u = Sum.inl a ∧ w = Sum.inr b ∧ (a, b) ∈ H) ∨
          (∃ a b, u = Sum.inr b ∧ w = Sum.inl a ∧ (a, b) ∈ H)
        have hadj_symm : ∀ u w, adj u w → adj w u := by
          intro u w h
          rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
          · exact Or.inr ⟨a, b, rfl, rfl, hab⟩
          · exact Or.inl ⟨a, b, rfl, rfl, hab⟩
        let R : α ⊕ β → α ⊕ β → Prop := Relation.ReflTransGen adj
        have hR_symm : ∀ u w, R u w → R w u := by
          intro u w h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih' =>
            exact Relation.ReflTransGen.head (hadj_symm _ _ hstep) ih'
        let comp : α × β → Finset (α × β) := fun e =>
          H.filter (fun e' => R (Sum.inl e.1) (Sum.inl e'.1))
        -- Find a component K with (K ∩ C₂).card < (K ∩ C₁).card
        have hex_comp : ∀ m : ℕ, ∀ S ⊆ H, S.card ≤ m →
            (∀ e ∈ S, ∀ e' ∈ H, R (Sum.inl e.1) (Sum.inl e'.1) → e' ∈ S) →
            (S ∩ C₂).card < (S ∩ C₁).card →
            ∃ e₀ ∈ H, (comp e₀ ∩ C₂).card < (comp e₀ ∩ C₁).card := by
          intro m
          induction m with
          | zero =>
            intro S _ hSc _ hlt
            have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSc)
            rw [hemp] at hlt; simp at hlt
          | succ m ihS =>
            intro S hSH hSc hclosed hlt
            have hS1_pos : 0 < (S ∩ C₁).card := by omega
            obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hS1_pos
            have he₀S : e₀ ∈ S := (Finset.mem_inter.mp he₀).1
            have he₀H : e₀ ∈ H := hSH he₀S
            by_cases hgood : (comp e₀ ∩ C₂).card < (comp e₀ ∩ C₁).card
            · exact ⟨e₀, he₀H, hgood⟩
            · have hKsubS : comp e₀ ⊆ S := fun e' he' =>
                hclosed e₀ he₀S e' (Finset.mem_filter.mp he').1 (Finset.mem_filter.mp he').2
              have he₀K : e₀ ∈ comp e₀ :=
                Finset.mem_filter.mpr ⟨he₀H, Relation.ReflTransGen.refl⟩
              let S' := S \ comp e₀
              have hS'card : S'.card ≤ m := by
                have := Finset.card_sdiff_add_card_eq_card hKsubS
                have hKpos : 0 < (comp e₀).card := Finset.card_pos.mpr ⟨e₀, he₀K⟩
                change S'.card + (comp e₀).card = S.card at this
                omega
              have hS'closed : ∀ e ∈ S', ∀ e' ∈ H, R (Sum.inl e.1) (Sum.inl e'.1) → e' ∈ S' := by
                intro e he e' he'H hRee'
                obtain ⟨heS, he_nK⟩ := Finset.mem_sdiff.mp he
                refine Finset.mem_sdiff.mpr ⟨hclosed e heS e' he'H hRee', fun he'K => he_nK ?_⟩
                exact Finset.mem_filter.mpr ⟨hSH heS,
                  (Finset.mem_filter.mp he'K).2.trans (hR_symm _ _ hRee')⟩
              have hsplit1 : (S' ∩ C₁).card + (comp e₀ ∩ C₁).card = (S ∩ C₁).card := by
                have hun : (S' ∩ C₁) ∪ (comp e₀ ∩ C₁) = S ∩ C₁ := by
                  ext p; simp only [S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                  constructor
                  · rintro (⟨⟨hpS, _⟩, hp1⟩ | ⟨hpK, hp1⟩)
                    · exact ⟨hpS, hp1⟩
                    · exact ⟨hKsubS hpK, hp1⟩
                  · rintro ⟨hpS, hp1⟩
                    by_cases hpK : p ∈ comp e₀
                    · exact Or.inr ⟨hpK, hp1⟩
                    · exact Or.inl ⟨⟨hpS, hpK⟩, hp1⟩
                have hd : Disjoint (S' ∩ C₁) (comp e₀ ∩ C₁) := Finset.disjoint_left.mpr fun p h1 h2 =>
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).1
                rw [← Finset.card_union_of_disjoint hd, hun]
              have hsplit2 : (S' ∩ C₂).card + (comp e₀ ∩ C₂).card = (S ∩ C₂).card := by
                have hun : (S' ∩ C₂) ∪ (comp e₀ ∩ C₂) = S ∩ C₂ := by
                  ext p; simp only [S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                  constructor
                  · rintro (⟨⟨hpS, _⟩, hp2⟩ | ⟨hpK, hp2⟩)
                    · exact ⟨hpS, hp2⟩
                    · exact ⟨hKsubS hpK, hp2⟩
                  · rintro ⟨hpS, hp2⟩
                    by_cases hpK : p ∈ comp e₀
                    · exact Or.inr ⟨hpK, hp2⟩
                    · exact Or.inl ⟨⟨hpS, hpK⟩, hp2⟩
                have hd : Disjoint (S' ∩ C₂) (comp e₀ ∩ C₂) := Finset.disjoint_left.mpr fun p h1 h2 =>
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).1
                rw [← Finset.card_union_of_disjoint hd, hun]
              exact ihS S' (Finset.sdiff_subset.trans hSH) hS'card hS'closed (by omega)
        have hH1 : H ∩ C₁ = C₁ := Finset.inter_eq_right.mpr Finset.subset_union_left
        have hH2 : H ∩ C₂ = C₂ := Finset.inter_eq_right.mpr Finset.subset_union_right
        obtain ⟨e₀, he₀H, hKlt⟩ := hex_comp H.card H (Finset.Subset.refl _) le_rfl
          (fun _ _ e' he'H _ => he'H) (by rw [hH1, hH2, hC1_card, hC2_card]; omega)
        let K := comp e₀
        let K₁ := K ∩ C₁
        let K₂ := K ∩ C₂
        have hKlt' : K₂.card < K₁.card := hKlt
        have hK1_pos : 0 < K₁.card := by omega
        obtain ⟨e₁, he₁K1⟩ := Finset.card_pos.mp hK1_pos
        have he₁K : e₁ ∈ K := (Finset.mem_inter.mp he₁K1).1
        -- Prove K₁.card ≤ K₂.card + 1 using connectivity of K and matching property of K₁
        let VK : Finset (α ⊕ β) := K.image (fun e => Sum.inl e.1) ∪ K.image (fun e => Sum.inr e.2)
        have hVK_le : VK.card ≤ K.card + 1 := by
          refine card_endpoints_le_edge_add_one K (Sum.inl e₁.1)
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e₁, he₁K, rfl⟩)) ?_
          intro v hv
          -- First reach v from Sum.inl e₁.1 in H, then note every edge along the walk lies in K
          have hRe1v : R (Sum.inl e₁.1) v := by
            have hRe01 : R (Sum.inl e₀.1) (Sum.inl e₁.1) := (Finset.mem_filter.mp he₁K).2
            rcases Finset.mem_union.mp hv with hvL | hvR
            · obtain ⟨e', he'K, rfl⟩ := Finset.mem_image.mp hvL
              exact (hR_symm _ _ hRe01).trans (Finset.mem_filter.mp he'K).2
            · obtain ⟨e', he'K, rfl⟩ := Finset.mem_image.mp hvR
              have hstep : adj (Sum.inl e'.1) (Sum.inr e'.2) :=
                Or.inl ⟨e'.1, e'.2, rfl, rfl, (Finset.mem_filter.mp he'K).1⟩
              exact ((hR_symm _ _ hRe01).trans (Finset.mem_filter.mp he'K).2).trans
                (Relation.ReflTransGen.single hstep)
          have hlift : ∀ u w, R (Sum.inl e₀.1) u → R u w →
              Relation.ReflTransGen
                (fun x y : α ⊕ β =>
                  (∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a, b) ∈ K) ∨
                  (∃ a b, x = Sum.inr b ∧ y = Sum.inl a ∧ (a, b) ∈ K)) u w := by
            intro u w hu hRuw
            induction hRuw with
            | refl => exact Relation.ReflTransGen.refl
            | @tail y z hRuy hyz ih' =>
              refine ih'.trans (Relation.ReflTransGen.single ?_)
              have hRe0y : R (Sum.inl e₀.1) y := hu.trans hRuy
              rcases hyz with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
              · exact Or.inl ⟨a, b, rfl, rfl, Finset.mem_filter.mpr ⟨hab, hRe0y⟩⟩
              · have hRe0a : R (Sum.inl e₀.1) (Sum.inl a) :=
                  hRe0y.trans (Relation.ReflTransGen.single (Or.inr ⟨a, b, rfl, rfl, hab⟩))
                exact Or.inr ⟨a, b, rfl, rfl, Finset.mem_filter.mpr ⟨hab, hRe0a⟩⟩
          exact hlift (Sum.inl e₁.1) v (Finset.mem_filter.mp he₁K).2 hRe1v
        have hK1_le_VK : 2 * K₁.card ≤ VK.card := by
          let L1 := K₁.image (fun e => Sum.inl e.1 : α × β → α ⊕ β)
          let R1 := K₁.image (fun e => Sum.inr e.2 : α × β → α ⊕ β)
          have hL1_card : L1.card = K₁.card := by
            refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
            have ha : p₁.1 = p₂.1 := Sum.inl.inj heq
            have hp1C : p₁ ∈ C₁ := (Finset.mem_inter.mp hp₁).2
            have hp2C : p₂ ∈ C₁ := (Finset.mem_inter.mp hp₂).2
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hp1C
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hp2C
            by_contra hne
            exact hcL x₁ x₂ (fun h => hne (congrArg Subtype.val h)) ha
              ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
          have hR1_card : R1.card = K₁.card := by
            refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
            have hb : p₁.2 = p₂.2 := Sum.inr.inj heq
            have hp1C : p₁ ∈ C₁ := (Finset.mem_inter.mp hp₁).2
            have hp2C : p₂ ∈ C₁ := (Finset.mem_inter.mp hp₂).2
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hp1C
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hp2C
            by_contra hne
            exact hcR x₁ x₂ (fun h => hne (congrArg Subtype.val h)) hb
              ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
          have hLR_disj : Disjoint L1 R1 := Finset.disjoint_left.mpr fun v h1 h2 => by
            obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨p₂, _, h2'⟩ := Finset.mem_image.mp h2
            exact Sum.inl_ne_inr h2'.symm
          have hLR_sub : L1 ∪ R1 ⊆ VK := Finset.union_subset
            (Finset.subset_union_left.trans' (Finset.image_subset_image Finset.inter_subset_left))
            (Finset.subset_union_right.trans' (Finset.image_subset_image Finset.inter_subset_left))
          have := Finset.card_le_card hLR_sub
          rw [Finset.card_union_of_disjoint hLR_disj, hL1_card, hR1_card] at this
          omega
        have hK_part : K.card = K₁.card + K₂.card := by
          have hun : K₁ ∪ K₂ = K := by
            ext p; simp only [K₁, K₂, Finset.mem_union, Finset.mem_inter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hK
              have hpH : p ∈ H := (Finset.mem_filter.mp hK).1
              rcases Finset.mem_union.mp hpH with h1 | h2
              · exact Or.inl ⟨hK, h1⟩
              · exact Or.inr ⟨hK, h2⟩
          have hd : Disjoint K₁ K₂ := Finset.disjoint_left.mpr fun p h1 h2 =>
            Finset.disjoint_left.mp hC12_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
          rw [← hun, Finset.card_union_of_disjoint hd]
        have hKdiff : K₁.card = K₂.card + 1 := by omega
        -- Swap γ₁ and γ₂ on K
        let c' : E → Fin D := fun e =>
          if e.1 ∈ K then (if c e = γ₁ then γ₂ else γ₁) else c e
        have hc'L : ∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c' e₁ ≠ c' e₂ := by
          intro e₁ e₂ hne ha heq
          by_cases h1 : e₁.1 ∈ K <;> by_cases h2 : e₂.1 ∈ K
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have h1H : e₁.1 ∈ H := (Finset.mem_filter.mp h1).1
            have h2H : e₂.1 ∈ H := (Finset.mem_filter.mp h2).1
            have hc1 : c e₁ = γ₁ ∨ c e₁ = γ₂ := by
              rcases Finset.mem_union.mp h1H with h | h
              · exact Or.inl ((hmemC1 e₁).mp h)
              · exact Or.inr ((hmemC2 e₁).mp h)
            have hc2 : c e₂ = γ₁ ∨ c e₂ = γ₂ := by
              rcases Finset.mem_union.mp h2H with h | h
              · exact Or.inl ((hmemC1 e₂).mp h)
              · exact Or.inr ((hmemC2 e₂).mp h)
            rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
            · exact hcL e₁ e₂ hne ha (h1'.trans h2'.symm)
            · exact hγne (by simpa [h1', h2', hγne.symm] using heq.symm)
            · exact hγne (by simpa [h1', h2', hγne.symm] using heq)
            · exact hcL e₁ e₂ hne ha (h1'.trans h2'.symm)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have hc2_in : c e₂ = γ₁ ∨ c e₂ = γ₂ := by
              split_ifs at heq
              · exact Or.inr heq.symm
              · exact Or.inl heq.symm
            have h2H : e₂.1 ∈ H := by
              rcases hc2_in with h | h
              · exact Finset.mem_union_left _ ((hmemC1 e₂).mpr h)
              · exact Finset.mem_union_right _ ((hmemC2 e₂).mpr h)
            have hRe02 : R (Sum.inl e₀.1) (Sum.inl e₂.1.1) := ha ▸ (Finset.mem_filter.mp h1).2
            exact h2 (Finset.mem_filter.mpr ⟨h2H, hRe02⟩)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have hc1_in : c e₁ = γ₁ ∨ c e₁ = γ₂ := by
              split_ifs at heq
              · exact Or.inr heq
              · exact Or.inl heq
            have h1H : e₁.1 ∈ H := by
              rcases hc1_in with h | h
              · exact Finset.mem_union_left _ ((hmemC1 e₁).mpr h)
              · exact Finset.mem_union_right _ ((hmemC2 e₁).mpr h)
            have hRe01 : R (Sum.inl e₀.1) (Sum.inl e₁.1.1) := ha.symm ▸ (Finset.mem_filter.mp h2).2
            exact h1 (Finset.mem_filter.mpr ⟨h1H, hRe01⟩)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            exact hcL e₁ e₂ hne ha heq
        have hc'R : ∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c' e₁ ≠ c' e₂ := by
          intro e₁ e₂ hne hb heq
          by_cases h1 : e₁.1 ∈ K <;> by_cases h2 : e₂.1 ∈ K
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have h1H : e₁.1 ∈ H := (Finset.mem_filter.mp h1).1
            have h2H : e₂.1 ∈ H := (Finset.mem_filter.mp h2).1
            have hc1 : c e₁ = γ₁ ∨ c e₁ = γ₂ := by
              rcases Finset.mem_union.mp h1H with h | h
              · exact Or.inl ((hmemC1 e₁).mp h)
              · exact Or.inr ((hmemC2 e₁).mp h)
            have hc2 : c e₂ = γ₁ ∨ c e₂ = γ₂ := by
              rcases Finset.mem_union.mp h2H with h | h
              · exact Or.inl ((hmemC1 e₂).mp h)
              · exact Or.inr ((hmemC2 e₂).mp h)
            rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
            · exact hcR e₁ e₂ hne hb (h1'.trans h2'.symm)
            · exact hγne (by simpa [h1', h2', hγne.symm] using heq.symm)
            · exact hγne (by simpa [h1', h2', hγne.symm] using heq)
            · exact hcR e₁ e₂ hne hb (h1'.trans h2'.symm)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have hc2_in : c e₂ = γ₁ ∨ c e₂ = γ₂ := by
              split_ifs at heq
              · exact Or.inr heq.symm
              · exact Or.inl heq.symm
            have h2H : e₂.1 ∈ H := by
              rcases hc2_in with h | h
              · exact Finset.mem_union_left _ ((hmemC1 e₂).mpr h)
              · exact Finset.mem_union_right _ ((hmemC2 e₂).mpr h)
            have h1H : e₁.1 ∈ H := (Finset.mem_filter.mp h1).1
            have hstep1 : adj (Sum.inl e₁.1.1) (Sum.inr e₁.1.2) := Or.inl ⟨e₁.1.1, e₁.1.2, rfl, rfl, h1H⟩
            have hstep2 : adj (Sum.inr e₁.1.2) (Sum.inl e₂.1.1) :=
              Or.inr ⟨e₂.1.1, e₂.1.2, by rw [hb], rfl, h2H⟩
            have hRe02 : R (Sum.inl e₀.1) (Sum.inl e₂.1.1) :=
              ((Finset.mem_filter.mp h1).2.trans (Relation.ReflTransGen.single hstep1)).trans
                (Relation.ReflTransGen.single hstep2)
            exact h2 (Finset.mem_filter.mpr ⟨h2H, hRe02⟩)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            have hc1_in : c e₁ = γ₁ ∨ c e₁ = γ₂ := by
              split_ifs at heq
              · exact Or.inr heq
              · exact Or.inl heq
            have h1H : e₁.1 ∈ H := by
              rcases hc1_in with h | h
              · exact Finset.mem_union_left _ ((hmemC1 e₁).mpr h)
              · exact Finset.mem_union_right _ ((hmemC2 e₁).mpr h)
            have h2H : e₂.1 ∈ H := (Finset.mem_filter.mp h2).1
            have hstep1 : adj (Sum.inl e₂.1.1) (Sum.inr e₂.1.2) := Or.inl ⟨e₂.1.1, e₂.1.2, rfl, rfl, h2H⟩
            have hstep2 : adj (Sum.inr e₂.1.2) (Sum.inl e₁.1.1) :=
              Or.inr ⟨e₁.1.1, e₁.1.2, by rw [hb], rfl, h1H⟩
            have hRe01 : R (Sum.inl e₀.1) (Sum.inl e₁.1.1) :=
              ((Finset.mem_filter.mp h2).2.trans (Relation.ReflTransGen.single hstep1)).trans
                (Relation.ReflTransGen.single hstep2)
            exact h1 (Finset.mem_filter.mpr ⟨h1H, hRe01⟩)
          · simp only [c', h1, h2, ↓reduceIte] at heq
            exact hcR e₁ e₂ hne hb heq
        -- Compute new class sizes
        have hcls_other : ∀ γ : Fin D, γ ≠ γ₁ → γ ≠ γ₂ → cls c' γ = cls c γ := by
          intro γ hne1 hne2
          ext e
          simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, c']
          by_cases hK : e.1 ∈ K
          · simp only [hK, ↓reduceIte]
            constructor
            · intro h; split_ifs at h
              · exact (hne2 h.symm).elim
              · exact (hne1 h.symm).elim
            · intro h
              have hH : e.1 ∈ H := (Finset.mem_filter.mp hK).1
              rcases Finset.mem_union.mp hH with h1 | h2
              · exact (hne1 (h.symm.trans ((hmemC1 e).mp h1))).elim
              · exact (hne2 (h.symm.trans ((hmemC2 e).mp h2))).elim
          · simp [hK]
        have hcls1_card : (cls c' γ₁).card = (cls c γ₁).card - 1 := by
          have himg : (cls c' γ₁).image Subtype.val = (C₁ \ K₁) ∪ K₂ := by
            ext p
            simp only [Finset.mem_image, cls, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_sdiff, K₁, K₂, Finset.mem_inter]
            constructor
            · rintro ⟨e, he, rfl⟩
              dsimp only [c'] at he
              by_cases hK : e.1 ∈ K
              · simp only [hK, ↓reduceIte] at he
                split_ifs at he with hc1
                · exact (hγne he.symm).elim
                · have hH : e.1 ∈ H := (Finset.mem_filter.mp hK).1
                  rcases Finset.mem_union.mp hH with h1 | h2
                  · exact (hc1 ((hmemC1 e).mp h1)).elim
                  · exact Or.inr ⟨hK, h2⟩
              · simp only [hK, ↓reduceIte] at he
                exact Or.inl ⟨(hmemC1 e).mpr he, fun h => hK h.1⟩
            · rintro (⟨hp1, hp_nK1⟩ | ⟨hpK, hp2⟩)
              · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp1
                have h_nK : e.1 ∉ K := fun hK => hp_nK1 ⟨hK, hp1⟩
                exact ⟨e, by simp [c', h_nK, (Finset.mem_filter.mp he).2], rfl⟩
              · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp2
                have hc2 : c e = γ₂ := (Finset.mem_filter.mp he).2
                have hcne1 : c e ≠ γ₁ := fun h => hγne (h.symm.trans hc2)
                exact ⟨e, by simp [c', hpK, hcne1], rfl⟩
          have hd : Disjoint (C₁ \ K₁) K₂ := Finset.disjoint_left.mpr fun p h1 h2 =>
            Finset.disjoint_left.mp hC12_disj (Finset.mem_sdiff.mp h1).1 (Finset.mem_inter.mp h2).2
          have hK1sub : K₁ ⊆ C₁ := Finset.inter_subset_right
          have h1 : (cls c' γ₁).card = ((cls c' γ₁).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          rw [h1, himg, Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hK1sub, hC1_card]
          have hK1le : K₁.card ≤ (cls c γ₁).card := by
            rw [← hC1_card]; exact Finset.card_le_card hK1sub
          omega
        have hcls2_card : (cls c' γ₂).card = (cls c γ₂).card + 1 := by
          have himg : (cls c' γ₂).image Subtype.val = (C₂ \ K₂) ∪ K₁ := by
            ext p
            simp only [Finset.mem_image, cls, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_sdiff, K₁, K₂, Finset.mem_inter]
            constructor
            · rintro ⟨e, he, rfl⟩
              dsimp only [c'] at he
              by_cases hK : e.1 ∈ K
              · simp only [hK, ↓reduceIte] at he
                split_ifs at he with hc1
                · exact Or.inr ⟨hK, (hmemC1 e).mpr hc1⟩
                · exact (hγne he).elim
              · simp only [hK, ↓reduceIte] at he
                exact Or.inl ⟨(hmemC2 e).mpr he, fun h => hK h.1⟩
            · rintro (⟨hp2, hp_nK2⟩ | ⟨hpK, hp1⟩)
              · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp2
                have h_nK : e.1 ∉ K := fun hK => hp_nK2 ⟨hK, hp2⟩
                exact ⟨e, by simp [c', h_nK, (Finset.mem_filter.mp he).2], rfl⟩
              · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp1
                have hc1 : c e = γ₁ := (Finset.mem_filter.mp he).2
                exact ⟨e, by simp [c', hpK, hc1], rfl⟩
          have hd : Disjoint (C₂ \ K₂) K₁ := Finset.disjoint_left.mpr fun p h1 h2 =>
            Finset.disjoint_left.mp hC12_disj (Finset.mem_inter.mp h2).2 (Finset.mem_sdiff.mp h1).1
          have hK2sub : K₂ ⊆ C₂ := Finset.inter_subset_right
          have h2 : (cls c' γ₂).card = ((cls c' γ₂).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          rw [h2, himg, Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hK2sub, hC2_card]
          have hK2le : K₂.card ≤ (cls c γ₂).card := by
            rw [← hC2_card]; exact Finset.card_le_card hK2sub
          omega
        -- Potential strictly decreases
        have hpot_lt : pot c' < pot c := by
          let rest : Finset (Fin D) := (Finset.univ.erase γ₁).erase γ₂
          have hγ2_mem : γ₂ ∈ Finset.univ.erase γ₁ :=
            Finset.mem_erase.mpr ⟨hγne.symm, Finset.mem_univ _⟩
          have hsum_c : pot c = (cls c γ₁).card * (cls c γ₁).card +
              (cls c γ₂).card * (cls c γ₂).card + ∑ γ ∈ rest, (cls c γ).card * (cls c γ).card := by
            dsimp only [pot]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₁),
              ← Finset.add_sum_erase _ _ hγ2_mem]
            ring
          have hsum_c' : pot c' = (cls c' γ₁).card * (cls c' γ₁).card +
              (cls c' γ₂).card * (cls c' γ₂).card + ∑ γ ∈ rest, (cls c' γ).card * (cls c' γ).card := by
            dsimp only [pot]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₁),
              ← Finset.add_sum_erase _ _ hγ2_mem]
            ring
          have hrest_eq : ∑ γ ∈ rest, (cls c' γ).card * (cls c' γ).card =
              ∑ γ ∈ rest, (cls c γ).card * (cls c γ).card := by
            refine Finset.sum_congr rfl fun γ hγ => ?_
            have hne2 : γ ≠ γ₂ := (Finset.mem_erase.mp hγ).1
            have hne1 : γ ≠ γ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hγ).2).1
            rw [hcls_other γ hne1 hne2]
          rw [hsum_c', hsum_c, hrest_eq, hcls1_card, hcls2_card]
          set a := (cls c γ₁).card
          set b := (cls c γ₂).card
          have hsq : (a - 1) * (a - 1) + (b + 1) * (b + 1) < a * a + b * b := by
            have ha1 : 1 ≤ a := by omega
            have h1 : (a - 1) * (a - 1) + 2 * a = a * a + 1 := by
              have : a = (a - 1) + 1 := by omega
              conv_rhs => rw [this]
              conv_lhs => rw [show 2 * a = 2 * ((a - 1) + 1) by omega]
              ring
            have h2 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
            omega
          omega
        exact ih (pot c') (hpot ▸ hpot_lt) c' hc'L hc'R rfl
  obtain ⟨c₀, hcL₀, hcR₀⟩ := E19AsympBlock.bipartite_edge_coloring E D hL hR
  exact hmain (pot c₀) c₀ hcL₀ hcR₀ rfl

lemma equitable_card_ge_div {α : Type*} [DecidableEq α] [Fintype α] {D : ℕ}
    (f : α → Fin D) (hD : 0 < D)
    (heq : ∀ γ₁ γ₂ : Fin D,
      (Finset.univ.filter (fun x : α => f x = γ₁)).card ≤
        (Finset.univ.filter (fun x : α => f x = γ₂)).card + 1)
    (γ₀ : Fin D) :
    Fintype.card α / D ≤ (Finset.univ.filter (fun x : α => f x = γ₀)).card := by
  let cls : Fin D → Finset α := fun γ => Finset.univ.filter (fun x => f x = γ)
  have hsum : ∑ γ : Fin D, (cls γ).card = Fintype.card α := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [cls] using this.symm
  have hle : Fintype.card α ≤ D * (cls γ₀).card + (D - 1) := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ γ₀)]
    have hrest : ∑ γ ∈ Finset.univ.erase γ₀, (cls γ).card ≤ (D - 1) * ((cls γ₀).card + 1) := by
      calc ∑ γ ∈ Finset.univ.erase γ₀, (cls γ).card
          ≤ ∑ _γ ∈ Finset.univ.erase γ₀, ((cls γ₀).card + 1) :=
            Finset.sum_le_sum fun γ _ => heq γ γ₀
        _ = (Finset.univ.erase γ₀).card * ((cls γ₀).card + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = (D - 1) * ((cls γ₀).card + 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ γ₀), Finset.card_univ, Fintype.card_fin]
    have hmul : (cls γ₀).card + (D - 1) * ((cls γ₀).card + 1) = D * (cls γ₀).card + (D - 1) := by
      cases D with
      | zero => omega
      | succ d => simp only [Nat.add_sub_cancel]; ring
    omega
  change Fintype.card α / D ≤ (cls γ₀).card
  by_contra hlt
  have h1 : (cls γ₀).card + 1 ≤ Fintype.card α / D := by omega
  have h2 : D * ((cls γ₀).card + 1) ≤ Fintype.card α := by
    calc D * ((cls γ₀).card + 1) ≤ D * (Fintype.card α / D) := Nat.mul_le_mul_left D h1
      _ ≤ Fintype.card α := Nat.mul_div_le (Fintype.card α) D
  have h3 : D * ((cls γ₀).card + 1) = D * (cls γ₀).card + D := by ring
  omega

lemma filter_sdiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (A \ B).filter P = A.filter P \ B.filter P := by
  ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto

/- ## Section 2: Reusable `b`-coloring assembly lemma -/

set_option maxHeartbeats 800000 in
/-- Reusable assembly lemma: given a proper `k`-coloring `cU` of `LU' = LU \ I₀` (`k + 1 ≤ n`,
`F = n - 1 - k`) and pairwise edge-disjoint matchings `M c ⊆ G` avoiding `Bcov c × Ucov c`
such that `G \ ⋃ c, M c` has max degree `≤ F` on both sides, `L` is `n`-colorable. -/
theorem assemble_b_coloring {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkn : k + 1 ≤ n)
    (M : Fin k → Finset (Fin n × Fin n))
    (hM_sub_G : ∀ c : Fin k, M c ⊆ (b ×ˢ (Finset.univ \ b)).filter
      (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hM_match : ∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hM_avoid : ∀ c : Fin k, ∀ e ∈ M c,
      e.1 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b) ∧
      e.2 ∉ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b)))
    (hM_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂))
    (hG'_degL : ∀ x : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
      (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
      (fun p => p.1 = x)).card ≤ n - 1 - k)
    (hG'_degR : ∀ y : Fin n, ((((b ×ˢ (Finset.univ \ b)).filter
      (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \ Finset.univ.biUnion M).filter
      (fun p => p.2 = y)).card ≤ n - 1 - k) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' : Finset (Finset (Fin n)) := LU \ I₀
  let F : ℕ := n - 1 - k
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let M_all : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ M_all
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  have h1kF : 1 + k + F = n := by dsimp only [F]; omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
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
  obtain ⟨cG, hcGL, hcGR⟩ := E19AsympBlock.bipartite_edge_coloring G' F hG'_degL hG'_degR
  have hn_pos : 0 < n := by omega
  let colorOf : Finset (Fin n) → Fin n := fun a =>
    if a = b ∨ a ∈ I₀ then ⟨0, hn_pos⟩
    else if hLU' : a ∈ LU' then ⟨1 + (cU ⟨a, hLU'⟩).val, by have := (cU ⟨a, hLU'⟩).isLt; omega⟩
    else if hM : ∃ c : Fin k, ∃ p ∈ M c, a = {p.1, p.2} then
      ⟨1 + hM.choose.val, by have := hM.choose.isLt; omega⟩
    else if hG' : ∃ p ∈ G', a = {p.1, p.2} then
      ⟨1 + k + (cG ⟨hG'.choose, hG'.choose_spec.1⟩).val,
        by have := (cG ⟨hG'.choose, hG'.choose_spec.1⟩).isLt; omega⟩
    else ⟨0, hn_pos⟩
  have hpair_eq : ∀ p₁ p₂ : Fin n × Fin n, p₁.1 ∈ b → p₁.2 ∈ U → p₂.1 ∈ b → p₂.2 ∈ U →
      ({p₁.1, p₁.2} : Finset (Fin n)) = {p₂.1, p₂.2} → p₁ = p₂ := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hx₁ hy₁ hx₂ hy₂ heq
    have h1 : x₁ ∈ ({x₂, y₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self x₁ {y₁}
    have h2 : y₁ ∈ ({x₂, y₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact Prod.ext (h1.resolve_right (hne_of_bU x₁ hx₁ y₂ hy₂))
      (h2.resolve_left (hne_of_bU x₂ hx₂ y₁ hy₁).symm)
  have hpair_not_b : ∀ p ∈ G, ({p.1, p.2} : Finset (Fin n)) ≠ b := by
    intro p hp h
    have hyU := ((hG_mem p).mp hp).2.1
    exact Finset.disjoint_left.mp hbu_disj (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)) hyU
  have hpair_not_LU : ∀ p ∈ G, ({p.1, p.2} : Finset (Fin n)) ∉ LU := by
    intro p hp hLU
    have hx := ((hG_mem p).mp hp).1
    have h2 := (Finset.mem_filter.mp hLU).2
    have hsub : ({p.1, p.2} : Finset (Fin n)) ∩ U ⊆ {p.2} := by
      intro z hz
      obtain ⟨hz1, hzU⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
      exact hz1.resolve_left fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hx) hzU
    have := Finset.card_le_card hsub
    simp at this; omega
  have hpair_not_I0 : ∀ p ∈ G, ({p.1, p.2} : Finset (Fin n)) ∉ I₀ := fun p hp h =>
    hpair_not_LU p hp (hI₀_sub h)
  have hcover_L : ∀ a ∈ L, (a = b ∨ a ∈ I₀) ∨ a ∈ LU' ∨
      (∃ c : Fin k, ∃ p ∈ M c, a = {p.1, p.2}) ∨ (∃ p ∈ G', a = {p.1, p.2}) := by
    intro a haL
    by_cases h0 : a = b ∨ a ∈ I₀
    · exact Or.inl h0
    · by_cases hLU : a ∈ LU
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hLU, fun hI => h0 (Or.inr hI)⟩))
      · obtain ⟨x, hxb, y, hyU, rfl⟩ := hclass a haL (fun h => h0 (Or.inl h)) hLU
        have hpG : (x, y) ∈ G := (hG_mem (x, y)).mpr ⟨hxb, hyU, haL⟩
        by_cases hM : (x, y) ∈ M_all
        · obtain ⟨c, _, hpM⟩ := Finset.mem_biUnion.mp hM
          exact Or.inr (Or.inr (Or.inl ⟨c, (x, y), hpM, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨(x, y), Finset.mem_sdiff.mpr ⟨hpG, hM⟩, rfl⟩))
  refine ⟨fun A => colorOf A.1, fun A B hne hmeet heq => ?_⟩
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval : (colorOf A.1).val = (colorOf B.1).val := congrArg Fin.val heq
  have hA := hcover_L A.1 A.2
  have hB := hcover_L B.1 B.2
  have hcol0 : ∀ a, (a = b ∨ a ∈ I₀) → (colorOf a).val = 0 := fun a h => by
    dsimp only [colorOf]; rw [if_pos h]
  have hcol1 : ∀ a (h : a ∈ LU'), (colorOf a).val = 1 + (cU ⟨a, h⟩).val := fun a h => by
    have hn0 : ¬ (a = b ∨ a ∈ I₀) := by
      rintro (rfl | hI)
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1).1 rfl
      · exact (Finset.mem_sdiff.mp h).2 hI
    dsimp only [colorOf]; rw [if_neg hn0, dif_pos h]
  have hcol2 : ∀ a c p, p ∈ M c → a = {p.1, p.2} → (colorOf a).val = 1 + c.val := by
    intro a c p hpM rfl
    have hpG : p ∈ G := hM_sub_G c hpM
    have hn0 : ¬ (({p.1, p.2} : Finset (Fin n)) = b ∨ {p.1, p.2} ∈ I₀) := by
      rintro (h | h); exact hpair_not_b p hpG h; exact hpair_not_I0 p hpG h
    have hnLU' : ({p.1, p.2} : Finset (Fin n)) ∉ LU' := fun h =>
      hpair_not_LU p hpG (Finset.mem_sdiff.mp h).1
    have hM_ex : ∃ c' : Fin k, ∃ q ∈ M c', ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := ⟨c, p, hpM, rfl⟩
    dsimp only [colorOf]; rw [if_neg hn0, dif_neg hnLU', dif_pos hM_ex]
    obtain ⟨q, hqM, hpq⟩ := hM_ex.choose_spec
    have hqG : q ∈ G := hM_sub_G _ hqM
    have hp_eq_q : p = q := hpair_eq p q ((hG_mem p).mp hpG).1 ((hG_mem p).mp hpG).2.1
      ((hG_mem q).mp hqG).1 ((hG_mem q).mp hqG).2.1 hpq
    subst hp_eq_q
    have hc_eq : hM_ex.choose = c := by
      by_contra hne_c
      exact Finset.disjoint_left.mp (hM_disj _ _ hne_c) hqM hpM
    dsimp only
    rw [hc_eq]
  have hcol3 : ∀ a p (hp : p ∈ G'), a = {p.1, p.2} → (colorOf a).val = 1 + k + (cG ⟨p, hp⟩).val := by
    intro a p hpG' rfl
    have hpG : p ∈ G := (Finset.mem_sdiff.mp hpG').1
    have hp_nMall : p ∉ M_all := (Finset.mem_sdiff.mp hpG').2
    have hn0 : ¬ (({p.1, p.2} : Finset (Fin n)) = b ∨ {p.1, p.2} ∈ I₀) := by
      rintro (h | h); exact hpair_not_b p hpG h; exact hpair_not_I0 p hpG h
    have hnLU' : ({p.1, p.2} : Finset (Fin n)) ∉ LU' := fun h =>
      hpair_not_LU p hpG (Finset.mem_sdiff.mp h).1
    have hnM : ¬ ∃ c : Fin k, ∃ q ∈ M c, ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := by
      rintro ⟨c, q, hqM, hpq⟩
      have hqG : q ∈ G := hM_sub_G c hqM
      have hp_eq_q : p = q := hpair_eq p q ((hG_mem p).mp hpG).1 ((hG_mem p).mp hpG).2.1
        ((hG_mem q).mp hqG).1 ((hG_mem q).mp hqG).2.1 hpq
      exact hp_nMall (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hp_eq_q ▸ hqM⟩)
    have hG'_ex : ∃ q ∈ G', ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := ⟨p, hpG', rfl⟩
    dsimp only [colorOf]; rw [if_neg hn0, dif_neg hnLU', dif_neg hnM, dif_pos hG'_ex]
    have hqG' := hG'_ex.choose_spec.1
    have hqG := (Finset.mem_sdiff.mp hqG').1
    have hp_eq_q : p = hG'_ex.choose := hpair_eq p _ ((hG_mem p).mp hpG).1 ((hG_mem p).mp hpG).2.1
      ((hG_mem _).mp hqG).1 ((hG_mem _).mp hqG).2.1 hG'_ex.choose_spec.2
    have hsub_eq : (⟨hG'_ex.choose, hqG'⟩ : G') = ⟨p, hpG'⟩ := Subtype.ext hp_eq_q.symm
    dsimp only
    rw [hsub_eq]
  rcases hA with hA0 | hA1 | ⟨c₁, p₁, hp1M, hA2⟩ | ⟨p₁, hp1G', hA3⟩ <;>
  rcases hB with hB0 | hB1 | ⟨c₂, p₂, hp2M, hB2⟩ | ⟨p₂, hp2G', hB3⟩
  · rcases hA0 with hAb | hAI <;> rcases hB0 with hBb | hBI
    · exact hAB (hAb.trans hBb.symm)
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet (hAb ▸ (hI₀_disj_b B.1 hBI).symm)
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet (hBb ▸ hI₀_disj_b A.1 hAI)
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet (hI₀_pw A.1 hAI B.1 hBI hAB)
  · rw [hcol0 _ hA0, hcol1 _ hB1] at hval; omega
  · rw [hcol0 _ hA0, hcol2 _ c₂ p₂ hp2M hB2] at hval; omega
  · rw [hcol0 _ hA0, hcol3 _ p₂ hp2G' hB3] at hval; omega
  · rw [hcol1 _ hA1, hcol0 _ hB0] at hval; omega
  · rw [hcol1 _ hA1, hcol1 _ hB1] at hval
    have hc_eq : cU ⟨A.1, hA1⟩ = cU ⟨B.1, hB1⟩ := Fin.ext (by omega)
    exact hcU_prop ⟨A.1, hA1⟩ ⟨B.1, hB1⟩ (fun h => hAB (Subtype.mk.inj h)) hmeet hc_eq
  · rw [hcol1 _ hA1, hcol2 _ c₂ p₂ hp2M hB2] at hval
    have hc_eq : cU ⟨A.1, hA1⟩ = c₂ := Fin.ext (by omega)
    have hA_in_cls : A.1 ∈ classC c₂ :=
      Finset.mem_image.mpr ⟨⟨A.1, hA1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_eq⟩, rfl⟩
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    rw [hB2, Finset.mem_insert, Finset.mem_singleton] at hvB
    have hp2G := hM_sub_G c₂ hp2M
    have havoid := hM_avoid c₂ p₂ hp2M
    rcases hvB with rfl | rfl
    · exact havoid.1 (Finset.mem_biUnion.mpr ⟨A.1, hA_in_cls, Finset.mem_inter.mpr ⟨hvA, ((hG_mem p₂).mp hp2G).1⟩⟩)
    · exact havoid.2 (Finset.mem_biUnion.mpr ⟨A.1, hA_in_cls, Finset.mem_inter.mpr ⟨hvA, ((hG_mem p₂).mp hp2G).2.1⟩⟩)
  · rw [hcol1 _ hA1, hcol3 _ p₂ hp2G' hB3] at hval
    have := (cU ⟨A.1, hA1⟩).isLt; omega
  · rw [hcol2 _ c₁ p₁ hp1M hA2, hcol0 _ hB0] at hval; omega
  · rw [hcol2 _ c₁ p₁ hp1M hA2, hcol1 _ hB1] at hval
    have hc_eq : cU ⟨B.1, hB1⟩ = c₁ := Fin.ext (by omega)
    have hB_in_cls : B.1 ∈ classC c₁ :=
      Finset.mem_image.mpr ⟨⟨B.1, hB1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_eq⟩, rfl⟩
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    rw [hA2, Finset.mem_insert, Finset.mem_singleton] at hvA
    have hp1G := hM_sub_G c₁ hp1M
    have havoid := hM_avoid c₁ p₁ hp1M
    rcases hvA with rfl | rfl
    · exact havoid.1 (Finset.mem_biUnion.mpr ⟨B.1, hB_in_cls, Finset.mem_inter.mpr ⟨hvB, ((hG_mem p₁).mp hp1G).1⟩⟩)
    · exact havoid.2 (Finset.mem_biUnion.mpr ⟨B.1, hB_in_cls, Finset.mem_inter.mpr ⟨hvB, ((hG_mem p₁).mp hp1G).2.1⟩⟩)
  · rw [hcol2 _ c₁ p₁ hp1M hA2, hcol2 _ c₂ p₂ hp2M hB2] at hval
    have hc_eq : c₁ = c₂ := Fin.ext (by omega)
    subst hc_eq
    have hpne : p₁ ≠ p₂ := fun h => hAB (hA2.trans ((congrArg (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n))) h).trans hB2.symm))
    have hmt := hM_match c₁ p₁ hp1M p₂ hp2M hpne
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    rw [hA2, Finset.mem_insert, Finset.mem_singleton] at hvA
    rw [hB2, Finset.mem_insert, Finset.mem_singleton] at hvB
    have hp1G := hM_sub_G c₁ hp1M
    have hp2G := hM_sub_G c₁ hp2M
    rcases hvA with rfl | rfl <;> rcases hvB with h | h
    · exact hmt.1 h
    · exact hne_of_bU p₁.1 ((hG_mem p₁).mp hp1G).1 p₂.2 ((hG_mem p₂).mp hp2G).2.1 h
    · exact hne_of_bU p₂.1 ((hG_mem p₂).mp hp2G).1 p₁.2 ((hG_mem p₁).mp hp1G).2.1 h.symm
    · exact hmt.2 h
  · rw [hcol2 _ c₁ p₁ hp1M hA2, hcol3 _ p₂ hp2G' hB3] at hval
    have := c₁.isLt; omega
  · rw [hcol3 _ p₁ hp1G' hA3, hcol0 _ hB0] at hval; omega
  · rw [hcol3 _ p₁ hp1G' hA3, hcol1 _ hB1] at hval
    have := (cU ⟨B.1, hB1⟩).isLt; omega
  · rw [hcol3 _ p₁ hp1G' hA3, hcol2 _ c₂ p₂ hp2M hB2] at hval
    have := c₂.isLt; omega
  · rw [hcol3 _ p₁ hp1G' hA3, hcol3 _ p₂ hp2G' hB3] at hval
    have hcG_eq : cG ⟨p₁, hp1G'⟩ = cG ⟨p₂, hp2G'⟩ := Fin.ext (by omega)
    have hpne : (⟨p₁, hp1G'⟩ : G') ≠ ⟨p₂, hp2G'⟩ := fun h =>
      hAB (hA3.trans ((congrArg (fun p : G' => ({p.1.1, p.1.2} : Finset (Fin n))) h).trans hB3.symm))
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    rw [hA3, Finset.mem_insert, Finset.mem_singleton] at hvA
    rw [hB3, Finset.mem_insert, Finset.mem_singleton] at hvB
    have hp1G := (Finset.mem_sdiff.mp hp1G').1
    have hp2G := (Finset.mem_sdiff.mp hp2G').1
    rcases hvA with rfl | rfl <;> rcases hvB with h | h
    · exact hcGL ⟨p₁, hp1G'⟩ ⟨p₂, hp2G'⟩ hpne h hcG_eq
    · exact hne_of_bU p₁.1 ((hG_mem p₁).mp hp1G).1 p₂.2 ((hG_mem p₂).mp hp2G).2.1 h
    · exact hne_of_bU p₂.1 ((hG_mem p₂).mp hp2G).1 p₁.2 ((hG_mem p₁).mp hp1G).2.1 h.symm
    · exact hcGR ⟨p₁, hp1G'⟩ ⟨p₂, hp2G'⟩ hpne h hcG_eq

/- ## Section 3: `B_zero` De Werra extension theorem -/

set_option maxHeartbeats 800000 in
/-- If `LU' = LU \ I₀` admits a proper `k`-coloring with `k + 1 ≤ n`, `F = n - 1 - k`,
`|U| ≤ |B_zero|`, `|B_act| ≤ F`, and every `x ∈ B_act` has `G`-degree `≤ F`, then `L` is
`n`-colorable. In particular, this closes ALL disjoint large-block spaces (`B_act = ∅`,
`n ≤ 2 * |b|`) whenever `LU` is `(n - 1)`-colorable! -/
theorem color_of_bzero_dewerra {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (hcU : ∃ cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkn : k + 1 ≤ n)
    (hU_le_b0 : (Finset.univ \ b).card ≤
      (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
        (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a)).card)
    (hBact_le_F : (b \ (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
        (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a))).card ≤ n - 1 - k)
    (hBact_deg : ∀ x ∈ b \ (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
        (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a)),
      (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
        (fun p => p.1 = x)).card ≤ n - 1 - k) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' : Finset (Finset (Fin n)) := LU \ I₀
  let F : ℕ := n - 1 - k
  let B₀ : Finset (Fin n) := b.filter (fun x => ∀ a ∈ LU', x ∉ a)
  let B_act : Finset (Fin n) := b \ B₀
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have h1kF : 1 + k + F = n := by dsimp only [F]; omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  -- Handle trivial u = 0 case (b = univ, so L = {b})
  by_cases hu0 : u = 0
  · have hb_univ : b = Finset.univ := by
      have hemp : U = ∅ := Finset.card_eq_zero.mp hu0
      exact Finset.Subset.antisymm (Finset.subset_univ b) (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hn_pos : 0 < n := by have := hsize b hb; rw [hb_univ, Finset.card_univ, Fintype.card_fin] at this; omega
    refine ⟨fun _ => ⟨0, hn_pos⟩, fun A B hne _ => ?_⟩
    have hAb : A.1 = b := by
      by_contra hAb
      have hle := hlin A.1 A.2 b hb hAb
      rw [hb_univ, Finset.inter_univ] at hle
      have := hsize A.1 A.2; omega
    have hBb : B.1 = b := by
      by_contra hBb
      have hle := hlin B.1 B.2 b hb hBb
      rw [hb_univ, Finset.inter_univ] at hle
      have := hsize B.1 B.2; omega
    exact (hne (Subtype.ext (hAb.trans hBb.symm))).elim
  have hu_pos : 0 < u := by omega
  have hb0_pos : 0 < B₀.card := by
    have : u ≤ B₀.card := hU_le_b0
    omega
  obtain ⟨cU, hcU_prop⟩ := hcU
  -- Classification of lines in L \ ({b} ∪ LU)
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
  -- Every (x, y) ∈ B₀ × U is in G!
  have hB0_in_G : ∀ x ∈ B₀, ∀ y ∈ U, (x, y) ∈ G := by
    intro x hxB0 y hyU
    have hxb : x ∈ b := (Finset.mem_filter.mp hxB0).1
    have hx_nLU' : ∀ a ∈ LU', x ∉ a := (Finset.mem_filter.mp hxB0).2
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
    have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
    have he_nLU : e ∉ LU := by
      intro heLU
      have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
      exact hx_nLU' e (Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩) hxe
    obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb he_nLU
    have hxx' : x = x' := by
      have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right (hne_of_bU x hxb y' hy'U)
    have hyy' : y = y' := by
      have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
    exact (hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩
  -- Degree of x in G is ≤ u
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact ((hG_mem p).mp (Finset.mem_filter.mp hp).1).2.1)
  -- Ty and Sy degrees at y ∈ U
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card ≤ u - 1 := by
    intro y hyU
    have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj_TS]
    have hcard_er : (U.erase y).card = u - 1 := Finset.card_erase_of_mem hyU
    rw [← hcard_er]
    have hmul : (Ty y ∪ Sy y).card * 1 ≤ (U.erase y).card := by
      have hpw : ((Ty y ∪ Sy y : Finset _) : Set _).PairwiseDisjoint (fun a => (a ∩ U).erase y) := by
        intro a₁ h₁ a₂ h₂ hne
        have hy1 : y ∈ a₁ := by rcases Finset.mem_union.mp h₁ with h | h <;> exact (Finset.mem_filter.mp h).2.1
        have hy2 : y ∈ a₂ := by rcases Finset.mem_union.mp h₂ with h | h <;> exact (Finset.mem_filter.mp h).2.1
        have ha1L : a₁ ∈ L := by
          rcases Finset.mem_union.mp h₁ with h | h <;>
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
        have ha2L : a₂ ∈ L := by
          rcases Finset.mem_union.mp h₂ with h | h <;>
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
        exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
          have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
                (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
            · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
          have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
          have := hlin a₁ ha1L a₂ ha2L hne; omega
      calc (Ty y ∪ Sy y).card * 1 = ∑ _a ∈ Ty y ∪ Sy y, 1 := by simp
        _ ≤ ∑ a ∈ Ty y ∪ Sy y, ((a ∩ U).erase y).card := Finset.sum_le_sum fun a ha => by
            have haLU' : a ∈ LU' ∧ y ∈ a := by
              rcases Finset.mem_union.mp ha with h | h <;>
                exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
            have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU'.1).1).2
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haLU'.2, hyU⟩)]; omega
        _ = ((Ty y ∪ Sy y).biUnion (fun a => (a ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
        _ ≤ (U.erase y).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ w hw =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
    omega
  -- Exact count of G-edges at y ∈ U: deg_G(y) + |Ty y| = b.card
  have hG_deg_y : ∀ y ∈ U, (G.filter (fun p => p.2 = y)).card ≤ b.card := by
    intro y _
    calc (G.filter (fun p => p.2 = y)).card
        = ((G.filter (fun p => p.2 = y)).image Prod.fst).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      _ ≤ b.card := Finset.card_le_card (fun x hx => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact ((hG_mem p).mp (Finset.mem_filter.mp hp).1).1)
  -- Color classes of cU
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  -- Every x ∈ B₀ avoids Bcov c for all c
  have hB0_not_Bcov : ∀ x ∈ B₀, ∀ c : Fin k, x ∉ Bcov c := by
    intro x hxB0 c hxBcov
    obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxBcov
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp haC
    exact (Finset.mem_filter.mp hxB0).2 A.1 A.2 (Finset.mem_inter.mp hxa).1
  -- Build t-regular auxiliary bipartite graph B_aux ⊆ U × Fin k with t = b.card - F
  let t : ℕ := b.card - F
  have ht_le_b0 : t ≤ B₀.card := by
    have hB0sub : B₀ ⊆ b := Finset.filter_subset _ _
    have hpart := Finset.card_sdiff_add_card_eq_card hB0sub
    change B_act.card + B₀.card = b.card at hpart
    have hBA : B_act.card ≤ F := hBact_le_F
    dsimp only [t]; omega
  let Avail : Fin n → Finset (Fin k) := fun y => Finset.univ.filter (fun c => y ∉ Ucov c)
  have ht_le_Avail : ∀ y ∈ U, t ≤ (Avail y).card := by
    intro y hyU
    let UsedY : Finset (Fin k) := Finset.univ.filter (fun c => y ∈ Ucov c)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun c => y ∈ Ucov c)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    change UsedY.card + (Avail y).card = k at hpart
    have hUsed_le : UsedY.card ≤ (Ty y).card + (Sy y).card := by
      have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
        Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      rw [← Finset.card_union_of_disjoint hdisj_TS]
      have hsub : UsedY ⊆ (Ty y ∪ Sy y).attach.image
          (fun A => cU ⟨A.1, by rcases Finset.mem_union.mp A.2 with h | h <;> exact (Finset.mem_filter.mp h).1⟩) := by
        intro c hc
        have hyUcov : y ∈ Ucov c := (Finset.mem_filter.mp hc).2
        obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp hyUcov
        obtain ⟨A, hAf, rfl⟩ := Finset.mem_image.mp haC
        have hcA : cU A = c := (Finset.mem_filter.mp hAf).2
        have hya' : y ∈ A.1 := (Finset.mem_inter.mp hya).1
        have hA_in : A.1 ∈ Ty y ∪ Sy y := by
          by_cases hmeet : (A.1 ∩ b).Nonempty
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨A.2, hya', hmeet⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨A.2, hya', Finset.disjoint_iff_inter_eq_empty.mpr
                (Finset.not_nonempty_iff_eq_empty.mp hmeet)⟩)
        exact Finset.mem_image.mpr ⟨⟨A.1, hA_in⟩, Finset.mem_attach _ _, hcA⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
    have hTS := hTy_add_Sy y hyU
    dsimp only [t]; omega
  let Pick : Fin n → Finset (Fin k) := fun y =>
    if h : y ∈ U then (Finset.exists_subset_card_eq (ht_le_Avail y h)).choose else ∅
  have hPick_sub : ∀ y ∈ U, Pick y ⊆ Avail y := fun y hy => by
    dsimp only [Pick]; rw [dif_pos hy]; exact (Finset.exists_subset_card_eq (ht_le_Avail y hy)).choose_spec.1
  have hPick_card : ∀ y ∈ U, (Pick y).card = t := fun y hy => by
    dsimp only [Pick]; rw [dif_pos hy]; exact (Finset.exists_subset_card_eq (ht_le_Avail y hy)).choose_spec.2
  let B_aux : Finset (Fin n × Fin k) := U.biUnion (fun y => (Pick y).image (fun c => (y, c)))
  have hBaux_mem : ∀ p : Fin n × Fin k, p ∈ B_aux ↔ p.1 ∈ U ∧ p.2 ∈ Pick p.1 := by
    intro ⟨y, c⟩
    simp only [B_aux, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨y', hy', c', hc', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨hy', hc'⟩
    · rintro ⟨hy, hc⟩
      exact ⟨y, hy, c, hc, rfl⟩
  have hBaux_degL : ∀ y : Fin n, (B_aux.filter (fun p => p.1 = y)).card ≤ B₀.card := by
    intro y
    by_cases hy : y ∈ U
    · have heq : B_aux.filter (fun p => p.1 = y) = (Pick y).image (fun c => (y, c)) := by
        ext ⟨y', c⟩; simp only [Finset.mem_filter, hBaux_mem, Finset.mem_image]
        constructor
        · rintro ⟨⟨_, hc⟩, rfl⟩; exact ⟨c, hc, rfl⟩
        · rintro ⟨c', hc', hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hy, hc'⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hPick_card y hy]
      exact ht_le_b0
    · have hemp : B_aux.filter (fun p => p.1 = y) = ∅ := by
        ext p; simp only [Finset.mem_filter, hBaux_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, _⟩, rfl⟩; exact hy h1
      rw [hemp]; simp
  have hBaux_degR : ∀ c : Fin k, (B_aux.filter (fun p => p.2 = c)).card ≤ B₀.card := by
    intro c
    calc (B_aux.filter (fun p => p.2 = c)).card
        = ((B_aux.filter (fun p => p.2 = c)).image Prod.fst).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact ((hBaux_mem p).mp (Finset.mem_filter.mp hp).1).1)
      _ ≤ B₀.card := hU_le_b0
  have hBaux_card : B_aux.card = u * t := by
    have hpw : (U : Set (Fin n)).PairwiseDisjoint (fun y => (Pick y).image (fun c => (y, c))) := by
      intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj h2').1.symm
    rw [Finset.card_biUnion hpw]
    calc ∑ y ∈ U, ((Pick y).image (fun c => (y, c))).card
        = ∑ y ∈ U, (Pick y).card := Finset.sum_congr rfl fun y _ =>
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      _ = ∑ _y ∈ U, t := Finset.sum_congr rfl fun y hy => hPick_card y hy
      _ = u * t := by rw [Finset.sum_const, smul_eq_mul]
  -- Apply De Werra's equitable bipartite edge-coloring to B_aux with D = B₀.card
  obtain ⟨φ, hφL, hφR, hφeq⟩ := equitable_bipartite_edge_coloring B_aux B₀.card hBaux_degL hBaux_degR
  let eB : Fin B₀.card ≃ B₀ := (B₀.equivFin).symm
  -- Define matching M c ⊆ G for each color c : Fin k
  let M : Fin k → Finset (Fin n × Fin n) := fun c =>
    (B_aux.filter (fun p => p.2 = c)).attach.image
      (fun p => ((eB (φ ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)).1, p.1.1))
  have hM_sub_G : ∀ c : Fin k, M c ⊆ G := by
    intro c e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    have hpU : p.1.1 ∈ U := ((hBaux_mem p.1).mp (Finset.mem_filter.mp p.2).1).1
    have hxB0 : (eB (φ ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)).1 ∈ B₀ := (eB _).2
    exact hB0_in_G _ hxB0 _ hpU
  have hM_match : ∀ c : Fin k, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
    intro c e₁ he₁ e₂ he₂ hne
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp he₂
    have hp12 : p₁.1 ≠ p₂.1 := fun h => hne (by
      have : p₁ = p₂ := Subtype.ext h
      subst this; rfl)
    have hpc1 : p₁.1.2 = c := (Finset.mem_filter.mp p₁.2).2
    have hpc2 : p₂.1.2 = c := (Finset.mem_filter.mp p₂.2).2
    refine ⟨?_, ?_⟩
    · intro hx
      have heB : eB (φ ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩) =
          eB (φ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩) := Subtype.ext hx
      have hφeq' := eB.injective heB
      exact hφR ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩
        (fun h => hp12 (Subtype.mk.inj h)) (hpc1.trans hpc2.symm) hφeq'
    · intro hy
      exact hp12 (Prod.ext hy (hpc1.trans hpc2.symm))
  have hM_avoid : ∀ c : Fin k, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c := by
    intro c e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    have hpB := (Finset.mem_filter.mp p.2).1
    have hpc : p.1.2 = c := (Finset.mem_filter.mp p.2).2
    have hmem := (hBaux_mem p.1).mp hpB
    have hAvail := hPick_sub p.1.1 hmem.1 hmem.2
    refine ⟨hB0_not_Bcov _ (eB _).2 c, ?_⟩
    have hnot : p.1.1 ∉ Ucov p.1.2 := (Finset.mem_filter.mp hAvail).2
    rwa [hpc] at hnot
  have hM_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂) := by
    intro c₁ c₂ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp h2
    have hy : p₂.1.1 = p₁.1.1 := (Prod.mk.inj heq).2
    have hx : (eB (φ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩)).1 =
        (eB (φ ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩)).1 := (Prod.mk.inj heq).1
    have hφeq' := eB.injective (Subtype.ext hx)
    have hpne : p₂.1 ≠ p₁.1 := fun h => by
      have hc1 := (Finset.mem_filter.mp p₁.2).2
      have hc2 := (Finset.mem_filter.mp p₂.2).2
      exact hne (hc1.symm.trans ((congrArg Prod.snd h).symm.trans hc2))
    exact hφL ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩ ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩
      (fun h => hpne (Subtype.mk.inj h)) hy hφeq'
  -- Leftover bipartite graph G' = G \ (⋃ c, M c)
  let M_all : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ M_all
  have hMall_sub_G : M_all ⊆ G := Finset.biUnion_subset.mpr fun c _ => hM_sub_G c
  -- Degree bound in G' on the left (x ∈ b)
  have hG'_degL : ∀ x : Fin n, (G'.filter (fun p => p.1 = x)).card ≤ F := by
    intro x
    by_cases hxb : x ∈ b
    · by_cases hxB0 : x ∈ B₀
      · -- x ∈ B₀: count M_all edges incident to x via De Werra's equitable bound
        let γ : Fin B₀.card := B₀.equivFin ⟨x, hxB0⟩
        have hM_x_ge : (B_aux.card) / B₀.card ≤ (M_all.filter (fun p => p.1 = x)).card := by
          let Eγ : Finset B_aux := Finset.univ.filter (fun e : B_aux => φ e = γ)
          have hge_div : B_aux.card / B₀.card ≤ Eγ.card := by
            have := equitable_card_ge_div φ hb0_pos hφeq γ
            rwa [Fintype.card_coe] at this
          have hcard_inj : Eγ.card ≤ (M_all.filter (fun p => p.1 = x)).card := by
            let f : B_aux → Fin n × Fin n := fun e => (x, e.1.1)
            have hf_maps : ∀ e ∈ Eγ, f e ∈ M_all.filter (fun p => p.1 = x) := by
              intro e he
              have hφe : φ e = γ := (Finset.mem_filter.mp he).2
              have heBγ : (eB γ).1 = x := by
                dsimp only [eB, γ]; simp
              refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1.2, Finset.mem_univ _, ?_⟩, rfl⟩
              refine Finset.mem_image.mpr ⟨⟨e.1, Finset.mem_filter.mpr ⟨e.2, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
              exact Prod.ext (by rw [show φ ⟨e.1, e.2⟩ = γ from hφe, heBγ]) rfl
            have hf_inj : Set.InjOn f (Eγ : Set B_aux) := by
              intro e₁ h₁ e₂ h₂ heq
              have hy : e₁.1.1 = e₂.1.1 := (Prod.mk.inj heq).2
              by_contra hne
              exact hφL e₁ e₂ hne hy ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
            rw [← Finset.card_image_of_injOn hf_inj]
            exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
          exact hge_div.trans hcard_inj
        have hsub_x : M_all.filter (fun p => p.1 = x) ⊆ G.filter (fun p => p.1 = x) :=
          Finset.filter_subset_filter _ hMall_sub_G
        rw [show G'.filter (fun p => p.1 = x) = (G.filter (fun p => p.1 = x)) \ (M_all.filter (fun p => p.1 = x)) from
          filter_sdiff_eq G M_all (fun p => p.1 = x), Finset.card_sdiff_of_subset hsub_x]
        have hGx := hG_deg_x x
        -- Show u - F ≤ (u * t) / B₀.card via B₀.card * (u - F) ≤ u * t
        have hdiv_ge : u - F ≤ (u * t) / B₀.card := by
          rw [Nat.le_div_iff_mul_le hb0_pos]
          have hb0_le_b : B₀.card ≤ b.card := Finset.card_le_card (Finset.filter_subset _ _)
          have hu_le : u ≤ B₀.card := hU_le_b0
          by_cases hFu : u ≤ F
          · have : u - F = 0 := by omega
            rw [this, zero_mul]; exact Nat.zero_le _
          · have hmul1 : (u - F) * B₀.card ≤ u * (B₀.card - F) := by
              have h1 : (u - F) * B₀.card + F * B₀.card = u * B₀.card := by
                have : (u - F) + F = u := by omega
                calc (u - F) * B₀.card + F * B₀.card = ((u - F) + F) * B₀.card := by ring
                  _ = u * B₀.card := by rw [this]
              have h2 : u * (B₀.card - F) + u * F = u * B₀.card := by
                have : (B₀.card - F) + F = B₀.card := by omega
                calc u * (B₀.card - F) + u * F = u * ((B₀.card - F) + F) := by ring
                  _ = u * B₀.card := by rw [this]
              have h3 : u * F ≤ F * B₀.card := by
                rw [mul_comm F B₀.card]
                exact Nat.mul_le_mul_right F hu_le
              omega
            have hmul2 : u * (B₀.card - F) ≤ u * t :=
              Nat.mul_le_mul_left u (by dsimp only [t]; omega)
            exact hmul1.trans hmul2
        rw [hBaux_card] at hM_x_ge
        omega
      · -- x ∈ B_act
        have hxAct : x ∈ B_act := Finset.mem_sdiff.mpr ⟨hxb, hxB0⟩
        have hle := Finset.card_le_card (Finset.filter_subset_filter (fun p : Fin n × Fin n => p.1 = x)
          (Finset.sdiff_subset : G' ⊆ G))
        exact hle.trans (hBact_deg x hxAct)
    · have hemp : G'.filter (fun p => p.1 = x) = ∅ := by
        ext p; simp only [G', Finset.mem_filter, Finset.mem_sdiff, hG_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨h1, _, _⟩, _⟩, rfl⟩; exact hxb h1
      rw [hemp]; simp
  -- Degree bound in G' on the right (y ∈ U)
  have hG'_degR : ∀ y : Fin n, (G'.filter (fun p => p.2 = y)).card ≤ F := by
    intro y
    by_cases hyU : y ∈ U
    · have hM_y_ge : t ≤ (M_all.filter (fun p => p.2 = y)).card := by
        let f : Fin k → Fin n × Fin n := fun c =>
          if h : (y, c) ∈ B_aux then ((eB (φ ⟨(y, c), h⟩)).1, y) else (y, y)
        have hf_maps : ∀ c ∈ Pick y, f c ∈ M_all.filter (fun p => p.2 = y) := by
          intro c hc
          have hmem : (y, c) ∈ B_aux := (hBaux_mem (y, c)).mpr ⟨hyU, hc⟩
          dsimp only [f]; rw [dif_pos hmem]
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, ?_⟩, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨(y, c), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
        have hf_inj : Set.InjOn f (Pick y : Set (Fin k)) := by
          intro c₁ h₁ c₂ h₂ heq
          have hm1 : (y, c₁) ∈ B_aux := (hBaux_mem (y, c₁)).mpr ⟨hyU, h₁⟩
          have hm2 : (y, c₂) ∈ B_aux := (hBaux_mem (y, c₂)).mpr ⟨hyU, h₂⟩
          dsimp only [f] at heq; rw [dif_pos hm1, dif_pos hm2] at heq
          have hφeq' := eB.injective (Subtype.ext (Prod.mk.inj heq).1)
          by_contra hne
          exact hφL ⟨(y, c₁), hm1⟩ ⟨(y, c₂), hm2⟩
            (fun h => hne (Prod.mk.inj (Subtype.mk.inj h)).2) rfl hφeq'
        rw [← hPick_card y hyU, ← Finset.card_image_of_injOn hf_inj]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
      have hsub_y : M_all.filter (fun p => p.2 = y) ⊆ G.filter (fun p => p.2 = y) :=
        Finset.filter_subset_filter _ hMall_sub_G
      rw [show G'.filter (fun p => p.2 = y) = (G.filter (fun p => p.2 = y)) \ (M_all.filter (fun p => p.2 = y)) from
        filter_sdiff_eq G M_all (fun p => p.2 = y), Finset.card_sdiff_of_subset hsub_y]
      have hGy := hG_deg_y y hyU
      dsimp only [t] at hM_y_ge
      omega
    · have hemp : G'.filter (fun p => p.2 = y) = ∅ := by
        ext p; simp only [G', Finset.mem_filter, Finset.mem_sdiff, hG_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨_, h2, _⟩, _⟩, rfl⟩; exact hyU h2
      rw [hemp]; simp
  exact assemble_b_coloring L b hb hsize hlin I₀ _hI₀_sub hI₀_disj_b hI₀_pw cU hcU_prop hkn M
    hM_sub_G hM_match hM_avoid hM_disj hG'_degL hG'_degR

end E19DeWerra

namespace E19SmallOutsidePlus

/- ## Section 1: Bin-packing lemmas and surjective coloring shrinking -/

lemma exists_bin_assign_one {k : ℕ} (m : ℕ) (cap : Fin k → ℕ)
    (hm : m ≤ ∑ c : Fin k, cap c) :
    ∃ f : Fin m → Fin k,
      ∀ c : Fin k, (Finset.univ.filter (fun i : Fin m => f i = c)).card ≤ cap c := by
  induction m generalizing cap with
  | zero =>
    exact ⟨Fin.elim0, fun c => by simp⟩
  | succ m ih =>
    have hex : ∃ c₀ : Fin k, 1 ≤ cap c₀ := by
      by_contra h
      push Not at h
      have h0 : ∑ c : Fin k, cap c = 0 := Finset.sum_eq_zero fun c _ => by have := h c; omega
      omega
    obtain ⟨c₀, hc₀⟩ := hex
    let cap' : Fin k → ℕ := fun c => if c = c₀ then cap c - 1 else cap c
    have hsum' : ∑ c : Fin k, cap' c + 1 = ∑ c : Fin k, cap c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      have hrest : ∑ c ∈ Finset.univ.erase c₀, cap' c = ∑ c ∈ Finset.univ.erase c₀, cap c :=
        Finset.sum_congr rfl fun c hc => by simp [cap', (Finset.mem_erase.mp hc).1]
      rw [hrest]
      simp only [cap', ↓reduceIte]
      omega
    obtain ⟨f', hf'⟩ := ih cap' (by omega)
    let f : Fin (m + 1) → Fin k := Fin.snoc f' c₀
    refine ⟨f, fun c => ?_⟩
    let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => f i = c)
    let S_init : Finset (Fin (m + 1)) := S.erase (Fin.last m)
    have hinit_le : S_init.card ≤ (Finset.univ.filter (fun i : Fin m => f' i = c)).card := by
      let g : Fin m → Fin (m + 1) := Fin.castSucc
      have hsub : S_init ⊆ (Finset.univ.filter (fun i : Fin m => f' i = c)).image g := by
        intro i hi
        have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
        have hfi : f i = c := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        have hlt : i.val < m := by
          have := i.isLt
          have : i.val ≠ m := fun h => hne (Fin.ext h)
          omega
        refine Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        have heq : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        dsimp only [f] at hfi
        rw [heq, Fin.snoc_castSucc] at hfi
        exact hfi
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hf'c := hf' c
    change S.card ≤ cap c
    by_cases hcc0 : c = c₀
    · subst hcc0
      have hcap' : cap' c = cap c - 1 := by simp [cap']
      have hcardS : S.card ≤ S_init.card + 1 := by
        by_cases hmem : Fin.last m ∈ S
        · have h1 := Finset.card_erase_add_one hmem
          change S_init.card + 1 = S.card at h1; omega
        · have h1 : S_init = S := Finset.erase_eq_of_notMem hmem
          rw [h1]; omega
      omega
    · have hcap' : cap' c = cap c := by simp [cap', hcc0]
      have hnotmem : Fin.last m ∉ S := by
        intro hmem
        have : f (Fin.last m) = c := (Finset.mem_filter.mp hmem).2
        simp [f] at this
        exact hcc0 this.symm
      have h1 : S_init = S := Finset.erase_eq_of_notMem hnotmem
      rw [← h1]
      omega

lemma shrink_cap_to_exact {k : ℕ} (target : ℕ) (cap : Fin k → ℕ)
    (ht : target ≤ ∑ c : Fin k, cap c) :
    ∃ cap' : Fin k → ℕ, (∀ c, cap' c ≤ cap c) ∧ ∑ c : Fin k, cap' c = target := by
  have haux : ∀ d : ℕ, ∀ cap : Fin k → ℕ, ∑ c : Fin k, cap c = target + d →
      ∃ cap' : Fin k → ℕ, (∀ c, cap' c ≤ cap c) ∧ ∑ c : Fin k, cap' c = target := by
    intro d
    induction d with
    | zero =>
      intro cap hsum
      exact ⟨cap, fun _ => le_rfl, by omega⟩
    | succ d ih =>
      intro cap hsum
      have hex : ∃ c₀ : Fin k, 1 ≤ cap c₀ := by
        by_contra h
        push Not at h
        have h0 : ∑ c : Fin k, cap c = 0 := Finset.sum_eq_zero fun c _ => by have := h c; omega
        omega
      obtain ⟨c₀, hc₀⟩ := hex
      let cap1 : Fin k → ℕ := fun c => if c = c₀ then cap c - 1 else cap c
      have hsum1 : ∑ c : Fin k, cap1 c + 1 = ∑ c : Fin k, cap c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
        have hrest : ∑ c ∈ Finset.univ.erase c₀, cap1 c = ∑ c ∈ Finset.univ.erase c₀, cap c :=
          Finset.sum_congr rfl fun c hc => by simp [cap1, (Finset.mem_erase.mp hc).1]
        rw [hrest]
        simp only [cap1, ↓reduceIte]
        omega
      obtain ⟨cap', hle, hsum'⟩ := ih cap1 (by omega)
      refine ⟨cap', fun c => (hle c).trans ?_, hsum'⟩
      dsimp only [cap1]; split_ifs <;> omega
  exact haux ((∑ c : Fin k, cap c) - target) cap (by omega)

lemma exists_bin_assign_two {k : ℕ} (m : ℕ) (cap : Fin k → ℕ)
    (hm : 2 * m ≤ ∑ c : Fin k, cap c)
    (hcap : ∀ c : Fin k, cap c ≤ m) :
    ∃ f₁ f₂ : Fin m → Fin k,
      (∀ i : Fin m, f₁ i ≠ f₂ i) ∧
      (∀ c : Fin k, (Finset.univ.filter (fun i : Fin m => f₁ i = c ∨ f₂ i = c)).card ≤ cap c) := by
  obtain ⟨cap₀, hle₀, hsum₀⟩ := shrink_cap_to_exact (2 * m) cap hm
  suffices h : ∀ (m : ℕ) (cap : Fin k → ℕ), ∑ c : Fin k, cap c = 2 * m → (∀ c, cap c ≤ m) →
      ∃ f₁ f₂ : Fin m → Fin k,
        (∀ i : Fin m, f₁ i ≠ f₂ i) ∧
        (∀ c : Fin k, (Finset.univ.filter (fun i : Fin m => f₁ i = c ∨ f₂ i = c)).card ≤ cap c) by
    obtain ⟨f₁, f₂, hne, hbd⟩ := h m cap₀ hsum₀ (fun c => (hle₀ c).trans (hcap c))
    exact ⟨f₁, f₂, hne, fun c => (hbd c).trans (hle₀ c)⟩
  intro m
  induction m with
  | zero =>
    intro cap _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun c => by simp⟩
  | succ m ih =>
    intro cap hsum hle
    let Top : Finset (Fin k) := Finset.univ.filter (fun c => cap c = m + 1)
    have hTop_le2 : Top.card ≤ 2 := by
      have hmul : Top.card * (m + 1) ≤ ∑ c : Fin k, cap c := by
        calc Top.card * (m + 1) = ∑ _c ∈ Top, (m + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ c ∈ Top, cap c := Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2.symm
          _ ≤ ∑ c : Fin k, cap c := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have h1 : Top.card * (m + 1) ≤ 2 * (m + 1) := by omega
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    have hex_pair : ∃ c₁ c₂ : Fin k, c₁ ≠ c₂ ∧ 1 ≤ cap c₁ ∧ 1 ≤ cap c₂ ∧
        ∀ c : Fin k, c ≠ c₁ → c ≠ c₂ → cap c ≤ m := by
      by_cases h2 : Top.card = 2
      · obtain ⟨c₁, c₂, hne, hTeq⟩ := Finset.card_eq_two.mp h2
        have h1 : cap c₁ = m + 1 := (Finset.mem_filter.mp (show c₁ ∈ Top from hTeq ▸ Finset.mem_insert_self c₁ {c₂})).2
        have h2' : cap c₂ = m + 1 := (Finset.mem_filter.mp (show c₂ ∈ Top from hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).2
        refine ⟨c₁, c₂, hne, by omega, by omega, fun c hnc1 hnc2 => ?_⟩
        have hc_nT : c ∉ Top := by rw [hTeq]; simp [hnc1, hnc2]
        have : cap c ≠ m + 1 := fun h => hc_nT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := hle c; omega
      · by_cases h1 : Top.card = 1
        · obtain ⟨c₁, hTeq⟩ := Finset.card_eq_one.mp h1
          have hc1 : cap c₁ = m + 1 := (Finset.mem_filter.mp (show c₁ ∈ Top from hTeq ▸ Finset.mem_singleton_self c₁)).2
          have hsum_er : ∑ c ∈ Finset.univ.erase c₁, cap c = m + 1 := by
            have := Finset.add_sum_erase Finset.univ cap (Finset.mem_univ c₁)
            omega
          have hex2 : ∃ c₂ ∈ Finset.univ.erase c₁, 1 ≤ cap c₂ := by
            by_contra h
            push Not at h
            have h0 : ∑ c ∈ Finset.univ.erase c₁, cap c = 0 :=
              Finset.sum_eq_zero fun c hc => by have := h c hc; omega
            omega
          obtain ⟨c₂, hc2_mem, hc2⟩ := hex2
          have hne : c₁ ≠ c₂ := (Finset.mem_erase.mp hc2_mem).1.symm
          refine ⟨c₁, c₂, hne, by omega, hc2, fun c hnc1 _ => ?_⟩
          have hc_nT : c ∉ Top := by rw [hTeq]; simp [hnc1]
          have : cap c ≠ m + 1 := fun h => hc_nT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have := hle c; omega
        · have h0 : Top.card = 0 := by omega
          have hTop_emp : Top = ∅ := Finset.card_eq_zero.mp h0
          have hall_le_m : ∀ c : Fin k, cap c ≤ m := by
            intro c
            have : c ∉ Top := by rw [hTop_emp]; exact Finset.notMem_empty _
            have hne : cap c ≠ m + 1 := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have := hle c; omega
          have hex1 : ∃ c₁ : Fin k, 1 ≤ cap c₁ := by
            by_contra h; push Not at h
            have : ∑ c : Fin k, cap c = 0 := Finset.sum_eq_zero fun c _ => by have := h c; omega
            omega
          obtain ⟨c₁, hc1⟩ := hex1
          have hsum_er : 1 ≤ ∑ c ∈ Finset.univ.erase c₁, cap c := by
            have := Finset.add_sum_erase Finset.univ cap (Finset.mem_univ c₁)
            have := hall_le_m c₁
            omega
          have hex2 : ∃ c₂ ∈ Finset.univ.erase c₁, 1 ≤ cap c₂ := by
            by_contra h; push Not at h
            have : ∑ c ∈ Finset.univ.erase c₁, cap c = 0 :=
              Finset.sum_eq_zero fun c hc => by have := h c hc; omega
            omega
          obtain ⟨c₂, hc2_mem, hc2⟩ := hex2
          exact ⟨c₁, c₂, (Finset.mem_erase.mp hc2_mem).1.symm, hc1, hc2, fun c _ _ => hall_le_m c⟩
    obtain ⟨c₁, c₂, hne12, hc1, hc2, hrest_le⟩ := hex_pair
    let cap' : Fin k → ℕ := fun c => if c = c₁ ∨ c = c₂ then cap c - 1 else cap c
    have hsum' : ∑ c : Fin k, cap' c = 2 * m := by
      have hc2_mem : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
      have h1 : ∑ c : Fin k, cap' c =
          cap' c₁ + cap' c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, cap' c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
          ← Finset.add_sum_erase _ _ hc2_mem]
        ring
      have h2 : ∑ c : Fin k, cap c =
          cap c₁ + cap c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, cap c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
          ← Finset.add_sum_erase _ _ hc2_mem]
        ring
      have hrest : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, cap' c =
          ∑ c ∈ (Finset.univ.erase c₁).erase c₂, cap c := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hnc2 : c ≠ c₂ := (Finset.mem_erase.mp hc).1
        have hnc1 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [cap', hnc1, hnc2]
      rw [h1, hrest]
      simp only [cap', true_or, or_true, ↓reduceIte]
      omega
    have hle' : ∀ c : Fin k, cap' c ≤ m := by
      intro c
      dsimp only [cap']
      by_cases h : c = c₁ ∨ c = c₂
      · rw [if_pos h]; have := hle c; omega
      · rw [if_neg h]; push Not at h; exact hrest_le c h.1 h.2
    obtain ⟨f₁', f₂', hne', hbd'⟩ := ih cap' hsum' hle'
    let f₁ : Fin (m + 1) → Fin k := Fin.snoc f₁' c₁
    let f₂ : Fin (m + 1) → Fin k := Fin.snoc f₂' c₂
    refine ⟨f₁, f₂, fun i => ?_, fun c => ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simpa [f₁, f₂] using hne12
      · intro j; simpa [f₁, f₂] using hne' j
    · let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => f₁ i = c ∨ f₂ i = c)
      let S_init : Finset (Fin (m + 1)) := S.erase (Fin.last m)
      have hinit_le : S_init.card ≤ (Finset.univ.filter (fun i : Fin m => f₁' i = c ∨ f₂' i = c)).card := by
        have hsub : S_init ⊆ (Finset.univ.filter (fun i : Fin m => f₁' i = c ∨ f₂' i = c)).image Fin.castSucc := by
          intro i hi
          have hne_last : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
          have hfi : f₁ i = c ∨ f₂ i = c := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hlt : i.val < m := by
            have := i.isLt; have : i.val ≠ m := fun h => hne_last (Fin.ext h); omega
          refine Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
          have heq : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
          dsimp only [f₁, f₂] at hfi
          rw [heq, Fin.snoc_castSucc, Fin.snoc_castSucc] at hfi
          exact hfi
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hbd'c := hbd' c
      change S.card ≤ cap c
      by_cases h : c = c₁ ∨ c = c₂
      · have hcap' : cap' c = cap c - 1 := by simp [cap', h]
        have hcardS : S.card ≤ S_init.card + 1 := by
          by_cases hmem : Fin.last m ∈ S
          · have h1 := Finset.card_erase_add_one hmem
            change S_init.card + 1 = S.card at h1; omega
          · have h1 : S_init = S := Finset.erase_eq_of_notMem hmem
            rw [h1]; omega
        rcases h with rfl | rfl <;> omega
      · have hcap' : cap' c = cap c := by simp [cap', h]
        push Not at h
        have hnotmem : Fin.last m ∉ S := by
          intro hmem
          have hfi := (Finset.mem_filter.mp hmem).2
          simp [f₁, f₂] at hfi
          rcases hfi with h1 | h2
          · exact h.1 h1.symm
          · exact h.2 h2.symm
        have h1 : S_init = S := Finset.erase_eq_of_notMem hnotmem
        rw [← h1]
        omega

lemma shrink_to_surjective {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (r : α → α → Prop) (c : α → Fin k)
    (hc : ∀ x y : α, x ≠ y → r x y → c x ≠ c y) :
    ∃ (k' : ℕ) (c' : α → Fin k'), k' ≤ k ∧
      (∀ x y : α, x ≠ y → r x y → c' x ≠ c' y) ∧
      (∀ γ : Fin k', ∃ x : α, c' x = γ) := by
  let img : Finset (Fin k) := Finset.univ.image c
  let e : img ≃ Fin img.card := img.equivFin
  refine ⟨img.card, fun x => e ⟨c x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩, ?_, ?_, ?_⟩
  · calc img.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := by simp
  · intro x y hne hrel heq
    have hsub := e.injective heq
    exact hc x y hne hrel (Subtype.mk.inj hsub)
  · intro γ
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (e.symm γ).2
    refine ⟨x, ?_⟩
    have hsub : (⟨c x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩ : img) = e.symm γ :=
      Subtype.ext hx
    dsimp only
    rw [hsub, Equiv.apply_symm_apply]

/- ## Section 2: Unified `t`-parameterized matching extraction (`k = |b| + t`, `F = u - 1 - t`) -/

lemma filter_sdiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (A \ B).filter P = A.filter P \ B.filter P := by
  ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto

set_option maxHeartbeats 800000 in
/-- Unified Stage 1 + Stage 2 matching extraction for `k = b.card + t`, `F = u - 1 - t`. -/
theorem exists_matchings_bzero_assign {n k t : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (_hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hk : k = b.card + t)
    (htu : t + 1 ≤ (Finset.univ \ b).card)
    (X : Fin k → Finset (Fin n))
    (hX_sub : ∀ c : Fin k, X c ⊆ b.filter (fun x => ∀ a ∈ ((L.erase b).filter
      (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a))
    (hX_cap : ∀ c : Fin k, (X c).card ≤
      ((Finset.univ \ b) \ ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card - t)
    (hX_cov : ∀ x ∈ b.filter (fun x => ∀ a ∈ ((L.erase b).filter
      (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a),
      t + 1 ≤ (Finset.univ.filter (fun c : Fin k => x ∈ X c)).card)
    (hUB_gap : ∀ c : Fin k,
      ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ b)).card) + t ≤
      (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
        (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card)
    (hBact_deg : ∀ x ∈ b \ (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
      (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a)),
      (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
        (fun p => p.1 = x)).card ≤ n - 1 - k) :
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
  let B₀ : Finset (Fin n) := b.filter (fun x => ∀ a ∈ LU', x ∉ a)
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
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
  have hB0_in_G : ∀ x ∈ B₀, ∀ y ∈ U, (x, y) ∈ G := by
    intro x hxB0 y hyU
    have hxb : x ∈ b := (Finset.mem_filter.mp hxB0).1
    have hx_nLU' : ∀ a ∈ LU', x ∉ a := (Finset.mem_filter.mp hxB0).2
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
    have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
    have he_nLU : e ∉ LU := by
      intro heLU
      have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
      exact hx_nLU' e (Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩) hxe
    obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb he_nLU
    have hxx' : x = x' := by
      have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right (hne_of_bU x hxb y' hy'U)
    have hyy' : y = y' := by
      have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
    exact (hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩
  have hB0_not_Bcov : ∀ x ∈ B₀, ∀ c : Fin k, x ∉ Bcov c := by
    intro x hxB0 c hxBcov
    obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxBcov
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp haC
    exact (Finset.mem_filter.mp hxB0).2 A.1 A.2 (Finset.mem_inter.mp hxa).1
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact ((hG_mem p).mp (Finset.mem_filter.mp hp).1).2.1)
  -- Ty and Sy degrees and exact G-degree at y ∈ U
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card ≤ u - 1 := by
    intro y hyU
    have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj_TS]
    have hcard_er : (U.erase y).card = u - 1 := Finset.card_erase_of_mem hyU
    rw [← hcard_er]
    have hpw : ((Ty y ∪ Sy y : Finset _) : Set _).PairwiseDisjoint (fun a => (a ∩ U).erase y) := by
      intro a₁ h₁ a₂ h₂ hne
      have hy1 : y ∈ a₁ := by rcases Finset.mem_union.mp h₁ with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have hy2 : y ∈ a₂ := by rcases Finset.mem_union.mp h₂ with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have ha1L : a₁ ∈ L := by
        rcases Finset.mem_union.mp h₁ with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have ha2L : a₂ ∈ L := by
        rcases Finset.mem_union.mp h₂ with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
        have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
        have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
        have := hlin a₁ ha1L a₂ ha2L hne; omega
    calc (Ty y ∪ Sy y).card = ∑ _a ∈ Ty y ∪ Sy y, 1 := by simp
      _ ≤ ∑ a ∈ Ty y ∪ Sy y, ((a ∩ U).erase y).card := Finset.sum_le_sum fun a ha => by
          have haLU' : a ∈ LU' ∧ y ∈ a := by
            rcases Finset.mem_union.mp ha with h | h <;>
              exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
          have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU'.1).1).2
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haLU'.2, hyU⟩)]; omega
      _ = ((Ty y ∪ Sy y).biUnion (fun a => (a ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (U.erase y).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ w hw =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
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
  -- Inductive extraction of M : Fin k → Finset (Fin n × Fin n)
  let needU : Fin n → ℕ := fun y => (b.card - (Ty y).card) - F
  have hex_M : ∀ j ≤ k, ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c, M c ⊆ G) ∧
      (∀ c, j ≤ c.val → M c = ∅) ∧
      (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ y ∈ U, min (needU y) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card) ∧
      (∀ x ∈ B₀, min (t + 1) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ x ∈ X c)).card) ≤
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
      -- Stage 1: match NeedX = {x ∈ X c₀ | matchedB x < t + 1} into U \ Ucov c₀
      let NeedX : Finset (Fin n) := (X c₀).filter (fun x => matchedB x < t + 1)
      have hex_M1 : ∀ W ⊆ NeedX, ∃ M₁ : Finset (Fin n × Fin n),
          M₁ ⊆ G ∧ Disjoint M₁ prevE ∧
          (∀ e₁ ∈ M₁, ∀ e₂ ∈ M₁, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₁, e.1 ∈ W ∧ e.2 ∈ U \ Ucov c₀) ∧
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
          have hxB0 : x ∈ B₀ := hX_sub c₀ hxXc0
          have hxlt : matchedB x < t + 1 := (Finset.mem_filter.mp hxNeed).2
          let usedPrevY : Finset (Fin n) := (prevE.filter (fun p => p.1 = x)).image Prod.snd
          let usedCurY : Finset (Fin n) := M₁'.image Prod.snd
          let ForbY : Finset (Fin n) := usedPrevY ∪ usedCurY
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
          have hForb_lt : ForbY.card < (U \ Ucov c₀).card := by
            have hcap := hX_cap c₀
            change (X c₀).card ≤ (U \ Ucov c₀).card - t at hcap
            have hXpos : 1 ≤ (X c₀).card := Finset.card_pos.mpr ⟨x, hxXc0⟩
            have hu_le : ForbY.card ≤ usedPrevY.card + usedCurY.card := Finset.card_union_le _ _
            omega
          have hdiff_pos : 0 < ((U \ Ucov c₀) \ ForbY).card := by
            have h1 := Finset.card_sdiff_add_card_inter (U \ Ucov c₀) ForbY
            have h2 : ((U \ Ucov c₀) ∩ ForbY).card ≤ ForbY.card := Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiff_pos
          have hyFree : y ∈ U \ Ucov c₀ := (Finset.mem_sdiff.mp hy).1
          have hy_nForb : y ∉ ForbY := (Finset.mem_sdiff.mp hy).2
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hyFree).1
          have hxyG : (x, y) ∈ G := hB0_in_G x hxB0 y hyU
          have hxy_nPrev : (x, y) ∉ prevE := fun h =>
            hy_nForb (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩))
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
            · exact ⟨Finset.mem_insert_self x W, hyFree⟩
            · exact ⟨Finset.mem_insert_of_mem (hM1dom e he').1, (hM1dom e he').2⟩
          · intro x' hx'
            rcases Finset.mem_insert.mp hx' with rfl | hx'W
            · exact ⟨y, Finset.mem_insert_self _ _⟩
            · obtain ⟨y', hy'⟩ := hM1cov x' hx'W
              exact ⟨y', Finset.mem_insert_of_mem hy'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM1, Finset.card_insert_of_notMem hxW, hM1card]
      obtain ⟨M₁, hM1G, hM1prev, hM1match, hM1dom, hM1cov, hM1card⟩ := hex_M1 NeedX (Finset.Subset.refl _)
      -- Stage 2: extend M₁ to cover NeedY = {y ∈ (U \ Ucov c₀) \ U₁ | matchedU y < needU y}
      let U₁ : Finset (Fin n) := M₁.image Prod.snd
      have hU1_sub : U₁ ⊆ U \ Ucov c₀ := fun y hy => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy; exact (hM1dom e he).2
      have hU1_card : U₁.card = M₁.card := Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq => by
        by_contra hne; exact (hM1match e₁ h₁ e₂ h₂ hne).2 heq
      let NeedY : Finset (Fin n) := ((U \ Ucov c₀) \ U₁).filter (fun y => matchedU y < needU y)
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
          have hxB0 : e.1 ∈ B₀ := hX_sub c₀ (Finset.mem_filter.mp (hM1dom e he).1).1
          exact ⟨hB0_not_Bcov e.1 hxB0 c₀, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)⟩
        | @insert y W hyW ihW =>
          intro hsub
          have hyNeed : y ∈ NeedY := hsub (Finset.mem_insert_self y W)
          have hWsub : W ⊆ NeedY := (Finset.subset_insert y W).trans hsub
          obtain ⟨M₀', hM1sub, hM0G, hM0prev, hM0match, hM0dom, hM0cov, hM0card⟩ := ihW hWsub
          have hyFree : y ∈ U \ Ucov c₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyNeed).1).1
          have hy_nU1 : y ∉ U₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyNeed).1).2
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hyFree).1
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
          have hCurX_le : usedCurX.card ≤ u - (Ucov c₀).card - 1 := by
            have hUW_disj : Disjoint U₁ W := Finset.disjoint_left.mpr fun z h1 h2 =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hWsub h2)).1).2 h1
            have hUW_sub : U₁ ∪ W ⊆ (U \ Ucov c₀).erase y := by
              intro z hz
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact Finset.mem_erase.mpr ⟨fun h => hy_nU1 (h ▸ h1), hU1_sub h1⟩
              · exact Finset.mem_erase.mpr ⟨fun h => hyW (h ▸ h2),
                  (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hWsub h2)).1).1⟩
            have hle := Finset.card_le_card hUW_sub
            rw [Finset.card_union_of_disjoint hUW_disj, hU1_card, Finset.card_erase_of_mem hyFree,
              Finset.card_sdiff_of_subset (hUcov_sub c₀)] at hle
            exact Finset.card_image_le.trans (hM0card ▸ hle)
          have hForb_lt : ForbX.card < b.card := by
            have h1 : ForbX.card ≤ badX.card + usedPrevX.card + (Bcov c₀).card + usedCurX.card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
            have hgap := hUB_gap c₀
            change (Bcov c₀).card + t ≤ (Ucov c₀).card at hgap
            have hUcov_lt : (Ucov c₀).card < u := by
              have hpos := Finset.card_pos.mpr ⟨y, hyFree⟩
              rw [Finset.card_sdiff_of_subset (hUcov_sub c₀)] at hpos
              change 0 < u - (Ucov c₀).card at hpos
              omega
            have hneed_pos : 1 ≤ needU y := by omega
            have htu' : t + 1 ≤ u := htu
            dsimp only [needU] at hylt hneed_pos
            omega
          have hdiff_pos : 0 < (b \ ForbX).card := by
            have h1 := Finset.card_sdiff_add_card_inter b ForbX
            have h2 : (b ∩ ForbX).card ≤ ForbX.card := Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
          have hxb : x ∈ b := (Finset.mem_sdiff.mp hx).1
          have hx_nForb : x ∉ ForbX := (Finset.mem_sdiff.mp hx).2
          have hxyG : (x, y) ∈ G := by
            by_contra hnotG
            exact hx_nForb (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxb, hnotG⟩))))
          have hxy_nPrev : (x, y) ∉ prevE := fun h =>
            hx_nForb (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩))))
          have hx_nBcov : x ∉ Bcov c₀ := fun h =>
            hx_nForb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hxy_nM0 : (x, y) ∉ M₀' := fun h =>
            hx_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩))
          refine ⟨insert (x, y) M₀', hM1sub.trans (Finset.subset_insert _ _),
            Finset.insert_subset hxyG hM0G, Finset.disjoint_insert_left.mpr ⟨hxy_nPrev, hM0prev⟩,
            ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h1' <;> rcases Finset.mem_insert.mp h₂ with rfl | h2'
            · exact (hne rfl).elim
            · refine ⟨fun h => hx_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₂, h2', h.symm⟩)),
                fun h => ?_⟩
              dsimp only at h
              rcases Finset.mem_union.mp (hM0dom e₂ h2').2 with hU1 | hW
              · exact hy_nU1 (h ▸ hU1)
              · exact hyW (h ▸ hW)
            · refine ⟨fun h => hx_nForb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₁, h1', h⟩)),
                fun h => ?_⟩
              dsimp only at h
              rcases Finset.mem_union.mp (hM0dom e₁ h1').2 with hU1 | hW
              · exact hy_nU1 (h.symm ▸ hU1)
              · exact hyW (h.symm ▸ hW)
            · exact hM0match e₁ h1' e₂ h2' hne
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨hx_nBcov, Finset.mem_union_right _ (Finset.mem_insert_self y W)⟩
            · refine ⟨(hM0dom e he').1, ?_⟩
              rcases Finset.mem_union.mp (hM0dom e he').2 with hU1 | hW
              · exact Finset.mem_union_left _ hU1
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hW)
          · intro y' hy'
            rcases Finset.mem_insert.mp hy' with rfl | hy'W
            · exact ⟨x, Finset.mem_insert_self _ _⟩
            · obtain ⟨x', hx'⟩ := hM0cov y' hy'W
              exact ⟨x', Finset.mem_insert_of_mem hx'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM0, Finset.card_insert_of_notMem hyW, hM0card]; omega
      obtain ⟨M₀, hM1sub, hM0G, hM0prev, hM0match, hM0dom, hM0cov, _⟩ := hex_M0 NeedY (Finset.Subset.refl _)
      let M' : Fin k → Finset (Fin n × Fin n) := fun c => if c = c₀ then M₀ else M c
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [M']; split_ifs; exact hM0G; exact hMG c
      · intro c hcj
        have hne : c ≠ c₀ := fun h => by subst h; dsimp only [c₀] at hcj; omega
        dsimp only [M']; rw [if_neg hne]; exact hMempty c (by omega)
      · intro c; dsimp only [M']; split_ifs; exact hM0match; exact hMmatch c
      · intro c e he
        dsimp only [M'] at he; split_ifs at he with hcc0
        · subst hcc0
          refine ⟨(hM0dom e he).1, ?_⟩
          rcases Finset.mem_union.mp (hM0dom e he).2 with h1 | h2
          · exact (Finset.mem_sdiff.mp (hU1_sub h1)).2
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1 |> Finset.mem_sdiff.mp |>.2
        · exact hMavoid c e he
      · intro c₁ c₂ hne
        dsimp only [M']
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · exact (hne (h1.trans h2.symm)).elim
        · simp only [h1, h2, ↓reduceIte]
          by_cases hlt : c₂.val < j
          · exact hM0prev.mono_right (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
          · rw [hMempty c₂ (by omega)]; exact Finset.disjoint_empty_right _
        · simp only [h1, h2, ↓reduceIte]
          by_cases hlt : c₁.val < j
          · exact hM0prev.symm.mono_left (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
          · rw [hMempty c₁ (by omega)]; exact Finset.disjoint_empty_left _
        · simp only [h1, h2, ↓reduceIte]; exact hMdisj c₁ c₂ hne
      · -- Invariant (6) for y ∈ U
        intro y hyU
        let A_old := Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)
        let A_new := Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c)
        let B_old := Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)
        let B_new := Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c)
        have hBsub : B_old ⊆ B_new := by
          intro c hc
          obtain ⟨_, hclt, x, hxM⟩ := Finset.mem_filter.mp hc
          have hcne : c ≠ c₀ := fun h => by subst h; dsimp only [c₀] at hclt; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, x, by simp [M', hcne, hxM]⟩
        have hAsub : A_new ⊆ insert c₀ A_old := by
          intro c hc
          obtain ⟨_, hclt, hyc⟩ := Finset.mem_filter.mp hc
          by_cases hce : c = c₀
          · exact hce ▸ Finset.mem_insert_self _ _
          · have hlt : c.val < j := by
              have : c.val ≠ j := fun h => hce (Fin.ext h); omega
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hyc⟩)
        have hAle : A_new.card ≤ A_old.card + 1 :=
          (Finset.card_le_card hAsub).trans (Finset.card_insert_le _ _)
        have hBge : B_old.card ≤ B_new.card := Finset.card_le_card hBsub
        have hIH := hMneedU y hyU
        change min (needU y) A_old.card ≤ B_old.card at hIH
        change min (needU y) A_new.card ≤ B_new.card
        by_cases hyUcov : y ∈ Ucov c₀
        · have hAeq : A_new = A_old := by
            ext c; simp only [A_new, A_old, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hclt, hyc⟩
              refine ⟨?_, hyc⟩
              have : c.val ≠ j := fun h => by
                have hcc0 : c = c₀ := Fin.ext h
                exact hyc (hcc0 ▸ hyUcov)
              omega
            · rintro ⟨hclt, hyc⟩; exact ⟨by omega, hyc⟩
          rw [hAeq]; omega
        · by_cases hsat : needU y ≤ B_old.card
          · omega
          · have hmatch_c0 : ∃ x, (x, y) ∈ M₀ := by
              by_cases hyU1 : y ∈ U₁
              · obtain ⟨⟨x, y'⟩, heM1, rfl⟩ := Finset.mem_image.mp hyU1
                exact ⟨x, hM1sub heM1⟩
              · exact hM0cov y (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hyU, hyUcov⟩, hyU1⟩, by change B_old.card < needU y; omega⟩)
            have hc0_in : c₀ ∈ B_new := by
              obtain ⟨x, hx⟩ := hmatch_c0
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [c₀]; omega, x, by simp [M', hx]⟩
            have hc0_not : c₀ ∉ B_old := fun h => by
              have := (Finset.mem_filter.mp h).2.1; dsimp only [c₀] at this; omega
            have hBinc : B_old.card + 1 ≤ B_new.card := by
              have hsub2 : insert c₀ B_old ⊆ B_new := Finset.insert_subset hc0_in hBsub
              have := Finset.card_le_card hsub2
              rwa [Finset.card_insert_of_notMem hc0_not] at this
            omega
      · -- Invariant (7) for x ∈ B₀
        intro x hxB0
        let A_old := Finset.univ.filter (fun c : Fin k => c.val < j ∧ x ∈ X c)
        let A_new := Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ x ∈ X c)
        let B_old := Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ y, (x, y) ∈ M c)
        let B_new := Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ y, (x, y) ∈ M' c)
        have hBsub : B_old ⊆ B_new := by
          intro c hc
          obtain ⟨_, hclt, y, hyM⟩ := Finset.mem_filter.mp hc
          have hcne : c ≠ c₀ := fun h => by subst h; dsimp only [c₀] at hclt; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, y, by simp [M', hcne, hyM]⟩
        have hAsub : A_new ⊆ insert c₀ A_old := by
          intro c hc
          obtain ⟨_, hclt, hxc⟩ := Finset.mem_filter.mp hc
          by_cases hce : c = c₀
          · exact hce ▸ Finset.mem_insert_self _ _
          · have hlt : c.val < j := by
              have : c.val ≠ j := fun h => hce (Fin.ext h); omega
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hxc⟩)
        have hAle : A_new.card ≤ A_old.card + 1 :=
          (Finset.card_le_card hAsub).trans (Finset.card_insert_le _ _)
        have hBge : B_old.card ≤ B_new.card := Finset.card_le_card hBsub
        have hIH := hMneedB x hxB0
        change min (t + 1) A_old.card ≤ B_old.card at hIH
        change min (t + 1) A_new.card ≤ B_new.card
        by_cases hxX : x ∈ X c₀
        · by_cases hsat : t + 1 ≤ B_old.card
          · omega
          · obtain ⟨y, hyM1⟩ := hM1cov x (Finset.mem_filter.mpr ⟨hxX, by change B_old.card < t + 1; omega⟩)
            have hc0_in : c₀ ∈ B_new :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [c₀]; omega, y, by simp [M', hM1sub hyM1]⟩
            have hc0_not : c₀ ∉ B_old := fun h => by
              have := (Finset.mem_filter.mp h).2.1; dsimp only [c₀] at this; omega
            have hBinc : B_old.card + 1 ≤ B_new.card := by
              have hsub2 : insert c₀ B_old ⊆ B_new := Finset.insert_subset hc0_in hBsub
              have := Finset.card_le_card hsub2
              rwa [Finset.card_insert_of_notMem hc0_not] at this
            omega
        · have hAeq : A_new = A_old := by
            ext c; simp only [A_new, A_old, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hclt, hxc⟩
              refine ⟨?_, hxc⟩
              have : c.val ≠ j := fun h => by
                have hcc0 : c = c₀ := Fin.ext h
                exact hxX (hcc0 ▸ hxc)
              omega
            · rintro ⟨hclt, hxc⟩; exact ⟨by omega, hxc⟩
          rw [hAeq]; omega
  obtain ⟨M, hMG, _, hMmatch, hMavoid, hMdisj, hMneedU, hMneedB⟩ := hex_M k le_rfl
  let M_all := Finset.univ.biUnion M
  let G' := G \ M_all
  have hMall_sub_G : M_all ⊆ G := Finset.biUnion_subset.mpr fun c _ => hMG c
  refine ⟨M, hMG, hMmatch, hMavoid, hMdisj, ?_, ?_⟩
  · -- Left degree in G' ≤ F
    intro x
    by_cases hxb : x ∈ b
    · by_cases hxB0 : x ∈ B₀
      · have hB := hMneedB x hxB0
        have hcovX := hX_cov x hxB0
        have hAeq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ x ∈ X c) =
            Finset.univ.filter (fun c : Fin k => x ∈ X c) := by
          ext c; simp
        have hBeq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ y, (x, y) ∈ M c) =
            Finset.univ.filter (fun c : Fin k => ∃ y, (x, y) ∈ M c) := by
          ext c; simp
        rw [hAeq, hBeq] at hB
        have hcnt_le : (Finset.univ.filter (fun c : Fin k => ∃ y, (x, y) ∈ M c)).card ≤
            (M_all.filter (fun p => p.1 = x)).card := by
          let S_c := Finset.univ.filter (fun c : Fin k => ∃ y, (x, y) ∈ M c)
          let f : S_c → Fin n × Fin n := fun c => (x, (Finset.mem_filter.mp c.2).2.choose)
          have hf_maps : ∀ c : S_c, f c ∈ M_all.filter (fun p => p.1 = x) := fun c =>
            Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c.1, Finset.mem_univ _,
              (Finset.mem_filter.mp c.2).2.choose_spec⟩, rfl⟩
          have hf_inj : Function.Injective f := by
            intro c₁ c₂ heq
            have h1 := (Finset.mem_filter.mp c₁.2).2.choose_spec
            have h2 := (Finset.mem_filter.mp c₂.2).2.choose_spec
            have hy : (Finset.mem_filter.mp c₁.2).2.choose = (Finset.mem_filter.mp c₂.2).2.choose :=
              (Prod.mk.inj heq).2
            by_contra hne
            exact Finset.disjoint_left.mp (hMdisj c₁.1 c₂.1 (fun h => hne (Subtype.ext h))) h1 (hy ▸ h2)
          calc S_c.card = Fintype.card S_c := (Fintype.card_coe S_c).symm
            _ = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
            _ ≤ (M_all.filter (fun p => p.1 = x)).card := Finset.card_le_card (fun p hp => by
                obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp; exact hf_maps c)
        have hsub_x : M_all.filter (fun p => p.1 = x) ⊆ G.filter (fun p => p.1 = x) :=
          Finset.filter_subset_filter _ hMall_sub_G
        rw [show G'.filter (fun p => p.1 = x) = (G.filter (fun p => p.1 = x)) \ (M_all.filter (fun p => p.1 = x)) from
          filter_sdiff_eq G M_all (fun p => p.1 = x), Finset.card_sdiff_of_subset hsub_x]
        have hGx := hG_deg_x x
        change (G.filter (fun p => p.1 = x)).card - (M_all.filter (fun p => p.1 = x)).card ≤ F
        omega
      · have hxAct : x ∈ b \ B₀ := Finset.mem_sdiff.mpr ⟨hxb, hxB0⟩
        exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
          (hBact_deg x hxAct)
    · have hemp : G'.filter (fun p => p.1 = x) = ∅ := by
        ext p; simp only [G', Finset.mem_filter, Finset.mem_sdiff, hG_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨h1, _, _⟩, _⟩, rfl⟩; exact hxb h1
      change (G'.filter (fun p => p.1 = x)).card ≤ F
      rw [hemp]; simp
  · -- Right degree in G' ≤ F
    intro y
    by_cases hyU : y ∈ U
    · have hU := hMneedU y hyU
      have hAeq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c) =
          Finset.univ.filter (fun c : Fin k => y ∉ Ucov c) := by
        ext c; simp
      have hBeq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c) =
          Finset.univ.filter (fun c : Fin k => ∃ x, (x, y) ∈ M c) := by
        ext c; simp
      rw [hAeq, hBeq] at hU
      have hneed_le_avail : needU y ≤ (Finset.univ.filter (fun c : Fin k => y ∉ Ucov c)).card := by
        let UsedY := Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (fun c => y ∈ Ucov c)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hUsed_le : UsedY.card ≤ (Ty y).card + (Sy y).card := by
          have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
          rw [← Finset.card_union_of_disjoint hdisj_TS]
          have hsub : UsedY ⊆ (Ty y ∪ Sy y).attach.image
              (fun A => cU ⟨A.1, by rcases Finset.mem_union.mp A.2 with h | h <;> exact (Finset.mem_filter.mp h).1⟩) := by
            intro c hc
            obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hAf, rfl⟩ := Finset.mem_image.mp haC
            have hA_in : A.1 ∈ Ty y ∪ Sy y := by
              by_cases hmeet : (A.1 ∩ b).Nonempty
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨A.2, (Finset.mem_inter.mp hya).1, hmeet⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨A.2, (Finset.mem_inter.mp hya).1, Finset.disjoint_iff_inter_eq_empty.mpr
                    (Finset.not_nonempty_iff_eq_empty.mp hmeet)⟩)
            exact Finset.mem_image.mpr ⟨⟨A.1, hA_in⟩, Finset.mem_attach _ _, (Finset.mem_filter.mp hAf).2⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
        have hTS := hTy_add_Sy y hyU
        change UsedY.card + (Finset.univ.filter (fun c : Fin k => y ∉ Ucov c)).card = k at hpart
        dsimp only [needU]; omega
      have hcnt_le : (Finset.univ.filter (fun c : Fin k => ∃ x, (x, y) ∈ M c)).card ≤
          (M_all.filter (fun p => p.2 = y)).card := by
        let S_c := Finset.univ.filter (fun c : Fin k => ∃ x, (x, y) ∈ M c)
        let f : S_c → Fin n × Fin n := fun c => ((Finset.mem_filter.mp c.2).2.choose, y)
        have hf_maps : ∀ c : S_c, f c ∈ M_all.filter (fun p => p.2 = y) := fun c =>
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c.1, Finset.mem_univ _,
            (Finset.mem_filter.mp c.2).2.choose_spec⟩, rfl⟩
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ heq
          have h1 := (Finset.mem_filter.mp c₁.2).2.choose_spec
          have h2 := (Finset.mem_filter.mp c₂.2).2.choose_spec
          have hx : (Finset.mem_filter.mp c₁.2).2.choose = (Finset.mem_filter.mp c₂.2).2.choose :=
            (Prod.mk.inj heq).1
          by_contra hne
          exact Finset.disjoint_left.mp (hMdisj c₁.1 c₂.1 (fun h => hne (Subtype.ext h))) h1 (hx ▸ h2)
        calc S_c.card = Fintype.card S_c := (Fintype.card_coe S_c).symm
          _ = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
          _ ≤ (M_all.filter (fun p => p.2 = y)).card := Finset.card_le_card (fun p hp => by
              obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp; exact hf_maps c)
      have hsub_y : M_all.filter (fun p => p.2 = y) ⊆ G.filter (fun p => p.2 = y) :=
        Finset.filter_subset_filter _ hMall_sub_G
      rw [show G'.filter (fun p => p.2 = y) = (G.filter (fun p => p.2 = y)) \ (M_all.filter (fun p => p.2 = y)) from
        filter_sdiff_eq G M_all (fun p => p.2 = y), Finset.card_sdiff_of_subset hsub_y]
      have hGy := hG_deg_y y hyU
      change (G.filter (fun p => p.2 = y)).card - (M_all.filter (fun p => p.2 = y)).card ≤ F
      dsimp only [needU] at hU hneed_le_avail
      omega
    · have hemp : G'.filter (fun p => p.2 = y) = ∅ := by
        ext p; simp only [G', Finset.mem_filter, Finset.mem_sdiff, hG_mem, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨_, h2, _⟩, _⟩, rfl⟩; exact hyU h2
      change (G'.filter (fun p => p.2 = y)).card ≤ F
      rw [hemp]; simp

/- ## Section 3: Helper bounds on `Ucov`, `Bcov`, and `B_act` degree -/

lemma sum_Ucov_le {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    ∑ c : Fin k, ((LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion
      (fun a => a ∩ U)).card ≤ U.card * (U.card - 1) := by
  intro U LU'
  have h1 : ∑ c : Fin k, ((LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion
      (fun a => a ∩ U)).card ≤ ∑ a ∈ LU', (a ∩ U).card := by
    calc ∑ c : Fin k, ((LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion
            (fun a => a ∩ U)).card
        ≤ ∑ c : Fin k, ∑ a ∈ (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val),
            (a ∩ U).card := Finset.sum_le_sum fun c _ => Finset.card_biUnion_le
      _ = ∑ c : Fin k, ∑ A ∈ LU'.attach.filter (fun A => cU A = c), (A.1 ∩ U).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      _ = ∑ A ∈ LU'.attach, (A.1 ∩ U).card :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = ∑ a ∈ LU', (a ∩ U).card := Finset.sum_attach LU' (fun a => (a ∩ U).card)
  have h2 : ∑ a ∈ LU', (a ∩ U).card = ∑ y ∈ U, (LU'.filter (fun a => y ∈ a)).card := by
    calc ∑ a ∈ LU', (a ∩ U).card
        = ∑ a ∈ LU', ∑ y ∈ U, if y ∈ a then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext y; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
      _ = ∑ y ∈ U, ∑ a ∈ LU', if y ∈ a then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ U, (LU'.filter (fun a => y ∈ a)).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
  have h3 : ∀ y ∈ U, (LU'.filter (fun a => y ∈ a)).card ≤ U.card - 1 := by
    intro y hyU
    have hcard_er : (U.erase y).card = U.card - 1 := Finset.card_erase_of_mem hyU
    rw [← hcard_er]
    have hpw : ((LU'.filter (fun a => y ∈ a) : Finset _) : Set _).PairwiseDisjoint
        (fun a => (a ∩ U).erase y) := by
      intro a₁ h₁ a₂ h₂ hne
      have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).1).1).2
      have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).1).1).2
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
        have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
        have := hlin a₁ ha1L a₂ ha2L hne; omega
    calc (LU'.filter (fun a => y ∈ a)).card
        = ∑ _a ∈ LU'.filter (fun a => y ∈ a), 1 := by simp
      _ ≤ ∑ a ∈ LU'.filter (fun a => y ∈ a), ((a ∩ U).erase y).card := Finset.sum_le_sum fun a ha => by
          have h2a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1).2
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, hyU⟩)]; omega
      _ = ((LU'.filter (fun a => y ∈ a)).biUnion (fun a => (a ∩ U).erase y)).card :=
          (Finset.card_biUnion hpw).symm
      _ ≤ (U.erase y).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ w hw =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
  calc ∑ c : Fin k, ((LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion
          (fun a => a ∩ U)).card
      ≤ ∑ y ∈ U, (LU'.filter (fun a => y ∈ a)).card := h2 ▸ h1
    _ ≤ ∑ _y ∈ U, (U.card - 1) := Finset.sum_le_sum h3
    _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma deg_G_Bact_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    {x : Fin n} (hx : x ∈ b \ (b.filter (fun x => ∀ a ∈ ((L.erase b).filter
      (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀, x ∉ a))) :
    (((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)).filter
      (fun p => p.1 = x)).card ≤ (Finset.univ \ b).card - 2 := by
  let U := Finset.univ \ b
  let LU' := ((L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)) \ I₀
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hxb : x ∈ b := (Finset.mem_sdiff.mp hx).1
  have hx_not0 : x ∉ b.filter (fun x => ∀ a ∈ LU', x ∉ a) := (Finset.mem_sdiff.mp hx).2
  have hex_a : ∃ a ∈ LU', x ∈ a := by
    by_contra h; push Not at h
    exact hx_not0 (Finset.mem_filter.mpr ⟨hxb, h⟩)
  obtain ⟨a, haLU', hxa⟩ := hex_a
  have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
  have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).2
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hsub : (G.filter (fun p => p.1 = x)).image Prod.snd ⊆ U \ (a ∩ U) := by
    intro y hy
    obtain ⟨⟨x', y'⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hpG, rfl⟩ := Finset.mem_filter.mp hp
    have hyU : y' ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2
    have hpairL : ({x', y'} : Finset (Fin n)) ∈ L := (Finset.mem_filter.mp hpG).2
    refine Finset.mem_sdiff.mpr ⟨hyU, fun hyaU => ?_⟩
    have hya : y' ∈ a := (Finset.mem_inter.mp hyaU).1
    have hxy' : x' ≠ y' := fun h => Finset.disjoint_left.mp hbu_disj hxb (h ▸ hyU)
    have ha_card : 3 ≤ a.card := by
      have hx_nU : x' ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
      have := Finset.card_le_card (Finset.insert_subset hxa (Finset.inter_subset_left : a ∩ U ⊆ a))
      rw [Finset.card_insert_of_notMem hx_nU] at this; omega
    have hne : a ≠ {x', y'} := fun h => by rw [h, Finset.card_pair hxy'] at ha_card; omega
    have hsub2 : ({x', y'} : Finset (Fin n)) ⊆ a ∩ {x', y'} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
    have h2le : 2 ≤ (a ∩ {x', y'}).card := (Finset.card_pair hxy').symm ▸ Finset.card_le_card hsub2
    have := hlin a haL {x', y'} hpairL hne; omega
  have hinj : Set.InjOn Prod.snd (G.filter (fun p => p.1 = x) : Set (Fin n × Fin n)) := by
    intro p₁ h₁ p₂ h₂ heq
    exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
  calc (G.filter (fun p => p.1 = x)).card
      = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (U \ (a ∩ U)).card := Finset.card_le_card hsub
    _ = U.card - (a ∩ U).card := Finset.card_sdiff_of_subset Finset.inter_subset_right
    _ ≤ U.card - 2 := by omega

lemma Bcov_add_classC_le_Ucov {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (I₀ : Finset (Finset (Fin n)))
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (c : Fin k) :
    let U := Finset.univ \ b
    let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
    let cls := LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
    (cls.biUnion (fun a => a ∩ b)).card + cls.card ≤ (cls.biUnion (fun a => a ∩ U)).card := by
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
    calc 2 * cls.card = ∑ _a ∈ cls, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ cls, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2
  omega

/- ## Section 4: Unconditional `k = |b|` and `k = |b| + 1` matching theorems -/

/-- Matching extraction for `k = |b|` (unconditional for all `1 ≤ u ≤ |b|`). -/
theorem exists_matchings_eq {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hk : k = b.card)
    (hu1 : 1 ≤ (Finset.univ \ b).card)
    (hub : (Finset.univ \ b).card ≤ b.card) :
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
  let LU' := ((L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)) \ I₀
  let B₀ := b.filter (fun x => ∀ a ∈ LU', x ∉ a)
  let Ucov : Fin k → Finset (Fin n) := fun c =>
    (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ U)
  let cap : Fin k → ℕ := fun c => (U \ Ucov c).card
  have hsum_cap : B₀.card ≤ ∑ c : Fin k, cap c := by
    have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
      obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
    have hadd : ∑ c : Fin k, cap c + ∑ c : Fin k, (Ucov c).card = k * U.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ c : Fin k, (cap c + (Ucov c).card)
          = ∑ _c : Fin k, U.card := Finset.sum_congr rfl fun c _ =>
              Finset.card_sdiff_add_card_eq_card (hUcov_sub c)
        _ = k * U.card := by simp
    have hUsum := sum_Ucov_le L b hlin I₀ cU
    change ∑ c : Fin k, (Ucov c).card ≤ U.card * (U.card - 1) at hUsum
    have hB0_le : B₀.card ≤ b.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hu1' : 1 ≤ U.card := hu1
    have hmul_ineq : b.card + U.card * (U.card - 1) ≤ b.card * U.card := by
      have h1 : U.card * (U.card - 1) ≤ b.card * (U.card - 1) := Nat.mul_le_mul_right _ hub
      have h2 : b.card + b.card * (U.card - 1) = b.card * U.card := by
        cases hU : U.card with
        | zero => omega
        | succ u' => simp only [Nat.add_sub_cancel]; ring
      omega
    have hadd' : ∑ c : Fin k, cap c + ∑ c : Fin k, (Ucov c).card = b.card * U.card := by
      rw [hadd, hk]
    omega
  obtain ⟨assign, hassign⟩ := exists_bin_assign_one B₀.card cap hsum_cap
  let eB : B₀ ≃ Fin B₀.card := B₀.equivFin
  let X : Fin k → Finset (Fin n) := fun c => B₀.attach.filter (fun x => assign (eB x) = c) |>.image Subtype.val
  refine exists_matchings_bzero_assign (t := 0) L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b
    cU hcU_prop (by omega) (by omega) X ?_ ?_ ?_ ?_ ?_
  · intro c x hx
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact x'.2
  · intro c
    simp only [Nat.sub_zero]
    calc (X c).card
        = (B₀.attach.filter (fun x => assign (eB x) = c)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
      _ = (Finset.univ.filter (fun i : Fin B₀.card => assign i = c)).card := by
            apply Finset.card_bij (fun x _ => eB x)
            · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
            · intro x₁ _ x₂ _ h; exact eB.injective h
            · intro i hi
              refine ⟨eB.symm i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
              rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hi).2
      _ ≤ cap c := hassign c
  · intro x hxB0
    have hmem : assign (eB ⟨x, hxB0⟩) ∈ Finset.univ.filter (fun c : Fin k => x ∈ X c) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨⟨x, hxB0⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  · intro c
    have := Bcov_add_classC_le_Ucov L b hb hlin I₀ cU hcU_prop c
    omega
  · intro x hxAct
    have hbu : b.card + U.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      dsimp only [U]; omega
    have hdeg := deg_G_Bact_le L b hlin I₀ hxAct
    change _ ≤ U.card - 2 at hdeg
    omega

/-- Matching extraction for `k = |b| + 1` (whenever `cU` is surjective, `3 ≤ u ≤ |b|`, and
`(u - 1) * (u - 1) ≤ (u - 3) * |b|`, which holds for all `u ≥ 7` and `|b| ≥ u + 2`). -/
theorem exists_matchings_plus1 {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hsurj : ∀ c : Fin k, ∃ A, cU A = c)
    (hk : k = b.card + 1)
    (hu3 : 3 ≤ (Finset.univ \ b).card)
    (_hub : (Finset.univ \ b).card ≤ b.card)
    (hquad : ((Finset.univ \ b).card - 1) * ((Finset.univ \ b).card - 1) ≤
      ((Finset.univ \ b).card - 3) * b.card) :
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
  let B₀ := b.filter (fun x => ∀ a ∈ LU', x ∉ a)
  let Ucov : Fin k → Finset (Fin n) := fun c =>
    (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).biUnion (fun a => a ∩ U)
  let cap : Fin k → ℕ := fun c => min ((U \ Ucov c).card - 1) B₀.card
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  have hpointwise : ∀ c : Fin k, u - 1 ≤ ((U \ Ucov c).card - 1) + (Ucov c).card := by
    intro c
    have := Finset.card_sdiff_add_card_eq_card (hUcov_sub c)
    change (U \ Ucov c).card + (Ucov c).card = u at this
    omega
  have hUsum : ∑ c : Fin k, (Ucov c).card ≤ u * (u - 1) := sum_Ucov_le L b hlin I₀ cU
  have hu3' : 3 ≤ u := hu3
  have hub_strict : u + 1 ≤ b.card := by
    have hq : (u - 1) * (u - 1) ≤ (u - 3) * b.card := hquad
    have hu4 : 4 ≤ u := by
      by_contra hlt
      have hu_eq : u = 3 := by omega
      rw [hu_eq] at hq; norm_num at hq
    have hmul : (u - 3) * u < (u - 1) * (u - 1) := by
      rcases Nat.exists_eq_add_of_le hu4 with ⟨m, hm⟩
      rw [hm]
      have h1 : 4 + m - 3 = m + 1 := by omega
      have h2 : 4 + m - 1 = m + 3 := by omega
      rw [h1, h2]
      nlinarith
    have hlt_mul : (u - 3) * u < (u - 3) * b.card := lt_of_lt_of_le hmul hq
    have := Nat.lt_of_mul_lt_mul_left hlt_mul
    omega
  have hsum_cap : 2 * B₀.card ≤ ∑ c : Fin k, cap c := by
    by_cases hm_big : u - 1 ≤ B₀.card
    · have hcap_eq : ∀ c : Fin k, cap c = (U \ Ucov c).card - 1 := fun c => by
        have hle : (U \ Ucov c).card ≤ u := Finset.card_le_card Finset.sdiff_subset
        exact min_eq_left (by omega)
      have hsum_all : (b.card + 1) * (u - 1) ≤ (∑ c : Fin k, cap c) + ∑ c : Fin k, (Ucov c).card := by
        rw [← hk]
        calc k * (u - 1) = ∑ _c : Fin k, (u - 1) := by simp
          _ ≤ ∑ c : Fin k, (cap c + (Ucov c).card) :=
              Finset.sum_le_sum fun c _ => by rw [hcap_eq c]; exact hpointwise c
          _ = (∑ c : Fin k, cap c) + ∑ c : Fin k, (Ucov c).card := Finset.sum_add_distrib
      have hB0_le : B₀.card ≤ b.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hq : (u - 1) * (u - 1) ≤ (u - 3) * b.card := hquad
      have hmul_id : 2 * b.card + u * (u - 1) ≤ (b.card + 1) * (u - 1) := by
        rcases Nat.exists_eq_add_of_le hu3' with ⟨m, hm⟩
        rw [hm] at hq ⊢
        have h1 : 3 + m - 1 = m + 2 := by omega
        have h2 : 3 + m - 3 = m := by omega
        rw [h1] at hq ⊢
        rw [h2] at hq
        nlinarith
      omega
    · -- B₀.card ≤ u - 2
      let High : Finset (Fin k) := Finset.univ.filter (fun c => B₀.card ≤ (U \ Ucov c).card - 1)
      let Low : Finset (Fin k) := Finset.univ \ High
      have hdisj : Disjoint High Low := Finset.disjoint_sdiff
      have hunion : High ∪ Low = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hsum_split : ∑ c : Fin k, cap c = (∑ c ∈ High, cap c) + ∑ c ∈ Low, cap c := by
        rw [← hunion, Finset.sum_union hdisj]
      have hHigh_val : ∑ c ∈ High, cap c = High.card * B₀.card := by
        calc ∑ c ∈ High, cap c = ∑ _c ∈ High, B₀.card :=
              Finset.sum_congr rfl fun c hc => min_eq_right (Finset.mem_filter.mp hc).2
          _ = High.card * B₀.card := by rw [Finset.sum_const, smul_eq_mul]
      by_cases hH2 : 2 ≤ High.card
      · have h1 : 2 * B₀.card ≤ High.card * B₀.card := Nat.mul_le_mul_right _ hH2
        omega
      · have hLow_val : ∑ c ∈ Low, cap c = ∑ c ∈ Low, ((U \ Ucov c).card - 1) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hnotH : c ∉ High := (Finset.mem_sdiff.mp hc).2
          have hlt : (U \ Ucov c).card - 1 < B₀.card := by
            by_contra hge; exact hnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          exact min_eq_left (by omega)
        have hLow_lb : Low.card * (u - 1) ≤ (∑ c ∈ Low, cap c) + u * (u - 1) := by
          have h1 : Low.card * (u - 1) ≤ (∑ c ∈ Low, ((U \ Ucov c).card - 1)) + ∑ c ∈ Low, (Ucov c).card := by
            calc Low.card * (u - 1) = ∑ _c ∈ Low, (u - 1) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ c ∈ Low, (((U \ Ucov c).card - 1) + (Ucov c).card) :=
                  Finset.sum_le_sum fun c _ => hpointwise c
              _ = (∑ c ∈ Low, ((U \ Ucov c).card - 1)) + ∑ c ∈ Low, (Ucov c).card :=
                  Finset.sum_add_distrib
          have h2 : ∑ c ∈ Low, (Ucov c).card ≤ ∑ c : Fin k, (Ucov c).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          rw [hLow_val]; omega
        have hcard_split : High.card + Low.card = k := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        by_cases hH1 : High.card = 1
        · have hLow_ge : u + 1 ≤ Low.card := by omega
          have hmul : (u + 1) * (u - 1) ≤ Low.card * (u - 1) := Nat.mul_le_mul_right _ hLow_ge
          have hmul_eq : (u + 1) * (u - 1) = u * (u - 1) + (u - 1) := by ring
          rw [hH1, one_mul] at hHigh_val
          omega
        · have hH0 : High.card = 0 := by omega
          have hLow_ge : u + 2 ≤ Low.card := by omega
          have hmul : (u + 2) * (u - 1) ≤ Low.card * (u - 1) := Nat.mul_le_mul_right _ hLow_ge
          have hmul_eq : (u + 2) * (u - 1) = u * (u - 1) + 2 * (u - 1) := by ring
          omega
  obtain ⟨f₁, f₂, hf_ne, hf_bd⟩ := exists_bin_assign_two B₀.card cap hsum_cap (fun c => min_le_right _ _)
  let eB : B₀ ≃ Fin B₀.card := B₀.equivFin
  let X : Fin k → Finset (Fin n) := fun c =>
    B₀.attach.filter (fun x => f₁ (eB x) = c ∨ f₂ (eB x) = c) |>.image Subtype.val
  refine exists_matchings_bzero_assign (t := 1) L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b
    cU hcU_prop hk (by omega) X ?_ ?_ ?_ ?_ ?_
  · intro c x hx
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact x'.2
  · intro c
    have hXc_le : (X c).card ≤ cap c := by
      calc (X c).card
          = (B₀.attach.filter (fun x => f₁ (eB x) = c ∨ f₂ (eB x) = c)).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
        _ = (Finset.univ.filter (fun i : Fin B₀.card => f₁ i = c ∨ f₂ i = c)).card := by
              apply Finset.card_bij (fun x _ => eB x)
              · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
              · intro x₁ _ x₂ _ h; exact eB.injective h
              · intro i hi
                refine ⟨eB.symm i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
                rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hi).2
        _ ≤ cap c := hf_bd c
    have hcap_le : cap c ≤ (U \ Ucov c).card - 1 := min_le_left _ _
    exact hXc_le.trans hcap_le
  · intro x hxB0
    let c₁ := f₁ (eB ⟨x, hxB0⟩)
    let c₂ := f₂ (eB ⟨x, hxB0⟩)
    have hne : c₁ ≠ c₂ := hf_ne (eB ⟨x, hxB0⟩)
    have hsub : ({c₁, c₂} : Finset (Fin k)) ⊆ Finset.univ.filter (fun c : Fin k => x ∈ X c) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨x, hxB0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩⟩
      rcases hc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h2le : 2 ≤ (Finset.univ.filter (fun c : Fin k => x ∈ X c)).card :=
      (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    exact h2le
  · intro c
    obtain ⟨A, hAc⟩ := hsurj c
    have hcls_pos : 1 ≤ (LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val).card :=
      Finset.card_pos.mpr ⟨A.1, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hAc⟩, rfl⟩⟩
    have hgap := Bcov_add_classC_le_Ucov L b hb hlin I₀ cU hcU_prop c
    dsimp only [LU', U] at hcls_pos
    omega
  · intro x hxAct
    have hbu : b.card + U.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      dsimp only [U]; omega
    have hdeg := deg_G_Bact_le L b hlin I₀ hxAct
    change _ ≤ U.card - 2 at hdeg
    omega

end E19SmallOutsidePlus

namespace E19SecondBlockHall

lemma exists_inj_of_nondeg_le {ι : Type*} [Fintype ι] [DecidableEq ι] {q d : ℕ}
    (t : ι → Finset (Fin q))
    (hcard : Fintype.card ι ≤ q)
    (hq : 2 * d ≤ q)
    (hL : ∀ x : ι, q - d ≤ (t x).card)
    (hR : ∀ γ : Fin q, (Finset.univ.filter (fun x : ι => γ ∉ t x)).card ≤ d) :
    ∃ f : ι → Fin q, Function.Injective f ∧ ∀ x : ι, f x ∈ t x := by
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective']
  intro s
  by_cases hs0 : s.card = 0
  · omega
  · by_cases hsd : s.card ≤ d
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      have hsub : t x ⊆ s.biUnion t := Finset.subset_biUnion_of_mem t hx
      have h1 := hL x
      have h2 := Finset.card_le_card hsub
      omega
    · have huniv : s.biUnion t = Finset.univ := by
        ext γ
        simp only [Finset.mem_univ, iff_true]
        by_contra hnot
        have hsub : s ⊆ Finset.univ.filter (fun x : ι => γ ∉ t x) := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hnot (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)⟩
        have h1 := Finset.card_le_card hsub
        have h2 := hR γ
        omega
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_univ s).trans hcard

set_option maxHeartbeats 800000 in
/-- Hall's Marriage Theorem sequential star-coloring of `LU.erase a₀`:
for any `a₀ ∈ LU` with `s = (a₀ ∩ U).card` and `r = U.card - s`, `LU.erase a₀` is properly
colorable with `r * (r - 1) / 2 + max s (4 * (r - 1))` colors. -/
theorem color_LU_erase_second_block {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a₀ : Finset (Fin n)}
    (ha₀ : a₀ ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let s := (a₀ ∩ U).card
    let r := U.card - s
    let q := r * (r - 1) / 2 + max s (4 * (r - 1))
    ∃ c : ↑(LU.erase a₀) → Fin q,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU s r q
  let R : Finset (Fin n) := U \ a₀
  have hR_eq : R = U \ (a₀ ∩ U) := by ext z; simp [R]
  have hR_card : R.card = r := by
    rw [hR_eq, Finset.card_sdiff_of_subset Finset.inter_subset_right]
  have ha₀L : a₀ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha₀).1).2
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  let LU_R : Finset (Finset (Fin n)) := (LU.erase a₀).filter (fun e => 2 ≤ (e ∩ R).card)
  let LU_cross : Finset (Finset (Fin n)) := (LU.erase a₀).filter (fun e => (e ∩ R).card = 1)
  have hpart_LU : LU.erase a₀ = LU_R ∪ LU_cross := by
    ext e
    simp only [LU_R, LU_cross, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      have hea₀ : e ≠ a₀ := (Finset.mem_erase.mp he).1
      have heLU : e ∈ LU := (Finset.mem_erase.mp he).2
      have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU).1).2
      have heU2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp heLU).2
      have hsplit : (e ∩ (a₀ ∩ U)).card + (e ∩ R).card = (e ∩ U).card := by
        have hun : (e ∩ (a₀ ∩ U)) ∪ (e ∩ R) = e ∩ U := by
          ext z; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hza : z ∈ a₀ <;> tauto
        have hd : Disjoint (e ∩ (a₀ ∩ U)) (e ∩ R) := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
        rw [← Finset.card_union_of_disjoint hd, hun]
      have hle1 : (e ∩ (a₀ ∩ U)).card ≤ 1 :=
        (Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_left)).trans
          (hlin e heL a₀ ha₀L hea₀)
      by_cases h2 : 2 ≤ (e ∩ R).card
      · exact Or.inl ⟨he, h2⟩
      · exact Or.inr ⟨he, by omega⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj_RC : Disjoint LU_R LU_cross := Finset.disjoint_left.mpr fun e h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  -- Bound LU_R.card ≤ r * (r - 1) / 2 via injection into R.powersetCard 2
  have hLU_R_card : LU_R.card ≤ r * (r - 1) / 2 := by
    have hex_pair : ∀ e ∈ LU_R, ∃ P ∈ R.powersetCard 2, P ⊆ e ∩ R := by
      intro e he
      have h2 : 2 ≤ (e ∩ R).card := (Finset.mem_filter.mp he).2
      obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq h2
      exact ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub.trans Finset.inter_subset_right, hPcard⟩, hPsub⟩
    let pickP : Finset (Fin n) → Finset (Fin n) := fun e =>
      if h : e ∈ LU_R then (hex_pair e h).choose else ∅
    have hinj : Set.InjOn pickP (LU_R : Set (Finset (Fin n))) := by
      intro e₁ h₁ e₂ h₂ heq
      have h₁' : e₁ ∈ LU_R := Finset.mem_coe.mp h₁
      have h₂' : e₂ ∈ LU_R := Finset.mem_coe.mp h₂
      dsimp only [pickP] at heq
      rw [dif_pos h₁', dif_pos h₂'] at heq
      set P := (hex_pair e₁ h₁').choose
      have hP1 := (hex_pair e₁ h₁').choose_spec
      have hP2 := (hex_pair e₂ h₂').choose_spec
      have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp hP1.1).2
      have hPsub : P ⊆ e₁ ∩ e₂ := fun z hz =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hP1.2 hz)).1,
          (Finset.mem_inter.mp (hP2.2 (heq ▸ hz))).1⟩
      have h2le : 2 ≤ (e₁ ∩ e₂).card := hPcard ▸ Finset.card_le_card hPsub
      have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h₁').1).2).1).2
      have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h₂').1).2).1).2
      by_contra hne
      have := hlin e₁ he1L e₂ he2L hne; omega
    calc LU_R.card = (LU_R.image pickP).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (R.powersetCard 2).card := Finset.card_le_card (fun P hP => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hP
          dsimp only [pickP]; rw [dif_pos he]; exact (hex_pair e he).choose_spec.1)
      _ = r.choose 2 := by rw [Finset.card_powersetCard, hR_card]
      _ = r * (r - 1) / 2 := Nat.choose_two_right r
  -- Star decomposition of LU_cross over R
  let eR : Fin r ≃ R := (R.equivFin.trans (Equiv.cast (congrArg Fin hR_card))).symm
  let Star : Fin r → Finset (Finset (Fin n)) := fun i => LU_cross.filter (fun e => (eR i).1 ∈ e)
  have hStar_disj : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → Disjoint (Star i₁) (Star i₂) := by
    intro i₁ i₂ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    have heR1 : (e ∩ R).card = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hm1 : (eR i₁).1 ∈ e ∩ R := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (eR i₁).2⟩
    have hm2 : (eR i₂).1 ∈ e ∩ R := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, (eR i₂).2⟩
    have heq := Finset.card_le_one.mp (le_of_eq heR1) _ hm1 _ hm2
    exact hne (eR.injective (Subtype.ext heq))
  have hStar_cov : LU_cross = Finset.univ.biUnion Star := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Star, Finset.mem_filter]
    constructor
    · intro he
      have h1 : (e ∩ R).card = 1 := (Finset.mem_filter.mp he).2
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
      have hz_in : z ∈ e ∩ R := hz ▸ Finset.mem_singleton_self z
      refine ⟨eR.symm ⟨z, (Finset.mem_inter.mp hz_in).2⟩, he, ?_⟩
      rw [Equiv.apply_symm_apply]; exact (Finset.mem_inter.mp hz_in).1
    · rintro ⟨_, he, _⟩; exact he
  -- Every e ∈ Star i meets a₀ ∩ U in a unique vertex, so (Star i).card ≤ s
  have hStar_card : ∀ i : Fin r, (Star i).card ≤ s := by
    intro i
    have hex_v : ∀ e ∈ Star i, ∃ v ∈ a₀ ∩ U, v ∈ e := by
      intro e he
      have heC := (Finset.mem_filter.mp he).1
      have heLU : e ∈ LU := (Finset.mem_erase.mp (Finset.mem_filter.mp heC).1).2
      have heU2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp heLU).2
      have heR1 : (e ∩ R).card = 1 := (Finset.mem_filter.mp heC).2
      have hsplit : (e ∩ (a₀ ∩ U)).card + (e ∩ R).card = (e ∩ U).card := by
        have hun : (e ∩ (a₀ ∩ U)) ∪ (e ∩ R) = e ∩ U := by
          ext z; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hza : z ∈ a₀ <;> tauto
        have hd : Disjoint (e ∩ (a₀ ∩ U)) (e ∩ R) := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
        rw [← Finset.card_union_of_disjoint hd, hun]
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (e ∩ (a₀ ∩ U)).card)
      exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩
    let pickV : Finset (Fin n) → Fin n := fun e => if h : e ∈ Star i then (hex_v e h).choose else (eR i).1
    have hinj : Set.InjOn pickV (Star i : Set (Finset (Fin n))) := by
      intro e₁ h₁ e₂ h₂ heq
      have h₁' : e₁ ∈ Star i := Finset.mem_coe.mp h₁
      have h₂' : e₂ ∈ Star i := Finset.mem_coe.mp h₂
      dsimp only [pickV] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
      set v := (hex_v e₁ h₁').choose
      have hv1 := (hex_v e₁ h₁').choose_spec
      have hv2 := (hex_v e₂ h₂').choose_spec
      have hve1 : v ∈ e₁ := hv1.2
      have hve2 : v ∈ e₂ := heq ▸ hv2.2
      have hvz : v ≠ (eR i).1 := fun h =>
        (Finset.mem_sdiff.mp (eR i).2).2 (h ▸ (Finset.mem_inter.mp hv1.1).1)
      have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁').1).1).2).1).2
      have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂').1).1).2).1).2
      have hsub : ({v, (eR i).1} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hve1, hve2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁').2, (Finset.mem_filter.mp h₂').2⟩
      have h2le : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hvz).symm ▸ Finset.card_le_card hsub
      by_contra hne
      have := hlin e₁ he1L e₂ he2L hne; omega
    calc (Star i).card = ((Star i).image pickV).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ s := Finset.card_le_card (fun v hv => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
          dsimp only [pickV]; rw [dif_pos he]; exact (hex_v e he).choose_spec.1)
  -- Key conflict lemma: for i ≠ j and e ∈ Star j, at most 2 blocks in Star i intersect e
  have hStar_meet_le2 : ∀ i j : Fin r, i ≠ j → ∀ e ∈ Star j,
      ((Star i).filter (fun e' => (e ∩ e').Nonempty)).card ≤ 2 := by
    intro i j hij e he
    have heC := (Finset.mem_filter.mp he).1
    have heLU : e ∈ LU := (Finset.mem_erase.mp (Finset.mem_filter.mp heC).1).2
    have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU).1).2
    have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU).1).1
    have hea₀ : e ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp heC).1).1
    let zi := (eR i).1
    let zj := (eR j).1
    have hzi_R : zi ∈ R := (eR i).2
    have hzj_R : zj ∈ R := (eR j).2
    have hzij : zi ≠ zj := fun h => hij (eR.injective (Subtype.ext h))
    have heR_eq : e ∩ R = {zj} := by
      have h1 : (e ∩ R).card = 1 := (Finset.mem_filter.mp heC).2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hzj_in : zj ∈ e ∩ R := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hzj_R⟩
      rw [hw, Finset.mem_singleton] at hzj_in
      rw [hw, hzj_in]
    -- Every e' ∈ Star i meeting e shares a point w ∈ (e ∩ a₀) ∪ (e ∩ b), and w ≠ zi
    let W := (e ∩ a₀) ∪ (e ∩ b)
    have hW_card : W.card ≤ 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hlin e heL a₀ ha₀L hea₀) (hlin e heL b hb heb))
    have hex_w : ∀ e' ∈ (Star i).filter (fun e' => (e ∩ e').Nonempty), ∃ w ∈ W, w ∈ e' := by
      intro e' he'
      obtain ⟨he'Si, ⟨w, hw⟩⟩ := Finset.mem_filter.mp he'
      obtain ⟨hwe, hwe'⟩ := Finset.mem_inter.mp hw
      have hwe'R : e' ∩ R = {zi} := by
        have h1 : (e' ∩ R).card = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he'Si).1).2
        obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp h1
        have hzi_in : zi ∈ e' ∩ R := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he'Si).2, hzi_R⟩
        rw [hu0, Finset.mem_singleton] at hzi_in
        rw [hu0, hzi_in]
      have hw_nR : w ∉ R := fun hwR => by
        have h1 : w ∈ ({zj} : Finset (Fin n)) := heR_eq ▸ Finset.mem_inter.mpr ⟨hwe, hwR⟩
        have h2 : w ∈ ({zi} : Finset (Fin n)) := hwe'R ▸ Finset.mem_inter.mpr ⟨hwe', hwR⟩
        simp only [Finset.mem_singleton] at h1 h2
        exact hzij (h2.symm.trans h1)
      refine ⟨w, ?_, hwe'⟩
      by_cases hwb : w ∈ b
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwe, hwb⟩)
      · have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwb⟩
        have hwa : w ∈ a₀ := by
          by_contra hwa
          exact hw_nR (Finset.mem_sdiff.mpr ⟨hwU, hwa⟩)
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwe, hwa⟩)
    let pickW : Finset (Fin n) → Fin n := fun e' =>
      if h : e' ∈ (Star i).filter (fun e' => (e ∩ e').Nonempty) then (hex_w e' h).choose else zi
    have hinj : Set.InjOn pickW (((Star i).filter (fun e' => (e ∩ e').Nonempty) : Finset _) : Set _) := by
      intro e₁ h₁ e₂ h₂ heq
      have h₁' : e₁ ∈ (Star i).filter (fun e' => (e ∩ e').Nonempty) := Finset.mem_coe.mp h₁
      have h₂' : e₂ ∈ (Star i).filter (fun e' => (e ∩ e').Nonempty) := Finset.mem_coe.mp h₂
      dsimp only [pickW] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
      set w := (hex_w e₁ h₁').choose
      have hw1 := (hex_w e₁ h₁').choose_spec
      have hw2 := (hex_w e₂ h₂').choose_spec
      have hw_nzi : w ≠ zi := fun h => by
        rcases Finset.mem_union.mp hw1.1 with ha | hb'
        · exact (Finset.mem_sdiff.mp hzi_R).2 (h ▸ (Finset.mem_inter.mp ha).2)
        · exact Finset.disjoint_left.mp hbu_disj (h ▸ (Finset.mem_inter.mp hb').2) (Finset.mem_sdiff.mp hzi_R).1
      have he1S := (Finset.mem_filter.mp h₁').1
      have he2S := (Finset.mem_filter.mp h₂').1
      have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he1S).1).1).2).1).2
      have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he2S).1).1).2).1).2
      have hsub : ({w, zi} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hw1.2, heq ▸ hw2.2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he1S).2, (Finset.mem_filter.mp he2S).2⟩
      have h2le : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hw_nzi).symm ▸ Finset.card_le_card hsub
      by_contra hne
      have := hlin e₁ he1L e₂ he2L hne; omega
    calc ((Star i).filter (fun e' => (e ∩ e').Nonempty)).card
        = (((Star i).filter (fun e' => (e ∩ e').Nonempty)).image pickW).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ W.card := Finset.card_le_card (fun w hw => by
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hw
          dsimp only [pickW]; rw [dif_pos he']; exact (hex_w e' he').choose_spec.1)
      _ ≤ 2 := hW_card
  -- Inductive coloring of LU_cross with q_cross = max s (4 * (r - 1)) colors
  let q_cross : ℕ := max s (4 * (r - 1))
  let Pref : ℕ → Finset (Finset (Fin n)) := fun j =>
    (Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion Star
  have hex_cross : ∀ j ≤ r, ∃ c : Finset (Fin n) → Fin q_cross,
      ∀ e₁ ∈ Pref j, ∀ e₂ ∈ Pref j, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂ := by
    intro j
    induction j with
    | zero =>
      intro _
      have hq_pos : 0 < q_cross := by
        have h2 := (Finset.mem_filter.mp ha₀).2
        have : 2 ≤ s := h2
        dsimp only [q_cross]; omega
      refine ⟨fun _ => ⟨0, hq_pos⟩, fun e₁ h₁ => ?_⟩
      simp [Pref] at h₁
    | succ j ih =>
      intro hj1
      obtain ⟨c, hc⟩ := ih (by omega)
      let i₀ : Fin r := ⟨j, by omega⟩
      let S₀ : Finset (Finset (Fin n)) := Star i₀
      have hS₀_disj : Disjoint S₀ (Pref j) := by
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        obtain ⟨i, hi, heSi⟩ := Finset.mem_biUnion.mp h2
        have hilt : i.val < j := (Finset.mem_filter.mp hi).2
        have hne : i₀ ≠ i := fun h => by subst h; dsimp only [i₀] at hilt; omega
        exact Finset.disjoint_left.mp (hStar_disj i₀ i hne) h1 heSi
      -- Build Hall family t : S₀ → Finset (Fin q_cross)
      let t : S₀ → Finset (Fin q_cross) := fun e =>
        Finset.univ.filter (fun γ : Fin q_cross => ∀ e' ∈ Pref j, c e' = γ → Disjoint e.1 e')
      have hcard_S₀ : Fintype.card S₀ ≤ q_cross := by
        rw [Fintype.card_coe]
        exact (hStar_card i₀).trans (le_max_left _ _)
      have hq_ge : 2 * (2 * j) ≤ q_cross := by
        have h1 : 4 * j ≤ 4 * (r - 1) := Nat.mul_le_mul_left 4 (by omega)
        have h2 : 4 * (r - 1) ≤ q_cross := le_max_right _ _
        omega
      have hL : ∀ e : S₀, q_cross - 2 * j ≤ (t e).card := by
        intro e
        let BadC : Finset (Fin q_cross) := Finset.univ \ t e
        have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (t e))
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        change BadC.card + (t e).card = q_cross at hpart
        have hBad_sub : BadC ⊆ ((Pref j).filter (fun e' => (e.1 ∩ e').Nonempty)).image c := by
          intro γ hγ
          have hnot : γ ∉ t e := (Finset.mem_sdiff.mp hγ).2
          have hex : ∃ e' ∈ Pref j, c e' = γ ∧ (e.1 ∩ e').Nonempty := by
            by_contra h; push Not at h
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' he' hce' =>
              Finset.disjoint_iff_inter_eq_empty.mpr (h e' he' hce')⟩)
          obtain ⟨e', he', hce', hmeet⟩ := hex
          exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', hmeet⟩, hce'⟩
        have hmeet_sub : (Pref j).filter (fun e' => (e.1 ∩ e').Nonempty) ⊆
            (Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
              (fun i => (Star i).filter (fun e' => (e.1 ∩ e').Nonempty)) := by
          intro e' he'
          obtain ⟨he'P, hmeet⟩ := Finset.mem_filter.mp he'
          obtain ⟨i, hi, he'Si⟩ := Finset.mem_biUnion.mp he'P
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨he'Si, hmeet⟩⟩
        have hBad_le : BadC.card ≤ 2 * j := by
          calc BadC.card ≤ (((Pref j).filter (fun e' => (e.1 ∩ e').Nonempty)).image c).card :=
                Finset.card_le_card hBad_sub
            _ ≤ ((Pref j).filter (fun e' => (e.1 ∩ e').Nonempty)).card := Finset.card_image_le
            _ ≤ ((Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
                  (fun i => (Star i).filter (fun e' => (e.1 ∩ e').Nonempty))).card :=
                Finset.card_le_card hmeet_sub
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j),
                  ((Star i).filter (fun e' => (e.1 ∩ e').Nonempty)).card := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r => i.val < j), 2 :=
                Finset.sum_le_sum fun i hi => by
                  have hne : i ≠ i₀ := fun h => by subst h; have := (Finset.mem_filter.mp hi).2; dsimp only [i₀] at this; omega
                  exact hStar_meet_le2 i i₀ hne e.1 e.2
            _ = (Finset.univ.filter (fun i : Fin r => i.val < j)).card * 2 := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 2 * j := by
                have hcard_lt : (Finset.univ.filter (fun i : Fin r => i.val < j)).card = j := by
                  calc (Finset.univ.filter (fun i : Fin r => i.val < j)).card
                      = (Finset.univ : Finset (Fin j)).card := by
                        apply Finset.card_bij (fun (i : Fin r) (hi : i ∈ Finset.univ.filter (fun i : Fin r => i.val < j)) =>
                          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j))
                        · intro _ _; exact Finset.mem_univ _
                        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
                        · intro k _; exact ⟨⟨k.val, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
                    _ = j := by simp
                rw [hcard_lt, mul_comm]
        omega
      have hR : ∀ γ : Fin q_cross, (Finset.univ.filter (fun e : S₀ => γ ∉ t e)).card ≤ 2 * j := by
        intro γ
        let Cγ : Finset (Finset (Fin n)) := (Pref j).filter (fun e' => c e' = γ)
        -- Cγ has at most 1 block in each Star i (i < j), so at most j blocks total!
        have hCγ_sub : Cγ ⊆ (Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
            (fun i => (Star i).filter (fun e' => c e' = γ)) := by
          intro e' he'
          obtain ⟨he'P, hce'⟩ := Finset.mem_filter.mp he'
          obtain ⟨i, hi, he'Si⟩ := Finset.mem_biUnion.mp he'P
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨he'Si, hce'⟩⟩
        have hBadE_sub : (Finset.univ.filter (fun e : S₀ => γ ∉ t e)).image Subtype.val ⊆
            (Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
              (fun i => ((Star i).filter (fun e' => c e' = γ)).biUnion
                (fun e' => S₀.filter (fun e => (e' ∩ e).Nonempty))) := by
          intro e he
          obtain ⟨eS, heS, rfl⟩ := Finset.mem_image.mp he
          have hnot : γ ∉ t eS := (Finset.mem_filter.mp heS).2
          have hex : ∃ e' ∈ Pref j, c e' = γ ∧ (e' ∩ eS.1).Nonempty := by
            by_contra h; push Not at h
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' he' hce' =>
              Finset.disjoint_iff_inter_eq_empty.mpr (by
                rw [Finset.inter_comm]
                exact h e' he' hce')⟩)
          obtain ⟨e', he'P, hce', hmeet⟩ := hex
          obtain ⟨i, hi, he'Si⟩ := Finset.mem_biUnion.mp he'P
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr
            ⟨e', Finset.mem_filter.mpr ⟨he'Si, hce'⟩, Finset.mem_filter.mpr ⟨eS.2, hmeet⟩⟩⟩
        have hStar_uniq : ∀ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j),
            ((Star i).filter (fun e' => c e' = γ)).card ≤ 1 := by
          intro i hi
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have h1P : e₁ ∈ Pref j := Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp h₁).1⟩
          have h2P : e₂ ∈ Pref j := Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp h₂).1⟩
          have hmeet : (e₁ ∩ e₂).Nonempty :=
            ⟨(eR i).1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2⟩⟩
          exact hc e₁ h1P e₂ h2P hne hmeet ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        calc (Finset.univ.filter (fun e : S₀ => γ ∉ t e)).card
            = ((Finset.univ.filter (fun e : S₀ => γ ∉ t e)).image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ ((Finset.univ.filter (fun i : Fin r => i.val < j)).biUnion
                (fun i => ((Star i).filter (fun e' => c e' = γ)).biUnion
                  (fun e' => S₀.filter (fun e => (e' ∩ e).Nonempty)))).card :=
                Finset.card_le_card hBadE_sub
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j),
                (((Star i).filter (fun e' => c e' = γ)).biUnion
                  (fun e' => S₀.filter (fun e => (e' ∩ e).Nonempty))).card := Finset.card_biUnion_le
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j), 2 := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hne : i₀ ≠ i := fun h => by subst h; have := (Finset.mem_filter.mp hi).2; dsimp only [i₀] at this; omega
                calc (((Star i).filter (fun e' => c e' = γ)).biUnion
                        (fun e' => S₀.filter (fun e => (e' ∩ e).Nonempty))).card
                    ≤ ∑ e' ∈ (Star i).filter (fun e' => c e' = γ),
                        (S₀.filter (fun e => (e' ∩ e).Nonempty)).card := Finset.card_biUnion_le
                  _ ≤ ∑ _e' ∈ (Star i).filter (fun e' => c e' = γ), 2 :=
                      Finset.sum_le_sum fun e' he' =>
                        hStar_meet_le2 i₀ i hne e' (Finset.mem_filter.mp he').1
                  _ = ((Star i).filter (fun e' => c e' = γ)).card * 2 := by
                      rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 (hStar_uniq i hi)
                  _ = 2 := by simp
          _ = (Finset.univ.filter (fun i : Fin r => i.val < j)).card * 2 := by
                rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * j := by
                have hcard_lt : (Finset.univ.filter (fun i : Fin r => i.val < j)).card = j := by
                  calc (Finset.univ.filter (fun i : Fin r => i.val < j)).card
                      = (Finset.univ : Finset (Fin j)).card := by
                        apply Finset.card_bij (fun (i : Fin r) (hi : i ∈ Finset.univ.filter (fun i : Fin r => i.val < j)) =>
                          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j))
                        · intro _ _; exact Finset.mem_univ _
                        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
                        · intro k _; exact ⟨⟨k.val, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
                    _ = j := by simp
                rw [hcard_lt, mul_comm]
      obtain ⟨f, hf_inj, hf_mem⟩ := exists_inj_of_nondeg_le t hcard_S₀ hq_ge hL hR
      let c' : Finset (Fin n) → Fin q_cross := fun e =>
        if h : e ∈ S₀ then f ⟨e, h⟩ else c e
      have hPref_succ : Pref (j + 1) = S₀ ∪ Pref j := by
        ext e
        simp only [Pref, S₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hilt, heSi⟩
          by_cases heq : i = i₀
          · exact Or.inl (heq ▸ heSi)
          · have hne : i.val ≠ j := fun h => heq (Fin.ext h)
            exact Or.inr ⟨i, by omega, heSi⟩
        · rintro (heS0 | ⟨i, hilt, heSi⟩)
          · exact ⟨i₀, by dsimp only [i₀]; omega, heS0⟩
          · exact ⟨i, by omega, heSi⟩
      refine ⟨c', fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
      rw [hPref_succ] at h₁ h₂
      rcases Finset.mem_union.mp h₁ with h1S | h1P <;> rcases Finset.mem_union.mp h₂ with h2S | h2P
      · dsimp only [c']; rw [dif_pos h1S, dif_pos h2S]
        exact fun h => hne (Subtype.mk.inj (hf_inj h))
      · have hn2 : e₂ ∉ S₀ := Finset.disjoint_right.mp hS₀_disj h2P
        dsimp only [c']; rw [dif_pos h1S, dif_neg hn2]
        intro heq
        have hdisj := (Finset.mem_filter.mp (hf_mem ⟨e₁, h1S⟩)).2 e₂ h2P heq.symm
        exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
      · have hn1 : e₁ ∉ S₀ := Finset.disjoint_right.mp hS₀_disj h1P
        dsimp only [c']; rw [dif_neg hn1, dif_pos h2S]
        intro heq
        have hdisj := (Finset.mem_filter.mp (hf_mem ⟨e₂, h2S⟩)).2 e₁ h1P heq
        exact Finset.not_disjoint_iff_nonempty_inter.mpr (by rwa [Finset.inter_comm]) hdisj
      · have hn1 : e₁ ∉ S₀ := Finset.disjoint_right.mp hS₀_disj h1P
        have hn2 : e₂ ∉ S₀ := Finset.disjoint_right.mp hS₀_disj h2P
        dsimp only [c']; rw [dif_neg hn1, dif_neg hn2]
        exact hc e₁ h1P e₂ h2P hne hmeet
  obtain ⟨c_cross, hc_cross⟩ := hex_cross r le_rfl
  have hPref_r : Pref r = LU_cross := by
    ext e; simp [Pref, hStar_cov]
  -- Combine injective coloring of LU_R (first r*(r-1)/2 colors) and c_cross (last q_cross colors)
  let eLUR : LU_R ≃ Fin LU_R.card := LU_R.equivFin
  let col : Finset (Fin n) → Fin q := fun e =>
    if hR : e ∈ LU_R then ⟨(eLUR ⟨e, hR⟩).val, by have := (eLUR ⟨e, hR⟩).isLt; dsimp only [q]; omega⟩
    else ⟨r * (r - 1) / 2 + (c_cross e).val, by have := (c_cross e).isLt; dsimp only [q]; omega⟩
  refine ⟨fun A => col A.1, fun A B hne hmeet heq => ?_⟩
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval : (col A.1).val = (col B.1).val := congrArg Fin.val heq
  have hA : A.1 ∈ LU_R ∪ LU_cross := by rw [← hpart_LU]; exact A.2
  have hB : B.1 ∈ LU_R ∪ LU_cross := by rw [← hpart_LU]; exact B.2
  rcases Finset.mem_union.mp hA with hAR | hAC <;> rcases Finset.mem_union.mp hB with hBR | hBC
  · dsimp only [col] at hval; rw [dif_pos hAR, dif_pos hBR] at hval
    have he1 := eLUR.injective (Fin.ext hval)
    exact hAB (Subtype.mk.inj he1)
  · have hnB : B.1 ∉ LU_R := Finset.disjoint_right.mp hdisj_RC hBC
    dsimp only [col] at hval; rw [dif_pos hAR, dif_neg hnB] at hval; dsimp only at hval
    have := (eLUR ⟨A.1, hAR⟩).isLt
    omega
  · have hnA : A.1 ∉ LU_R := Finset.disjoint_right.mp hdisj_RC hAC
    dsimp only [col] at hval; rw [dif_neg hnA, dif_pos hBR] at hval; dsimp only at hval
    have := (eLUR ⟨B.1, hBR⟩).isLt
    omega
  · have hnA : A.1 ∉ LU_R := Finset.disjoint_right.mp hdisj_RC hAC
    have hnB : B.1 ∉ LU_R := Finset.disjoint_right.mp hdisj_RC hBC
    dsimp only [col] at hval; rw [dif_neg hnA, dif_neg hnB] at hval; dsimp only at hval
    exact hc_cross A.1 (hPref_r ▸ hAC) B.1 (hPref_r ▸ hBC) hAB hmeet (Fin.ext (by omega))

/-- Full `LU` coloring with 1 extra color for `a₀`: `1 + r*(r-1)/2 + max s (4*(r-1))`. -/
theorem color_LU_second_block {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a₀ : Finset (Fin n)}
    (ha₀ : a₀ ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    let s := (a₀ ∩ U).card
    let r := U.card - s
    let q := 1 + r * (r - 1) / 2 + max s (4 * (r - 1))
    ∃ c : LU → Fin q,
      ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU s r q
  obtain ⟨c', hc'⟩ := color_LU_erase_second_block L b hb hlin ha₀
  have hqpos : 0 < q := by dsimp only [q]; omega
  let col : LU → Fin q := fun A =>
    if h : A.1 = a₀ then ⟨0, hqpos⟩
    else ⟨1 + (c' ⟨A.1, Finset.mem_erase.mpr ⟨h, A.2⟩⟩).val,
      by
        have hlt : (c' ⟨A.1, Finset.mem_erase.mpr ⟨h, A.2⟩⟩).val < r * (r - 1) / 2 + max s (4 * (r - 1)) :=
          (c' ⟨A.1, Finset.mem_erase.mpr ⟨h, A.2⟩⟩).isLt
        dsimp only [q]; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval : (col A).val = (col B).val := congrArg Fin.val heq
  by_cases hA : A.1 = a₀ <;> by_cases hB : B.1 = a₀
  · exact hAB (hA.trans hB.symm)
  · dsimp only [col] at hval; rw [dif_pos hA, dif_neg hB] at hval; dsimp only at hval; omega
  · dsimp only [col] at hval; rw [dif_neg hA, dif_pos hB] at hval; dsimp only at hval; omega
  · dsimp only [col] at hval; rw [dif_neg hA, dif_neg hB] at hval; dsimp only at hval
    exact hc' ⟨A.1, Finset.mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, Finset.mem_erase.mpr ⟨hB, B.2⟩⟩
      (fun h => hAB (Subtype.mk.inj h)) hmeet (Fin.ext (by omega))

/-- Corollary: if `6 ≤ u` and `∃ a₀ ∈ LU, u - 2 ≤ (a₀ ∩ U).card`, then `LU` is `u`-colorable! -/
theorem color_LU_almost_spanning_U {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu6 : 6 ≤ (Finset.univ \ b).card)
    {a₀ : Finset (Fin n)}
    (ha₀ : a₀ ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hbig : (Finset.univ \ b).card - 2 ≤ (a₀ ∩ (Finset.univ \ b)).card) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin U.card,
      ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU
  have hs_le : (a₀ ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  have hu6' : 6 ≤ U.card := hu6
  have hbig' : U.card - 2 ≤ (a₀ ∩ U).card := hbig
  by_cases hfull : (a₀ ∩ U).card = U.card
  · -- r = 0: every block in LU equals a₀!
    have hLU_eq : LU = {a₀} := by
      ext e; simp only [Finset.mem_singleton]
      constructor
      · intro he
        by_contra hne
        have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).2
        have ha₀L : a₀ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha₀).1).2
        have hUa₀ : U ⊆ a₀ := by
          have : a₀ ∩ U = U := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact this ▸ Finset.inter_subset_left
        have hsub : e ∩ U ⊆ e ∩ a₀ := Finset.inter_subset_inter_left hUa₀
        have h2 := (Finset.mem_filter.mp he).2
        have hle1 := hlin e heL a₀ ha₀L hne
        have := Finset.card_le_card hsub
        omega
      · rintro rfl; exact ha₀
    refine ⟨fun _ => ⟨0, by omega⟩, fun A B hne _ => ?_⟩
    have hA : A.1 = a₀ := Finset.mem_singleton.mp (hLU_eq ▸ A.2)
    have hB : B.1 = a₀ := Finset.mem_singleton.mp (hLU_eq ▸ B.2)
    exact (hne (Subtype.ext (hA.trans hB.symm))).elim
  · -- r = 1 or r = 2: 1 + r*(r-1)/2 + max s (4*(r-1)) = U.card!
    obtain ⟨c, hc⟩ := color_LU_second_block L b hb hlin ha₀
    have hq_le : 1 + (U.card - (a₀ ∩ U).card) * ((U.card - (a₀ ∩ U).card) - 1) / 2 +
        max (a₀ ∩ U).card (4 * ((U.card - (a₀ ∩ U).card) - 1)) ≤ U.card := by
      have hr : U.card - (a₀ ∩ U).card = 1 ∨ U.card - (a₀ ∩ U).card = 2 := by omega
      rcases hr with hr1 | hr2
      · rw [hr1]; simp; omega
      · rw [hr2]; simp; omega
    exact ⟨fun A => ⟨(c A).val, lt_of_lt_of_le (c A).isLt hq_le⟩,
      fun A B hne hmeet heq => hc A B hne hmeet (Fin.ext (by simpa using congrArg Fin.val heq))⟩

end E19SecondBlockHall

namespace E19LargeBlockR2

/-- Extend any proper `k`-coloring of `LU` with `k ≤ |b|` and `1 ≤ u ≤ |b|` to an `n`-coloring of `L`. -/
theorem color_of_k_le_b {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcU : ∃ cU : ↑((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkb : k ≤ b.card)
    (hu1 : 1 ≤ (Finset.univ \ b).card)
    (hub : (Finset.univ \ b).card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨cU, hcU_prop⟩ := hcU
  by_cases hlt : k + 1 ≤ b.card
  · refine E19AsympBlock.color_of_small_outside L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim) ?_ hlt
    exact ⟨fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩, fun A B hne hmeet =>
      hcU_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet⟩
  · have hk : k = b.card := by omega
    have hbu : b.card + (Finset.univ \ b).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    let cU' : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅) → Fin k :=
      fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩
    have hcU'_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU' A ≠ cU' B := fun A B hne hmeet =>
      hcU_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
    obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
      E19SmallOutsidePlus.exists_matchings_eq L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
        (fun _ h => (Finset.notMem_empty _ h).elim) cU' hcU'_prop hk hu1 hub
    exact E19DeWerra.assemble_b_coloring L b hb hsize hlin ∅ (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
      cU' hcU'_prop (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R

/-- Extend any proper `k`-coloring of `LU` with `k ≤ |b| + 1`, `3 ≤ u ≤ |b|`, and
`(u - 1)^2 ≤ (u - 3) * |b|` to an `n`-coloring of `L`. -/
theorem color_of_k_le_b_add_one {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcU : ∃ cU : ↑((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkb1 : k ≤ b.card + 1)
    (hu3 : 3 ≤ (Finset.univ \ b).card)
    (hub : (Finset.univ \ b).card ≤ b.card)
    (hquad : ((Finset.univ \ b).card - 1) * ((Finset.univ \ b).card - 1) ≤
      ((Finset.univ \ b).card - 3) * b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨cU, hcU_prop⟩ := hcU
  obtain ⟨k', cU', hk'le, hcU'_prop, hsurj⟩ :=
    E19SmallOutsidePlus.shrink_to_surjective (fun A B => (A.1 ∩ B.1).Nonempty) cU hcU_prop
  by_cases hle : k' ≤ b.card
  · exact color_of_k_le_b L b hb hsize hlin hcov ⟨cU', hcU'_prop⟩ hle (by omega) hub
  · have hk' : k' = b.card + 1 := by omega
    have hbu : b.card + (Finset.univ \ b).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    let cU'' : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅) → Fin k' :=
      fun A => cU' ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩
    have hcU''_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU'' A ≠ cU'' B := fun A B hne hmeet =>
      hcU'_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
    have hsurj'' : ∀ c : Fin k', ∃ A, cU'' A = c := fun c => by
      obtain ⟨A, hA⟩ := hsurj c
      exact ⟨⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, Finset.notMem_empty _⟩⟩, hA⟩
    obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
      E19SmallOutsidePlus.exists_matchings_plus1 L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
        (fun _ h => (Finset.notMem_empty _ h).elim) cU'' hcU''_prop hsurj'' hk' hu3 hub hquad
    exact E19DeWerra.assemble_b_coloring L b hb hsize hlin ∅ (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
      cU'' hcU''_prop (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R

lemma quad_of_u7_b_ge_u_add2 {u b : ℕ} (hu : 7 ≤ u) (hb : u + 2 ≤ b) :
    (u - 1) * (u - 1) ≤ (u - 3) * b := by
  rcases Nat.exists_eq_add_of_le hu with ⟨m, rfl⟩
  have h1 : 7 + m - 1 = m + 6 := by omega
  have h2 : 7 + m - 3 = m + 4 := by omega
  rw [h1, h2]
  nlinarith

end E19LargeBlockR2

namespace E19MultiTier

open Finset
open scoped Classical

/- ## Section 1: Gale–Shapley Stable Matching (Kernel of Bipartite Line Graph) -/

theorem exists_bipartite_kernel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset (α × β))
    (rankA : α → β → ℕ) (rankB : β → α → ℕ)
    (hinjA : ∀ a b₁ b₂, (a, b₁) ∈ H → (a, b₂) ∈ H → rankA a b₁ = rankA a b₂ → b₁ = b₂)
    (hinjB : ∀ b a₁ a₂, (a₁, b) ∈ H → (a₂, b) ∈ H → rankB b a₁ = rankB b a₂ → a₁ = a₂) :
    ∃ M ⊆ H,
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e ∈ H \ M,
        (∃ e' ∈ M, e'.1 = e.1 ∧ rankA e.1 e'.2 < rankA e.1 e.2) ∨
        (∃ e' ∈ M, e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1)) := by
  let prop : Finset (α × β) → Finset (α × β) := fun R =>
    (H \ R).filter (fun e => ∀ e' ∈ H \ R, e'.1 = e.1 → rankA e.1 e.2 ≤ rankA e.1 e'.2)
  let acc : Finset (α × β) → Finset (α × β) := fun R =>
    (prop R).filter (fun e => ∀ e' ∈ prop R, e'.2 = e.2 → rankB e.2 e.1 ≤ rankB e.2 e'.1)
  have hprop_sub : ∀ R, prop R ⊆ H \ R := fun R => Finset.filter_subset _ _
  have hacc_sub : ∀ R, acc R ⊆ prop R := fun R => Finset.filter_subset _ _
  have hprop_injA : ∀ R, ∀ e₁ ∈ prop R, ∀ e₂ ∈ prop R, e₁.1 = e₂.1 → e₁ = e₂ := by
    intro R e₁ h₁ e₂ h₂ hfst
    have h₁' := Finset.mem_filter.mp h₁
    have h₂' := Finset.mem_filter.mp h₂
    have hle1 := h₁'.2 e₂ h₂'.1 hfst.symm
    have hle2 := h₂'.2 e₁ h₁'.1 hfst
    rw [← hfst] at hle2
    have h1H : (e₁.1, e₁.2) ∈ H := (Finset.mem_sdiff.mp h₁'.1).1
    have h2H : (e₁.1, e₂.2) ∈ H := by
      rw [hfst]; exact (Finset.mem_sdiff.mp h₂'.1).1
    have hsnd : e₁.2 = e₂.2 := hinjA e₁.1 e₁.2 e₂.2 h1H h2H (le_antisymm hle1 hle2)
    exact Prod.ext hfst hsnd
  have hacc_injB : ∀ R, ∀ e₁ ∈ acc R, ∀ e₂ ∈ acc R, e₁.2 = e₂.2 → e₁ = e₂ := by
    intro R e₁ h₁ e₂ h₂ hsnd
    have h₁' := Finset.mem_filter.mp h₁
    have h₂' := Finset.mem_filter.mp h₂
    have hle1 := h₁'.2 e₂ h₂'.1 hsnd.symm
    have hle2 := h₂'.2 e₁ h₁'.1 hsnd
    rw [← hsnd] at hle2
    have h1H : (e₁.1, e₁.2) ∈ H := (Finset.mem_sdiff.mp (hprop_sub R h₁'.1)).1
    have h2H : (e₂.1, e₁.2) ∈ H := by
      rw [hsnd]; exact (Finset.mem_sdiff.mp (hprop_sub R h₂'.1)).1
    have hfst : e₁.1 = e₂.1 := hinjB e₁.2 e₁.1 e₂.1 h1H h2H (le_antisymm hle1 hle2)
    exact Prod.ext hfst hsnd
  have hex_prop : ∀ R, ∀ e ∈ H \ R, ∃ e' ∈ prop R, e'.1 = e.1 ∧ rankA e.1 e'.2 ≤ rankA e.1 e.2 := by
    intro R e he
    let S := (H \ R).filter (fun x => x.1 = e.1)
    have hne : S.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    obtain ⟨m, hmS, hmmin⟩ := Finset.exists_min_image S (fun x => rankA e.1 x.2) hne
    have hm' := Finset.mem_filter.mp hmS
    refine ⟨m, Finset.mem_filter.mpr ⟨hm'.1, ?_⟩, hm'.2, ?_⟩
    · intro x hx hxf
      rw [hm'.2]
      exact hmmin x (Finset.mem_filter.mpr ⟨hx, hxf.trans hm'.2⟩)
    · exact hmmin e (Finset.mem_filter.mpr ⟨he, rfl⟩)
  have hex_acc : ∀ R, ∀ e ∈ prop R, ∃ e' ∈ acc R, e'.2 = e.2 ∧ rankB e.2 e'.1 ≤ rankB e.2 e.1 := by
    intro R e he
    let S := (prop R).filter (fun x => x.2 = e.2)
    have hne : S.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    obtain ⟨m, hmS, hmmin⟩ := Finset.exists_min_image S (fun x => rankB e.2 x.1) hne
    have hm' := Finset.mem_filter.mp hmS
    refine ⟨m, Finset.mem_filter.mpr ⟨hm'.1, ?_⟩, hm'.2, ?_⟩
    · intro x hx hxs
      rw [hm'.2]
      exact hmmin x (Finset.mem_filter.mpr ⟨hx, hxs.trans hm'.2⟩)
    · exact hmmin e (Finset.mem_filter.mpr ⟨he, rfl⟩)
  suffices hrec : ∀ k : ℕ, ∀ R ⊆ H, (H \ R).card ≤ k →
      (∀ e ∈ R, ∃ e' ∈ prop R, e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1) →
      ∃ M ⊆ H,
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
        (∀ e ∈ H \ M,
          (∃ e' ∈ M, e'.1 = e.1 ∧ rankA e.1 e'.2 < rankA e.1 e.2) ∨
          (∃ e' ∈ M, e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1)) by
    exact hrec H.card ∅ (Finset.empty_subset _) (by simp) (fun _ h => (Finset.notMem_empty _ h).elim)
  intro k
  induction k with
  | zero =>
    intro R hRH hcard hinv
    have hHR_emp : H \ R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hHR_eq : H = R := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hHR_emp) hRH
    refine ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
    intro e he
    have heR : e ∈ R := hHR_eq ▸ (Finset.mem_sdiff.mp he).1
    obtain ⟨e', he', _, _⟩ := hinv e heR
    have : e' ∈ H \ R := hprop_sub R he'
    rw [hHR_emp] at this
    exact (Finset.notMem_empty _ this).elim
  | succ k ih =>
    intro R hRH hcard hinv
    by_cases hdone : (prop R \ acc R).Nonempty
    · let R' := R ∪ (prop R \ acc R)
      have hR'sub : R' ⊆ H := Finset.union_subset hRH
        (fun e he => (Finset.mem_sdiff.mp (hprop_sub R (Finset.mem_sdiff.mp he).1)).1)
      have hHR'_sub : H \ R' ⊆ H \ R := fun e he => by
        rw [Finset.mem_sdiff] at he ⊢
        exact ⟨he.1, fun h => he.2 (Finset.mem_union_left _ h)⟩
      have hHR'_ssub : H \ R' ⊂ H \ R := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hHR'_sub, ?_⟩
        intro heq
        obtain ⟨x, hx⟩ := hdone
        have hxHR : x ∈ H \ R := hprop_sub R (Finset.mem_sdiff.mp hx).1
        rw [← heq] at hxHR
        exact (Finset.mem_sdiff.mp hxHR).2 (Finset.mem_union_right _ hx)
      have hcard' : (H \ R').card ≤ k := by
        have := Finset.card_lt_card hHR'_ssub
        omega
      have hacc_in_prop' : acc R ⊆ prop R' := by
        intro e he
        have heP : e ∈ prop R := hacc_sub R he
        have heHR : e ∈ H \ R := hprop_sub R heP
        have heHR' : e ∈ H \ R' := by
          rw [Finset.mem_sdiff]
          refine ⟨(Finset.mem_sdiff.mp heHR).1, ?_⟩
          intro hmem
          rcases Finset.mem_union.mp hmem with hR | hdiff
          · exact (Finset.mem_sdiff.mp heHR).2 hR
          · exact (Finset.mem_sdiff.mp hdiff).2 he
        exact Finset.mem_filter.mpr ⟨heHR', fun e' he' hfst =>
          (Finset.mem_filter.mp heP).2 e' (hHR'_sub he') hfst⟩
      have hinv' : ∀ e ∈ R', ∃ e' ∈ prop R', e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1 := by
        intro e he
        rcases Finset.mem_union.mp he with heR | heDiff
        · obtain ⟨e₁, he₁P, he₁s, he₁lt⟩ := hinv e heR
          obtain ⟨e₂, he₂A, he₂s, he₂le⟩ := hex_acc R e₁ he₁P
          refine ⟨e₂, hacc_in_prop' he₂A, he₂s.trans he₁s, ?_⟩
          rw [he₁s] at he₂le
          exact lt_of_le_of_lt he₂le he₁lt
        · have heP : e ∈ prop R := (Finset.mem_sdiff.mp heDiff).1
          have heNA : e ∉ acc R := (Finset.mem_sdiff.mp heDiff).2
          obtain ⟨e₂, he₂A, he₂s, he₂le⟩ := hex_acc R e heP
          refine ⟨e₂, hacc_in_prop' he₂A, he₂s, ?_⟩
          have hne : e₂ ≠ e := fun h => heNA (h ▸ he₂A)
          have hfst_ne : e₂.1 ≠ e.1 := fun h => hne (Prod.ext h he₂s)
          have heH : (e.1, e.2) ∈ H := (Finset.mem_sdiff.mp (hprop_sub R heP)).1
          have he₂H : (e₂.1, e.2) ∈ H := by
            rw [← he₂s]; exact (Finset.mem_sdiff.mp (hprop_sub R (hacc_sub R he₂A))).1
          have hneq : rankB e.2 e₂.1 ≠ rankB e.2 e.1 := fun h =>
            hfst_ne (hinjB e.2 e₂.1 e.1 he₂H heH h)
          omega
      exact ih R' hR'sub hcard' hinv'
    · have hEq : acc R = prop R := by
        refine Finset.Subset.antisymm (hacc_sub R) ?_
        intro e he
        by_contra hna
        exact hdone ⟨e, Finset.mem_sdiff.mpr ⟨he, hna⟩⟩
      refine ⟨acc R, fun e he => (Finset.mem_sdiff.mp (hprop_sub R (hacc_sub R he))).1, ?_, ?_⟩
      · intro e₁ h₁ e₂ h₂ hne
        exact ⟨fun h => hne (hprop_injA R e₁ (hacc_sub R h₁) e₂ (hacc_sub R h₂) h),
          fun h => hne (hacc_injB R e₁ h₁ e₂ h₂ h)⟩
      · intro e he
        have heH : e ∈ H := (Finset.mem_sdiff.mp he).1
        have heNA : e ∉ acc R := (Finset.mem_sdiff.mp he).2
        by_cases heR : e ∈ R
        · right
          obtain ⟨e', he'P, he's, he'lt⟩ := hinv e heR
          exact ⟨e', hEq ▸ he'P, he's, he'lt⟩
        · left
          obtain ⟨e', he'P, he'f, he'le⟩ := hex_prop R e (Finset.mem_sdiff.mpr ⟨heH, heR⟩)
          have he'A : e' ∈ acc R := hEq ▸ he'P
          have hne : e' ≠ e := fun h => heNA (h ▸ he'A)
          have hsnd_ne : e'.2 ≠ e.2 := fun h => hne (Prod.ext he'f h)
          have he'H : (e.1, e'.2) ∈ H := by
            rw [← he'f]; exact (Finset.mem_sdiff.mp (hprop_sub R he'P)).1
          have hneq : rankA e.1 e'.2 ≠ rankA e.1 e.2 := fun h =>
            hsnd_ne (hinjA e.1 e'.2 e.2 he'H heH h)
          exact ⟨e', he'A, he'f, by omega⟩

/- ## Section 2: Galvin List Edge-Coloring Lemma -/

theorem galvin_list_edge_coloring {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (G : Finset (α × β))
    (L : α × β → Finset γ)
    (rankA : α → β → ℕ) (rankB : β → α → ℕ)
    (hinjA : ∀ a b₁ b₂, (a, b₁) ∈ G → (a, b₂) ∈ G → rankA a b₁ = rankA a b₂ → b₁ = b₂)
    (hinjB : ∀ b a₁ a₂, (a₁, b) ∈ G → (a₂, b) ∈ G → rankB b a₁ = rankB b a₂ → a₁ = a₂)
    (hdeg : ∀ e ∈ G,
      (G.filter (fun e' => e'.1 = e.1 ∧ rankA e.1 e'.2 < rankA e.1 e.2)).card +
      (G.filter (fun e' => e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1)).card < (L e).card) :
    ∃ f : G → γ,
      (∀ e : G, f e ∈ L e.1) ∧
      (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂) := by
  suffices hrec : ∀ k : ℕ, ∀ (G : Finset (α × β)) (L : α × β → Finset γ), G.card ≤ k →
      (∀ a b₁ b₂, (a, b₁) ∈ G → (a, b₂) ∈ G → rankA a b₁ = rankA a b₂ → b₁ = b₂) →
      (∀ b a₁ a₂, (a₁, b) ∈ G → (a₂, b) ∈ G → rankB b a₁ = rankB b a₂ → a₁ = a₂) →
      (∀ e ∈ G,
        (G.filter (fun e' => e'.1 = e.1 ∧ rankA e.1 e'.2 < rankA e.1 e.2)).card +
        (G.filter (fun e' => e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1)).card < (L e).card) →
      ∃ f : G → γ,
        (∀ e : G, f e ∈ L e.1) ∧
        (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂) by
    exact hrec G.card G L le_rfl hinjA hinjB hdeg
  intro k
  induction k with
  | zero =>
    intro G L hcard _ _ _
    have hG : G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hG
    exact ⟨fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim⟩
  | succ k ih =>
    intro G L hcard hinjA hinjB hdeg
    by_cases hG : G.Nonempty
    · obtain ⟨e₀, he₀⟩ := hG
      have hL₀ : (L e₀).Nonempty := Finset.card_pos.mp (by have := hdeg e₀ he₀; omega)
      obtain ⟨c, hc⟩ := hL₀
      let H := G.filter (fun e => c ∈ L e)
      have hHG : H ⊆ G := Finset.filter_subset _ _
      have he₀H : e₀ ∈ H := Finset.mem_filter.mpr ⟨he₀, hc⟩
      obtain ⟨M, hMH, hMmatch, hMker⟩ := exists_bipartite_kernel H rankA rankB
        (fun a b₁ b₂ h1 h2 => hinjA a b₁ b₂ (hHG h1) (hHG h2))
        (fun b a₁ a₂ h1 h2 => hinjB b a₁ a₂ (hHG h1) (hHG h2))
      have hMG : M ⊆ G := hMH.trans hHG
      have hMne : M.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have he₀M : e₀ ∈ H \ M := Finset.mem_sdiff.mpr ⟨he₀H, by simp [hemp]⟩
        rcases hMker e₀ he₀M with ⟨e', he', _, _⟩ | ⟨e', he', _, _⟩
        · rw [hemp] at he'; exact Finset.notMem_empty _ he'
        · rw [hemp] at he'; exact Finset.notMem_empty _ he'
      let G' := G \ M
      let L' : α × β → Finset γ := fun e => (L e).erase c
      have hG'sub : G' ⊆ G := Finset.sdiff_subset
      have hcard' : G'.card ≤ k := by
        have hlt : G'.card < G.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hG'sub, fun heq => by
            obtain ⟨m, hm⟩ := hMne
            have hmG' : m ∈ G' := heq.symm ▸ hMG hm
            exact (Finset.mem_sdiff.mp hmG').2 hm⟩)
        omega
      have hdeg' : ∀ e ∈ G',
          (G'.filter (fun e' => e'.1 = e.1 ∧ rankA e.1 e'.2 < rankA e.1 e.2)).card +
          (G'.filter (fun e' => e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1)).card < (L' e).card := by
        intro e he
        have heG : e ∈ G := (Finset.mem_sdiff.mp he).1
        have heNM : e ∉ M := (Finset.mem_sdiff.mp he).2
        have hd := hdeg e heG
        have hAsub : G'.filter (fun e' => e'.1 = e.1 ∧ rankA e.1 e'.2 < rankA e.1 e.2) ⊆
            G.filter (fun e' => e'.1 = e.1 ∧ rankA e.1 e'.2 < rankA e.1 e.2) :=
          Finset.filter_subset_filter _ hG'sub
        have hBsub : G'.filter (fun e' => e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1) ⊆
            G.filter (fun e' => e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1) :=
          Finset.filter_subset_filter _ hG'sub
        have hAle := Finset.card_le_card hAsub
        have hBle := Finset.card_le_card hBsub
        by_cases hcL : c ∈ L e
        · have heHM : e ∈ H \ M := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨heG, hcL⟩, heNM⟩
          have hL'card : (L' e).card = (L e).card - 1 := Finset.card_erase_of_mem hcL
          rcases hMker e heHM with ⟨e', he'M, he'1, he'lt⟩ | ⟨e', he'M, he'2, he'lt⟩
          · have hAlt : (G'.filter (fun x => x.1 = e.1 ∧ rankA e.1 x.2 < rankA e.1 e.2)).card <
                (G.filter (fun x => x.1 = e.1 ∧ rankA e.1 x.2 < rankA e.1 e.2)).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAsub, fun heq => ?_⟩)
              have hmem : e' ∈ G.filter (fun x => x.1 = e.1 ∧ rankA e.1 x.2 < rankA e.1 e.2) :=
                Finset.mem_filter.mpr ⟨hMG he'M, he'1, he'lt⟩
              rw [← heq] at hmem
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 he'M
            omega
          · have hBlt : (G'.filter (fun x => x.2 = e.2 ∧ rankB e.2 x.1 < rankB e.2 e.1)).card <
                (G.filter (fun x => x.2 = e.2 ∧ rankB e.2 x.1 < rankB e.2 e.1)).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun heq => ?_⟩)
              have hmem : e' ∈ G.filter (fun x => x.2 = e.2 ∧ rankB e.2 x.1 < rankB e.2 e.1) :=
                Finset.mem_filter.mpr ⟨hMG he'M, he'2, he'lt⟩
              rw [← heq] at hmem
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 he'M
            omega
        · have hL'eq : L' e = L e := Finset.erase_eq_of_notMem hcL
          rw [hL'eq]; omega
      obtain ⟨f', hf'L, hf'prop⟩ := ih G' L' hcard'
        (fun a b₁ b₂ h1 h2 => hinjA a b₁ b₂ (hG'sub h1) (hG'sub h2))
        (fun b a₁ a₂ h1 h2 => hinjB b a₁ a₂ (hG'sub h1) (hG'sub h2))
        hdeg'
      refine ⟨fun e => if h : e.1 ∈ M then c else f' ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩, ?_, ?_⟩
      · intro e
        by_cases h : e.1 ∈ M
        · simp only [dif_pos h]
          exact (Finset.mem_filter.mp (hMH h)).2
        · simp only [dif_neg h]
          exact Finset.mem_of_mem_erase (hf'L ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩)
      · intro e₁ e₂ hne hshare
        by_cases h1 : e₁.1 ∈ M <;> by_cases h2 : e₂.1 ∈ M
        · exfalso
          have hne' : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
          have hm := hMmatch e₁.1 h1 e₂.1 h2 hne'
          rcases hshare with h | h
          · exact hm.1 h
          · exact hm.2 h
        · simp only [dif_pos h1, dif_neg h2]
          intro heq
          have hmem := hf'L ⟨e₂.1, Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩⟩
          exact (Finset.mem_erase.mp hmem).1 heq.symm
        · simp only [dif_neg h1, dif_pos h2]
          intro heq
          have hmem := hf'L ⟨e₁.1, Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩⟩
          exact (Finset.mem_erase.mp hmem).1 heq
        · simp only [dif_neg h1, dif_neg h2]
          exact hf'prop ⟨e₁.1, Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩⟩
            ⟨e₂.1, Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩⟩
            (fun h => hne (Subtype.ext (congrArg (fun x : G' => x.1) h))) hshare
    · rw [Finset.not_nonempty_iff_eq_empty] at hG
      subst hG
      exact ⟨fun e => (Finset.notMem_empty _ e.2).elim,
        fun e => (Finset.notMem_empty _ e.2).elim,
        fun e => (Finset.notMem_empty _ e.2).elim⟩

/- ## Section 3: Multi-Tier König Peeling + Galvin List Edge-Coloring -/

lemma peel_top_layers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m : ℕ) (hm : 1 ≤ m)
    (hkonig : ∀ (H : Finset (α × β)) (d : ℕ), 1 ≤ d →
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ d) →
      (∀ b, (H.filter (fun e => e.2 = b)).card ≤ d) →
      ∃ c : α × β → Fin d,
        ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) :
    ∀ t : ℕ, ∀ (G : Finset (α × β)),
      (∀ a, (G.filter (fun e => e.1 = a)).card ≤ m) →
      (∀ b, (G.filter (fun e => e.2 = b)).card ≤ (m - 1) + t) →
      ∃ H_low ⊆ G, ∃ κ_top : α × β → ℕ,
        (∀ a, (H_low.filter (fun e => e.1 = a)).card ≤ m) ∧
        (∀ b, (H_low.filter (fun e => e.2 = b)).card ≤ m - 1) ∧
        (∀ e ∈ G \ H_low, m ≤ κ_top e ∧ κ_top e ≤ (G.filter (fun e' => e'.2 = e.2)).card) ∧
        (∀ e₁ ∈ G \ H_low, ∀ e₂ ∈ G \ H_low, e₁ ≠ e₂ →
          (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → κ_top e₁ ≠ κ_top e₂) := by
  intro t
  induction t with
  | zero =>
    intro G hdegA hdegB
    refine ⟨G, Finset.Subset.refl _, fun _ => 0, hdegA, fun b => by have := hdegB b; omega, ?_, ?_⟩
    · intro e he; simp at he
    · intro e₁ h₁; simp at h₁
  | succ t ih =>
    intro G hdegA hdegB
    let j := m + t
    have hj_eq : (m - 1) + (t + 1) = j := by omega
    obtain ⟨κ₀, hκ₀⟩ := hkonig G j (by omega)
      (fun a => (hdegA a).trans (by omega))
      (fun b => (hdegB b).trans (by omega))
    let c0 : Fin j := ⟨0, by omega⟩
    let M := G.filter (fun e => κ₀ e = c0 ∧ (G.filter (fun e' => e'.2 = e.2)).card = j)
    let G' := G \ M
    have hM_sub : M ⊆ G := Finset.filter_subset _ _
    have hG'_sub : G' ⊆ G := Finset.sdiff_subset
    have hdegA' : ∀ a, (G'.filter (fun e => e.1 = a)).card ≤ m := fun a =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hG'_sub)).trans (hdegA a)
    have hdegB' : ∀ b, (G'.filter (fun e => e.2 = b)).card ≤ (m - 1) + t := by
      intro b
      by_cases hfull : (G.filter (fun e => e.2 = b)).card = j
      · let Sb := G.filter (fun e => e.2 = b)
        have hinj : Set.InjOn κ₀ (Sb : Set (α × β)) := by
          intro e₁ h₁ e₂ h₂ heq
          by_contra hne
          have h₁' := Finset.mem_filter.mp h₁
          have h₂' := Finset.mem_filter.mp h₂
          exact hκ₀ e₁ h₁'.1 e₂ h₂'.1 hne (Or.inr (h₁'.2.trans h₂'.2.symm)) heq
        have himg : (Sb.image κ₀).card = j := by
          rw [Finset.card_image_of_injOn hinj]; exact hfull
        have huniv : Sb.image κ₀ = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [himg, Fintype.card_fin])
        have hc0_mem : c0 ∈ Sb.image κ₀ := by rw [huniv]; exact Finset.mem_univ _
        obtain ⟨e₀, he₀Sb, he₀c⟩ := Finset.mem_image.mp hc0_mem
        have he₀' := Finset.mem_filter.mp he₀Sb
        have he₀M : e₀ ∈ M := Finset.mem_filter.mpr ⟨he₀'.1, he₀c, he₀'.2.symm ▸ hfull⟩
        have hlt : (G'.filter (fun e => e.2 = b)).card < Sb.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset_filter _ hG'_sub, fun heq => ?_⟩)
          have hmem : e₀ ∈ G'.filter (fun e => e.2 = b) := heq.symm ▸ he₀Sb
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 he₀M
        have hSb : Sb.card = j := hfull
        omega
      · have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.2 = b) hG'_sub)
        have h2 := hdegB b
        omega
    obtain ⟨H_low, hHsub, κ_top', hHA, hHB, hHbd, hHprop⟩ := ih G' hdegA' hdegB'
    let κ_top : α × β → ℕ := fun e => if e ∈ M then j else κ_top' e
    refine ⟨H_low, hHsub.trans hG'_sub, κ_top, hHA, hHB, ?_, ?_⟩
    · intro e he
      dsimp only [κ_top]
      by_cases heM : e ∈ M
      · rw [if_pos heM]
        have := (Finset.mem_filter.mp heM).2.2
        omega
      · rw [if_neg heM]
        have heG'H : e ∈ G' \ H_low :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1, heM⟩, (Finset.mem_sdiff.mp he).2⟩
        have hbd := hHbd e heG'H
        have hle := Finset.card_le_card (Finset.filter_subset_filter (fun e' : α × β => e'.2 = e.2) hG'_sub)
        omega
    · intro e₁ h₁ e₂ h₂ hne hshare
      dsimp only [κ_top]
      by_cases h1M : e₁ ∈ M <;> by_cases h2M : e₂ ∈ M
      · rw [if_pos h1M, if_pos h2M]
        exfalso
        have h1' := Finset.mem_filter.mp h1M
        have h2' := Finset.mem_filter.mp h2M
        exact hκ₀ e₁ h1'.1 e₂ h2'.1 hne hshare (h1'.2.1.trans h2'.2.1.symm)
      · rw [if_pos h1M, if_neg h2M]
        have he2G'H : e₂ ∈ G' \ H_low :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h₂).1, h2M⟩, (Finset.mem_sdiff.mp h₂).2⟩
        have hbd2 := (hHbd e₂ he2G'H).2
        have hdeg2 := hdegB' e₂.2
        omega
      · rw [if_neg h1M, if_pos h2M]
        have he1G'H : e₁ ∈ G' \ H_low :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h₁).1, h1M⟩, (Finset.mem_sdiff.mp h₁).2⟩
        have hbd1 := (hHbd e₁ he1G'H).2
        have hdeg1 := hdegB' e₁.2
        omega
      · rw [if_neg h1M, if_neg h2M]
        have he1G'H : e₁ ∈ G' \ H_low :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h₁).1, h1M⟩, (Finset.mem_sdiff.mp h₁).2⟩
        have he2G'H : e₂ ∈ G' \ H_low :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h₂).1, h2M⟩, (Finset.mem_sdiff.mp h₂).2⟩
        exact hHprop e₁ he1G'H e₂ he2G'H hne hshare

/-- Multi-tier König + Galvin list edge-coloring: handles ARBITRARY right degrees `deg_G(b)` with
exact threshold `max m (deg_G(b) + 1) - 1_{a ∈ Bact}` for every `m : ℕ`. -/
theorem galvin_multitier_list_coloring {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (G : Finset (α × β)) (m : ℕ)
    (Bact : Finset α)
    (hdegA : ∀ a, (G.filter (fun e => e.1 = a)).card ≤ m)
    (hdegA_act : ∀ a ∈ Bact, (G.filter (fun e => e.1 = a)).card + 1 ≤ m)
    (L : α × β → Finset γ)
    (hL : ∀ e ∈ G,
      (if e.1 ∈ Bact then max m ((G.filter (fun e' => e'.2 = e.2)).card + 1) - 1
       else max m ((G.filter (fun e' => e'.2 = e.2)).card + 1)) ≤ (L e).card)
    (hkonig : ∀ (H : Finset (α × β)) (d : ℕ), 1 ≤ d →
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ d) →
      (∀ b, (H.filter (fun e => e.2 = b)).card ≤ d) →
      ∃ c : α × β → Fin d,
        ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) :
    ∃ f : G → γ,
      (∀ e : G, f e ∈ L e.1) ∧
      (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hGemp : G = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hpos : 1 ≤ (G.filter (fun e' => e'.1 = e.1)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      have := hdegA e.1; omega
    subst hGemp
    exact ⟨fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim⟩
  have hm1 : 1 ≤ m := by omega
  have hdegB_triv : ∀ b, (G.filter (fun e => e.2 = b)).card ≤ (m - 1) + G.card := fun b =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
  obtain ⟨H_low, hH_sub, κ_top, hHA, hHB, hHbd, hHprop⟩ :=
    peel_top_layers m hm1 hkonig G.card G hdegA hdegB_triv
  -- Peel one bottom layer M_bot from H_low covering A-vertices of H_low-degree m (none in Bact)
  obtain ⟨κ₁, hκ₁⟩ := hkonig H_low m hm1 hHA (fun b => (hHB b).trans (by omega))
  let cBot : Fin m := ⟨0, by omega⟩
  let M_bot := H_low.filter (fun e => κ₁ e = cBot ∧ (H_low.filter (fun e' => e'.1 = e.1)).card = m)
  let G_mid := H_low \ M_bot
  have hMbot_H : M_bot ⊆ H_low := Finset.filter_subset _ _
  have hGmid_H : G_mid ⊆ H_low := Finset.sdiff_subset
  have hMbot_not_act : ∀ e ∈ M_bot, e.1 ∉ Bact := by
    intro e he hact
    have hdegm := (Finset.mem_filter.mp he).2.2
    have hle := Finset.card_le_card (Finset.filter_subset_filter (fun e' : α × β => e'.1 = e.1) hH_sub)
    have hlt := hdegA_act e.1 hact
    omega
  have hdegA_mid : ∀ a, (G_mid.filter (fun e => e.1 = a)).card ≤ m - 1 := by
    intro a
    by_cases hfull : (H_low.filter (fun e => e.1 = a)).card = m
    · let Sa := H_low.filter (fun e => e.1 = a)
      have hinj : Set.InjOn κ₁ (Sa : Set (α × β)) := by
        intro e₁ h₁ e₂ h₂ heq
        by_contra hne
        have h₁' := Finset.mem_filter.mp h₁
        have h₂' := Finset.mem_filter.mp h₂
        exact hκ₁ e₁ h₁'.1 e₂ h₂'.1 hne (Or.inl (h₁'.2.trans h₂'.2.symm)) heq
      have himg : (Sa.image κ₁).card = m := by
        rw [Finset.card_image_of_injOn hinj]; exact hfull
      have huniv : Sa.image κ₁ = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [himg, Fintype.card_fin])
      have hcBot_mem : cBot ∈ Sa.image κ₁ := by rw [huniv]; exact Finset.mem_univ _
      obtain ⟨e₀, he₀Sa, he₀c⟩ := Finset.mem_image.mp hcBot_mem
      have he₀' := Finset.mem_filter.mp he₀Sa
      have he₀M : e₀ ∈ M_bot := Finset.mem_filter.mpr ⟨he₀'.1, he₀c, he₀'.2.symm ▸ hfull⟩
      have hlt : (G_mid.filter (fun e => e.1 = a)).card < Sa.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset_filter _ hGmid_H, fun heq => ?_⟩)
        have hmem : e₀ ∈ G_mid.filter (fun e => e.1 = a) := heq.symm ▸ he₀Sa
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 he₀M
      have hSa : Sa.card = m := hfull
      omega
    · have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.1 = a) hGmid_H)
      have h2 := hHA a
      omega
  have hdegB_mid : ∀ b, (G_mid.filter (fun e => e.2 = b)).card ≤ m - 1 := fun b =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hGmid_H)).trans (hHB b)
  -- Color G_mid with {1, ..., m - 1} (vacuous if m = 1)
  have hex_mid : ∃ κ_mid : α × β → ℕ,
      (∀ e ∈ G_mid, 1 ≤ κ_mid e ∧ κ_mid e ≤ m - 1) ∧
      (∀ e₁ ∈ G_mid, ∀ e₂ ∈ G_mid, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → κ_mid e₁ ≠ κ_mid e₂) := by
    by_cases hm2 : 2 ≤ m
    · obtain ⟨κ₂, hκ₂⟩ := hkonig G_mid (m - 1) (by omega) hdegA_mid hdegB_mid
      refine ⟨fun e => (κ₂ e).val + 1, ?_, ?_⟩
      · intro e _; dsimp only; have hlt := (κ₂ e).isLt; omega
      · intro e₁ h₁ e₂ h₂ hne hshare heq
        dsimp only at heq
        exact hκ₂ e₁ h₁ e₂ h₂ hne hshare (Fin.ext (by omega))
    · have hmid_emp : G_mid = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hpos : 1 ≤ (G_mid.filter (fun e' => e'.1 = e.1)).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
        have := hdegA_mid e.1; omega
      exact ⟨fun _ => 0, fun e he => by rw [hmid_emp] at he; exact (Finset.notMem_empty _ he).elim,
        fun e₁ h₁ => by rw [hmid_emp] at h₁; exact (Finset.notMem_empty _ h₁).elim⟩
  obtain ⟨κ_mid, hκmid_bd, hκmid_prop⟩ := hex_mid
  -- Assemble full proper coloring κ : α × β → ℕ
  let κ : α × β → ℕ := fun e =>
    if e ∈ M_bot then 0
    else if e ∈ G_mid then κ_mid e
    else κ_top e
  have hκ_le_degB : ∀ e ∈ G, κ e ≤ max (m - 1) (G.filter (fun e' => e'.2 = e.2)).card := by
    intro e he
    dsimp only [κ]
    by_cases h1 : e ∈ M_bot
    · rw [if_pos h1]; exact Nat.zero_le _
    · rw [if_neg h1]
      by_cases h2 : e ∈ G_mid
      · rw [if_pos h2]; exact (hκmid_bd e h2).2.trans (le_max_left _ _)
      · rw [if_neg h2]
        have heTop : e ∈ G \ H_low := Finset.mem_sdiff.mpr ⟨he, fun hH => h2 (Finset.mem_sdiff.mpr ⟨hH, h1⟩)⟩
        exact (hHbd e heTop).2.trans (le_max_right _ _)
  let Kmax := max (m - 1) G.card
  have hκ_le_Kmax : ∀ e ∈ G, κ e ≤ Kmax := fun e he =>
    (hκ_le_degB e he).trans (max_le_max_left _ (Finset.card_le_card (Finset.filter_subset _ _)))
  have hκ_act : ∀ e ∈ G, e.1 ∈ Bact → 1 ≤ κ e := by
    intro e he hact
    dsimp only [κ]
    have hnb : e ∉ M_bot := fun h => hMbot_not_act e h hact
    rw [if_neg hnb]
    by_cases h2 : e ∈ G_mid
    · rw [if_pos h2]; exact (hκmid_bd e h2).1
    · rw [if_neg h2]
      have heTop : e ∈ G \ H_low := Finset.mem_sdiff.mpr ⟨he, fun hH => h2 (Finset.mem_sdiff.mpr ⟨hH, hnb⟩)⟩
      have := (hHbd e heTop).1; omega
  have hκ_proper : ∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → κ e₁ ≠ κ e₂ := by
    intro e₁ he₁ e₂ he₂ hne hshare
    dsimp only [κ]
    by_cases hb1 : e₁ ∈ M_bot <;> by_cases hb2 : e₂ ∈ M_bot
    · exfalso
      have h1 := Finset.mem_filter.mp hb1
      have h2 := Finset.mem_filter.mp hb2
      exact hκ₁ e₁ h1.1 e₂ h2.1 hne hshare (h1.2.1.trans h2.2.1.symm)
    · rw [if_pos hb1, if_neg hb2]
      by_cases hm2 : e₂ ∈ G_mid
      · rw [if_pos hm2]; have := (hκmid_bd e₂ hm2).1; omega
      · rw [if_neg hm2]
        have h2Top : e₂ ∈ G \ H_low := Finset.mem_sdiff.mpr ⟨he₂, fun hH => hm2 (Finset.mem_sdiff.mpr ⟨hH, hb2⟩)⟩
        have := (hHbd e₂ h2Top).1; omega
    · rw [if_neg hb1, if_pos hb2]
      by_cases hm1 : e₁ ∈ G_mid
      · rw [if_pos hm1]; have := (hκmid_bd e₁ hm1).1; omega
      · rw [if_neg hm1]
        have h1Top : e₁ ∈ G \ H_low := Finset.mem_sdiff.mpr ⟨he₁, fun hH => hm1 (Finset.mem_sdiff.mpr ⟨hH, hb1⟩)⟩
        have := (hHbd e₁ h1Top).1; omega
    · rw [if_neg hb1, if_neg hb2]
      by_cases hm1 : e₁ ∈ G_mid <;> by_cases hm2 : e₂ ∈ G_mid
      · rw [if_pos hm1, if_pos hm2]; exact hκmid_prop e₁ hm1 e₂ hm2 hne hshare
      · rw [if_pos hm1, if_neg hm2]
        have h2Top : e₂ ∈ G \ H_low := Finset.mem_sdiff.mpr ⟨he₂, fun hH => hm2 (Finset.mem_sdiff.mpr ⟨hH, hb2⟩)⟩
        have := (hκmid_bd e₁ hm1).2; have := (hHbd e₂ h2Top).1; omega
      · rw [if_neg hm1, if_pos hm2]
        have h1Top : e₁ ∈ G \ H_low := Finset.mem_sdiff.mpr ⟨he₁, fun hH => hm1 (Finset.mem_sdiff.mpr ⟨hH, hb1⟩)⟩
        have := (hHbd e₁ h1Top).1; have := (hκmid_bd e₂ hm2).2; omega
      · rw [if_neg hm1, if_neg hm2]
        have h1Top : e₁ ∈ G \ H_low := Finset.mem_sdiff.mpr ⟨he₁, fun hH => hm1 (Finset.mem_sdiff.mpr ⟨hH, hb1⟩)⟩
        have h2Top : e₂ ∈ G \ H_low := Finset.mem_sdiff.mpr ⟨he₂, fun hH => hm2 (Finset.mem_sdiff.mpr ⟨hH, hb2⟩)⟩
        exact hHprop e₁ h1Top e₂ h2Top hne hshare
  -- Apply Galvin's list coloring lemma with rankA (a, b) = κ (a, b), rankB (b, a) = Kmax - κ (a, b)
  let rankA : α → β → ℕ := fun a b => κ (a, b)
  let rankB : β → α → ℕ := fun b a => Kmax - κ (a, b)
  refine galvin_list_edge_coloring G L rankA rankB ?_ ?_ ?_
  · intro a b₁ b₂ h1 h2 heq
    by_contra hne
    exact hκ_proper (a, b₁) h1 (a, b₂) h2 (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) heq
  · intro b a₁ a₂ h1 h2 heq
    by_contra hne
    have hle1 := hκ_le_Kmax (a₁, b) h1
    have hle2 := hκ_le_Kmax (a₂, b) h2
    exact hκ_proper (a₁, b) h1 (a₂, b) h2 (fun h => hne (congrArg Prod.fst h)) (Or.inr rfl) (by
      dsimp only [rankB] at heq; omega)
  · intro e he
    let SA := G.filter (fun e' => e'.1 = e.1 ∧ rankA e.1 e'.2 < rankA e.1 e.2)
    let SB := G.filter (fun e' => e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1)
    let degBe := (G.filter (fun e' => e'.2 = e.2)).card
    let My := max (m - 1) degBe
    have hinjSA : Set.InjOn κ (SA : Set (α × β)) := by
      intro e₁ h₁ e₂ h₂ heq
      by_contra hne
      have h₁' := Finset.mem_filter.mp h₁
      have h₂' := Finset.mem_filter.mp h₂
      exact hκ_proper e₁ h₁'.1 e₂ h₂'.1 hne (Or.inl (h₁'.2.1.trans h₂'.2.1.symm)) heq
    have hinjSB : Set.InjOn κ (SB : Set (α × β)) := by
      intro e₁ h₁ e₂ h₂ heq
      by_contra hne
      have h₁' := Finset.mem_filter.mp h₁
      have h₂' := Finset.mem_filter.mp h₂
      exact hκ_proper e₁ h₁'.1 e₂ h₂'.1 hne (Or.inr (h₁'.2.1.trans h₂'.2.1.symm)) heq
    have hSA_card : SA.card = (SA.image κ).card := (Finset.card_image_of_injOn hinjSA).symm
    have hSB_card : SB.card = (SB.image κ).card := (Finset.card_image_of_injOn hinjSB).symm
    have hSA_le_all : SA.card ≤ κ e := by
      rw [hSA_card]
      calc (SA.image κ).card ≤ (Finset.range (κ e)).card := by
            refine Finset.card_le_card fun c hc => ?_
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hc
            have h' := Finset.mem_filter.mp he'
            have hlt : κ e' < κ e := by
              have h1 := h'.2.2; dsimp only [rankA] at h1
              have heq' : (e.1, e'.2) = e' := Prod.ext h'.2.1.symm rfl
              rw [heq'] at h1; exact h1
            exact Finset.mem_range.mpr hlt
        _ = κ e := Finset.card_range _
    have hSA_le_act : e.1 ∈ Bact → SA.card ≤ κ e - 1 := by
      intro hact
      rw [hSA_card]
      calc (SA.image κ).card ≤ (Finset.Ico 1 (κ e)).card := by
            refine Finset.card_le_card fun c hc => ?_
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hc
            have h' := Finset.mem_filter.mp he'
            have hlt : κ e' < κ e := by
              have h1 := h'.2.2; dsimp only [rankA] at h1
              have heq' : (e.1, e'.2) = e' := Prod.ext h'.2.1.symm rfl
              rw [heq'] at h1; exact h1
            have hge1 : 1 ≤ κ e' := hκ_act e' h'.1 (h'.2.1.symm ▸ hact)
            exact Finset.mem_Ico.mpr ⟨hge1, hlt⟩
        _ = κ e - 1 := Nat.card_Ico 1 (κ e)
    have hSB_le : SB.card ≤ My - κ e := by
      rw [hSB_card]
      calc (SB.image κ).card ≤ (Finset.Ioc (κ e) My).card := by
            refine Finset.card_le_card fun c hc => ?_
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hc
            have h' := Finset.mem_filter.mp he'
            have hle1 := hκ_le_Kmax e he
            have hle2 := hκ_le_Kmax e' h'.1
            have hgt : κ e < κ e' := by
              have h1 := h'.2.2; dsimp only [rankB] at h1
              have heq' : (e'.1, e.2) = e' := Prod.ext rfl h'.2.1.symm
              have heq1 : (e.1, e.2) = e := Prod.mk.eta
              rw [heq', heq1] at h1; omega
            have hleMy : κ e' ≤ My := by
              have hle' := hκ_le_degB e' h'.1
              rw [h'.2.1] at hle'; exact hle'
            exact Finset.mem_Ioc.mpr ⟨hgt, hleMy⟩
        _ = My - κ e := Nat.card_Ioc (κ e) My
    have hκe_le : κ e ≤ My := hκ_le_degB e he
    have hLe := hL e he
    have hMy_succ : My + 1 = max m (degBe + 1) := by dsimp only [My]; omega
    change SA.card + SB.card < (L e).card
    by_cases hact : e.1 ∈ Bact
    · rw [if_pos hact] at hLe
      have h1 := hSA_le_act hact
      have hge1 := hκ_act e he hact
      have hposA : 1 ≤ (G.filter (fun e' => e'.1 = e.1)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      have hm2 : 2 ≤ m := by have := hdegA_act e.1 hact; omega
      have hMy1 : 1 ≤ My := by dsimp only [My]; omega
      omega
    · rw [if_neg hact] at hLe
      omega

/- ## Section 4: Matching `I₀ ⊆ LU₀` Covering All Full-`LU₀`-Degree Vertices in `U` -/

theorem exists_matching_cover_W {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (_hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (_hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hLUb_ne : ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty) :
    ∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ Finset.univ \ b,
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2) := by
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU₀ := LU.filter (fun e => Disjoint e b)
  have hdeg_le : ∀ y ∈ U, (LU₀.filter (fun e => y ∈ e)).card ≤ U.card - 1 := by
    intro y hy
    let Sy := LU₀.filter (fun e => y ∈ e)
    have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
      intro e₁ h₁ e₂ h₂ hne
      change Disjoint ((e₁ ∩ U).erase y) ((e₂ ∩ U).erase y)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h₁' := Finset.mem_filter.mp h₁
      have h₂' := Finset.mem_filter.mp h₂
      have he₁L : e₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₁'.1).1).1
      have he₂L : e₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₂'.1).1).1
      have hz1' := Finset.mem_erase.mp hz1
      have hz2' := Finset.mem_erase.mp hz2
      have hsub : ({y, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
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
    have hlo : Sy.card ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := by
      calc Sy.card = ∑ _e ∈ Sy, 1 := by simp
        _ ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := by
            refine Finset.sum_le_sum fun e he => ?_
            have h' := Finset.mem_filter.mp he
            have h2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp h'.1).1).2
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨h'.2, hy⟩)]
            omega
    calc Sy.card ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := hlo
      _ = (Sy.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (U.erase y).card := Finset.card_le_card hsub
      _ = U.card - 1 := Finset.card_erase_of_mem hy
  have hfull_pair : ∀ y ∈ U, (LU₀.filter (fun e => y ∈ e)).card = U.card - 1 →
      ∀ z ∈ U, z ≠ y → ({y, z} : Finset (Fin n)) ∈ LU₀ := by
    intro y hy hdeg z hz hzy
    let Sy := LU₀.filter (fun e => y ∈ e)
    have hpw : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
      intro e₁ h₁ e₂ h₂ hne
      change Disjoint ((e₁ ∩ U).erase y) ((e₂ ∩ U).erase y)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h₁' := Finset.mem_filter.mp h₁
      have h₂' := Finset.mem_filter.mp h₂
      have he₁L : e₁ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₁'.1).1).1
      have he₂L : e₂ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp h₂'.1).1).1
      have hw1' := Finset.mem_erase.mp hw1
      have hw2' := Finset.mem_erase.mp hw2
      have hsub : ({y, w} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h₁'.2, h₂'.2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1'.2).1, (Finset.mem_inter.mp hw2'.2).1⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hw1'.1.symm] at h2
      have := hlin e₁ he₁L e₂ he₂L hne; omega
    have hsub : Sy.biUnion (fun e => (e ∩ U).erase y) ⊆ U.erase y := by
      intro w hw
      obtain ⟨e, _, hwe⟩ := Finset.mem_biUnion.mp hw
      have h' := Finset.mem_erase.mp hwe
      exact Finset.mem_erase.mpr ⟨h'.1, (Finset.mem_inter.mp h'.2).2⟩
    have hterm_ge1 : ∀ e ∈ Sy, 1 ≤ ((e ∩ U).erase y).card := fun e he => by
      have h' := Finset.mem_filter.mp he
      have h2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp h'.1).1).2
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨h'.2, hy⟩)]; omega
    have hsum_eq : ∑ e ∈ Sy, ((e ∩ U).erase y).card = U.card - 1 := by
      have h1 : Sy.card ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := by
        calc Sy.card = ∑ _e ∈ Sy, 1 := by simp
          _ ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := Finset.sum_le_sum hterm_ge1
      have h2 : ∑ e ∈ Sy, ((e ∩ U).erase y).card ≤ (U.erase y).card := by
        rw [← Finset.card_biUnion hpw]; exact Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hy] at h2
      have hSy : Sy.card = U.card - 1 := hdeg
      omega
    have hbiUnion_eq : Sy.biUnion (fun e => (e ∩ U).erase y) = U.erase y :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_biUnion hpw, hsum_eq, Finset.card_erase_of_mem hy])
    have hz_mem : z ∈ Sy.biUnion (fun e => (e ∩ U).erase y) := by
      rw [hbiUnion_eq]; exact Finset.mem_erase.mpr ⟨hzy, hz⟩
    obtain ⟨e, heSy, hze⟩ := Finset.mem_biUnion.mp hz_mem
    have hall1 : ((e ∩ U).erase y).card = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ ((e ∩ U).erase y).card := by have := hterm_ge1 e heSy; omega
      have hsplit := Finset.add_sum_erase Sy (fun x => ((x ∩ U).erase y).card) heSy
      have hrest : (Sy.erase e).card ≤ ∑ x ∈ Sy.erase e, ((x ∩ U).erase y).card := by
        calc (Sy.erase e).card = ∑ _x ∈ Sy.erase e, 1 := by simp
          _ ≤ ∑ x ∈ Sy.erase e, ((x ∩ U).erase y).card :=
              Finset.sum_le_sum fun x hx => hterm_ge1 x (Finset.mem_of_mem_erase hx)
      have her := Finset.card_erase_add_one heSy
      have hSy : Sy.card = U.card - 1 := hdeg
      omega
    have heLU₀ : e ∈ LU₀ := (Finset.mem_filter.mp heSy).1
    have heDisj : Disjoint e b := (Finset.mem_filter.mp heLU₀).2
    have heSubU : e ⊆ U := fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
      fun hwb => Finset.disjoint_left.mp heDisj hw hwb⟩
    have heInter : e ∩ U = e := Finset.inter_eq_left.mpr heSubU
    have hy_e : y ∈ e := (Finset.mem_filter.mp heSy).2
    have hz_e : z ∈ e := (Finset.mem_inter.mp (Finset.mem_erase.mp hze).2).1
    have he_card2 : e.card = 2 := by
      rw [heInter, Finset.card_erase_of_mem hy_e] at hall1
      have := hsize e (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp heLU₀).1).1)
      omega
    have hpair_eq : ({y, z} : Finset (Fin n)) = e := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hzy.symm, he_card2])
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hy_e
      · exact hz_e
    exact hpair_eq.symm ▸ heLU₀
  let W := U.filter (fun y => (LU₀.filter (fun e => y ∈ e)).card = U.card - 1)
  obtain ⟨a₀, ha₀LU, ⟨x₀, hx₀⟩⟩ := hLUb_ne
  have ha₀_inter2 : 2 ≤ (a₀ ∩ U).card := (Finset.mem_filter.mp ha₀LU).2
  obtain ⟨z₀, hz₀, z₁, hz₁, hz₀₁⟩ := Finset.one_lt_card.mp (by omega : 1 < (a₀ ∩ U).card)
  have hz₀U : z₀ ∈ U := (Finset.mem_inter.mp hz₀).2
  have hz₁U : z₁ ∈ U := (Finset.mem_inter.mp hz₁).2
  have hz₀_not_W : z₀ ∉ W := by
    intro hz₀W
    have hpair := hfull_pair z₀ hz₀U (Finset.mem_filter.mp hz₀W).2 z₁ hz₁U hz₀₁.symm
    have hpairL : ({z₀, z₁} : Finset (Fin n)) ∈ L :=
      Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hpair).1).1
    have ha₀L : a₀ ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha₀LU).1
    have hpair_eq : ({z₀, z₁} : Finset (Fin n)) = a₀ := by
      by_contra hne
      have hsub : ({z₀, z₁} : Finset (Fin n)) ⊆ ({z₀, z₁} : Finset (Fin n)) ∩ a₀ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by simp, (Finset.mem_inter.mp hz₀).1⟩
        · exact Finset.mem_inter.mpr ⟨by simp, (Finset.mem_inter.mp hz₁).1⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hz₀₁] at h2
      have := hlin _ hpairL a₀ ha₀L hne; omega
    have hdisj : Disjoint a₀ b := hpair_eq ▸ (Finset.mem_filter.mp hpair).2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx₀).1 (Finset.mem_inter.mp hx₀).2
  let eW : Fin W.card ≃ W := W.equivFin.symm
  let m := W.card / 2
  let pairsEven : Finset (Finset (Fin n)) :=
    (Finset.range m).image (fun j =>
      if h : 2 * j + 1 < W.card then
        ({(eW ⟨2 * j, by omega⟩).1, (eW ⟨2 * j + 1, h⟩).1} : Finset (Fin n))
      else ∅)
  let pairOdd : Finset (Finset (Fin n)) :=
    if h : W.card % 2 = 1 then
      {({(eW ⟨2 * m, by omega⟩).1, z₀} : Finset (Fin n))}
    else ∅
  let I₀ := pairsEven ∪ pairOdd
  have hI₀_LU₀ : I₀ ⊆ LU₀ := by
    intro e he
    rcases Finset.mem_union.mp he with heE | heO
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp heE
      have hj' : j < m := Finset.mem_range.mp hj
      have hlt : 2 * j + 1 < W.card := by omega
      rw [dif_pos hlt]
      have h1W := (eW ⟨2 * j, by omega⟩).2
      have h2W := (eW ⟨2 * j + 1, hlt⟩).2
      have hne : (eW ⟨2 * j + 1, hlt⟩).1 ≠ (eW ⟨2 * j, by omega⟩).1 := fun h => by
        have hval := congrArg Fin.val (eW.injective (Subtype.ext h)); dsimp only at hval; omega
      exact hfull_pair _ (Finset.mem_filter.mp h1W).1 (Finset.mem_filter.mp h1W).2
        _ (Finset.mem_filter.mp h2W).1 hne
    · dsimp only [pairOdd] at heO
      split_ifs at heO with hodd
      · rw [Finset.mem_singleton] at heO; subst heO
        have h1W := (eW ⟨2 * m, by omega⟩).2
        have hne : z₀ ≠ (eW ⟨2 * m, by omega⟩).1 := fun h => hz₀_not_W (h ▸ h1W)
        exact hfull_pair _ (Finset.mem_filter.mp h1W).1 (Finset.mem_filter.mp h1W).2 z₀ hz₀U hne
      · exact (Finset.notMem_empty _ heO).elim
  have hI₀_pw : ∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_union.mp he₁ with h1E | h1O <;> rcases Finset.mem_union.mp he₂ with h2E | h2O
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp h1E
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp h2E
      have h1lt : 2 * j₁ + 1 < W.card := by have := Finset.mem_range.mp hj₁; omega
      have h2lt : 2 * j₂ + 1 < W.card := by have := Finset.mem_range.mp hj₂; omega
      rw [dif_pos h1lt] at hw1 hne
      rw [dif_pos h2lt] at hw2 hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · have hv := congrArg Fin.val (eW.injective (Subtype.ext h)); dsimp only at hv; omega
      · have hv := congrArg Fin.val (eW.injective (Subtype.ext h)); dsimp only at hv; omega
      · have hv := congrArg Fin.val (eW.injective (Subtype.ext h)); dsimp only at hv; omega
      · have hv := congrArg Fin.val (eW.injective (Subtype.ext h)); dsimp only at hv; omega
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp h1E
      have h1lt : 2 * j₁ + 1 < W.card := by have := Finset.mem_range.mp hj₁; omega
      rw [dif_pos h1lt] at hw1
      dsimp only [pairOdd] at h2O
      split_ifs at h2O with hodd
      · rw [Finset.mem_singleton] at h2O; subst h2O
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · have hv := congrArg Fin.val (eW.injective (Subtype.ext h)); dsimp only at hv; omega
        · exact hz₀_not_W (h ▸ (eW ⟨2 * j₁, by omega⟩).2)
        · have hv := congrArg Fin.val (eW.injective (Subtype.ext h)); dsimp only at hv; omega
        · exact hz₀_not_W (h ▸ (eW ⟨2 * j₁ + 1, h1lt⟩).2)
      · exact (Finset.notMem_empty _ h2O).elim
    · obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp h2E
      have h2lt : 2 * j₂ + 1 < W.card := by have := Finset.mem_range.mp hj₂; omega
      rw [dif_pos h2lt] at hw2
      dsimp only [pairOdd] at h1O
      split_ifs at h1O with hodd
      · rw [Finset.mem_singleton] at h1O; subst h1O
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · have hv := congrArg Fin.val (eW.injective (Subtype.ext h)); dsimp only at hv; omega
        · have hv := congrArg Fin.val (eW.injective (Subtype.ext h)); dsimp only at hv; omega
        · exact hz₀_not_W (h.symm ▸ (eW ⟨2 * j₂, by omega⟩).2)
        · exact hz₀_not_W (h.symm ▸ (eW ⟨2 * j₂ + 1, h2lt⟩).2)
      · exact (Finset.notMem_empty _ h1O).elim
    · dsimp only [pairOdd] at h1O h2O
      split_ifs at h1O h2O with hodd
      · rw [Finset.mem_singleton] at h1O h2O; exact hne (h1O.trans h2O.symm)
      · exact (Finset.notMem_empty _ h1O).elim
  refine ⟨I₀, hI₀_LU₀.trans (Finset.filter_subset _ _),
    fun e he => (Finset.mem_filter.mp (hI₀_LU₀ he)).2, hI₀_pw, ?_⟩
  intro y hy
  have hfilter_eq : ((LU \ I₀).filter (fun e => Disjoint e b ∧ y ∈ e)) =
      (LU₀.filter (fun e => y ∈ e)) \ (I₀.filter (fun e => y ∈ e)) := by
    ext e
    simp only [LU₀, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hfilter_eq]
  by_cases hyW : y ∈ W
  · have hcov_y : ∃ e ∈ I₀, y ∈ e := by
      obtain ⟨i, hi⟩ : ∃ i : Fin W.card, (eW i).1 = y :=
        ⟨W.equivFin ⟨y, hyW⟩, congrArg Subtype.val (W.equivFin.symm_apply_apply ⟨y, hyW⟩)⟩
      by_cases hlt : i.val < 2 * m
      · refine ⟨({(eW ⟨2 * (i.val / 2), by omega⟩).1, (eW ⟨2 * (i.val / 2) + 1, by omega⟩).1} : Finset (Fin n)),
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i.val / 2, Finset.mem_range.mpr (by omega),
            by rw [dif_pos (by omega)]⟩), ?_⟩
        by_cases hev : i.val % 2 = 0
        · have h0 : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (show i.val = 2 * (i.val / 2) by omega)
          have hy_eq : y = (eW ⟨2 * (i.val / 2), by omega⟩).1 :=
            hi.symm.trans (congrArg (fun k => (eW k).1) h0)
          rw [hy_eq]; exact Finset.mem_insert_self _ _
        · have h1 : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (show i.val = 2 * (i.val / 2) + 1 by omega)
          have hy_eq : y = (eW ⟨2 * (i.val / 2) + 1, by omega⟩).1 :=
            hi.symm.trans (congrArg (fun k => (eW k).1) h1)
          rw [hy_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · have hodd : W.card % 2 = 1 := by have := i.isLt; omega
        refine ⟨({(eW ⟨2 * m, by omega⟩).1, z₀} : Finset (Fin n)),
          Finset.mem_union_right _ (by dsimp only [pairOdd]; rw [dif_pos hodd]; exact Finset.mem_singleton_self _), ?_⟩
        have h0 : i = ⟨2 * m, by omega⟩ := Fin.ext (show i.val = 2 * m by have := i.isLt; omega)
        have hy_eq : y = (eW ⟨2 * m, by omega⟩).1 :=
          hi.symm.trans (congrArg (fun k => (eW k).1) h0)
        rw [hy_eq]; exact Finset.mem_insert_self _ _
    obtain ⟨e, heI, hye⟩ := hcov_y
    have hlt : ((LU₀.filter (fun x => y ∈ x)) \ (I₀.filter (fun x => y ∈ x))).card <
        (LU₀.filter (fun x => y ∈ x)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
      have hmem : e ∈ LU₀.filter (fun x => y ∈ x) := Finset.mem_filter.mpr ⟨hI₀_LU₀ heI, hye⟩
      rw [← heq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨heI, hye⟩)
    have hdegW := (Finset.mem_filter.mp hyW).2
    change _ ≤ U.card - 2
    omega
  · have hle := hdeg_le y hy
    have hne : (LU₀.filter (fun e => y ∈ e)).card ≠ U.card - 1 := fun h =>
      hyW (Finset.mem_filter.mpr ⟨hy, h⟩)
    have hsub := Finset.card_le_card (Finset.sdiff_subset (s := LU₀.filter (fun e => y ∈ e))
      (t := I₀.filter (fun e => y ∈ e)))
    change _ ≤ U.card - 2
    omega

/- ## Section 5: Unconditional `B_{≥2}`-Gap Closure for Arbitrary `D_b` -/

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
    calc 2 * Sx.card = ∑ _a ∈ Sx, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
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
          have hle := hlin a haL b hb hab
          have hpos := Finset.card_pos.mpr ha'.2.2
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
    have haLU := (Finset.mem_filter.mp haTy).1
    have hya : y ∈ a := (Finset.mem_filter.mp haTy).2.1
    have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp haLU).1
    have ha2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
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
      · exact Finset.mem_inter.mpr ⟨by simp, hya⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (hne_bU p.1 hxb)] at h2
    have := hlin _ hpairL a haL hne; omega
  have hunion_eq : Gx ∪ Ty.biUnion (fun a => a ∩ b) = b := by
    refine Finset.Subset.antisymm ?_ ?_
    · refine Finset.union_subset ?_ ?_
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      · intro x hx
        obtain ⟨_, _, hx2⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_inter.mp hx2).2
    · intro x hxb
      obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_bU x hxb)
      have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hye)
      by_cases heU2 : 2 ≤ (e ∩ U).card
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, heU2⟩,
          hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩
      · have hble1 : (e ∩ b).card ≤ 1 := hlin e heL b hb heb
        have hsum : (e ∩ b).card + (e ∩ U).card = e.card := by
          have hd : Disjoint (e ∩ b) (e ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
            Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
          have hu : (e ∩ b) ∪ (e ∩ U) = e := by
            ext z; simp only [U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
            tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hsub : ({x, y} : Finset (Fin n)) ⊆ e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have he2 : 2 ≤ e.card := (Finset.card_pair (hne_bU x hxb)).symm ▸ Finset.card_le_card hsub
        have heq : ({x, y} : Finset (Fin n)) = e :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (hne_bU x hxb)]; omega)
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, heq.symm ▸ heL⟩, rfl⟩
  have hcard := congrArg Finset.card hunion_eq
  rw [Finset.card_union_of_disjoint hdisj, hGx_card, hTy_card] at hcard
  exact hcard

/-- Unconditional `B_{≥2}`-gap closure for ARBITRARY `D_b`:
given König and any `(n - 1)`-coloring of `LU \ I₀`, every large-block complete linear space
(`n ≤ 2 * |b|`, `LU_b` nonempty) is `n`-colorable whenever every `y ∈ U` satisfies
`deg_{G[B_{≥2}, U]}(y) ≤ (|b| - m₁) + 1_{d_y = 0}`, where `m₁ = |U|` if `B₀` is nonempty else `|U| - 1`. -/
theorem color_of_Bge2_le_gap {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hLUb_ne : ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty)
    (hgap :
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
      let m₁ := if B₀.Nonempty then U.card else U.card - 1
      let Bge2 := b.filter (fun x => 2 ≤ (LU.filter (fun a => x ∈ a)).card)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      let Gge2 := G.filter (fun p => p.1 ∈ Bge2)
      ∀ y ∈ U, (Gge2.filter (fun p => p.2 = y)).card ≤
        (b.card - m₁) + (if (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0))
    (hcU_all : ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkonig : ∀ (H : Finset (Fin n × Fin n)) (d : ℕ), 1 ≤ d →
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ d) →
      (∀ b, (H.filter (fun e => e.2 = b)).card ≤ d) →
      ∃ c : Fin n × Fin n → Fin d,
        ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let B₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  let m₁ := if B₀.Nonempty then u else u - 1
  let Bge2 := b.filter (fun x => 2 ≤ (LU.filter (fun a => x ∈ a)).card)
  let Ble1 := b \ Bge2
  let B₁ := Ble1 \ B₀
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have hu2 : 2 ≤ u := by
    obtain ⟨a, ha, _⟩ := hLUb_ne
    have h1 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp ha).2
    have h2 : (a ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [u]; omega
  have hm1_le_b : m₁ ≤ b.card := by dsimp only [m₁]; split_ifs <;> omega
  have hn_pos : 1 ≤ n := by omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  -- Step 1: Matching I₀ ⊆ LU₀ covering W
  obtain ⟨I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hI₀_deg⟩ :=
    exists_matching_cover_W L b hb hsize hlin hcov hLUb_ne
  let LU' := LU \ I₀
  obtain ⟨cU, hcU⟩ := hcU_all I₀ hI₀_sub
  -- Step 2: Build G, Gge2, Gle1, and initial forbidden color sets
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let Gge2 : Finset (Fin n × Fin n) := G.filter (fun p => p.1 ∈ Bge2)
  let Gle1 : Finset (Fin n × Fin n) := G \ Gge2
  have hGge2_sub : Gge2 ⊆ G := Finset.filter_subset _ _
  have hGle1_sub : Gle1 ⊆ G := Finset.sdiff_subset
  let forbAt : Fin n → Finset (Fin (n - 1)) := fun v =>
    (LU'.attach.filter (fun A => v ∈ A.1)).image cU
  let List0 : Fin n × Fin n → Finset (Fin (n - 1)) := fun p =>
    Finset.univ \ (forbAt p.1 ∪ forbAt p.2)
  have hforb_le : ∀ v, (forbAt v).card ≤ (LU'.filter (fun a => v ∈ a)).card := by
    intro v
    calc (forbAt v).card ≤ (LU'.attach.filter (fun A => v ∈ A.1)).card := Finset.card_image_le
      _ = (LU'.filter (fun a => v ∈ a)).card := by
          apply Finset.card_bij (fun A _ => A.1)
          · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
          · intro A₁ _ A₂ _ h; exact Subtype.ext h
          · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
  have hforb_x_le : ∀ x ∈ b, (forbAt x).card ≤ (LU.filter (fun a => x ∈ a)).card := fun x _ =>
    (hforb_le x).trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
  have hforb_x_zero : ∀ x ∈ B₀, (forbAt x).card = 0 := by
    intro x hx
    have hall := (Finset.mem_filter.mp hx).2
    have hemp : LU'.filter (fun a => x ∈ a) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      exact hall a (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2
    have := hforb_le x; rw [hemp, Finset.card_empty] at this; omega
  have hforb_x_le1 : ∀ x ∈ Ble1, (forbAt x).card ≤ 1 := by
    intro x hx
    have hxb : x ∈ b := (Finset.mem_sdiff.mp hx).1
    have hnot2 : x ∉ Bge2 := (Finset.mem_sdiff.mp hx).2
    have hlt2 : (LU.filter (fun a => x ∈ a)).card ≤ 1 := by
      by_contra hge
      exact hnot2 (Finset.mem_filter.mpr ⟨hxb, by omega⟩)
    exact (hforb_x_le x hxb).trans hlt2
  have hforb_y_all : ∀ y ∈ U, (forbAt y).card ≤ u - 1 := by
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
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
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
    have hlo : Sy.card ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := by
      calc Sy.card = ∑ _e ∈ Sy, 1 := by simp
        _ ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := by
            refine Finset.sum_le_sum fun e he => ?_
            have h' := Finset.mem_filter.mp he
            have h2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp h'.1).2
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨h'.2, hy⟩)]; omega
    calc Sy.card ≤ ∑ e ∈ Sy, ((e ∩ U).erase y).card := hlo
      _ = (Sy.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (U.erase y).card := Finset.card_le_card hsub
      _ = u - 1 := Finset.card_erase_of_mem hy
  have hforb_y_dy0 : ∀ y ∈ U, (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 →
      (forbAt y).card ≤ u - 2 := by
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
  have hList0_ge : ∀ p ∈ G, (n - 1) - (forbAt p.1).card - (forbAt p.2).card ≤ (List0 p).card := by
    intro p _
    have h1 : (List0 p).card = (n - 1) - (forbAt p.1 ∪ forbAt p.2).card := by
      dsimp only [List0]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : (forbAt p.1 ∪ forbAt p.2).card ≤ (forbAt p.1).card + (forbAt p.2).card :=
      Finset.card_union_le _ _
    omega
  -- Step 3: Phase 1 — color Gge2^T ⊆ U × Bge2 using galvin_multitier_list_coloring with m₂ = b.card - m₁ + 1
  let Gge2T : Finset (Fin n × Fin n) := Gge2.image Prod.swap
  let m₂ := (b.card - m₁) + 1
  have hswap_in : ∀ q : Fin n × Fin n, q ∈ Gge2T ↔ q.swap ∈ Gge2 := by
    intro q
    simp only [Gge2T, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa using hp
    · intro h; exact ⟨q.swap, h, by simp⟩
  have hdeg_T1 : ∀ y, (Gge2T.filter (fun q => q.1 = y)).card = (Gge2.filter (fun p => p.2 = y)).card := by
    intro y
    apply Finset.card_bij (fun q _ => q.swap)
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(hswap_in q).mp hq'.1, hq'.2⟩
    · intro q₁ _ q₂ _ h; exact Prod.swap_injective h
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨(hswap_in p.swap).mpr (by simpa using hp'.1), hp'.2⟩, by simp⟩
  have hdeg_T2 : ∀ x, (Gge2T.filter (fun q => q.2 = x)).card = (Gge2.filter (fun p => p.1 = x)).card := by
    intro x
    apply Finset.card_bij (fun q _ => q.swap)
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(hswap_in q).mp hq'.1, hq'.2⟩
    · intro q₁ _ q₂ _ h; exact Prod.swap_injective h
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨(hswap_in p.swap).mpr (by simpa using hp'.1), hp'.2⟩, by simp⟩
  have hdegA_T : ∀ y, (Gge2T.filter (fun q => q.1 = y)).card ≤ m₂ := by
    intro y
    rw [hdeg_T1 y]
    by_cases hyU : y ∈ U
    · have hgy : (Gge2.filter (fun p => p.2 = y)).card ≤
          (b.card - m₁) + (if (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0) :=
        hgap y hyU
      have hm2_eq : m₂ = (b.card - m₁) + 1 := rfl
      split_ifs at hgy <;> omega
    · have hemp : Gge2.filter (fun p => p.2 = y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hpG := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        exact hyU ((Finset.mem_filter.mp hp).2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨f2T, hf2T_L, hf2T_prop⟩ := galvin_multitier_list_coloring Gge2T m₂ ∅
    hdegA_T (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun q => List0 q.swap)
    (fun q hq => by
      simp only [Finset.notMem_empty, ↓reduceIte]
      have hpGge2 : q.swap ∈ Gge2 := (hswap_in q).mp hq
      have hpG : q.swap ∈ G := hGge2_sub hpGge2
      have hxb : q.2 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).1
      have hyU : q.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2
      have hx2 : 2 ≤ (LU.filter (fun a => q.2 ∈ a)).card := (Finset.mem_filter.mp (Finset.mem_filter.mp hpGge2).2).2
      have hdeg_x : (G.filter (fun p => p.1 = q.2)).card + 2 * (LU.filter (fun a => q.2 ∈ a)).card ≤ u :=
        deg_G_add_two_mul_deg_LU_le L b hlin hxb
      have hGge2_le_G : (Gge2.filter (fun p => p.1 = q.2)).card ≤ (G.filter (fun p => p.1 = q.2)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hGge2_sub)
      have hpos_x : 1 ≤ (G.filter (fun p => p.1 = q.2)).card :=
        Finset.card_pos.mpr ⟨q.swap, Finset.mem_filter.mpr ⟨hpG, rfl⟩⟩
      have hList : (n - 1) - (forbAt q.2).card - (forbAt q.1).card ≤ (List0 q.swap).card := by
        simpa using hList0_ge q.swap hpG
      have hfx := hforb_x_le q.2 hxb
      have hfy := hforb_y_all q.1 hyU
      have hm2_eq : m₂ = (b.card - m₁) + 1 := rfl
      have hm1_ge : u - 1 ≤ m₁ := by dsimp only [m₁]; split_ifs <;> omega
      rw [hdeg_T2 q.2]
      change max m₂ ((Gge2.filter (fun p => p.1 = q.2)).card + 1) ≤ (List0 q.swap).card
      omega)
    hkonig
  -- Step 4: Phase 2 — update lists at y ∈ U and color Gle1 using galvin_multitier_list_coloring with (m₁, B₁)
  let usedG2At : Fin n → Finset (Fin (n - 1)) := fun y =>
    (Gge2T.attach.filter (fun Q => Q.1.1 = y)).image f2T
  let List1 : Fin n × Fin n → Finset (Fin (n - 1)) := fun p =>
    List0 p \ usedG2At p.2
  have husedG2_card : ∀ y, (usedG2At y).card ≤ (Gge2.filter (fun p => p.2 = y)).card := by
    intro y
    rw [← hdeg_T1 y]
    calc (usedG2At y).card ≤ (Gge2T.attach.filter (fun Q => Q.1.1 = y)).card := Finset.card_image_le
      _ = (Gge2T.filter (fun q => q.1 = y)).card := by
          apply Finset.card_bij (fun Q _ => Q.1)
          · intro Q hQ; exact Finset.mem_filter.mpr ⟨Q.2, (Finset.mem_filter.mp hQ).2⟩
          · intro Q₁ _ Q₂ _ h; exact Subtype.ext h
          · intro q hq; exact ⟨⟨q, (Finset.mem_filter.mp hq).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
  have hList1_ge : ∀ p ∈ Gle1, (List0 p).card - (Gge2.filter (fun q => q.2 = p.2)).card ≤ (List1 p).card := by
    intro p _
    have h1 := Finset.card_sdiff_add_card_inter (List0 p) (usedG2At p.2)
    have h2 : (List0 p ∩ usedG2At p.2).card ≤ (usedG2At p.2).card := Finset.card_le_card Finset.inter_subset_right
    have h3 := husedG2_card p.2
    dsimp only [List1]; omega
  have hGle1_degA : ∀ x, (Gle1.filter (fun p => p.1 = x)).card ≤ m₁ := by
    intro x
    by_cases hxb : x ∈ b
    · by_cases hx2 : x ∈ Bge2
      · have hemp : Gle1.filter (fun p => p.1 = x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have hp1 := (Finset.mem_filter.mp hp).1
          have hpx := (Finset.mem_filter.mp hp).2
          exact (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp1).1, hpx ▸ hx2⟩)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · have hleG := Finset.card_le_card (Finset.filter_subset_filter (fun p : Fin n × Fin n => p.1 = x) hGle1_sub)
        have hdeg : (G.filter (fun p => p.1 = x)).card + 2 * (LU.filter (fun a => x ∈ a)).card ≤ u :=
          deg_G_add_two_mul_deg_LU_le L b hlin hxb
        by_cases hx0 : x ∈ B₀
        · have hB0ne : B₀.Nonempty := ⟨x, hx0⟩
          have hm1_eq : m₁ = u := if_pos hB0ne
          rw [hm1_eq]; omega
        · have hxpos : 1 ≤ (LU.filter (fun a => x ∈ a)).card := by
            by_contra h0
            have hzero : (LU.filter (fun a => x ∈ a)).card = 0 := by omega
            have hemp := Finset.card_eq_zero.mp hzero
            exact hx0 (Finset.mem_filter.mpr ⟨hxb, fun a ha hxa => by
              have : a ∈ LU.filter (fun a => x ∈ a) := Finset.mem_filter.mpr ⟨ha, hxa⟩
              rw [hemp] at this; exact Finset.notMem_empty _ this⟩)
          have hm1_ge : u - 1 ≤ m₁ := by dsimp only [m₁]; split_ifs <;> omega
          omega
    · have hemp : Gle1.filter (fun p => p.1 = x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hpG := hGle1_sub (Finset.mem_filter.mp hp).1
        exact hxb ((Finset.mem_filter.mp hp).2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).1)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hGle1_degA_act : ∀ x ∈ B₁, (Gle1.filter (fun p => p.1 = x)).card + 1 ≤ m₁ := by
    intro x hx
    have hxle1 : x ∈ Ble1 := (Finset.mem_sdiff.mp hx).1
    have hxb : x ∈ b := (Finset.mem_sdiff.mp hxle1).1
    have hxnot0 : x ∉ B₀ := (Finset.mem_sdiff.mp hx).2
    have hxpos : 1 ≤ (LU.filter (fun a => x ∈ a)).card := by
      by_contra h0
      have hemp := Finset.card_eq_zero.mp (by omega : (LU.filter (fun a => x ∈ a)).card = 0)
      exact hxnot0 (Finset.mem_filter.mpr ⟨hxb, fun a ha hxa => by
        have : a ∈ LU.filter (fun a => x ∈ a) := Finset.mem_filter.mpr ⟨ha, hxa⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this⟩)
    have hleG := Finset.card_le_card (Finset.filter_subset_filter (fun p : Fin n × Fin n => p.1 = x) hGle1_sub)
    have hdeg : (G.filter (fun p => p.1 = x)).card + 2 * (LU.filter (fun a => x ∈ a)).card ≤ u :=
      deg_G_add_two_mul_deg_LU_le L b hlin hxb
    have hm1_ge : u - 1 ≤ m₁ := by dsimp only [m₁]; split_ifs <;> omega
    omega
  have hdegB_split : ∀ y, (Gle1.filter (fun p => p.2 = y)).card + (Gge2.filter (fun p => p.2 = y)).card =
      (G.filter (fun p => p.2 = y)).card := by
    intro y
    have hd : Disjoint (Gle1.filter (fun p => p.2 = y)) (Gge2.filter (fun p => p.2 = y)) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext p
    simp only [Gle1, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨hpG, _⟩, hy⟩ | ⟨hp2, hy⟩)
      · exact ⟨hpG, hy⟩
      · exact ⟨hGge2_sub hp2, hy⟩
    · rintro ⟨hpG, hy⟩
      by_cases h2 : p ∈ Gge2
      · exact Or.inr ⟨h2, hy⟩
      · exact Or.inl ⟨⟨hpG, h2⟩, hy⟩
  obtain ⟨f1, hf1_L, hf1_prop⟩ := galvin_multitier_list_coloring Gle1 m₁ B₁
    hGle1_degA hGle1_degA_act List1
    (fun p hp => by
      have hpG : p ∈ G := hGle1_sub hp
      have hxb : p.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).1
      have hyU : p.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2
      have hpxle1 : p.1 ∈ Ble1 := Finset.mem_sdiff.mpr ⟨hxb, fun hx2 =>
        (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpG, hx2⟩)⟩
      have hList0 := hList0_ge p hpG
      have hList1 := hList1_ge p hp
      have hdy_eq : (G.filter (fun q => q.2 = p.2)).card +
          (LU.filter (fun a => p.2 ∈ a ∧ (a ∩ b).Nonempty)).card = b.card :=
        deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
      have hsplit := hdegB_split p.2
      have hgy : (Gge2.filter (fun q => q.2 = p.2)).card ≤
          (b.card - m₁) + (if (LU.filter (fun a => p.2 ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0) :=
        hgap p.2 hyU
      have hm1_le_u : m₁ ≤ u := by dsimp only [m₁]; split_ifs <;> omega
      by_cases hx1 : p.1 ∈ B₁
      · rw [if_pos hx1]
        have hfx := hforb_x_le1 p.1 hpxle1
        by_cases hdy0 : (LU.filter (fun a => p.2 ∈ a ∧ (a ∩ b).Nonempty)).card = 0
        · have hfy := hforb_y_dy0 p.2 hyU hdy0
          rw [if_pos hdy0] at hgy
          omega
        · have hfy := hforb_y_all p.2 hyU
          rw [if_neg hdy0] at hgy
          omega
      · rw [if_neg hx1]
        have hx0 : p.1 ∈ B₀ := by
          by_contra hn0; exact hx1 (Finset.mem_sdiff.mpr ⟨hpxle1, hn0⟩)
        have hfx := hforb_x_zero p.1 hx0
        by_cases hdy0 : (LU.filter (fun a => p.2 ∈ a ∧ (a ∩ b).Nonempty)).card = 0
        · have hfy := hforb_y_dy0 p.2 hyU hdy0
          rw [if_pos hdy0] at hgy
          omega
        · have hfy := hforb_y_all p.2 hyU
          rw [if_neg hdy0] at hgy
          omega)
    hkonig
  -- Combine f2T and f1 into fG : G → Fin (n - 1)
  let fG : G → Fin (n - 1) := fun e =>
    if h : e.1 ∈ Gge2 then f2T ⟨e.1.swap, (hswap_in e.1.swap).mpr (by simpa using h)⟩
    else f1 ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
  have hfGL : ∀ e : G, fG e ∈ List0 e.1 := by
    intro e
    dsimp only [fG]
    by_cases h : e.1 ∈ Gge2
    · rw [dif_pos h]
      simpa using hf2T_L ⟨e.1.swap, (hswap_in e.1.swap).mpr (by simpa using h)⟩
    · rw [dif_neg h]
      exact (Finset.mem_sdiff.mp (hf1_L ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩)).1
  have hfGprop : ∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → fG e₁ ≠ fG e₂ := by
    intro e₁ e₂ hne hshare
    dsimp only [fG]
    by_cases h1 : e₁.1 ∈ Gge2 <;> by_cases h2 : e₂.1 ∈ Gge2
    · rw [dif_pos h1, dif_pos h2]
      refine hf2T_prop _ _ (fun heq => hne (Subtype.ext (Prod.swap_injective (congrArg Subtype.val heq)))) ?_
      rcases hshare with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rw [dif_pos h1, dif_neg h2]
      intro heq
      have h1x : e₁.1.1 ∈ Bge2 := (Finset.mem_filter.mp h1).2
      have h2x : e₂.1.1 ∉ Bge2 := fun hx => h2 (Finset.mem_filter.mpr ⟨e₂.2, hx⟩)
      have h12y : e₁.1.2 = e₂.1.2 := hshare.resolve_left (fun h => h2x (h ▸ h1x))
      have hmem1 := hf1_L ⟨e₂.1, Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩⟩
      have hnot_used := (Finset.mem_sdiff.mp hmem1).2
      rw [← heq] at hnot_used
      apply hnot_used
      exact Finset.mem_image.mpr ⟨⟨e₁.1.swap, (hswap_in e₁.1.swap).mpr (by simpa using h1)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h12y⟩, rfl⟩
    · rw [dif_neg h1, dif_pos h2]
      intro heq
      have h2x : e₂.1.1 ∈ Bge2 := (Finset.mem_filter.mp h2).2
      have h1x : e₁.1.1 ∉ Bge2 := fun hx => h1 (Finset.mem_filter.mpr ⟨e₁.2, hx⟩)
      have h12y : e₁.1.2 = e₂.1.2 := hshare.resolve_left (fun h => h1x (h.symm ▸ h2x))
      have hmem1 := hf1_L ⟨e₁.1, Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩⟩
      have hnot_used := (Finset.mem_sdiff.mp hmem1).2
      rw [heq] at hnot_used
      apply hnot_used
      exact Finset.mem_image.mpr ⟨⟨e₂.1.swap, (hswap_in e₂.1.swap).mpr (by simpa using h2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h12y.symm⟩, rfl⟩
    · rw [dif_neg h1, dif_neg h2]
      exact hf1_prop ⟨e₁.1, Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩⟩
        ⟨e₂.1, Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩⟩
        (fun h => hne (Subtype.ext (congrArg (fun x : Gle1 => x.1) h))) hshare
  -- Step 5: Assemble full coloring c : L → Fin n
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
        ext z
        by_cases hzb : z ∈ b <;> simp [U, hzb]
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
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxa
      · exact hya
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, heq ▸ ha⟩, heq⟩
  let topColor : Fin n := ⟨n - 1, by omega⟩
  let liftC : Fin (n - 1) → Fin n := fun c => ⟨c.val, by omega⟩
  have hlift_ne_top : ∀ c : Fin (n - 1), liftC c ≠ topColor := fun c h => by
    have hval : (liftC c).val = topColor.val := congrArg Fin.val h
    have := c.isLt
    dsimp only [liftC, topColor] at hval; omega
  have hlift_inj : Function.Injective liftC := fun c₁ c₂ h =>
    Fin.ext (congrArg (fun x : Fin n => x.val) h)
  let col : L → Fin n := fun A =>
    if h1 : A.1 = b ∨ A.1 ∈ I₀ then topColor
    else if h2 : A.1 ∈ LU' then liftC (cU ⟨A.1, h2⟩)
    else
      have hGex : ∃ p ∈ G, A.1 = ({p.1, p.2} : Finset (Fin n)) :=
        hclass A.1 A.2 (fun h => h1 (Or.inl h)) (fun hLU => h2 (Finset.mem_sdiff.mpr ⟨hLU, fun hI => h1 (Or.inr hI)⟩))
      liftC (fG ⟨hGex.choose, hGex.choose_spec.1⟩)
  refine ⟨col, ?_⟩
  intro A B hne hmeet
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
    split_ifs
    · exact (hlift_ne_top _).symm
    · exact (hlift_ne_top _).symm
  · dsimp only [col]; rw [dif_neg hA1, dif_pos hB1]
    split_ifs
    · exact hlift_ne_top _
    · exact hlift_ne_top _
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
      have hzB := (Finset.mem_inter.mp hz).2
      rw [hpEq] at hzB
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
      have hzA := (Finset.mem_inter.mp hz).1
      have hzB := (Finset.mem_inter.mp hz).2
      rw [hpEq] at hzA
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
        have hzA := (Finset.mem_inter.mp hz).1
        have hzB := (Finset.mem_inter.mp hz).2
        rw [hpAEq] at hzA; rw [hpBEq] at hzB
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

/-- Corollary: complete `D_b = 1` closure (`B_{≥2} = ∅`). -/
theorem color_of_db_le_one_of_cU {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hdb1 : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ 1)
    (hLUb_ne : ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty)
    (hcU_all : ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hkonig : ∀ (H : Finset (Fin n × Fin n)) (d : ℕ), 1 ≤ d →
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ d) →
      (∀ b, (H.filter (fun e => e.2 = b)).card ≤ d) →
      ∃ c : Fin n × Fin n → Fin d,
        ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine color_of_Bge2_le_gap L b hb hsize hlin hcov h2b hLUb_ne ?_ hcU_all hkonig
  intro U LU B₀ m₁ Bge2 G Gge2 y _
  have hemp : Gge2.filter (fun p => p.2 = y) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hx := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h1 : (LU.filter (fun a => p.1 ∈ a)).card ≤ 1 := hdb1 p.1 hx.1
    omega
  rw [hemp, Finset.card_empty]
  exact Nat.zero_le _

end E19MultiTier

namespace E19RankSum

/- ## Section 1: Vertex-Equitable Bipartite Coloring via Vertex Splitting from Konig -/

/-- Vertex-equitable `D`-edge-coloring of any bipartite graph `E ⊆ Fin n × Fin n` with left
degrees `≤ D` and ARBITRARY right degrees, proved in 50 lines via vertex-splitting + Konig. -/
theorem vertex_equitable_bipartite_coloring {n : ℕ} (E : Finset (Fin n × Fin n)) (D : ℕ)
    (hD : 1 ≤ D)
    (hL : ∀ a : Fin n, (E.filter (fun e => e.1 = a)).card ≤ D)
    (hkonig : ∀ (α β : Type) [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
      (H : Finset (α × β)) (d : ℕ),
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ d) →
      (∀ b, (H.filter (fun e => e.2 = b)).card ≤ d) →
      ∃ c : H → Fin d,
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂)) :
    ∃ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
      (∀ b : Fin n, ∀ γ : Fin D,
        (E.filter (fun e => e.2 = b)).card / D ≤
          (E.attach.filter (fun e => e.1.2 = b ∧ c e = γ)).card ∧
        (E.attach.filter (fun e => e.1.2 = b ∧ c e = γ)).card ≤
          (E.filter (fun e => e.2 = b)).card / D + 1) := by
  let degR : Fin n → ℕ := fun b => (E.filter (fun e => e.2 = b)).card
  have hdegR_le : ∀ b : Fin n, degR b ≤ n := fun b => by
    calc degR b = ((E.filter (fun e => e.2 = b)).image Prod.fst).card := by
            symm; apply Finset.card_image_of_injOn
            intro e₁ h₁ e₂ h₂ heq
            exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
  -- Assign each edge e ∈ E an index idx(e) < degR(e.2), bijectively on each right star
  let idx : ∀ e : E, Fin (degR e.1.2) := fun e =>
    (E.filter (fun e' => e'.2 = e.1.2)).equivFin ⟨e.1, Finset.mem_filter.mpr ⟨e.2, rfl⟩⟩
  let bucket : E → Fin (n + 1) := fun e =>
    ⟨(idx e).val / D, by have h1 := (idx e).isLt; have h2 := hdegR_le e.1.2; have h3 := Nat.div_le_self (idx e).val D; omega⟩
  let mapE : E → Fin n × (Fin n × Fin (n + 1)) := fun e => (e.1.1, (e.1.2, bucket e))
  have hmap_inj : Function.Injective mapE := fun e₁ e₂ h => by
    have h1 : e₁.1.1 = e₂.1.1 := congrArg (fun p : Fin n × (Fin n × Fin (n + 1)) => p.1) h
    have h2 : e₁.1.2 = e₂.1.2 := congrArg (fun p : Fin n × (Fin n × Fin (n + 1)) => p.2.1) h
    exact Subtype.ext (Prod.ext h1 h2)
  let H : Finset (Fin n × (Fin n × Fin (n + 1))) := E.attach.image mapE
  have hHL : ∀ a : Fin n, (H.filter (fun p => p.1 = a)).card ≤ D := by
    intro a
    have hsub : H.filter (fun p => p.1 = a) ⊆ (E.attach.filter (fun e => e.1.1 = a)).image mapE := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp'.1
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp'.2⟩, rfl⟩
    calc (H.filter (fun p => p.1 = a)).card
        ≤ ((E.attach.filter (fun e => e.1.1 = a)).image mapE).card := Finset.card_le_card hsub
      _ ≤ (E.attach.filter (fun e => e.1.1 = a)).card := Finset.card_image_le
      _ = (E.filter (fun e => e.1 = a)).card := by
          apply Finset.card_bij (fun e _ => e.1)
          · intro e he; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp he).2⟩, rfl⟩
      _ ≤ D := hL a
  -- Exact count of H-edges incident to each split right vertex (b, j)
  have hHR_eq : ∀ (b : Fin n) (j : Fin (n + 1)),
      (H.filter (fun p => p.2 = (b, j))).card =
      ((Finset.univ : Finset (Fin (degR b))).filter (fun i => i.val / D = j.val)).card := by
    intro b j
    let Eb := E.filter (fun e => e.2 = b)
    have hidx_eq : ∀ (e : E) (hb : e.1.2 = b),
        (Eb.equivFin ⟨e.1, Finset.mem_filter.mpr ⟨e.2, hb⟩⟩).val = (idx e).val := by
      rintro ⟨⟨a, b'⟩, he⟩ hb
      dsimp only at hb
      cases hb
      rfl
    apply Finset.card_bij (fun p hp =>
      let e : E := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hp).1)
      have he_eq : mapE e = p := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp).1)).2
      have heb : e.1.2 = b :=
        congrArg Prod.fst ((congrArg Prod.snd he_eq).trans (Finset.mem_filter.mp hp).2)
      Eb.equivFin ⟨e.1, Finset.mem_filter.mpr ⟨e.2, heb⟩⟩)
    · intro p hp
      set e : E := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hp).1)
      have he_eq : mapE e = p := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp).1)).2
      have hp2 : p.2 = (b, j) := (Finset.mem_filter.mp hp).2
      have heb : e.1.2 = b := congrArg Prod.fst ((congrArg Prod.snd he_eq).trans hp2)
      have hej : (bucket e).val = j.val :=
        congrArg Fin.val (congrArg Prod.snd ((congrArg Prod.snd he_eq).trans hp2))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hidx_eq e heb]; exact hej
    · intro p₁ h₁ p₂ h₂ heq
      set e₁ : E := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp h₁).1)
      set e₂ : E := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp h₂).1)
      have he₁ : mapE e₁ = p₁ := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h₁).1)).2
      have he₂ : mapE e₂ = p₂ := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h₂).1)).2
      have hsub := Eb.equivFin.injective heq
      have hv : e₁.1 = e₂.1 := Subtype.mk.inj hsub
      rw [← he₁, ← he₂, Subtype.ext hv]
    · intro i hi
      have hij : i.val / D = j.val := (Finset.mem_filter.mp hi).2
      let e0 : Eb := Eb.equivFin.symm i
      let e : E := ⟨e0.1, (Finset.mem_filter.mp e0.2).1⟩
      have heb : e.1.2 = b := (Finset.mem_filter.mp e0.2).2
      have hidx : (idx e).val = i.val := by
        rw [← hidx_eq e heb]
        have heq0 : (⟨e.1, Finset.mem_filter.mpr ⟨e.2, heb⟩⟩ : Eb) = e0 := Subtype.ext rfl
        rw [heq0, Equiv.apply_symm_apply]
      have hbj : bucket e = j := Fin.ext (by dsimp only [bucket]; rw [hidx]; exact hij)
      have hpH : mapE e ∈ H := Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩
      have hp2 : (mapE e).2 = (b, j) := Prod.ext heb hbj
      have hp_mem : mapE e ∈ H.filter (fun p => p.2 = (b, j)) := Finset.mem_filter.mpr ⟨hpH, hp2⟩
      refine ⟨mapE e, hp_mem, ?_⟩
      set e' : E := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hp_mem).1)
      have he' : mapE e' = mapE e := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp_mem).1)).2
      have heeq : e' = e := hmap_inj he'
      have hsub : (⟨e'.1, Finset.mem_filter.mpr ⟨e'.2, by rw [heeq]; exact heb⟩⟩ : Eb) = e0 :=
        Subtype.ext (congrArg (fun x : E => x.1) heeq)
      change Eb.equivFin ⟨e'.1, _⟩ = i
      rw [hsub]
      exact Equiv.apply_symm_apply Eb.equivFin i
  have hHR : ∀ p : Fin n × Fin (n + 1), (H.filter (fun q => q.2 = p)).card ≤ D := by
    rintro ⟨b, j⟩
    rw [hHR_eq b j]
    have hsub : ((Finset.univ : Finset (Fin (degR b))).filter (fun i => i.val / D = j.val)).image
        (fun i => i.val % D) ⊆ Finset.range D := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hinj : Set.InjOn (fun i : Fin (degR b) => i.val % D)
        ((Finset.univ : Finset (Fin (degR b))).filter (fun i => i.val / D = j.val)) := by
      intro i₁ h₁ i₂ h₂ hmod
      dsimp only at hmod
      have hd1 : i₁.val / D = j.val := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have hd2 : i₂.val / D = j.val := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      apply Fin.ext
      have hm1 := Nat.div_add_mod i₁.val D
      have hm2 := Nat.div_add_mod i₂.val D
      rw [hd1] at hm1
      rw [hd2] at hm2
      omega
    calc ((Finset.univ : Finset (Fin (degR b))).filter (fun i => i.val / D = j.val)).card
        = (((Finset.univ : Finset (Fin (degR b))).filter (fun i => i.val / D = j.val)).image
            (fun i => i.val % D)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range D).card := Finset.card_le_card hsub
      _ = D := Finset.card_range D
  -- Also exact card = D for j < degR b / D and = 0 for j > degR b / D
  have hHR_full : ∀ (b : Fin n) (j : Fin (n + 1)), j.val < degR b / D →
      (H.filter (fun q => q.2 = (b, j))).card = D := by
    intro b j hj
    rw [hHR_eq b j]
    apply le_antisymm
    · have := hHR (b, j); rwa [hHR_eq b j] at this
    · have hmap : (Finset.range D).card ≤
          ((Finset.univ : Finset (Fin (degR b))).filter (fun i => i.val / D = j.val)).card := by
        apply Finset.card_le_card_of_injOn (fun r =>
          if hr : r < D then ⟨j.val * D + r, by
            have h1 : (j.val + 1) * D ≤ (degR b / D) * D := Nat.mul_le_mul_right D (by omega)
            have h2 : (degR b / D) * D ≤ degR b := Nat.div_mul_le_self (degR b) D
            have : (j.val + 1) * D = j.val * D + D := by rw [Nat.add_mul, Nat.one_mul]
            omega⟩
          else ⟨0, by
            have h1 : 1 * D ≤ (degR b / D) * D := Nat.mul_le_mul_right D (by omega)
            have h2 : (degR b / D) * D ≤ degR b := Nat.div_mul_le_self (degR b) D
            omega⟩)
        · intro r hr
          have hrD : r < D := Finset.mem_range.mp (Finset.mem_coe.mp hr)
          simp only [hrD, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrD, Nat.add_zero]
        · intro r₁ h₁ r₂ h₂ heq
          have hr₁ : r₁ < D := Finset.mem_range.mp (Finset.mem_coe.mp h₁)
          have hr₂ : r₂ < D := Finset.mem_range.mp (Finset.mem_coe.mp h₂)
          simp only [hr₁, hr₂, ↓reduceDIte] at heq
          have hval : j.val * D + r₁ = j.val * D + r₂ := Fin.mk.inj heq
          omega
      simpa [Finset.card_range] using hmap
  have hHR_zero : ∀ (b : Fin n) (j : Fin (n + 1)), degR b / D < j.val →
      (H.filter (fun q => q.2 = (b, j))).card = 0 := by
    intro b j hj
    rw [hHR_eq b j, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have h1 : i.val / D = j.val := (Finset.mem_filter.mp hi).2
    have h2 : i.val / D ≤ degR b / D := Nat.div_le_div_right (le_of_lt i.isLt)
    omega
  -- Apply Konig to H with D colors
  obtain ⟨cH, hcHL, hcHR⟩ := hkonig (Fin n) (Fin n × Fin (n + 1)) H D hHL hHR
  let c : E → Fin D := fun e => cH ⟨mapE e, Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩⟩
  refine ⟨c, ?_, ?_⟩
  · intro e₁ e₂ hne h1
    exact hcHL _ _ (fun h => hne (hmap_inj (Subtype.mk.inj h))) h1
  · intro b γ
    -- Each bucket j has at most 1 edge of color γ at (b, j), and EXACTLY 1 if j < degR b / D, 0 if j > degR b / D!
    let Sγ := E.attach.filter (fun e => e.1.2 = b ∧ c e = γ)
    have hbuck_inj : Set.InjOn bucket Sγ := by
      intro e₁ h₁ e₂ h₂ hbeq
      have h₁' := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
      have h₂' := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
      by_contra hne
      have hp2 : (mapE e₁).2 = (mapE e₂).2 := Prod.ext (h₁'.2.1.trans h₂'.2.1.symm) hbeq
      exact hcHR _ _ (fun h => hne (hmap_inj (Subtype.mk.inj h))) hp2 (h₁'.2.2.trans h₂'.2.2.symm)
    have hSγ_eq : Sγ.card = (Sγ.image bucket).card := (Finset.card_image_of_injOn hbuck_inj).symm
    constructor
    · -- Lower bound: every j < degR b / D lies in Sγ.image bucket
      let fullJ : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => j.val < degR b / D)
      have hfull_card : fullJ.card = degR b / D := by
        have hq_le : degR b / D ≤ n + 1 := by have := hdegR_le b; have := Nat.div_le_self (degR b) D; omega
        rw [← Finset.card_range (degR b / D)]
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro r hr
          have hrlt : r < degR b / D := Finset.mem_range.mp hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrlt⟩, rfl⟩
      have hfull_sub : fullJ ⊆ Sγ.image bucket := by
        intro j hj
        have hjlt : j.val < degR b / D := (Finset.mem_filter.mp hj).2
        let Hj := H.filter (fun q => q.2 = (b, j))
        have hHj_card : Hj.card = D := hHR_full b j hjlt
        have himg_card : (Hj.attach.image (fun q => cH ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)).card = D := by
          rw [Finset.card_image_of_injOn, Finset.card_attach, hHj_card]
          intro q₁ _ q₂ _ heq
          by_contra hne
          have hp2 : q₁.1.2 = q₂.1.2 := (Finset.mem_filter.mp q₁.2).2.trans (Finset.mem_filter.mp q₂.2).2.symm
          exact hcHR _ _ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hp2 heq
        have huniv : Hj.attach.image (fun q => cH ⟨q.1, (Finset.mem_filter.mp q.2).1⟩) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [himg_card, Fintype.card_fin])
        have hmem : γ ∈ Hj.attach.image (fun q => cH ⟨q.1, (Finset.mem_filter.mp q.2).1⟩) := by
          rw [huniv]; exact Finset.mem_univ _
        obtain ⟨q, _, hqc⟩ := Finset.mem_image.mp hmem
        have hqH : q.1 ∈ H := (Finset.mem_filter.mp q.2).1
        have hq2 : q.1.2 = (b, j) := (Finset.mem_filter.mp q.2).2
        obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hqH
        have heb : e.1.2 = b := congrArg Prod.fst (congrArg Prod.snd heq |>.trans hq2)
        have hbj : bucket e = j := congrArg Prod.snd (congrArg Prod.snd heq |>.trans hq2)
        have hce : c e = γ := by
          dsimp only [c]
          have hsub : (⟨mapE e, Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩⟩ : H) = ⟨q.1, hqH⟩ :=
            Subtype.ext heq
          rw [hsub]; exact hqc
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heb, hce⟩, hbj⟩
      rw [hSγ_eq, ← hfull_card]
      exact Finset.card_le_card hfull_sub
    · -- Upper bound: every j in Sγ.image bucket satisfies j.val ≤ degR b / D
      let leJ : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => j.val ≤ degR b / D)
      have hle_card : leJ.card = degR b / D + 1 := by
        have hq_le : degR b / D ≤ n := by have := hdegR_le b; have := Nat.div_le_self (degR b) D; omega
        rw [← Finset.card_range (degR b / D + 1)]
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro r hr
          have hrlt : r < degR b / D + 1 := Finset.mem_range.mp hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show r ≤ degR b / D by omega⟩, rfl⟩
      have hle_sub : Sγ.image bucket ⊆ leJ := by
        intro j hj
        obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hj
        have he' := Finset.mem_filter.mp heS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hgt
        have hzero := hHR_zero b (bucket e) (by omega)
        have hmem : mapE e ∈ H.filter (fun q => q.2 = (b, bucket e)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩,
            Prod.ext he'.2.1 rfl⟩
        rw [Finset.card_eq_zero.mp hzero] at hmem
        exact Finset.notMem_empty _ hmem
      rw [hSγ_eq, ← hle_card]
      exact Finset.card_le_card hle_sub

/- ## Section 2: General Rank-Sum Stable-Kernel List Edge Coloring & Right-Side Sorting -/

/-- General rank-sum stable-kernel list edge coloring:
for ANY star-injective `rL, rR : α × β → ℕ`, if `∀ e ∈ G, rL e + rR e < (List e).card`,
then `G` admits a proper `List`-edge-coloring! -/
theorem galvin_ranksum_list_coloring {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (G : Finset (α × β))
    (List : α × β → Finset γ)
    (rL rR : α × β → ℕ)
    (hinjL : ∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.1 = e₂.1 → rL e₁ ≠ rL e₂)
    (hinjR : ∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂)
    (hsum : ∀ e ∈ G, rL e + rR e < (List e).card)
    (hkernel : ∀ (H : Finset (α × β)) (rankA : α → β → ℕ) (rankB : β → α → ℕ),
      (∀ a b₁ b₂, (a, b₁) ∈ H → (a, b₂) ∈ H → rankA a b₁ = rankA a b₂ → b₁ = b₂) →
      (∀ b a₁ a₂, (a₁, b) ∈ H → (a₂, b) ∈ H → rankB b a₁ = rankB b a₂ → a₁ = a₂) →
      ∃ M ⊆ H,
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
        (∀ e ∈ H \ M,
          (∃ e' ∈ M, e'.1 = e.1 ∧ rankA e.1 e'.2 < rankA e.1 e.2) ∨
          (∃ e' ∈ M, e'.2 = e.2 ∧ rankB e.2 e'.1 < rankB e.2 e.1))) :
    ∃ f : G → γ,
      (∀ e : G, f e ∈ List e.1) ∧
      (∀ e₁ e₂ : G, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂) := by
  -- Induct on ∑_{e ∈ G} (List e).card
  have hmain : ∀ N : ℕ, ∀ (H : Finset (α × β)) (L : α × β → Finset γ),
      H ⊆ G →
      (∑ e ∈ H, (L e).card) ≤ N →
      (∀ e ∈ H,
        (H.filter (fun e' => e'.1 = e.1 ∧ rL e' < rL e)).card +
        (H.filter (fun e' => e'.2 = e.2 ∧ rR e' < rR e)).card < (L e).card) →
      ∃ f : H → γ,
        (∀ e : H, f e ∈ L e.1) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → f e₁ ≠ f e₂) := by
    intro N
    induction N with
    | zero =>
      intro H L _ hN hbd
      have hHemp : H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hpos : 0 < (L e).card := by have := hbd e he; omega
        have hle : (L e).card ≤ ∑ e' ∈ H, (L e').card :=
          Finset.single_le_sum (f := fun e' => (L e').card) (fun _ _ => Nat.zero_le _) he
        omega
      have hno : ∀ e : H, False := by
        rintro ⟨e, hmem⟩; rw [hHemp] at hmem; exact Finset.notMem_empty _ hmem
      exact ⟨fun e => (hno e).elim, fun e => (hno e).elim, fun e => (hno e).elim⟩
    | succ N ih =>
      intro H L hHG hN hbd
      by_cases hHemp : H = ∅
      · have hno : ∀ e : H, False := by
          rintro ⟨e, hmem⟩; rw [hHemp] at hmem; exact Finset.notMem_empty _ hmem
        exact ⟨fun e => (hno e).elim, fun e => (hno e).elim, fun e => (hno e).elim⟩
      · obtain ⟨e₀, he₀H⟩ := Finset.nonempty_iff_ne_empty.mpr hHemp
        have hpos₀ : 0 < (L e₀).card := by have := hbd e₀ he₀H; omega
        obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hpos₀
        let Hc : Finset (α × β) := H.filter (fun e => c₀ ∈ L e)
        have hHc_sub : Hc ⊆ H := Finset.filter_subset _ _
        obtain ⟨M, hMHc, hMmatch, hMdom⟩ := hkernel Hc (fun a b => rL (a, b)) (fun b a => rR (a, b))
          (fun a b₁ b₂ h₁ h₂ heq => by
            by_contra hne
            exact hinjL (a, b₁) (hHG (hHc_sub h₁)) (a, b₂) (hHG (hHc_sub h₂))
              (fun h => hne (congrArg Prod.snd h)) rfl heq)
          (fun b a₁ a₂ h₁ h₂ heq => by
            by_contra hne
            exact hinjR (a₁, b) (hHG (hHc_sub h₁)) (a₂, b) (hHG (hHc_sub h₂))
              (fun h => hne (congrArg Prod.fst h)) rfl heq)
        have hMH : M ⊆ H := hMHc.trans hHc_sub
        let H' := H \ M
        let L' : α × β → Finset γ := fun e => (L e).erase c₀
        have hsum_lt : ∑ e ∈ H', (L' e).card < ∑ e ∈ H, (L e).card := by
          have h1 : ∑ e ∈ H', (L' e).card ≤ ∑ e ∈ H', (L e).card :=
            Finset.sum_le_sum fun e _ => Finset.card_le_card (Finset.erase_subset _ _)
          have h2 : ∑ e ∈ H', (L e).card + ∑ e ∈ M, (L e).card = ∑ e ∈ H, (L e).card :=
            Finset.sum_sdiff hMH
          by_cases he₀M : e₀ ∈ M
          · have hMpos : 0 < ∑ e ∈ M, (L e).card :=
              lt_of_lt_of_le hpos₀ (Finset.single_le_sum (f := fun e => (L e).card) (fun _ _ => Nat.zero_le _) he₀M)
            omega
          · have he₀H' : e₀ ∈ H' := Finset.mem_sdiff.mpr ⟨he₀H, he₀M⟩
            have hlt_e₀ : (L' e₀).card < (L e₀).card := by
              dsimp only [L']; rw [Finset.card_erase_of_mem hc₀]; omega
            have hlt_sum : ∑ e ∈ H', (L' e).card < ∑ e ∈ H', (L e).card :=
              Finset.sum_lt_sum (fun e _ => Finset.card_le_card (Finset.erase_subset _ _))
                ⟨e₀, he₀H', hlt_e₀⟩
            omega
        have hbd' : ∀ e ∈ H',
            (H'.filter (fun e' => e'.1 = e.1 ∧ rL e' < rL e)).card +
            (H'.filter (fun e' => e'.2 = e.2 ∧ rR e' < rR e)).card < (L' e).card := by
          intro e heH'
          have heH : e ∈ H := (Finset.mem_sdiff.mp heH').1
          have henM : e ∉ M := (Finset.mem_sdiff.mp heH').2
          have hbd_e := hbd e heH
          have hleL : (H'.filter (fun e' => e'.1 = e.1 ∧ rL e' < rL e)).card ≤
              (H.filter (fun e' => e'.1 = e.1 ∧ rL e' < rL e)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have hleR : (H'.filter (fun e' => e'.2 = e.2 ∧ rR e' < rR e)).card ≤
              (H.filter (fun e' => e'.2 = e.2 ∧ rR e' < rR e)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          by_cases hc : c₀ ∈ L e
          · have hL'card : (L' e).card = (L e).card - 1 := Finset.card_erase_of_mem hc
            have heHc : e ∈ Hc \ M := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨heH, hc⟩, henM⟩
            rcases hMdom e heHc with ⟨e', he'M, he'1, he'r⟩ | ⟨e', he'M, he'2, he'r⟩
            · have hltL : (H'.filter (fun e'' => e''.1 = e.1 ∧ rL e'' < rL e)).card <
                  (H.filter (fun e'' => e''.1 = e.1 ∧ rL e'' < rL e)).card := by
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.filter_subset_filter _ Finset.sdiff_subset, fun heq => ?_⟩)
                have hmem : e' ∈ H.filter (fun e'' => e''.1 = e.1 ∧ rL e'' < rL e) :=
                  Finset.mem_filter.mpr ⟨hMH he'M, he'1, by
                    have : (e.1, e'.2) = e' := Prod.ext he'1.symm rfl
                    simpa [this] using he'r⟩
                rw [← heq] at hmem
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 he'M
              omega
            · have hltR : (H'.filter (fun e'' => e''.2 = e.2 ∧ rR e'' < rR e)).card <
                  (H.filter (fun e'' => e''.2 = e.2 ∧ rR e'' < rR e)).card := by
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.filter_subset_filter _ Finset.sdiff_subset, fun heq => ?_⟩)
                have hmem : e' ∈ H.filter (fun e'' => e''.2 = e.2 ∧ rR e'' < rR e) :=
                  Finset.mem_filter.mpr ⟨hMH he'M, he'2, by
                    have : (e'.1, e.2) = e' := Prod.ext rfl he'2.symm
                    simpa [this] using he'r⟩
                rw [← heq] at hmem
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 he'M
              omega
          · have hL'card : (L' e).card = (L e).card := by
              dsimp only [L']; rw [Finset.erase_eq_of_notMem hc]
            omega
        obtain ⟨f', hf'L, hf'prop⟩ := ih H' L' (Finset.sdiff_subset.trans hHG) (by omega) hbd'
        refine ⟨fun e => if h : e.1 ∈ M then c₀ else f' ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩, ?_, ?_⟩
        · intro e; dsimp only
          by_cases h : e.1 ∈ M
          · rw [dif_pos h]; exact (Finset.mem_filter.mp (hMHc h)).2
          · rw [dif_neg h]; exact Finset.mem_of_mem_erase (hf'L ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩)
        · intro e₁ e₂ hne hshare; dsimp only
          by_cases h1 : e₁.1 ∈ M <;> by_cases h2 : e₂.1 ∈ M
          · rw [dif_pos h1, dif_pos h2]
            have hdisj := hMmatch e₁.1 h1 e₂.1 h2 (fun h => hne (Subtype.ext h))
            rcases hshare with h | h
            · exact (hdisj.1 h).elim
            · exact (hdisj.2 h).elim
          · rw [dif_pos h1, dif_neg h2]
            intro heq
            exact (Finset.mem_erase.mp (hf'L ⟨e₂.1, Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩⟩)).1 heq.symm
          · rw [dif_neg h1, dif_pos h2]
            intro heq
            exact (Finset.mem_erase.mp (hf'L ⟨e₁.1, Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩⟩)).1 heq
          · rw [dif_neg h1, dif_neg h2]
            exact hf'prop ⟨e₁.1, Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩⟩ ⟨e₂.1, Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩⟩
              (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hshare
  refine hmain (∑ e ∈ G, (List e).card) G List (Finset.Subset.refl _) le_rfl ?_
  intro e he
  have h1 : (G.filter (fun e' => e'.1 = e.1 ∧ rL e' < rL e)).card ≤ rL e := by
    have hinj : Set.InjOn rL (G.filter (fun e' => e'.1 = e.1 ∧ rL e' < rL e)) := by
      intro e₁ h₁ e₂ h₂ heq
      have h₁' := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
      have h₂' := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
      by_contra hne
      exact hinjL e₁ h₁'.1 e₂ h₂'.1 hne (h₁'.2.1.trans h₂'.2.1.symm) heq
    have hsub : (G.filter (fun e' => e'.1 = e.1 ∧ rL e' < rL e)).image rL ⊆ Finset.range (rL e) := by
      intro k hk
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp he').2.2
    calc (G.filter (fun e' => e'.1 = e.1 ∧ rL e' < rL e)).card
        = ((G.filter (fun e' => e'.1 = e.1 ∧ rL e' < rL e)).image rL).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (rL e)).card := Finset.card_le_card hsub
      _ = rL e := Finset.card_range _
  have h2 : (G.filter (fun e' => e'.2 = e.2 ∧ rR e' < rR e)).card ≤ rR e := by
    have hinj : Set.InjOn rR (G.filter (fun e' => e'.2 = e.2 ∧ rR e' < rR e)) := by
      intro e₁ h₁ e₂ h₂ heq
      have h₁' := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
      have h₂' := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
      by_contra hne
      exact hinjR e₁ h₁'.1 e₂ h₂'.1 hne (h₁'.2.1.trans h₂'.2.1.symm) heq
    have hsub : (G.filter (fun e' => e'.2 = e.2 ∧ rR e' < rR e)).image rR ⊆ Finset.range (rR e) := by
      intro k hk
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp he').2.2
    calc (G.filter (fun e' => e'.2 = e.2 ∧ rR e' < rR e)).card
        = ((G.filter (fun e' => e'.2 = e.2 ∧ rR e' < rR e)).image rR).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (rR e)).card := Finset.card_le_card hsub
      _ = rR e := Finset.card_range _
  have h3 := hsum e he
  omega

/-- Optimal right-side sorting via lexicographic rank on `(B e - rL e, e.1)`. -/
lemma exists_right_rank_of_budget_bound {α β : Type*} [LinearOrder α] [DecidableEq β]
    (G : Finset (α × β)) (rL B : α × β → ℕ)
    (hbud : ∀ y : β, ∀ t : ℕ, (G.filter (fun e => e.2 = y ∧ B e - rL e ≤ t)).card ≤ t) :
    ∃ rR : α × β → ℕ,
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → e₁.2 = e₂.2 → rR e₁ ≠ rR e₂) ∧
      (∀ e ∈ G, rL e + rR e < B e) := by
  let key : α × β → ℕ := fun e => B e - rL e
  let rR : α × β → ℕ := fun e =>
    (G.filter (fun e' => e'.2 = e.2 ∧ (key e' < key e ∨ (key e' = key e ∧ e'.1 < e.1)))).card
  refine ⟨rR, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ hne h2
    have hxne : e₁.1 ≠ e₂.1 := fun h => hne (Prod.ext h h2)
    have hlt_imp : ∀ a b : α × β, a ∈ G → b ∈ G → a.2 = b.2 →
        (key a < key b ∨ (key a = key b ∧ a.1 < b.1)) → rR a < rR b := by
      intro a b ha _ hab hlt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e' he' => ?_, fun heq => ?_⟩
      · have he'' := Finset.mem_filter.mp he'
        refine Finset.mem_filter.mpr ⟨he''.1, he''.2.1.trans hab, ?_⟩
        rcases he''.2.2 with hka | ⟨hka, hxa⟩ <;> rcases hlt with hkb | ⟨hkb, hxb⟩
        · exact Or.inl (lt_trans hka hkb)
        · exact Or.inl (hkb ▸ hka)
        · exact Or.inl (hka.symm ▸ hkb)
        · exact Or.inr ⟨hka.trans hkb, lt_trans hxa hxb⟩
      · have haB : a ∈ G.filter (fun e' => e'.2 = b.2 ∧ (key e' < key b ∨ (key e' = key b ∧ e'.1 < b.1))) :=
          Finset.mem_filter.mpr ⟨ha, hab, hlt⟩
        rw [← heq] at haB
        rcases (Finset.mem_filter.mp haB).2.2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    rcases lt_trichotomy (key e₁) (key e₂) with hlt | heq | hgt
    · exact ne_of_lt (hlt_imp e₁ e₂ h₁ h₂ h2 (Or.inl hlt))
    · rcases lt_or_gt_of_ne hxne with hxlt | hxgt
      · exact ne_of_lt (hlt_imp e₁ e₂ h₁ h₂ h2 (Or.inr ⟨heq, hxlt⟩))
      · exact ne_of_gt (hlt_imp e₂ e₁ h₂ h₁ h2.symm (Or.inr ⟨heq.symm, hxgt⟩))
    · exact ne_of_gt (hlt_imp e₂ e₁ h₂ h₁ h2.symm (Or.inl hgt))
  · intro e he
    let S_lt := G.filter (fun e' => e'.2 = e.2 ∧ (key e' < key e ∨ (key e' = key e ∧ e'.1 < e.1)))
    have henS : e ∉ S_lt := fun h => by
      rcases (Finset.mem_filter.mp h).2.2 with h1 | ⟨_, h1⟩ <;> exact lt_irrefl _ h1
    have hsub : insert e S_lt ⊆ G.filter (fun e' => e'.2 = e.2 ∧ key e' ≤ key e) := by
      intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | h
      · exact Finset.mem_filter.mpr ⟨he, rfl, le_rfl⟩
      · have h' := Finset.mem_filter.mp h
        refine Finset.mem_filter.mpr ⟨h'.1, h'.2.1, ?_⟩
        rcases h'.2.2 with h1 | ⟨h1, _⟩ <;> omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem henS] at hcard
    have hbud_e := hbud e.2 (key e)
    change rR e + 1 ≤ _ at hcard
    dsimp only [key] at hcard hbud_e
    omega

end E19RankSum

namespace E19RankSumEFL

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
    refine Finset.union_subset ?_ ?_
    · intro y hy; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    · intro y hy; obtain ⟨_, _, hy2⟩ := Finset.mem_biUnion.mp hy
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
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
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
      · exact Finset.mem_inter.mpr ⟨by simp, haTy'.2.1⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (hne_bU p.1 hxb)] at h2
    have := hlin _ hpairL a haL hne; omega
  have hunion : Gx ∪ Ty.biUnion (fun a => a ∩ b) = b := by
    apply Finset.Subset.antisymm
    · refine Finset.union_subset ?_ ?_
      · intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      · intro x hx; obtain ⟨_, _, hxab⟩ := Finset.mem_biUnion.mp hx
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
          have hu : (e ∩ b) ∪ (e ∩ U) = e := by ext z; by_cases hzb : z ∈ b <;> simp [U, hzb]
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hsub2 : ({x, y} : Finset (Fin n)) ⊆ e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hcard_e : e.card = 2 := by
          have := Finset.card_le_card hsub2
          rw [Finset.card_pair (hne_bU x hxb)] at this; omega
        have he_eq : e = {x, y} :=
          (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_e, Finset.card_pair (hne_bU x hxb)])).symm
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, he_eq ▸ heL⟩, rfl⟩
  have := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hGx_card, hTy_card] at this
  exact this

/-- Every `x ∈ B₀` is adjacent in `G` to EVERY `y ∈ U`. -/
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
    have hUeq : (e ∩ U).card = (e ∩ (Finset.univ \ b)).card := rfl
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
    have := Finset.card_le_card hsub2
    rw [Finset.card_pair hxy] at this; omega
  have he_eq : e = {x, y} :=
    (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_e, Finset.card_pair hxy])).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, he_eq ▸ heL⟩

/-- Master shifted-rank bridge (`color_of_shifted_phi`):
given any left-injective `φ : Fin n × Fin n → ℕ` on `G` with `d_x ≤ φ(x, y) < |U|` and
`∀ y ∈ U, ∀ j ∈ [1..|U|], j ≤ #{x ∈ N_G(y) : φ(x, y) < j} + d_y + 1_{d_y = 0}`,
every `(n - 1)`-coloring of `LU \ I₀` extends to a proper `n`-coloring of `L`. -/
theorem color_of_shifted_phi {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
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
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card +
            (if (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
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
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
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
  have hforb_y_dy0 : ∀ y ∈ U, (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 →
      (forbAt y).card ≤ U.card - 2 := by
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
  -- Define rL and B
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let rL : Fin n × Fin n → ℕ := fun e => φ e - dx e.1
  let Bnd : Fin n × Fin n → ℕ := fun e => b.card - dx e.1 + (if dy e.2 = 0 then 1 else 0)
  have hB_le_List : ∀ e ∈ G, Bnd e ≤ (List0 e).card := by
    intro e he
    have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have hyU : e.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    have h1 : (List0 e).card = (n - 1) - (forbAt e.1 ∪ forbAt e.2).card := by
      dsimp only [List0]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : (forbAt e.1 ∪ forbAt e.2).card ≤ (forbAt e.1).card + (forbAt e.2).card :=
      Finset.card_union_le _ _
    have hfx : (forbAt e.1).card ≤ dx e.1 := hforb_x e.1 hxb
    have hdegx : (G.filter (fun p => p.1 = e.1)).card + 2 * dx e.1 ≤ U.card :=
      deg_G_add_two_mul_deg_LU_le L b hlin hxb
    dsimp only [Bnd]
    by_cases hdy0 : dy e.2 = 0
    · rw [if_pos hdy0]
      have hfy := hforb_y_dy0 e.2 hyU hdy0
      omega
    · rw [if_neg hdy0]
      have hfy := hforb_y_all e.2 hyU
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
      by_cases htbig : b.card + (if dy y = 0 then 1 else 0) ≤ t
      · have hle : (G.filter (fun e => e.2 = y ∧ Bnd e - rL e ≤ t)).card ≤
            (G.filter (fun e => e.2 = y)).card :=
          Finset.card_le_card fun e he => by
            have he' := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨he'.1, he'.2.1⟩
        omega
      · set j := b.card + (if dy y = 0 then 1 else 0) - t with hj_def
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
        have hcov_j : j ≤ (G.filter (fun e => e.2 = y ∧ φ e < j)).card + dy y +
            (if dy y = 0 then 1 else 0) := by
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
  -- Assemble full coloring c : L → Fin n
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

/-- Theorem 2 (`color_of_B0_ge_u_sub_one`): closes EVERY large-block complete linear space of
ARBITRARY `D_b` whenever `|U| - 1 ≤ |B₀|` (given any `(n - 1)`-coloring of `LU \ I₀`). -/
theorem color_of_B0_ge_u_sub_one {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
    (hB0_big : (Finset.univ \ b).card - 1 ≤
      (b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), x ∉ a)).card)
    (hI₀_ex : ∃ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ Finset.univ \ b,
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun e => Disjoint e b ∧ y ∈ e)).card ≤ (Finset.univ \ b).card - 2))
    (hcU_all : ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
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
  let B₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  obtain ⟨B₀', hB₀'_sub, hB₀'_card⟩ := Finset.exists_subset_card_eq hB0_big
  let eB : B₀' ≃ Fin (u - 1) := B₀'.equivFin.trans (finCongr hB₀'_card)
  let eU : U ≃ Fin u := U.equivFin
  let φ : Fin n × Fin n → ℕ := fun e =>
    if h : e.1 ∈ B₀' ∧ e.2 ∈ U then ((eU ⟨e.2, h.2⟩).val + (eB ⟨e.1, h.1⟩).val) % u
    else (LU.filter (fun a => e.1 ∈ a)).card + (G.filter (fun e' => e'.1 = e.1 ∧ e'.2 < e.2)).card
  refine color_of_shifted_phi L b hb hsize hlin hcov h2b hu2 φ ?_ ?_ ?_ hI₀_ex hcU_all hranksum hright_sort
  · intro e he
    dsimp only [φ]
    by_cases h : e.1 ∈ B₀' ∧ e.2 ∈ U
    · rw [dif_pos h]
      have hxB0 : e.1 ∈ B₀ := hB₀'_sub h.1
      have hdx0 : (LU.filter (fun a => e.1 ∈ a)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro a ha; exact (Finset.mem_filter.mp hxB0).2 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      have hu_pos : 0 < u := by dsimp only [u, U]; omega
      exact ⟨by change (LU.filter (fun a => e.1 ∈ a)).card ≤ _; omega, Nat.mod_lt _ hu_pos⟩
    · rw [dif_neg h]
      have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
      have hdeg : (G.filter (fun p => p.1 = e.1)).card + 2 * (LU.filter (fun a => e.1 ∈ a)).card ≤ u :=
        deg_G_add_two_mul_deg_LU_le L b hlin hxb
      have hlt : (G.filter (fun e' => e'.1 = e.1 ∧ e'.2 < e.2)).card < (G.filter (fun p => p.1 = e.1)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e' he' => by
          have he'' := Finset.mem_filter.mp he'
          exact Finset.mem_filter.mpr ⟨he''.1, he''.2.1⟩, fun heq => ?_⟩
        have hmem : e ∈ G.filter (fun p => p.1 = e.1) := Finset.mem_filter.mpr ⟨he, rfl⟩
        rw [← heq] at hmem
        exact lt_irrefl _ (Finset.mem_filter.mp hmem).2.2
      exact ⟨by change (LU.filter (fun a => e.1 ∈ a)).card ≤ _; omega, by change _ < u; omega⟩
  · intro e₁ h₁ e₂ h₂ hne h1 heq
    have h2ne : e₁.2 ≠ e₂.2 := fun h => hne (Prod.ext h1 h)
    have h1U : e₁.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2
    have h2U : e₂.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2
    dsimp only [φ] at heq
    by_cases hx : e₁.1 ∈ B₀'
    · have hx2 : e₂.1 ∈ B₀' := h1 ▸ hx
      rw [dif_pos ⟨hx, h1U⟩, dif_pos ⟨hx2, h2U⟩] at heq
      have hBeq : (eB ⟨e₁.1, hx⟩).val = (eB ⟨e₂.1, hx2⟩).val := by
        have hsub : (⟨e₁.1, hx⟩ : B₀') = ⟨e₂.1, hx2⟩ := Subtype.ext h1
        rw [hsub]
      rw [hBeq] at heq
      set a1 := (eU ⟨e₁.2, h1U⟩).val
      set a2 := (eU ⟨e₂.2, h2U⟩).val
      set k0 := (eB ⟨e₂.1, hx2⟩).val
      have ha1 : a1 < u := (eU ⟨e₁.2, h1U⟩).isLt
      have ha2 : a2 < u := (eU ⟨e₂.2, h2U⟩).isLt
      have hk0 : k0 < u := by have := (eB ⟨e₂.1, hx2⟩).isLt; omega
      have haeq : a1 = a2 := by
        have h1' := Nat.div_add_mod (a1 + k0) u
        have h2' := Nat.div_add_mod (a2 + k0) u
        have hd1 : (a1 + k0) / u ≤ 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
        have hd2 : (a2 + k0) / u ≤ 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with d1 | d1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd2 with d2 | d2 <;>
          (rw [d1] at h1'; rw [d2] at h2'; omega)
      exact h2ne (Subtype.mk.inj (eU.injective (Fin.ext haeq)))
    · have hx2 : e₂.1 ∉ B₀' := fun h => hx (h1.symm ▸ h)
      rw [dif_neg (fun h => hx h.1), dif_neg (fun h => hx2 h.1), h1] at heq
      have hcard_eq : (G.filter (fun e' => e'.1 = e₂.1 ∧ e'.2 < e₁.2)).card =
          (G.filter (fun e' => e'.1 = e₂.1 ∧ e'.2 < e₂.2)).card := by omega
      rcases lt_or_gt_of_ne h2ne with hlt | hgt
      · have : (G.filter (fun e' => e'.1 = e₂.1 ∧ e'.2 < e₁.2)).card <
            (G.filter (fun e' => e'.1 = e₂.1 ∧ e'.2 < e₂.2)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e' he' => by
            have he'' := Finset.mem_filter.mp he'
            exact Finset.mem_filter.mpr ⟨he''.1, he''.2.1, lt_trans he''.2.2 hlt⟩, fun h => ?_⟩
          have hmem : e₁ ∈ G.filter (fun e' => e'.1 = e₂.1 ∧ e'.2 < e₂.2) :=
            Finset.mem_filter.mpr ⟨h₁, h1, hlt⟩
          rw [← h] at hmem; exact lt_irrefl _ (Finset.mem_filter.mp hmem).2.2
        omega
      · have : (G.filter (fun e' => e'.1 = e₂.1 ∧ e'.2 < e₂.2)).card <
            (G.filter (fun e' => e'.1 = e₂.1 ∧ e'.2 < e₁.2)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e' he' => by
            have he'' := Finset.mem_filter.mp he'
            exact Finset.mem_filter.mpr ⟨he''.1, he''.2.1, lt_trans he''.2.2 hgt⟩, fun h => ?_⟩
          have hmem : e₂ ∈ G.filter (fun e' => e'.1 = e₂.1 ∧ e'.2 < e₁.2) :=
            Finset.mem_filter.mpr ⟨h₂, rfl, hgt⟩
          rw [← h] at hmem; exact lt_irrefl _ (Finset.mem_filter.mp hmem).2.2
        omega
  · intro y hyU j hj1 hju
    -- At y, the u - 1 elements of B₀' map injectively into range u, missing at most 1 element of range j!
    let my := (eU ⟨y, hyU⟩).val
    let valB : B₀' → ℕ := fun x => (my + (eB x).val) % u
    have hvalB_inj : Function.Injective valB := by
      intro x₁ x₂ heq
      dsimp only [valB] at heq
      have h1 : (eB x₁).val < u := by have := (eB x₁).isLt; omega
      have h2 : (eB x₂).val < u := by have := (eB x₂).isLt; omega
      have hmy : my < u := (eU ⟨y, hyU⟩).isLt
      have hm1 := Nat.div_add_mod (my + (eB x₁).val) u
      have hm2 := Nat.div_add_mod (my + (eB x₂).val) u
      have hd1 : (my + (eB x₁).val) / u ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
      have hd2 : (my + (eB x₂).val) / u ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
      have hveq : (eB x₁).val = (eB x₂).val := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with d1 | d1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd2 with d2 | d2 <;>
          (rw [d1] at hm1; rw [d2] at hm2; omega)
      exact eB.injective (Fin.ext hveq)
    let imgB : Finset ℕ := (Finset.univ : Finset B₀').image valB
    have himgB_sub : imgB ⊆ Finset.range u := fun r hr => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by dsimp only [u, U]; omega))
    have himgB_card : imgB.card = u - 1 := by
      rw [Finset.card_image_of_injective _ hvalB_inj, Finset.card_univ, Fintype.card_coe, hB₀'_card]
    have hinter_ge : j - 1 ≤ (imgB ∩ Finset.range j).card := by
      have h1 := Finset.card_union_add_card_inter imgB (Finset.range j)
      have h2 : (imgB ∪ Finset.range j).card ≤ (Finset.range u).card :=
        Finset.card_le_card (Finset.union_subset himgB_sub (Finset.range_mono hju))
      rw [Finset.card_range, himgB_card] at h1
      rw [Finset.card_range] at h2
      omega
    have hmap_sub : (imgB ∩ Finset.range j).card ≤ (G.filter (fun e => e.2 = y ∧ φ e < j)).card := by
      have hsub2 : ((Finset.univ : Finset B₀').filter (fun x => valB x < j)).image
          (fun x => (x.1, y)) ⊆ G.filter (fun e => e.2 = y ∧ φ e < j) := by
        intro e he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        have hxB0 : x.1 ∈ B₀ := hB₀'_sub x.2
        have heG : (x.1, y) ∈ G :=
          mem_G_of_mem_B0 L b hb hlin hcov (Finset.mem_filter.mp hxB0).1 hyU (Finset.mem_filter.mp hxB0).2
        refine Finset.mem_filter.mpr ⟨heG, rfl, ?_⟩
        dsimp only [φ]; rw [dif_pos ⟨x.2, hyU⟩]
        exact (Finset.mem_filter.mp hx).2
      have hcard_eq : (imgB ∩ Finset.range j).card =
          ((Finset.univ : Finset B₀').filter (fun x => valB x < j)).card := by
        apply Finset.card_bij (fun r hr => Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp hr).1))
        · intro r hr
          have hr' := Finset.mem_inter.mp hr
          have hspec := Classical.choose_spec (Finset.mem_image.mp hr'.1)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hspec.2]; exact Finset.mem_range.mp hr'.2
        · intro r₁ h₁ r₂ h₂ heq
          have hs1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp h₁).1)).2
          have hs2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp h₂).1)).2
          rw [← hs1, ← hs2, heq]
        · intro x hx
          have hlt : valB x < j := (Finset.mem_filter.mp hx).2
          have hmem : valB x ∈ imgB ∩ Finset.range j :=
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, Finset.mem_range.mpr hlt⟩
          refine ⟨valB x, hmem, ?_⟩
          exact hvalB_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hmem).1)).2
      rw [hcard_eq]
      calc ((Finset.univ : Finset B₀').filter (fun x => valB x < j)).card
          = (((Finset.univ : Finset B₀').filter (fun x => valB x < j)).image (fun x => (x.1, y))).card := by
              symm; apply Finset.card_image_of_injOn
              intro x₁ _ x₂ _ h; exact Subtype.ext (congrArg Prod.fst h)
        _ ≤ (G.filter (fun e => e.2 = y ∧ φ e < j)).card := Finset.card_le_card hsub2
    change j ≤ (G.filter (fun e => e.2 = y ∧ φ e < j)).card +
      (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card +
      (if (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0)
    split_ifs <;> omega

end E19RankSumEFL

end

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 5 * b.card + 5 < 3 * n ∧
      (∃ x ∈ b, 2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) ∧
      (∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 2)) →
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
      let B₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
      let m₁ := if B₀.Nonempty then U.card else U.card - 1
      let Bge2 := b.filter (fun x => 2 ≤ (LU.filter (fun a => x ∈ a)).card)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      let Gge2 := G.filter (fun p => p.1 ∈ Bge2)
      (∃ x ∈ b, 3 ≤ (LU.filter (fun e => x ∈ e)).card) ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      (∃ a ∈ LU, (a ∩ b).Nonempty) ∧
      ((U.card ≤ 17 ∨ ∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ (U.card + 5) / 3) →
        B₀.card + 2 ≤ U.card ∧
        ∃ y ∈ U, (b.card - m₁) + (if (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0) <
          (Gge2.filter (fun p => p.2 = y)).card)) →
    (∃ b ∈ L, n ≤ 2 * b.card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro hH1 hH2 n L hn14 hsize hlin hcov hS hge3 hno6 _hlin5 _hLUcard _hLUdeg hhitB hbig hlow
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
  -- Helper: (n - 1)-coloring of LU \ I₀ whenever u <= 17 or D_b <= (u + 5) / 3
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
  -- 1. Close second-block almost-spanning |a cap U| >= u - 2
  by_cases hsec : ∀ b ∈ L, n ≤ 2 * b.card →
      ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        (a ∩ (Finset.univ \ b)).card + 3 ≤ (Finset.univ \ b).card
  swap
  · push Not at hsec
    obtain ⟨b, hb, h2b, a₀, ha₀, habig⟩ := hsec
    have hu7 := hu7_all b hb
    have hbu := hu_eq b
    obtain ⟨cU, hcU⟩ := E19SecondBlockHall.color_LU_almost_spanning_U L b hb hlin (by omega) ha₀ (by omega)
    exact E19LargeBlockR2.color_of_k_le_b L b hb hsize hlin hcov ⟨cU, hcU⟩ (by omega) (by omega) (by omega)
  -- 2. Split D_b <= 2 vs D_b >= 3 (closing D_b <= 1 immediately!)
  by_cases hdb3 : ∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 3 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card
  swap
  · push Not at hdb3
    obtain ⟨b, hb, h2b, hdb2⟩ := hdb3
    have hdb2' : ∀ x ∈ b,
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 2 :=
      fun x hx => by have := hdb2 x hx; omega
    by_cases hdb1 : ∀ x ∈ b,
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 1
    · have hu7 := hu7_all b hb
      exact E19MultiTier.color_of_db_le_one_of_cU L b hb hsize hlin hcov h2b hdb1 (hhitB b hb h2b)
        (hcU_reg b hb h2b (Or.inr fun x hxb => by have := hdb1 x hxb; omega)) hkonig_fin
    · push Not at hdb1
      obtain ⟨x, hxb, hx2⟩ := hdb1
      exact hH1 n L hn14 hsize hlin hcov hno6 ⟨b, hb, h2b, hlow b hb, ⟨x, hxb, by omega⟩, hdb2'⟩
  -- 3. Close |B_0| >= u - 1 in the (u <= 17 \/ D_b <= (u+5)/3) regime
  by_cases hB0_all : ∀ b ∈ L, n ≤ 2 * b.card →
      ((Finset.univ \ b).card ≤ 17 ∨
        ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
          ((Finset.univ \ b).card + 5) / 3) →
      (b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), x ∉ a)).card + 2 ≤
        (Finset.univ \ b).card
  swap
  · have hex : ∃ b ∈ L, n ≤ 2 * b.card ∧
        ((Finset.univ \ b).card ≤ 17 ∨
          ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
            ((Finset.univ \ b).card + 5) / 3) ∧
        (Finset.univ \ b).card - 1 ≤
          (b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), x ∉ a)).card := by
      by_contra hno
      exact hB0_all (fun b hb h2b hreg => by by_contra hlt; exact hno ⟨b, hb, h2b, hreg, by omega⟩)
    obtain ⟨b, hb, h2b, hreg, hB0big⟩ := hex
    have hu7 := hu7_all b hb
    exact E19RankSumEFL.color_of_B0_ge_u_sub_one L b hb hsize hlin hcov h2b (by omega)
      hB0big (E19MultiTier.exists_matching_cover_W L b hb hsize hlin hcov (hhitB b hb h2b))
      (hcU_reg b hb h2b hreg)
      (fun G List rL rR hL hR hlt => E19RankSum.galvin_ranksum_list_coloring G List rL rR hL hR hlt
        (fun H rA rB hiA hiB => E19MultiTier.exists_bipartite_kernel H rA rB hiA hiB))
      (fun G rL B hbud => E19RankSum.exists_right_rank_of_budget_bound G rL B hbud)
  -- 4. Close B_{>=2}-gap in the (u <= 17 \/ D_b <= (u+5)/3) regime
  by_cases hgap_all : ∀ b ∈ L, n ≤ 2 * b.card →
      ((Finset.univ \ b).card ≤ 17 ∨
        ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
          ((Finset.univ \ b).card + 5) / 3) →
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
      let m₁ := if B₀.Nonempty then U.card else U.card - 1
      let Bge2 := b.filter (fun x => 2 ≤ (LU.filter (fun a => x ∈ a)).card)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      let Gge2 := G.filter (fun p => p.1 ∈ Bge2)
      ∃ y ∈ U, (b.card - m₁) + (if (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0) <
        (Gge2.filter (fun p => p.2 = y)).card
  swap
  · have hex : ∃ b ∈ L, n ≤ 2 * b.card ∧
        ((Finset.univ \ b).card ≤ 17 ∨
          ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤
            ((Finset.univ \ b).card + 5) / 3) ∧
        (let U := Finset.univ \ b
         let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
         let B₀ := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
         let m₁ := if B₀.Nonempty then U.card else U.card - 1
         let Bge2 := b.filter (fun x => 2 ≤ (LU.filter (fun a => x ∈ a)).card)
         let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
         let Gge2 := G.filter (fun p => p.1 ∈ Bge2)
         ∀ y ∈ U, (Gge2.filter (fun p => p.2 = y)).card ≤
           (b.card - m₁) + (if (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0)) := by
      by_contra hno
      exact hgap_all (fun b hb h2b hreg => by
        by_contra hnot
        exact hno ⟨b, hb, h2b, hreg, fun y hy => by by_contra hgt; exact hnot ⟨y, hy, Nat.lt_of_not_ge hgt⟩⟩)
    obtain ⟨b, hb, h2b, hreg, hgap⟩ := hex
    exact E19MultiTier.color_of_Bge2_le_gap L b hb hsize hlin hcov h2b (hhitB b hb h2b)
      hgap (hcU_reg b hb h2b hreg) hkonig_fin
  -- 5. Hand off to H2 (D_b >= 3)
  exact hH2 n L hn14 hsize hlin hcov hS hge3 hno6 hlow
    (fun b hb h2b => ⟨hdb3 b hb h2b, hsec b hb h2b, hhitB b hb h2b,
      fun hreg => ⟨hB0_all b hb h2b hreg, hgap_all b hb h2b hreg⟩⟩) hbig

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1
