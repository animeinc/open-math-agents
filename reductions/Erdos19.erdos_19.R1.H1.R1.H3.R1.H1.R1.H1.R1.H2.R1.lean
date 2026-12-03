import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction `R1` of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2` (`D_b >= 3` on `H1`: Sharp Chromatic, `k = |b| + 2`, Shifted-Rank, and Hall Peel)

Exports `E19ChangLawlerSharpPlus` (`9*u - 18 + 4*D < 5*q`), `E19SmallOutsidePlus2` (`k = |b| + 2`
matching extension for arbitrary `D_b`), `E19H1Db3ShiftedRank` (two-stage Galvin + shifted-rank
closures for `B_{>=3}`-gap, `B_{>=4}`-gap, and `D_b = 3`), and `E19UlowHall`, and proves unconditionally
on `H1.R1.H2`:
1. Every `H1`-block `b` satisfies `|b| + (if 8 <= u then 2 else 1) < (9*u - 18 + 4*((u - 2)/2))/5 + 1`
   (closing `(u = 7, |b| = 10)` and tightening every `u >= 8` by `-1` to `-2`),
2. `not (B_{>=3}-gap /\ C_1)` and `not (B_{>=4}-gap /\ C_1 /\ C_2)` for every `H1`-block `b`,
3. `UlowHall` (`s = 0` and `s = 1`) for every `H1`-block `b` and `r >= D_b`,
4. Splits cleanly into:
   - `H1`: `D_b = 3` narrow band (`|b| = 3*u/2 - 2` for even `u >= 10`, `|b| in {(3*u-5)/2, (3*u-3)/2}`
     for odd `u >= 9`, `(7, {8, 9})`, `(8, {10, 11})`, plus `not (C_1 /\ C_2)`, `not (B_3-gap /\ C_1)`,
     `exists y, dy y <= 2`, `2 <= |{y : dy y <= 3}|`),
   - `H2`: `D_b >= 4` band (automatically `8 <= u`, plus `|b| + 2 < q_new(u)`, `not (B_{>=3}-gap /\ C_1)`,
     `not (B_{>=4}-gap /\ C_1 /\ C_2)`, and `UlowHall`).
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

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 3 * n ≤ 5 * b.card + 5 ∧
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let B₀ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)
      let B₁ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)
      let B₂ := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 2)
      let B₃ := b.filter (fun x => 3 ≤ (LU.filter (fun a => x ∈ a)).card)
      let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
      let Ule1 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1)
      let U2 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 2)
      (∃ x ∈ b, 3 ≤ (LU.filter (fun e => x ∈ e)).card) ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 3) ∧
      b.card + (if 9 ≤ U.card then 2 else 1) < (if 8 ≤ U.card then (3 * U.card + 3) / 2 else 11) ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      B₀.card + 2 ≤ U.card ∧ B₀.card + B₁.card + 1 ≤ U.card ∧
      (∃ y ∈ U, (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 2) ∧
      2 ≤ (U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 3)).card ∧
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
    (∀ b ∈ L, n ≤ 2 * b.card → 3 * n ≤ 5 * b.card + 5 →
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
      8 ≤ U.card ∧
      (∃ x ∈ b, 4 ≤ dx x) ∧
      b.card + 2 < (9 * U.card - 18 + 4 * ((U.card - 2) / 2)) / 5 + 1 ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      B₀.card + 2 ≤ U.card ∧ B₀.card + B₁.card + 1 ≤ U.card ∧
      ¬ ((∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge3)).filter (fun p => p.2 = y)).card ≤ b.card - U.card) ∧
        (Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card)) ∧
      ¬ ((∀ y ∈ U, ((G.filter (fun p => p.1 ∈ Bge4)).filter (fun p => p.2 = y)).card ≤ b.card - U.card) ∧
        (Ule1.card ≤ 2 * B₀.card ∨ Ule1.card + 1 ≤ 2 * B₀.card + B₁.card) ∧
        ((Ule1.card = 0 ∧ U2.card ≤ 3 * B₀.card) ∨
          2 * Ule1.card + U2.card + 4 ≤ 3 * B₀.card + 2 * B₁.card + B₂.card))) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 3 * n ≤ 5 * b.card + 5) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 n L hn14 hsize hlin hcov hS hge3 hno6 hlarge hH1_all hH1ex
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
  have hkonig_sub : ∀ (H : Finset (Fin n × Fin n)) (d : ℕ),
      (∀ x, (H.filter (fun p => p.1 = x)).card ≤ d) →
      (∀ y, (H.filter (fun p => p.2 = y)).card ≤ d) →
      ∃ c : H → Fin d, ∀ e₁ e₂ : H, e₁ ≠ e₂ → (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → c e₁ ≠ c e₂ := by
    intro H d hL hR
    obtain ⟨c, hcL, hcR⟩ := E19AsympBlock.bipartite_edge_coloring H d hL hR
    exact ⟨c, fun e₁ e₂ hne hsh => by rcases hsh with h | h; exact hcL e₁ e₂ hne h; exact hcR e₁ e₂ hne h⟩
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
  -- Helper: B₀ / B₁ cardinality bounds on any H1-block b
  have hB0_B1_of_H1 : ∀ b ∈ L, n ≤ 2 * b.card → 3 * n ≤ 5 * b.card + 5 →
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)).card + 2 ≤ U.card ∧
      (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card ≤ 1)).card + 1 ≤ U.card := by
    intro b hb h2b h35 U LU
    have hbu := hu_eq b
    have hu7 := hu7_all b hb
    obtain ⟨_, hB0_u, hgap⟩ := hH1_all b hb h2b h35
    have hB0_eq : b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0) =
        b.filter (fun x => ∀ a ∈ LU, x ∉ a) := by
      ext x; simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact ⟨fun ⟨hxb, h⟩ => ⟨hxb, fun a ha hxa => h a ⟨ha, hxa⟩⟩,
             fun ⟨hxb, h⟩ => ⟨hxb, fun a ⟨ha, hxa⟩ => h a ha hxa⟩⟩
    have hB0_le : (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0)).card + 2 ≤ U.card := by
      rw [hB0_eq]; exact hB0_u
    refine ⟨hB0_le, ?_⟩
    obtain ⟨y, hyU, hygt⟩ := hgap
    let Bge2 := b.filter (fun x => 2 ≤ (LU.filter (fun a => x ∈ a)).card)
    let Ble1 := b.filter (fun x => (LU.filter (fun a => x ∈ a)).card ≤ 1)
    let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    let Gge2 := G.filter (fun p => p.1 ∈ Bge2)
    have hGge2_le : (Gge2.filter (fun p => p.2 = y)).card ≤ Bge2.card := by
      have hinj : Set.InjOn Prod.fst (Gge2.filter (fun p => p.2 = y) : Set (Fin n × Fin n)) := by
        intro p₁ h₁ p₂ h₂ h
        exact Prod.ext h ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card fun x hx => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hpart : Ble1.card + Bge2.card = b.card := by
      have hd : Disjoint Ble1 Bge2 := Finset.disjoint_left.mpr fun x h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext x; simp only [Ble1, Bge2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with h | h <;> exact h.1,
             fun hxb => by by_cases h1 : (LU.filter (fun a => x ∈ a)).card ≤ 1; exact Or.inl ⟨hxb, h1⟩; exact Or.inr ⟨hxb, by omega⟩⟩
    change (b.card - (if (b.filter (fun x => ∀ a ∈ LU, x ∉ a)).Nonempty then U.card else U.card - 1)) +
        (if (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 then 1 else 0) <
        (Gge2.filter (fun p => p.2 = y)).card at hygt
    change Ble1.card + 1 ≤ U.card
    by_cases hne : (b.filter (fun x => ∀ a ∈ LU, x ∉ a)).Nonempty
    · rw [if_pos hne] at hygt; omega
    · rw [if_neg hne] at hygt; omega
  -- Helper: unconditional (n - 1)-coloring of LU \ I₀ on any H1-block b
  have hcU_H1 : ∀ b ∈ L, n ≤ 2 * b.card → 3 * n ≤ 5 * b.card + 5 →
      ∀ I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        ∃ cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1),
          ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
    intro b hb h2b h35 I₀ _
    have hu7 := hu7_all b hb
    have hbu := hu_eq b
    obtain ⟨c, hc⟩ := E19ChangLawlerSharpPlus.color_LU_eleven_fifths_plus L b hb hlin hu7
    have hq_le : (9 * (Finset.univ \ b).card - 18 + 4 * (((Finset.univ \ b).card - 2) / 2)) / 5 + 1 ≤ n - 1 := by omega
    exact ⟨fun A => ⟨(c ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).val,
        lt_of_lt_of_le (c ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩).isLt hq_le⟩,
      fun A B hne hmeet heq => hc ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
        (Fin.ext (by simpa using congrArg Fin.val heq))⟩
  -- Helper: close any H1-block b with a proper k-coloring of LU and k <= |b| + 2 + hpoly
  have hclose_k2 : ∀ (b : Finset (Fin n)) (k : ℕ), b ∈ L → n ≤ 2 * b.card → 3 * n ≤ 5 * b.card + 5 →
      (∃ cU : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) → Fin k,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) →
      k ≤ b.card + 2 →
      (Finset.univ \ b).card + 2 ≤ b.card →
      (((Finset.univ \ b).card - 4) * (3 * (Finset.univ \ b).card - 5) +
        ((Finset.univ \ b).card - 5) * ((Finset.univ \ b).card * ((Finset.univ \ b).card - 1)) ≤
        ((Finset.univ \ b).card - 5) * ((b.card + 2) * ((Finset.univ \ b).card - 2))) →
      ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro b k hb h2b h35 hcU0 hkb2 hb_u2 hpoly
    have hu7 := hu7_all b hb
    have hbu := hu_eq b
    have hhit := (hlarge b hb h2b).2.2.2.2
    obtain ⟨I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hI₀_deg⟩ :=
      E19MultiTier.exists_matching_cover_W L b hb hsize hlin hcov hhit
    obtain ⟨cU₀, hcU₀⟩ := hcU0
    let LU' := ((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀
    let cU_res : ↑LU' → Fin k := fun A => cU₀ ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩
    have hcU_res : ∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU_res A ≠ cU_res B := fun A B hne hmeet =>
      hcU₀ ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
    obtain ⟨k', cU, hk'_le, hcU, hsurj⟩ :=
      E19SmallOutsidePlus.shrink_to_surjective (fun A B : ↑LU' => (A.1 ∩ B.1).Nonempty) cU_res hcU_res
    by_cases hlt : k' + 1 ≤ b.card
    · exact E19AsympBlock.color_of_small_outside L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw ⟨cU, hcU⟩ hlt
    by_cases heq0 : k' = b.card
    · obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
        E19SmallOutsidePlus.exists_matchings_eq L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b
          cU hcU heq0 (by omega) (by omega)
      exact E19DeWerra.assemble_b_coloring L b hb hsize hlin I₀ hI₀_sub hI₀_disj_b hI₀_pw
        cU hcU (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R
    by_cases heq1 : k' = b.card + 1
    · obtain ⟨M, hMG, hMmatch, hMavoid, hMdisj, hG'L, hG'R⟩ :=
        E19SmallOutsidePlus.exists_matchings_plus1 L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b
          cU hcU hsurj heq1 (by omega) (by omega) (E19LargeBlockR2.quad_of_u7_b_ge_u_add2 hu7 hb_u2)
      exact E19DeWerra.assemble_b_coloring L b hb hsize hlin I₀ hI₀_sub hI₀_disj_b hI₀_pw
        cU hcU (by omega) M hMG hMmatch hMavoid hMdisj hG'L hG'R
    have heq2 : k' = b.card + 2 := by omega
    obtain ⟨hB0_le, hB01_le⟩ := hB0_B1_of_H1 b hb h2b h35
    exact E19SmallOutsidePlus2.color_of_k_eq_b_add_two_of_B0_B1 L b hb hsize hlin hcov
      I₀ hI₀_sub hI₀_disj_b hI₀_pw hI₀_deg cU hcU hsurj heq2 (by omega)
      (by omega) (by omega) hpoly hkonig_sub
  -- 1. Upgraded 11u/5 + k <= |b| + 2 closure for ALL H1-blocks
  by_cases h11p : ∀ b ∈ L, n ≤ 2 * b.card → 3 * n ≤ 5 * b.card + 5 →
      b.card + (if 8 ≤ (Finset.univ \ b).card then 2 else 1) <
        (9 * (Finset.univ \ b).card - 18 + 4 * (((Finset.univ \ b).card - 2) / 2)) / 5 + 1
  swap
  · push Not at h11p
    obtain ⟨b, hb, h2b, h35, hbig⟩ := h11p
    have hu7 := hu7_all b hb
    have hbu := hu_eq b
    obtain ⟨cU, hcU⟩ := E19ChangLawlerSharpPlus.color_LU_eleven_fifths_plus L b hb hlin hu7
    by_cases hu8 : 8 ≤ (Finset.univ \ b).card
    · rw [if_pos hu8] at hbig
      have hb_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by omega
      exact hclose_k2 b _ hb h2b h35 ⟨cU, hcU⟩ hbig hb_u2
        (E19SmallOutsidePlus2.arith_plus2_obs_eleven_fifths hu8 (by omega))
    · rw [if_neg hu8] at hbig
      have hu7eq : (Finset.univ \ b).card = 7 := by omega
      have hb_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by rw [hu7eq] at hbig ⊢; omega
      exact E19LargeBlockR2.color_of_k_le_b_add_one L b hb hsize hlin hcov ⟨cU, hcU⟩
        hbig (by omega) (by omega) (E19LargeBlockR2.quad_of_u7_b_ge_u_add2 hu7 hb_u2)
  -- 2. Shifted-rank B_{>=3}-gap + C_1 closure for ALL H1-blocks
  by_cases hno_g3 : ∀ b ∈ L, n ≤ 2 * b.card → 3 * n ≤ 5 * b.card + 5 →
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
  · have hex : ∃ b ∈ L, n ≤ 2 * b.card ∧ 3 * n ≤ 5 * b.card + 5 ∧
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
      exact hno_g3 (fun b hb h2b h35 hpair => hno ⟨b, hb, h2b, h35, hpair⟩)
    obtain ⟨b, hb, h2b, h35, hgap3, hC1⟩ := hex
    have hu7 := hu7_all b hb
    have hhit := (hlarge b hb h2b).2.2.2.2
    exact E19H1Db3ShiftedRank.color_of_Bge3_le_gap_and_C2 L b hb hsize hlin hcov h2b (by omega)
      hgap3 hC1 (E19MultiTier.exists_matching_cover_W L b hb hsize hlin hcov hhit)
      (hcU_H1 b hb h2b h35) hveq hgalvin_mt hranksum hright_sort
  -- 3. Shifted-rank B_{>=4}-gap + C_1 + C_2 closure for ALL H1-blocks
  by_cases hno_g4 : ∀ b ∈ L, n ≤ 2 * b.card → 3 * n ≤ 5 * b.card + 5 →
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
  · have hex : ∃ b ∈ L, n ≤ 2 * b.card ∧ 3 * n ≤ 5 * b.card + 5 ∧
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
      exact hno_g4 (fun b hb h2b h35 htriple => hno ⟨b, hb, h2b, h35, htriple⟩)
    obtain ⟨b, hb, h2b, h35, hgap4, hC1, hC2⟩ := hex
    have hu7 := hu7_all b hb
    have hhit := (hlarge b hb h2b).2.2.2.2
    exact E19H1Db3ShiftedRank.color_of_Bge4_le_gap_and_C3 L b hb hsize hlin hcov h2b (by omega)
      hgap4 hC1 hC2 (E19MultiTier.exists_matching_cover_W L b hb hsize hlin hcov hhit)
      (hcU_H1 b hb h2b h35) hveq hgalvin_mt hranksum hright_sort
  -- 4. Split D_b = 3 vs D_b >= 4
  by_cases hdb4 : ∀ b ∈ L, n ≤ 2 * b.card → 3 * n ≤ 5 * b.card + 5 →
      ∃ x ∈ b, 4 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card
  · -- Case D_b >= 4: first prove 8 <= U.card for every H1-block!
    have hu8_all : ∀ b ∈ L, n ≤ 2 * b.card → 3 * n ≤ 5 * b.card + 5 → 8 ≤ (Finset.univ \ b).card := by
      intro b hb h2b h35
      obtain ⟨x, hxb, hx4⟩ := hdb4 b hb h2b h35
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
    exact hH2 n L hn14 hsize hlin hcov hS hge3 hno6
      (fun b hb h2b h35 => by
        have hu8 := hu8_all b hb h2b h35
        have h11b := h11p b hb h2b h35
        rw [if_pos hu8] at h11b
        obtain ⟨hB0_le, hB01_le⟩ := hB0_B1_of_H1 b hb h2b h35
        have hB01_split :
            (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
            (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card =
            (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 1)).card := by
          let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)
          have hd : Disjoint (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0))
              (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)) :=
            Finset.disjoint_left.mpr fun x h0 h1 => by
              have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; dsimp only [LU]
          exact ⟨fun h => by rcases h with ⟨hxb, h0⟩ | ⟨hxb, h1⟩ <;> exact ⟨hxb, by omega⟩,
                 fun ⟨hxb, hle⟩ => by by_cases h0 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0; exact Or.inl ⟨hxb, h0⟩; exact Or.inr ⟨hxb, by omega⟩⟩
        exact ⟨hu8, hdb4 b hb h2b h35, h11b, (hlarge b hb h2b).2.1, hB0_le,
          (by dsimp only; rw [hB01_split]; exact hB01_le),
          hno_g3 b hb h2b h35, hno_g4 b hb h2b h35⟩)
      hH1ex
  · -- Case D_b = 3: extract witness block b and close narrow band + UlowHall + C3
    push Not at hdb4
    obtain ⟨b, hb, h2b, h35, hdb3_lt⟩ := hdb4
    have hdb3 : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 3 :=
      fun x hx => by have := hdb3_lt x hx; omega
    have hu7 := hu7_all b hb
    have hbu := hu_eq b
    have hhit := (hlarge b hb h2b).2.2.2.2
    have hI₀_ex := E19MultiTier.exists_matching_cover_W L b hb hsize hlin hcov hhit
    -- 4a. Close D_b = 3 narrow-band upper bound on |b|
    by_cases hdb3_band : b.card + (if 9 ≤ (Finset.univ \ b).card then 2 else 1) <
        (if 8 ≤ (Finset.univ \ b).card then (3 * (Finset.univ \ b).card + 3) / 2 else 11)
    swap
    · by_cases hu8 : 8 ≤ (Finset.univ \ b).card
      · rw [if_pos hu8] at hdb3_band
        have hmin1 : min 2 (((Finset.univ \ b).card - 3) / 3) ≤ 2 := min_le_left _ _
        have hmin2 : min 2 (((Finset.univ \ b).card - 2) / 2) = 2 := by omega
        obtain ⟨cU, hcU⟩ := E19ChangLawlerSharpPlus.color_LU_sharp_plus (db := 2)
          (q := (3 * (Finset.univ \ b).card + 3) / 2) L b hb hlin
          (fun x hxb => by have := hdb3 x hxb; omega) (by omega)
          (by omega)
          (by rw [hmin2]; omega)
          (by rw [hmin2]; omega)
          (Or.inr (by rw [hmin2]; omega))
        by_cases hu9 : 9 ≤ (Finset.univ \ b).card
        · rw [if_pos hu9] at hdb3_band
          have hb_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by omega
          have hpoly : ((Finset.univ \ b).card - 4) * (3 * (Finset.univ \ b).card - 5) +
              ((Finset.univ \ b).card - 5) * ((Finset.univ \ b).card * ((Finset.univ \ b).card - 1)) ≤
              ((Finset.univ \ b).card - 5) * ((b.card + 2) * ((Finset.univ \ b).card - 2)) := by
            by_cases hu10 : 10 ≤ (Finset.univ \ b).card
            · exact E19SmallOutsidePlus2.arith_plus2_obs_H1 hu10 (by omega)
            · have hu9eq : (Finset.univ \ b).card = 9 := by omega
              rw [hu9eq] at hdb3_band ⊢; omega
          exact hclose_k2 b _ hb h2b h35 ⟨cU, hcU⟩ (by omega) hb_u2 hpoly
        · rw [if_neg hu9] at hdb3_band
          have hb_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by omega
          exact E19LargeBlockR2.color_of_k_le_b_add_one L b hb hsize hlin hcov ⟨cU, hcU⟩
            (by omega) (by omega) (by omega) (E19LargeBlockR2.quad_of_u7_b_ge_u_add2 hu7 hb_u2)
      · have h11b := h11p b hb h2b h35
        have hu7eq : (Finset.univ \ b).card = 7 := by omega
        rw [if_neg hu8, if_neg (by omega : ¬ 9 ≤ (Finset.univ \ b).card)] at hdb3_band
        rw [if_neg hu8] at h11b
        rw [hu7eq] at h11b
        have h11val : (9 * 7 - 18 + 4 * ((7 - 2) / 2)) / 5 + 1 = 11 := by decide
        rw [h11val] at h11b
        exact (hdb3_band h11b).elim
    -- 4b. Close UlowHall s = 0, r = 3 (exists y in U, dy y <= 2)
    by_cases hdy_le2 : ∃ y ∈ Finset.univ \ b,
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 2
    swap
    · push Not at hdy_le2
      exact E19UlowHall.color_of_Ulow_hall_peel L b hb hsize hlin hcov h2b hhit 3 hdb3
        ∅ (Finset.empty_subset _)
        (fun y hy => by have := hdy_le2 y (Finset.mem_sdiff.mp hy).1; simp; omega)
        (Or.inl Finset.card_empty) hI₀_ex (hcU_H1 b hb h2b h35)
        (fun G m Bact hL hB List hlist => E19MultiTier.galvin_multitier_list_coloring G m Bact hL hB List
          (fun e he => by have := hlist e he; split_ifs at this ⊢ <;> omega) hkonig_fin)
    -- 4c. Close UlowHall s = 1, r = 3 (2 <= |{y in U : dy y <= 3}|)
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
        (Or.inr (by omega)) hI₀_ex (hcU_H1 b hb h2b h35)
        (fun G m Bact hL hB List hlist => E19MultiTier.galvin_multitier_list_coloring G m Bact hL hB List
          (fun e he => by have := hlist e he; split_ifs at this ⊢ <;> omega) hkonig_fin)
    -- 4d. Close D_b = 3 with C_1 /\ C_2 via color_of_db3_C3_cover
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
        hC12.1 hC12.2 hI₀_ex (hcU_H1 b hb h2b h35) hveq hgalvin_mt hranksum hright_sort
    -- 4e. Dispatch to H1 (D_b = 3 narrow band)
    obtain ⟨hB0_le, hB01_le⟩ := hB0_B1_of_H1 b hb h2b h35
    have hB01_split :
        (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0)).card +
        (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 1)).card =
        (b.filter (fun x => (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 1)).card := by
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)
      have hd : Disjoint (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 0))
          (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 1)) :=
        Finset.disjoint_left.mpr fun x h0 h1 => by
          have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; dsimp only [LU]
      exact ⟨fun h => by rcases h with ⟨hxb, h0⟩ | ⟨hxb, h1⟩ <;> exact ⟨hxb, by omega⟩,
             fun ⟨hxb, hle⟩ => by by_cases h0 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0; exact Or.inl ⟨hxb, h0⟩; exact Or.inr ⟨hxb, by omega⟩⟩
    exact hH1 n L hn14 hsize hlin hcov hno6 ⟨b, hb, h2b, h35,
      (hH1_all b hb h2b h35).1, hdb3, hdb3_band, (hlarge b hb h2b).2.1, hB0_le,
      (by change (b.filter _).card + (b.filter _).card + 1 ≤ _; omega),
      hdy_le2, hdy_le3, hno_C12, hno_g3 b hb h2b h35⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
