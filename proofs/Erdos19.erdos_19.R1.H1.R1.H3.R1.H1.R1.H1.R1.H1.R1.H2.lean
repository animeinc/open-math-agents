import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2` (`D_b = 2` Large-`T_full` regime on `H1`)

Closes `H2` (`18 <= u` and `(3 * (u - |T_full|)) / 2 <= |T_full| - 1`) completely via
`E19Db2LargeT.color_of_large_Tfull_of_I0` + `E19EdgeOverlapTov`.
-/

section

open Finset
open scoped Classical BigOperators

namespace E19EdgeOverlapTov

open E19EdgeOverlapBase

/- ## Section 4: Theorem 1 Engine (`D = u - 2` with Universal `T_ov` Overlap & `B₀` 1-Edge Peel) -/

/-- Theorem 1 Equitable Engine (`color_of_universal_Tov_B0_peel`):
In any `D_b ≤ 2` large-block space (`4 ≤ u ≤ |b|`), given `I₀`, a proper `(n - 1)`-coloring `cU`
of `LU \ I₀`, `bonus y`, and a subset `T_ov ⊆ U` such that:
- every `p ∈ T_ov` has `1 ≤ dy p + bonus p` and EVERY `x ∈ B₂` with `(x, p) ∈ G` satisfies
  `1 ≤ (forbAt x ∩ forbAt p).card`,
- `E01_B0, M_top1 ⊆ G` are disjoint matchings covering every `x ∈ B₀` once each
  (with `E01_B0` using `rL = 0` and `M_top1` using `rL = u - 1`),
- every `y ∈ U \ T_ov` has `2 ≤ deg_{E01_B0}(y) + dy y + bonus y` and `deg_{M_top1}(y) = 0`,
- every `p ∈ T_ov` has `u - 2 ≤ deg_{G \ (E01_B0 ∪ M_top1)}(p)`,
then `L` admits a proper `n`-coloring! -/
theorem color_of_universal_Tov_B0_peel {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu4 : 4 ≤ (Finset.univ \ b).card)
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
    (T_ov : Finset (Fin n))
    (hTov_one : ∀ y ∈ T_ov,
      1 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y)
    (hTov_ov : ∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 2 →
      e.2 ∈ T_ov →
      1 ≤
        ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
            (fun A => e.1 ∈ A.1)).image cU) ∩
         (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
            (fun A => e.2 ∈ A.1)).image cU)).card)
    (E01_B0 M_top1 : Finset (Fin n × Fin n))
    (hE01_sub : E01_B0 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hM1_sub : M_top1 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hEM_disj : Disjoint E01_B0 M_top1)
    (hE01_B0 : ∀ e ∈ E01_B0,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0)
    (hM1_B0 : ∀ e ∈ M_top1,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0)
    (hE01_degL : ∀ x : Fin n, (E01_B0.filter (fun e => e.1 = x)).card ≤ 1)
    (hM1_degL : ∀ x : Fin n, (M_top1.filter (fun e => e.1 = x)).card ≤ 1)
    (hB0_cov : ∀ x ∈ b,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0 →
      (E01_B0.filter (fun e => e.1 = x)).card = 1 ∧ (M_top1.filter (fun e => e.1 = x)).card = 1)
    (hM1_in_Tov : ∀ e ∈ M_top1, e.2 ∈ T_ov)
    (hNotTov_cov : ∀ y ∈ Finset.univ \ b, y ∉ T_ov →
      2 ≤ (E01_B0.filter (fun e => e.2 = y)).card +
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
            (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y)
    (hTov_deg : ∀ y ∈ T_ov,
      (Finset.univ \ b).card - 2 ≤
        ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
          (E01_B0 ∪ M_top1)).filter (fun e => e.2 = y)).card)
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
  have hu4' : 4 ≤ u := hu4
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  let G' : Finset (Fin n × Fin n) := G \ (E01_B0 ∪ M_top1)
  have hG'_L : ∀ x : Fin n, (G'.filter (fun e => e.1 = x)).card ≤ u - 2 := by
    intro x
    by_cases hxb : x ∈ b
    · have hdegG : (G.filter (fun e => e.1 = x)).card + 2 * dx x ≤ u :=
        deg_G_add_two_mul_deg_LU_le L b hlin hxb
      by_cases hdx0 : dx x = 0
      · obtain ⟨he1, hm1⟩ := hB0_cov x hxb hdx0
        have hdisj1 : Disjoint (G'.filter (fun e => e.1 = x))
            ((E01_B0 ∪ M_top1).filter (fun e => e.1 = x)) :=
          Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
        have hpart : (G'.filter (fun e => e.1 = x)).card +
            ((E01_B0 ∪ M_top1).filter (fun e => e.1 = x)).card =
            (G.filter (fun e => e.1 = x)).card := by
          rw [← Finset.card_union_of_disjoint hdisj1]
          congr 1; ext e
          simp only [G', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨hG, _⟩, hx⟩ | ⟨hU, hx⟩)
            · exact ⟨hG, hx⟩
            · exact ⟨(Finset.union_subset hE01_sub hM1_sub) (Finset.mem_union.mpr hU), hx⟩
          · rintro ⟨hG, hx⟩
            by_cases hU : e ∈ E01_B0 ∪ M_top1
            · exact Or.inr ⟨Finset.mem_union.mp hU, hx⟩
            · exact Or.inl ⟨⟨hG, fun h => hU (Finset.mem_union.mpr h)⟩, hx⟩
        have hdisjEMx : Disjoint (E01_B0.filter (fun e => e.1 = x)) (M_top1.filter (fun e => e.1 = x)) :=
          Finset.disjoint_left.mpr fun e h1 h2 =>
            Finset.disjoint_left.mp hEM_disj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
        have hEM_card : ((E01_B0 ∪ M_top1).filter (fun e => e.1 = x)).card =
            (E01_B0.filter (fun e => e.1 = x)).card + (M_top1.filter (fun e => e.1 = x)).card := by
          rw [← Finset.card_union_of_disjoint hdisjEMx, Finset.filter_union]
        omega
      · have hle : (G'.filter (fun e => e.1 = x)).card ≤ (G.filter (fun e => e.1 = x)).card :=
          Finset.card_le_card fun e he =>
            Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
        omega
    · have hemp : G'.filter (fun e => e.1 = x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        exact hxb ((Finset.mem_filter.mp he).2 ▸
          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨c', hc'_L, hc'_eq⟩ := hveq G' (u - 2) (by omega) hG'_L
  let rL : Fin n × Fin n → ℕ := fun e =>
    if e ∈ E01_B0 then 0
    else if e ∈ M_top1 then u - 1
    else if hG' : e ∈ G' then
      if dx e.1 = 0 then (c' ⟨e, hG'⟩).val + 1 else (c' ⟨e, hG'⟩).val
    else 0
  let ov : Fin n × Fin n → ℕ := fun e =>
    if dx e.1 = 2 ∧ e.2 ∈ T_ov then 1 else 0
  refine color_of_edge_overlap_phi L b hb hsize hlin hcov h2b (le_trans (by decide) hu4) I₀ hI₀_sub hI₀_disj_b
    hI₀_pw cU hcU bonus hbonus rL ov ?_ ?_ ?_ ?_ ?_ hranksum hright_sort
  · intro e he
    dsimp only [ov]
    split_ifs with h
    · exact hTov_ov e he h.1 h.2
    · exact Nat.zero_le _
  · intro e _
    dsimp only [ov]; split_ifs with h
    · have := h.1; dsimp only [dx, LU, U] at this; omega
    · exact Nat.zero_le _
  · intro e₁ h₁ e₂ h₂ hne h1eq heq
    have hE12 : e₁ ∈ E01_B0 → e₂ ∈ E01_B0 → False := fun he1 he2 => by
      have hsub : ({e₁, e₂} : Finset (Fin n × Fin n)) ⊆ E01_B0.filter (fun e => e.1 = e₁.1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨he1, rfl⟩
        · exact Finset.mem_filter.mpr ⟨he2, h1eq.symm⟩
      have := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
      have := hE01_degL e₁.1; omega
    have hM12 : e₁ ∈ M_top1 → e₂ ∈ M_top1 → False := fun hm1 hm2 => by
      have hsub : ({e₁, e₂} : Finset (Fin n × Fin n)) ⊆ M_top1.filter (fun e => e.1 = e₁.1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hm1, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hm2, h1eq.symm⟩
      have := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
      have := hM1_degL e₁.1; omega
    dsimp only [rL] at heq
    by_cases hE1 : e₁ ∈ E01_B0 <;> by_cases hE2 : e₂ ∈ E01_B0
    · exact hE12 hE1 hE2
    · rw [if_pos hE1, if_neg hE2] at heq
      have hdx0 : dx e₂.1 = 0 := h1eq ▸ hE01_B0 e₁ hE1
      by_cases hM2 : e₂ ∈ M_top1
      · rw [if_pos hM2] at heq; omega
      · have hG'2 : e₂ ∈ G' := Finset.mem_sdiff.mpr ⟨h₂, fun h => by
          rcases Finset.mem_union.mp h with h' | h' <;> contradiction⟩
        rw [if_neg hM2, dif_pos hG'2, if_pos hdx0] at heq; omega
    · rw [if_neg hE1, if_pos hE2] at heq
      have hdx0 : dx e₁.1 = 0 := h1eq.symm ▸ hE01_B0 e₂ hE2
      by_cases hM1 : e₁ ∈ M_top1
      · rw [if_pos hM1] at heq; omega
      · have hG'1 : e₁ ∈ G' := Finset.mem_sdiff.mpr ⟨h₁, fun h => by
          rcases Finset.mem_union.mp h with h' | h' <;> contradiction⟩
        rw [if_neg hM1, dif_pos hG'1, if_pos hdx0] at heq; omega
    · rw [if_neg hE1, if_neg hE2] at heq
      by_cases hM1 : e₁ ∈ M_top1 <;> by_cases hM2 : e₂ ∈ M_top1
      · exact hM12 hM1 hM2
      · have hG'2 : e₂ ∈ G' := Finset.mem_sdiff.mpr ⟨h₂, fun h => by
          rcases Finset.mem_union.mp h with h' | h' <;> contradiction⟩
        rw [if_pos hM1, if_neg hM2, dif_pos hG'2] at heq
        have hlt := (c' ⟨e₂, hG'2⟩).isLt
        split_ifs at heq <;> omega
      · have hG'1 : e₁ ∈ G' := Finset.mem_sdiff.mpr ⟨h₁, fun h => by
          rcases Finset.mem_union.mp h with h' | h' <;> contradiction⟩
        rw [if_neg hM1, dif_pos hG'1, if_pos hM2] at heq
        have hlt := (c' ⟨e₁, hG'1⟩).isLt
        split_ifs at heq <;> omega
      · have hG'1 : e₁ ∈ G' := Finset.mem_sdiff.mpr ⟨h₁, fun h => by
          rcases Finset.mem_union.mp h with h' | h' <;> contradiction⟩
        have hG'2 : e₂ ∈ G' := Finset.mem_sdiff.mpr ⟨h₂, fun h => by
          rcases Finset.mem_union.mp h with h' | h' <;> contradiction⟩
        rw [if_neg hM1, if_neg hM2, dif_pos hG'1, dif_pos hG'2, h1eq] at heq
        have hceq : c' ⟨e₁, hG'1⟩ = c' ⟨e₂, hG'2⟩ := Fin.ext (by split_ifs at heq <;> omega)
        exact hc'_L ⟨e₁, hG'1⟩ ⟨e₂, hG'2⟩ (fun h => hne (Subtype.mk.inj h)) h1eq hceq
  · intro e he
    have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have hdx2 : dx e.1 ≤ 2 := hdb e.1 hxb
    dsimp only [rL, ov]
    by_cases hE : e ∈ E01_B0
    · have hdx0 : dx e.1 = 0 := hE01_B0 e hE
      rw [if_pos hE, if_neg (by omega)]; change 0 + dx e.1 - 0 < u; omega
    · rw [if_neg hE]
      by_cases hM : e ∈ M_top1
      · have hdx0 : dx e.1 = 0 := hM1_B0 e hM
        rw [if_pos hM, if_neg (by omega)]; change (u - 1) + dx e.1 - 0 < u; omega
      · have hG'e : e ∈ G' := Finset.mem_sdiff.mpr ⟨he, fun h => by
          rcases Finset.mem_union.mp h with h' | h' <;> contradiction⟩
        rw [if_neg hM, dif_pos hG'e]
        have hlt := (c' ⟨e, hG'e⟩).isLt
        change (if dx e.1 = 0 then (c' ⟨e, hG'e⟩).val + 1 else (c' ⟨e, hG'e⟩).val) + dx e.1 -
          (if dx e.1 = 2 ∧ e.2 ∈ T_ov then 1 else 0) < u
        split_ifs <;> omega
  · intro y hyU j hj1 hju
    change j ≤ u at hju
    change j ≤ (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card + dy y + bonus y
    have hdy_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card :=
      deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
    by_cases hyT : y ∈ T_ov
    · by_cases hj1' : j = 1
      · have := hTov_one y hyT; change 1 ≤ dy y + bonus y at this; omega
      · by_cases hju' : j = u
        · have hall : G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < u) =
              G.filter (fun e => e.2 = y) := by
            ext e; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              refine ⟨h1, h2, ?_⟩
              have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
              have hdx2 : dx e.1 ≤ 2 := hdb e.1 hxb
              dsimp only [rL, ov]
              by_cases hE : e ∈ E01_B0
              · have hdx0 : dx e.1 = 0 := hE01_B0 e hE
                rw [if_pos hE, if_neg (by omega)]; omega
              · rw [if_neg hE]
                by_cases hM : e ∈ M_top1
                · have hdx0 : dx e.1 = 0 := hM1_B0 e hM
                  rw [if_pos hM, if_neg (by omega)]; omega
                · have hG'e : e ∈ G' := Finset.mem_sdiff.mpr ⟨h1, fun h => by
                    rcases Finset.mem_union.mp h with h' | h' <;> contradiction⟩
                  rw [if_neg hM, dif_pos hG'e]
                  have hlt := (c' ⟨e, hG'e⟩).isLt
                  split_ifs <;> omega
          rw [hju', hall]; have := hTov_one y hyT; change 1 ≤ dy y + bonus y at this; omega
        · -- 2 ≤ j ≤ u - 1: every edge e ∈ G' with (c' e).val < j - 1 has rL e + dx e.1 - ov e ≤ (c' e).val + 1 < j!
          have hsub : (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 1)).image Subtype.val ⊆
              G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
            intro e he
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
            have hz' := Finset.mem_filter.mp hz
            have hG : z.1 ∈ G := (Finset.mem_sdiff.mp z.2).1
            have hnotU : z.1 ∉ E01_B0 ∪ M_top1 := (Finset.mem_sdiff.mp z.2).2
            have hnotE : z.1 ∉ E01_B0 := fun h => hnotU (Finset.mem_union_left _ h)
            have hnotM : z.1 ∉ M_top1 := fun h => hnotU (Finset.mem_union_right _ h)
            have hxb : z.1.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).1
            have hdx2 : dx z.1.1 ≤ 2 := hdb z.1.1 hxb
            refine Finset.mem_filter.mpr ⟨hG, hz'.2.1, ?_⟩
            dsimp only [rL, ov]
            rw [if_neg hnotE, if_neg hnotM, dif_pos z.2, Subtype.eta z z.2, hz'.2.1]
            have hltc : (c' z).val < j - 1 := hz'.2.2
            by_cases h0 : dx z.1.1 = 0
            · rw [if_pos h0, if_neg (by omega)]; omega
            · rw [if_neg h0]
              by_cases h2 : dx z.1.1 = 2
              · rw [if_pos ⟨h2, hyT⟩]; omega
              · rw [if_neg (by omega)]; omega
          have hcard_im : ((G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 1)).image Subtype.val).card =
              (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 1)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          have heq_lt := (equitable_fiber_lt_ge (by omega) G' c' hc'_eq y (j - 1) (by omega)).1 (hTov_deg y hyT)
          have hle := (hcard_im ▸ Finset.card_le_card hsub)
          have h1 := hTov_one y hyT; change 1 ≤ dy y + bonus y at h1
          omega
    · -- y ∉ T_ov: M_top1 has NO edges at y, E01_B0 gives φ = 0, and every edge in G' has φ ≤ c' + 2!
      have h2cov := hNotTov_cov y hyU hyT
      change 2 ≤ (E01_B0.filter (fun e => e.2 = y)).card + dy y + bonus y at h2cov
      by_cases hj2 : j ≤ 2
      · have hEsub : E01_B0.filter (fun e => e.2 = y) ⊆
            G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
          intro e he
          have he' := Finset.mem_filter.mp he
          have hdx0 : dx e.1 = 0 := hE01_B0 e he'.1
          refine Finset.mem_filter.mpr ⟨hE01_sub he'.1, he'.2, ?_⟩
          dsimp only [rL, ov]; rw [if_pos he'.1, if_neg (by omega)]; omega
        have hle := Finset.card_le_card hEsub
        omega
      · -- 3 ≤ j ≤ u
        let A := E01_B0.filter (fun e => e.2 = y)
        change 2 ≤ A.card + dy y + bonus y at h2cov
        let Bset := (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 2)).image Subtype.val
        have hBcard : Bset.card = (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 2)).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hAB_disj : Disjoint A Bset := Finset.disjoint_left.mpr fun e hA hB => by
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
          exact (Finset.mem_sdiff.mp z.2).2 (Finset.mem_union_left _ (Finset.mem_filter.mp hA).1)
        have hAB_sub : A ∪ Bset ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
          intro e he
          rcases Finset.mem_union.mp he with hA | hB
          · have hA' := Finset.mem_filter.mp hA
            have hdx0 : dx e.1 = 0 := hE01_B0 e hA'.1
            refine Finset.mem_filter.mpr ⟨hE01_sub hA'.1, hA'.2, ?_⟩
            dsimp only [rL, ov]; rw [if_pos hA'.1, if_neg (by omega)]; omega
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hB
            have hz' := Finset.mem_filter.mp hz
            have hG : z.1 ∈ G := (Finset.mem_sdiff.mp z.2).1
            have hnotU : z.1 ∉ E01_B0 ∪ M_top1 := (Finset.mem_sdiff.mp z.2).2
            have hnotE : z.1 ∉ E01_B0 := fun h => hnotU (Finset.mem_union_left _ h)
            have hnotM : z.1 ∉ M_top1 := fun h => hnotU (Finset.mem_union_right _ h)
            have hxb : z.1.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).1
            have hdx2 : dx z.1.1 ≤ 2 := hdb z.1.1 hxb
            refine Finset.mem_filter.mpr ⟨hG, hz'.2.1, ?_⟩
            dsimp only [rL, ov]
            rw [if_neg hnotE, if_neg hnotM, dif_pos z.2, Subtype.eta z z.2]
            have hltc : (c' z).val < j - 2 := hz'.2.2
            split_ifs <;> omega
        have hle_sum : A.card + (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 2)).card ≤
            (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card := by
          calc A.card + (G'.attach.filter (fun e => e.1.2 = y ∧ (c' e).val < j - 2)).card
              = A.card + Bset.card := by rw [hBcard]
            _ = (A ∪ Bset).card := (Finset.card_union_of_disjoint hAB_disj).symm
            _ ≤ (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card := Finset.card_le_card hAB_sub
        have hsplit_y : A.card + (G'.filter (fun e => e.2 = y)).card = (G.filter (fun e => e.2 = y)).card := by
          have hd : Disjoint A (G'.filter (fun e => e.2 = y)) := Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_union_left _ (Finset.mem_filter.mp h1).1)
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext e
          simp only [A, G', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨hE, hy⟩ | ⟨⟨hG, _⟩, hy⟩)
            · exact ⟨hE01_sub hE, hy⟩
            · exact ⟨hG, hy⟩
          · rintro ⟨hG, hy⟩
            by_cases hE : e ∈ E01_B0
            · exact Or.inl ⟨hE, hy⟩
            · have hnotM : e ∉ M_top1 := fun hM => hyT (hy ▸ hM1_in_Tov e hM)
              exact Or.inr ⟨⟨hG, fun h => by rcases h with h' | h' <;> contradiction⟩, hy⟩
        have hfib := equitable_fiber_lt_ge (by omega) G' c' hc'_eq y (j - 2) (by omega)
        by_cases hDy : u - 2 ≤ (G'.filter (fun e => e.2 = y)).card
        · have := hfib.1 hDy; omega
        · have := hfib.2 (by omega); omega

/- ## Section 6: Theorem 1 Fallback Engine (`D = u - 3` for `|B₀| < |T_tri| ≤ 2`) -/

/-- Theorem 1 Fallback Equitable Engine (`color_of_universal_Tov_D_u_sub_3`):
In any `D_b ≤ 2` large-block space (`4 ≤ u ≤ |b|`), given `I₀`, `cU`, `bonus`,
a subset `T_ov` with universal overlap from `B₂`, and pairwise-disjoint edge sets
`E0, M_top1, M_top2 ⊆ G` (each of left-degree `≤ 1`, `M_top1, M_top2` on `B₀` only)
such that `G'' = G \ (E0 ∪ M_top1 ∪ M_top2)` has left-degree `≤ u - 3` and every `y ∈ U` satisfies:
- (a) `y ∈ T_ov`, `1 ≤ dy y + bonus y`, `1 ≤ deg_{E0}(y)`, `u - 3 ≤ deg_{G''}(y)`; OR
- (b) `1 ≤ dy y + bonus y`, `2 ≤ deg_{E0}(y)`, `∃ e ∈ E0, e.2 = y ∧ (dx e.1 ≤ 1 ∨ 1 ≤ |forbAt e.1 ∩ forbAt e.2|)`,
      and `deg_{M_top1}(y) = deg_{M_top2}(y) = 0`; OR
- (c) `2 ≤ dy y + bonus y`, `3 ≤ deg_{E0}(y) + dy y + bonus y`,
      and `deg_{M_top1}(y) = deg_{M_top2}(y) = 0`.
Then `L` admits a proper `n`-coloring! -/
theorem color_of_universal_Tov_D_u_sub_3 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hu4 : 4 ≤ (Finset.univ \ b).card)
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
    (T_ov : Finset (Fin n))
    (hTov_ov : ∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 2 →
      e.2 ∈ T_ov →
      1 ≤
        ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
            (fun A => e.1 ∈ A.1)).image cU) ∩
         (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
            (fun A => e.2 ∈ A.1)).image cU)).card)
    (E0 M_top1 M_top2 : Finset (Fin n × Fin n))
    (hE0_sub : E0 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hM1_sub : M_top1 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hM2_sub : M_top2 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L))
    (hdisj_EM1 : Disjoint E0 M_top1)
    (hdisj_EM2 : Disjoint E0 M_top2)
    (hdisj_M1M2 : Disjoint M_top1 M_top2)
    (hM1_B0 : ∀ e ∈ M_top1,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0)
    (hM2_B0 : ∀ e ∈ M_top2,
      (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0)
    (hE0_degL : ∀ x : Fin n, (E0.filter (fun e => e.1 = x)).card ≤ 1)
    (hM1_degL : ∀ x : Fin n, (M_top1.filter (fun e => e.1 = x)).card ≤ 1)
    (hM2_degL : ∀ x : Fin n, (M_top2.filter (fun e => e.1 = x)).card ≤ 1)
    (hrem_L : ∀ x : Fin n,
      ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
        (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.1 = x)).card ≤ (Finset.univ \ b).card - 3)
    (hy_cases : ∀ y ∈ Finset.univ \ b,
      (y ∈ T_ov ∧
        1 ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
        1 ≤ (E0.filter (fun e => e.2 = y)).card ∧
        (Finset.univ \ b).card - 3 ≤
          ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
            (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.2 = y)).card) ∨
      (1 ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
        2 ≤ (E0.filter (fun e => e.2 = y)).card ∧
        (∃ e ∈ E0, e.2 = y ∧
          ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card ≤ 1 ∨
            1 ≤
              ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                  (fun A => e.1 ∈ A.1)).image cU) ∩
               (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                  (fun A => e.2 ∈ A.1)).image cU)).card)) ∧
        (M_top1.filter (fun e => e.2 = y)).card = 0 ∧
        (M_top2.filter (fun e => e.2 = y)).card = 0) ∨
      (2 ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
              (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
        3 ≤ (E0.filter (fun e => e.2 = y)).card +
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
  have hu4' : 4 ≤ u := hu4
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  let G2 : Finset (Fin n × Fin n) := G \ (E0 ∪ M_top1 ∪ M_top2)
  obtain ⟨c2, hc2_L, hc2_eq⟩ := hveq G2 (u - 3) (by omega) hrem_L
  let rL : Fin n × Fin n → ℕ := fun e =>
    if e ∈ E0 then 0
    else if hG2 : e ∈ G2 then (c2 ⟨e, hG2⟩).val + 1
    else if e ∈ M_top2 then u - 2
    else u - 1
  let ov : Fin n × Fin n → ℕ := fun e =>
    if 1 ≤ (forbAt e.1 ∩ forbAt e.2).card ∧ 1 ≤ dx e.1 then 1 else 0
  have hdx_le2 : ∀ e ∈ G, dx e.1 ≤ 2 := fun e he =>
    hdb e.1 (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  have hpart_G : ∀ e ∈ G, e ∈ E0 ∨ e ∈ G2 ∨ e ∈ M_top2 ∨ e ∈ M_top1 := by
    intro e he
    by_cases hE : e ∈ E0
    · exact Or.inl hE
    · by_cases hM2 : e ∈ M_top2
      · exact Or.inr (Or.inr (Or.inl hM2))
      · by_cases hM1 : e ∈ M_top1
        · exact Or.inr (Or.inr (Or.inr hM1))
        · refine Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨he, fun h => ?_⟩))
          simp only [Finset.mem_union] at h; tauto
  have hrL_E0 : ∀ e ∈ E0, rL e = 0 := fun e hE => by dsimp only [rL]; rw [if_pos hE]
  have hrL_G2 : ∀ (e : G2), rL e.1 = (c2 e).val + 1 := fun e => by
    have hnotU := (Finset.mem_sdiff.mp e.2).2
    have hnotE : e.1 ∉ E0 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    dsimp only [rL]; rw [if_neg hnotE, dif_pos e.2, Subtype.eta e e.2]
  have hrL_M2 : ∀ e ∈ M_top2, rL e = u - 2 := fun e hM2 => by
    have hnotE : e ∉ E0 := fun h => Finset.disjoint_left.mp hdisj_EM2 h hM2
    have hnotG2 : e ∉ G2 := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hM2)
    dsimp only [rL]; rw [if_neg hnotE, dif_neg hnotG2, if_pos hM2]
  have hrL_M1 : ∀ e ∈ M_top1, rL e = u - 1 := fun e hM1 => by
    have hnotE : e ∉ E0 := fun h => Finset.disjoint_left.mp hdisj_EM1 h hM1
    have hnotG2 : e ∉ G2 := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hM1))
    have hnotM2 : e ∉ M_top2 := fun h => Finset.disjoint_left.mp hdisj_M1M2 hM1 h
    dsimp only [rL]; rw [if_neg hnotE, dif_neg hnotG2, if_neg hnotM2]
  have hdx_pos_of_inter : ∀ e : Fin n × Fin n, 1 ≤ (forbAt e.1 ∩ forbAt e.2).card → 1 ≤ dx e.1 := by
    intro e hinter
    by_contra h0
    have hfx0 : (forbAt e.1).card = 0 := by
      have hle := Finset.card_image_le (f := cU) (s := LU'.attach.filter (fun A => e.1 ∈ A.1))
      have hbij : (LU'.attach.filter (fun A => e.1 ∈ A.1)).card ≤ dx e.1 := by
        have h1' : (LU'.attach.filter (fun A => e.1 ∈ A.1)).card = (LU'.filter (fun a => e.1 ∈ a)).card := by
          apply Finset.card_bij (fun A _ => A.1)
          · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
          · intro A₁ _ A₂ _ h; exact Subtype.ext h
          · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
        rw [h1']; exact Finset.card_le_card fun a ha =>
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
      change (forbAt e.1).card ≤ _ at hle
      omega
    have : (forbAt e.1 ∩ forbAt e.2).card ≤ (forbAt e.1).card := Finset.card_le_card Finset.inter_subset_left
    omega
  refine color_of_edge_overlap_phi L b hb hsize hlin hcov h2b (le_trans (by decide) hu4) I₀ hI₀_sub hI₀_disj_b
    hI₀_pw cU hcU bonus hbonus rL ov ?_ ?_ ?_ ?_ ?_ hranksum hright_sort
  · intro e _; dsimp only [ov]; split_ifs with h
    · exact h.1
    · exact Nat.zero_le _
  · intro e _; dsimp only [ov]; split_ifs with h
    · exact h.2
    · exact Nat.zero_le _
  · intro e₁ h₁ e₂ h₂ hne h1eq heq
    have huniq : ∀ (S : Finset (Fin n × Fin n)), (∀ x, (S.filter (fun e => e.1 = x)).card ≤ 1) →
        e₁ ∈ S → e₂ ∈ S → False := fun S hS hS1 hS2 => by
      have hsub : ({e₁, e₂} : Finset (Fin n × Fin n)) ⊆ S.filter (fun e => e.1 = e₁.1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hS1, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hS2, h1eq.symm⟩
      have := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
      have := hS e₁.1; omega
    rcases hpart_G e₁ h₁ with h1 | h1 | h1 | h1 <;>
    rcases hpart_G e₂ h₂ with h2 | h2 | h2 | h2
    · exact huniq E0 hE0_degL h1 h2
    · rw [hrL_E0 e₁ h1, hrL_G2 ⟨e₂, h2⟩] at heq; omega
    · rw [hrL_E0 e₁ h1, hrL_M2 e₂ h2] at heq; omega
    · rw [hrL_E0 e₁ h1, hrL_M1 e₂ h2] at heq; omega
    · rw [hrL_G2 ⟨e₁, h1⟩, hrL_E0 e₂ h2] at heq; omega
    · rw [hrL_G2 ⟨e₁, h1⟩, hrL_G2 ⟨e₂, h2⟩] at heq
      exact hc2_L ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (Subtype.mk.inj h)) h1eq (Fin.ext (by omega))
    · rw [hrL_G2 ⟨e₁, h1⟩, hrL_M2 e₂ h2] at heq; have := (c2 ⟨e₁, h1⟩).isLt; omega
    · rw [hrL_G2 ⟨e₁, h1⟩, hrL_M1 e₂ h2] at heq; have := (c2 ⟨e₁, h1⟩).isLt; omega
    · rw [hrL_M2 e₁ h1, hrL_E0 e₂ h2] at heq; omega
    · rw [hrL_M2 e₁ h1, hrL_G2 ⟨e₂, h2⟩] at heq; have := (c2 ⟨e₂, h2⟩).isLt; omega
    · exact huniq M_top2 hM2_degL h1 h2
    · rw [hrL_M2 e₁ h1, hrL_M1 e₂ h2] at heq; omega
    · rw [hrL_M1 e₁ h1, hrL_E0 e₂ h2] at heq; omega
    · rw [hrL_M1 e₁ h1, hrL_G2 ⟨e₂, h2⟩] at heq; have := (c2 ⟨e₂, h2⟩).isLt; omega
    · rw [hrL_M1 e₁ h1, hrL_M2 e₂ h2] at heq; omega
    · exact huniq M_top1 hM1_degL h1 h2
  · intro e he
    change rL e + dx e.1 - ov e < u
    have hdx := hdx_le2 e he
    rcases hpart_G e he with h | h | h | h
    · have := hrL_E0 e h; omega
    · have := hrL_G2 ⟨e, h⟩; dsimp only at this; have := (c2 ⟨e, h⟩).isLt; omega
    · have := hrL_M2 e h; have h0 : dx e.1 = 0 := hM2_B0 e h; omega
    · have := hrL_M1 e h; have h0 : dx e.1 = 0 := hM1_B0 e h; omega
  · intro y hyU j hj1 hju
    change j ≤ u at hju
    change j ≤ (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card + dy y + bonus y
    have hdy_eq : (G.filter (fun e => e.2 = y)).card + dy y = b.card :=
      deg_G_add_deg_LUb_eq L b hb hlin hcov hyU
    let GyE := E0.filter (fun e => e.2 = y)
    let Gy2 := G2.filter (fun e => e.2 = y)
    let GyM2 := M_top2.filter (fun e => e.2 = y)
    let GyM1 := M_top1.filter (fun e => e.2 = y)
    have hGy2_eq : Gy2.card = (G2.filter (fun e => e.2 = y)).card := rfl
    have hpart_y : GyE.card + Gy2.card + GyM2.card + GyM1.card = (G.filter (fun e => e.2 = y)).card := by
      have hd1 : Disjoint GyE Gy2 := Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp h1).1))
      have hd2 : Disjoint (GyE ∪ Gy2) GyM2 := Finset.disjoint_left.mpr fun e h1 h2 => by
        have hM2 := (Finset.mem_filter.mp h2).1
        rcases Finset.mem_union.mp h1 with hE | h2'
        · exact Finset.disjoint_left.mp hdisj_EM2 (Finset.mem_filter.mp hE).1 hM2
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2').1).2 (Finset.mem_union_right _ hM2)
      have hd3 : Disjoint (GyE ∪ Gy2 ∪ GyM2) GyM1 := Finset.disjoint_left.mpr fun e h1 h2 => by
        have hM1 := (Finset.mem_filter.mp h2).1
        simp only [Finset.mem_union] at h1
        rcases h1 with (hE | h2') | hM2
        · exact Finset.disjoint_left.mp hdisj_EM1 (Finset.mem_filter.mp hE).1 hM1
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2').1).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hM1))
        · exact Finset.disjoint_left.mp hdisj_M1M2 hM1 (Finset.mem_filter.mp hM2).1
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
          ← Finset.card_union_of_disjoint hd3]
      congr 1; ext e
      simp only [GyE, Gy2, GyM2, GyM1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨h, hy⟩ | ⟨h, hy⟩) | ⟨h, hy⟩) | ⟨h, hy⟩)
        · exact ⟨hE0_sub h, hy⟩
        · exact ⟨(Finset.mem_sdiff.mp h).1, hy⟩
        · exact ⟨hM2_sub h, hy⟩
        · exact ⟨hM1_sub h, hy⟩
      · rintro ⟨hG, hy⟩
        rcases hpart_G e hG with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨h, hy⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨h, hy⟩))
        · exact Or.inl (Or.inr ⟨h, hy⟩)
        · exact Or.inr ⟨h, hy⟩
    have hcount_u : j = u →
        (G.filter (fun e => e.2 = y)).card ≤
          (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card := by
      intro hju'
      refine Finset.card_le_card fun e he => ?_
      have he' := Finset.mem_filter.mp he
      have hdx := hdx_le2 e he'.1
      refine Finset.mem_filter.mpr ⟨he'.1, he'.2, ?_⟩
      rcases hpart_G e he'.1 with h | h | h | h
      · have := hrL_E0 e h; omega
      · have := hrL_G2 ⟨e, h⟩; dsimp only at this; have := (c2 ⟨e, h⟩).isLt; omega
      · have := hrL_M2 e h; have h0 : dx e.1 = 0 := hM2_B0 e h; omega
      · have := hrL_M1 e h; have h0 : dx e.1 = 0 := hM1_B0 e h; omega
    have hcount_E2 : ∀ m : ℕ, m ≤ u - 3 → 3 ≤ j → m + 3 ≤ j →
        GyE.card + (G2.attach.filter (fun e => e.1.2 = y ∧ (c2 e).val < m)).card ≤
          (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card := by
      intro m _ _ hm3
      let Bset := (G2.attach.filter (fun e => e.1.2 = y ∧ (c2 e).val < m)).image Subtype.val
      have hBcard : Bset.card = (G2.attach.filter (fun e => e.1.2 = y ∧ (c2 e).val < m)).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hdEB : Disjoint GyE Bset := Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_sdiff.mp z.2).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp h1).1))
      have hsub : GyE ∪ Bset ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
        intro e he
        rcases Finset.mem_union.mp he with hE | hB
        · have hE' := Finset.mem_filter.mp hE
          have hr := hrL_E0 e hE'.1; have hdx := hdx_le2 e (hE0_sub hE'.1)
          exact Finset.mem_filter.mpr ⟨hE0_sub hE'.1, hE'.2, by omega⟩
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hB
          have hz' := Finset.mem_filter.mp hz
          have hr := hrL_G2 z; have hdx := hdx_le2 z.1 (Finset.mem_sdiff.mp z.2).1
          have hltc : (c2 z).val < m := hz'.2.2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hz'.2.1, by omega⟩
      calc GyE.card + (G2.attach.filter (fun e => e.1.2 = y ∧ (c2 e).val < m)).card
          = GyE.card + Bset.card := by rw [hBcard]
        _ = (GyE ∪ Bset).card := (Finset.card_union_of_disjoint hdEB).symm
        _ ≤ _ := Finset.card_le_card hsub
    rcases hy_cases y hyU with ⟨hyT, h1, hE1, hG2ge⟩ |
        ⟨h1, hE2, ⟨eov, heovE, heovy, heov_or⟩, hM10, hM20⟩ |
        ⟨h2, hE3, hM10, hM20⟩
    · -- Case (a): y ∈ T_ov (universal overlap from B₂!)
      change 1 ≤ dy y + bonus y at h1
      change 1 ≤ GyE.card at hE1
      change u - 3 ≤ Gy2.card at hG2ge
      have hphi_E0_Tov : ∀ e ∈ GyE, rL e + dx e.1 - ov e ≤ 1 := by
        intro e he
        have he' := Finset.mem_filter.mp he
        have hG := hE0_sub he'.1
        have hdx := hdx_le2 e hG
        have hr := hrL_E0 e he'.1
        by_cases hdx2 : dx e.1 = 2
        · have hinter := hTov_ov e hG hdx2 (he'.2 ▸ hyT)
          change 1 ≤ (forbAt e.1 ∩ forbAt e.2).card at hinter
          have hov1 : ov e = 1 := by dsimp only [ov]; rw [if_pos ⟨hinter, by omega⟩]
          omega
        · omega
      by_cases hj1' : j = 1
      · omega
      · by_cases hj2' : j = 2
        · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < GyE.card)
          have hmem : e₀ ∈ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
            have he' := Finset.mem_filter.mp he₀
            have hp := hphi_E0_Tov e₀ he₀
            exact Finset.mem_filter.mpr ⟨hE0_sub he'.1, he'.2, by omega⟩
          have := Finset.card_pos.mpr ⟨e₀, hmem⟩
          omega
        · by_cases hju' : j = u
          · have := hcount_u hju'; omega
          · -- 3 ≤ j ≤ u - 1: m = j - 2 ∈ [1..u-3], every edge in GyE has φ ≤ 1 < j, every c2 < m has φ ≤ m + 1 < j!
            let Bset := (G2.attach.filter (fun e => e.1.2 = y ∧ (c2 e).val < j - 2)).image Subtype.val
            have hBcard : Bset.card = (G2.attach.filter (fun e => e.1.2 = y ∧ (c2 e).val < j - 2)).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            have hdEB : Disjoint GyE Bset := Finset.disjoint_left.mpr fun e h1' h2' => by
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h2'
              exact (Finset.mem_sdiff.mp z.2).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp h1').1))
            have hsub : GyE ∪ Bset ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
              intro e he
              rcases Finset.mem_union.mp he with hE | hB
              · have hE' := Finset.mem_filter.mp hE
                have hp := hphi_E0_Tov e hE
                exact Finset.mem_filter.mpr ⟨hE0_sub hE'.1, hE'.2, by omega⟩
              · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hB
                have hz' := Finset.mem_filter.mp hz
                have hG := (Finset.mem_sdiff.mp z.2).1
                have hr := hrL_G2 z; have hdx := hdx_le2 z.1 hG
                have hltc : (c2 z).val < j - 2 := hz'.2.2
                refine Finset.mem_filter.mpr ⟨hG, hz'.2.1, ?_⟩
                by_cases hdx2 : dx z.1.1 = 2
                · have hinter := hTov_ov z.1 hG hdx2 (hz'.2.1 ▸ hyT)
                  change 1 ≤ (forbAt z.1.1 ∩ forbAt z.1.2).card at hinter
                  have hov1 : ov z.1 = 1 := by dsimp only [ov]; rw [if_pos ⟨hinter, by omega⟩]
                  omega
                · omega
            have hle_sum : GyE.card + (G2.attach.filter (fun e => e.1.2 = y ∧ (c2 e).val < j - 2)).card ≤
                (G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j)).card := by
              calc GyE.card + (G2.attach.filter (fun e => e.1.2 = y ∧ (c2 e).val < j - 2)).card
                  = GyE.card + Bset.card := by rw [hBcard]
                _ = (GyE ∪ Bset).card := (Finset.card_union_of_disjoint hdEB).symm
                _ ≤ _ := Finset.card_le_card hsub
            have hfib := (equitable_fiber_lt_ge (by omega) G2 c2 hc2_eq y (j - 2) (by omega)).1 (by omega)
            omega
    · -- Case (b): y ∈ T_tri
      change 1 ≤ dy y + bonus y at h1
      change 2 ≤ GyE.card at hE2
      change GyM1.card = 0 at hM10
      change GyM2.card = 0 at hM20
      by_cases hj1' : j = 1
      · omega
      · by_cases hj2' : j = 2
        · have hmem : eov ∈ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := by
            have hr := hrL_E0 eov heovE
            have hdx := hdx_le2 eov (hE0_sub heovE)
            refine Finset.mem_filter.mpr ⟨hE0_sub heovE, heovy, ?_⟩
            rcases heov_or with hle1 | hinter
            · change dx eov.1 ≤ 1 at hle1; omega
            · change 1 ≤ (forbAt eov.1 ∩ forbAt eov.2).card at hinter
              have hdx1 := hdx_pos_of_inter eov hinter
              have hov1 : ov eov = 1 := by dsimp only [ov]; rw [if_pos ⟨hinter, hdx1⟩]
              omega
          have := Finset.card_pos.mpr ⟨eov, hmem⟩
          omega
        · by_cases hj3' : j = 3
          · have hEsub : GyE ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := fun e he => by
              have he' := Finset.mem_filter.mp he
              have hr := hrL_E0 e he'.1; have hdx := hdx_le2 e (hE0_sub he'.1)
              exact Finset.mem_filter.mpr ⟨hE0_sub he'.1, he'.2, by omega⟩
            have := Finset.card_le_card hEsub; omega
          · -- 4 ≤ j ≤ u: m = j - 3 ∈ [1..u-3]
            have hle := hcount_E2 (j - 3) (by omega) (by omega) (by omega)
            have hfib := equitable_fiber_lt_ge (by omega) G2 c2 hc2_eq y (j - 3) (by omega)
            by_cases hDy : u - 3 ≤ Gy2.card
            · have := hfib.1 (by omega); omega
            · have := hfib.2 (by omega); omega
    · -- Case (c): y ∈ U_two ∪ U_{≥3}
      change 2 ≤ dy y + bonus y at h2
      change 3 ≤ GyE.card + dy y + bonus y at hE3
      change GyM1.card = 0 at hM10
      change GyM2.card = 0 at hM20
      by_cases hj2 : j ≤ 2
      · omega
      · by_cases hj3' : j = 3
        · have hEsub : GyE ⊆ G.filter (fun e => e.2 = y ∧ rL e + dx e.1 - ov e < j) := fun e he => by
            have he' := Finset.mem_filter.mp he
            have hr := hrL_E0 e he'.1; have hdx := hdx_le2 e (hE0_sub he'.1)
            exact Finset.mem_filter.mpr ⟨hE0_sub he'.1, he'.2, by omega⟩
          have := Finset.card_le_card hEsub; omega
        · -- 4 ≤ j ≤ u: m = j - 3 ∈ [1..u-3]
          have hle := hcount_E2 (j - 3) (by omega) (by omega) (by omega)
          have hfib := equitable_fiber_lt_ge (by omega) G2 c2 hc2_eq y (j - 3) (by omega)
          by_cases hDy : u - 3 ≤ Gy2.card
          · have := hfib.1 (by omega); omega
          · have := hfib.2 (by omega); omega

end E19EdgeOverlapTov

namespace E19Db2LargeT

open E19Db2I0

/- ## Section 2: Modular 1-Factorization of `K_T \ M` -/

lemma eq_of_add_mod_eq {t a b₁ b₂ : ℕ} (hb₁ : b₁ < t) (hb₂ : b₂ < t)
    (h : (a + b₁) % t = (a + b₂) % t) : b₁ = b₂ := by
  have ht : 0 < t := by omega
  set am := a % t with ham_def
  have ham : am < t := Nat.mod_lt a ht
  have h1 : (am + b₁) % t = (am + b₂) % t := by
    rw [ham_def, ← Nat.mod_eq_of_lt hb₁, ← Nat.add_mod, ← Nat.mod_eq_of_lt hb₂, ← Nat.add_mod]; exact h
  by_cases hc1 : am + b₁ < t <;> by_cases hc2 : am + b₂ < t
  · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h1; omega
  · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc2] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

lemma eq_of_two_mul_mod_eq_odd {t a b : ℕ} (hodd : t % 2 = 1) (ha : a < t) (hb : b < t)
    (h : (2 * a) % t = (2 * b) % t) : a = b := by
  by_cases h1 : 2 * a < t <;> by_cases h2 : 2 * b < t
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Explicit modular 1-factorization of `K_T` embedding any matching `M` of 2-subsets of `T` into
the top color class (`t - 1` for odd `t`, `t - 2` for even `t`).
Proves properness on `K_T \ M` into `Fin T.card`, universal pairwise coverage on `Fin (T.card - 1)`,
and single-miss `c_keep` existence for every pair of distinct colors in `Fin (T.card - 1)`. -/
theorem one_factorization_with_matching {n : ℕ} (T : Finset (Fin n)) (ht2 : 2 ≤ T.card)
    (M : Finset (Finset (Fin n)))
    (hM_sub : ∀ e ∈ M, e ⊆ T ∧ e.card = 2)
    (hM_pw : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) :
    let KT := T.powersetCard 2
    ∃ cK : ↑(KT \ M) → Fin T.card,
      (∀ e₁ e₂ : ↑(KT \ M), e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → cK e₁ ≠ cK e₂) ∧
      (∀ c₁ c₂ : Fin (T.card - 1), c₁ ≠ c₂ →
        (∀ p ∈ T,
          (∃ e : ↑(KT \ M), p ∈ e.1 ∧ (cK e).val = c₁.val) ∨
          (∃ e : ↑(KT \ M), p ∈ e.1 ∧ (cK e).val = c₂.val)) ∧
        (∃ c_keep : Fin (T.card - 1), (c_keep = c₁ ∨ c_keep = c₂) ∧
          ∃ q ∈ T, ∀ p ∈ T, p ≠ q → ∃ e : ↑(KT \ M), p ∈ e.1 ∧ (cK e).val = c_keep.val)) := by
  intro KT
  set t := T.card with ht_def
  set m := M.card with hm_def
  have h2m_le : 2 * m ≤ t := by
    have hpw : (M : Set (Finset (Fin n))).PairwiseDisjoint id := fun e₁ h₁ e₂ h₂ hne => hM_pw e₁ h₁ e₂ h₂ hne
    have hsub : M.biUnion id ⊆ T := Finset.biUnion_subset.mpr fun e he => (hM_sub e he).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hpw] at hcard
    have hsum : ∑ e ∈ M, (id e).card = 2 * m := by
      calc ∑ e ∈ M, (id e).card = ∑ _e ∈ M, 2 := Finset.sum_congr rfl fun e he => (hM_sub e he).2
        _ = 2 * m := by simp [mul_comm, hm_def]
    omega
  -- Choose canonical pair endpoints u_k, v_k for each k : Fin m
  have hM_equiv : Nonempty (Fin m ≃ M) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [hm_def])).symm⟩
  let fM : Fin m ≃ M := Classical.choice hM_equiv
  have hpair_ex : ∀ k : Fin m, ∃ u v : Fin n, u ≠ v ∧ (fM k).1 = {u, v} := fun k =>
    Finset.card_eq_two.mp (hM_sub (fM k).1 (fM k).2).2
  let uM : Fin m → Fin n := fun k => Classical.choose (hpair_ex k)
  let vM : Fin m → Fin n := fun k => Classical.choose (Classical.choose_spec (hpair_ex k))
  have huv_ne : ∀ k : Fin m, uM k ≠ vM k := fun k => (Classical.choose_spec (Classical.choose_spec (hpair_ex k))).1
  have huv_eq : ∀ k : Fin m, (fM k).1 = {uM k, vM k} := fun k =>
    (Classical.choose_spec (Classical.choose_spec (hpair_ex k))).2
  have huM_T : ∀ k : Fin m, uM k ∈ T := fun k =>
    (hM_sub (fM k).1 (fM k).2).1 (by rw [huv_eq k]; exact Finset.mem_insert_self _ _)
  have hvM_T : ∀ k : Fin m, vM k ∈ T := fun k =>
    (hM_sub (fM k).1 (fM k).2).1 (by rw [huv_eq k]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have huv_disj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → uM k₁ ≠ uM k₂ ∧ uM k₁ ≠ vM k₂ ∧ vM k₁ ≠ uM k₂ ∧ vM k₁ ≠ vM k₂ := by
    intro k₁ k₂ hne
    have hfne : (fM k₁).1 ≠ (fM k₂).1 := fun h => hne (fM.injective (Subtype.ext h))
    have hd := hM_pw (fM k₁).1 (fM k₁).2 (fM k₂).1 (fM k₂).2 hfne
    rw [huv_eq k₁, huv_eq k₂] at hd
    refine ⟨fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _),
      fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (h ▸ Finset.mem_insert_self _ _),
      fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  let VM : Finset (Fin n) := M.biUnion id
  let Vrest : Finset (Fin n) := T \ VM
  have hVM_sub : VM ⊆ T := Finset.biUnion_subset.mpr fun e he => (hM_sub e he).1
  have hVM_card : VM.card = 2 * m := by
    dsimp only [VM]
    have hpw : (M : Set (Finset (Fin n))).PairwiseDisjoint id := fun e₁ h₁ e₂ h₂ hne => hM_pw e₁ h₁ e₂ h₂ hne
    rw [Finset.card_biUnion hpw]
    calc ∑ e ∈ M, (id e).card = ∑ _e ∈ M, 2 := Finset.sum_congr rfl fun e he => (hM_sub e he).2
      _ = 2 * m := by simp [mul_comm, hm_def]
  have hVrest_card : Vrest.card = t - 2 * m := by
    rw [Finset.card_sdiff_of_subset hVM_sub, hVM_card]
  have hVrest_equiv : Nonempty (Fin (t - 2 * m) ≃ Vrest) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [hVrest_card])).symm⟩
  let fR : Fin (t - 2 * m) ≃ Vrest := Classical.choice hVrest_equiv
  have hfR_T : ∀ r : Fin (t - 2 * m), (fR r).1 ∈ T := fun r => (Finset.mem_sdiff.mp (fR r).2).1
  have hfR_notM : ∀ r : Fin (t - 2 * m), ∀ k : Fin m, (fR r).1 ≠ uM k ∧ (fR r).1 ≠ vM k := fun r k => by
    have hnot : (fR r).1 ∉ VM := (Finset.mem_sdiff.mp (fR r).2).2
    refine ⟨fun h => hnot (Finset.mem_biUnion.mpr ⟨(fM k).1, (fM k).2, by rw [h, huv_eq k]; simp⟩),
      fun h => hnot (Finset.mem_biUnion.mpr ⟨(fM k).1, (fM k).2, by rw [h, huv_eq k]; simp⟩)⟩
  -- Helper: extract the unique unordered pair {x, y} from e ∈ KT
  have hpair_mem_KT : ∀ x y : Fin n, x ∈ T → y ∈ T → x ≠ y → ({x, y} : Finset (Fin n)) ∈ KT := fun x y hx hy hxy =>
    Finset.mem_powersetCard.mpr ⟨by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption, Finset.card_pair hxy⟩
  -- Split by parity of t!
  by_cases hodd : t % 2 = 1
  · -- ODD t: pair M as (k + 1, t - 1 - k) for k ∈ Fin m (sum = t ≡ 0 mod t)
    have h2m_lt : 2 * m < t := by omega
    let g : Fin t → T := fun i =>
      if h0 : i.val = 0 then ⟨(fR ⟨0, by omega⟩).1, hfR_T _⟩
      else if h1 : i.val ≤ m then ⟨uM ⟨i.val - 1, by omega⟩, huM_T _⟩
      else if h2 : i.val < t - m then ⟨(fR ⟨i.val - m, by omega⟩).1, hfR_T _⟩
      else ⟨vM ⟨t - 1 - i.val, by omega⟩, hvM_T _⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hval : (g i).1 = (g j).1 := congrArg Subtype.val hij
      dsimp only [g] at hval
      split_ifs at hval with hi0 hj0 hi1 hj1 hi2 hj2
      · exact Fin.ext (by omega)
      · exact ((hfR_notM _ _).1 hval).elim
      · have hfr := congrArg Fin.val (fR.injective (Subtype.ext hval)); simp only at hfr; omega
      · exact ((hfR_notM _ _).2 hval).elim
      · exact ((hfR_notM _ _).1 hval.symm).elim
      · by_contra hne
        have hk : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨j.val - 1, by omega⟩ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        exact (huv_disj _ _ hk).1 hval
      · exact ((hfR_notM _ _).1 hval.symm).elim
      · by_cases hk : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨t - 1 - j.val, by omega⟩
        · exact (huv_ne _ (hk ▸ hval)).elim
        · exact ((huv_disj _ _ hk).2.1 hval).elim
      · have hfr := congrArg Fin.val (fR.injective (Subtype.ext hval)); simp only at hfr; omega
      · exact ((hfR_notM _ _).1 hval).elim
      · have hfr := congrArg Fin.val (fR.injective (Subtype.ext hval)); simp only at hfr; exact Fin.ext (by omega)
      · exact ((hfR_notM _ _).2 hval).elim
      · exact ((hfR_notM _ _).2 hval.symm).elim
      · by_cases hk : (⟨t - 1 - i.val, by omega⟩ : Fin m) = ⟨j.val - 1, by omega⟩
        · exact ((huv_ne _).symm (hk ▸ hval)).elim
        · exact ((huv_disj _ _ hk).2.2.1 hval).elim
      · exact ((hfR_notM _ _).2 hval.symm).elim
      · by_contra hne
        have hk : (⟨t - 1 - i.val, by omega⟩ : Fin m) ≠ ⟨t - 1 - j.val, by omega⟩ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        exact (huv_disj _ _ hk).2.2.2 hval
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [ht_def]⟩
    let eT : Fin t ≃ T := Equiv.ofBijective g hg_bij
    -- Define shifted modular coloring on unordered pairs
    let colPair (a b : Fin t) : Fin t :=
      let s := (a.val + b.val) % t
      if s = 0 then ⟨t - 1, by omega⟩ else ⟨s - 1, by have := Nat.mod_lt (a.val + b.val) (by omega : 0 < t); omega⟩
    have hcol_symm : ∀ a b : Fin t, colPair a b = colPair b a := fun a b => by
      dsimp only [colPair]; simp [Nat.add_comm]
    have hcol_inj_right : ∀ a b₁ b₂ : Fin t, colPair a b₁ = colPair a b₂ → b₁ = b₂ := by
      intro a b₁ b₂ heq
      have hmod : (a.val + b₁.val) % t = (a.val + b₂.val) % t := by
        dsimp only [colPair] at heq
        split_ifs at heq with h1 h2
        · omega
        · have hv := congrArg Fin.val heq; dsimp at hv
          have hlt := Nat.mod_lt (a.val + b₂.val) (by omega : 0 < t); omega
        · have hv := congrArg Fin.val heq; dsimp at hv
          have hlt := Nat.mod_lt (a.val + b₁.val) (by omega : 0 < t); omega
        · have hv := congrArg Fin.val heq; dsimp at hv; omega
      exact Fin.ext (eq_of_add_mod_eq b₁.isLt b₂.isLt hmod)
    -- Every e ∈ M gets colPair = t - 1!
    have hM_top : ∀ e ∈ M, ∀ x y : Fin n, e = {x, y} → x ≠ y →
        ∀ hx : x ∈ T, ∀ hy : y ∈ T, (colPair (eT.symm ⟨x, hx⟩) (eT.symm ⟨y, hy⟩)).val = t - 1 := by
      intro e heM x y heq hxy hx hy
      set k := fM.symm ⟨e, heM⟩
      have hfk : (fM k).1 = e := congrArg Subtype.val (fM.apply_symm_apply ⟨e, heM⟩)
      have he_uv : ({uM k, vM k} : Finset (Fin n)) = {x, y} := (huv_eq k).symm.trans (hfk.trans heq)
      have hi1 : (eT ⟨k.val + 1, by omega⟩).1 = uM k := by
        change (g ⟨k.val + 1, by omega⟩).1 = uM k
        dsimp only [g]; rw [dif_neg (by omega), dif_pos (by omega)]
      have hi2 : (eT ⟨t - 1 - k.val, by omega⟩).1 = vM k := by
        change (g ⟨t - 1 - k.val, by omega⟩).1 = vM k
        have hlt1 : ¬ (t - 1 - k.val = 0) := by omega
        have hlt2 : ¬ (t - 1 - k.val ≤ m) := by omega
        have hlt3 : ¬ (t - 1 - k.val < t - m) := by omega
        dsimp only [g]; rw [dif_neg hlt1, dif_neg hlt2, dif_neg hlt3]
        have hidx : (⟨t - 1 - (t - 1 - k.val), by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
        rw [hidx]
      have hsum_zero : ((k.val + 1) + (t - 1 - k.val)) % t = 0 := by
        rw [show (k.val + 1) + (t - 1 - k.val) = t by omega, Nat.mod_self]
      have hx_in : x ∈ ({uM k, vM k} : Finset (Fin n)) := he_uv ▸ Finset.mem_insert_self _ _
      have hy_in : y ∈ ({uM k, vM k} : Finset (Fin n)) := he_uv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
      rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
      · exact (hxy rfl).elim
      · have ha : eT.symm ⟨uM k, hx⟩ = ⟨k.val + 1, by omega⟩ := eT.symm_apply_eq.mpr (Subtype.ext hi1.symm)
        have hb' : eT.symm ⟨vM k, hy⟩ = ⟨t - 1 - k.val, by omega⟩ := eT.symm_apply_eq.mpr (Subtype.ext hi2.symm)
        rw [ha, hb']; dsimp only [colPair]; rw [if_pos hsum_zero]
      · have ha : eT.symm ⟨vM k, hx⟩ = ⟨t - 1 - k.val, by omega⟩ := eT.symm_apply_eq.mpr (Subtype.ext hi2.symm)
        have hb' : eT.symm ⟨uM k, hy⟩ = ⟨k.val + 1, by omega⟩ := eT.symm_apply_eq.mpr (Subtype.ext hi1.symm)
        rw [ha, hb', hcol_symm]; dsimp only [colPair]; rw [if_pos hsum_zero]
      · exact (hxy rfl).elim
    -- Define cK on KT \ M via choice of endpoints (independent of order by hcol_symm!)
    have hKT_ex : ∀ e ∈ KT, ∃ x y : Fin n, x ≠ y ∧ e = {x, y} := fun e he =>
      Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    let cK : ↑(KT \ M) → Fin t := fun e =>
      let hKT := (Finset.mem_sdiff.mp e.2).1
      let x := Classical.choose (hKT_ex e.1 hKT)
      let y := Classical.choose (Classical.choose_spec (hKT_ex e.1 hKT))
      have heq : e.1 = {x, y} := (Classical.choose_spec (Classical.choose_spec (hKT_ex e.1 hKT))).2
      have hsub : e.1 ⊆ T := (Finset.mem_powersetCard.mp hKT).1
      colPair (eT.symm ⟨x, hsub (by rw [heq]; simp)⟩) (eT.symm ⟨y, hsub (by rw [heq]; simp)⟩)
    have hcK_pair : ∀ (e : ↑(KT \ M)) (x y : Fin n) (hx : x ∈ T) (hy : y ∈ T),
        e.1 = {x, y} → x ≠ y → cK e = colPair (eT.symm ⟨x, hx⟩) (eT.symm ⟨y, hy⟩) := by
      intro e x y hx hy heq hxy
      dsimp only [cK]
      set x₀ := Classical.choose (hKT_ex e.1 (Finset.mem_sdiff.mp e.2).1)
      set y₀ := Classical.choose (Classical.choose_spec (hKT_ex e.1 (Finset.mem_sdiff.mp e.2).1))
      have hne0 : x₀ ≠ y₀ := (Classical.choose_spec (Classical.choose_spec (hKT_ex e.1 (Finset.mem_sdiff.mp e.2).1))).1
      have heq0 : e.1 = {x₀, y₀} := (Classical.choose_spec (Classical.choose_spec (hKT_ex e.1 (Finset.mem_sdiff.mp e.2).1))).2
      have hpair : ({x₀, y₀} : Finset (Fin n)) = {x, y} := heq0.symm.trans heq
      have hx0 : x₀ ∈ ({x, y} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_self _ _
      have hy0 : y₀ ∈ ({x, y} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hy0
      have hsub : e.1 ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e.2).1).1
      rcases hx0 with hx0 | hx0 <;> rcases hy0 with hy0 | hy0
      · exact (hne0 (hx0.trans hy0.symm)).elim
      · have h1 : (⟨x₀, hsub (by rw [heq0]; simp)⟩ : T) = ⟨x, hx⟩ := Subtype.ext hx0
        have h2 : (⟨y₀, hsub (by rw [heq0]; simp)⟩ : T) = ⟨y, hy⟩ := Subtype.ext hy0
        exact congrArg₂ (fun p q => colPair (eT.symm p) (eT.symm q)) h1 h2
      · have h1 : (⟨x₀, hsub (by rw [heq0]; simp)⟩ : T) = ⟨y, hy⟩ := Subtype.ext hx0
        have h2 : (⟨y₀, hsub (by rw [heq0]; simp)⟩ : T) = ⟨x, hx⟩ := Subtype.ext hy0
        exact (congrArg₂ (fun p q => colPair (eT.symm p) (eT.symm q)) h1 h2).trans (hcol_symm _ _)
      · exact (hne0 (hx0.trans hy0.symm)).elim
    refine ⟨cK, ?_, ?_⟩
    · -- Properness of cK
      intro e₁ e₂ hne hmeet heq
      obtain ⟨v, hv⟩ := hmeet
      have hv1 : v ∈ e₁.1 := (Finset.mem_inter.mp hv).1
      have hv2 : v ∈ e₂.1 := (Finset.mem_inter.mp hv).2
      have hsub1 : e₁.1 ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e₁.2).1).1
      have hsub2 : e₂.1 ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e₂.2).1).1
      have hcard1 : e₁.1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e₁.2).1).2
      have hcard2 : e₂.1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e₂.2).1).2
      obtain ⟨w₁, hw1⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv1, hcard1])
      obtain ⟨w₂, hw2⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv2, hcard2])
      have hw1_mem : w₁ ∈ e₁.1.erase v := hw1 ▸ Finset.mem_singleton_self _
      have hw2_mem : w₂ ∈ e₂.1.erase v := hw2 ▸ Finset.mem_singleton_self _
      have hw1_ne : w₁ ≠ v := (Finset.mem_erase.mp hw1_mem).1
      have hw2_ne : w₂ ≠ v := (Finset.mem_erase.mp hw2_mem).1
      have he1_eq : e₁.1 = {v, w₁} := by
        rw [← Finset.insert_erase hv1, hw1]
      have he2_eq : e₂.1 = {v, w₂} := by
        rw [← Finset.insert_erase hv2, hw2]
      rw [hcK_pair e₁ v w₁ (hsub1 hv1) (hsub1 (Finset.mem_erase.mp hw1_mem).2) he1_eq hw1_ne.symm,
          hcK_pair e₂ v w₂ (hsub2 hv2) (hsub2 (Finset.mem_erase.mp hw2_mem).2) he2_eq hw2_ne.symm] at heq
      have hweq := eT.symm.injective (hcol_inj_right _ _ _ heq)
      have hwval : w₁ = w₂ := congrArg Subtype.val hweq
      exact hne (Subtype.ext (he1_eq.trans (hwval ▸ he2_eq.symm)))
    · -- Single-miss property for every c : Fin (t - 1) and distinctness of missed vertices!
      have hmiss : ∀ c : Fin (t - 1), ∃ q : Fin t,
          (2 * q.val) % t = (c.val + 1) % t ∧
          ∀ p ∈ T, p ≠ (eT q).1 → ∃ e : ↑(KT \ M), p ∈ e.1 ∧ (cK e).val = c.val := by
        intro c
        let qv : ℕ := if (c.val + 1) % 2 = 0 then (c.val + 1) / 2 else (c.val + 1 + t) / 2
        have hqv_lt : qv < t := by dsimp only [qv]; split_ifs <;> omega
        let q : Fin t := ⟨qv, hqv_lt⟩
        have h2q : (2 * q.val) % t = (c.val + 1) % t := by
          dsimp only [q, qv]
          split_ifs with hpar
          · rw [show 2 * ((c.val + 1) / 2) = c.val + 1 by omega]
          · rw [show 2 * ((c.val + 1 + t) / 2) = (c.val + 1) + t by omega, Nat.add_mod_right]
        refine ⟨q, h2q, fun p hpT hpne => ?_⟩
        let a : Fin t := eT.symm ⟨p, hpT⟩
        have ha_ne_q : a ≠ q := fun h => hpne (by
          have := congrArg (fun z => (eT z).1) h
          simpa [a] using this)
        let bv : ℕ := (c.val + 1 + t - a.val) % t
        let b' : Fin t := ⟨bv, Nat.mod_lt _ (by omega)⟩
        have hab_mod : (a.val + b'.val) % t = c.val + 1 := by
          have ha_lt := a.isLt; have hc_lt := c.isLt
          have h1 : (a.val + (c.val + 1 + t - a.val) % t) % t = (a.val + (c.val + 1 + t - a.val)) % t := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [show b'.val = (c.val + 1 + t - a.val) % t from rfl, h1,
              show a.val + (c.val + 1 + t - a.val) = (c.val + 1) + t by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hab_ne : a ≠ b' := by
          intro h
          have ha_eq : a.val = b'.val := congrArg Fin.val h
          have h2a : (2 * a.val) % t = (2 * q.val) % t := by
            rw [h2q, Nat.mod_eq_of_lt (by omega : c.val + 1 < t), ← hab_mod, ← ha_eq, two_mul]
          exact ha_ne_q (Fin.ext (eq_of_two_mul_mod_eq_odd hodd a.isLt q.isLt h2a))
        let w : Fin n := (eT b').1
        have hwT : w ∈ T := (eT b').2
        have hpw : p ≠ w := fun h => hab_ne (by
          have : (⟨p, hpT⟩ : T) = eT b' := Subtype.ext h
          exact (eT.symm_apply_eq.mpr this))
        have hpairKT : ({p, w} : Finset (Fin n)) ∈ KT := hpair_mem_KT p w hpT hwT hpw
        have hcol_pw : (colPair a b').val = c.val := by
          dsimp only [colPair]; rw [if_neg (by omega)]; dsimp; omega
        have hnotM : ({p, w} : Finset (Fin n)) ∉ M := by
          intro hM
          have htop := hM_top {p, w} hM p w rfl hpw hpT hwT
          have hb_eq : eT.symm ⟨w, hwT⟩ = b' := eT.symm_apply_apply b'
          rw [hb_eq] at htop
          change (colPair a b').val = t - 1 at htop
          have := c.isLt; omega
        refine ⟨⟨{p, w}, Finset.mem_sdiff.mpr ⟨hpairKT, hnotM⟩⟩, Finset.mem_insert_self _ _, ?_⟩
        have hb_eq : eT.symm ⟨w, hwT⟩ = b' := eT.symm_apply_apply b'
        rw [hcK_pair _ p w hpT hwT rfl hpw, hb_eq]
        exact hcol_pw
      intro c₁ c₂ hne
      obtain ⟨q₁, h2q1, hm1⟩ := hmiss c₁
      obtain ⟨q₂, h2q2, hm2⟩ := hmiss c₂
      have hq12 : q₁ ≠ q₂ := fun h => hne (Fin.ext (by
        rw [h] at h2q1
        have hlt1 := c₁.isLt; have hlt2 := c₂.isLt
        have hm1' : (c₁.val + 1) % t = c₁.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2' : (c₂.val + 1) % t = c₂.val + 1 := Nat.mod_eq_of_lt (by omega)
        omega))
      refine ⟨fun p hpT => ?_, ⟨c₁, Or.inl rfl, (eT q₁).1, (eT q₁).2, hm1⟩⟩
      by_cases hp1 : p = (eT q₁).1
      · right; refine hm2 p hpT (fun hp2 => hq12 (eT.injective (Subtype.ext (hp1.symm.trans hp2))))
      · left; exact hm1 p hpT hp1
  · -- EVEN t: t' = t - 1 is ODD!
    have heven : t % 2 = 0 := by omega
    set t' := t - 1 with ht'_def
    have ht'_odd : t' % 2 = 1 := by omega
    have ht'_pos : 0 < t' := by omega
    -- Build bijection eT : Fin t ≃ T placing M at (0, t') and (k, t' - k) for 1 ≤ k < m
    let g : Fin t → T := fun i =>
      if hm0 : m = 0 then ⟨(fR ⟨i.val, by omega⟩).1, hfR_T _⟩
      else if hi0 : i.val = 0 then ⟨uM ⟨0, by omega⟩, huM_T _⟩
      else if hi_inf : i.val = t' then ⟨vM ⟨0, by omega⟩, hvM_T _⟩
      else if hi1 : i.val < m then ⟨uM ⟨i.val, by omega⟩, huM_T _⟩
      else if hi2 : i.val ≤ t' - m then ⟨(fR ⟨i.val - m, by omega⟩).1, hfR_T _⟩
      else ⟨vM ⟨t' - i.val, by omega⟩, hvM_T _⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hval : (g i).1 = (g j).1 := congrArg Subtype.val hij
      by_cases hm0 : m = 0
      · dsimp only [g] at hval; rw [dif_pos hm0, dif_pos hm0] at hval
        have hfr := congrArg Fin.val (fR.injective (Subtype.ext hval)); simp only at hfr; exact Fin.ext hfr
      · dsimp only [g] at hval; rw [dif_neg hm0, dif_neg hm0] at hval
        split_ifs at hval with hi0 hj0 hi_inf hj_inf hi1 hj1 hi2 hj2
        · exact Fin.ext (by omega)
        · exact (huv_ne ⟨0, by omega⟩ hval).elim
        · exact ((huv_disj ⟨0, by omega⟩ ⟨j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)).1 hval).elim
        · exact ((hfR_notM _ _).1 hval.symm).elim
        · exact ((huv_disj ⟨0, by omega⟩ ⟨t' - j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)).2.1 hval).elim
        · exact (huv_ne ⟨0, by omega⟩ hval.symm).elim
        · exact Fin.ext (by omega)
        · exact ((huv_disj ⟨0, by omega⟩ ⟨j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)).2.2.1 hval).elim
        · exact ((hfR_notM _ _).2 hval.symm).elim
        · exact ((huv_disj ⟨0, by omega⟩ ⟨t' - j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)).2.2.2 hval).elim
        · exact ((huv_disj ⟨i.val, by omega⟩ ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)).1 hval).elim
        · exact ((huv_disj ⟨i.val, by omega⟩ ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)).2.1 hval).elim
        · by_contra hne
          have hk : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; exact hne (Fin.ext hv)
          exact (huv_disj _ _ hk).1 hval
        · exact ((hfR_notM _ _).1 hval.symm).elim
        · by_cases hk : (⟨i.val, by omega⟩ : Fin m) = ⟨t' - j.val, by omega⟩
          · exact (huv_ne _ (hk ▸ hval)).elim
          · exact ((huv_disj _ _ hk).2.1 hval).elim
        · exact ((hfR_notM _ _).1 hval).elim
        · exact ((hfR_notM _ _).2 hval).elim
        · exact ((hfR_notM _ _).1 hval).elim
        · have hfr := congrArg Fin.val (fR.injective (Subtype.ext hval)); simp only at hfr; exact Fin.ext (by omega)
        · exact ((hfR_notM _ _).2 hval).elim
        · exact ((huv_disj ⟨t' - i.val, by omega⟩ ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)).2.2.1 hval).elim
        · exact ((huv_disj ⟨t' - i.val, by omega⟩ ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)).2.2.2 hval).elim
        · by_cases hk : (⟨t' - i.val, by omega⟩ : Fin m) = ⟨j.val, by omega⟩
          · exact ((huv_ne _).symm (hk ▸ hval)).elim
          · exact ((huv_disj _ _ hk).2.2.1 hval).elim
        · exact ((hfR_notM _ _).2 hval.symm).elim
        · by_contra hne
          have hk : (⟨t' - i.val, by omega⟩ : Fin m) ≠ ⟨t' - j.val, by omega⟩ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          exact (huv_disj _ _ hk).2.2.2 hval
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [ht_def]⟩
    let eT : Fin t ≃ T := Equiv.ofBijective g hg_bij
    -- Define shifted 1-factorization on Fin t into Fin t' ↪ Fin t (color 0 mapped to t' - 1 = t - 2)
    let rawPair (a b : Fin t) : ℕ :=
      if a.val = t' then (2 * b.val) % t'
      else if b.val = t' then (2 * a.val) % t'
      else (a.val + b.val) % t'
    have hraw_lt : ∀ a b : Fin t, rawPair a b < t' := fun a b => by
      dsimp only [rawPair]; split_ifs <;> exact Nat.mod_lt _ ht'_pos
    let colPair (a b : Fin t) : Fin t :=
      let s := rawPair a b
      if s = 0 then ⟨t' - 1, by omega⟩ else ⟨s - 1, by have := hraw_lt a b; omega⟩
    have hcol_symm : ∀ a b : Fin t, colPair a b = colPair b a := fun a b => by
      dsimp only [colPair, rawPair]
      by_cases ha : a.val = t' <;> by_cases hb : b.val = t'
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb, Nat.add_comm]
    have hcol_inj_right : ∀ a b₁ b₂ : Fin t, b₁ ≠ a → b₂ ≠ a → colPair a b₁ = colPair a b₂ → b₁ = b₂ := by
      intro a b₁ b₂ hb1a hb2a heq
      have hraw_eq : rawPair a b₁ = rawPair a b₂ := by
        dsimp only [colPair] at heq
        have hlt1 := hraw_lt a b₁; have hlt2 := hraw_lt a b₂
        split_ifs at heq with h1 h2
        · omega
        · have hv := congrArg Fin.val heq; dsimp at hv; omega
        · have hv := congrArg Fin.val heq; dsimp at hv; omega
        · have hv := congrArg Fin.val heq; dsimp at hv; omega
      dsimp only [rawPair] at hraw_eq
      have ha_lt := a.isLt; have hb1_lt := b₁.isLt; have hb2_lt := b₂.isLt
      have hne1 : b₁.val ≠ a.val := fun h => hb1a (Fin.ext h)
      have hne2 : b₂.val ≠ a.val := fun h => hb2a (Fin.ext h)
      by_cases ha : a.val = t'
      · rw [if_pos ha, if_pos ha] at hraw_eq
        exact Fin.ext (eq_of_two_mul_mod_eq_odd ht'_odd (by omega) (by omega) hraw_eq)
      · rw [if_neg ha, if_neg ha] at hraw_eq
        by_cases hb1 : b₁.val = t' <;> by_cases hb2 : b₂.val = t'
        · exact Fin.ext (by omega)
        · rw [if_pos hb1, if_neg hb2] at hraw_eq
          exact (hne2 (eq_of_add_mod_eq (t := t') (a := a.val) (b₁ := b₂.val) (b₂ := a.val) (by omega) (by omega)
            (by rw [← two_mul]; exact hraw_eq.symm))).elim
        · rw [if_neg hb1, if_pos hb2] at hraw_eq
          exact (hne1 (eq_of_add_mod_eq (t := t') (a := a.val) (b₁ := b₁.val) (b₂ := a.val) (by omega) (by omega)
            (by rw [← two_mul]; exact hraw_eq))).elim
        · rw [if_neg hb1, if_neg hb2] at hraw_eq
          exact Fin.ext (eq_of_add_mod_eq (t := t') (a := a.val) (b₁ := b₁.val) (b₂ := b₂.val) (by omega) (by omega) hraw_eq)
    -- Every e ∈ M gets colPair = t' - 1 = t - 2!
    have hM_top : ∀ e ∈ M, ∀ x y : Fin n, e = {x, y} → x ≠ y →
        ∀ hx : x ∈ T, ∀ hy : y ∈ T, (colPair (eT.symm ⟨x, hx⟩) (eT.symm ⟨y, hy⟩)).val = t' - 1 := by
      intro e heM x y heq hxy hx hy
      have hm_pos : m ≠ 0 := fun h => by
        have : M.card = 0 := h
        exact (Finset.card_eq_zero.mp this ▸ heM |> Finset.notMem_empty _)
      set k := fM.symm ⟨e, heM⟩
      have hfk : (fM k).1 = e := congrArg Subtype.val (fM.apply_symm_apply ⟨e, heM⟩)
      have he_uv : ({uM k, vM k} : Finset (Fin n)) = {x, y} := (huv_eq k).symm.trans (hfk.trans heq)
      have hraw0 : ∃ a b : Fin t, (eT a).1 = uM k ∧ (eT b).1 = vM k ∧ rawPair a b = 0 := by
        by_cases hk0 : k.val = 0
        · refine ⟨⟨0, by omega⟩, ⟨t', by omega⟩, ?_, ?_, ?_⟩
          · change (g ⟨0, by omega⟩).1 = uM k
            dsimp only [g]; rw [dif_neg hm_pos, dif_pos rfl]
            have : (⟨0, by omega⟩ : Fin m) = k := Fin.ext hk0.symm
            rw [this]
          · change (g ⟨t', by omega⟩).1 = vM k
            dsimp only [g]; rw [dif_neg hm_pos, dif_neg (by omega), dif_pos rfl]
            have : (⟨0, by omega⟩ : Fin m) = k := Fin.ext hk0.symm
            rw [this]
          · dsimp only [rawPair]; rw [if_neg (by omega), if_pos rfl]; simp
        · refine ⟨⟨k.val, by omega⟩, ⟨t' - k.val, by omega⟩, ?_, ?_, ?_⟩
          · change (g ⟨k.val, by omega⟩).1 = uM k
            dsimp only [g]; rw [dif_neg hm_pos, dif_neg hk0, dif_neg (by omega), dif_pos k.isLt]
          · change (g ⟨t' - k.val, by omega⟩).1 = vM k
            dsimp only [g]
            rw [dif_neg hm_pos, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have : (⟨t' - (t' - k.val), by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
            rw [this]
          · dsimp only [rawPair]; rw [if_neg (by omega), if_neg (by omega)]
            rw [show k.val + (t' - k.val) = t' by omega, Nat.mod_self]
      obtain ⟨a, b, ha, hb, hraw⟩ := hraw0
      have hx_in : x ∈ ({uM k, vM k} : Finset (Fin n)) := he_uv ▸ Finset.mem_insert_self _ _
      have hy_in : y ∈ ({uM k, vM k} : Finset (Fin n)) := he_uv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
      rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
      · exact (hxy rfl).elim
      · have h1 : eT.symm ⟨uM k, hx⟩ = a := eT.symm_apply_eq.mpr (Subtype.ext ha.symm)
        have h2 : eT.symm ⟨vM k, hy⟩ = b := eT.symm_apply_eq.mpr (Subtype.ext hb.symm)
        rw [h1, h2]; dsimp only [colPair]; rw [if_pos hraw]
      · have h1 : eT.symm ⟨vM k, hx⟩ = b := eT.symm_apply_eq.mpr (Subtype.ext hb.symm)
        have h2 : eT.symm ⟨uM k, hy⟩ = a := eT.symm_apply_eq.mpr (Subtype.ext ha.symm)
        rw [h1, h2, hcol_symm]; dsimp only [colPair]; rw [if_pos hraw]
      · exact (hxy rfl).elim
    have hKT_ex : ∀ e ∈ KT, ∃ x y : Fin n, x ≠ y ∧ e = {x, y} := fun e he =>
      Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    let cK : ↑(KT \ M) → Fin t := fun e =>
      let hKT := (Finset.mem_sdiff.mp e.2).1
      let x := Classical.choose (hKT_ex e.1 hKT)
      let y := Classical.choose (Classical.choose_spec (hKT_ex e.1 hKT))
      have heq : e.1 = {x, y} := (Classical.choose_spec (Classical.choose_spec (hKT_ex e.1 hKT))).2
      have hsub : e.1 ⊆ T := (Finset.mem_powersetCard.mp hKT).1
      colPair (eT.symm ⟨x, hsub (by rw [heq]; simp)⟩) (eT.symm ⟨y, hsub (by rw [heq]; simp)⟩)
    have hcK_pair : ∀ (e : ↑(KT \ M)) (x y : Fin n) (hx : x ∈ T) (hy : y ∈ T),
        e.1 = {x, y} → x ≠ y → cK e = colPair (eT.symm ⟨x, hx⟩) (eT.symm ⟨y, hy⟩) := by
      intro e x y hx hy heq hxy
      dsimp only [cK]
      set x₀ := Classical.choose (hKT_ex e.1 (Finset.mem_sdiff.mp e.2).1)
      set y₀ := Classical.choose (Classical.choose_spec (hKT_ex e.1 (Finset.mem_sdiff.mp e.2).1))
      have hne0 : x₀ ≠ y₀ := (Classical.choose_spec (Classical.choose_spec (hKT_ex e.1 (Finset.mem_sdiff.mp e.2).1))).1
      have heq0 : e.1 = {x₀, y₀} := (Classical.choose_spec (Classical.choose_spec (hKT_ex e.1 (Finset.mem_sdiff.mp e.2).1))).2
      have hpair : ({x₀, y₀} : Finset (Fin n)) = {x, y} := heq0.symm.trans heq
      have hx0 : x₀ ∈ ({x, y} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_self _ _
      have hy0 : y₀ ∈ ({x, y} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hy0
      have hsub : e.1 ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e.2).1).1
      rcases hx0 with hx0 | hx0 <;> rcases hy0 with hy0 | hy0
      · exact (hne0 (hx0.trans hy0.symm)).elim
      · have h1 : (⟨x₀, hsub (by rw [heq0]; simp)⟩ : T) = ⟨x, hx⟩ := Subtype.ext hx0
        have h2 : (⟨y₀, hsub (by rw [heq0]; simp)⟩ : T) = ⟨y, hy⟩ := Subtype.ext hy0
        exact congrArg₂ (fun p q => colPair (eT.symm p) (eT.symm q)) h1 h2
      · have h1 : (⟨x₀, hsub (by rw [heq0]; simp)⟩ : T) = ⟨y, hy⟩ := Subtype.ext hx0
        have h2 : (⟨y₀, hsub (by rw [heq0]; simp)⟩ : T) = ⟨x, hx⟩ := Subtype.ext hy0
        exact (congrArg₂ (fun p q => colPair (eT.symm p) (eT.symm q)) h1 h2).trans (hcol_symm _ _)
      · exact (hne0 (hx0.trans hy0.symm)).elim
    refine ⟨cK, ?_, ?_⟩
    · -- Properness of cK
      intro e₁ e₂ hne hmeet heq
      obtain ⟨v, hv⟩ := hmeet
      have hv1 : v ∈ e₁.1 := (Finset.mem_inter.mp hv).1
      have hv2 : v ∈ e₂.1 := (Finset.mem_inter.mp hv).2
      have hsub1 : e₁.1 ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e₁.2).1).1
      have hsub2 : e₂.1 ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e₂.2).1).1
      have hcard1 : e₁.1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e₁.2).1).2
      have hcard2 : e₂.1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e₂.2).1).2
      obtain ⟨w₁, hw1⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv1, hcard1])
      obtain ⟨w₂, hw2⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv2, hcard2])
      have hw1_mem : w₁ ∈ e₁.1.erase v := hw1 ▸ Finset.mem_singleton_self _
      have hw2_mem : w₂ ∈ e₂.1.erase v := hw2 ▸ Finset.mem_singleton_self _
      have hw1_ne : w₁ ≠ v := (Finset.mem_erase.mp hw1_mem).1
      have hw2_ne : w₂ ≠ v := (Finset.mem_erase.mp hw2_mem).1
      have he1_eq : e₁.1 = {v, w₁} := by rw [← Finset.insert_erase hv1, hw1]
      have he2_eq : e₂.1 = {v, w₂} := by rw [← Finset.insert_erase hv2, hw2]
      rw [hcK_pair e₁ v w₁ (hsub1 hv1) (hsub1 (Finset.mem_erase.mp hw1_mem).2) he1_eq hw1_ne.symm,
          hcK_pair e₂ v w₂ (hsub2 hv2) (hsub2 (Finset.mem_erase.mp hw2_mem).2) he2_eq hw2_ne.symm] at heq
      have h1ne : eT.symm ⟨w₁, hsub1 (Finset.mem_erase.mp hw1_mem).2⟩ ≠ eT.symm ⟨v, hsub1 hv1⟩ :=
        fun h => hw1_ne (congrArg Subtype.val (eT.symm.injective h))
      have h2ne : eT.symm ⟨w₂, hsub2 (Finset.mem_erase.mp hw2_mem).2⟩ ≠ eT.symm ⟨v, hsub2 hv2⟩ :=
        fun h => hw2_ne (congrArg Subtype.val (eT.symm.injective h))
      have hweq := eT.symm.injective (hcol_inj_right _ _ _ h1ne h2ne heq)
      have hwval : w₁ = w₂ := congrArg Subtype.val hweq
      exact hne (Subtype.ext (he1_eq.trans (hwval ▸ he2_eq.symm)))
    · -- Every color c : Fin (t - 1) with c.val < t' - 1 misses ZERO vertices of T!
      have hperfect : ∀ c : Fin (t - 1), c.val < t' - 1 →
          ∀ p ∈ T, ∃ e : ↑(KT \ M), p ∈ e.1 ∧ (cK e).val = c.val := by
        intro c hclt p hpT
        let a : Fin t := eT.symm ⟨p, hpT⟩
        have hpartner : ∃ b' : Fin t, b' ≠ a ∧ rawPair a b' = c.val + 1 := by
          by_cases ha : a.val = t'
          · let bv : ℕ := if (c.val + 1) % 2 = 0 then (c.val + 1) / 2 else (c.val + 1 + t') / 2
            have hbv_lt : bv < t' := by dsimp only [bv]; split_ifs <;> omega
            refine ⟨⟨bv, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
            dsimp only [rawPair]; rw [if_pos ha]; dsimp only [bv]
            split_ifs with hpar
            · rw [show 2 * ((c.val + 1) / 2) = c.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
            · rw [show 2 * ((c.val + 1 + t') / 2) = (c.val + 1) + t' by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
          · by_cases h2a : (2 * a.val) % t' = c.val + 1
            · refine ⟨⟨t', by omega⟩, fun h => ha (congrArg Fin.val h).symm, ?_⟩
              dsimp only [rawPair]; rw [if_neg ha, if_pos rfl]; exact h2a
            · let bv : ℕ := (c.val + 1 + t' - a.val) % t'
              have hbv_lt : bv < t' := Nat.mod_lt _ ht'_pos
              have ha_lt : a.val < t' := by have := a.isLt; omega
              have hsum : (a.val + bv) % t' = c.val + 1 := by
                have h1 : (a.val + (c.val + 1 + t' - a.val) % t') % t' =
                    (a.val + (c.val + 1 + t' - a.val)) % t' := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                rw [show bv = (c.val + 1 + t' - a.val) % t' from rfl, h1,
                    show a.val + (c.val + 1 + t' - a.val) = (c.val + 1) + t' by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              refine ⟨⟨bv, by omega⟩, fun h => h2a (by
                have hba : bv = a.val := congrArg Fin.val h
                have hsum' : (a.val + a.val) % t' = c.val + 1 := by rwa [hba] at hsum
                rwa [two_mul]), ?_⟩
              dsimp only [rawPair]; rw [if_neg ha, if_neg (by omega)]; exact hsum
        obtain ⟨b', hba, hraw⟩ := hpartner
        let w : Fin n := (eT b').1
        have hwT : w ∈ T := (eT b').2
        have hpw : p ≠ w := fun h => hba (by
          have : (⟨p, hpT⟩ : T) = eT b' := Subtype.ext h
          exact (eT.symm_apply_eq.mpr this).symm)
        have hpairKT : ({p, w} : Finset (Fin n)) ∈ KT := hpair_mem_KT p w hpT hwT hpw
        have hcol_pw : (colPair a b').val = c.val := by
          dsimp only [colPair]; rw [if_neg (by omega)]; dsimp; omega
        have hnotM : ({p, w} : Finset (Fin n)) ∉ M := by
          intro hM
          have htop := hM_top {p, w} hM p w rfl hpw hpT hwT
          have hb_eq : eT.symm ⟨w, hwT⟩ = b' := eT.symm_apply_apply b'
          rw [hb_eq] at htop
          change (colPair a b').val = t' - 1 at htop
          omega
        refine ⟨⟨{p, w}, Finset.mem_sdiff.mpr ⟨hpairKT, hnotM⟩⟩, Finset.mem_insert_self _ _, ?_⟩
        have hb_eq : eT.symm ⟨w, hwT⟩ = b' := eT.symm_apply_apply b'
        rw [hcK_pair _ p w hpT hwT rfl hpw, hb_eq]
        exact hcol_pw
      intro c₁ c₂ hne
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      by_cases h1 : c₁.val < t' - 1
      · refine ⟨fun p hp => Or.inl (hperfect c₁ h1 p hp),
          ⟨c₁, Or.inl rfl, q₀, hq₀, fun p hp _ => hperfect c₁ h1 p hp⟩⟩
      · have h2 : c₂.val < t' - 1 := by
          have := c₁.isLt; have := c₂.isLt
          have hne_v : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
          omega
        refine ⟨fun p hp => Or.inr (hperfect c₂ h2 p hp),
          ⟨c₂, Or.inr rfl, q₀, hq₀, fun p hp _ => hperfect c₂ h2 p hp⟩⟩

/- ## Section 3: Coloring `LU \ I₀` into `Fin (n - 3)` with Universal `T_full` Overlap -/

/-- Colors `LU' = LU \ I₀` into `Fin (n - 3)` (leaving 2 completely unused slack colors `n - 3, n - 2`)
whenever `2 ≤ t = T_full.card`, `4 ≤ r = u - t`, `(3 * r) / 2 ≤ t - 1`, and every `LU`-block meeting
`T_full` is a 2-block disjoint from `b`.
Guarantees 100% universal overlap on `B₂ × T_full` (via `K_{T_full}` edges!) AND a single-miss
`(a_drop, a_keep, q)` witness for every `x ∈ B₂`. -/
theorem color_LU_of_large_Tfull {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ e ∈ I₀, Disjoint e b)
    (hI₀_pw : ∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (T_full : Finset (Fin n))
    (hTf_sub : T_full ⊆ Finset.univ \ b)
    (hTf2 : 2 ≤ T_full.card)
    (hr4 : 4 ≤ (Finset.univ \ b).card - T_full.card)
    (hlarge : (3 * ((Finset.univ \ b).card - T_full.card)) / 2 ≤ T_full.card - 1)
    (hTf_pair : ∀ p ∈ T_full,
      ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        p ∈ a → a.card = 2 ∧ Disjoint a b)
    (hchang_sharp : ∀ (L' : Finset (Finset (Fin n))) (b' : Finset (Fin n)) (db q : ℕ),
      b' ∈ L' →
      (∀ a ∈ L', ∀ c ∈ L', a ≠ c → (a ∩ c).card ≤ 1) →
      (∀ x ∈ b', (((L'.erase b').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b')).card)).filter
        (fun e => x ∈ e)).card ≤ db + 1) →
      2 ≤ (Finset.univ \ b').card →
      3 * (((Finset.univ \ b').card - 3) / 2) + min db (((Finset.univ \ b').card - 3) / 3) + 1 ≤ q →
      3 * (Finset.univ \ b').card - 6 + 2 * min db (((Finset.univ \ b').card - 2) / 2) < 2 * q →
      6 * (Finset.univ \ b').card - 9 + 5 * min db (((Finset.univ \ b').card - 2) / 2) < 4 * q →
      (9 * (Finset.univ \ b').card - 16 + 4 * min db (((Finset.univ \ b').card - 2) / 2) < 5 * q ∨
        3 * (Finset.univ \ b').card - 5 + 3 * min db (((Finset.univ \ b').card - 2) / 2) < 2 * q) →
      ∃ c : ↑((L'.erase b').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b')).card)) → Fin q,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ cU0 : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 3),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU0 A ≠ cU0 B) ∧
      (∀ x ∈ b,
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 2 →
        (∀ p ∈ T_full,
          ∃ A B : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀),
            x ∈ A.1 ∧ p ∈ B.1 ∧ B.1 ⊆ T_full ∧ cU0 A = cU0 B) ∧
        (∃ A_drop A_keep : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀),
          x ∈ A_drop.1 ∧ x ∈ A_keep.1 ∧ A_drop ≠ A_keep ∧
          (A_drop.1 ∩ b).Nonempty ∧
          ∃ q ∈ T_full, ∀ p ∈ T_full, p ≠ q →
            ∃ B : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀),
              p ∈ B.1 ∧ B.1 ⊆ T_full ∧ cU0 B = cU0 A_keep)) := by
  let U := Finset.univ \ b
  let u := U.card
  let t := T_full.card
  let r := u - t
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU' := LU \ I₀
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  have ht_le_u : t ≤ u := Finset.card_le_card hTf_sub
  have hr4' : 4 ≤ r := hr4
  have hlarge' : (3 * r) / 2 ≤ t - 1 := hlarge
  have hu6 : 6 ≤ u := by omega
  have ht_lt_n3 : t ≤ n - 3 := by omega
  -- Partition LU' into LU_K (⊆ T_full), LU_rem (disjoint from T_full), and LU_H (cross 2-edges)
  let LU_K := LU'.filter (fun e => e ⊆ T_full)
  let LU_rem := LU'.filter (fun e => Disjoint e T_full)
  let LU_H := LU' \ (LU_K ∪ LU_rem)
  -- Step 1: 1-factorization of K_{T_full} \ M_int
  let KT := T_full.powersetCard 2
  let M_int := I₀.filter (fun e => e ⊆ T_full)
  have hM_sub : ∀ e ∈ M_int, e ⊆ T_full ∧ e.card = 2 := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have heLU : e ∈ LU := hI₀_sub he'.1
    have he_ne : e.Nonempty := Finset.card_pos.mp (by
      have h2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp heLU).2
      have hle : (e ∩ U).card ≤ e.card := Finset.card_le_card Finset.inter_subset_left
      omega)
    obtain ⟨p, hp⟩ := he_ne
    exact ⟨he'.2, (hTf_pair p (he'.2 hp) e heLU hp).1⟩
  have hM_pw : ∀ e₁ ∈ M_int, ∀ e₂ ∈ M_int, e₁ ≠ e₂ → Disjoint e₁ e₂ :=
    fun e₁ h₁ e₂ h₂ hne => hI₀_pw e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne
  have hLUK_eq : LU_K = KT \ M_int := by
    ext e; constructor
    · intro he
      have he' := Finset.mem_filter.mp he
      have heLU : e ∈ LU := (Finset.mem_sdiff.mp he'.1).1
      have heNotI : e ∉ I₀ := (Finset.mem_sdiff.mp he'.1).2
      have h2 : 2 ≤ (e ∩ U).card := (Finset.mem_filter.mp heLU).2
      have hpos_e : 0 < e.card := by
        have hle := Finset.card_le_card (Finset.inter_subset_left : e ∩ U ⊆ e); omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos_e
      have he2 : e.card = 2 := (hTf_pair p (he'.2 hp) e heLU hp).1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨he'.2, he2⟩,
        fun hM => heNotI (Finset.mem_filter.mp hM).1⟩
    · intro he
      have he' := Finset.mem_sdiff.mp he
      have hsub : e ⊆ T_full := (Finset.mem_powersetCard.mp he'.1).1
      have hcard2 : e.card = 2 := (Finset.mem_powersetCard.mp he'.1).2
      obtain ⟨p₁, p₂, hp12, he_eq⟩ := Finset.card_eq_two.mp hcard2
      have hp1T : p₁ ∈ T_full := hsub (by rw [he_eq]; simp)
      have hp2T : p₂ ∈ T_full := hsub (by rw [he_eq]; simp)
      obtain ⟨a, haL, hp1a, hp2a⟩ := hcov p₁ p₂ hp12
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hp1a) (hTf_sub hp1T)
      have haU2 : 2 ≤ (a ∩ U).card := by
        have hsub2 : ({p₁, p₂} : Finset (Fin n)) ⊆ a ∩ U := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hp1a, hTf_sub hp1T⟩
          · exact Finset.mem_inter.mpr ⟨hp2a, hTf_sub hp2T⟩
        exact (Finset.card_pair hp12).symm ▸ Finset.card_le_card hsub2
      have haLU : a ∈ LU := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, haU2⟩
      have ha2 : a.card = 2 := (hTf_pair p₁ hp1T a haLU hp1a).1
      have ha_eq : a = e := by
        rw [he_eq]; symm
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [ha2, Finset.card_pair hp12])
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have heLU : e ∈ LU := ha_eq ▸ haLU
      have heNotI : e ∉ I₀ := fun hI => he'.2 (Finset.mem_filter.mpr ⟨hI, hsub⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heLU, heNotI⟩, hsub⟩
  obtain ⟨cK, hcK_prop, hcK_cov⟩ := one_factorization_with_matching T_full hTf2 M_int hM_sub hM_pw
  -- Step 2: Color LU_rem via hchang_sharp on b' = b ∪ T_full, L' = insert b' LU_rem, db = 1, q = (3 * r) / 2
  let b' : Finset (Fin n) := b ∪ T_full
  let L' : Finset (Finset (Fin n)) := insert b' LU_rem
  have hU'_eq : Finset.univ \ b' = U \ T_full := by
    ext z; simp only [b', U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]; tauto
  have hU'_card : (Finset.univ \ b').card = r := by
    rw [hU'_eq, Finset.card_sdiff_of_subset hTf_sub]
  have hLU'_eq : (L'.erase b').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b')).card) = LU_rem := by
    ext e; constructor
    · intro he
      have he1 := Finset.mem_erase.mp (Finset.mem_filter.mp he).1
      rcases Finset.mem_insert.mp he1.2 with rfl | hrem
      · exact (he1.1 rfl).elim
      · exact hrem
    · intro hrem
      have heLU : e ∈ LU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hrem).1).1
      have heDisjT : Disjoint e T_full := (Finset.mem_filter.mp hrem).2
      have hneb' : e ≠ b' := by
        intro h
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T_full.card)
        exact Finset.disjoint_left.mp heDisjT (h ▸ Finset.mem_union_right _ hp) hp
      have heU'_eq : e ∩ (Finset.univ \ b') = e ∩ U := by
        rw [hU'_eq]; ext z; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Finset.disjoint_left.mp heDisjT h.1⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hneb', Finset.mem_insert_of_mem hrem⟩, ?_⟩
      rw [heU'_eq]; exact (Finset.mem_filter.mp heLU).2
  have hlin' : ∀ a ∈ L', ∀ c ∈ L', a ≠ c → (a ∩ c).card ≤ 1 := by
    intro a ha c hc hne
    rcases Finset.mem_insert.mp ha with rfl | haR <;> rcases Finset.mem_insert.mp hc with rfl | hcR
    · exact (hne rfl).elim
    · have hcLU : c ∈ LU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcR).1).1
      have hcDisjT : Disjoint c T_full := (Finset.mem_filter.mp hcR).2
      have hcL : c ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hcLU).1).2
      have hcb : c ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp hcLU).1).1
      have hint : b' ∩ c = b ∩ c := by
        ext z; simp only [b', Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim id (fun hT => (Finset.disjoint_left.mp hcDisjT h2 hT).elim), h2⟩,
          fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩⟩
      rw [hint]; exact hlin b hb c hcL hcb.symm
    · have haLU : a ∈ LU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haR).1).1
      have haDisjT : Disjoint a T_full := (Finset.mem_filter.mp haR).2
      have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
      have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).1
      have hint : a ∩ b' = a ∩ b := by
        ext z; simp only [b', Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.elim id (fun hT => (Finset.disjoint_left.mp haDisjT h1 hT).elim)⟩,
          fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩⟩
      rw [hint]; exact hlin a haL b hb hab
    · have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp haR).1).1).1).2
      have hcL : c ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcR).1).1).1).2
      exact hlin a haL c hcL hne
  have hdb' : ∀ x ∈ b',
      (((L'.erase b').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b')).card)).filter (fun e => x ∈ e)).card ≤ 1 + 1 := by
    intro x hx
    rw [hLU'_eq]
    rcases Finset.mem_union.mp hx with hxb | hxT
    · exact (Finset.card_le_card fun e he => Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1,
         (Finset.mem_filter.mp he).2⟩).trans (hdb x hxb)
    · have hemp : LU_rem.filter (fun e => x ∈ e) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          (Finset.mem_filter.mp he).2 hxT
      rw [hemp, Finset.card_empty]; omega
  set q := (3 * r) / 2 with hq_def
  have hmin1 : min 1 ((r - 3) / 3) ≤ 1 := min_le_left _ _
  have hmin2 : min 1 ((r - 2) / 2) = 1 := min_eq_left (by omega)
  obtain ⟨c_rem, hc_rem_prop⟩ := hchang_sharp L' b' 1 q (Finset.mem_insert_self _ _) hlin' hdb'
    (by rw [hU'_card]; omega)
    (by rw [hU'_card]; omega)
    (by rw [hU'_card, hmin2]; omega)
    (by rw [hU'_card, hmin2]; omega)
    (Or.inr (by rw [hU'_card, hmin2]; omega))
  -- Combine cK on LU_K and c_rem on LU_rem into base coloring c0 on LU_K ∪ LU_rem → Fin (n - 3)
  have hKR_disj : Disjoint LU_K LU_rem := Finset.disjoint_left.mpr fun e hK hR => by
    have hsubK : e ⊆ T_full := (Finset.mem_filter.mp hK).2
    have hdisjR : Disjoint e T_full := (Finset.mem_filter.mp hR).2
    have heLU : e ∈ LU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hK).1).1
    have hpos_e : 0 < e.card := by
      have h2 := (Finset.mem_filter.mp heLU).2
      have hle := Finset.card_le_card (Finset.inter_subset_left : e ∩ U ⊆ e); omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos_e
    exact Finset.disjoint_left.mp hdisjR hp (hsubK hp)
  have hq_le_n3 : q ≤ n - 3 := by omega
  let cBase : Finset (Fin n) → Fin (n - 3) := fun e =>
    if hK : e ∈ LU_K then ⟨(cK ⟨e, hLUK_eq ▸ hK⟩).val, by have := (cK ⟨e, hLUK_eq ▸ hK⟩).isLt; omega⟩
    else if hR : e ∈ LU_rem then ⟨(c_rem ⟨e, hLU'_eq.symm ▸ hR⟩).val, by have := (c_rem ⟨e, hLU'_eq.symm ▸ hR⟩).isLt; omega⟩
    else ⟨0, by omega⟩
  have hcBase_prop : ∀ A ∈ LU_K ∪ LU_rem, ∀ B ∈ LU_K ∪ LU_rem, A ≠ B → (A ∩ B).Nonempty → cBase A ≠ cBase B := by
    intro A hA B hB hne hmeet heq
    rcases Finset.mem_union.mp hA with hAK | hAR <;> rcases Finset.mem_union.mp hB with hBK | hBR
    · dsimp only [cBase] at heq; rw [dif_pos hAK, dif_pos hBK] at heq
      have hval := congrArg Fin.val heq; dsimp at hval
      exact hcK_prop ⟨A, hLUK_eq ▸ hAK⟩ ⟨B, hLUK_eq ▸ hBK⟩ (fun h => hne (Subtype.mk.inj h)) hmeet (Fin.ext hval)
    · obtain ⟨v, hv⟩ := hmeet
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hBR).2 (Finset.mem_inter.mp hv).2
        ((Finset.mem_filter.mp hAK).2 (Finset.mem_inter.mp hv).1)
    · obtain ⟨v, hv⟩ := hmeet
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hAR).2 (Finset.mem_inter.mp hv).1
        ((Finset.mem_filter.mp hBK).2 (Finset.mem_inter.mp hv).2)
    · have hnotAK : A ∉ LU_K := fun h => Finset.disjoint_left.mp hKR_disj h hAR
      have hnotBK : B ∉ LU_K := fun h => Finset.disjoint_left.mp hKR_disj h hBR
      dsimp only [cBase] at heq; rw [dif_neg hnotAK, dif_pos hAR, dif_neg hnotBK, dif_pos hBR] at heq
      have hval := congrArg Fin.val heq; dsimp at hval
      exact hc_rem_prop ⟨A, hLU'_eq.symm ▸ hAR⟩ ⟨B, hLU'_eq.symm ▸ hBR⟩ (fun h => hne (Subtype.mk.inj h)) hmeet (Fin.ext hval)
  -- Step 3: Greedy extension of cBase from LU_K ∪ LU_rem to all of LU' = (LU_K ∪ LU_rem) ∪ LU_H!
  -- Every e ∈ LU_H is a 2-block {p, z} ⊆ U (since e meets T_full!), hence meets ≤ 2u - 4 < n - 3 other blocks of LU'!
  have hH_card2 : ∀ e ∈ LU_H, e.card = 2 ∧ e ⊆ U := by
    intro e heH
    have heLU' : e ∈ LU' := (Finset.mem_sdiff.mp heH).1
    have heLU : e ∈ LU := (Finset.mem_sdiff.mp heLU').1
    have hnotR : e ∉ LU_rem := fun h => (Finset.mem_sdiff.mp heH).2 (Finset.mem_union_right _ h)
    have hnotDisj : ¬ Disjoint e T_full := fun h => hnotR (Finset.mem_filter.mpr ⟨heLU', h⟩)
    rw [Finset.not_disjoint_iff] at hnotDisj
    obtain ⟨p, hpe, hpT⟩ := hnotDisj
    obtain ⟨h2, hdb_e⟩ := hTf_pair p hpT e heLU hpe
    exact ⟨h2, fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.disjoint_left.mp hdb_e hz⟩⟩
  have hgreedy : ∀ S ⊆ LU_H,
      ∃ f : Finset (Fin n) → Fin (n - 3),
        (∀ e ∈ LU_K ∪ LU_rem, f e = cBase e) ∧
        (∀ A ∈ (LU_K ∪ LU_rem) ∪ S, ∀ B ∈ (LU_K ∪ LU_rem) ∪ S, A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; refine ⟨cBase, fun _ _ => rfl, ?_⟩
      simpa using hcBase_prop
    | @insert e₀ S₀ he₀S ih =>
      intro hsub
      have he₀H : e₀ ∈ LU_H := hsub (Finset.mem_insert_self _ _)
      have hS₀H : S₀ ⊆ LU_H := (Finset.subset_insert _ _).trans hsub
      obtain ⟨f₀, hf0_base, hf0_prop⟩ := ih hS₀H
      have hcard2_e0 : e₀.card = 2 := (hH_card2 e₀ he₀H).1
      have hsubU_e0 : e₀ ⊆ U := (hH_card2 e₀ he₀H).2
      obtain ⟨w₁, w₂, hw12, he0_eq⟩ := Finset.card_eq_two.mp hcard2_e0
      have hw1U : w₁ ∈ U := hsubU_e0 (by rw [he0_eq]; simp)
      have hw2U : w₂ ∈ U := hsubU_e0 (by rw [he0_eq]; simp)
      let D := (LU_K ∪ LU_rem) ∪ S₀
      let N := D.filter (fun a => (a ∩ e₀).Nonempty)
      have hD_sub : D ⊆ LU' := by
        refine Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (hS₀H.trans Finset.sdiff_subset)
      have he0_notD : e₀ ∉ D := fun h => by
        rcases Finset.mem_union.mp h with hKR | hS
        · exact (Finset.mem_sdiff.mp he₀H).2 hKR
        · exact he₀S hS
      have hN_sub : N ⊆ ((LU.filter (fun a => w₁ ∈ a)).erase e₀) ∪ ((LU.filter (fun a => w₂ ∈ a)).erase e₀) := by
        intro a ha
        have haD : a ∈ D := (Finset.mem_filter.mp ha).1
        have haLU : a ∈ LU := (Finset.mem_sdiff.mp (hD_sub haD)).1
        have hne : a ≠ e₀ := fun h => he0_notD (h ▸ haD)
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp ha).2
        have hza : z ∈ a := (Finset.mem_inter.mp hz).1
        have hze0 : z ∈ e₀ := (Finset.mem_inter.mp hz).2
        rw [he0_eq, Finset.mem_insert, Finset.mem_singleton] at hze0
        rcases hze0 with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨haLU, hza⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨haLU, hza⟩⟩)
      have he0LU : e₀ ∈ LU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he₀H).1).1
      have he0_w1 : e₀ ∈ LU.filter (fun a => w₁ ∈ a) := Finset.mem_filter.mpr ⟨he0LU, by rw [he0_eq]; simp⟩
      have he0_w2 : e₀ ∈ LU.filter (fun a => w₂ ∈ a) := Finset.mem_filter.mpr ⟨he0LU, by rw [he0_eq]; simp⟩
      have hN_card : N.card ≤ 2 * u - 4 := by
        have h1 := Finset.card_le_card hN_sub
        have h2 := Finset.card_union_le ((LU.filter (fun a => w₁ ∈ a)).erase e₀) ((LU.filter (fun a => w₂ ∈ a)).erase e₀)
        rw [Finset.card_erase_of_mem he0_w1, Finset.card_erase_of_mem he0_w2] at h2
        have hd1 := deg_LU_at_y_le L b hlin hw1U
        have hd2 := deg_LU_at_y_le L b hlin hw2U
        change (LU.filter (fun a => w₁ ∈ a)).card ≤ u - 1 at hd1
        change (LU.filter (fun a => w₂ ∈ a)).card ≤ u - 1 at hd2
        omega
      let used := N.image f₀
      have hused_lt : used.card < n - 3 := by
        have hle := Finset.card_image_le (f := f₀) (s := N)
        change used.card ≤ N.card at hle
        omega
      have hfree_pos : 0 < (Finset.univ \ used).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨c_new, hc_new⟩ := Finset.card_pos.mp hfree_pos
      have hc_not_used : c_new ∉ used := (Finset.mem_sdiff.mp hc_new).2
      let f₁ : Finset (Fin n) → Fin (n - 3) := fun a => if a = e₀ then c_new else f₀ a
      refine ⟨f₁, fun e heKR => ?_, fun A hA B hB hne hmeet => ?_⟩
      · have hne0 : e ≠ e₀ := fun h => he0_notD (Finset.mem_union_left _ (by rwa [← h]))
        dsimp only [f₁]; rw [if_neg hne0]; exact hf0_base e heKR
      · have hmem_split : ∀ X ∈ (LU_K ∪ LU_rem) ∪ insert e₀ S₀, X = e₀ ∨ X ∈ D := fun X hX => by
          rcases Finset.mem_union.mp hX with h1 | h2
          · exact Or.inr (Finset.mem_union_left _ h1)
          · rcases Finset.mem_insert.mp h2 with rfl | hS
            · exact Or.inl rfl
            · exact Or.inr (Finset.mem_union_right _ hS)
        rcases hmem_split A hA with rfl | hAD <;> rcases hmem_split B hB with rfl | hBD
        · exact (hne rfl).elim
        · dsimp only [f₁]; rw [if_pos rfl, if_neg (Ne.symm hne)]
          intro heq
          have hBN : B ∈ N := Finset.mem_filter.mpr ⟨hBD, by rw [Finset.inter_comm]; exact hmeet⟩
          exact hc_not_used (Finset.mem_image.mpr ⟨B, hBN, heq.symm⟩)
        · dsimp only [f₁]; rw [if_neg hne, if_pos rfl]
          intro heq
          have hAN : A ∈ N := Finset.mem_filter.mpr ⟨hAD, hmeet⟩
          exact hc_not_used (Finset.mem_image.mpr ⟨A, hAN, heq⟩)
        · have hAe0 : A ≠ e₀ := fun h => he0_notD (h ▸ hAD)
          have hBe0 : B ≠ e₀ := fun h => he0_notD (h ▸ hBD)
          dsimp only [f₁]; rw [if_neg hAe0, if_neg hBe0]
          exact hf0_prop A hAD B hBD hne hmeet
  obtain ⟨fAll, hfAll_base, hfAll_prop⟩ := hgreedy LU_H (Finset.Subset.refl _)
  have hunion_LU' : (LU_K ∪ LU_rem) ∪ LU_H = LU' := by
    ext e; simp only [LU_H, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hKR | ⟨h1, _⟩)
      · rcases hKR with hK | hR
        · exact (Finset.mem_filter.mp hK).1
        · exact (Finset.mem_filter.mp hR).1
      · exact h1
    · intro h1; by_cases hKR : e ∈ LU_K ∪ LU_rem
      · exact Or.inl (Finset.mem_union.mp hKR)
      · exact Or.inr ⟨h1, fun h => hKR (Finset.mem_union.mpr h)⟩
  let cU0 : ↑LU' → Fin (n - 3) := fun A => fAll A.1
  refine ⟨cU0, fun A B hne hmeet =>
    hfAll_prop A.1 (hunion_LU'.symm ▸ A.2) B.1 (hunion_LU'.symm ▸ B.2) (fun h => hne (Subtype.ext h)) hmeet, ?_⟩
  -- Step 4: Universal overlap + single-miss witness for every x ∈ B₂!
  intro x hxb hdx2
  change (LU.filter (fun a => x ∈ a)).card = 2 at hdx2
  obtain ⟨a₁, a₂, ha12, ha_eq⟩ := Finset.card_eq_two.mp hdx2
  have ha1_mem : a₁ ∈ LU.filter (fun a => x ∈ a) := ha_eq ▸ Finset.mem_insert_self _ _
  have ha2_mem : a₂ ∈ LU.filter (fun a => x ∈ a) := ha_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha1_LU : a₁ ∈ LU := (Finset.mem_filter.mp ha1_mem).1
  have ha2_LU : a₂ ∈ LU := (Finset.mem_filter.mp ha2_mem).1
  have hx_a1 : x ∈ a₁ := (Finset.mem_filter.mp ha1_mem).2
  have hx_a2 : x ∈ a₂ := (Finset.mem_filter.mp ha2_mem).2
  have ha_in_rem : ∀ a ∈ LU, x ∈ a → a ∈ LU_rem := fun a haLU hxa => by
    have hnotI : a ∉ I₀ := fun hI => Finset.disjoint_left.mp (hI₀_disj_b a hI) hxa hxb
    have hdisjT : Disjoint a T_full := Finset.disjoint_left.mpr fun p hpa hpT =>
      Finset.disjoint_left.mp (hTf_pair p hpT a haLU hpa).2 hxa hxb
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haLU, hnotI⟩, hdisjT⟩
  have ha1_rem : a₁ ∈ LU_rem := ha_in_rem a₁ ha1_LU hx_a1
  have ha2_rem : a₂ ∈ LU_rem := ha_in_rem a₂ ha2_LU hx_a2
  have ha1_LU' : a₁ ∈ LU' := (Finset.mem_filter.mp ha1_rem).1
  have ha2_LU' : a₂ ∈ LU' := (Finset.mem_filter.mp ha2_rem).1
  have ha1_notK : a₁ ∉ LU_K := fun h => Finset.disjoint_left.mp hKR_disj h ha1_rem
  have ha2_notK : a₂ ∉ LU_K := fun h => Finset.disjoint_left.mp hKR_disj h ha2_rem
  let c1_raw := c_rem ⟨a₁, hLU'_eq.symm ▸ ha1_rem⟩
  let c2_raw := c_rem ⟨a₂, hLU'_eq.symm ▸ ha2_rem⟩
  have hc12_raw : c1_raw ≠ c2_raw :=
    hc_rem_prop ⟨a₁, hLU'_eq.symm ▸ ha1_rem⟩ ⟨a₂, hLU'_eq.symm ▸ ha2_rem⟩
      (fun h => ha12 (Subtype.mk.inj h)) ⟨x, Finset.mem_inter.mpr ⟨hx_a1, hx_a2⟩⟩
  let c1_t : Fin (t - 1) := ⟨c1_raw.val, by have := c1_raw.isLt; omega⟩
  let c2_t : Fin (t - 1) := ⟨c2_raw.val, by have := c2_raw.isLt; omega⟩
  have hc12_t : c1_t ≠ c2_t := fun h => hc12_raw (Fin.ext (by have := congrArg Fin.val h; exact this))
  have hcU_a1 : (cU0 ⟨a₁, ha1_LU'⟩).val = c1_t.val := by
    change (fAll a₁).val = c1_raw.val
    rw [hfAll_base a₁ (Finset.mem_union_right _ ha1_rem)]
    dsimp only [cBase]; rw [dif_neg ha1_notK, dif_pos ha1_rem]
  have hcU_a2 : (cU0 ⟨a₂, ha2_LU'⟩).val = c2_t.val := by
    change (fAll a₂).val = c2_raw.val
    rw [hfAll_base a₂ (Finset.mem_union_right _ ha2_rem)]
    dsimp only [cBase]; rw [dif_neg ha2_notK, dif_pos ha2_rem]
  have hcU_of_K : ∀ e : ↑(KT \ M_int),
      ∃ B : ↑LU', B.1 = e.1 ∧ B.1 ⊆ T_full ∧ (cU0 B).val = (cK e).val := fun e => by
    have heK : e.1 ∈ LU_K := hLUK_eq.symm ▸ e.2
    have heLU' : e.1 ∈ LU' := (Finset.mem_filter.mp heK).1
    refine ⟨⟨e.1, heLU'⟩, rfl, (Finset.mem_filter.mp heK).2, ?_⟩
    change (fAll e.1).val = (cK e).val
    rw [hfAll_base e.1 (Finset.mem_union_left _ heK)]
    dsimp only [cBase]; rw [dif_pos heK]
  obtain ⟨hpair_cov, ⟨c_keep, hck_or, q, hqT, hq_cov⟩⟩ := hcK_cov c1_t c2_t hc12_t
  refine ⟨fun p hpT => ?_, ?_⟩
  · rcases hpair_cov p hpT with ⟨e, hpe, hce⟩ | ⟨e, hpe, hce⟩
    · obtain ⟨B, hBeq, hBsub, hBc⟩ := hcU_of_K e
      exact ⟨⟨a₁, ha1_LU'⟩, B, hx_a1, hBeq ▸ hpe, hBsub, Fin.ext (by omega)⟩
    · obtain ⟨B, hBeq, hBsub, hBc⟩ := hcU_of_K e
      exact ⟨⟨a₂, ha2_LU'⟩, B, hx_a2, hBeq ▸ hpe, hBsub, Fin.ext (by omega)⟩
  · rcases hck_or with rfl | rfl
    · refine ⟨⟨a₂, ha2_LU'⟩, ⟨a₁, ha1_LU'⟩, hx_a2, hx_a1, fun h => ha12 (Subtype.mk.inj h).symm,
        ⟨x, Finset.mem_inter.mpr ⟨hx_a2, hxb⟩⟩, q, hqT, fun p hpT hpq => ?_⟩
      obtain ⟨e, hpe, hce⟩ := hq_cov p hpT hpq
      obtain ⟨B, hBeq, hBsub, hBc⟩ := hcU_of_K e
      exact ⟨B, hBeq ▸ hpe, hBsub, Fin.ext (by omega)⟩
    · refine ⟨⟨a₁, ha1_LU'⟩, ⟨a₂, ha2_LU'⟩, hx_a1, hx_a2, fun h => ha12 (Subtype.mk.inj h),
        ⟨x, Finset.mem_inter.mpr ⟨hx_a1, hxb⟩⟩, q, hqT, fun p hpT hpq => ?_⟩
      obtain ⟨e, hpe, hce⟩ := hq_cov p hpT hpq
      obtain ⟨B, hBeq, hBsub, hBc⟩ := hcU_of_K e
      exact ⟨B, hBeq ▸ hpe, hBsub, Fin.ext (by omega)⟩

/- ## Section 4: Complete Theorem 1 Large-`T_full` Closure (`color_of_large_Tfull_of_I0`) -/

lemma mem_G_of_dx_zero {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x y : Fin n} (hxb : x ∈ b) (hyU : y ∈ Finset.univ \ b)
    (hdx0 : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0) :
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

lemma deg_G_add_deg_LUb_eq_aux {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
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

lemma deg_G_add_two_mul_deg_LU_le_aux {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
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

/-- Single-step slack-color recoloring for a `T_tri` vertex `v` and `x ∈ B₂`:
recolors `{A_drop, {v, q}}` to an unused color `cS`, creating overlap `≥ 1` at `(x, v)` AND `(x, q)`
while preserving all colors on `K_{T_full}` and all blocks meeting `b \ {x}`. -/
lemma recolor_one_slack {n : ℕ} {LU' : Finset (Finset (Fin n))} (b T_full : Finset (Fin n))
    (hTf_disj_b : Disjoint T_full b)
    (cU : ↑LU' → Fin (n - 1))
    (hcU : ∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (cS : Fin (n - 1))
    (hcS_free : ∀ A : ↑LU', cU A ≠ cS)
    (A_drop : ↑LU') (x : Fin n) (hx_Adrop : x ∈ A_drop.1) (hxb : x ∈ b)
    (hAdrop_b1 : (A_drop.1 ∩ b).card ≤ 1)
    (v q : Fin n) (hvq_mem : ({v, q} : Finset (Fin n)) ∈ LU')
    (hv_notTf : v ∉ T_full)
    (hv_notAdrop : v ∉ A_drop.1) (hq_notAdrop : q ∉ A_drop.1)
    (hvq_disj_b : Disjoint ({v, q} : Finset (Fin n)) b) :
    let e_vq : ↑LU' := ⟨{v, q}, hvq_mem⟩
    let cU' : ↑LU' → Fin (n - 1) := fun A => if A = A_drop ∨ A = e_vq then cS else cU A
    (∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU' A ≠ cU' B) ∧
    (∀ A : ↑LU', A ≠ A_drop → A ≠ e_vq → cU' A = cU A) ∧
    (∀ B : ↑LU', B.1 ⊆ T_full → cU' B = cU B) ∧
    (∀ x' ∈ b, x' ≠ x → ∀ A : ↑LU', x' ∈ A.1 → cU' A = cU A) ∧
    (cU' A_drop = cS ∧ cU' e_vq = cS) ∧
    (∀ cS' : Fin (n - 1), cS' ≠ cS → (∀ A : ↑LU', cU A ≠ cS') → ∀ A : ↑LU', cU' A ≠ cS') := by
  intro e_vq cU'
  have hdisj_Ae : Disjoint A_drop.1 e_vq.1 := by
    rw [Finset.disjoint_right]
    intro z hz
    change z ∈ ({v, q} : Finset (Fin n)) at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hne hmeet heq
    dsimp only [cU'] at heq
    by_cases hA : A = A_drop ∨ A = e_vq <;> by_cases hB : B = A_drop ∨ B = e_vq
    · rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact hne rfl
      · obtain ⟨z, hz⟩ := hmeet
        exact Finset.disjoint_left.mp hdisj_Ae (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
      · obtain ⟨z, hz⟩ := hmeet
        exact Finset.disjoint_left.mp hdisj_Ae (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1
      · exact hne rfl
    · rw [if_pos hA, if_neg hB] at heq; exact hcS_free B heq.symm
    · rw [if_neg hA, if_pos hB] at heq; exact hcS_free A heq
    · rw [if_neg hA, if_neg hB] at heq; exact hcU A B hne hmeet heq
  · intro A h1 h2; dsimp only [cU']; rw [if_neg (fun h => h.elim h1 h2)]
  · intro B hBsub
    have h1 : B ≠ A_drop := fun h =>
      Finset.disjoint_left.mp hTf_disj_b (hBsub (h ▸ hx_Adrop)) hxb
    have h2 : B ≠ e_vq := fun h =>
      hv_notTf (hBsub (by rw [h]; exact Finset.mem_insert_self _ _))
    dsimp only [cU']; rw [if_neg (fun h => h.elim h1 h2)]
  · intro x' hx'b hne A hx'A
    have h1 : A ≠ A_drop := by
      intro h
      have hAeq : A.1 = A_drop.1 := congrArg Subtype.val h
      have hsub : ({x, x'} : Finset (Fin n)) ⊆ A_drop.1 ∩ b := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hx_Adrop, hxb⟩
        · exact Finset.mem_inter.mpr ⟨hAeq ▸ hx'A, hx'b⟩
      have h2 := (Finset.card_pair hne.symm).symm ▸ Finset.card_le_card hsub
      omega
    have h2 : A ≠ e_vq := fun h => by
      have heq : A.1 = ({v, q} : Finset (Fin n)) := congrArg Subtype.val h
      exact Finset.disjoint_left.mp hvq_disj_b (heq ▸ hx'A) hx'b
    dsimp only [cU']; rw [if_neg (fun h => h.elim h1 h2)]
  · exact ⟨by dsimp only [cU']; rw [if_pos (Or.inl rfl)], by dsimp only [cU']; rw [if_pos (Or.inr rfl)]⟩
  · intro cS' hne hcS' A; dsimp only [cU']; split_ifs
    · exact hne.symm
    · exact hcS' A

/-- Complete Theorem 1 Large-`T_full` Closure (`color_of_large_Tfull_of_I0`):
Closes EVERY `D_b ≤ 2` large-block complete linear space (`4 ≤ u ≤ |b|`, `B₂` nonempty)
for which an admissible matching `I₀ ⊆ LU_disj` leaves `T_tri.card ≤ 2`, `deg_{LU \ I₀}(y) ≤ u - 2`
for all `dy y ≤ 1`, only 2-blocks disjoint from `b` at `T_full`, and `(3 * (u - |T_full|)) / 2 ≤ |T_full| - 1`
(including all `3 * u + 2 ≤ 5 * |T_full|` and odd-`r` `3 * u + 1 ≤ 5 * |T_full|`). -/
theorem color_of_large_Tfull_of_I0 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h2b : n ≤ 2 * b.card)
    (hdb : ∀ x ∈ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card ≤ 2)
    (hB2_ne : (b.filter (fun x =>
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 2)).Nonempty)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ e ∈ I₀, Disjoint e b)
    (hI₀_pw : ∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂)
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
    (hTf_pair : ∀ p ∈ Finset.univ \ b,
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => p ∈ a ∧ (a ∩ b).Nonempty)).card = 0 →
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => p ∈ a)).card = (Finset.univ \ b).card - 2 →
      (∃ e ∈ I₀, p ∈ e) →
      ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        p ∈ a → a.card = 2 ∧ Disjoint a b)
    (hTf2 : 2 ≤ ((Finset.univ \ b).filter (fun y =>
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2 ∧
      ∃ e ∈ I₀, y ∈ e)).card)
    (hlarge : (3 * ((Finset.univ \ b).card - ((Finset.univ \ b).filter (fun y =>
      (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
      ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
        (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2 ∧
      ∃ e ∈ I₀, y ∈ e)).card)) / 2 ≤
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0 ∧
        ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
          (fun a => y ∈ a)).card = (Finset.univ \ b).card - 2 ∧
        ∃ e ∈ I₀, y ∈ e)).card - 1)
    (hchang_sharp : ∀ (L' : Finset (Finset (Fin n))) (b' : Finset (Fin n)) (db q : ℕ),
      b' ∈ L' →
      (∀ a ∈ L', ∀ c ∈ L', a ≠ c → (a ∩ c).card ≤ 1) →
      (∀ x ∈ b', (((L'.erase b').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b')).card)).filter
        (fun e => x ∈ e)).card ≤ db + 1) →
      2 ≤ (Finset.univ \ b').card →
      3 * (((Finset.univ \ b').card - 3) / 2) + min db (((Finset.univ \ b').card - 3) / 3) + 1 ≤ q →
      3 * (Finset.univ \ b').card - 6 + 2 * min db (((Finset.univ \ b').card - 2) / 2) < 2 * q →
      6 * (Finset.univ \ b').card - 9 + 5 * min db (((Finset.univ \ b').card - 2) / 2) < 4 * q →
      (9 * (Finset.univ \ b').card - 16 + 4 * min db (((Finset.univ \ b').card - 2) / 2) < 5 * q ∨
        3 * (Finset.univ \ b').card - 5 + 3 * min db (((Finset.univ \ b').card - 2) / 2) < 2 * q) →
      ∃ c : ↑((L'.erase b').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b')).card)) → Fin q,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hTov_B0_peel :
      ∀ (cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1)),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) →
      ∀ (bonus : Fin n → ℕ),
        (∀ y ∈ Finset.univ \ b,
          ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
            (fun a => y ∈ a)).card + bonus y ≤ (Finset.univ \ b).card - 1) →
      ∀ (T_ov : Finset (Fin n)),
        (∀ y ∈ T_ov,
          1 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
            (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y) →
        (∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 2 →
          e.2 ∈ T_ov →
          1 ≤
            ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                (fun A => e.1 ∈ A.1)).image cU) ∩
             (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                (fun A => e.2 ∈ A.1)).image cU)).card) →
      ∀ (E01_B0 M_top1 : Finset (Fin n × Fin n)),
        E01_B0 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) →
        M_top1 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) →
        Disjoint E01_B0 M_top1 →
        (∀ e ∈ E01_B0,
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0) →
        (∀ e ∈ M_top1,
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0) →
        (∀ x : Fin n, (E01_B0.filter (fun e => e.1 = x)).card ≤ 1) →
        (∀ x : Fin n, (M_top1.filter (fun e => e.1 = x)).card ≤ 1) →
        (∀ x ∈ b,
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => x ∈ a)).card = 0 →
          (E01_B0.filter (fun e => e.1 = x)).card = 1 ∧ (M_top1.filter (fun e => e.1 = x)).card = 1) →
        (∀ e ∈ M_top1, e.2 ∈ T_ov) →
        (∀ y ∈ Finset.univ \ b, y ∉ T_ov →
          2 ≤ (E01_B0.filter (fun e => e.2 = y)).card +
              (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y) →
        (∀ y ∈ T_ov,
          (Finset.univ \ b).card - 2 ≤
            ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
              (E01_B0 ∪ M_top1)).filter (fun e => e.2 = y)).card) →
        ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hTov_D3 :
      ∀ (cU : ↑(((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀) → Fin (n - 1)),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) →
      ∀ (bonus : Fin n → ℕ),
        (∀ y ∈ Finset.univ \ b,
          ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) \ I₀).filter
            (fun a => y ∈ a)).card + bonus y ≤ (Finset.univ \ b).card - 1) →
      ∀ (T_ov : Finset (Fin n)),
        (∀ e ∈ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L),
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 2 →
          e.2 ∈ T_ov →
          1 ≤
            ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                (fun A => e.1 ∈ A.1)).image cU) ∩
             (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                (fun A => e.2 ∈ A.1)).image cU)).card) →
      ∀ (E0 M_top1 M_top2 : Finset (Fin n × Fin n)),
        E0 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) →
        M_top1 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) →
        M_top2 ⊆ (b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L) →
        Disjoint E0 M_top1 →
        Disjoint E0 M_top2 →
        Disjoint M_top1 M_top2 →
        (∀ e ∈ M_top1,
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0) →
        (∀ e ∈ M_top2,
          (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card = 0) →
        (∀ x : Fin n, (E0.filter (fun e => e.1 = x)).card ≤ 1) →
        (∀ x : Fin n, (M_top1.filter (fun e => e.1 = x)).card ≤ 1) →
        (∀ x : Fin n, (M_top2.filter (fun e => e.1 = x)).card ≤ 1) →
        (∀ x : Fin n,
          ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
            (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.1 = x)).card ≤ (Finset.univ \ b).card - 3) →
        (∀ y ∈ Finset.univ \ b,
          (y ∈ T_ov ∧
            1 ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                  (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
            1 ≤ (E0.filter (fun e => e.2 = y)).card ∧
            (Finset.univ \ b).card - 3 ≤
              ((((b ×ˢ (Finset.univ \ b)).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)) \
                (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.2 = y)).card) ∨
          (1 ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                  (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
            2 ≤ (E0.filter (fun e => e.2 = y)).card ∧
            (∃ e ∈ E0, e.2 = y ∧
              ((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter (fun a => e.1 ∈ a)).card ≤ 1 ∨
                1 ≤
                  ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                      (fun A => e.1 ∈ A.1)).image cU) ∩
                   (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter
                      (fun A => e.2 ∈ A.1)).image cU)).card)) ∧
            (M_top1.filter (fun e => e.2 = y)).card = 0 ∧
            (M_top2.filter (fun e => e.2 = y)).card = 0) ∨
          (2 ≤ (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                  (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
            3 ≤ (E0.filter (fun e => e.2 = y)).card +
                (((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).filter
                  (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card + bonus y ∧
            (M_top1.filter (fun e => e.2 = y)).card = 0 ∧
            (M_top2.filter (fun e => e.2 = y)).card = 0)) →
        ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hU0_le :
      ((Finset.univ \ b).filter (fun y =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)).card ≤
      2 * (b.filter (fun x =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => x ∈ a)).card = 0)).card +
      (b.filter (fun x =>
        (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
          (fun a => x ∈ a)).card = 1)).card →
      ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU' := LU \ I₀
  let G := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  let dx : Fin n → ℕ := fun x => (LU.filter (fun a => x ∈ a)).card
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let B₀ := b.filter (fun x => dx x = 0)
  let B₁ := b.filter (fun x => dx x = 1)
  let B₂ := b.filter (fun x => dx x = 2)
  let U₀ := U.filter (fun y => dy y = 0)
  let T_full := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ∃ e ∈ I₀, y ∈ e)
  let T_tri := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ¬ ∃ e ∈ I₀, y ∈ e)
  let t := T_full.card
  let r := u - t
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hb_add_u : b.card + u = n := by
    dsimp only [u, U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
    have : b.card ≤ n := by simpa using Finset.card_le_univ b
    omega
  have hu_le_b : u ≤ b.card := by omega
  have hTf_sub : T_full ⊆ U := Finset.filter_subset _ _
  have hTt_sub : T_tri ⊆ U := Finset.filter_subset _ _
  have hTfTt_disj : Disjoint T_full T_tri := Finset.disjoint_left.mpr fun y h1 h2 =>
    (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2
  -- Prove 4 + T_tri.card ≤ r (hence 4 ≤ r) from hB2_ne!
  have hr_ge_4_add_tri : 4 + T_tri.card ≤ r := by
    obtain ⟨x₀, hx₀⟩ := hB2_ne
    have hx0b : x₀ ∈ b := (Finset.mem_filter.mp hx₀).1
    have hx0_2 : (LU.filter (fun a => x₀ ∈ a)).card = 2 := (Finset.mem_filter.mp hx₀).2
    obtain ⟨a₁, a₂, ha12, ha_eq⟩ := Finset.card_eq_two.mp hx0_2
    have ha1_m : a₁ ∈ LU.filter (fun a => x₀ ∈ a) := ha_eq ▸ Finset.mem_insert_self _ _
    have ha2_m : a₂ ∈ LU.filter (fun a => x₀ ∈ a) := ha_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have ha1_LU : a₁ ∈ LU := (Finset.mem_filter.mp ha1_m).1
    have ha2_LU : a₂ ∈ LU := (Finset.mem_filter.mp ha2_m).1
    have hx0_a1 : x₀ ∈ a₁ := (Finset.mem_filter.mp ha1_m).2
    have hx0_a2 : x₀ ∈ a₂ := (Finset.mem_filter.mp ha2_m).2
    have ha1_L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha1_LU).1).2
    have ha2_L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha2_LU).1).2
    have hd_a12 : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      have hzx0 : z ≠ x₀ := fun h => Finset.disjoint_left.mp hbu_disj hx0b (h ▸ (Finset.mem_inter.mp hz1).2)
      have hsub : ({z, x₀} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (Finset.mem_inter.mp hz2).1⟩
        · exact Finset.mem_inter.mpr ⟨hx0_a1, hx0_a2⟩
      have h2 := (Finset.card_pair hzx0).symm ▸ Finset.card_le_card hsub
      have := hlin a₁ ha1_L a₂ ha2_L ha12; omega
    have hnotU0 : ∀ a ∈ LU, x₀ ∈ a → ∀ y ∈ a ∩ U, dy y ≠ 0 := fun a haLU hx0a y hy h0 => by
      have hmem : a ∈ LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty) :=
        Finset.mem_filter.mpr ⟨haLU, (Finset.mem_inter.mp hy).1, ⟨x₀, Finset.mem_inter.mpr ⟨hx0a, hx0b⟩⟩⟩
      have hpos : 0 < dy y := Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    have hdisj_T : Disjoint ((a₁ ∩ U) ∪ (a₂ ∩ U)) T_tri := Finset.disjoint_left.mpr fun y hy hT => by
      have h0 : dy y = 0 := (Finset.mem_filter.mp hT).2.1
      rcases Finset.mem_union.mp hy with h1 | h2
      · exact hnotU0 a₁ ha1_LU hx0_a1 y h1 h0
      · exact hnotU0 a₂ ha2_LU hx0_a2 y h2 h0
    have hsub_rem : ((a₁ ∩ U) ∪ (a₂ ∩ U)) ∪ T_tri ⊆ U \ T_full := by
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · intro y hy; refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).2, fun hT =>
          hnotU0 a₁ ha1_LU hx0_a1 y hy (Finset.mem_filter.mp hT).2.1⟩
      · intro y hy; refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).2, fun hT =>
          hnotU0 a₂ ha2_LU hx0_a2 y hy (Finset.mem_filter.mp hT).2.1⟩
      · intro y hy; exact Finset.mem_sdiff.mpr ⟨hTt_sub hy, fun hT => Finset.disjoint_left.mp hTfTt_disj hT hy⟩
    have hle := Finset.card_le_card hsub_rem
    rw [Finset.card_union_of_disjoint hdisj_T, Finset.card_union_of_disjoint hd_a12,
        Finset.card_sdiff_of_subset hTf_sub] at hle
    have h1 := (Finset.mem_filter.mp ha1_LU).2
    have h2 := (Finset.mem_filter.mp ha2_LU).2
    change 4 + T_tri.card ≤ u - t; omega
  have hr4 : 4 ≤ r := by omega
  have ht2 : 2 ≤ t := hTf2
  have hlarge' : (3 * r) / 2 ≤ t - 1 := hlarge
  have ht_le_u : t ≤ u := Finset.card_le_card hTf_sub
  have hu6 : 6 ≤ u := by omega
  have hTtri2 : T_tri.card ≤ 2 := hTtri_le2
  -- Case 0: T_full.card < B₀.card ⇒ |U₀| ≤ 2 * |B₀| + |B₁|, closed by hU0_le!
  by_cases hB0_big : t < B₀.card
  · apply hU0_le
    have hU0_le_u : U₀.card ≤ u := Finset.card_le_card (Finset.filter_subset _ _)
    change U₀.card ≤ 2 * B₀.card + B₁.card
    omega
  · -- Now B₀.card ≤ t! Obtain base (n - 3)-coloring of LU' from Section 3!
    obtain ⟨cU0, hcU0_prop, hcU0_B2⟩ := color_LU_of_large_Tfull L b hb hlin hcov h2b hdb
      I₀ hI₀_sub hI₀_disj_b hI₀_pw T_full hTf_sub ht2 hr4 hlarge'
      (fun p hp => hTf_pair p (hTf_sub hp) (Finset.mem_filter.mp hp).2.1
        (Finset.mem_filter.mp hp).2.2.1 (Finset.mem_filter.mp hp).2.2.2)
      hchang_sharp
    let bonus : Fin n → ℕ := fun y => (u - 1) - (LU'.filter (fun a => y ∈ a)).card
    have hbonus : ∀ y ∈ U, (LU'.filter (fun a => y ∈ a)).card + bonus y ≤ u - 1 := fun y hyU => by
      have hle : (LU'.filter (fun a => y ∈ a)).card ≤ (LU.filter (fun a => y ∈ a)).card :=
        Finset.card_le_card fun a ha =>
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
      have hdeg := deg_LU_at_y_le L b hlin hyU
      change (LU.filter (fun a => y ∈ a)).card ≤ u - 1 at hdeg
      dsimp only [bonus]; omega
    have hdy_bonus_ge1_U0 : ∀ y ∈ U, dy y ≤ 1 → 1 ≤ bonus y := fun y hyU hdy1 => by
      have hdeg' := hUle1_deg y hyU hdy1
      change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at hdeg'
      dsimp only [bonus]; omega
    have hdy_bonus_ge2_outside : ∀ y ∈ U, y ∉ T_full → y ∉ T_tri → 2 ≤ dy y + bonus y := fun y hyU hnf hnt => by
      by_cases hdy2 : 2 ≤ dy y
      · omega
      · by_cases hdy1 : dy y = 1
        · have := hdy_bonus_ge1_U0 y hyU (by omega); omega
        · have hdy0 : dy y = 0 := by omega
          have hdeg' := hUle1_deg y hyU (by change dy y ≤ 1; omega)
          change (LU'.filter (fun a => y ∈ a)).card ≤ u - 2 at hdeg'
          have hne_um2 : (LU'.filter (fun a => y ∈ a)).card ≠ u - 2 := fun heq => by
            by_cases hcovI : ∃ e ∈ I₀, y ∈ e
            · exact hnf (Finset.mem_filter.mpr ⟨hyU, hdy0, heq, hcovI⟩)
            · exact hnt (Finset.mem_filter.mpr ⟨hyU, hdy0, heq, hcovI⟩)
          dsimp only [bonus]; omega
    -- Lift cU0 into Fin (n - 1), leaving cS1 = n - 3 and cS2 = n - 2 completely unused!
    let liftC : Fin (n - 3) → Fin (n - 1) := fun c => ⟨c.val, by omega⟩
    let cU_init : ↑LU' → Fin (n - 1) := fun A => liftC (cU0 A)
    have hcU_init_prop : ∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU_init A ≠ cU_init B :=
      fun A B hne hmeet heq => hcU0_prop A B hne hmeet (Fin.ext (by have := congrArg Fin.val heq; exact this))
    -- Branch 1: T_tri.card ≤ B₀.card (zero slack colors, D = u - 2 engine!)
    by_cases htri_le_B0 : T_tri.card ≤ B₀.card
    · have hB0_equiv : Nonempty (Fin B₀.card ≃ B₀) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
      have hTf_equiv : Nonempty (Fin t ≃ T_full) := ⟨(Fintype.equivFinOfCardEq (by simp [t])).symm⟩
      have hTt_equiv : Nonempty (Fin T_tri.card ≃ T_tri) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
      let fB0 : Fin B₀.card ≃ B₀ := Classical.choice hB0_equiv
      let fTf : Fin t ≃ T_full := Classical.choice hTf_equiv
      let fTt : Fin T_tri.card ≃ T_tri := Classical.choice hTt_equiv
      let M_top1 : Finset (Fin n × Fin n) :=
        (Finset.univ : Finset (Fin B₀.card)).image (fun i => ((fB0 i).1, (fTf ⟨i.val, by omega⟩).1))
      let E01_B0 : Finset (Fin n × Fin n) :=
        (Finset.univ : Finset (Fin B₀.card)).image (fun i =>
          if h : i.val < T_tri.card then ((fB0 i).1, (fTt ⟨i.val, h⟩).1)
          else ((fB0 i).1, (fTf ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩).1))
      refine hTov_B0_peel cU_init hcU_init_prop bonus hbonus T_full ?_ ?_ E01_B0 M_top1
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro y hyT
        have := hdy_bonus_ge1_U0 y (hTf_sub hyT) (by have := (Finset.mem_filter.mp hyT).2.1; omega)
        change 1 ≤ dy y + bonus y; omega
      · intro e he hdx2 hyT
        have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
        obtain ⟨A, B, hxA, hyB, _, hceq⟩ := (hcU0_B2 e.1 hxb hdx2).1 e.2 hyT
        refine Finset.card_pos.mpr ⟨cU_init A, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxA⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hyB⟩,
            by dsimp only [cU_init]; rw [hceq]⟩
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        have hxB0 := Finset.mem_filter.mp (fB0 i).2
        split_ifs with h
        · exact mem_G_of_dx_zero L b hb hlin hcov hxB0.1 (hTt_sub (fTt ⟨i.val, h⟩).2) hxB0.2
        · exact mem_G_of_dx_zero L b hb hlin hcov hxB0.1 (hTf_sub (fTf _).2) hxB0.2
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        have hxB0 := Finset.mem_filter.mp (fB0 i).2
        exact mem_G_of_dx_zero L b hb hlin hcov hxB0.1 (hTf_sub (fTf _).2) hxB0.2
      · rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        have hfst : (fB0 i).1 = (fB0 j).1 := by
          have := hi.trans hj.symm
          split_ifs at this <;> exact congrArg Prod.fst this
        have hij : i = j := fB0.injective (Subtype.ext hfst)
        subst hij
        have hsnd : (if h : i.val < T_tri.card then (fTt ⟨i.val, h⟩).1
            else (fTf ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩).1) = (fTf ⟨i.val, by omega⟩).1 := by
          have := hi.trans hj.symm
          split_ifs at this ⊢ <;> exact congrArg Prod.snd this
        split_ifs at hsnd with h
        · exact Finset.disjoint_left.mp hTfTt_disj (fTf ⟨i.val, by omega⟩).2 (hsnd ▸ (fTt ⟨i.val, h⟩).2)
        · have heq_idx := congrArg Fin.val (fTf.injective (Subtype.ext hsnd))
          dsimp at heq_idx
          have hi_lt : i.val < t := by have := i.isLt; omega
          by_cases hlast : i.val + 1 < t
          · rw [Nat.mod_eq_of_lt hlast] at heq_idx; omega
          · have : i.val + 1 = t := by omega
            rw [this, Nat.mod_self] at heq_idx; omega
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        split_ifs <;> exact (Finset.mem_filter.mp (fB0 i).2).2
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp (fB0 i).2).2
      · intro x
        by_cases hx : x ∈ B₀
        · let i0 := fB0.symm ⟨x, hx⟩
          have hsub : E01_B0.filter (fun e => e.1 = x) ⊆
              {if h : i0.val < T_tri.card then ((fB0 i0).1, (fTt ⟨i0.val, h⟩).1)
               else ((fB0 i0).1, (fTf ⟨(i0.val + 1) % t, Nat.mod_lt _ (by omega)⟩).1)} := by
            intro e he
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
            have hfst : (fB0 i).1 = x := by
              have h2 := (Finset.mem_filter.mp he).2
              rw [← hi] at h2; split_ifs at h2 <;> exact h2
            have hii0 : i = i0 := (fB0.symm_apply_eq.mpr (Subtype.ext hfst.symm)).symm
            rw [Finset.mem_singleton, ← hi, hii0]
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hemp : E01_B0.filter (fun e => e.1 = x) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
            have hfst : (fB0 i).1 = x := by
              have h2 := (Finset.mem_filter.mp he).2
              rw [← hi] at h2; split_ifs at h2 <;> exact h2
            exact hx (hfst ▸ (fB0 i).2)
          rw [hemp, Finset.card_empty]; omega
      · intro x
        by_cases hx : x ∈ B₀
        · let i0 := fB0.symm ⟨x, hx⟩
          have hsub : M_top1.filter (fun e => e.1 = x) ⊆ {((fB0 i0).1, (fTf ⟨i0.val, by omega⟩).1)} := by
            intro e he
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
            have hfst : (fB0 i).1 = x := by rw [← hi] at he; exact (Finset.mem_filter.mp he).2
            have hii0 : i = i0 := (fB0.symm_apply_eq.mpr (Subtype.ext hfst.symm)).symm
            rw [Finset.mem_singleton, ← hi, hii0]
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hemp : M_top1.filter (fun e => e.1 = x) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
            have hfst : (fB0 i).1 = x := by rw [← hi] at he; exact (Finset.mem_filter.mp he).2
            exact hx (hfst ▸ (fB0 i).2)
          rw [hemp, Finset.card_empty]; omega
      · intro x hxb hdx0
        have hxB0 : x ∈ B₀ := Finset.mem_filter.mpr ⟨hxb, hdx0⟩
        let i0 := fB0.symm ⟨x, hxB0⟩
        have hfB0i0 : (fB0 i0).1 = x := congrArg Subtype.val (fB0.apply_symm_apply ⟨x, hxB0⟩)
        constructor
        · have heq_s : E01_B0.filter (fun e => e.1 = x) =
              {if h : i0.val < T_tri.card then ((fB0 i0).1, (fTt ⟨i0.val, h⟩).1)
               else ((fB0 i0).1, (fTf ⟨(i0.val + 1) % t, Nat.mod_lt _ (by omega)⟩).1)} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨he, h1⟩
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
              have hfst : (fB0 i).1 = x := by rw [← hi] at h1; split_ifs at h1 <;> exact h1
              have hii0 : i = i0 := (fB0.symm_apply_eq.mpr (Subtype.ext hfst.symm)).symm
              rw [← hi, hii0]
            · rintro rfl
              refine ⟨Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩, ?_⟩
              split_ifs <;> exact hfB0i0
          rw [heq_s, Finset.card_singleton]
        · have heq_s : M_top1.filter (fun e => e.1 = x) = {((fB0 i0).1, (fTf ⟨i0.val, by omega⟩).1)} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨he, h1⟩
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
              have hfst : (fB0 i).1 = x := by rw [← hi] at h1; exact h1
              have hii0 : i = i0 := (fB0.symm_apply_eq.mpr (Subtype.ext hfst.symm)).symm
              rw [← hi, hii0]
            · rintro rfl
              exact ⟨Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩, hfB0i0⟩
          rw [heq_s, Finset.card_singleton]
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact (fTf ⟨i.val, by omega⟩).2
      · intro y hyU hynT
        change 2 ≤ (E01_B0.filter (fun e => e.2 = y)).card + dy y + bonus y
        by_cases hyTt : y ∈ T_tri
        · let j0 := fTt.symm ⟨y, hyTt⟩
          have hj0_lt : j0.val < B₀.card := by have := j0.isLt; omega
          let i0 : Fin B₀.card := ⟨j0.val, hj0_lt⟩
          have hmem : ((fB0 i0).1, y) ∈ E01_B0.filter (fun e => e.2 = y) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, ?_⟩, rfl⟩
            rw [dif_pos j0.isLt]
            have : (⟨i0.val, j0.isLt⟩ : Fin T_tri.card) = j0 := Fin.ext rfl
            rw [this, show (fTt j0).1 = y from congrArg Subtype.val (fTt.apply_symm_apply ⟨y, hyTt⟩)]
          have hpos : 1 ≤ (E01_B0.filter (fun e => e.2 = y)).card := Finset.card_pos.mpr ⟨_, hmem⟩
          have hb1 := hdy_bonus_ge1_U0 y hyU (by have := (Finset.mem_filter.mp hyTt).2.1; omega)
          omega
        · have := hdy_bonus_ge2_outside y hyU hynT hyTt; omega
      · intro p hpT
        have hdy0 : dy p = 0 := (Finset.mem_filter.mp hpT).2.1
        have hdegG : (G.filter (fun e => e.2 = p)).card = b.card := by
          have := deg_G_add_deg_LUb_eq_aux L b hb hlin hcov (hTf_sub hpT)
          change (G.filter (fun e => e.2 = p)).card + dy p = b.card at this
          omega
        have hE1 : (E01_B0.filter (fun e => e.2 = p)).card ≤ 1 := by
          let k0 := fTf.symm ⟨p, hpT⟩
          have hsub : E01_B0.filter (fun e => e.2 = p) ⊆
              ((Finset.univ : Finset (Fin B₀.card)).filter (fun i => (i.val + 1) % t = k0.val)).image
                (fun i => ((fB0 i).1, p)) := by
            intro e he
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
            have h2 := (Finset.mem_filter.mp he).2
            rw [← hi] at h2
            split_ifs at hi h2 with h
            · exact (Finset.disjoint_left.mp hTfTt_disj hpT (h2 ▸ (fTt ⟨i.val, h⟩).2)).elim
            · have hk : (⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = k0 :=
                fTf.symm_apply_eq.mpr (Subtype.ext h2.symm) |>.symm
              refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hk⟩, ?_⟩
              dsimp at h2; rw [← hi, h2]
          have hcard_f : ((Finset.univ : Finset (Fin B₀.card)).filter (fun i => (i.val + 1) % t = k0.val)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ => ?_
            have hm1 : (i₁.val + 1) % t = k0.val := (Finset.mem_filter.mp h₁).2
            have hm2 : (i₂.val + 1) % t = k0.val := (Finset.mem_filter.mp h₂).2
            have h1lt : i₁.val < t := by have := i₁.isLt; omega
            have h2lt : i₂.val < t := by have := i₂.isLt; omega
            exact Fin.ext (eq_of_add_mod_eq h1lt h2lt (by rw [Nat.add_comm 1 i₁.val, Nat.add_comm 1 i₂.val]; exact hm1.trans hm2.symm))
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_f)
        have hM1 : (M_top1.filter (fun e => e.2 = p)).card ≤ 1 := by
          let k0 := fTf.symm ⟨p, hpT⟩
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          obtain ⟨i₁, _, hi1⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
          obtain ⟨i₂, _, hi2⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
          have hs1 : (fTf ⟨i₁.val, by omega⟩).1 = p := by rw [← hi1] at h₁; exact (Finset.mem_filter.mp h₁).2
          have hs2 : (fTf ⟨i₂.val, by omega⟩).1 = p := by rw [← hi2] at h₂; exact (Finset.mem_filter.mp h₂).2
          have hi12 : i₁ = i₂ := Fin.ext (by
            have := congrArg Fin.val (fTf.injective (Subtype.ext (hs1.trans hs2.symm))); exact this)
          rw [← hi1, ← hi2, hi12]
        have hsub_sdiff : (G.filter (fun e => e.2 = p)) \ (E01_B0.filter (fun e => e.2 = p) ∪ M_top1.filter (fun e => e.2 = p)) ⊆
            (G \ (E01_B0 ∪ M_top1)).filter (fun e => e.2 = p) := by
          intro e he
          have he1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
          have hnot := (Finset.mem_sdiff.mp he).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he1.1, fun hU => ?_⟩, he1.2⟩
          rcases Finset.mem_union.mp hU with hE | hM
          · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hE, he1.2⟩))
          · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hM, he1.2⟩))
        have hle1 := Finset.card_le_card hsub_sdiff
        have hle2 := Finset.le_card_sdiff (E01_B0.filter (fun e => e.2 = p) ∪ M_top1.filter (fun e => e.2 = p)) (G.filter (fun e => e.2 = p))
        have hle3 := Finset.card_union_le (E01_B0.filter (fun e => e.2 = p)) (M_top1.filter (fun e => e.2 = p))
        change u - 2 ≤ ((G \ (E01_B0 ∪ M_top1)).filter (fun e => e.2 = p)).card
        omega
    · -- Branch 2: B₀.card < T_tri.card (so B₀.card ≤ 1, 1 ≤ T_tri.card ≤ 2; D = u - 3 + ≤ 2 slack colors!)
      have hB0_le1 : B₀.card ≤ 1 := by omega
      have hTt_pos : 1 ≤ T_tri.card := by omega
      have hr5 : 5 ≤ r := by omega
      have ht7 : 7 ≤ t := by omega
      -- Step 2.1: Prove 3 ≤ |U_{≥3}| by double-counting LU_b against U \ (T_full ∪ T_tri ∪ U_{≥3})
      let U3 : Finset (Fin n) := U.filter (fun y => 3 ≤ dy y)
      have hU3_ge3 : 3 ≤ U3.card := by
        by_contra hU3_le2
        let LU_b : Finset (Finset (Fin n)) := LU.filter (fun a => (a ∩ b).Nonempty)
        have hLUb_ge : b.card - B₀.card ≤ LU_b.card := by
          have hpw : (b : Set (Fin n)).PairwiseDisjoint (fun x => LU.filter (fun a => x ∈ a)) := by
            intro x₁ hx1 x₂ hx2 hne
            exact Finset.disjoint_left.mpr fun a ha1 ha2 => by
              have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1).2
              have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1).1
              have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha1).2, hx1⟩
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha2).2, hx2⟩
              have h2 := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
              have := hlin a haL b hb hab; omega
          have hbi_eq : b.biUnion (fun x => LU.filter (fun a => x ∈ a)) = LU_b := by
            ext a; simp only [LU_b, Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · rintro ⟨x, hxb, haLU, hxa⟩; exact ⟨haLU, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩⟩
            · rintro ⟨haLU, ⟨x, hx⟩⟩; exact ⟨x, (Finset.mem_inter.mp hx).2, haLU, (Finset.mem_inter.mp hx).1⟩
          have hcard_eq : LU_b.card = ∑ x ∈ b, dx x := by
            rw [← hbi_eq, Finset.card_biUnion hpw]
          have hsub_b : b \ B₀ ⊆ b := Finset.sdiff_subset
          have hsum_ge : (b \ B₀).card ≤ ∑ x ∈ b, dx x := by
            calc (b \ B₀).card = ∑ _x ∈ b \ B₀, 1 := by simp
              _ ≤ ∑ x ∈ b \ B₀, dx x := Finset.sum_le_sum fun x hx => by
                  have hxb : x ∈ b := (Finset.mem_sdiff.mp hx).1
                  have hnot0 : dx x ≠ 0 := fun h0 => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxb, h0⟩)
                  omega
              _ ≤ ∑ x ∈ b, dx x := Finset.sum_le_sum_of_subset hsub_b
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hsum_ge
          change b.card - B₀.card ≤ ∑ x ∈ b, dx x at hsum_ge
          omega
        let LUb_in := LU_b.filter (fun a => a ∩ U ⊆ U3)
        have hLUb_in_le1 : LUb_in.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a₁ h₁ a₂ h₂ => ?_
          by_contra hne
          have ha1LU : a₁ ∈ LU := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
          have ha2LU : a₂ ∈ LU := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
          have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha1LU).1).2
          have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha2LU).1).2
          have hsub1 : a₁ ∩ U ⊆ U3 := (Finset.mem_filter.mp h₁).2
          have hsub2 : a₂ ∩ U ⊆ U3 := (Finset.mem_filter.mp h₂).2
          have hc1 : 2 ≤ (a₁ ∩ U).card := (Finset.mem_filter.mp ha1LU).2
          have hc2 : 2 ≤ (a₂ ∩ U).card := (Finset.mem_filter.mp ha2LU).2
          have heq1 : a₁ ∩ U = U3 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
          have heq2 : a₂ ∩ U = U3 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
          have hsub12 : U3 ⊆ a₁ ∩ a₂ := fun z hz =>
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (heq1.symm ▸ hz)).1, (Finset.mem_inter.mp (heq2.symm ▸ hz)).1⟩
          have hU3_ge2 : 2 ≤ U3.card := by rw [← heq1]; exact hc1
          have hle12 := Finset.card_le_card hsub12
          have := hlin a₁ ha1L a₂ ha2L hne; omega
        let W : Finset (Fin n) := (U \ (T_full ∪ T_tri)) \ U3
        have hW_card : W.card ≤ r - 1 := by
          have hsubW : W ⊆ U \ (T_full ∪ T_tri) := Finset.sdiff_subset
          have hcard_u : (U \ (T_full ∪ T_tri)).card = u - (T_full ∪ T_tri).card :=
            Finset.card_sdiff_of_subset (Finset.union_subset hTf_sub hTt_sub)
          rw [Finset.card_union_of_disjoint hTfTt_disj] at hcard_u
          have := Finset.card_le_card hsubW
          change W.card ≤ u - t - 1; omega
        have hsum_le : (LU_b \ LUb_in).card ≤ ∑ y ∈ W, dy y := by
          let P := (LU_b ×ˢ W).filter (fun p => p.2 ∈ p.1)
          have h1 : (LU_b \ LUb_in).card ≤ P.card := by
            have hle_sum : (LU_b \ LUb_in).card ≤ ∑ a ∈ LU_b, (W.filter (fun y => y ∈ a)).card := by
              calc (LU_b \ LUb_in).card = ∑ _a ∈ LU_b \ LUb_in, 1 := by simp
                _ ≤ ∑ a ∈ LU_b \ LUb_in, (W.filter (fun y => y ∈ a)).card := Finset.sum_le_sum fun a ha => by
                    have haLb : a ∈ LU_b := (Finset.mem_sdiff.mp ha).1
                    have haLU : a ∈ LU := (Finset.mem_filter.mp haLb).1
                    have hab_ne : (a ∩ b).Nonempty := (Finset.mem_filter.mp haLb).2
                    have hnotSub : ¬ (a ∩ U ⊆ U3) := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨haLb, h⟩)
                    rw [Finset.not_subset] at hnotSub
                    obtain ⟨y, hy_aU, hy_not3⟩ := hnotSub
                    have hya : y ∈ a := (Finset.mem_inter.mp hy_aU).1
                    have hyU : y ∈ U := (Finset.mem_inter.mp hy_aU).2
                    have hdy_pos : 0 < dy y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haLU, hya, hab_ne⟩⟩
                    have hynTf : y ∉ T_full := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
                    have hynTt : y ∉ T_tri := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
                    have hyW : y ∈ W := Finset.mem_sdiff.mpr
                      ⟨Finset.mem_sdiff.mpr ⟨hyU, fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩, hy_not3⟩
                    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyW, hya⟩⟩
                _ ≤ ∑ a ∈ LU_b, (W.filter (fun y => y ∈ a)).card := Finset.sum_le_sum_of_subset Finset.sdiff_subset
            have hP_eq1 : P.card = ∑ a ∈ LU_b, (W.filter (fun y => y ∈ a)).card := by
              rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
                (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [← Finset.card_eq_sum_ones]
              apply Finset.card_bij (fun p _ => p.2)
              · intro p hp
                have hp1 := Finset.mem_filter.mp hp
                have hp2 := Finset.mem_filter.mp hp1.1
                exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp2.1).2, hp1.2 ▸ hp2.2⟩
              · intro p₁ h₁ p₂ h₂ heq
                exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
              · intro y hy
                have hy' := Finset.mem_filter.mp hy
                exact ⟨(a, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hy'.1⟩, hy'.2⟩, rfl⟩, rfl⟩
            omega
          have hP_eq2 : P.card = ∑ y ∈ W, dy y := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
              (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [← Finset.card_eq_sum_ones]
            apply Finset.card_bij (fun p _ => p.1)
            · intro p hp
              have hp1 := Finset.mem_filter.mp hp
              have hp2 := Finset.mem_filter.mp hp1.1
              have hpLb := Finset.mem_filter.mp (Finset.mem_product.mp hp2.1).1
              exact Finset.mem_filter.mpr ⟨hpLb.1, hp1.2 ▸ hp2.2, hpLb.2⟩
            · intro p₁ h₁ p₂ h₂ heq
              exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
            · intro a ha
              have ha' := Finset.mem_filter.mp ha
              exact ⟨(a, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha'.1, ha'.2.2⟩, hy⟩, ha'.2.1⟩, rfl⟩, rfl⟩
          omega
        have hsum_ub : ∑ y ∈ W, dy y ≤ 2 * W.card := by
          calc ∑ y ∈ W, dy y ≤ ∑ _y ∈ W, 2 := Finset.sum_le_sum fun y hy => by
                have hyU : y ∈ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
                have hnot3 : ¬ (3 ≤ dy y) := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyU, h⟩)
                omega
            _ = 2 * W.card := by simp [mul_comm]
        have hsd := Finset.card_sdiff_of_subset (Finset.filter_subset _ _ : LUb_in ⊆ LU_b)
        change (LU_b \ LUb_in).card = LU_b.card - LUb_in.card at hsd
        omega
      -- Step 2.2: Define U_two and greedily inject U_two into b \ B₀ in G!
      let U_two : Finset (Fin n) := (U \ (T_full ∪ T_tri)).filter (fun y => dy y + bonus y = 2)
      have hU3_sub : U3 ⊆ U \ (T_full ∪ T_tri) := fun y hy => by
        have hy' := Finset.mem_filter.mp hy
        refine Finset.mem_sdiff.mpr ⟨hy'.1, fun hU => ?_⟩
        rcases Finset.mem_union.mp hU with h1 | h2
        · have := (Finset.mem_filter.mp h1).2.1; omega
        · have := (Finset.mem_filter.mp h2).2.1; omega
      have hUtwo_disj_U3 : Disjoint U_two U3 := Finset.disjoint_left.mpr fun y h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hUtwo_card_le : U_two.card + U3.card ≤ r - T_tri.card := by
        have hsub : U_two ∪ U3 ⊆ U \ (T_full ∪ T_tri) :=
          Finset.union_subset (Finset.filter_subset _ _) hU3_sub
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hUtwo_disj_U3,
            Finset.card_sdiff_of_subset (Finset.union_subset hTf_sub hTt_sub),
            Finset.card_union_of_disjoint hTfTt_disj] at hle
        change U_two.card + U3.card ≤ u - t - T_tri.card; omega
      have hUtwo_le_r4 : U_two.card ≤ r - 4 := by omega
      have hgreedy_two : ∀ S ⊆ U_two,
          ∃ f : Fin n → Fin n, (∀ y ∈ S, f y ∈ b \ B₀ ∧ (f y, y) ∈ G) ∧ Set.InjOn f S := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨fun y => y, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
        | @insert y₀ S₀ hy0S ih =>
          intro hsub
          have hy0 : y₀ ∈ U_two := hsub (Finset.mem_insert_self _ _)
          have hS0 : S₀ ⊆ U_two := (Finset.subset_insert _ _).trans hsub
          obtain ⟨f₀, hf0_mem, hf0_inj⟩ := ih hS0
          have hy0U : y₀ ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy0).1).1
          have hy0_dy2 : dy y₀ ≤ 2 := by have := (Finset.mem_filter.mp hy0).2; omega
          let cand := (b \ B₀).filter (fun x => (x, y₀) ∈ G)
          have hcand_ge : b.card - 2 - B₀.card ≤ cand.card := by
            have hdegG := deg_G_add_deg_LUb_eq_aux L b hb hlin hcov hy0U
            change (G.filter (fun e => e.2 = y₀)).card + dy y₀ = b.card at hdegG
            let allN := (G.filter (fun e => e.2 = y₀)).image Prod.fst
            have hallN_card : allN.card = (G.filter (fun e => e.2 = y₀)).card := by
              apply Finset.card_image_of_injOn
              intro p₁ h₁ p₂ h₂ heq
              exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
            have hsub_c : allN \ B₀ ⊆ cand := by
              intro x hx
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
              have hp' := Finset.mem_filter.mp hp
              have hxb : p.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hp'.1).1).1
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxb, (Finset.mem_sdiff.mp hx).2⟩, hp'.2 ▸ hp'.1⟩
            have hle1 := Finset.card_le_card hsub_c
            have hle2 := Finset.le_card_sdiff B₀ allN
            omega
          have hS0_lt : S₀.card < U_two.card := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hS0, fun heq => hy0S (heq ▸ hy0)⟩); exact this
          have hused_lt : (S₀.image f₀).card < cand.card := by
            have := Finset.card_image_le (f := f₀) (s := S₀); omega
          have hpos_avail : 0 < (cand \ S₀.image f₀).card := by
            have := Finset.le_card_sdiff (S₀.image f₀) cand; omega
          obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos_avail
          have hx0_cand : x₀ ∈ cand := (Finset.mem_sdiff.mp hx₀).1
          have hx0_notused : x₀ ∉ S₀.image f₀ := (Finset.mem_sdiff.mp hx₀).2
          let f₁ : Fin n → Fin n := fun y => if y = y₀ then x₀ else f₀ y
          refine ⟨f₁, fun y hy => ?_, fun y₁ h₁ y₂ h₂ heq => ?_⟩
          · rcases Finset.mem_insert.mp hy with rfl | hyS
            · dsimp only [f₁]; rw [if_pos rfl]; exact Finset.mem_filter.mp hx0_cand
            · have hne : y ≠ y₀ := fun h => hy0S (h ▸ hyS)
              dsimp only [f₁]; rw [if_neg hne]; exact hf0_mem y hyS
          · rcases Finset.mem_insert.mp h₁ with hy1 | h1S <;> rcases Finset.mem_insert.mp h₂ with hy2 | h2S
            · exact hy1.trans hy2.symm
            · have hne2 : y₂ ≠ y₀ := fun h => hy0S (h ▸ h2S)
              dsimp only [f₁] at heq; rw [if_pos hy1, if_neg hne2] at heq
              exact (hx0_notused (Finset.mem_image.mpr ⟨y₂, h2S, heq.symm⟩)).elim
            · have hne1 : y₁ ≠ y₀ := fun h => hy0S (h ▸ h1S)
              dsimp only [f₁] at heq; rw [if_neg hne1, if_pos hy2] at heq
              exact (hx0_notused (Finset.mem_image.mpr ⟨y₁, h1S, heq⟩)).elim
            · have hne1 : y₁ ≠ y₀ := fun h => hy0S (h ▸ h1S)
              have hne2 : y₂ ≠ y₀ := fun h => hy0S (h ▸ h2S)
              dsimp only [f₁] at heq; rw [if_neg hne1, if_neg hne2] at heq
              exact hf0_inj h1S h2S heq
      obtain ⟨f_two, hf_two_mem, hf_two_inj⟩ := hgreedy_two U_two (Finset.Subset.refl _)
      let b_two : Finset (Fin n) := U_two.image f_two
      have hb_two_sub : b_two ⊆ b \ B₀ := Finset.image_subset_iff.mpr fun y hy => (hf_two_mem y hy).1
      have hb_two_card : b_two.card = U_two.card := Finset.card_image_of_injOn hf_two_inj
      let b_free : Finset (Fin n) := (b \ B₀) \ b_two
      have hb_free_card : b_free.card = b.card - B₀.card - U_two.card := by
        rw [Finset.card_sdiff_of_subset hb_two_sub, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hb_two_card]
      have hb_free_ge : t + 4 ≤ b_free.card := by omega
      -- Enumerate b_free, T_full, T_tri
      have hbF_equiv : Nonempty (Fin b_free.card ≃ b_free) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
      have hTf_equiv : Nonempty (Fin t ≃ T_full) := ⟨(Fintype.equivFinOfCardEq (by simp [t])).symm⟩
      have hTt_equiv : Nonempty (Fin T_tri.card ≃ T_tri) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
      let fbF : Fin b_free.card ≃ b_free := Classical.choice hbF_equiv
      let fTf : Fin t ≃ T_full := Classical.choice hTf_equiv
      let fTt : Fin T_tri.card ≃ T_tri := Classical.choice hTt_equiv
      let v₀ : Fin n := (fTt ⟨0, by omega⟩).1
      have hv0_Tt : v₀ ∈ T_tri := (fTt ⟨0, by omega⟩).2
      have hv0_U : v₀ ∈ U := hTt_sub hv0_Tt
      have hv0_dy0 : dy v₀ = 0 := (Finset.mem_filter.mp hv0_Tt).2.1
      -- Helper: for any v ∈ T_tri and q ∈ T_full, {v, q} ∈ LU' and Disjoint {v, q} b
      have hvq_block : ∀ v ∈ T_tri, ∀ q ∈ T_full,
          ({v, q} : Finset (Fin n)) ∈ LU' ∧ Disjoint ({v, q} : Finset (Fin n)) b := by
        intro v hvT q hqT
        have hne : v ≠ q := fun h => Finset.disjoint_left.mp hTfTt_disj hqT (h ▸ hvT)
        obtain ⟨a, haL, hva, hqa⟩ := hcov v q hne
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hqa) (hTf_sub hqT)
        have haU2 : 2 ≤ (a ∩ U).card := by
          have hsub : ({v, q} : Finset (Fin n)) ⊆ a ∩ U := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hva, hTt_sub hvT⟩
            · exact Finset.mem_inter.mpr ⟨hqa, hTf_sub hqT⟩
          exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        have haLU : a ∈ LU := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, haU2⟩
        obtain ⟨ha2, haDisj⟩ := hTf_pair q (hTf_sub hqT) (Finset.mem_filter.mp hqT).2.1
          (Finset.mem_filter.mp hqT).2.2.1 (Finset.mem_filter.mp hqT).2.2.2 a haLU hqa
        have ha_eq : a = {v, q} := by
          symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [ha2, Finset.card_pair hne])
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hnotI : ({v, q} : Finset (Fin n)) ∉ I₀ := fun hI =>
          (Finset.mem_filter.mp hvT).2.2.2 ⟨{v, q}, hI, Finset.mem_insert_self _ _⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨ha_eq ▸ haLU, hnotI⟩, ha_eq ▸ haDisj⟩
      -- Build the 2-step slack recoloring:
      --   x_s1 := (fbF ⟨t + 2, _⟩).1 for v₀ (only needed if B₀.card = 0 ∧ x_s1 ∈ B₂, using cS1 = n - 3)
      --   x_s2 := (fbF ⟨t, _⟩).1 for v₁ (only needed if T_tri.card = 2 ∧ x_s2 ∈ B₂, using cS2 = n - 2)
      let x_s1 : Fin n := (fbF ⟨t + 2, by omega⟩).1
      let x_s2 : Fin n := (fbF ⟨t, by omega⟩).1
      have hxs1_b : x_s1 ∈ b := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (fbF ⟨t + 2, by omega⟩).2).1).1
      have hxs2_b : x_s2 ∈ b := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (fbF ⟨t, by omega⟩).2).1).1
      have hxs12_ne : x_s1 ≠ x_s2 := fun h => by
        have := congrArg Fin.val (fbF.injective (Subtype.ext h)); dsimp at this; omega
      let cS1 : Fin (n - 1) := ⟨n - 3, by omega⟩
      let cS2 : Fin (n - 1) := ⟨n - 2, by omega⟩
      have hcS12_ne : cS1 ≠ cS2 := fun h => by have := congrArg Fin.val h; dsimp [cS1, cS2] at this; omega
      have hcS1_free0 : ∀ A : ↑LU', cU_init A ≠ cS1 := fun A h => by
        have hv := congrArg Fin.val h; dsimp [cU_init, liftC, cS1] at hv; have := (cU0 A).isLt; omega
      have hcS2_free0 : ∀ A : ↑LU', cU_init A ≠ cS2 := fun A h => by
        have hv := congrArg Fin.val h; dsimp [cU_init, liftC, cS2] at hv; have := (cU0 A).isLt; omega
      have hTf_disj_b : Disjoint T_full b := Finset.disjoint_left.mpr fun z hzT hzb =>
        Finset.disjoint_left.mp hbu_disj hzb (hTf_sub hzT)
      -- Helper: apply 0 or 1 slack recoloring at a single (x, v, cS)
      have hstep_recolor : ∀ (cU : ↑LU' → Fin (n - 1)),
          (∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) →
          ∀ (x : Fin n) (hxb : x ∈ b) (v : Fin n) (hvT : v ∈ T_tri) (cS : Fin (n - 1)),
          (∀ A : ↑LU', cU A ≠ cS) →
          (∀ B : ↑LU', B.1 ⊆ T_full → cU B = cU_init B) →
          (∀ A : ↑LU', x ∈ A.1 → cU A = cU_init A) →
          ∃ cU' : ↑LU' → Fin (n - 1),
            (∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU' A ≠ cU' B) ∧
            (∀ B : ↑LU', B.1 ⊆ T_full → cU' B = cU_init B) ∧
            (∀ x' ∈ b, x' ≠ x → ∀ A : ↑LU', x' ∈ A.1 → cU' A = cU A) ∧
            (∀ A : ↑LU', (∀ q ∈ T_full, A.1 ≠ ({v, q} : Finset (Fin n))) → x ∉ A.1 → cU' A = cU A) ∧
            (∀ cS' : Fin (n - 1), cS' ≠ cS → (∀ A : ↑LU', cU A ≠ cS') → ∀ A : ↑LU', cU' A ≠ cS') ∧
            (dx x = 2 →
              (1 ≤ (((LU'.attach.filter (fun A => x ∈ A.1)).image cU') ∩
                    ((LU'.attach.filter (fun A => v ∈ A.1)).image cU')).card) ∧
              (∀ p ∈ T_full,
                ∃ A B : ↑LU', x ∈ A.1 ∧ p ∈ B.1 ∧ (B.1 ⊆ T_full ∨ v ∈ B.1) ∧ cU' A = cU' B)) := by
        intro cU hcU x hxb v hvT cS hcS_free hcU_K hcU_x
        by_cases hdx2 : dx x = 2
        · obtain ⟨A_drop, A_keep, hx_drop, hx_keep, hne_dk, hdrop_b, q, hqT, hq_cov⟩ := (hcU0_B2 x hxb hdx2).2
          obtain ⟨hvq_mem, hvq_disj_b⟩ := hvq_block v hvT q hqT
          have hAdrop_b1 : (A_drop.1 ∩ b).card ≤ 1 := by
            have hLU : A_drop.1 ∈ LU := (Finset.mem_sdiff.mp A_drop.2).1
            exact hlin A_drop.1 (Finset.mem_erase.mp (Finset.mem_filter.mp hLU).1).2 b hb
              (Finset.mem_erase.mp (Finset.mem_filter.mp hLU).1).1
          have hv_notTf : v ∉ T_full := fun h => Finset.disjoint_left.mp hTfTt_disj h hvT
          have hv_notAdrop : v ∉ A_drop.1 := fun hvA => by
            have hLU : A_drop.1 ∈ LU := (Finset.mem_sdiff.mp A_drop.2).1
            have hpos : 0 < dy v := Finset.card_pos.mpr ⟨A_drop.1, Finset.mem_filter.mpr ⟨hLU, hvA, hdrop_b⟩⟩
            have h0 : dy v = 0 := (Finset.mem_filter.mp hvT).2.1
            omega
          have hq_notAdrop : q ∉ A_drop.1 := fun hqA => by
            have hLU : A_drop.1 ∈ LU := (Finset.mem_sdiff.mp A_drop.2).1
            have hpos : 0 < dy q := Finset.card_pos.mpr ⟨A_drop.1, Finset.mem_filter.mpr ⟨hLU, hqA, hdrop_b⟩⟩
            have h0 : dy q = 0 := (Finset.mem_filter.mp hqT).2.1
            omega
          obtain ⟨hcU'_prop, hcU'_other, hcU'_K, hcU'_bx, ⟨hdrop_cS, hevq_cS⟩, hcU'_free⟩ :=
            recolor_one_slack b T_full hTf_disj_b cU hcU cS hcS_free A_drop x hx_drop hxb hAdrop_b1
              v q hvq_mem hv_notTf hv_notAdrop hq_notAdrop hvq_disj_b
          let e_vq : ↑LU' := ⟨{v, q}, hvq_mem⟩
          let cU' : ↑LU' → Fin (n - 1) := fun A => if A = A_drop ∨ A = e_vq then cS else cU A
          refine ⟨cU', hcU'_prop, fun B hB => (hcU'_K B hB).trans (hcU_K B hB), hcU'_bx, ?_, hcU'_free, fun _ => ?_⟩
          · intro A hnot_vq hxnotA
            exact hcU'_other A (fun h => hxnotA (h ▸ hx_drop)) (fun h => hnot_vq q hqT (congrArg Subtype.val h))
          · constructor
            · refine Finset.card_pos.mpr ⟨cS, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
              · exact Finset.mem_image.mpr ⟨A_drop, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx_drop⟩, hdrop_cS⟩
              · exact Finset.mem_image.mpr ⟨e_vq, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.mem_insert_self _ _⟩, hevq_cS⟩
            · intro p hpT
              by_cases hpq : p = q
              · exact ⟨A_drop, e_vq, hx_drop, hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                  Or.inr (Finset.mem_insert_self _ _), hdrop_cS.trans hevq_cS.symm⟩
              · obtain ⟨B, hpB, hBsub, hBc⟩ := hq_cov p hpT hpq
                have hkeep_ne_vq : A_keep ≠ e_vq := fun h => by
                  have heq : A_keep.1 = ({v, q} : Finset (Fin n)) := congrArg Subtype.val h
                  exact Finset.disjoint_left.mp hvq_disj_b (heq ▸ hx_keep) hxb
                have hck : cU' A_keep = cU_init A_keep :=
                  (hcU'_other A_keep hne_dk.symm hkeep_ne_vq).trans (hcU_x A_keep hx_keep)
                have hcB : cU' B = cU_init B := (hcU'_K B hBsub).trans (hcU_K B hBsub)
                have hceq : cU' A_keep = cU' B := by
                  rw [hck, hcB]; dsimp only [cU_init]; rw [hBc]
                exact ⟨A_keep, B, hx_keep, hpB, Or.inl hBsub, hceq⟩
        · exact ⟨cU, hcU, hcU_K, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl,
            fun _ _ h => h, fun h => (hdx2 h).elim⟩
      -- Apply step 1 at (x_s1, v₀, cS1), and (if T_tri.card = 2) step 2 at (x_s2, v₁, cS2)!
      obtain ⟨cU1, hcU1_prop, hcU1_K, hcU1_bx, _, hcU1_free, hcU1_s1⟩ :=
        hstep_recolor cU_init hcU_init_prop x_s1 hxs1_b v₀ hv0_Tt cS1 hcS1_free0 (fun _ _ => rfl) (fun _ _ => rfl)
      have hcU1_s2_init : ∀ A : ↑LU', x_s2 ∈ A.1 → cU1 A = cU_init A := fun A hA => hcU1_bx x_s2 hxs2_b hxs12_ne.symm A hA
      have hcS2_free1 : ∀ A : ↑LU', cU1 A ≠ cS2 := hcU1_free cS2 hcS12_ne.symm hcS2_free0
      -- Build final coloring cU_fin (equals cU1 if T_tri.card = 1, else step-2 recoloring of cU1 at (x_s2, v₁, cS2))
      have hfinal_cU : ∃ cU_fin : ↑LU' → Fin (n - 1),
          (∀ A B : ↑LU', A ≠ B → (A.1 ∩ B.1).Nonempty → cU_fin A ≠ cU_fin B) ∧
          (∀ x ∈ b, dx x = 2 → ∀ p ∈ T_full,
            1 ≤ (((LU'.attach.filter (fun A => x ∈ A.1)).image cU_fin) ∩
                 ((LU'.attach.filter (fun A => p ∈ A.1)).image cU_fin)).card) ∧
          (dx x_s1 = 2 →
            1 ≤ (((LU'.attach.filter (fun A => x_s1 ∈ A.1)).image cU_fin) ∩
                 ((LU'.attach.filter (fun A => v₀ ∈ A.1)).image cU_fin)).card) ∧
          (∀ h2 : 2 ≤ T_tri.card, dx x_s2 = 2 →
            1 ≤ (((LU'.attach.filter (fun A => x_s2 ∈ A.1)).image cU_fin) ∩
                 ((LU'.attach.filter (fun A => (fTt ⟨1, by omega⟩).1 ∈ A.1)).image cU_fin)).card) := by
        by_cases hTt2 : 2 ≤ T_tri.card
        · let v₁ : Fin n := (fTt ⟨1, by omega⟩).1
          have hv1_Tt : v₁ ∈ T_tri := (fTt ⟨1, by omega⟩).2
          have hv01_ne : v₀ ≠ v₁ := fun h => by
            have := congrArg Fin.val (fTt.injective (Subtype.ext h)); dsimp at this; omega
          obtain ⟨cU2, hcU2_prop, hcU2_K, hcU2_bx, hcU2_notvq, _, hcU2_s2⟩ :=
            hstep_recolor cU1 hcU1_prop x_s2 hxs2_b v₁ hv1_Tt cS2 hcS2_free1 hcU1_K hcU1_s2_init
          refine ⟨cU2, hcU2_prop, ?_, ?_, fun _ hdx2 => (hcU2_s2 hdx2).1⟩
          · intro x hxb hdx2 p hpT
            by_cases hx2 : x = x_s2
            · subst hx2
              obtain ⟨A, B, hxA, hpB, _, hceq⟩ := (hcU2_s2 hdx2).2 p hpT
              exact Finset.card_pos.mpr ⟨cU2 A, Finset.mem_inter.mpr
                ⟨Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxA⟩, rfl⟩,
                 Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hpB⟩, hceq.symm⟩⟩⟩
            · by_cases hx1 : x = x_s1
              · subst hx1
                obtain ⟨A, B, hxA, hpB, hBkind, hceq⟩ := (hcU1_s1 hdx2).2 p hpT
                have hAeq : cU2 A = cU1 A := hcU2_bx x_s1 hxs1_b hx2 A hxA
                have hBeq : cU2 B = cU1 B := by
                  refine hcU2_notvq B ?_ ?_
                  · intro q hqT hBeq'
                    rcases hBkind with hBsub | hv0B
                    · exact Finset.disjoint_left.mp hTfTt_disj
                        (hBsub (by rw [hBeq']; exact Finset.mem_insert_self _ _)) hv1_Tt
                    · rw [hBeq', Finset.mem_insert, Finset.mem_singleton] at hv0B
                      rcases hv0B with h | h
                      · exact hv01_ne h
                      · exact Finset.disjoint_left.mp hTfTt_disj (h ▸ hqT) hv0_Tt
                  · intro hxs2B
                    have hB_LU : B.1 ∈ LU := (Finset.mem_sdiff.mp B.2).1
                    exact Finset.disjoint_left.mp (hTf_pair p (hTf_sub hpT) (Finset.mem_filter.mp hpT).2.1
                      (Finset.mem_filter.mp hpT).2.2.1 (Finset.mem_filter.mp hpT).2.2.2 B.1 hB_LU hpB).2 hxs2B hxs2_b
                refine Finset.card_pos.mpr ⟨cU1 A, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
                · exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxA⟩, hAeq⟩
                · exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hpB⟩, hBeq.trans hceq.symm⟩
              · obtain ⟨A, B, hxA, hpB, hBsub, hceq⟩ := (hcU0_B2 x hxb hdx2).1 p hpT
                have hAeq : cU2 A = cU_init A :=
                  (hcU2_bx x hxb hx2 A hxA).trans (hcU1_bx x hxb hx1 A hxA)
                have hBeq : cU2 B = cU_init B := hcU2_K B hBsub
                refine Finset.card_pos.mpr ⟨cU_init A, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
                · exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxA⟩, hAeq⟩
                · exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hpB⟩,
                    hBeq.trans (by dsimp only [cU_init]; rw [hceq])⟩
          · intro hdx2
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (hcU1_s1 hdx2).1
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).1
            obtain ⟨B, hB, hBc⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).2
            have hxA : x_s1 ∈ A.1 := (Finset.mem_filter.mp hA).2
            have hv0B : v₀ ∈ B.1 := (Finset.mem_filter.mp hB).2
            have hAeq : cU2 A = cU1 A := hcU2_bx x_s1 hxs1_b hxs12_ne A hxA
            have hBeq : cU2 B = cU1 B := by
              refine hcU2_notvq B ?_ ?_
              · intro q hqT hBeq'
                rw [hBeq', Finset.mem_insert, Finset.mem_singleton] at hv0B
                rcases hv0B with h | h
                · exact hv01_ne h
                · exact Finset.disjoint_left.mp hTfTt_disj (h ▸ hqT) hv0_Tt
              · intro hxs2B
                have hB_LU : B.1 ∈ LU := (Finset.mem_sdiff.mp B.2).1
                have hpos : 0 < dy v₀ := Finset.card_pos.mpr
                  ⟨B.1, Finset.mem_filter.mpr ⟨hB_LU, hv0B, ⟨x_s2, Finset.mem_inter.mpr ⟨hxs2B, hxs2_b⟩⟩⟩⟩
                omega
            refine Finset.card_pos.mpr ⟨cU1 A, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
            · exact Finset.mem_image.mpr ⟨A, hA, hAeq⟩
            · exact Finset.mem_image.mpr ⟨B, hB, hBeq.trans hBc⟩
        · refine ⟨cU1, hcU1_prop, ?_, fun hdx2 => (hcU1_s1 hdx2).1, fun h2 => (hTt2 h2).elim⟩
          intro x hxb hdx2 p hpT
          by_cases hx1 : x = x_s1
          · subst hx1
            obtain ⟨A, B, hxA, hpB, _, hceq⟩ := (hcU1_s1 hdx2).2 p hpT
            exact Finset.card_pos.mpr ⟨cU1 A, Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxA⟩, rfl⟩,
               Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hpB⟩, hceq.symm⟩⟩⟩
          · obtain ⟨A, B, hxA, hpB, hBsub, hceq⟩ := (hcU0_B2 x hxb hdx2).1 p hpT
            have hAeq : cU1 A = cU_init A := hcU1_bx x hxb hx1 A hxA
            have hBeq : cU1 B = cU_init B := hcU1_K B hBsub
            refine Finset.card_pos.mpr ⟨cU_init A, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
            · exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxA⟩, hAeq⟩
            · exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hpB⟩,
                hBeq.trans (by dsimp only [cU_init]; rw [hceq])⟩
      obtain ⟨cU_fin, hcU_fin_prop, hcU_fin_Tov, hcU_fin_s1, hcU_fin_s2⟩ := hfinal_cU
      -- Step 2.3: Construct total assignment assign : Fin n → Fin n on b, giving E0, M_top1, M_top2!
      have hb_two_ex : ∀ x ∈ b_two, ∃ y ∈ U_two, f_two y = x := fun x hx => Finset.mem_image.mp hx
      let assign : Fin n → Fin n := fun x =>
        if x ∈ B₀ then v₀
        else if h2 : x ∈ b_two then Classical.choose (hb_two_ex x h2)
        else if hF : x ∈ b_free then
          let k := (fbF.symm ⟨x, hF⟩).val
          if hk1 : k < t then (fTf ⟨k, hk1⟩).1
          else if hk2 : k < t + 2 ∧ 2 ≤ T_tri.card then (fTt ⟨1, by omega⟩).1
          else v₀
        else v₀
      let E0 : Finset (Fin n × Fin n) := b.image (fun x => (x, assign x))
      let p₀ : Fin n := (fTf ⟨0, by omega⟩).1
      let p₁ : Fin n := (fTf ⟨1, by omega⟩).1
      have hp01_ne : p₀ ≠ p₁ := fun h => by
        have := congrArg Fin.val (fTf.injective (Subtype.ext h)); dsimp at this; omega
      let M_top1 : Finset (Fin n × Fin n) := B₀.image (fun x => (x, p₀))
      let M_top2 : Finset (Fin n × Fin n) := B₀.image (fun x => (x, p₁))
      have hassign_G : ∀ x ∈ b, (x, assign x) ∈ G := by
        intro x hxb
        dsimp only [assign]
        by_cases h0 : x ∈ B₀
        · rw [if_pos h0]; exact mem_G_of_dy_zero L b hb hlin hcov hxb hv0_U hv0_dy0
        · rw [if_neg h0]
          by_cases h2 : x ∈ b_two
          · rw [dif_pos h2]
            have hspec := Classical.choose_spec (hb_two_ex x h2)
            have hG := (hf_two_mem _ hspec.1).2
            rwa [hspec.2] at hG
          · have hF : x ∈ b_free := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxb, h0⟩, h2⟩
            rw [dif_neg h2, dif_pos hF]
            split_ifs with hk1 hk2
            · exact mem_G_of_dy_zero L b hb hlin hcov hxb (hTf_sub (fTf ⟨_, hk1⟩).2)
                (Finset.mem_filter.mp (fTf ⟨_, hk1⟩).2).2.1
            · exact mem_G_of_dy_zero L b hb hlin hcov hxb (hTt_sub (fTt ⟨1, by omega⟩).2)
                (Finset.mem_filter.mp (fTt ⟨1, by omega⟩).2).2.1
            · exact mem_G_of_dy_zero L b hb hlin hcov hxb hv0_U hv0_dy0
      refine hTov_D3 cU_fin hcU_fin_prop bonus hbonus T_full ?_ E0 M_top1 M_top2
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro e he hdx2 hpT
        have hxb : e.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
        exact hcU_fin_Tov e.1 hxb hdx2 e.2 hpT
      · intro e he; obtain ⟨x, hxb, rfl⟩ := Finset.mem_image.mp he; exact hassign_G x hxb
      · intro e he; obtain ⟨x, hx0, rfl⟩ := Finset.mem_image.mp he
        exact mem_G_of_dx_zero L b hb hlin hcov (Finset.mem_filter.mp hx0).1 (hTf_sub (fTf ⟨0, by omega⟩).2)
          (Finset.mem_filter.mp hx0).2
      · intro e he; obtain ⟨x, hx0, rfl⟩ := Finset.mem_image.mp he
        exact mem_G_of_dx_zero L b hb hlin hcov (Finset.mem_filter.mp hx0).1 (hTf_sub (fTf ⟨1, by omega⟩).2)
          (Finset.mem_filter.mp hx0).2
      · rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x', hx'0, hxx'⟩ := Finset.mem_image.mp h2
        have hxeq : x = x' := congrArg Prod.fst hxx'.symm
        have hx0 : x ∈ B₀ := hxeq ▸ hx'0
        have hsnd : assign x = p₀ := congrArg Prod.snd hxx'.symm
        dsimp only [assign] at hsnd; rw [if_pos hx0] at hsnd
        exact Finset.disjoint_left.mp hTfTt_disj (fTf ⟨0, by omega⟩).2 (hsnd ▸ hv0_Tt)
      · rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x', hx'0, hxx'⟩ := Finset.mem_image.mp h2
        have hxeq : x = x' := congrArg Prod.fst hxx'.symm
        have hx0 : x ∈ B₀ := hxeq ▸ hx'0
        have hsnd : assign x = p₁ := congrArg Prod.snd hxx'.symm
        dsimp only [assign] at hsnd; rw [if_pos hx0] at hsnd
        exact Finset.disjoint_left.mp hTfTt_disj (fTf ⟨1, by omega⟩).2 (hsnd ▸ hv0_Tt)
      · rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x', _, hxx'⟩ := Finset.mem_image.mp h2
        exact hp01_ne (congrArg Prod.snd hxx').symm
      · intro e he; obtain ⟨x, hx0, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp hx0).2
      · intro e he; obtain ⟨x, hx0, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp hx0).2
      · intro x
        refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
        have heq : x₁ = x₂ := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        rw [heq]
      · intro x
        refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
        have heq : x₁ = x₂ := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        rw [heq]
      · intro x
        refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
        have heq : x₁ = x₂ := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        rw [heq]
      · -- hrem_L: every x has ≤ u - 3 edges in G \ (E0 ∪ M_top1 ∪ M_top2)
        intro x
        by_cases hxb : x ∈ b
        · have hdegG := deg_G_add_two_mul_deg_LU_le_aux L b hlin hxb
          change (G.filter (fun p => p.1 = x)).card + 2 * dx x ≤ u at hdegG
          have he0_in : (x, assign x) ∈ G.filter (fun p => p.1 = x) :=
            Finset.mem_filter.mpr ⟨hassign_G x hxb, rfl⟩
          by_cases hdx0 : dx x = 0
          · have hxB0 : x ∈ B₀ := Finset.mem_filter.mpr ⟨hxb, hdx0⟩
            have h3sub : ({(x, assign x), (x, p₀), (x, p₁)} : Finset (Fin n × Fin n)) ⊆
                G.filter (fun p => p.1 = x) := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact he0_in
              · exact Finset.mem_filter.mpr ⟨mem_G_of_dx_zero L b hb hlin hcov hxb (hTf_sub (fTf ⟨0, by omega⟩).2) hdx0, rfl⟩
              · exact Finset.mem_filter.mpr ⟨mem_G_of_dx_zero L b hb hlin hcov hxb (hTf_sub (fTf ⟨1, by omega⟩).2) hdx0, rfl⟩
            have hdisj3 : Disjoint ((G \ (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.1 = x))
                ({(x, assign x), (x, p₀), (x, p₁)} : Finset (Fin n × Fin n)) := by
              rw [Finset.disjoint_right]
              intro e he hrem
              have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hrem).1).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxb, rfl⟩)))
              · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxB0, rfl⟩)))
              · exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxB0, rfl⟩))
            have hcard3 : ({(x, assign x), (x, p₀), (x, p₁)} : Finset (Fin n × Fin n)).card = 3 := by
              have hne1 : (x, assign x) ≠ (x, p₀) := fun h => by
                have hs : assign x = p₀ := congrArg Prod.snd h
                dsimp only [assign] at hs; rw [if_pos hxB0] at hs
                exact Finset.disjoint_left.mp hTfTt_disj (fTf ⟨0, by omega⟩).2 (hs ▸ hv0_Tt)
              have hne2 : (x, assign x) ≠ (x, p₁) := fun h => by
                have hs : assign x = p₁ := congrArg Prod.snd h
                dsimp only [assign] at hs; rw [if_pos hxB0] at hs
                exact Finset.disjoint_left.mp hTfTt_disj (fTf ⟨1, by omega⟩).2 (hs ▸ hv0_Tt)
              have hne3 : (x, p₀) ≠ (x, p₁) := fun h => hp01_ne (congrArg Prod.snd h)
              rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
            have hunion : ((G \ (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.1 = x)) ∪
                {(x, assign x), (x, p₀), (x, p₁)} ⊆ G.filter (fun p => p.1 = x) :=
              Finset.union_subset (fun e he => Finset.mem_filter.mpr
                ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩) h3sub
            have hle := Finset.card_le_card hunion
            rw [Finset.card_union_of_disjoint hdisj3, hcard3] at hle
            change ((G \ (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.1 = x)).card ≤ u - 3
            omega
          · have hsub1 : (G \ (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.1 = x) ⊆
                (G.filter (fun p => p.1 = x)).erase (x, assign x) := by
              intro e he
              have he' := Finset.mem_filter.mp he
              have hs := Finset.mem_sdiff.mp he'.1
              refine Finset.mem_erase.mpr ⟨fun h => hs.2 (Finset.mem_union_left _
                (Finset.mem_union_left _ (h ▸ Finset.mem_image.mpr ⟨x, hxb, rfl⟩))),
                Finset.mem_filter.mpr ⟨hs.1, he'.2⟩⟩
            have hle := Finset.card_le_card hsub1
            rw [Finset.card_erase_of_mem he0_in] at hle
            change ((G \ (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.1 = x)).card ≤ u - 3
            omega
        · have hemp : (G \ (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.1 = x) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            exact hxb ((Finset.mem_filter.mp he).2 ▸
              (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1)
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · -- hy_cases: dispatch y ∈ T_full, y ∈ T_tri, or y ∈ U \ (T_full ∪ T_tri)!
        intro y hyU
        by_cases hyTf : y ∈ T_full
        · -- Case (a): y ∈ T_full
          left
          have hdy0 : dy y = 0 := (Finset.mem_filter.mp hyTf).2.1
          have hb1 := hdy_bonus_ge1_U0 y hyU (by omega)
          let k0 := fTf.symm ⟨y, hyTf⟩
          let xk : Fin n := (fbF ⟨k0.val, by omega⟩).1
          have hxk_free : xk ∈ b_free := (fbF ⟨k0.val, by omega⟩).2
          have hxk_b : xk ∈ b := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxk_free).1).1
          have hxk_notB0 : xk ∉ B₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxk_free).1).2
          have hxk_not2 : xk ∉ b_two := (Finset.mem_sdiff.mp hxk_free).2
          have hassign_xk : assign xk = y := by
            dsimp only [assign]
            rw [if_neg hxk_notB0, dif_neg hxk_not2, dif_pos hxk_free]
            have hsym : (fbF.symm ⟨xk, hxk_free⟩).val = k0.val := by
              have : fbF.symm ⟨xk, hxk_free⟩ = ⟨k0.val, by omega⟩ := fbF.symm_apply_apply _
              exact congrArg Fin.val this
            rw [dif_pos (by omega)]
            have hkeq : (⟨(fbF.symm ⟨xk, hxk_free⟩).val, by omega⟩ : Fin t) = k0 := Fin.ext hsym
            rw [hkeq]; exact congrArg Subtype.val (fTf.apply_symm_apply ⟨y, hyTf⟩)
          have hE0_in : (xk, y) ∈ E0.filter (fun e => e.2 = y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨xk, hxk_b, by rw [hassign_xk]⟩, rfl⟩
          have hE0_le1 : (E0.filter (fun e => e.2 = y)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
            obtain ⟨x₁, hx1b, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
            obtain ⟨x₂, hx2b, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
            have ha1 : assign x₁ = y := (Finset.mem_filter.mp h₁).2
            have ha2 : assign x₂ = y := (Finset.mem_filter.mp h₂).2
            have hfree_eq : ∀ x ∈ b, assign x = y → x = xk := fun x hxb hax => by
              dsimp only [assign] at hax
              by_cases h0 : x ∈ B₀
              · rw [if_pos h0] at hax; exact (Finset.disjoint_left.mp hTfTt_disj hyTf (hax ▸ hv0_Tt)).elim
              · rw [if_neg h0] at hax
                by_cases h2 : x ∈ b_two
                · rw [dif_pos h2] at hax
                  have hy2 : y ∈ U_two := hax ▸ (Classical.choose_spec (hb_two_ex x h2)).1
                  exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hy2).1).2 (Finset.mem_union_left _ hyTf)).elim
                · have hF : x ∈ b_free := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxb, h0⟩, h2⟩
                  rw [dif_neg h2, dif_pos hF] at hax
                  split_ifs at hax with hk1 hk2
                  · have hkeq : (⟨(fbF.symm ⟨x, hF⟩).val, hk1⟩ : Fin t) = k0 :=
                      (fTf.symm_apply_eq.mpr (Subtype.ext hax.symm)).symm
                    have hv : (fbF.symm ⟨x, hF⟩).val = k0.val := congrArg Fin.val hkeq
                    have hfeq : fbF.symm ⟨x, hF⟩ = ⟨k0.val, by omega⟩ := Fin.ext hv
                    exact congrArg Subtype.val ((fbF.symm_apply_eq.mp hfeq).trans rfl)
                  · exact (Finset.disjoint_left.mp hTfTt_disj hyTf (hax ▸ (fTt ⟨1, by omega⟩).2)).elim
                  · exact (Finset.disjoint_left.mp hTfTt_disj hyTf (hax ▸ hv0_Tt)).elim
            rw [hfree_eq x₁ hx1b ha1, hfree_eq x₂ hx2b ha2]
          have hM12_le1 : (M_top1.filter (fun e => e.2 = y)).card + (M_top2.filter (fun e => e.2 = y)).card ≤ 1 := by
            by_cases hp0y : y = p₀
            · have hm2 : M_top2.filter (fun e => e.2 = y) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro e he
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
                have h2 : p₁ = y := (Finset.mem_filter.mp he).2
                exact hp01_ne (hp0y.symm.trans h2.symm)
              rw [hm2, Finset.card_empty, add_zero]
              exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_image_le.trans hB0_le1)
            · have hm1 : M_top1.filter (fun e => e.2 = y) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro e he
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
                have h2 : p₀ = y := (Finset.mem_filter.mp he).2
                exact hp0y h2.symm
              rw [hm1, Finset.card_empty, zero_add]
              exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_image_le.trans hB0_le1)
          have hdegG : (G.filter (fun e => e.2 = y)).card = b.card := by
            have := deg_G_add_deg_LUb_eq_aux L b hb hlin hcov hyU
            change (G.filter (fun e => e.2 = y)).card + dy y = b.card at this; omega
          have hG2_ge : u - 3 ≤ ((G \ (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.2 = y)).card := by
            have hsub : (G.filter (fun e => e.2 = y)) \
                ((E0.filter (fun e => e.2 = y)) ∪ (M_top1.filter (fun e => e.2 = y)) ∪ (M_top2.filter (fun e => e.2 = y))) ⊆
                (G \ (E0 ∪ M_top1 ∪ M_top2)).filter (fun e => e.2 = y) := by
              intro e he
              have he1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
              have hnot := (Finset.mem_sdiff.mp he).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he1.1, fun hU => hnot ?_⟩, he1.2⟩
              rcases Finset.mem_union.mp hU with hEM | hM2
              · rcases Finset.mem_union.mp hEM with hE | hM1
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hE, he1.2⟩))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hM1, he1.2⟩))
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hM2, he1.2⟩)
            have hle1 := Finset.card_le_card hsub
            have hle2 := Finset.le_card_sdiff
              ((E0.filter (fun e => e.2 = y)) ∪ (M_top1.filter (fun e => e.2 = y)) ∪ (M_top2.filter (fun e => e.2 = y)))
              (G.filter (fun e => e.2 = y))
            have hle3 := Finset.card_union_le
              ((E0.filter (fun e => e.2 = y)) ∪ (M_top1.filter (fun e => e.2 = y))) (M_top2.filter (fun e => e.2 = y))
            have hle4 := Finset.card_union_le (E0.filter (fun e => e.2 = y)) (M_top1.filter (fun e => e.2 = y))
            omega
          exact ⟨hyTf, by change 1 ≤ dy y + bonus y; omega, Finset.card_pos.mpr ⟨_, hE0_in⟩, hG2_ge⟩
        · have hM10 : (M_top1.filter (fun e => e.2 = y)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
            exact hyTf ((Finset.mem_filter.mp he).2 ▸ (fTf ⟨0, by omega⟩).2)
          have hM20 : (M_top2.filter (fun e => e.2 = y)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
            exact hyTf ((Finset.mem_filter.mp he).2 ▸ (fTf ⟨1, by omega⟩).2)
          by_cases hyTt : y ∈ T_tri
          · -- Case (b): y ∈ T_tri
            right; left
            have hdy0 : dy y = 0 := (Finset.mem_filter.mp hyTt).2.1
            have hb1 := hdy_bonus_ge1_U0 y hyU (by omega)
            have hassign_free : ∀ (j : Fin b_free.card),
                t ≤ j.val →
                assign (fbF j).1 = if hcond : j.val < t + 2 ∧ 2 ≤ T_tri.card then (fTt ⟨1, by omega⟩).1 else v₀ := by
              intro j hj
              have hF := (fbF j).2
              have hnot0 : (fbF j).1 ∉ B₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hF).1).2
              have hnot2 : (fbF j).1 ∉ b_two := (Finset.mem_sdiff.mp hF).2
              dsimp only [assign]
              rw [if_neg hnot0, dif_neg hnot2, dif_pos hF]
              have hsym : (fbF.symm ⟨(fbF j).1, hF⟩).val = j.val :=
                congrArg Fin.val (fbF.symm_apply_apply j)
              rw [dif_neg (by omega)]
              by_cases hcond : j.val < t + 2 ∧ 2 ≤ T_tri.card
              · rw [dif_pos (by omega), dif_pos hcond]
              · rw [dif_neg (by omega), dif_neg hcond]
            by_cases hyv0 : y = v₀
            · subst hyv0
              let x_s1' : Fin n := (fbF ⟨t + 3, by omega⟩).1
              have hxs1'_b : x_s1' ∈ b := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (fbF ⟨t + 3, by omega⟩).2).1).1
              have hne_s1 : x_s1 ≠ x_s1' := fun h => by
                have := congrArg Fin.val (fbF.injective (Subtype.ext h)); dsimp at this; omega
              have ha1 : assign x_s1 = v₀ := by
                have := hassign_free ⟨t + 2, by omega⟩ (by dsimp; omega); dsimp at this; rw [dif_neg (by omega)] at this; exact this
              have ha2 : assign x_s1' = v₀ := by
                have := hassign_free ⟨t + 3, by omega⟩ (by dsimp; omega); dsimp at this; rw [dif_neg (by omega)] at this; exact this
              have h2E : 2 ≤ (E0.filter (fun e => e.2 = v₀)).card := by
                have hsub : ({(x_s1, v₀), (x_s1', v₀)} : Finset (Fin n × Fin n)) ⊆ E0.filter (fun e => e.2 = v₀) := by
                  intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x_s1, hxs1_b, by rw [ha1]⟩, rfl⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x_s1', hxs1'_b, by rw [ha2]⟩, rfl⟩
                have hpair_ne : ((x_s1, v₀) : Fin n × Fin n) ≠ (x_s1', v₀) := fun h => hne_s1 (congrArg Prod.fst h)
                exact (Finset.card_pair hpair_ne).symm ▸ Finset.card_le_card hsub
              refine ⟨by change 1 ≤ dy v₀ + bonus v₀; omega, h2E, ?_, hM10, hM20⟩
              refine ⟨(x_s1, v₀), Finset.mem_image.mpr ⟨x_s1, hxs1_b, by rw [ha1]⟩, rfl, ?_⟩
              by_cases hdx2 : dx x_s1 = 2
              · right; exact hcU_fin_s1 hdx2
              · left; have := hdb x_s1 hxs1_b; change dx x_s1 ≤ 2 at this; change dx x_s1 ≤ 1; omega
            · have hTt2 : 2 ≤ T_tri.card := by
                by_contra h1
                have hk0 : (fTt.symm ⟨y, hyTt⟩).val = 0 := by have := (fTt.symm ⟨y, hyTt⟩).isLt; omega
                have hfeq : fTt.symm ⟨y, hyTt⟩ = ⟨0, by omega⟩ := Fin.ext hk0
                have hy_eq : y = v₀ :=
                  (congrArg Subtype.val (fTt.apply_symm_apply ⟨y, hyTt⟩)).symm.trans
                    (congrArg (fun z => (fTt z).1) hfeq)
                exact hyv0 hy_eq
              have hyv1 : y = (fTt ⟨1, by omega⟩).1 := by
                have hk := (fTt.symm ⟨y, hyTt⟩).isLt
                have hk_ne0 : (fTt.symm ⟨y, hyTt⟩).val ≠ 0 := fun h0 => by
                  have hfeq : fTt.symm ⟨y, hyTt⟩ = ⟨0, by omega⟩ := Fin.ext h0
                  have hy_eq : y = v₀ :=
                    (congrArg Subtype.val (fTt.apply_symm_apply ⟨y, hyTt⟩)).symm.trans
                      (congrArg (fun z => (fTt z).1) hfeq)
                  exact hyv0 hy_eq
                have hk1 : fTt.symm ⟨y, hyTt⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
                exact (congrArg Subtype.val (fTt.apply_symm_apply ⟨y, hyTt⟩)).symm.trans
                  (congrArg (fun z => (fTt z).1) hk1)
              let x_s2' : Fin n := (fbF ⟨t + 1, by omega⟩).1
              have hxs2'_b : x_s2' ∈ b := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (fbF ⟨t + 1, by omega⟩).2).1).1
              have hne_s2 : x_s2 ≠ x_s2' := fun h => by
                have := congrArg Fin.val (fbF.injective (Subtype.ext h)); dsimp at this; omega
              have ha1 : assign x_s2 = y := by
                have := hassign_free ⟨t, by omega⟩ (by dsimp; omega); dsimp at this
                rw [dif_pos (by omega)] at this; exact this.trans hyv1.symm
              have ha2 : assign x_s2' = y := by
                have := hassign_free ⟨t + 1, by omega⟩ (by dsimp; omega); dsimp at this
                rw [dif_pos (by omega)] at this; exact this.trans hyv1.symm
              have h2E : 2 ≤ (E0.filter (fun e => e.2 = y)).card := by
                have hsub : ({(x_s2, y), (x_s2', y)} : Finset (Fin n × Fin n)) ⊆ E0.filter (fun e => e.2 = y) := by
                  intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x_s2, hxs2_b, by rw [ha1]⟩, rfl⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x_s2', hxs2'_b, by rw [ha2]⟩, rfl⟩
                have hpair_ne : ((x_s2, y) : Fin n × Fin n) ≠ (x_s2', y) := fun h => hne_s2 (congrArg Prod.fst h)
                exact (Finset.card_pair hpair_ne).symm ▸ Finset.card_le_card hsub
              refine ⟨by change 1 ≤ dy y + bonus y; omega, h2E, ?_, hM10, hM20⟩
              refine ⟨(x_s2, y), Finset.mem_image.mpr ⟨x_s2, hxs2_b, by rw [ha1]⟩, rfl, ?_⟩
              by_cases hdx2 : dx x_s2 = 2
              · right; rw [hyv1]; exact hcU_fin_s2 hTt2 hdx2
              · left; have := hdb x_s2 hxs2_b; change dx x_s2 ≤ 2 at this; change dx x_s2 ≤ 1; omega
          · -- Case (c): y ∈ U \ (T_full ∪ T_tri) (so 2 ≤ dy y + bonus y!)
            right; right
            have h2 := hdy_bonus_ge2_outside y hyU hyTf hyTt
            refine ⟨h2, ?_, hM10, hM20⟩
            change 3 ≤ (E0.filter (fun e => e.2 = y)).card + dy y + bonus y
            by_cases h3 : 3 ≤ dy y + bonus y
            · omega
            · have hy_two : y ∈ U_two := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hyU, fun h => by rcases Finset.mem_union.mp h with h1 | h2' <;> contradiction⟩, by omega⟩
              let xy := f_two y
              have hxy_bB0 : xy ∈ b \ B₀ := (hf_two_mem y hy_two).1
              have hxy_b : xy ∈ b := (Finset.mem_sdiff.mp hxy_bB0).1
              have hxy_notB0 : xy ∉ B₀ := (Finset.mem_sdiff.mp hxy_bB0).2
              have hxy_2 : xy ∈ b_two := Finset.mem_image.mpr ⟨y, hy_two, rfl⟩
              have hassign_xy : assign xy = y := by
                dsimp only [assign]; rw [if_neg hxy_notB0, dif_pos hxy_2]
                have hspec := Classical.choose_spec (hb_two_ex xy hxy_2)
                exact hf_two_inj hspec.1 hy_two hspec.2
              have hmem : (xy, y) ∈ E0.filter (fun e => e.2 = y) :=
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨xy, hxy_b, by rw [hassign_xy]⟩, rfl⟩
              have hpos : 1 ≤ (E0.filter (fun e => e.2 = y)).card := Finset.card_pos.mpr ⟨_, hmem⟩
              omega

end E19Db2LargeT

end

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n L _hn14 hsize hlin hcov hbex
  obtain ⟨b, hb, h2b, _h35, hu18, hge2_ex, hdb, hC_lt_U0,
    I₀, hI₀_sub, hI₀_disj_b, hI₀_pw, hUle1_deg, hTtri_le2, hTf_pair, hlarge⟩ := hbex
  let U := Finset.univ \ b
  let u := U.card
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let LU' := LU \ I₀
  let dy : Fin n → ℕ := fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card
  let T_full := U.filter (fun y => dy y = 0 ∧ (LU'.filter (fun a => y ∈ a)).card = u - 2 ∧ ∃ e ∈ I₀, y ∈ e)
  have hu18' : 18 ≤ u := hu18
  have hB2_ne : (b.filter (fun x => (LU.filter (fun a => x ∈ a)).card = 2)).Nonempty := by
    obtain ⟨x, hxb, hx2⟩ := hge2_ex
    have hx_le2 := hdb x hxb
    exact ⟨x, Finset.mem_filter.mpr ⟨hxb, by change 2 ≤ (LU.filter (fun a => x ∈ a)).card at hx2; change (LU.filter (fun a => x ∈ a)).card ≤ 2 at hx_le2; omega⟩⟩
  have hTf2 : 2 ≤ T_full.card := by
    have hTf_le : T_full.card ≤ u := Finset.card_le_card (Finset.filter_subset _ _)
    change (3 * (u - T_full.card)) / 2 ≤ T_full.card - 1 at hlarge
    omega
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
  exact E19Db2LargeT.color_of_large_Tfull_of_I0 L b hb hlin hcov h2b hdb hB2_ne
    I₀ hI₀_sub hI₀_disj_b hI₀_pw hUle1_deg hTtri_le2
    (fun p hp hdy0 hdeg hI => hTf_pair p (Finset.mem_filter.mpr ⟨hp, hdy0, hdeg, hI⟩))
    hTf2 hlarge
    (fun L' b' db q hb' hlin' hdb' hu2' h1 h2 h3 h4 =>
      E19ChangLawlerSharp.color_LU_sharp L' b' hb' hlin' hdb' hu2' h1 h2 h3 h4)
    (fun cU hcU bon hbon Tov hTov1 hTov_ov E01 M1 hE hM hd hEB hMB hEL hML hB0 hM_in hnotT hdeg =>
      E19EdgeOverlapTov.color_of_universal_Tov_B0_peel L b hb hsize hlin hcov h2b (by change 4 ≤ u; omega) hdb
        I₀ hI₀_sub hI₀_disj_b hI₀_pw cU hcU bon hbon Tov hTov1 hTov_ov E01 M1
        hE hM hd hEB hMB hEL hML hB0 hM_in hnotT hdeg hveq hranksum hright_sort)
    (fun cU hcU bon hbon Tov hTov_ov E0 M1 M2 hE hM1 hM2 hd1 hd2 hd3 hM1B hM2B hEL hM1L hM2L hrem hyc =>
      E19EdgeOverlapTov.color_of_universal_Tov_D_u_sub_3 L b hb hsize hlin hcov h2b (by change 4 ≤ u; omega) hdb
        I₀ hI₀_sub hI₀_disj_b hI₀_pw cU hcU bon hbon Tov hTov_ov E0 M1 M2
        hE hM1 hM2 hd1 hd2 hd3 hM1B hM2B hEL hM1L hM2L hrem hyc hveq hranksum hright_sort)
    (fun hU0 => by omega)
