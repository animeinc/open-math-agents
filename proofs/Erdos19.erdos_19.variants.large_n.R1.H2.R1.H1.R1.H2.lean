import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1

/-!
Proof of Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1.H2.
Credit: @animeinc
-/

private lemma deg_bound_at_endpoint {n : ℕ} {K S : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ K, 2 ≤ A.card)
    (hunique : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    (hsub : S ⊆ K)
    {A : Finset (Fin n)} (hAS : A ∈ S)
    {u v : Fin n} (huv : u ≠ v) (hAeq : A = {u, v}) :
    2 * ((S.erase A).filter (fun B => u ∈ B)).card ≤
      (n - 2) + (((S.erase A).filter (fun B => u ∈ B)).filter (fun B => B.card = 2)).card := by
  classical
  set N := (S.erase A).filter (fun B => u ∈ B)
  set N2 := N.filter (fun B => B.card = 2)
  set N3 := N.filter (fun B => ¬ B.card = 2)
  have hAK : A ∈ K := hsub hAS
  have hpart : N2.card + N3.card = N.card := by
    have := Finset.sum_filter_add_sum_filter_not N (fun B => B.card = 2) (fun _ => (1 : ℕ))
    simpa [N2, N3] using this
  have hdisj : (N : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase u) := by
    intro B1 hB1 B2 hB2 hne
    change Disjoint (B1.erase u) (B2.erase u)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hB1' := Finset.mem_filter.mp hB1
    have hB2' := Finset.mem_filter.mp hB2
    have hx1' := Finset.mem_erase.mp hx1
    have hx2' := Finset.mem_erase.mp hx2
    have hB1K : B1 ∈ K := hsub (Finset.mem_of_mem_erase hB1'.1)
    have hB2K : B2 ∈ K := hsub (Finset.mem_of_mem_erase hB2'.1)
    obtain ⟨C, _, hCuniq⟩ := hunique u x hx1'.1.symm
    have h1 : B1 = C := hCuniq B1 ⟨hB1K, hB1'.2, hx1'.2⟩
    have h2 : B2 = C := hCuniq B2 ⟨hB2K, hB2'.2, hx2'.2⟩
    exact hne (h1.trans h2.symm)
  have hbiUnion_sub : N.biUnion (fun B => B.erase u) ⊆ Finset.univ \ ({u, v} : Finset (Fin n)) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨B, hBN, hxB⟩
    have hBN' := Finset.mem_filter.mp hBN
    have hxB' := Finset.mem_erase.mp hxB
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hxB'.1, ?_⟩
    intro hxv
    subst hxv
    have hBK : B ∈ K := hsub (Finset.mem_of_mem_erase hBN'.1)
    have hBneA : B ≠ A := (Finset.mem_erase.mp hBN'.1).1
    obtain ⟨C, _, hCuniq⟩ := hunique u x huv
    have hBC : B = C := hCuniq B ⟨hBK, hBN'.2, hxB'.2⟩
    have hAC : A = C := hCuniq A ⟨hAK, by simp [hAeq], by simp [hAeq]⟩
    exact hBneA (hBC.trans hAC.symm)
  have hsum_le : ∑ B ∈ N, (B.erase u).card ≤ n - 2 := by
    have h1 : (N.biUnion (fun B => B.erase u)).card = ∑ B ∈ N, (B.erase u).card :=
      Finset.card_biUnion hdisj
    have h2 : (N.biUnion (fun B => B.erase u)).card ≤
        (Finset.univ \ ({u, v} : Finset (Fin n))).card :=
      Finset.card_le_card hbiUnion_sub
    have h3 : (Finset.univ \ ({u, v} : Finset (Fin n))).card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair huv]
    omega
  have hsum_split :
      (∑ B ∈ N2, (B.erase u).card) + (∑ B ∈ N3, (B.erase u).card) =
        ∑ B ∈ N, (B.erase u).card :=
    Finset.sum_filter_add_sum_filter_not N (fun B => B.card = 2) (fun B => (B.erase u).card)
  have hN2_ge : N2.card ≤ ∑ B ∈ N2, (B.erase u).card := by
    calc N2.card = ∑ _B ∈ N2, 1 := by simp
      _ ≤ ∑ B ∈ N2, (B.erase u).card := by
        apply Finset.sum_le_sum
        intro B hB
        have hB' := Finset.mem_filter.mp hB
        have huB : u ∈ B := (Finset.mem_filter.mp hB'.1).2
        rw [Finset.card_erase_of_mem huB, hB'.2]
  have hN3_ge : 2 * N3.card ≤ ∑ B ∈ N3, (B.erase u).card := by
    calc 2 * N3.card = ∑ _B ∈ N3, 2 := by simp [mul_comm]
      _ ≤ ∑ B ∈ N3, (B.erase u).card := by
        apply Finset.sum_le_sum
        intro B hB
        have hB' := Finset.mem_filter.mp hB
        have hBN := Finset.mem_filter.mp hB'.1
        have huB : u ∈ B := hBN.2
        have hBK : B ∈ K := hsub (Finset.mem_of_mem_erase hBN.1)
        have hge2 : 2 ≤ B.card := hcard B hBK
        have hne2 : B.card ≠ 2 := hB'.2
        rw [Finset.card_erase_of_mem huB]
        omega
  omega

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n K hcard hunique S hsub hdeg A hAS hA2
  obtain ⟨i, j, hij, hAeq⟩ := Finset.card_eq_two.mp hA2
  have hAK : A ∈ K := hsub hAS
  have h2le : 2 ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ ({i, j} : Finset (Fin n)))
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hno_both : ∀ B ∈ S.erase A, ¬ (i ∈ B ∧ j ∈ B) := by
    intro B hB ⟨hiB, hjB⟩
    have hBneA : B ≠ A := (Finset.mem_erase.mp hB).1
    have hBK : B ∈ K := hsub (Finset.mem_of_mem_erase hB)
    obtain ⟨C, _, hCuniq⟩ := hunique i j hij
    have hBC : B = C := hCuniq B ⟨hBK, hiB, hjB⟩
    have hAC : A = C := hCuniq A ⟨hAK, by simp [hAeq], by simp [hAeq]⟩
    exact hBneA (hBC.trans hAC.symm)
  have hmeet_iff : ∀ B : Finset (Fin n), (A ∩ B).Nonempty ↔ i ∈ B ∨ j ∈ B := by
    intro B
    rw [hAeq]
    constructor
    · rintro ⟨x, hx⟩
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.1 with rfl | rfl
      · exact Or.inl hx.2
      · exact Or.inr hx.2
    · rintro (hi | hj)
      · exact ⟨i, Finset.mem_inter.mpr ⟨by simp, hi⟩⟩
      · exact ⟨j, Finset.mem_inter.mpr ⟨by simp, hj⟩⟩
  set Ni := (S.erase A).filter (fun B => i ∈ B)
  set Nj := (S.erase A).filter (fun B => j ∈ B)
  set Ni2 := Ni.filter (fun B => B.card = 2)
  set Nj2 := Nj.filter (fun B => B.card = 2)
  have hdisj_ij : Disjoint Ni Nj := by
    rw [Finset.disjoint_left]
    intro B hBi hBj
    exact hno_both B (Finset.mem_filter.mp hBi).1
      ⟨(Finset.mem_filter.mp hBi).2, (Finset.mem_filter.mp hBj).2⟩
  have hdisj_ij2 : Disjoint Ni2 Nj2 :=
    hdisj_ij.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hN_eq : (S.erase A).filter (fun B => (A ∩ B).Nonempty) = Ni ∪ Nj := by
    ext B
    simp only [Ni, Nj, Finset.mem_union, Finset.mem_filter, hmeet_iff]
    tauto
  have hT_eq : (S.erase A).filter (fun B => (A ∩ B).Nonempty ∧ B.card = 2) = Ni2 ∪ Nj2 := by
    ext B
    simp only [Ni2, Nj2, Ni, Nj, Finset.mem_union, Finset.mem_filter, hmeet_iff]
    tauto
  have hN_card : ((S.erase A).filter (fun B => (A ∩ B).Nonempty)).card = Ni.card + Nj.card := by
    rw [hN_eq, Finset.card_union_of_disjoint hdisj_ij]
  have hT_card : ((S.erase A).filter (fun B => (A ∩ B).Nonempty ∧ B.card = 2)).card =
      Ni2.card + Nj2.card := by
    rw [hT_eq, Finset.card_union_of_disjoint hdisj_ij2]
  have hbi : 2 * Ni.card ≤ (n - 2) + Ni2.card :=
    deg_bound_at_endpoint hcard hunique hsub hAS hij hAeq
  have hbj : 2 * Nj.card ≤ (n - 2) + Nj2.card :=
    deg_bound_at_endpoint hcard hunique hsub hAS hij.symm (by rw [hAeq, Finset.pair_comm])
  have hdegA : n ≤ Ni.card + Nj.card := by
    have := hdeg A hAS
    omega
  omega
