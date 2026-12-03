import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1

/-!
# Unconditional bank lower bounds and minimal-bank dichotomy for Erdős 64

Establishes unconditional lower bounds for all bipartite banks (at least 66 vertices,
via bipartite girth-10 Moore bound 48 plus finite C6 exclusion H1) and all general banks
(at least 20 vertices via finite exclusion H2), proves diameter at least 4 and that no
bad edge has two bipartite banks, extracts a minimal bank C with all incident edges
covered, and splits into minimal bipartite bank (H3, order at least 134) vs minimal
non-bipartite bank (H4, order at least 42).
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2 (uncoveredPortsSeparated bipartiteSideParity
  chooseConnectedRegion markedDetourAvoids extendRegionPath separatedSumAvoids)

section BankCore
/-- Symmetry of the `covered` relation on adjacent vertices. -/
theorem covered_symm {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(b, a) ∈ c.edges := by
  simpa only [Sym2.eq_swap] using h

/-- Symmetry of the `bad` relation. -/
theorem bad_symm {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.Adj a b ∧ ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) :
    G.Adj b a ∧ ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(b, a) ∈ c.edges :=
  ⟨h.1.symm, fun hc => h.2 (covered_symm hc)⟩

/-- From a separating set `S` containing `{a, b}`, extract the two complementary banks `C = S \ {a, b}`
and `D = V \ S` partitioning `V \ {a, b}`. -/
theorem two_bank_partition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b)
    (S : Set V) (haS : a ∈ S) (hbS : b ∈ S)
    (hCne : ∃ x ∈ S, x ≠ a ∧ x ≠ b) (hDne : ∃ y : V, y ∉ S)
    (hsep : ∀ x ∈ S, x ≠ a → x ≠ b → ∀ y ∉ S, ¬ G.Adj x y) :
    let C : Set V := {x | x ∈ S ∧ x ≠ a ∧ x ≠ b}
    let D : Set V := {y | y ∉ S}
    (C.Nonempty ∧ a ∉ C ∧ b ∉ C ∧ C.ncard + 2 < Fintype.card V ∧
      ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b) ∧
    (D.Nonempty ∧ a ∉ D ∧ b ∉ D ∧ D.ncard + 2 < Fintype.card V ∧
      ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∨ y = a ∨ y = b) ∧
    Disjoint C D ∧
    (∀ v : V, v ∈ C ∨ v ∈ D ∨ v = a ∨ v = b) ∧
    C.ncard + D.ncard + 2 = Fintype.card V := by
  intro C D
  have hne : a ≠ b := hab.ne
  have hCnon : C.Nonempty := by
    obtain ⟨x, hxS, hxa, hxb⟩ := hCne
    exact ⟨x, hxS, hxa, hxb⟩
  have hDnon : D.Nonempty := hDne
  have haC : a ∉ C := fun h => h.2.1 rfl
  have hbC : b ∉ C := fun h => h.2.2 rfl
  have haD : a ∉ D := fun h => h haS
  have hbD : b ∉ D := fun h => h hbS
  have hdisj : Disjoint C D := Set.disjoint_left.mpr fun _ hC hD => hD hC.1
  have hcov : ∀ v : V, v ∈ C ∨ v ∈ D ∨ v = a ∨ v = b := by
    intro v
    by_cases hvS : v ∈ S
    · by_cases hva : v = a
      · exact Or.inr (Or.inr (Or.inl hva))
      · by_cases hvb : v = b
        · exact Or.inr (Or.inr (Or.inr hvb))
        · exact Or.inl ⟨hvS, hva, hvb⟩
    · exact Or.inr (Or.inl hvS)
  have huniv : insert a (insert b (C ∪ D)) = (Set.univ : Set V) := by
    ext v
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_univ, iff_true]
    rcases hcov v with h | h | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hcard : C.ncard + D.ncard + 2 = Fintype.card V := by
    have h1 := congrArg Set.ncard huniv
    rw [Set.ncard_univ, Nat.card_eq_fintype_card,
      Set.ncard_insert_of_notMem (by simp [hne, haC, haD]),
      Set.ncard_insert_of_notMem (by simp [hbC, hbD]),
      Set.ncard_union_eq hdisj] at h1
    omega
  have hCpos : 0 < C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr hCnon
  have hDpos : 0 < D.ncard := (Set.ncard_pos (Set.toFinite D)).mpr hDnon
  have hCbd : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b := by
    intro x hx y hxy
    by_cases hyS : y ∈ S
    · by_cases hya : y = a
      · exact Or.inr (Or.inl hya)
      · by_cases hyb : y = b
        · exact Or.inr (Or.inr hyb)
        · exact Or.inl ⟨hyS, hya, hyb⟩
    · exact (hsep x hx.1 hx.2.1 hx.2.2 y hyS hxy).elim
  have hDbd : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∨ y = a ∨ y = b := by
    intro x hx y hxy
    by_cases hyS : y ∈ S
    · by_cases hya : y = a
      · exact Or.inr (Or.inl hya)
      · by_cases hyb : y = b
        · exact Or.inr (Or.inr hyb)
        · exact (hsep y hyS hya hyb x hx hxy.symm).elim
    · exact Or.inl hyS
  exact ⟨⟨hCnon, haC, hbC, by omega, hCbd⟩,
    ⟨hDnon, haD, hbD, by omega, hDbd⟩, hdisj, hcov, hcard⟩

/-- If `G.degree a = 3` and `b, xC, xD` are three distinct neighbors of `a`, they are ALL neighbors of `a`. -/
theorem degree_three_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b xC xD : V} (hdeg : G.degree a = 3)
    (hb : G.Adj a b) (hxC : G.Adj a xC) (hxD : G.Adj a xD)
    (hbxC : b ≠ xC) (hbxD : b ≠ xD) (hxCD : xC ≠ xD) :
    ∀ z : V, G.Adj a z → z = b ∨ z = xC ∨ z = xD := by
  have hsub : ({b, xC, xD} : Finset V) ⊆ G.neighborFinset a := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [G.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({b, xC, xD} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbxC, hbxD]),
      Finset.card_insert_of_notMem (by simp [hxCD]), Finset.card_singleton]
  have heq : ({b, xC, xD} : Finset V) = G.neighborFinset a :=
    Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg, hcard])
  intro z hz
  have hmem : z ∈ ({b, xC, xD} : Finset V) := by
    rw [heq]; exact (G.mem_neighborFinset a z).mpr hz
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- Every walk starting in `C` and avoiding `a, b` stays inside `C`. -/
theorem walk_stays_in_bank {V : Type*} {G : SimpleGraph V} {a b : V} {C : Set V}
    (hbd : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b)
    {u v : V} (p : G.Walk u v) (hu : u ∈ C)
    (hno : ∀ z ∈ p.support, z ≠ a ∧ z ≠ b) : ∀ z ∈ p.support, z ∈ C := by
  induction p with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hu
  | @cons u w v hadj rest ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hu
    · have hw_ab := hno w (by simp [Walk.start_mem_support])
      have hwC : w ∈ C := by
        rcases hbd u hu w hadj with h | h | h
        · exact h
        · exact (hw_ab.1 h).elim
        · exact (hw_ab.2 h).elim
      exact ih hwC (fun x hx => hno x (List.mem_cons_of_mem u hx)) z hz'

/-- Helper: `c.edges[i] = s(c.getVert i, c.getVert (i + 1))`. -/
theorem walk_edges_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i < p.length) :
    p.edges[i]'(by rw [Walk.length_edges]; exact hi) = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih j (by simpa using hi)

/-- Helper: distinctness of `c.getVert 1` and `c.getVert (c.length - 1)` on any cycle `c`. -/
theorem cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {a : V}
    (c : G.Walk a a) (hc : c.IsCycle) :
    ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
      c.getVert i = c.getVert j → i = j := by
  intro i j hi1 hi2 hj1 hj2 heq
  have hlen_t : c.support.tail.length = c.length := by simp [Walk.length_support]
  have ht : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ c.length),
      c.support.tail[k - 1]'(by rw [hlen_t]; omega) = c.getVert k := by
    intro k hk1 hk2
    have hs : c.support[k]'(by rw [Walk.length_support]; omega) = c.getVert k :=
      (Walk.getVert_eq_support_getElem c hk2).symm
    cases k with
    | zero => omega
    | succ m => rw [← hs]; simp
  have hfn := List.nodup_iff_injective_get.mp hc.support_nodup
  have hfeq := hfn (a₁ := ⟨i - 1, by rw [hlen_t]; omega⟩) (a₂ := ⟨j - 1, by rw [hlen_t]; omega⟩)
    (by simpa [List.get_eq_getElem, ht i hi1 hi2, ht j hj1 hj2] using heq)
  have : i - 1 = j - 1 := congrArg Fin.val hfeq
  omega

/-- Decompose a cycle `c` starting at `a` whose edges avoid `s(a, b)` and whose first vertex
is in `C` while its penultimate vertex is in `D` into two `a-b` paths inside `C` and `D`! -/
theorem split_cycle_at_ab {V : Type*} {G : SimpleGraph V} {a b : V} {C D : Set V}
    (hCbd : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b)
    (hDbd : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∨ y = a ∨ y = b)
    (_hbC : b ∉ C) (hbD : b ∉ D) (hdisj : Disjoint C D)
    (c : G.Walk a a) (hc : c.IsCycle)
    (hfirst : c.getVert 1 ∈ C) (hlast : c.getVert (c.length - 1) ∈ D) :
    ∃ (pC pD : G.Walk a b),
      pC.IsPath ∧ pD.IsPath ∧ 2 ≤ pC.length ∧ 2 ≤ pD.length ∧
      pC.length + pD.length = c.length ∧
      (∀ z ∈ pC.support, z ≠ a → z ≠ b → z ∈ C) ∧
      (∀ z ∈ pD.support, z ≠ a → z ≠ b → z ∈ D) ∧
      (∀ e ∈ c.edges, e ∈ pC.edges ∨ e ∈ pD.edges) := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hget_inj := cycle_getVert_inj c hc
  have hne_a : ∀ i, 1 ≤ i → i < c.length → c.getVert i ≠ a := by
    intro i hi1 hi2 hia
    have hlast_a : c.getVert c.length = a := c.getVert_length
    have := hget_inj i c.length hi1 (by omega) (by omega) le_rfl (hia.trans hlast_a.symm)
    omega
  have hb_ex : ∃ m, 1 < m ∧ m < c.length - 1 ∧ c.getVert m = b := by
    by_contra hnob
    push Not at hnob
    have hlast_ne_b : c.getVert (c.length - 1) ≠ b := fun h => hbD (h ▸ hlast)
    have hallC : ∀ i, 1 ≤ i → i ≤ c.length - 1 → c.getVert i ∈ C := by
      intro i hi1 hi2
      induction i with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact hfirst
        · have hkC : c.getVert k ∈ C := ih (by omega) (by omega)
          have hadj : G.Adj (c.getVert k) (c.getVert (k + 1)) := c.adj_getVert_succ (by omega)
          rcases hCbd _ hkC _ hadj with h | h | h
          · exact h
          · exact (hne_a (k + 1) (by omega) (by omega) h).elim
          · by_cases hlt : k + 1 < c.length - 1
            · exact (hnob (k + 1) (by omega) hlt h).elim
            · have heq : k + 1 = c.length - 1 := by omega
              exact (hlast_ne_b (heq ▸ h)).elim
    exact Set.disjoint_left.mp hdisj (hallC (c.length - 1) (by omega) le_rfl) hlast
  obtain ⟨m, hm1, hm2, hmb⟩ := hb_ex
  let p1 : G.Walk a (c.getVert m) := c.take m
  let pC : G.Walk a b := p1.copy rfl hmb
  let q1 : G.Walk (c.getVert m) a := c.drop m
  let pD : G.Walk a b := (q1.copy hmb rfl).reverse
  have hpC_len : pC.length = m := by
    simp only [pC, p1, Walk.length_copy, Walk.take_length]
    omega
  have hpD_len : pD.length = c.length - m := by
    simp only [pD, q1, Walk.length_reverse, Walk.length_copy, Walk.drop_length]
  have hpC_path : pC.IsPath := by
    rw [Walk.isPath_def]
    have hlen_p : pC.support.length = m + 1 := by rw [Walk.length_support, hpC_len]
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [Fin.mk.injEq]
    have hi' : i ≤ m := by omega
    have hj' : j ≤ m := by omega
    have hgi : pC.support[i] = c.getVert i := by
      rw [← Walk.getVert_eq_support_getElem pC (by omega)]
      simp [pC, p1, Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right hi']
    have hgj : pC.support[j] = c.getVert j := by
      rw [← Walk.getVert_eq_support_getElem pC (by omega)]
      simp [pC, p1, Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right hj']
    have heq : c.getVert i = c.getVert j := by simpa [List.get_eq_getElem, hgi, hgj] using hij
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · subst hi0; rw [Walk.getVert_zero] at heq
      exact (hne_a j (by omega) (by omega) heq.symm).elim
    · subst hj0; rw [Walk.getVert_zero] at heq
      exact (hne_a i (by omega) (by omega) heq).elim
    · exact hget_inj i j (by omega) (by omega) (by omega) (by omega) heq
  have hpD_path : pD.IsPath := by
    rw [Walk.isPath_reverse_iff, Walk.isPath_def]
    let q := q1.copy hmb rfl
    change q.support.Nodup
    have hq_len : q.length = c.length - m := by simp [q, q1, Walk.length_copy, Walk.drop_length]
    have hlen_q : q.support.length = c.length - m + 1 := by rw [Walk.length_support, hq_len]
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [Fin.mk.injEq]
    have hi' : i ≤ c.length - m := by omega
    have hj' : j ≤ c.length - m := by omega
    have hgi : q.support[i] = c.getVert (m + i) := by
      rw [← Walk.getVert_eq_support_getElem q (by omega)]
      simp [q, q1, Walk.getVert_copy, Walk.drop_getVert]
    have hgj : q.support[j] = c.getVert (m + j) := by
      rw [← Walk.getVert_eq_support_getElem q (by omega)]
      simp [q, q1, Walk.getVert_copy, Walk.drop_getVert]
    have heq : c.getVert (m + i) = c.getVert (m + j) := by
      simpa [List.get_eq_getElem, hgi, hgj] using hij
    have := hget_inj (m + i) (m + j) (by omega) (by omega) (by omega) (by omega) heq
    omega
  have hmemC : ∀ i, 1 ≤ i → i < m → c.getVert i ∈ C := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; exact hfirst
      · have hkC := ih (by omega) (by omega)
        have hadj := c.adj_getVert_succ (i := k) (by omega)
        rcases hCbd _ hkC _ hadj with h | h | h
        · exact h
        · exact (hne_a (k + 1) (by omega) (by omega) h).elim
        · have := hget_inj (k + 1) m (by omega) (by omega) (by omega) (by omega) (h.trans hmb.symm)
          omega
  have hmemD : ∀ i, m < i → i ≤ c.length - 1 → c.getVert i ∈ D := by
    intro i hi1 hi2
    have aux : ∀ d, m < c.length - 1 - d → c.getVert (c.length - 1 - d) ∈ D := by
      intro d
      induction d with
      | zero => intro _; simpa using hlast
      | succ d ih =>
        intro hgt
        have hprev := ih (by omega)
        have hadj : G.Adj (c.getVert (c.length - 1 - (d + 1))) (c.getVert (c.length - 1 - d)) := by
          have h := c.adj_getVert_succ (i := c.length - 1 - (d + 1)) (by omega)
          have heq : c.length - 1 - (d + 1) + 1 = c.length - 1 - d := by omega
          rwa [heq] at h
        rcases hDbd _ hprev _ hadj.symm with h | h | h
        · exact h
        · exact (hne_a _ (by omega) (by omega) h).elim
        · have := hget_inj (c.length - 1 - (d + 1)) m (by omega) (by omega) (by omega) (by omega) (h.trans hmb.symm)
          omega
    have := aux (c.length - 1 - i) (by omega)
    have heq : c.length - 1 - (c.length - 1 - i) = i := by omega
    rwa [heq] at this
  have hpC_in : ∀ z ∈ pC.support, z ≠ a → z ≠ b → z ∈ C := by
    intro z hz hza hzb
    obtain ⟨i, hgi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rw [hpC_len] at hi
    have hci : c.getVert i = z := by
      rw [← hgi]; simp [pC, p1, Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right hi]
    by_cases hi0 : i = 0
    · subst hi0; exact (hza (hci.symm.trans c.getVert_zero)).elim
    · by_cases him : i = m
      · subst him; exact (hzb (hci.symm.trans hmb)).elim
      · exact hci ▸ hmemC i (by omega) (by omega)
  have hpD_in : ∀ z ∈ pD.support, z ≠ a → z ≠ b → z ∈ D := by
    intro z hz hza hzb
    rw [Walk.support_reverse, List.mem_reverse] at hz
    let q := q1.copy hmb rfl
    obtain ⟨i, hgi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hq_len : q.length = c.length - m := by simp [q, q1, Walk.length_copy, Walk.drop_length]
    rw [hq_len] at hi
    have hci : c.getVert (m + i) = z := by
      rw [← hgi]; simp [q1, Walk.getVert_copy, Walk.drop_getVert]
    by_cases hi0 : i = 0
    · subst hi0; exact (hzb (hci.symm.trans (by simpa using hmb))).elim
    · by_cases hiend : m + i = c.length
      · exact (hza (hci.symm.trans (hiend ▸ c.getVert_length))).elim
      · exact hci ▸ hmemD (m + i) (by omega) (by omega)
  have hedges : ∀ e ∈ c.edges, e ∈ pC.edges ∨ e ∈ pD.edges := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    rw [Walk.length_edges] at hi
    rw [walk_edges_getElem c i hi]
    by_cases him : i < m
    · left
      have h1 : pC.getVert i = c.getVert i := by
        simp [pC, p1, Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right (by omega : i ≤ m)]
      have h2 : pC.getVert (i + 1) = c.getVert (i + 1) := by
        simp [pC, p1, Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right (by omega : i + 1 ≤ m)]
      rw [← h1, ← h2, ← walk_edges_getElem pC i (by omega)]
      exact List.getElem_mem _
    · right
      let q := q1.copy hmb rfl
      have hq_len : q.length = c.length - m := by simp [q, q1, Walk.length_copy, Walk.drop_length]
      have h1 : q.getVert (i - m) = c.getVert i := by
        simp [q, q1, Walk.getVert_copy, Walk.drop_getVert, show m + (i - m) = i by omega]
      have h2 : q.getVert (i - m + 1) = c.getVert (i + 1) := by
        simp [q, q1, Walk.getVert_copy, Walk.drop_getVert, show m + (i - m + 1) = i + 1 by omega]
      have hmem_q : s(c.getVert i, c.getVert (i + 1)) ∈ q.edges := by
        rw [← h1, ← h2, ← walk_edges_getElem q (i - m) (by omega)]
        exact List.getElem_mem _
      rw [show pD.edges = q.edges.reverse from Walk.edges_reverse q, List.mem_reverse]
      exact hmem_q
  exact ⟨pC, pD, hpC_path, hpD_path, by omega, by omega, by omega, hpC_in, hpD_in, hedges⟩

/-- Orient any cycle `cy` visiting `a` and avoiding `s(a, b)` (at a degree-3 vertex `a` with neighbors
`{b, xC, xD}`) into a cycle starting at `a`, stepping first to `xC ∈ C` and ending from `xD ∈ D`. -/
theorem orient_cycle_at_bad_vertex {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b) (hdeg_a : G.degree a = 3)
    {C D : Set V} (hbC : b ∉ C) (hbD : b ∉ D) (hdisj : Disjoint C D)
    {xC xD : V} (hxC_mem : xC ∈ C) (hxD_mem : xD ∈ D)
    (hxC_adj : G.Adj a xC) (hxD_adj : G.Adj a xD)
    {w : V} (cy : G.Walk w w) (hcy : cy.IsCycle) (ha_supp : a ∈ cy.support)
    (hnoab : s(a, b) ∉ cy.edges) :
    ∃ cy2 : G.Walk a a, cy2.IsCycle ∧ cy2.length = cy.length ∧
      cy2.getVert 1 ∈ C ∧ cy2.getVert (cy2.length - 1) ∈ D ∧
      ∀ e, e ∈ cy.edges → e ∈ cy2.edges := by
  have hbxC : b ≠ xC := fun h => hbC (h ▸ hxC_mem)
  have hbxD : b ≠ xD := fun h => hbD (h ▸ hxD_mem)
  have hxCD : xC ≠ xD := fun h => Set.disjoint_left.mp hdisj hxC_mem (h ▸ hxD_mem)
  let cy1 : G.Walk a a := cy.rotate a ha_supp
  have hcy1 : cy1.IsCycle := hcy.rotate ha_supp
  have hcy1_len : cy1.length = cy.length := Walk.length_rotate cy a ha_supp
  have hcy1_edges : ∀ e, e ∈ cy1.edges ↔ e ∈ cy.edges := fun e =>
    (Walk.rotate_edges cy a ha_supp).mem_iff
  have hnoab1 : s(a, b) ∉ cy1.edges := fun h => hnoab ((hcy1_edges _).mp h)
  have hlen3 : 3 ≤ cy1.length := hcy1.three_le_length
  have h1_adj : G.Adj a (cy1.getVert 1) := by
    simpa [Walk.getVert_zero] using cy1.adj_getVert_succ (i := 0) (by omega)
  have hlast_adj : G.Adj a (cy1.getVert (cy1.length - 1)) := by
    have h := cy1.adj_getVert_succ (i := cy1.length - 1) (by omega)
    have h1 : cy1.length - 1 + 1 = cy1.length := by omega
    rw [h1, Walk.getVert_length] at h
    exact h.symm
  have h1_ne_b : cy1.getVert 1 ≠ b := by
    intro h
    apply hnoab1
    have he := walk_edges_getElem cy1 0 (by omega)
    have hmem : cy1.edges[0]'(by rw [Walk.length_edges]; omega) ∈ cy1.edges := List.getElem_mem _
    rw [he, Walk.getVert_zero, h] at hmem
    exact hmem
  have hlast_ne_b : cy1.getVert (cy1.length - 1) ≠ b := by
    intro h
    apply hnoab1
    have he := walk_edges_getElem cy1 (cy1.length - 1) (by omega)
    have hmem : cy1.edges[cy1.length - 1]'(by rw [Walk.length_edges]; omega) ∈ cy1.edges :=
      List.getElem_mem _
    have hidx : cy1.length - 1 + 1 = cy1.length := by omega
    rw [he, hidx, Walk.getVert_length, h, Sym2.eq_swap] at hmem
    exact hmem
  have h1_ne_last : cy1.getVert 1 ≠ cy1.getVert (cy1.length - 1) := by
    intro heq
    have := cycle_getVert_inj cy1 hcy1 1 (cy1.length - 1) (by omega) (by omega) (by omega) (by omega) heq
    omega
  have hN := degree_three_neighbors hdeg_a hab hxC_adj hxD_adj hbxC hbxD hxCD
  have h1_cd : cy1.getVert 1 = xC ∨ cy1.getVert 1 = xD := (hN _ h1_adj).resolve_left h1_ne_b
  have hlast_cd : cy1.getVert (cy1.length - 1) = xC ∨ cy1.getVert (cy1.length - 1) = xD :=
    (hN _ hlast_adj).resolve_left hlast_ne_b
  rcases h1_cd with h1C | h1D
  · rcases hlast_cd with hlC | hlD
    · exact (h1_ne_last (h1C.trans hlC.symm)).elim
    · exact ⟨cy1, hcy1, hcy1_len, h1C ▸ hxC_mem, hlD ▸ hxD_mem, fun e he => (hcy1_edges e).mpr he⟩
  · rcases hlast_cd with hlC | hlD
    · refine ⟨cy1.reverse, hcy1.reverse, by rw [Walk.length_reverse, hcy1_len], ?_, ?_, ?_⟩
      · have hrev : cy1.reverse.getVert 1 = cy1.getVert (cy1.length - 1) := by
          rw [Walk.getVert_eq_support_getElem _ (by rw [Walk.length_reverse]; omega),
              Walk.getVert_eq_support_getElem _ (by omega)]
          simp only [Walk.support_reverse, List.getElem_reverse, Walk.length_support]
          simp
        rw [hrev]; exact hlC ▸ hxC_mem
      · have hrev : cy1.reverse.getVert (cy1.reverse.length - 1) = cy1.getVert 1 := by
          rw [Walk.length_reverse,
              Walk.getVert_eq_support_getElem _ (by rw [Walk.length_reverse]; omega),
              Walk.getVert_eq_support_getElem _ (by omega)]
          simp only [Walk.support_reverse, List.getElem_reverse, Walk.length_support]
          congr 1; omega
        rw [hrev]; exact h1D ▸ hxD_mem
      · intro e he
        rw [Walk.edges_reverse, List.mem_reverse]
        exact (hcy1_edges e).mpr he
    · exact (h1_ne_last (h1D.trans hlD.symm)).elim

/-- Every bad edge `(a, b)` with complementary banks `C, D` admits a cross-covering cycle:
`a-b` paths `pC` in `C` and `pD` in `D` of lengths `≥ 5` summing to `2^k + 1` (`4 ≤ k`). -/
theorem exists_cross_covering_paths {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b)
    (hdeg_a : G.degree a = 3)
    (huniq_bad : ∀ c, (G.Adj a c ∧ ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, c) ∈ cy.edges) → b = c)
    (noDyadic : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w), 2 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k)
    (uncov_ab : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, b) ∈ cy.edges)
    {C D : Set V}
    (hCbd : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b)
    (hDbd : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∨ y = a ∨ y = b)
    (hbC : b ∉ C) (hbD : b ∉ D) (hdisj : Disjoint C D)
    {xC xD : V} (hxC_mem : xC ∈ C) (hxD_mem : xD ∈ D)
    (hxC_adj : G.Adj a xC) (hxD_adj : G.Adj a xD) :
    ∃ (k : ℕ) (pC pD : G.Walk a b),
      4 ≤ k ∧ pC.IsPath ∧ pD.IsPath ∧ 5 ≤ pC.length ∧ 5 ≤ pD.length ∧
      pC.length + pD.length = 2 ^ k + 1 ∧
      (∀ z ∈ pC.support, z ≠ a → z ≠ b → z ∈ C) ∧
      (∀ z ∈ pD.support, z ≠ a → z ≠ b → z ∈ D) := by
  have hbxC : b ≠ xC := fun h => hbC (h ▸ hxC_mem)
  have hcov_axC : ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, xC) ∈ cy.edges := by
    by_contra hnot
    exact hbxC (huniq_bad xC ⟨hxC_adj, hnot⟩)
  obtain ⟨k, w, cy, hk1, hcy, hcylen, hmem_e⟩ := hcov_axC
  have ha_supp : a ∈ cy.support := Walk.fst_mem_support_of_mem_edges cy hmem_e
  have hnoab : s(a, b) ∉ cy.edges := fun h => uncov_ab ⟨k, w, cy, hk1, hcy, hcylen, h⟩
  obtain ⟨cy2, hcy2, hcy2_len, hfC, hlD, _⟩ :=
    orient_cycle_at_bad_vertex hab hdeg_a hbC hbD hdisj hxC_mem hxD_mem hxC_adj hxD_adj cy hcy ha_supp hnoab
  obtain ⟨pC, pD, hpC, hpD, hpC2, hpD2, hsum, hpCin, hpDin, _⟩ :=
    split_cycle_at_ab hCbd hDbd hbC hbD hdisj cy2 hcy2 hfC hlD
  have hpC5 : 5 ≤ pC.length := (markedDetourAvoids hab noDyadic uncov_ab pC hpC hpC2).2.2
  have hpD5 : 5 ≤ pD.length := (markedDetourAvoids hab noDyadic uncov_ab pD hpD hpD2).2.2
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hk_le3 : k ≤ 3 := by omega
    have hpow : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk_le3
    omega
  exact ⟨k, pC, pD, hk4, hpC, hpD, hpC5, hpD5, hsum.trans (hcy2_len.trans hcylen), hpCin, hpDin⟩

/-- At any bad edge `(a, b)` with complementary banks `C, D`, it is IMPOSSIBLE for both `C` and `D`
to be bipartite! -/
theorem not_both_banks_bipartite {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b)
    (hdeg_a : G.degree a = 3)
    (huniq_bad : ∀ c, (G.Adj a c ∧ ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, c) ∈ cy.edges) → b = c)
    (noDyadic : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w), 2 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k)
    (uncov_ab : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, b) ∈ cy.edges)
    {C D : Set V}
    (hCbd : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b)
    (hDbd : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∨ y = a ∨ y = b)
    (hbC : b ∉ C) (hbD : b ∉ D) (hdisj : Disjoint C D)
    {xC yC : C} (hxC : G.Adj a xC.val) (huxC : ∀ z : C, G.Adj a z.val → z = xC)
    (huyC : ∀ z : C, G.Adj b z.val → z = yC)
    {xD yD : D} (hxD : G.Adj a xD.val) (huxD : ∀ z : D, G.Adj a z.val → z = xD)
    (huyD : ∀ z : D, G.Adj b z.val → z = yD)
    (hCodd : ∃ (j : ℕ) (r : G.Walk a b), 2 ≤ j ∧ r.IsPath ∧ r.length = 2 ^ j + 1 ∧
      ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∈ C)
    (hDodd : ∃ (j : ℕ) (r : G.Walk a b), 2 ≤ j ∧ r.IsPath ∧ r.length = 2 ^ j + 1 ∧
      ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∈ D)
    (hbipC : (G.induce C).Colorable 2) (hbipD : (G.induce D).Colorable 2) : False := by
  obtain ⟨k, pC, pD, hk4, hpC, hpD, hpC5, hpD5, hsum, hpCin, hpDin⟩ :=
    exists_cross_covering_paths hab hdeg_a huniq_bad noDyadic uncov_ab
      hCbd hDbd hbC hbD hdisj xC.property xD.property hxC hxD
  obtain ⟨jC, rC, hjC, hrC, hrClen, hrCin⟩ := hCodd
  obtain ⟨jD, rD, hjD, hrD, hrDlen, hrDin⟩ := hDodd
  have hpowC : 4 ≤ 2 ^ jC := Nat.pow_le_pow_right (by decide : 0 < 2) hjC
  have hpowD : 4 ≤ 2 ^ jD := Nat.pow_le_pow_right (by decide : 0 < 2) hjD
  have hparC := bipartiteSideParity C huxC huyC hbipC rC pC hrC (by omega) hrCin hpC (by omega) hpCin
  have hparD := bipartiteSideParity D huxD huyD hbipD rD pD hrD (by omega) hrDin hpD (by omega) hpDin
  have hevC : ¬ Even rC.length := by
    rw [hrClen, Nat.even_add_one, not_not]
    exact even_two.pow_of_ne_zero (by omega)
  have hevD : ¬ Even rD.length := by
    rw [hrDlen, Nat.even_add_one, not_not]
    exact even_two.pow_of_ne_zero (by omega)
  have hneC : ¬ Even pC.length := fun h => hevC (hparC.mpr h)
  have hneD : ¬ Even pD.length := fun h => hevD (hparD.mpr h)
  have hsum_even : Even (pC.length + pD.length) := by
    rw [Nat.even_add]
    exact iff_of_false hneC hneD
  have hpow_even : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
  rw [hsum, Nat.even_add_one] at hsum_even
  exact hsum_even hpow_even

/-- Choose a bad edge `(a, b)` and complementary banks `C, D` minimizing `C.ncard`.
Then `C.ncard ≤ D.ncard` and NO bad edge has any endpoint in `C`! -/
theorem exists_minimal_bank_all_covered {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hexBad : ∃ a b : V, G.Adj a b ∧ ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges)
    (hports : ∀ a b : V, (G.Adj a b ∧ ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
      G.degree a = 3 ∧
      (∀ c, (G.Adj a c ∧ ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
        1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, c) ∈ cy.edges) → b = c) ∧
      ∃ S : Set V, a ∈ S ∧ b ∈ S ∧ (∃ x ∈ S, x ≠ a ∧ x ≠ b) ∧ (∃ y : V, y ∉ S) ∧
        ∀ x ∈ S, x ≠ a → x ≠ b → ∀ y ∉ S, ¬ G.Adj x y)
    (hbanks_conn : ∀ a b : V, (G.Adj a b ∧ ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
      ∀ C : Set V, (C.Nonempty ∧ a ∉ C ∧ b ∉ C ∧ C.ncard + 2 < Fintype.card V ∧
        ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b) →
      (G.induce C).Connected ∧ (∃! x : C, G.Adj a x.val) ∧ (∃! y : C, G.Adj b y.val)) :
    let bad := fun a b : V => G.Adj a b ∧ ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges
    let bank := fun (a b : V) (C : Set V) => C.Nonempty ∧ a ∉ C ∧ b ∉ C ∧
      C.ncard + 2 < Fintype.card V ∧ ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b
    ∃ (a b : V) (C D : Set V),
      bad a b ∧ bank a b C ∧ bank a b D ∧ Disjoint C D ∧
      (∀ v : V, v ∈ C ∨ v ∈ D ∨ v = a ∨ v = b) ∧
      C.ncard + D.ncard + 2 = Fintype.card V ∧
      C.ncard ≤ D.ncard ∧
      ∀ u ∈ C, ∀ v : V, ¬ bad u v := by
  intro bad bank
  have hex_pair : ∃ m : ℕ, ∃ (a b : V) (C D : Set V),
      bad a b ∧ bank a b C ∧ bank a b D ∧ Disjoint C D ∧
      (∀ v : V, v ∈ C ∨ v ∈ D ∨ v = a ∨ v = b) ∧
      C.ncard + D.ncard + 2 = Fintype.card V ∧ C.ncard = m := by
    obtain ⟨a, b, hab⟩ := hexBad
    obtain ⟨_, _, S, haS, hbS, hCne, hDne, hsep⟩ := hports a b hab
    obtain ⟨hC, hD, hdisj, hcov, hcard⟩ := two_bank_partition hab.1 S haS hbS hCne hDne hsep
    exact ⟨_, a, b, _, _, hab, hC, hD, hdisj, hcov, hcard, rfl⟩
  let m0 := Nat.find hex_pair
  have hm0 := Nat.find_spec hex_pair
  obtain ⟨a, b, C, D, hab, hC, hD, hdisj, hcov, hcard, hCm⟩ := hm0
  have hmin : ∀ (u v : V) (C' D' : Set V),
      bad u v → bank u v C' → bank u v D' → Disjoint C' D' →
      (∀ w : V, w ∈ C' ∨ w ∈ D' ∨ w = u ∨ w = v) →
      C'.ncard + D'.ncard + 2 = Fintype.card V → m0 ≤ C'.ncard :=
    fun u v C' D' huv hC' hD' hd' hcov' hcard' =>
      Nat.find_min' hex_pair ⟨u, v, C', D', huv, hC', hD', hd', hcov', hcard', rfl⟩
  have hCD_le : C.ncard ≤ D.ncard := by
    have := hmin a b D C hab hD hC hdisj.symm
      (fun w => by rcases hcov w with h | h | h | h <;> tauto) (by omega)
    omega
  refine ⟨a, b, C, D, hab, hC, hD, hdisj, hcov, hcard, hCD_le, ?_⟩
  intro u huC v huv
  have hua : u ≠ a := fun h => hC.2.1 (h ▸ huC)
  have hub : u ≠ b := fun h => hC.2.2.1 (h ▸ huC)
  have hva : v ≠ a := by
    intro h; subst h
    have := (hports v b hab).2.1 u (bad_symm huv)
    exact hub this.symm
  have hvb : v ≠ b := by
    intro h; subst h
    have := (hports v a (bad_symm hab)).2.1 u (bad_symm huv)
    exact hua this.symm
  have hvC : v ∈ C := by
    rcases hC.2.2.2.2 u huC v huv.1 with h | h | h
    · exact h
    · exact (hva h).elim
    · exact (hvb h).elim
  obtain ⟨_, _, S', huS', hvS', hC'ne, hD'ne, hsep'⟩ := hports u v huv
  let C' : Set V := {x | x ∈ S' ∧ x ≠ u ∧ x ≠ v}
  let D' : Set V := {y | y ∉ S'}
  obtain ⟨hC', hD', hdisj', hcov', hcard'⟩ :
      bank u v C' ∧ bank u v D' ∧ Disjoint C' D' ∧
      (∀ w : V, w ∈ C' ∨ w ∈ D' ∨ w = u ∨ w = v) ∧
      C'.ncard + D'.ncard + 2 = Fintype.card V :=
    two_bank_partition huv.1 S' huS' hvS' hC'ne hD'ne hsep'
  let E : Set V := insert a (insert b D)
  have hE_disj_uv : u ∉ E ∧ v ∉ E := by
    constructor
    · intro hm
      simp only [E, Set.mem_insert_iff] at hm
      rcases hm with rfl | rfl | huD
      · exact hua rfl
      · exact hub rfl
      · exact Set.disjoint_left.mp hdisj huC huD
    · intro hm
      simp only [E, Set.mem_insert_iff] at hm
      rcases hm with rfl | rfl | hvD
      · exact hva rfl
      · exact hvb rfl
      · exact Set.disjoint_left.mp hdisj hvC hvD
  obtain ⟨hDconn, ⟨xD, hxD, _⟩, _⟩ := hbanks_conn a b hab D hD
  have hE_reach : ∀ w ∈ E, (a ∈ C' → w ∈ C') ∧ (a ∈ D' → w ∈ D') := by
    have hstep_C' : ∀ {p q : V}, p ∈ E → q ∈ E → G.Adj p q → p ∈ C' → q ∈ C' := by
      intro p q _ hqE hpq hpC'
      rcases hC'.2.2.2.2 p hpC' q hpq with h | rfl | rfl
      · exact h
      · exact (hE_disj_uv.1 hqE).elim
      · exact (hE_disj_uv.2 hqE).elim
    have hstep_D' : ∀ {p q : V}, p ∈ E → q ∈ E → G.Adj p q → p ∈ D' → q ∈ D' := by
      intro p q _ hqE hpq hpD'
      rcases hD'.2.2.2.2 p hpD' q hpq with h | rfl | rfl
      · exact h
      · exact (hE_disj_uv.1 hqE).elim
      · exact (hE_disj_uv.2 hqE).elim
    have hwalk_C' : ∀ {p q : D} (w : (G.induce D).Walk p q), p.val ∈ C' → q.val ∈ C' := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p r q hadj _ ih =>
        intro hpC'
        exact ih (hstep_C' (Or.inr (Or.inr p.property)) (Or.inr (Or.inr r.property)) hadj hpC')
    have hwalk_D' : ∀ {p q : D} (w : (G.induce D).Walk p q), p.val ∈ D' → q.val ∈ D' := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p r q hadj _ ih =>
        intro hpD'
        exact ih (hstep_D' (Or.inr (Or.inr p.property)) (Or.inr (Or.inr r.property)) hadj hpD')
    intro w hw
    simp only [E, Set.mem_insert_iff] at hw
    rcases hw with rfl | rfl | hwD
    · exact ⟨id, id⟩
    · exact ⟨fun haC' => hstep_C' (Or.inl rfl) (Or.inr (Or.inl rfl)) hab.1 haC',
             fun haD' => hstep_D' (Or.inl rfl) (Or.inr (Or.inl rfl)) hab.1 haD'⟩
    · obtain ⟨wk⟩ := hDconn xD ⟨w, hwD⟩
      exact ⟨fun haC' => hwalk_C' wk (hstep_C' (Or.inl rfl) (Or.inr (Or.inr xD.property)) hxD haC'),
             fun haD' => hwalk_D' wk (hstep_D' (Or.inl rfl) (Or.inr (Or.inr xD.property)) hxD haD')⟩
  have ha_side : a ∈ C' ∨ a ∈ D' := by
    rcases hcov' a with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hua h.symm).elim
    · exact (hva h.symm).elim
  rcases ha_side with haC' | haD'
  · have hD'_sub : D' ⊆ C \ {u, v} := by
      intro w hwD'
      have hwu : w ≠ u := fun h => hD'.2.1 (h ▸ hwD')
      have hwv : w ≠ v := fun h => hD'.2.2.1 (h ▸ hwD')
      have hw_notE : w ∉ E := fun hm =>
        Set.disjoint_left.mp hdisj' ((hE_reach w hm).1 haC') hwD'
      have hwC : w ∈ C := by
        rcases hcov w with h | h | rfl | rfl
        · exact h
        · exact (hw_notE (Or.inr (Or.inr h))).elim
        · exact (hw_notE (Or.inl rfl)).elim
        · exact (hw_notE (Or.inr (Or.inl rfl))).elim
      exact ⟨hwC, by simp [hwu, hwv]⟩
    have hle := Set.ncard_le_ncard hD'_sub (Set.toFinite _)
    have hsub_card : (C \ {u, v}).ncard + 2 = C.ncard := by
      have hpair : ({u, v} : Set V) ⊆ C := Set.pair_subset huC hvC
      have hsp := Set.ncard_sdiff_add_ncard_of_subset hpair (Set.toFinite C)
      rw [Set.ncard_pair huv.1.ne] at hsp
      exact hsp
    have hmin_D' := hmin u v D' C' huv hD' hC' hdisj'.symm
      (fun w => by rcases hcov' w with h | h | h | h <;> tauto) (by omega)
    omega
  · have hC'_sub : C' ⊆ C \ {u, v} := by
      intro w hwC'
      have hwu : w ≠ u := fun h => hC'.2.1 (h ▸ hwC')
      have hwv : w ≠ v := fun h => hC'.2.2.1 (h ▸ hwC')
      have hw_notE : w ∉ E := fun hm =>
        Set.disjoint_left.mp hdisj' hwC' ((hE_reach w hm).2 haD')
      have hwC : w ∈ C := by
        rcases hcov w with h | h | rfl | rfl
        · exact h
        · exact (hw_notE (Or.inr (Or.inr h))).elim
        · exact (hw_notE (Or.inl rfl)).elim
        · exact (hw_notE (Or.inr (Or.inl rfl))).elim
      exact ⟨hwC, by simp [hwu, hwv]⟩
    have hle := Set.ncard_le_ncard hC'_sub (Set.toFinite _)
    have hsub_card : (C \ {u, v}).ncard + 2 = C.ncard := by
      have hpair : ({u, v} : Set V) ⊆ C := Set.pair_subset huC hvC
      have hsp := Set.ncard_sdiff_add_ncard_of_subset hpair (Set.toFinite C)
      rw [Set.ncard_pair huv.1.ne] at hsp
      exact hsp
    have hmin_C' := hmin u v C' D' huv hC' hD' hdisj' hcov' hcard'
    omega

/-- In a bipartite graph, every closed walk has even length. -/
theorem even_length_of_cycle_of_colorable {W : Type*} {H : SimpleGraph W}
    (hbip : H.Colorable 2) {w : W} (c : H.Walk w w) : Even c.length := by
  let χ : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv hbip.some
  have aux : ∀ {u v : W} (p : H.Walk u v), Even p.length ↔ χ u = χ v := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u x v hadj rest ih =>
      have hne : χ u ≠ χ x := χ.valid hadj
      simp only [Walk.length_cons, Nat.even_add_one, ih]
      cases hu : χ u <;> cases hx : χ x <;> cases hv : χ v <;> simp_all
  exact (aux c).mpr rfl

/-- If a minimal bank `C` (all edges incident to `C` covered) is bipartite, then EVERY edge
inside `G[C]` lies on an odd `a-b` path inside `C` paired with an even `a-b` path in `D`
summing to `2^k + 1` (`4 ≤ k`). -/
theorem minimal_bipartite_bank_edge_covered {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    (hdeg_a : G.degree a = 3)
    (noDyadic : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w), 2 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k)
    (uncov_ab : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, b) ∈ cy.edges)
    {C D : Set V}
    (hCbd : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b)
    (hDbd : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∨ y = a ∨ y = b)
    (haC : a ∉ C) (hbC : b ∉ C) (hbD : b ∉ D) (hdisj : Disjoint C D)
    {xC yC : C} (hxC : G.Adj a xC.val) (huxC : ∀ z : C, G.Adj a z.val → z = xC)
    (huyC : ∀ z : C, G.Adj b z.val → z = yC)
    {xD : D} (hxD : G.Adj a xD.val)
    (hCodd : ∃ (j : ℕ) (r : G.Walk a b), 2 ≤ j ∧ r.IsPath ∧ r.length = 2 ^ j + 1 ∧
      ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∈ C)
    (hbipC : (G.induce C).Colorable 2)
    (hnoBadC : ∀ u ∈ C, ∀ v : V, ¬ (G.Adj u v ∧ ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(u, v) ∈ cy.edges))
    {u v : V} (huC : u ∈ C) (_hvC : v ∈ C) (huv : G.Adj u v) :
    ∃ (k : ℕ) (pC pD : G.Walk a b),
      4 ≤ k ∧ pC.IsPath ∧ pD.IsPath ∧ 5 ≤ pC.length ∧ 5 ≤ pD.length ∧
      pC.length + pD.length = 2 ^ k + 1 ∧
      s(u, v) ∈ pC.edges ∧ Odd pC.length ∧ Even pD.length ∧
      (∀ z ∈ pC.support, z ≠ a → z ≠ b → z ∈ C) ∧
      (∀ z ∈ pD.support, z ≠ a → z ≠ b → z ∈ D) := by
  have hcov_uv : ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(u, v) ∈ cy.edges := by
    by_contra hnot
    exact hnoBadC u huC v ⟨huv, hnot⟩
  obtain ⟨k, w, cy, hk1, hcy, hcylen, he_in⟩ := hcov_uv
  have hcy_odd : ¬ Even cy.length := by
    rw [hcylen, Nat.even_add_one, not_not]
    exact even_two.pow_of_ne_zero (by omega)
  have hnot_allC : ∃ z ∈ cy.support, z ∉ C := by
    by_contra hall
    push Not at hall
    have hlift_cyc : ∀ {p q : V} (wk : G.Walk p q) (hp : p ∈ C) (hq : q ∈ C),
        (∀ z ∈ wk.support, z ∈ C) → ∃ wk' : (G.induce C).Walk ⟨p, hp⟩ ⟨q, hq⟩, wk'.length = wk.length := by
      intro p q wk
      induction wk with
      | nil => intro hp hq _; exact ⟨Walk.nil, rfl⟩
      | @cons p r q hadj rest ih =>
        intro hp hq h
        have hrC : r ∈ C := h r (by simp [Walk.start_mem_support])
        obtain ⟨wk', hlen'⟩ := ih hrC hq (fun z hz => h z (List.mem_cons_of_mem p hz))
        exact ⟨Walk.cons (show (G.induce C).Adj ⟨p, hp⟩ ⟨r, hrC⟩ from hadj) wk', by simp [hlen']⟩
    have hwC : w ∈ C := hall w cy.start_mem_support
    obtain ⟨cy', hlen'⟩ := hlift_cyc cy hwC hwC hall
    exact hcy_odd (hlen' ▸ even_length_of_cycle_of_colorable hbipC cy')
  have hu_supp : u ∈ cy.support := Walk.fst_mem_support_of_mem_edges cy he_in
  have ha_in_cy : a ∈ cy.support := by
    by_contra hnoa
    have hb_in : b ∈ cy.support := by
      by_contra hnob
      let cyu := cy.rotate u hu_supp
      obtain ⟨z, hz_s, hz_nC⟩ := hnot_allC
      have hmem_rot : ∀ x, x ∈ cyu.support ↔ x ∈ cy.support := fun x =>
        Walk.mem_support_rotate_iff cy u hu_supp
      have hz_u : z ∈ cyu.support := (hmem_rot z).mpr hz_s
      have hno_u : ∀ x ∈ cyu.support, x ≠ a ∧ x ≠ b := fun x hx =>
        ⟨fun h => hnoa (h ▸ (hmem_rot x).mp hx), fun h => hnob (h ▸ (hmem_rot x).mp hx)⟩
      exact hz_nC (walk_stays_in_bank hCbd cyu huC hno_u z hz_u)
    -- Rotate `cy` to `b`: every interior vertex `1..len-1` avoids `{a, b}`, and `u ∈ C` is one of them,
    -- so ALL interior vertices (including BOTH `getVert 1` and `getVert (len-1)`) lie in `C`!
    let cyb := cy.rotate b hb_in
    have hcyb : cyb.IsCycle := hcy.rotate hb_in
    have hlen3 : 3 ≤ cyb.length := hcyb.three_le_length
    have hmem_b : ∀ x, x ∈ cyb.support ↔ x ∈ cy.support := fun x =>
      Walk.mem_support_rotate_iff cy b hb_in
    have hne_ab : ∀ i, 1 ≤ i → i < cyb.length → cyb.getVert i ≠ a ∧ cyb.getVert i ≠ b := by
      intro i hi1 hi2
      refine ⟨fun h => hnoa ((hmem_b a).mp (h ▸ cyb.getVert_mem_support i)), fun h => ?_⟩
      have := cycle_getVert_inj cyb hcyb i cyb.length hi1 (by omega) (by omega) le_rfl
        (h.trans cyb.getVert_length.symm)
      omega
    obtain ⟨iu, hiu_eq, hiu_le⟩ := Walk.mem_support_iff_exists_getVert.mp ((hmem_b u).mpr hu_supp)
    have hiu_pos : 1 ≤ iu ∧ iu < cyb.length := by
      constructor
      · by_contra h0
        have : iu = 0 := by omega
        subst this
        exact hbC ((cyb.getVert_zero.symm.trans hiu_eq) ▸ huC)
      · by_contra hge
        have : iu = cyb.length := by omega
        subst this
        exact hbC ((cyb.getVert_length.symm.trans hiu_eq) ▸ huC)
    -- Walk up from iu to cyb.length - 1, and down from iu to 1: all lie in C!
    have hup : ∀ i, iu ≤ i → i < cyb.length → cyb.getVert i ∈ C := by
      intro i hi1 hi2
      have aux : ∀ d, iu + d < cyb.length → cyb.getVert (iu + d) ∈ C := by
        intro d
        induction d with
        | zero => intro _; simpa [hiu_eq] using huC
        | succ d ih =>
          intro hlt
          have hprev := ih (by omega)
          have hadj := cyb.adj_getVert_succ (i := iu + d) (by omega)
          have hab' := hne_ab (iu + d + 1) (by omega) (by omega)
          rcases hCbd _ hprev _ hadj with h | h | h
          · exact h
          · exact (hab'.1 h).elim
          · exact (hab'.2 h).elim
      have h1 := aux (i - iu) (by omega)
      have h2 : iu + (i - iu) = i := by omega
      rwa [h2] at h1
    have hdown : ∀ i, 1 ≤ i → i ≤ iu → cyb.getVert i ∈ C := by
      intro i hi1 hi2
      have aux : ∀ d, 1 ≤ iu - d → cyb.getVert (iu - d) ∈ C := by
        intro d
        induction d with
        | zero => intro _; simpa [hiu_eq] using huC
        | succ d ih =>
          intro hge
          have hprev := ih (by omega)
          have hadj : G.Adj (cyb.getVert (iu - (d + 1))) (cyb.getVert (iu - d)) := by
            have h := cyb.adj_getVert_succ (i := iu - (d + 1)) (by omega)
            have heq : iu - (d + 1) + 1 = iu - d := by omega
            rwa [heq] at h
          have hab' := hne_ab (iu - (d + 1)) (by omega) (by omega)
          rcases hCbd _ hprev _ hadj.symm with h | h | h
          · exact h
          · exact (hab'.1 h).elim
          · exact (hab'.2 h).elim
      have h1 := aux (iu - i) (by omega)
      have h2 : iu - (iu - i) = i := by omega
      rwa [h2] at h1
    have h1C : cyb.getVert 1 ∈ C := hdown 1 le_rfl hiu_pos.1
    have hlastC : cyb.getVert (cyb.length - 1) ∈ C := hup (cyb.length - 1) (by omega) (by omega)
    have h1_adj : G.Adj b (cyb.getVert 1) := by
      simpa [Walk.getVert_zero] using cyb.adj_getVert_succ (i := 0) (by omega)
    have hlast_adj : G.Adj b (cyb.getVert (cyb.length - 1)) := by
      have h := cyb.adj_getVert_succ (i := cyb.length - 1) (by omega)
      have heq : cyb.length - 1 + 1 = cyb.length := by omega
      rw [heq, Walk.getVert_length] at h
      exact h.symm
    have heq1 : (⟨cyb.getVert 1, h1C⟩ : C) = yC := huyC _ h1_adj
    have heq2 : (⟨cyb.getVert (cyb.length - 1), hlastC⟩ : C) = yC := huyC _ hlast_adj
    have hsame : cyb.getVert 1 = cyb.getVert (cyb.length - 1) :=
      (congrArg Subtype.val heq1).trans (congrArg Subtype.val heq2).symm
    have := cycle_getVert_inj cyb hcyb 1 (cyb.length - 1) (by omega) (by omega) (by omega) (by omega) hsame
    omega
  have hnoab : s(a, b) ∉ cy.edges := fun h => uncov_ab ⟨k, w, cy, hk1, hcy, hcylen, h⟩
  obtain ⟨cy2, hcy2, hcy2_len, hfC, hlD, hedges2⟩ :=
    orient_cycle_at_bad_vertex hab hdeg_a hbC hbD hdisj xC.property xD.property hxC hxD cy hcy ha_in_cy hnoab
  obtain ⟨pC, pD, hpC, hpD, hpC2, hpD2, hsum, hpCin, hpDin, hsplit_e⟩ :=
    split_cycle_at_ab hCbd hDbd hbC hbD hdisj cy2 hcy2 hfC hlD
  have hpC5 : 5 ≤ pC.length := (markedDetourAvoids hab noDyadic uncov_ab pC hpC hpC2).2.2
  have hpD5 : 5 ≤ pD.length := (markedDetourAvoids hab noDyadic uncov_ab pD hpD hpD2).2.2
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hk_le3 : k ≤ 3 := by omega
    have hpow : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk_le3
    omega
  have he_in_pC : s(u, v) ∈ pC.edges := by
    rcases hsplit_e (s(u, v)) (hedges2 _ he_in) with h | hD_e
    · exact h
    · have hu_pD : u ∈ pD.support := Walk.fst_mem_support_of_mem_edges pD hD_e
      have hua : u ≠ a := fun h => haC (h ▸ huC)
      have hub : u ≠ b := fun h => hbC (h ▸ huC)
      exact (Set.disjoint_left.mp hdisj huC (hpDin u hu_pD hua hub)).elim
  obtain ⟨jC, rC, hjC, hrC, hrClen, hrCin⟩ := hCodd
  have hpowC : 4 ≤ 2 ^ jC := Nat.pow_le_pow_right (by decide : 0 < 2) hjC
  have hparC := bipartiteSideParity C huxC huyC hbipC rC pC hrC (by omega) hrCin hpC (by omega) hpCin
  have hrC_not_even : ¬ Even rC.length := by
    rw [hrClen, Nat.even_add_one, not_not]
    exact even_two.pow_of_ne_zero (by omega)
  have hpC_odd : Odd pC.length := Nat.not_even_iff_odd.mp (fun h => hrC_not_even (hparC.mpr h))
  have hpD_even : Even pD.length := by
    have hsum_eq : pC.length + pD.length = 2 ^ k + 1 := hsum.trans (hcy2_len.trans hcylen)
    have hpow_even : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨m1, hm1⟩ := hpC_odd
    obtain ⟨m2, hm2⟩ := hpow_even
    exact ⟨m2 - m1, by omega⟩
  exact ⟨k, pC, pD, hk4, hpC, hpD, hpC5, hpD5, hsum.trans (hcy2_len.trans hcylen),
    he_in_pC, hpC_odd, hpD_even, hpCin, hpDin⟩

/-- For ANY bipartite bank `C` of ANY bad edge `(a, b)`, `{x, y}` disconnects `C` into at least two
disjoint nonempty components `R₁, R₂`, and `x, y` have opposite colors in `G.induce C`, with every
`u ∈ R_i` having degree `≥ 3` inside `G.induce (insert x (insert y R_i))`! -/
theorem bipartite_bank_two_components {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    (hmin : 3 ≤ G.minDegree)
    (noDyadic : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w), 2 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k)
    (uncov_ab : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, b) ∈ cy.edges)
    {C : Set V} (haC : a ∉ C) (hbC : b ∉ C)
    (hCbd : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b)
    {x y : C} (hx : G.Adj a x.val) (hux : ∀ z : C, G.Adj a z.val → z = x)
    (hy : G.Adj b y.val) (huy : ∀ z : C, G.Adj b z.val → z = y)
    (hCodd : ∃ (j : ℕ) (r : G.Walk a b), 2 ≤ j ∧ r.IsPath ∧ r.length = 2 ^ j + 1 ∧
      ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∈ C)
    (hspec : (∃ (k : ℕ) (p : G.Walk a b), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k + 2 ∧
        ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ C) ∨
      (18 ≤ C.ncard ∧
        (∀ x' y' : C, G.Adj a x'.val → G.Adj b y'.val →
          ¬ (G.induce {i | i ∈ C ∧ i ≠ x'.val ∧ i ≠ y'.val}).Connected)))
    (hbipC : (G.induce C).Colorable 2) :
    ∃ (col : C → Bool) (R₁ R₂ : Set V),
      (∀ u v : C, G.Adj u.val v.val → col u ≠ col v) ∧
      col x ≠ col y ∧ x.val ≠ y.val ∧ ¬ G.Adj x.val y.val ∧
      R₁.Nonempty ∧ R₂.Nonempty ∧ Disjoint R₁ R₂ ∧
      R₁ ⊆ {i | i ∈ C ∧ i ≠ x.val ∧ i ≠ y.val} ∧
      R₂ ⊆ {i | i ∈ C ∧ i ≠ x.val ∧ i ≠ y.val} ∧
      (∀ R ∈ ({R₁, R₂} : Set (Set V)),
        (∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v = x.val ∨ v = y.val) ∧
        ∀ u : (insert x.val (insert y.val R) : Set V),
          u.val ≠ x.val → u.val ≠ y.val → 3 ≤ (G.induce (insert x.val (insert y.val R))).degree u) ∧
      R₁.ncard + R₂.ncard + 2 ≤ C.ncard := by
  obtain ⟨hxy_ne, hxy_nadj, _⟩ :=
    uncoveredPortsSeparated hab C haC hbC x.property y.property hx hy noDyadic uncov_ab
  obtain ⟨j, r, hj, hr, hrlen, hrin⟩ := hCodd
  have hpow : 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hr_odd : ¬ Even r.length := by
    rw [hrlen, Nat.even_add_one, not_not]
    exact even_two.pow_of_ne_zero (by omega)
  have h18_disc : 18 ≤ C.ncard ∧ ¬ (G.induce {i | i ∈ C ∧ i ≠ x.val ∧ i ≠ y.val}).Connected := by
    rcases hspec with ⟨k, p, hk, hp, hplen, hpin⟩ | ⟨h18, hdisc⟩
    · have hpk : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      have hpar := bipartiteSideParity C hux huy hbipC r p hr (by omega) hrin hp (by omega) hpin
      have hp_ev : Even p.length := by
        rw [hplen]
        exact (even_two.pow_of_ne_zero (by omega)).add even_two
      exact (hr_odd (hpar.mpr hp_ev)).elim
    · exact ⟨h18, hdisc x y hx hy⟩
  let col : C → Bool := (G.induce C).recolorOfEquiv finTwoEquiv hbipC.some
  have hcol : ∀ u v : C, G.Adj u.val v.val → col u ≠ col v := fun u v huv =>
    ((G.induce C).recolorOfEquiv finTwoEquiv hbipC.some).valid huv
  -- Show `col x ≠ col y` using the odd `a-b` path `r` (whose inner `x-y` segment has odd length)!
  have hcol_xy : col x ≠ col y := by
    -- Extract the interior `x-y` walk of `r`!
    have hlen_r : 5 ≤ r.length := by omega
    have hstep0 : G.Adj a (r.getVert 1) := by
      simpa [Walk.getVert_zero] using r.adj_getVert_succ (i := 0) (by omega)
    have h1_ne_a : r.getVert 1 ≠ a := hstep0.ne.symm
    have h1_ne_b : r.getVert 1 ≠ b := by
      intro h
      have := hr.getVert_injOn (show 1 ≤ r.length by omega) (show r.length ≤ r.length by omega)
        (h.trans r.getVert_length.symm)
      omega
    have h1C : r.getVert 1 ∈ C := hrin _ (r.getVert_mem_support 1) h1_ne_a h1_ne_b
    have h1x : r.getVert 1 = x.val := congrArg Subtype.val (hux ⟨_, h1C⟩ hstep0)
    have hstepLast : G.Adj b (r.getVert (r.length - 1)) := by
      have h := r.adj_getVert_succ (i := r.length - 1) (by omega)
      have heq : r.length - 1 + 1 = r.length := by omega
      rw [heq, Walk.getVert_length] at h
      exact h.symm
    have hlast_ne_b : r.getVert (r.length - 1) ≠ b := hstepLast.ne.symm
    have hlast_ne_a : r.getVert (r.length - 1) ≠ a := by
      intro h
      have := hr.getVert_injOn (by omega : r.length - 1 ≤ r.length) (Nat.zero_le _)
        (h.trans r.getVert_zero.symm)
      omega
    have hlastC : r.getVert (r.length - 1) ∈ C := hrin _ (r.getVert_mem_support _) hlast_ne_a hlast_ne_b
    have hlasty : r.getVert (r.length - 1) = y.val := congrArg Subtype.val (huy ⟨_, hlastC⟩ hstepLast)
    -- Parity along indices `1 .. r.length - 1`: `col ⟨r.getVert i, _⟩` flips at every step!
    have hmem_mid : ∀ i, 1 ≤ i → i ≤ r.length - 1 → r.getVert i ∈ C := by
      intro i hi1 hi2
      apply hrin _ (r.getVert_mem_support i)
      · intro h
        have := hr.getVert_injOn (by omega : i ≤ r.length) (Nat.zero_le _) (h.trans r.getVert_zero.symm)
        omega
      · intro h
        have := hr.getVert_injOn (show i ≤ r.length by omega) (show r.length ≤ r.length by omega)
          (h.trans r.getVert_length.symm)
        omega
    have hflip : ∀ d (hd : 1 + d ≤ r.length - 1),
        col ⟨r.getVert (1 + d), hmem_mid (1 + d) (by omega) hd⟩ =
          if Even d then col x else !col x := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [if_pos Even.zero]
        congr 1; exact Subtype.ext h1x
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hadj : G.Adj (r.getVert (1 + d)) (r.getVert (1 + d + 1)) :=
          r.adj_getVert_succ (i := 1 + d) (by omega)
        have hne := hcol ⟨r.getVert (1 + d), hmem_mid (1 + d) (by omega) (by omega)⟩
          ⟨r.getVert (1 + d + 1), hmem_mid (1 + d + 1) (by omega) hd⟩ hadj
        have hsub : (⟨r.getVert (1 + d + 1), hmem_mid (1 + d + 1) (by omega) hd⟩ : C) =
            ⟨r.getVert (1 + (d + 1)), hmem_mid (1 + (d + 1)) (by omega) hd⟩ :=
          Subtype.ext (congrArg r.getVert (Nat.add_assoc 1 d 1))
        rw [hprev, hsub] at hne
        by_cases hev : Even d
        · rw [if_pos hev] at hne
          have hne_ev : ¬ Even (d + 1) := by rw [Nat.even_add_one, not_not]; exact hev
          rw [if_neg hne_ev]
          cases hx : col x <;> cases h2 : col ⟨r.getVert (1 + (d + 1)), hmem_mid (1 + (d + 1)) (by omega) hd⟩ <;>
            simp only [hx, h2, Bool.not_false, Bool.not_true] at hne ⊢ <;> first | rfl | exact (hne rfl).elim
        · rw [if_neg hev] at hne
          have h_ev : Even (d + 1) := by rw [Nat.even_add_one]; exact hev
          rw [if_pos h_ev]
          cases hx : col x <;> cases h2 : col ⟨r.getVert (1 + (d + 1)), hmem_mid (1 + (d + 1)) (by omega) hd⟩ <;>
            simp only [hx, h2, Bool.not_false, Bool.not_true] at hne ⊢ <;> first | rfl | exact (hne rfl).elim
    have hfinal := hflip (r.length - 2) (by omega)
    have h1d : 1 + (r.length - 2) = r.length - 1 := by omega
    have hsub_eq : (⟨r.getVert (1 + (r.length - 2)), hmem_mid _ (by omega) (by omega)⟩ : C) = y :=
      Subtype.ext ((congrArg r.getVert h1d).trans hlasty)
    rw [hsub_eq] at hfinal
    have hnot_ev : ¬ Even (r.length - 2) := by
      intro hev
      apply hr_odd
      obtain ⟨t, ht⟩ := hev
      exact ⟨t + 1, by omega⟩
    rw [if_neg hnot_ev] at hfinal
    rw [hfinal]
    cases col x <;> decide
  let P : Set V := {i | i ∈ C ∧ i ≠ x.val ∧ i ≠ y.val}
  have hPbd : ∀ i ∈ P, ∀ j, G.Adj i j → j ∈ P ∨ j = x.val ∨ j = y.val := by
    intro i hi j hij
    rcases hCbd i hi.1 j hij with hjC | rfl | rfl
    · by_cases hjx : j = x.val
      · exact Or.inr (Or.inl hjx)
      · by_cases hjy : j = y.val
        · exact Or.inr (Or.inr hjy)
        · exact Or.inl ⟨hjC, hjx, hjy⟩
    · exact (hi.2.1 (congrArg Subtype.val (hux ⟨i, hi.1⟩ hij.symm))).elim
    · exact (hi.2.2 (congrArg Subtype.val (huy ⟨i, hi.1⟩ hij.symm))).elim
  have hPne : P.Nonempty := by
    by_contra hemp
    have hsub : C ⊆ {x.val, y.val} := by
      intro z hz
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact hemp ⟨z, hz, hnot⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_insert_le x.val ({y.val} : Set V)
    rw [Set.ncard_singleton] at h2
    omega
  obtain ⟨R₁, hR₁ne, hR₁P, hR₁conn, hR₁bd⟩ := chooseConnectedRegion G P hPne hPbd
  have hrest_ne : (P \ R₁).Nonempty := by
    by_contra hemp
    have heq : R₁ = P := Set.Subset.antisymm hR₁P fun z hz => by
      by_contra hnot; exact hemp ⟨z, hz, hnot⟩
    exact h18_disc.2 (by dsimp only [P] at heq; rwa [← heq])
  obtain ⟨R₂, hR₂ne, hR₂rest, _, hR₂bd⟩ := chooseConnectedRegion G (P \ R₁) hrest_ne (by
    intro i hi j hij
    rcases hPbd i hi.1 j hij with hjP | hend
    · refine Or.inl ⟨hjP, fun hjR₁ => ?_⟩
      rcases hR₁bd j hjR₁ i hij.symm with hiR₁ | hix | hiy
      · exact hi.2 hiR₁
      · exact hi.1.2.1 hix
      · exact hi.1.2.2 hiy
    · exact Or.inr hend)
  have hR₂P : R₂ ⊆ P := fun _ h => (hR₂rest h).1
  have hdisjR : Disjoint R₁ R₂ := Set.disjoint_left.mpr fun _ h1 h2 => (hR₂rest h2).2 h1
  have hcard_le : R₁.ncard + R₂.ncard + 2 ≤ C.ncard := by
    have hunion : R₁ ∪ R₂ ⊆ P := Set.union_subset hR₁P hR₂P
    have hsub : insert x.val (insert y.val (R₁ ∪ R₂)) ⊆ C :=
      Set.insert_subset x.property (Set.insert_subset y.property (fun _ h => (hunion h).1))
    have hle := Set.ncard_le_ncard hsub (Set.toFinite C)
    have hx_not : x.val ∉ R₁ ∪ R₂ := fun h => (hunion h).2.1 rfl
    have hy_not : y.val ∉ R₁ ∪ R₂ := fun h => (hunion h).2.2 rfl
    rw [Set.ncard_insert_of_notMem (by simp [hxy_ne, hx_not]),
      Set.ncard_insert_of_notMem hy_not, Set.ncard_union_eq hdisjR] at hle
    omega
  have hdeg_R : ∀ (R : Set V), (∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v = x.val ∨ v = y.val) →
      ∀ u : (insert x.val (insert y.val R) : Set V),
        u.val ≠ x.val → u.val ≠ y.val → 3 ≤ (G.induce (insert x.val (insert y.val R))).degree u := by
    intro R hRbd u hux' huy'
    have huR : u.val ∈ R := by
      rcases u.property with h | h | h
      · exact (hux' h).elim
      · exact (huy' h).elim
      · exact h
    let T : Set V := insert x.val (insert y.val R)
    have hcard_eq : (G.induce T).degree u = G.degree u.val := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun (w : T) _ => w.val)
      · intro w hw
        exact (G.mem_neighborFinset _ _).mpr (((G.induce T).mem_neighborFinset _ _).mp hw)
      · intro w1 _ w2 _ h; exact Subtype.ext h
      · intro w hw
        have hadj := (G.mem_neighborFinset _ _).mp hw
        have hwT : w ∈ T := by
          rcases hRbd u.val huR w hadj with h | rfl | rfl
          · exact Or.inr (Or.inr h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        exact ⟨⟨w, hwT⟩, ((G.induce T).mem_neighborFinset _ _).mpr hadj, rfl⟩
    rw [hcard_eq]
    exact hmin.trans (G.minDegree_le_degree u.val)
  refine ⟨col, R₁, R₂, hcol, hcol_xy, hxy_ne, hxy_nadj, hR₁ne, hR₂ne, hdisjR, hR₁P, hR₂P, ?_, hcard_le⟩
  intro R hR
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
  rcases hR with rfl | rfl
  · exact ⟨hR₁bd, hdeg_R R hR₁bd⟩
  · exact ⟨hR₂bd, hdeg_R R hR₂bd⟩

/-- Induced-subgraph properties of any bank `C` of a bad edge `(a, b)`:
`x ≠ y`, `¬ Adj x y`, `deg_C(x) ≥ 2`, `deg_C(y) ≥ 2`, `deg_C(v) ≥ 3` for `v ∉ {x, y}`,
and no `x-y` path inside `G.induce C` of length `2^k - 2` (`k ≥ 1`: i.e. `2, 6, 14, ...`). -/
theorem bank_induced_props {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b) (hmin : 3 ≤ G.minDegree)
    (noDyadic : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w), 2 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k)
    (uncov_ab : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, b) ∈ cy.edges)
    {C : Set V} (haC : a ∉ C) (hbC : b ∉ C)
    (hCbd : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b)
    {x y : C} (hx : G.Adj a x.val) (hux : ∀ z : C, G.Adj a z.val → z = x)
    (hy : G.Adj b y.val) (huy : ∀ z : C, G.Adj b z.val → z = y) :
    x ≠ y ∧ ¬ (G.induce C).Adj x y ∧
    2 ≤ (G.induce C).degree x ∧ 2 ≤ (G.induce C).degree y ∧
    (∀ v : C, v ≠ x → v ≠ y → 3 ≤ (G.induce C).degree v) ∧
    (∀ (p : (G.induce C).Walk x y), p.IsPath → ∀ k : ℕ, 1 ≤ k → p.length + 2 ≠ 2 ^ k) ∧
    (∀ (k : ℕ) (v : C) (c : (G.induce C).Walk v v), 2 ≤ k → c.IsCycle → c.length ≠ 2 ^ k) := by
  obtain ⟨hxy_ne, hxy_nadj, _⟩ :=
    uncoveredPortsSeparated hab C haC hbC x.property y.property hx hy noDyadic uncov_ab
  have hxy : x ≠ y := fun h => hxy_ne (congrArg Subtype.val h)
  -- For any `v : C`, `G.neighborFinset v.val` is contained in `(G.induce C).neighborFinset v` mapped to `V`,
  -- plus `{a}` (if `v = x`) and `{b}` (if `v = y`)!
  have hdeg_ge : ∀ v : C,
      G.degree v.val ≤ (G.induce C).degree v + (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    let S : Finset V := ((G.induce C).neighborFinset v).image Subtype.val ∪
      (if v = x then {a} else ∅) ∪ (if v = y then {b} else ∅)
    have hsub : G.neighborFinset v.val ⊆ S := by
      intro w hw
      have hadj := (G.mem_neighborFinset _ _).mp hw
      simp only [S, Finset.mem_union, Finset.mem_image]
      rcases hCbd v.val v.property w hadj with hwC | rfl | rfl
      · left; left
        exact ⟨⟨w, hwC⟩, ((G.induce C).mem_neighborFinset _ _).mpr hadj, rfl⟩
      · left; right
        have hvx : v = x := hux v hadj.symm
        simp [hvx]
      · right
        have hvy : v = y := huy v hadj.symm
        simp [hvy]
    have h1 := Finset.card_le_card hsub
    have h2 : S.card ≤ (((G.induce C).neighborFinset v).image Subtype.val).card +
        (if v = x then ({a} : Finset V) else ∅).card +
        (if v = y then ({b} : Finset V) else ∅).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h3 : (((G.induce C).neighborFinset v).image Subtype.val).card ≤ ((G.induce C).neighborFinset v).card :=
      Finset.card_image_le
    have h4 : (if v = x then ({a} : Finset V) else ∅).card = if v = x then 1 else 0 := by
      split_ifs <;> simp
    have h5 : (if v = y then ({b} : Finset V) else ∅).card = if v = y then 1 else 0 := by
      split_ifs <;> simp
    omega
  have hdx : 2 ≤ (G.induce C).degree x := by
    have := hdeg_ge x
    have h3 := hmin.trans (G.minDegree_le_degree x.val)
    simp [hxy] at this; omega
  have hdy : 2 ≤ (G.induce C).degree y := by
    have := hdeg_ge y
    have h3 := hmin.trans (G.minDegree_le_degree y.val)
    simp [hxy.symm] at this; omega
  have hdv : ∀ v : C, v ≠ x → v ≠ y → 3 ≤ (G.induce C).degree v := by
    intro v hvx hvy
    have := hdeg_ge v
    have h3 := hmin.trans (G.minDegree_le_degree v.val)
    simp [hvx, hvy] at this; omega
  have hno_path : ∀ (p : (G.induce C).Walk x y), p.IsPath → ∀ k : ℕ, 1 ≤ k → p.length + 2 ≠ 2 ^ k := by
    intro p hp k hk hlen
    let emb : G.induce C →g G := Embedding.induce C |>.toHom
    have hpG : (p.map emb).IsPath := hp.map (f := emb) Subtype.val_injective
    have hpG_in : ∀ z ∈ (p.map emb).support, z ∈ C := by
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact w.property
    obtain ⟨q, hq, hqlen, _⟩ := extendRegionPath hab.ne C haC hbC hx hy (p.map emb) hpG hpG_in
    have hqlen' : q.length = p.length + 2 :=
      hqlen.trans (congrArg (· + 2) (Walk.length_map emb p))
    exact (markedDetourAvoids hab noDyadic uncov_ab q hq (by omega)).1 k hk (hqlen'.trans hlen)
  have hno_cyc : ∀ (k : ℕ) (v : C) (c : (G.induce C).Walk v v), 2 ≤ k → c.IsCycle → c.length ≠ 2 ^ k := by
    intro k v c hk hc hlen
    let emb : G.induce C →g G := Embedding.induce C |>.toHom
    exact noDyadic ⟨k, v.val, c.map emb, hk, hc.map (f := emb) Subtype.val_injective,
      (Walk.length_map emb c).trans hlen⟩
  exact ⟨hxy, hxy_nadj, hdx, hdy, hdv, hno_path, hno_cyc⟩

/-- Every bad-edge graph has diameter at least 4: choosing `u ∈ C \ {xC, yC}` and `v ∈ D \ {xD, yD}`
forces every walk between `u` and `v` in `G` to have length at least 4! -/
theorem diam_ge_four_of_bad_edge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b) (hmin : 3 ≤ G.minDegree)
    (noDyadic : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w), 2 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k)
    (uncov_ab : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, b) ∈ cy.edges)
    {C D : Set V}
    (haC : a ∉ C) (hbC : b ∉ C) (hCbd : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b)
    (haD : a ∉ D) (hbD : b ∉ D) (hDbd : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∨ y = a ∨ y = b)
    (hdisj : Disjoint C D)
    {xC yC : C} (hxC : G.Adj a xC.val) (huxC : ∀ z : C, G.Adj a z.val → z = xC)
    (hyC : G.Adj b yC.val) (huyC : ∀ z : C, G.Adj b z.val → z = yC)
    {xD yD : D} (hxD : G.Adj a xD.val) (huxD : ∀ z : D, G.Adj a z.val → z = xD)
    (hyD : G.Adj b yD.val) (huyD : ∀ z : D, G.Adj b z.val → z = yD) :
    ∃ u v : V, ∀ w : G.Walk u v, 4 ≤ w.length := by
  have hCprops := bank_induced_props hab hmin noDyadic uncov_ab haC hbC hCbd hxC huxC hyC huyC
  have hDprops := bank_induced_props hab hmin noDyadic uncov_ab haD hbD hDbd hxD huxD hyD huyD
  -- Pick `u ∈ C \ {xC, yC}` (a neighbor of `xC` in `G.induce C`! Since `¬ Adj xC yC`, it's ≠ xC, yC!)
  have hu_ex : ∃ u : C, u ≠ xC ∧ u ≠ yC := by
    have hpos : 0 < ((G.induce C).neighborFinset xC).card := by
      rw [card_neighborFinset_eq_degree]; have := hCprops.2.2.1; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hadj := ((G.induce C).mem_neighborFinset _ _).mp hu
    exact ⟨u, hadj.ne.symm, fun h => hCprops.2.1 (h ▸ hadj)⟩
  have hv_ex : ∃ v : D, v ≠ xD ∧ v ≠ yD := by
    have hpos : 0 < ((G.induce D).neighborFinset xD).card := by
      rw [card_neighborFinset_eq_degree]; have := hDprops.2.2.1; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hadj := ((G.induce D).mem_neighborFinset _ _).mp hv
    exact ⟨v, hadj.ne.symm, fun h => hDprops.2.1 (h ▸ hadj)⟩
  obtain ⟨u, hux, huy⟩ := hu_ex
  obtain ⟨v, hvx, hvy⟩ := hv_ex
  refine ⟨u.val, v.val, fun w => ?_⟩
  have hu_nab : ¬ G.Adj u.val a ∧ ¬ G.Adj u.val b :=
    ⟨fun h => hux (huxC u h.symm), fun h => huy (huyC u h.symm)⟩
  have hv_nab : ¬ G.Adj v.val a ∧ ¬ G.Adj v.val b :=
    ⟨fun h => hvx (huxD v h.symm), fun h => hvy (huyD v h.symm)⟩
  have huv_ne : u.val ≠ v.val := fun h => Set.disjoint_left.mp hdisj u.property (h ▸ v.property)
  have hu_nD : ∀ z, G.Adj u.val z → z ∈ C := fun z hz => by
    rcases hCbd u.val u.property z hz with h | rfl | rfl
    · exact h
    · exact (hu_nab.1 hz).elim
    · exact (hu_nab.2 hz).elim
  have hv_nC : ∀ z, G.Adj v.val z → z ∈ D := fun z hz => by
    rcases hDbd v.val v.property z hz with h | rfl | rfl
    · exact h
    · exact (hv_nab.1 hz).elim
    · exact (hv_nab.2 hz).elim
  have hwalk4 : ∀ (u0 v0 : V), u0 = u.val → v0 = v.val → ∀ w : G.Walk u0 v0, 4 ≤ w.length := by
    intro u0 v0 hu0 hv0 w
    cases w with
    | nil => exact (huv_ne (hu0.symm.trans hv0)).elim
    | @cons _ w1 _ h1 w' =>
      subst hu0
      have hw1C : w1 ∈ C := hu_nD w1 h1
      cases w' with
      | nil => exact (Set.disjoint_left.mp hdisj hw1C (hv0 ▸ v.property)).elim
      | @cons _ w2 _ h2 w'' =>
        cases w'' with
        | nil =>
          subst hv0
          have hw1D : w1 ∈ D := hv_nC w1 h2.symm
          exact (Set.disjoint_left.mp hdisj hw1C hw1D).elim
        | @cons _ w3 _ h3 w''' =>
          cases w''' with
          | nil =>
            subst hv0
            have hw2D : w2 ∈ D := hv_nC w2 h3.symm
            rcases hCbd w1 hw1C w2 h2 with hw2C | rfl | rfl
            · exact (Set.disjoint_left.mp hdisj hw2C hw2D).elim
            · exact (haD hw2D).elim
            · exact (hbD hw2D).elim
          | cons _ _ =>
            simp only [Walk.length_cons]; omega
  exact hwalk4 u.val v.val rfl rfl w


end BankCore

section BankMoore
private lemma no_cycle4 {V : Type*} {K : SimpleGraph V}
    (no4 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 4)
    {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : K.Adj a b) (e2 : K.Adj b c) (e3 : K.Adj c d) (e4 : K.Adj d a) : False := by
  have hnd : [b, c, d, a].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false]
    repeat' apply And.intro
    all_goals grind
  have hcyc : (Walk.cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))).IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨Walk.IsPath.mk' hnd, by simp⟩
  exact no4 a _ hcyc rfl

private lemma no_cycle6 {V : Type*} {K : SimpleGraph V}
    (no6 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 6)
    {a b c d e f : V} (hnd : [b, c, d, e, f, a].Nodup)
    (e1 : K.Adj a b) (e2 : K.Adj b c) (e3 : K.Adj c d)
    (e4 : K.Adj d e) (e5 : K.Adj e f) (e6 : K.Adj f a) : False := by
  have hcyc : (Walk.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 .nil)))))).IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨Walk.IsPath.mk' hnd, by simp⟩
  exact no6 a _ hcyc rfl

private lemma no_cycle8 {V : Type*} {K : SimpleGraph V}
    (no8 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 8)
    {a b c d e f g h : V} (hnd : [b, c, d, e, f, g, h, a].Nodup)
    (e1 : K.Adj a b) (e2 : K.Adj b c) (e3 : K.Adj c d) (e4 : K.Adj d e)
    (e5 : K.Adj e f) (e6 : K.Adj f g) (e7 : K.Adj g h) (e8 : K.Adj h a) : False := by
  have hcyc : (Walk.cons e1 (.cons e2 (.cons e3 (.cons e4
      (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil)))))))).IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨Walk.IsPath.mk' hnd, by simp⟩
  exact no8 a _ hcyc rfl

private lemma nodup_bipart6 {V : Type*} {col : V → Bool} {x1 x2 x3 y1 y2 y3 : V}
    (hx1 : col x1 = col x2) (hx2 : col x1 = col x3)
    (hy1 : col y1 ≠ col x1) (hy2 : col y2 ≠ col x1) (hy3 : col y3 ≠ col x1)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k23 : y2 ≠ y3) :
    [y1, x2, y2, x3, y3, x1].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false]
  repeat' apply And.intro
  all_goals grind

private lemma nodup_bipart8 {V : Type*} {col : V → Bool} {x1 x2 x3 x4 y1 y2 y3 y4 : V}
    (hx2 : col x2 = col x1) (hx3 : col x3 = col x1) (hx4 : col x4 = col x1)
    (hy1 : col y1 ≠ col x1) (hy2 : col y2 ≠ col x1)
    (hy3 : col y3 ≠ col x1) (hy4 : col y4 ≠ col x1)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k14 : y1 ≠ y4)
    (k23 : y2 ≠ y3) (k24 : y2 ≠ y4) (k34 : y3 ≠ y4) :
    [y1, x2, y2, x3, y3, x4, y4, x1].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false]
  repeat' apply And.intro
  all_goals grind

private lemma bool_ne_ne_eq {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : c = a := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma same_of_adj2 {V : Type*} {K : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃u v : V⦄, K.Adj u v → col u ≠ col v)
    {x u y : V} (h1 : K.Adj x u) (h2 : K.Adj u y) : col y = col x :=
  bool_ne_ne_eq (hcol h1) (hcol h2)

private lemma diff_of_adj3 {V : Type*} {K : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃u v : V⦄, K.Adj u v → col u ≠ col v)
    {x u v w : V} (h1 : K.Adj x u) (h2 : K.Adj u v) (h3 : K.Adj v w) : col w ≠ col x := by
  have hvx : col v = col x := same_of_adj2 hcol h1 h2
  exact (hvx ▸ hcol h3).symm

private lemma unique_walk2 {V : Type*} {K : SimpleGraph V}
    (no4 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 4)
    {x u1 u2 y : V} (hy : y ≠ x)
    (h1 : K.Adj x u1) (h2 : K.Adj u1 y) (k1 : K.Adj x u2) (k2 : K.Adj u2 y) :
    u1 = u2 := by
  by_contra hne
  exact no_cycle4 no4 h1.ne hy.symm k1.ne h2.ne hne k2.ne.symm h1 h2 k2.symm k1.symm

private lemma no_loop4 {V : Type*} {K : SimpleGraph V}
    (no4 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 4)
    {x u v w : V} (hvx : v ≠ x) (hwu : w ≠ u)
    (h1 : K.Adj x u) (h2 : K.Adj u v) (h3 : K.Adj v w) (h4 : K.Adj w x) : False :=
  no_cycle4 no4 h1.ne hvx.symm h4.ne.symm h2.ne hwu.symm h3.ne h1 h2 h3 h4

private lemma no_walk2_walk4 {V : Type*} {K : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃u v : V⦄, K.Adj u v → col u ≠ col v)
    (no4 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 4)
    (no6 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 6)
    {x u1 u2 v2 w2 y : V} (hyx : y ≠ x) (hv2x : v2 ≠ x) (hw2u2 : w2 ≠ u2) (hyv2 : y ≠ v2)
    (h1 : K.Adj x u1) (h2 : K.Adj u1 y)
    (k1 : K.Adj x u2) (k2 : K.Adj u2 v2) (k3 : K.Adj v2 w2) (k4 : K.Adj w2 y) : False := by
  by_cases hu : u1 = u2
  · subst hu
    exact no_cycle4 no4 h2.ne hw2u2.symm k2.ne k4.ne.symm hyv2 k3.ne.symm
      h2 k4.symm k3.symm k2.symm
  by_cases hw : u1 = w2
  · subst hw
    exact no_cycle4 no4 h1.ne hv2x.symm k1.ne k3.ne.symm hu k2.ne.symm
      h1 k3.symm k2.symm k1.symm
  have sxv2 : col x = col v2 := (same_of_adj2 hcol k1 k2).symm
  have sxy : col x = col y := (same_of_adj2 hcol h1 h2).symm
  have hnd : [u1, y, w2, v2, u2, x].Nodup :=
    nodup_bipart6 sxy sxv2 (hcol h1).symm (diff_of_adj3 hcol k1 k2 k3) (hcol k1).symm
      hyx.symm hv2x.symm hyv2 hw hu hw2u2
  exact no_cycle6 no6 hnd h1 h2 k4.symm k3.symm k2.symm k1.symm

private lemma unique_walk3 {V : Type*} {K : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃u v : V⦄, K.Adj u v → col u ≠ col v)
    (no4 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 4)
    (no6 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 6)
    {x u1 v1 u2 v2 w : V} (hv1x : v1 ≠ x) (hwu1 : w ≠ u1) (hv2x : v2 ≠ x) (hwu2 : w ≠ u2)
    (h1 : K.Adj x u1) (h2 : K.Adj u1 v1) (h3 : K.Adj v1 w)
    (k1 : K.Adj x u2) (k2 : K.Adj u2 v2) (k3 : K.Adj v2 w) :
    u1 = u2 ∧ v1 = v2 := by
  by_cases hu : u1 = u2
  · subst hu
    exact ⟨rfl, unique_walk2 no4 hwu1 h2 h3 k2 k3⟩
  by_cases hv : v1 = v2
  · subst hv
    exact (hu (unique_walk2 no4 hv1x h1 h2 k1 k2)).elim
  have hnd : [u1, v1, w, v2, u2, x].Nodup :=
    nodup_bipart6 (same_of_adj2 hcol h1 h2).symm (same_of_adj2 hcol k1 k2).symm
      (hcol h1).symm (diff_of_adj3 hcol h1 h2 h3) (hcol k1).symm
      hv1x.symm hv2x.symm hv hwu1.symm hu hwu2
  exact (no_cycle6 no6 hnd h1 h2 h3 k3.symm k2.symm k1.symm).elim

private lemma unique_walk4 {V : Type*} {K : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃u v : V⦄, K.Adj u v → col u ≠ col v)
    (no4 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 4)
    (no6 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 6)
    (no8 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 8)
    {x u1 v1 w1 u2 v2 w2 y : V}
    (hv1x : v1 ≠ x) (hw1u1 : w1 ≠ u1) (hyv1 : y ≠ v1)
    (hv2x : v2 ≠ x) (hw2u2 : w2 ≠ u2) (hyv2 : y ≠ v2)
    (h1 : K.Adj x u1) (h2 : K.Adj u1 v1) (h3 : K.Adj v1 w1) (h4 : K.Adj w1 y)
    (k1 : K.Adj x u2) (k2 : K.Adj u2 v2) (k3 : K.Adj v2 w2) (k4 : K.Adj w2 y) :
    u1 = u2 ∧ v1 = v2 ∧ w1 = w2 := by
  by_cases hyx : y = x
  · subst hyx
    exact (no_loop4 no4 hv1x hw1u1 h1 h2 h3 h4).elim
  by_cases hu : u1 = u2
  · subst hu
    by_cases hv : v1 = v2
    · subst hv
      exact ⟨rfl, rfl, unique_walk2 no4 hyv1 h3 h4 k3 k4⟩
    · by_cases hw : w1 = w2
      · subst hw
        exact (hv (unique_walk2 no4 hw1u1 h2 h3 k2 k3)).elim
      have hsy : col y = col x := (same_of_adj2 hcol h1 h2).symm ▸ same_of_adj2 hcol h3 h4
      have hsv1 : col v1 = col x := same_of_adj2 hcol h1 h2
      have hsv2 : col v2 = col x := same_of_adj2 hcol k1 k2
      have hsu1 : col u1 ≠ col x := (hcol h1).symm
      have hsw1 : col w1 ≠ col x := diff_of_adj3 hcol h1 h2 h3
      have hsw2 : col w2 ≠ col x := diff_of_adj3 hcol k1 k2 k3
      have hnd : [v1, w1, y, w2, v2, u1].Nodup :=
        nodup_bipart6 (col := col)
          (bool_ne_ne_eq hsu1 hsw1.symm).symm
          (bool_ne_ne_eq hsu1 hsw2.symm).symm
          (hsv1.symm ▸ hsu1).symm
          (hsy.symm ▸ hsu1).symm
          (hsv2.symm ▸ hsu1).symm
          hw1u1.symm hw2u2.symm hw hyv1.symm hv hyv2
      exact (no_cycle6 no6 hnd h2 h3 h4 k4.symm k3.symm k2.symm).elim
  by_cases hv : v1 = v2
  · subst hv
    exact (hu (unique_walk2 no4 hv1x h1 h2 k1 k2)).elim
  by_cases hw : w1 = w2
  · subst hw
    exact (hu (unique_walk3 hcol no4 no6 hv1x hw1u1 hv2x hw2u2 h1 h2 h3 k1 k2 k3).1).elim
  by_cases hw1u2 : w1 = u2
  · subst hw1u2
    exact (no_loop4 no4 hv1x (Ne.symm hu) h1 h2 h3 k1.symm).elim
  by_cases hw2u1 : w2 = u1
  · subst hw2u1
    exact (no_loop4 no4 hv2x hu k1 k2 k3 h1.symm).elim
  have hsv1 : col v1 = col x := same_of_adj2 hcol h1 h2
  have hsv2 : col v2 = col x := same_of_adj2 hcol k1 k2
  have hsy : col y = col x := hsv1 ▸ same_of_adj2 hcol h3 h4
  have hsu1 : col u1 ≠ col x := (hcol h1).symm
  have hsu2 : col u2 ≠ col x := (hcol k1).symm
  have hsw1 : col w1 ≠ col x := diff_of_adj3 hcol h1 h2 h3
  have hsw2 : col w2 ≠ col x := diff_of_adj3 hcol k1 k2 k3
  have hnd : [u1, v1, w1, y, w2, v2, u2, x].Nodup :=
    nodup_bipart8 hsv1 hsy hsv2 hsu1 hsw1 hsw2 hsu2
      hv1x.symm (Ne.symm hyx) hv2x.symm hyv1.symm hv hyv2
      hw1u1.symm (Ne.symm hw2u1) hu hw hw1u2 hw2u2
  exact (no_cycle8 no8 hnd h1 h2 h3 h4 k4.symm k3.symm k2.symm k1.symm).elim

private lemma edge_color_bound {V : Type*} [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (col : V → Bool) (hcol : ∀ ⦃u v : V⦄, K.Adj u v → col u ≠ col v)
    (no4 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 4)
    (no6 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 6)
    (no8 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 8)
    (r s : V) (hrs : K.Adj r s) (a : V) :
    let R1 := (K.neighborFinset r).erase s
    let R2 := R1.sigma fun w1 => (K.neighborFinset w1).erase r
    let R3 := R2.sigma fun p => (K.neighborFinset p.2).erase p.1
    let R4 := R3.sigma fun q => (K.neighborFinset q.2).erase q.1.2
    let S1 := (K.neighborFinset s).erase r
    let S2 := S1.sigma fun w1 => (K.neighborFinset w1).erase s
    let S3 := S2.sigma fun p => (K.neighborFinset p.2).erase p.1
    1 + S1.card + R2.card + S3.card + R4.card ≤ (univ.filter fun z => col z = col r).card ∧
    (S1.filter fun z => z = a).card +
      (R2.filter fun p => p.2 = a).card +
      (S3.filter fun q => q.2 = a).card ≤ 1 := by
  let R1 := (K.neighborFinset r).erase s
  let R2 := R1.sigma fun w1 => (K.neighborFinset w1).erase r
  let R3 := R2.sigma fun p => (K.neighborFinset p.2).erase p.1
  let R4 := R3.sigma fun q => (K.neighborFinset q.2).erase q.1.2
  let S1 := (K.neighborFinset s).erase r
  let S2 := S1.sigma fun w1 => (K.neighborFinset w1).erase s
  let S3 := S2.sigma fun p => (K.neighborFinset p.2).erase p.1
  let P2 := (K.neighborFinset r).sigma fun u => (K.neighborFinset u).erase r
  let P3 := P2.sigma fun p => (K.neighborFinset p.2).erase p.1
  let P4 := P3.sigma fun q => (K.neighborFinset q.2).erase q.1.2
  let C := univ.filter fun z => col z = col r
  let f2 : (Σ _u : V, V) → V := fun p => p.2
  let f4 : (Σ _q : (Σ _p : (Σ _u : V, V), V), V) → V := fun t => t.2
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
    obtain ⟨hu, hv, hw⟩ := unique_walk4 hcol no4 no6 no8
      h1.1.1.2.1 h1.1.2.1 h1.2.1 h2.1.1.2.1 h2.1.2.1 h2.2.1
      h1.1.1.1 h1.1.1.2.2 h1.1.2.2 h1.2.2 h2.1.1.1 h2.1.1.2.2 h2.1.2.2 h2.2.2
    subst hu; subst hv; subst hw; rfl
  let A0 : Finset V := {r}
  let A2 : Finset V := P2.image f2
  let A4 : Finset V := P4.image f4
  have hA0 : A0 ⊆ C := by intro z hz; simp [A0, C] at hz ⊢; exact hz ▸ rfl
  have hA2 : A2 ⊆ C := by
    intro z hz
    obtain ⟨⟨u, y⟩, hp, rfl⟩ := mem_image.mp hz
    simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    simp only [C, mem_filter, mem_univ, true_and, f2]
    exact same_of_adj2 hcol hp.1 hp.2.2
  have hA4 : A4 ⊆ C := by
    intro z hz
    obtain ⟨⟨⟨⟨u, v⟩, w⟩, y⟩, hp, rfl⟩ := mem_image.mp hz
    simp only [P4, P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    simp only [C, mem_filter, mem_univ, true_and, f4]
    exact (same_of_adj2 hcol hp.1.1.1 hp.1.1.2.2) ▸ same_of_adj2 hcol hp.1.2.2 hp.2.2
  have d02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    have hzr : z = r := by simpa [A0] using hz0
    obtain ⟨⟨u, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy
    simp only [P2, mem_sigma, mem_erase] at hp
    exact hp.2.1 (hy.trans hzr)
  have d04 : Disjoint A0 A4 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz4
    have hzr : z = r := by simpa [A0] using hz0
    obtain ⟨⟨⟨⟨u, v⟩, w⟩, y⟩, hp, hy⟩ := mem_image.mp hz4
    change y = z at hy
    have hyr : y = r := hy.trans hzr
    subst hyr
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
    exact no_walk2_walk4 hcol no4 no6 hp1.2.1 hp2.1.1.2.1 hp2.1.2.1 hp2.2.1
      hp1.1 hp1.2.2 hp2.1.1.1 hp2.1.1.2.2 hp2.1.2.2 hp2.2.2
  have hmoore : 1 + P2.card + P4.card ≤ C.card := by
    have hcard := Finset.card_le_card (union_subset hA0 (union_subset hA2 hA4))
    rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d02, d04⟩),
        card_union_of_disjoint d24,
        Finset.card_image_of_injOn inj2, Finset.card_image_of_injOn inj4] at hcard
    have cA0 : A0.card = 1 := card_singleton r
    omega
  -- Embed S1 and R2 disjointly into P2
  let eS1 : V → (Σ _u : V, V) := fun z => ⟨s, z⟩
  have heS1_inj : Function.Injective eS1 := fun _ _ h => by cases h; rfl
  have hS1_sub : S1.image eS1 ⊆ P2 := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    simp only [S1, mem_erase, mem_neighborFinset] at hz
    simp only [P2, eS1, mem_sigma, mem_neighborFinset, mem_erase]
    exact ⟨hrs, hz.1, hz.2⟩
  have hR2_sub : R2 ⊆ P2 := by
    intro p hp
    simp only [R2, R1, mem_sigma, mem_erase, mem_neighborFinset] at hp
    simp only [P2, mem_sigma, mem_neighborFinset, mem_erase]
    exact ⟨hp.1.2, hp.2.1, hp.2.2⟩
  have hdisj_P2 : Disjoint (S1.image eS1) R2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp1
    simp only [R2, R1, eS1, mem_sigma, mem_erase] at hp2
    exact hp2.1.1 rfl
  have hcard_P2 : S1.card + R2.card ≤ P2.card := by
    have hle := Finset.card_le_card (union_subset hS1_sub hR2_sub)
    rw [card_union_of_disjoint hdisj_P2, Finset.card_image_of_injective _ heS1_inj] at hle
    exact hle
  -- Embed S3 and R4 disjointly into P4
  let eS3 : (Σ _p : (Σ _u : V, V), V) → (Σ _q : (Σ _p : (Σ _u : V, V), V), V) :=
    fun q => ⟨⟨⟨s, q.1.1⟩, q.1.2⟩, q.2⟩
  have heS3_inj : Function.Injective eS3 := by
    rintro ⟨⟨a1, a2⟩, a3⟩ ⟨⟨b1, b2⟩, b3⟩ h
    cases h; rfl
  have hS3_sub : S3.image eS3 ⊆ P4 := by
    intro t ht
    obtain ⟨⟨⟨w1, w2⟩, w3⟩, hq, rfl⟩ := mem_image.mp ht
    simp only [S3, S2, S1, mem_sigma, mem_erase, mem_neighborFinset] at hq
    simp only [P4, P3, P2, eS3, mem_sigma, mem_neighborFinset, mem_erase]
    exact ⟨⟨⟨hrs, hq.1.1.1, hq.1.1.2⟩, hq.1.2.1, hq.1.2.2⟩, hq.2.1, hq.2.2⟩
  have hR4_sub : R4 ⊆ P4 := by
    intro t ht
    simp only [R4, R3, R2, R1, mem_sigma, mem_erase, mem_neighborFinset] at ht
    simp only [P4, P3, P2, mem_sigma, mem_neighborFinset, mem_erase]
    exact ⟨⟨⟨ht.1.1.1.2, ht.1.1.2.1, ht.1.1.2.2⟩, ht.1.2.1, ht.1.2.2⟩, ht.2.1, ht.2.2⟩
  have hdisj_P4 : Disjoint (S3.image eS3) R4 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨⟨w1, w2⟩, w3⟩, _, rfl⟩ := mem_image.mp ht1
    simp only [R4, R3, R2, R1, eS3, mem_sigma, mem_erase] at ht2
    exact ht2.1.1.1.1 rfl
  have hcard_P4 : S3.card + R4.card ≤ P4.card := by
    have hle := Finset.card_le_card (union_subset hS3_sub hR4_sub)
    rw [card_union_of_disjoint hdisj_P4, Finset.card_image_of_injective _ heS3_inj] at hle
    exact hle
  -- Disjointness of endpoints of S1, R2, S3
  let B1 : Finset V := S1
  let B2 : Finset V := R2.image f2
  let B3 : Finset V := S3.image fun q => q.2
  have hB1_sub : B1 ⊆ A2 := by
    intro z hz
    exact mem_image.mpr ⟨eS1 z, hS1_sub (mem_image_of_mem eS1 hz), rfl⟩
  have hB2_sub : B2 ⊆ A2 := Finset.image_subset_image hR2_sub
  have hB3_sub : B3 ⊆ A4 := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨eS3 q, hS3_sub (mem_image_of_mem eS3 hq), rfl⟩
  have dB12 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz2
    have heq : eS1 p.2 = p := inj2 (hS1_sub (mem_image_of_mem eS1 hz1)) (hR2_sub hp) rfl
    exact Finset.disjoint_left.mp hdisj_P2 (mem_image_of_mem eS1 hz1) (heq ▸ hp)
  have dB13 : Disjoint B1 B3 := Disjoint.mono hB1_sub hB3_sub d24
  have dB23 : Disjoint B2 B3 := Disjoint.mono hB2_sub hB3_sub d24
  have hc1 : (S1.filter fun z => z = a).card ≤ if a ∈ B1 then 1 else 0 := by
    by_cases ha : a ∈ B1
    · simp only [ha, ↓reduceIte]
      rw [Finset.card_le_one]
      intro z1 h1 z2 h2
      exact (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
    · simp only [ha, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hza; exact ha (hza ▸ hz)
  have hc2 : (R2.filter fun p => p.2 = a).card ≤ if a ∈ B2 then 1 else 0 := by
    by_cases ha : a ∈ B2
    · simp only [ha, ↓reduceIte]
      rw [Finset.card_le_one]
      intro p1 h1 p2 h2
      exact inj2 (hR2_sub (mem_filter.mp h1).1) (hR2_sub (mem_filter.mp h2).1)
        ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    · simp only [ha, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hpa; exact ha (mem_image.mpr ⟨p, hp, hpa⟩)
  have hc3 : (S3.filter fun q => q.2 = a).card ≤ if a ∈ B3 then 1 else 0 := by
    by_cases ha : a ∈ B3
    · simp only [ha, ↓reduceIte]
      rw [Finset.card_le_one]
      intro q1 h1 q2 h2
      have h1' := mem_filter.mp h1
      have h2' := mem_filter.mp h2
      exact heS3_inj (inj4 (hS3_sub (mem_image_of_mem eS3 h1'.1))
        (hS3_sub (mem_image_of_mem eS3 h2'.1)) (h1'.2.trans h2'.2.symm))
    · simp only [ha, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q hq hqa; exact ha (mem_image.mpr ⟨q, hq, hqa⟩)
  have hsum_ind : (if a ∈ B1 then 1 else 0) + (if a ∈ B2 then 1 else 0) +
      (if a ∈ B3 then 1 else 0) ≤ 1 := by
    by_cases h1 : a ∈ B1
    · have h2 : a ∉ B2 := Finset.disjoint_left.mp dB12 h1
      have h3 : a ∉ B3 := Finset.disjoint_left.mp dB13 h1
      simp [h1, h2, h3]
    · by_cases h2 : a ∈ B2
      · have h3 : a ∉ B3 := Finset.disjoint_left.mp dB23 h2
        simp [h1, h2, h3]
      · by_cases h3 : a ∈ B3 <;> simp [h1, h2, h3]
  change 1 + S1.card + R2.card + S3.card + R4.card ≤ C.card ∧
    (S1.filter fun z => z = a).card +
      (R2.filter fun p => p.2 = a).card +
      (S3.filter fun q => q.2 = a).card ≤ 1
  exact ⟨by omega, by omega⟩

private lemma card_sigma_ge_two_mul_sub {α β : Type*}
    (T : Finset α) (g : α → Finset β) (p : α → Prop) (pen : ℕ)
    (hgood : ∀ t ∈ T, ¬ p t → 2 ≤ (g t).card)
    (hbad : ∀ t ∈ T, p t → 2 - pen ≤ (g t).card) :
    2 * T.card ≤ (T.sigma g).card + pen * (T.filter p).card := by
  rw [Finset.card_sigma]
  have hterm : ∀ t ∈ T, 2 ≤ (g t).card + if p t then pen else 0 := by
    intro t ht
    by_cases hp : p t
    · simp only [hp, ↓reduceIte]; have := hbad t ht hp; omega
    · simp only [hp, ↓reduceIte]; have := hgood t ht hp; omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm (T.filter p).card pen] at hsum
  omega

private lemma side_growth_bounds {V : Type*} [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (col : V → Bool) (hcol : ∀ ⦃u v : V⦄, K.Adj u v → col u ≠ col v)
    (a b : V) (hab_col : col a ≠ col b)
    (hdeg : ∀ w : V, w ≠ a → w ≠ b → 3 ≤ K.degree w)
    (r s : V) (hrs : K.Adj r s)
    (hcr : col r = col a) (hr_ne_a : r ≠ a)
    (hdeg_b : K.Adj r b → 2 ≤ K.degree b) :
    let R1 := (K.neighborFinset r).erase s
    let R2 := R1.sigma fun w1 => (K.neighborFinset w1).erase r
    let R3 := R2.sigma fun p => (K.neighborFinset p.2).erase p.1
    let R4 := R3.sigma fun q => (K.neighborFinset q.2).erase q.1.2
    2 ≤ R1.card ∧
    2 * R1.card ≤ R2.card + (R1.filter fun z => z = b).card ∧
    2 * R2.card ≤ R3.card + 2 * (R2.filter fun p => p.2 = a).card ∧
    2 * R3.card ≤ R4.card + 2 * (R3.filter fun q => q.2 = b).card := by
  let R1 := (K.neighborFinset r).erase s
  let R2 := R1.sigma fun w1 => (K.neighborFinset w1).erase r
  let R3 := R2.sigma fun p => (K.neighborFinset p.2).erase p.1
  let R4 := R3.sigma fun q => (K.neighborFinset q.2).erase q.1.2
  have eraseCard : ∀ {u v : V}, K.Adj u v → ((K.neighborFinset u).erase v).card = K.degree u - 1 := by
    intro u v huv
    rw [card_erase_of_mem ((K.mem_neighborFinset _ _).mpr huv), card_neighborFinset_eq_degree]
  have hr_ne_b : r ≠ b := fun h => hab_col (hcr.symm.trans (congrArg col h))
  have h1 : 2 ≤ R1.card := by
    rw [show R1.card = K.degree r - 1 from eraseCard hrs]
    have := hdeg r hr_ne_a hr_ne_b
    omega
  have h2 : 2 * R1.card ≤ R2.card + (R1.filter fun z => z = b).card := by
    have := card_sigma_ge_two_mul_sub R1 (fun w1 => (K.neighborFinset w1).erase r)
      (fun w1 => w1 = b) 1
      (fun w1 hw1 hwb => by
        have hrw1 : K.Adj r w1 := (K.mem_neighborFinset _ _).mp (mem_of_mem_erase hw1)
        have hwa : w1 ≠ a := fun h => hcol hrw1 (hcr.trans (congrArg col h.symm))
        rw [eraseCard hrw1.symm]
        have := hdeg w1 hwa hwb
        omega)
      (fun w1 hw1 hwb => by
        rw [hwb] at hw1 ⊢
        have hrb : K.Adj r b := (K.mem_neighborFinset _ _).mp (mem_of_mem_erase hw1)
        rw [eraseCard hrb.symm]
        have := hdeg_b hrb
        omega)
    simpa [R2] using this
  have h3 : 2 * R2.card ≤ R3.card + 2 * (R2.filter fun p => p.2 = a).card := by
    exact card_sigma_ge_two_mul_sub R2 (fun p => (K.neighborFinset p.2).erase p.1)
      (fun p => p.2 = a) 2
      (fun p hp hpa => by
        simp only [R2, R1, mem_sigma, mem_erase, mem_neighborFinset] at hp
        have hpb : p.2 ≠ b := fun h => hab_col ((hcr ▸ same_of_adj2 hcol hp.1.2 hp.2.2).symm.trans (congrArg col h))
        rw [eraseCard hp.2.2.symm]
        have := hdeg p.2 hpa hpb
        omega)
      (fun _ _ _ => Nat.zero_le _)
  have h4 : 2 * R3.card ≤ R4.card + 2 * (R3.filter fun q => q.2 = b).card := by
    exact card_sigma_ge_two_mul_sub R3 (fun q => (K.neighborFinset q.2).erase q.1.2)
      (fun q => q.2 = b) 2
      (fun q hq hqb => by
        simp only [R3, R2, R1, mem_sigma, mem_erase, mem_neighborFinset] at hq
        have hqa : q.2 ≠ a := fun h => diff_of_adj3 hcol hq.1.1.2 hq.1.2.2 hq.2.2
          ((congrArg col h).trans hcr.symm)
        rw [eraseCard hq.2.2.symm]
        have := hdeg q.2 hqa hqb
        omega)
      (fun _ _ _ => Nat.zero_le _)
  exact ⟨h1, h2, h3, h4⟩

private lemma bipartite_girth10_of_edge {V : Type*} [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (col : V → Bool) (hcol : ∀ ⦃u v : V⦄, K.Adj u v → col u ≠ col v)
    (a b u₀ v₀ : V) (huv : K.Adj u₀ v₀)
    (hca : col a = col u₀) (hcb : col b = col v₀)
    (hdeg : ∀ w : V, w ≠ a → w ≠ b → 3 ≤ K.degree w)
    (hu₀_ne_a : u₀ ≠ a) (hv₀_ne_b : v₀ ≠ b)
    (hdeg_b_u₀ : K.Adj u₀ b → 2 ≤ K.degree b)
    (hdeg_a_v₀ : K.Adj v₀ a → 2 ≤ K.degree a)
    (no4 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 4)
    (no6 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 6)
    (no8 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 8) :
    48 ≤ Fintype.card V := by
  have hab_col : col a ≠ col b := by rw [hca, hcb]; exact hcol huv
  have hpart : (univ.filter fun z => col z = col u₀).card +
      (univ.filter fun z => col z = col v₀).card = Fintype.card V := by
    have hcuv := hcol huv
    have hdisj : Disjoint (univ.filter fun z => col z = col u₀)
        (univ.filter fun z => col z = col v₀) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact hcuv ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hunion : (univ.filter fun z => col z = col u₀) ∪
        (univ.filter fun z => col z = col v₀) = univ := by
      ext z
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hzu : col z = col u₀
      · exact Or.inl hzu
      · exact Or.inr (bool_ne_ne_eq hzu hcuv).symm
    rw [← card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hbu := edge_color_bound K col hcol no4 no6 no8 u₀ v₀ huv a
  have hbv := edge_color_bound K col hcol no4 no6 no8 v₀ u₀ huv.symm b
  have hgu := side_growth_bounds K col hcol a b hab_col hdeg u₀ v₀ huv hca.symm hu₀_ne_a hdeg_b_u₀
  have hgv := side_growth_bounds K col hcol b a hab_col.symm
    (fun w hwb hwa => hdeg w hwa hwb) v₀ u₀ huv.symm hcb.symm hv₀_ne_b hdeg_a_v₀
  dsimp only at hbu hbv hgu hgv
  omega

/-- In a finite bipartite graph `K` on `V` with 2-coloring `col : V → Bool` and two distinguished
vertices `x y : V` of opposite colors (`col x ≠ col y`), if every vertex `w ∉ ({x, y} : Set V)`
has `3 ≤ K.degree w`, `∃ u : V, u ≠ x ∧ u ≠ y`, and `K` has no cycles of length 4, 6, or 8,
then `48 ≤ Fintype.card V` (so at least 46 vertices lie outside `{x, y}`). -/
theorem bipartite_girth10_card_ge_48 {V : Type*} [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (col : V → Bool) (hcol : ∀ ⦃u v : V⦄, K.Adj u v → col u ≠ col v)
    (x y : V) (hxy_col : col x ≠ col y)
    (hdeg : ∀ w : V, w ≠ x → w ≠ y → 3 ≤ K.degree w)
    (hne : ∃ u : V, u ≠ x ∧ u ≠ y)
    (no4 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 4)
    (no6 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 6)
    (no8 : ∀ (v : V) (c : K.Walk v v), c.IsCycle → c.length ≠ 8) :
    48 ≤ Fintype.card V := by
  have card_sdiff_ge : ∀ (A B : Finset V), A.card ≤ (A \ B).card + B.card := by
    intro A B
    calc A.card ≤ (A \ B ∪ B).card := Finset.card_le_card fun z hz => by
          by_cases h : z ∈ B
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, h⟩)
      _ ≤ (A \ B).card + B.card := Finset.card_union_le _ _
  -- Step 1: Define x' (unique neighbor of x if deg x = 1, else x) and similarly y'.
  have exists_uniq_nbr : ∀ z : V,
      ∃ z' : V, (K.degree z = 1 → K.Adj z z' ∧ ∀ w, K.Adj z w → w = z') ∧
        (K.degree z ≠ 1 → z' = z) := by
    intro z
    by_cases h1 : K.degree z = 1
    · have hcard : (K.neighborFinset z).card = 1 := by
        rw [card_neighborFinset_eq_degree, h1]
      obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp hcard
      refine ⟨z', fun _ => ⟨?_, ?_⟩, fun h => (h h1).elim⟩
      · exact (K.mem_neighborFinset z z').mp (by rw [hz']; exact mem_singleton_self z')
      · intro w hw
        have hmem : w ∈ K.neighborFinset z := (K.mem_neighborFinset z w).mpr hw
        rw [hz', mem_singleton] at hmem
        exact hmem
    · exact ⟨z, fun h => (h1 h).elim, fun _ => rfl⟩
  obtain ⟨x', hx'_one, hx'_ne⟩ := exists_uniq_nbr x
  obtain ⟨y', hy'_one, hy'_ne⟩ := exists_uniq_nbr y
  let bad4 : Finset V := {x, y, x', y'}
  -- Step 2: Show 5 ≤ Fintype.card V, hence ∃ u₀ ∉ bad4.
  have hcard5 : 5 ≤ Fintype.card V := by
    obtain ⟨u, hux, huy⟩ := hne
    have hdu : 3 ≤ (K.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree]; exact hdeg u hux huy
    have hv_ne : ((K.neighborFinset u) \ ({x, y} : Finset V)).Nonempty := by
      rw [← Finset.card_pos]
      have hle := card_sdiff_ge (K.neighborFinset u) {x, y}
      have h2 : ({x, y} : Finset V).card ≤ 2 := by
        calc ({x, y} : Finset V).card ≤ ({y} : Finset V).card + 1 := card_insert_le x {y}
          _ = 2 := by simp
      omega
    obtain ⟨v, hv⟩ := hv_ne
    obtain ⟨hv_nbr, hv_not⟩ := mem_sdiff.mp hv
    have huv : K.Adj u v := (K.mem_neighborFinset u v).mp hv_nbr
    have hvx : v ≠ x := fun h => hv_not (by simp [h])
    have hvy : v ≠ y := fun h => hv_not (by simp [h])
    have hw_ne : ((K.neighborFinset v).erase u).Nonempty := by
      rw [← Finset.card_pos, card_erase_of_mem ((K.mem_neighborFinset v u).mpr huv.symm),
          card_neighborFinset_eq_degree]
      have := hdeg v hvx hvy
      omega
    obtain ⟨w, hw⟩ := hw_ne
    obtain ⟨hwu, hwv⟩ := mem_erase.mp hw
    have hvw : K.Adj v w := (K.mem_neighborFinset v w).mp hwv
    have hu_not_nbr : u ∉ K.neighborFinset u := by
      rw [mem_neighborFinset]; exact K.loopless.irrefl u
    have hw_not_ins : w ∉ insert u (K.neighborFinset u) := by
      intro hmem
      rcases mem_insert.mp hmem with rfl | huw_mem
      · exact hwu rfl
      · have huw : K.Adj u w := (K.mem_neighborFinset u w).mp huw_mem
        exact hcol huw (bool_ne_ne_eq (hcol huv) (hcol hvw)).symm
    have h5 : 5 ≤ (insert w (insert u (K.neighborFinset u))).card := by
      rw [card_insert_of_notMem hw_not_ins, card_insert_of_notMem hu_not_nbr]
      omega
    exact h5.trans (Finset.card_le_univ _)
  have hu0_ex : (univ \ bad4).Nonempty := by
    rw [← Finset.card_pos]
    have hle := card_sdiff_ge univ bad4
    have h4 : bad4.card ≤ 4 := by
      calc bad4.card ≤ ({y, x', y'} : Finset V).card + 1 := card_insert_le x _
        _ ≤ ({x', y'} : Finset V).card + 1 + 1 := by gcongr; exact card_insert_le y _
        _ ≤ ({y'} : Finset V).card + 1 + 1 + 1 := by gcongr; exact card_insert_le x' _
        _ = 4 := by simp
    have huniv : (univ : Finset V).card = Fintype.card V := Finset.card_univ
    omega
  obtain ⟨u₀, hu₀_mem⟩ := hu0_ex
  have hu₀_not : u₀ ∉ bad4 := (mem_sdiff.mp hu₀_mem).2
  have hu₀_x : u₀ ≠ x := fun h => hu₀_not (by simp [bad4, h])
  have hu₀_y : u₀ ≠ y := fun h => hu₀_not (by simp [bad4, h])
  have hu₀_x' : u₀ ≠ x' := fun h => hu₀_not (by simp [bad4, h])
  have hu₀_y' : u₀ ≠ y' := fun h => hu₀_not (by simp [bad4, h])
  -- Step 3: Find a neighbor v₀ of u₀ outside bad4.
  let bad_adj : Finset V := if col x = col u₀ then {y, x'} else {x, y'}
  have hbad_adj_card : bad_adj.card ≤ 2 := by
    dsimp only [bad_adj]
    split_ifs
    · calc ({y, x'} : Finset V).card ≤ ({x'} : Finset V).card + 1 := card_insert_le y {x'}
        _ = 2 := by simp
    · calc ({x, y'} : Finset V).card ≤ ({y'} : Finset V).card + 1 := card_insert_le x {y'}
        _ = 2 := by simp
  have hbad_sub : ∀ w ∈ bad4, K.Adj u₀ w → w ∈ bad_adj := by
    intro w hw huw
    have hcw : col u₀ ≠ col w := hcol huw
    have hcases : w = x ∨ w = y ∨ w = x' ∨ w = y' := by simpa [bad4] using hw
    dsimp only [bad_adj]
    split_ifs with hcx
    · rcases hcases with rfl | rfl | rfl | rfl
      · exact (hcw hcx.symm).elim
      · simp
      · simp
      · by_cases hd : K.degree y = 1
        · have hyy' := hcol (hy'_one hd).1
          exact (hcw (hcx.symm.trans (bool_ne_ne_eq hxy_col hyy').symm)).elim
        · rw [hy'_ne hd]; simp
    · rcases hcases with rfl | rfl | rfl | rfl
      · simp
      · exact (hcw (bool_ne_ne_eq (Ne.symm hcx) hxy_col).symm).elim
      · by_cases hd : K.degree x = 1
        · have hxx' := hcol (hx'_one hd).1
          exact (hcw (bool_ne_ne_eq (Ne.symm hcx) hxx').symm).elim
        · rw [hx'_ne hd]; simp
      · simp
  have hv0_ex : ((K.neighborFinset u₀) \ bad_adj).Nonempty := by
    rw [← Finset.card_pos]
    have hle := card_sdiff_ge (K.neighborFinset u₀) bad_adj
    have hdu0 : 3 ≤ (K.neighborFinset u₀).card := by
      rw [card_neighborFinset_eq_degree]; exact hdeg u₀ hu₀_x hu₀_y
    omega
  obtain ⟨v₀, hv₀_mem⟩ := hv0_ex
  obtain ⟨hv₀_nbr, hv₀_not_adj⟩ := mem_sdiff.mp hv₀_mem
  have huv : K.Adj u₀ v₀ := (K.mem_neighborFinset u₀ v₀).mp hv₀_nbr
  have hv₀_not : v₀ ∉ bad4 := fun h => hv₀_not_adj (hbad_sub v₀ h huv)
  have hv₀_x : v₀ ≠ x := fun h => hv₀_not (by simp [bad4, h])
  have hv₀_y : v₀ ≠ y := fun h => hv₀_not (by simp [bad4, h])
  have hv₀_x' : v₀ ≠ x' := fun h => hv₀_not (by simp [bad4, h])
  have hv₀_y' : v₀ ≠ y' := fun h => hv₀_not (by simp [bad4, h])
  -- Helper: adjacency to a vertex ≠ z' forces 2 ≤ K.degree z.
  have hdeg_x_ge2 : ∀ w : V, w ≠ x' → K.Adj w x → 2 ≤ K.degree x := by
    intro w hwx' hwx
    have hge1 : 1 ≤ K.degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (K.mem_neighborFinset x w).mpr hwx.symm⟩
    have hne1 : K.degree x ≠ 1 := fun h1 => hwx' ((hx'_one h1).2 w hwx.symm)
    omega
  have hdeg_y_ge2 : ∀ w : V, w ≠ y' → K.Adj w y → 2 ≤ K.degree y := by
    intro w hwy' hwy
    have hge1 : 1 ≤ K.degree y := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (K.mem_neighborFinset y w).mpr hwy.symm⟩
    have hne1 : K.degree y ≠ 1 := fun h1 => hwy' ((hy'_one h1).2 w hwy.symm)
    omega
  -- Step 4: Orient {x, y} to match (u₀, v₀) and apply bipartite_girth10_of_edge.
  by_cases hcx : col x = col u₀
  · have hcy : col y = col v₀ := (bool_ne_ne_eq (hcx ▸ hxy_col).symm (hcol huv)).symm
    exact bipartite_girth10_of_edge K col hcol x y u₀ v₀ huv hcx hcy hdeg
      hu₀_x hv₀_y (hdeg_y_ge2 u₀ hu₀_y') (hdeg_x_ge2 v₀ hv₀_x') no4 no6 no8
  · have hcy : col y = col u₀ := bool_ne_ne_eq (Ne.symm hcx) hxy_col
    have hcx' : col x = col v₀ := (bool_ne_ne_eq hcx (hcol huv)).symm
    exact bipartite_girth10_of_edge K col hcol y x u₀ v₀ huv hcy hcx'
      (fun w hwy hwx => hdeg w hwx hwy)
      hu₀_y hv₀_x (hdeg_x_ge2 u₀ hu₀_x') (hdeg_y_ge2 v₀ hv₀_y') no4 no6 no8


end BankMoore

private theorem exists_edge_minimal_le {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (td : V → ℕ)
    (hdeg₀ : ∀ v : V, td v ≤ G₀.degree v) :
    ∃ K : SimpleGraph V, ∃ (_ : DecidableRel K.Adj),
      K ≤ G₀ ∧ (∀ v : V, td v ≤ K.degree v) ∧
      (∀ u v : V, K.Adj u v → td u + 1 ≤ K.degree u → td v + 1 ≤ K.degree v → False) := by
  suffices ∀ (m : ℕ) (K : SimpleGraph V) [DecidableRel K.Adj],
      K.edgeFinset.card = m → K ≤ G₀ → (∀ v : V, td v ≤ K.degree v) →
      ∃ K' : SimpleGraph V, ∃ (_ : DecidableRel K'.Adj),
        K' ≤ G₀ ∧ (∀ v : V, td v ≤ K'.degree v) ∧
        (∀ u v : V, K'.Adj u v → td u + 1 ≤ K'.degree u → td v + 1 ≤ K'.degree v → False) from
    this G₀.edgeFinset.card G₀ rfl le_rfl hdeg₀
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K _ hm hKle hdegK
    by_cases hred : ∃ u v : V, K.Adj u v ∧ td u + 1 ≤ K.degree u ∧ td v + 1 ≤ K.degree v
    · obtain ⟨u, v, huv, hdu, hdv⟩ := hred
      let K' : SimpleGraph V := K.deleteEdges ({s(u, v)} : Set (Sym2 V))
      have hK'le : K' ≤ K := SimpleGraph.deleteEdges_le _
      have hsub_e : K'.edgeFinset ⊆ K.edgeFinset := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono hK'le he
      have hmem_e : s(u, v) ∈ K.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      have hnot_e : s(u, v) ∉ K'.edgeFinset := by
        simp [K', SimpleGraph.mem_edgeFinset]
      have hcard_lt : K'.edgeFinset.card < m := by
        rw [← hm]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_e, fun heq => hnot_e (heq ▸ hmem_e)⟩)
      have hdegK' : ∀ w : V, td w ≤ K'.degree w := by
        intro w
        by_cases hwu : w = u
        · subst hwu
          have hnf : K'.neighborFinset w = (K.neighborFinset w).erase v := by
            ext z
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, K', SimpleGraph.deleteEdges_adj,
              Set.mem_singleton_iff]
            constructor
            · rintro ⟨hadj, hne⟩
              refine ⟨fun hzv => hne (by rw [hzv]), hadj⟩
            · rintro ⟨hzv, hadj⟩
              refine ⟨hadj, fun heq => ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
              · exact hzv rfl
              · exact huv.ne h1
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
            Finset.card_erase_of_mem ((K.mem_neighborFinset w v).mpr huv),
            SimpleGraph.card_neighborFinset_eq_degree]
          omega
        · by_cases hwv : w = v
          · subst hwv
            have hnf : K'.neighborFinset w = (K.neighborFinset w).erase u := by
              ext z
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, K', SimpleGraph.deleteEdges_adj,
                Set.mem_singleton_iff]
              constructor
              · rintro ⟨hadj, hne⟩
                refine ⟨fun hzu => hne (by rw [hzu, Sym2.eq_swap]), hadj⟩
              · rintro ⟨hzu, hadj⟩
                refine ⟨hadj, fun heq => ?_⟩
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, rfl⟩
                · exact huv.ne.symm h1
                · exact hzu rfl
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
              Finset.card_erase_of_mem ((K.mem_neighborFinset w u).mpr huv.symm),
              SimpleGraph.card_neighborFinset_eq_degree]
            omega
          · have hnf : K'.neighborFinset w = K.neighborFinset w := by
              ext z
              simp only [SimpleGraph.mem_neighborFinset, K', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              refine ⟨fun h => h.1, fun hadj => ⟨hadj, fun heq => ?_⟩⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hwu h1
              · exact hwv h1
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, SimpleGraph.card_neighborFinset_eq_degree]
            exact hdegK w
      exact ih K'.edgeFinset.card hcard_lt K' rfl (hK'le.trans hKle) hdegK'
    · exact ⟨K, inferInstance, hKle, hdegK, fun u v huv hdu hdv => hred ⟨u, v, huv, hdu, hdv⟩⟩

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (col : V → Bool) (x y : V),
    (∀ u v, G.Adj u v → col u ≠ col v) →
    col x ≠ col y → ¬ G.Adj x y →
    (∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v) →
    (∀ u v, G.Adj u v → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      4 ≤ G.degree u → 4 ≤ G.degree v → False) →
    (∀ v, v ≠ x → v ≠ y → (G.Adj v x ∨ G.Adj v y) → G.degree v = 3) →
    (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 6) →
    34 ≤ Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V),
    x ≠ y → ¬ G.Adj x y →
    2 ≤ G.degree x → 2 ≤ G.degree y →
    (∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v) →
    (∀ u v, G.Adj u v →
      (u = x ∨ u = y → 3 ≤ G.degree u) → (u ≠ x → u ≠ y → 4 ≤ G.degree u) →
      (v = x ∨ v = y → 3 ≤ G.degree v) → (v ≠ x → v ≠ y → 4 ≤ G.degree v) → False) →
    (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∀ p : G.Walk x y, p.IsPath → p.length ≠ 2 ∧ p.length ≠ 6) →
    20 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    let n := Fintype.card V
    let covered (u v : V) := ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges
    let bad (u v : V) := G.Adj u v ∧ ¬ covered u v
    let bank (u v : V) (T : Set V) := T.Nonempty ∧ u ∉ T ∧ v ∉ T ∧ T.ncard + 2 < n ∧
      ∀ x ∈ T, ∀ y, G.Adj x y → y ∈ T ∨ y = u ∨ y = v
    3 ≤ G.minDegree → 134 ≤ n →
    (∃ u v : V, ∀ w : G.Walk u v, 4 ≤ w.length) →
    (∀ a b, bad a b → G.degree a = 3 ∧ (∀ c, bad a c → b = c)) →
    (∀ a b, bad a b → ∀ T, bank a b T →
      20 ≤ T.ncard ∧ ((G.induce T).Colorable 2 → 66 ≤ T.ncard) ∧
      (G.induce T).Connected ∧ (∃! x : T, G.Adj a x.val) ∧ (∃! y : T, G.Adj b y.val)) →
    (∃ a b : V, ∃ C D : Set V, bad a b ∧ bank a b C ∧ bank a b D ∧ Disjoint C D ∧
      (∀ z : V, z ∈ C ∨ z ∈ D ∨ z = a ∨ z = b) ∧
      C.ncard ≤ D.ncard ∧ 66 ≤ C.ncard ∧
      (G.induce C).Colorable 2 ∧ ¬ (G.induce D).Colorable 2 ∧
      (∀ u ∈ C, ∀ v, G.Adj u v → covered u v) ∧
      (∃ x y : C, G.Adj a x.val ∧ G.Adj b y.val ∧ x ≠ y ∧ ¬ G.Adj x.val y.val ∧
        ∃ R₁ R₂ : Set V, Disjoint R₁ R₂ ∧ R₁ ⊆ C ∧ R₂ ⊆ C ∧
          x.val ∉ R₁ ∧ y.val ∉ R₁ ∧ x.val ∉ R₂ ∧ y.val ∉ R₂ ∧
          32 ≤ R₁.ncard ∧ 32 ≤ R₂.ncard ∧ R₁.ncard + R₂.ncard + 2 ≤ C.ncard ∧
          (∀ R ∈ ({R₁, R₂} : Set (Set V)), ∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v = x.val ∨ v = y.val)) ∧
      (∀ u v : C, G.Adj u.val v.val → ∃ (k : ℕ) (p q : G.Walk a b),
        4 ≤ k ∧ p.IsPath ∧ q.IsPath ∧ 5 ≤ p.length ∧ 5 ≤ q.length ∧
        p.length + q.length = 2 ^ k + 1 ∧ s(u.val, v.val) ∈ p.edges ∧
        ¬ Even p.length ∧ Even q.length ∧
        (∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ C) ∧
        (∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ D))) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    let n := Fintype.card V
    let covered (u v : V) := ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges
    let bad (u v : V) := G.Adj u v ∧ ¬ covered u v
    let bank (u v : V) (T : Set V) := T.Nonempty ∧ u ∉ T ∧ v ∉ T ∧ T.ncard + 2 < n ∧
      ∀ x ∈ T, ∀ y, G.Adj x y → y ∈ T ∨ y = u ∨ y = v
    let path (u v : V) (T : Set V) (l : ℕ) := ∃ p : G.Walk u v, p.IsPath ∧ p.length = l ∧
      ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∈ T
    3 ≤ G.minDegree → 42 ≤ n →
    (∃ u v : V, ∀ w : G.Walk u v, 4 ≤ w.length) →
    (∀ a b, bad a b → G.degree a = 3 ∧ (∀ c, bad a c → b = c)) →
    (∀ a b, bad a b → ∀ T, bank a b T →
      20 ≤ T.ncard ∧ ((G.induce T).Colorable 2 → 66 ≤ T.ncard) ∧
      (G.induce T).Connected ∧ (∃! x : T, G.Adj a x.val) ∧ (∃! y : T, G.Adj b y.val) ∧
      (∃ k : ℕ, 2 ≤ k ∧ path a b T (2 ^ k + 1))) →
    (∃ a b : V, ∃ C D : Set V, bad a b ∧ bank a b C ∧ bank a b D ∧ Disjoint C D ∧
      (∀ z : V, z ∈ C ∨ z ∈ D ∨ z = a ∨ z = b) ∧
      C.ncard ≤ D.ncard ∧ 20 ≤ C.ncard ∧
      ¬ (G.induce C).Colorable 2 ∧
      (∀ u ∈ C, ∀ v, G.Adj u v → covered u v) ∧
      (∃ x y : C, G.Adj a x.val ∧ G.Adj b y.val ∧ x ≠ y ∧ ¬ G.Adj x.val y.val ∧
        2 ≤ (G.induce C).degree x ∧ 2 ≤ (G.induce C).degree y ∧
        (∀ v : C, v ≠ x → v ≠ y → 3 ≤ (G.induce C).degree v) ∧
        (∀ p : (G.induce C).Walk x y, p.IsPath → ∀ k : ℕ, 1 ≤ k → p.length + 2 ≠ 2 ^ k))) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

section Glue

private theorem bipartite_comp_card_ge_34 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hH1 : H1)
    (noDyadic : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w), 2 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k)
    {C R : Set V} {col : C → Bool} {x y : C}
    (hcol : ∀ u v : C, G.Adj u.val v.val → col u ≠ col v)
    (hcol_xy : col x ≠ col y) (hxy_ne : x.val ≠ y.val) (hxy_nadj : ¬ G.Adj x.val y.val)
    (hRne : R.Nonempty) (hRsub : R ⊆ {i | i ∈ C ∧ i ≠ x.val ∧ i ≠ y.val})
    (hRdeg : ∀ u : (insert x.val (insert y.val R) : Set V),
      u.val ≠ x.val → u.val ≠ y.val → 3 ≤ (G.induce (insert x.val (insert y.val R))).degree u) :
    32 ≤ R.ncard := by
  let T : Set V := insert x.val (insert y.val R)
  have hTC : T ⊆ C := Set.insert_subset x.property (Set.insert_subset y.property (fun _ hz => (hRsub hz).1))
  let x' : T := ⟨x.val, Set.mem_insert _ _⟩
  let y' : T := ⟨y.val, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  let colT : T → Bool := fun z => col ⟨z.val, hTC z.property⟩
  let td : T → ℕ := fun v => if v = x' ∨ v = y' then 0 else 3
  have hdeg₀ : ∀ v : T, td v ≤ (G.induce T).degree v := by
    intro v
    dsimp [td]
    split_ifs with hxy
    · exact Nat.zero_le _
    · exact hRdeg v (fun h => hxy (Or.inl (Subtype.ext h))) (fun h => hxy (Or.inr (Subtype.ext h)))
  obtain ⟨K, _, hKle, hdegK, hminK⟩ := exists_edge_minimal_le (G.induce T) td hdeg₀
  have hKcol : ∀ u v : T, K.Adj u v → colT u ≠ colT v := fun u v huv => hcol _ _ (hKle huv)
  have hKxy_col : colT x' ≠ colT y' := hcol_xy
  have hKxy_nadj : ¬ K.Adj x' y' := fun h => hxy_nadj (hKle h)
  have hKdeg3 : ∀ v : T, v ≠ x' → v ≠ y' → 3 ≤ K.degree v := fun v hvx hvy => by
    have := hdegK v; dsimp [td] at this; rwa [if_neg (fun h => h.elim hvx hvy)] at this
  have hKdeg4 : ∀ u v : T, K.Adj u v → u ≠ x' → u ≠ y' → v ≠ x' → v ≠ y' →
      4 ≤ K.degree u → 4 ≤ K.degree v → False := fun u v huv hux huy hvx hvy hdu hdv =>
    hminK u v huv (by dsimp [td]; rw [if_neg (fun h => h.elim hux huy)]; exact hdu)
      (by dsimp [td]; rw [if_neg (fun h => h.elim hvx hvy)]; exact hdv)
  have hKnbr : ∀ v : T, v ≠ x' → v ≠ y' → (K.Adj v x' ∨ K.Adj v y') → K.degree v = 3 := by
    intro v hvx hvy hadj
    have hge3 := hKdeg3 v hvx hvy
    have hle3 : K.degree v ≤ 3 := by
      by_contra hgt
      have hge4 : 4 ≤ K.degree v := by omega
      rcases hadj with hvx' | hvy'
      · have hdx1 : 1 ≤ K.degree x' := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (K.mem_neighborFinset x' v).mpr hvx'.symm⟩
        exact hminK v x' hvx' (by dsimp [td]; rw [if_neg (fun h => h.elim hvx hvy)]; exact hge4)
          (by dsimp [td]; rw [if_pos (Or.inl rfl)]; exact hdx1)
      · have hdy1 : 1 ≤ K.degree y' := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (K.mem_neighborFinset y' v).mpr hvy'.symm⟩
        exact hminK v y' hvy' (by dsimp [td]; rw [if_neg (fun h => h.elim hvx hvy)]; exact hge4)
          (by dsimp [td]; rw [if_pos (Or.inr rfl)]; exact hdy1)
    omega
  have hnoCyc : ∀ (w : T) (c : K.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16 := by
    intro w c hc
    let emb : K →g G := (SimpleGraph.Embedding.induce T).toHom.comp (SimpleGraph.Hom.ofLE hKle)
    have hinj : Function.Injective emb := Subtype.val_injective
    refine ⟨fun h4 => noDyadic ⟨2, w.val, c.map emb, by decide, hc.map hinj, (Walk.length_map emb c).trans h4⟩,
      fun h8 => noDyadic ⟨3, w.val, c.map emb, by decide, hc.map hinj, (Walk.length_map emb c).trans h8⟩,
      fun h16 => noDyadic ⟨4, w.val, c.map emb, by decide, hc.map hinj, (Walk.length_map emb c).trans h16⟩⟩
  have hcard34 : 34 ≤ Fintype.card T := by
    by_cases hC6 : ∃ (w : T) (c : K.Walk w w), c.IsCycle ∧ c.length = 6
    · exact hH1 T K colT x' y' hKcol hKxy_col hKxy_nadj hKdeg3 hKdeg4 hKnbr hnoCyc hC6
    · obtain ⟨r0, hr0⟩ := hRne
      have hne : ∃ u : T, u ≠ x' ∧ u ≠ y' :=
        ⟨⟨r0, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hr0)⟩,
          fun h => (hRsub hr0).2.1 (congrArg Subtype.val h),
          fun h => (hRsub hr0).2.2 (congrArg Subtype.val h)⟩
      have h48 := bipartite_girth10_card_ge_48 K colT (fun _ _ h => hKcol _ _ h) x' y' hKxy_col hKdeg3 hne
        (fun w c hc => (hnoCyc w c hc).1)
        (fun w c hc h6 => hC6 ⟨w, c, hc, h6⟩)
        (fun w c hc => (hnoCyc w c hc).2.1)
      omega
  have hTcard : Fintype.card T = R.ncard + 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hxR : x.val ∉ R := fun h => (hRsub h).2.1 rfl
    have hyR : y.val ∉ R := fun h => (hRsub h).2.2 rfl
    dsimp [T]
    rw [Set.ncard_insert_of_notMem (by simp [hxy_ne, hxR]), Set.ncard_insert_of_notMem hyR]
  omega

private theorem general_bank_card_ge_20 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hH2 : H2) {a b : V} (hab : G.Adj a b) (hmin : 3 ≤ G.minDegree)
    (noDyadic : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w), 2 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k)
    (uncov_ab : ¬ ∃ (k : ℕ) (w : V) (cy : G.Walk w w),
      1 ≤ k ∧ cy.IsCycle ∧ cy.length = 2 ^ k + 1 ∧ s(a, b) ∈ cy.edges)
    {C : Set V} (haC : a ∉ C) (hbC : b ∉ C)
    (hCbd : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v = a ∨ v = b)
    {x y : C} (hx : G.Adj a x.val) (hux : ∀ z : C, G.Adj a z.val → z = x)
    (hy : G.Adj b y.val) (huy : ∀ z : C, G.Adj b z.val → z = y) :
    20 ≤ C.ncard := by
  obtain ⟨hxy_ne, hxy_nadj, hdx, hdy, hdv, hno_path, hno_cyc⟩ :=
    bank_induced_props hab hmin noDyadic uncov_ab haC hbC hCbd hx hux hy huy
  let td : C → ℕ := fun v => if v = x ∨ v = y then 2 else 3
  have hdeg₀ : ∀ v : C, td v ≤ (G.induce C).degree v := by
    intro v; dsimp [td]; split_ifs with hxy
    · rcases hxy with rfl | rfl
      · exact hdx
      · exact hdy
    · exact hdv v (fun h => hxy (Or.inl h)) (fun h => hxy (Or.inr h))
  obtain ⟨K, _, hKle, hdegK, hminK⟩ := exists_edge_minimal_le (G.induce C) td hdeg₀
  have hKdx : 2 ≤ K.degree x := by have := hdegK x; dsimp [td] at this; rwa [if_pos (Or.inl rfl)] at this
  have hKdy : 2 ≤ K.degree y := by have := hdegK y; dsimp [td] at this; rwa [if_pos (Or.inr rfl)] at this
  have hKdv : ∀ v : C, v ≠ x → v ≠ y → 3 ≤ K.degree v := fun v hvx hvy => by
    have := hdegK v; dsimp [td] at this; rwa [if_neg (fun h => h.elim hvx hvy)] at this
  have hKmin : ∀ u v : C, K.Adj u v →
      (u = x ∨ u = y → 3 ≤ K.degree u) → (u ≠ x → u ≠ y → 4 ≤ K.degree u) →
      (v = x ∨ v = y → 3 ≤ K.degree v) → (v ≠ x → v ≠ y → 4 ≤ K.degree v) → False := by
    intro u v huv hu1 hu2 hv1 hv2
    refine hminK u v huv ?_ ?_
    · dsimp [td]; split_ifs with h
      · exact hu1 h
      · exact hu2 (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
    · dsimp [td]; split_ifs with h
      · exact hv1 h
      · exact hv2 (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
  have hKnoCyc : ∀ (w : C) (c : K.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16 := by
    intro w c hc
    let emb : K →g G.induce C := SimpleGraph.Hom.ofLE hKle
    refine ⟨fun h4 => hno_cyc 2 w (c.map emb) (by decide) (hc.map Function.injective_id) ((Walk.length_map emb c).trans h4),
      fun h8 => hno_cyc 3 w (c.map emb) (by decide) (hc.map Function.injective_id) ((Walk.length_map emb c).trans h8),
      fun h16 => hno_cyc 4 w (c.map emb) (by decide) (hc.map Function.injective_id) ((Walk.length_map emb c).trans h16)⟩
  have hKnoXY : ∀ p : K.Walk x y, p.IsPath → p.length ≠ 2 ∧ p.length ≠ 6 := by
    intro p hp
    let emb : K →g G.induce C := SimpleGraph.Hom.ofLE hKle
    refine ⟨fun h2 => hno_path (p.map emb) (hp.map Function.injective_id) 2 (by decide)
        (by rw [Walk.length_map, h2]; rfl),
      fun h6 => hno_path (p.map emb) (hp.map Function.injective_id) 3 (by decide)
        (by rw [Walk.length_map, h6]; rfl)⟩
  have hcard20 := hH2 C K x y hxy_ne (fun h => hxy_nadj (hKle h)) hKdx hKdy hKdv hKmin hKnoCyc hKnoXY
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard20

end Glue

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1.H1 := by
  intro hH1 hH2 hH3 hH4 V G _ _
  dsimp only
  intro hmin hexBad hports hspan hbanks
  classical
  by_contra noDyadic
  let n := Fintype.card V
  let covered (u v : V) := ∃ (k : ℕ) (w : V) (c : G.Walk w w),
    1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges
  let bad (u v : V) := G.Adj u v ∧ ¬ covered u v
  let bank (u v : V) (T : Set V) := T.Nonempty ∧ u ∉ T ∧ v ∉ T ∧ T.ncard + 2 < n ∧
    ∀ x ∈ T, ∀ y, G.Adj x y → y ∈ T ∨ y = u ∨ y = v
  -- Helper: every bank `T` has `20 ≤ T.ncard` (from H2) and if bipartite, `66 ≤ T.ncard` (from H1 + BipMoore48).
  have hbank_ge20 : ∀ a b, bad a b → ∀ T, bank a b T → 20 ≤ T.ncard := by
    intro a b hab T hT
    obtain ⟨_, ⟨x, hx, hux⟩, ⟨y, hy, huy⟩, _⟩ := hbanks a b hab T hT
    exact general_bank_card_ge_20 hH2 hab.1 hmin noDyadic hab.2 hT.2.1 hT.2.2.1 hT.2.2.2.2 hx hux hy huy
  have hbank_bip66 : ∀ a b, bad a b → ∀ T, bank a b T → (G.induce T).Colorable 2 →
      ∃ (x y : T), G.Adj a x.val ∧ G.Adj b y.val ∧ x ≠ y ∧ ¬ G.Adj x.val y.val ∧
        ∃ R₁ R₂ : Set V, Disjoint R₁ R₂ ∧ R₁ ⊆ T ∧ R₂ ⊆ T ∧
          x.val ∉ R₁ ∧ y.val ∉ R₁ ∧ x.val ∉ R₂ ∧ y.val ∉ R₂ ∧
          32 ≤ R₁.ncard ∧ 32 ≤ R₂.ncard ∧ R₁.ncard + R₂.ncard + 2 ≤ T.ncard ∧
          (∀ R ∈ ({R₁, R₂} : Set (Set V)), ∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v = x.val ∨ v = y.val) ∧
          66 ≤ T.ncard := by
    intro a b hab T hT hbipT
    obtain ⟨_, ⟨x, hx, hux⟩, ⟨y, hy, huy⟩, hodd, hspec, _⟩ := hbanks a b hab T hT
    have hodd' : ∃ (j : ℕ) (r : G.Walk a b), 2 ≤ j ∧ r.IsPath ∧ r.length = 2 ^ j + 1 ∧
        ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∈ T := by
      obtain ⟨j, hj, r, hr, hrl, hrin⟩ := hodd; exact ⟨j, r, hj, hr, hrl, hrin⟩
    have hspec' : (∃ (k : ℕ) (p : G.Walk a b), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k + 2 ∧
          ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ T) ∨
        (18 ≤ T.ncard ∧
          (∀ x' y' : T, G.Adj a x'.val → G.Adj b y'.val →
            ¬ (G.induce {i | i ∈ T ∧ i ≠ x'.val ∧ i ≠ y'.val}).Connected)) := by
      rcases hspec with ⟨k, hk, p, hp, hpl, hpin⟩ | ⟨h18, hdisc, _⟩
      · exact Or.inl ⟨k, p, hk, hp, hpl, hpin⟩
      · exact Or.inr ⟨h18, hdisc⟩
    obtain ⟨col, R₁, R₂, hcol, hcol_xy, hxy_ne, hxy_nadj, hR₁ne, hR₂ne, hdisjR, hR₁sub, hR₂sub, hRprops, hcard_le⟩ :=
      bipartite_bank_two_components hab.1 hmin noDyadic hab.2 hT.2.1 hT.2.2.1 hT.2.2.2.2
        hx hux hy huy hodd' hspec' hbipT
    have hR₁32 : 32 ≤ R₁.ncard :=
      bipartite_comp_card_ge_34 hH1 noDyadic hcol hcol_xy hxy_ne hxy_nadj hR₁ne hR₁sub
        (hRprops R₁ (by simp)).2
    have hR₂32 : 32 ≤ R₂.ncard :=
      bipartite_comp_card_ge_34 hH1 noDyadic hcol hcol_xy hxy_ne hxy_nadj hR₂ne hR₂sub
        (hRprops R₂ (by simp)).2
    refine ⟨x, y, hx, hy, fun h => hxy_ne (congrArg Subtype.val h), hxy_nadj,
      R₁, R₂, hdisjR, fun _ h => (hR₁sub h).1, fun _ h => (hR₂sub h).1,
      fun h => (hR₁sub h).2.1 rfl, fun h => (hR₁sub h).2.2 rfl,
      fun h => (hR₂sub h).2.1 rfl, fun h => (hR₂sub h).2.2 rfl,
      hR₁32, hR₂32, hcard_le, fun R hR => (hRprops R hR).1, by omega⟩
  -- Extract a minimal bank `(a, b, C, D)` where every edge touching `C` is covered!
  have hexBad' : ∃ a b : V, G.Adj a b ∧ ¬ covered a b := hexBad
  have hports' : ∀ a b : V, (G.Adj a b ∧ ¬ covered a b) →
      G.degree a = 3 ∧ (∀ c : V, (G.Adj a c ∧ ¬ covered a c) → b = c) ∧
      ∃ S : Set V, a ∈ S ∧ b ∈ S ∧ (∃ x ∈ S, x ≠ a ∧ x ≠ b) ∧ (∃ y : V, y ∉ S) ∧
        ∀ x ∈ S, x ≠ a → x ≠ b → ∀ y ∉ S, ¬ G.Adj x y := hports
  have hconn_banks : ∀ a b : V, (G.Adj a b ∧ ¬ covered a b) → ∀ T : Set V, bank a b T →
      (G.induce T).Connected ∧ (∃! x : T, G.Adj a x.val) ∧ (∃! y : T, G.Adj b y.val) := by
    intro a b hab T hT
    obtain ⟨hc, hx, hy, _⟩ := hbanks a b hab T hT
    exact ⟨hc, hx, hy⟩
  obtain ⟨a, b, C, D, hab, hCbank, hDbank, hdisjCD, hcoverCD, hsum_n, hCleD, hnoBadC⟩ :=
    exists_minimal_bank_all_covered hexBad' hports' hconn_banks
  have hCall_cov : ∀ u ∈ C, ∀ v, G.Adj u v → covered u v := fun u hu v huv =>
    Classical.byContradiction (fun h => hnoBadC u hu v ⟨huv, h⟩)
  obtain ⟨hCconn, ⟨xC, hxC, huxC⟩, ⟨yC, hyC, huyC⟩, ⟨kC, hkC, pC, hpC, hpCl, hpCin⟩, _⟩ := hbanks a b hab C hCbank
  obtain ⟨hDconn, ⟨xD, hxD, huxD⟩, ⟨yD, hyD, huyD⟩, ⟨kD, hkD, pD, hpD, hpDl, hpDin⟩, _⟩ := hbanks a b hab D hDbank
  have hdiam4 : ∃ u v : V, ∀ w : G.Walk u v, 4 ≤ w.length :=
    diam_ge_four_of_bad_edge hab.1 hmin noDyadic hab.2 hCbank.2.1 hCbank.2.2.1 hCbank.2.2.2.2
      hDbank.2.1 hDbank.2.2.1 hDbank.2.2.2.2 hdisjCD hxC huxC hyC huyC hxD huxD hyD huyD
  have hports_all : ∀ u v, bad u v → G.degree u = 3 ∧ (∀ c, bad u c → v = c) := fun u v huv =>
    ⟨(hports u v huv).1, (hports u v huv).2.1⟩
  have hbank_bip66_card : ∀ u v, bad u v → ∀ T, bank u v T → (G.induce T).Colorable 2 → 66 ≤ T.ncard := by
    intro u v huv T hT hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h66⟩ := hbank_bip66 u v huv T hT hb
    exact h66
  by_cases hbipC : (G.induce C).Colorable 2
  · obtain ⟨x, y, hx, hy, hxy, hxy_nadj, R₁, R₂, hdisjR, hR₁C, hR₂C, hxR₁, hyR₁, hxR₂, hyR₂,
        hR₁32, hR₂32, hRsum, hRbd, hC66⟩ := hbank_bip66 a b hab C hCbank hbipC
    have hnot_bipD : ¬ (G.induce D).Colorable 2 := fun hbipD =>
      not_both_banks_bipartite hab.1 (hports a b hab).1 (hports a b hab).2.1 noDyadic hab.2
        hCbank.2.2.2.2 hDbank.2.2.2.2 hCbank.2.2.1 hDbank.2.2.1 hdisjCD
        hxC huxC huyC hxD huxD huyD
        ⟨kC, pC, hkC, hpC, hpCl, hpCin⟩ ⟨kD, pD, hkD, hpD, hpDl, hpDin⟩ hbipC hbipD
    have hedge_cov : ∀ u v : C, G.Adj u.val v.val → ∃ (k : ℕ) (p q : G.Walk a b),
        4 ≤ k ∧ p.IsPath ∧ q.IsPath ∧ 5 ≤ p.length ∧ 5 ≤ q.length ∧
        p.length + q.length = 2 ^ k + 1 ∧ s(u.val, v.val) ∈ p.edges ∧
        ¬ Even p.length ∧ Even q.length ∧
        (∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ C) ∧
        (∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ D) := by
      intro u v huv
      obtain ⟨k, p, q, hk4, hp, hq, hp5, hq5, hsum, hedge, hp_odd, hq_ev, hpC', hqD'⟩ :=
        minimal_bipartite_bank_edge_covered hab.1 (hports a b hab).1 noDyadic hab.2
          hCbank.2.2.2.2 hDbank.2.2.2.2 hCbank.2.1 hCbank.2.2.1 hDbank.2.2.1 hdisjCD
          hxC huxC huyC hxD ⟨kC, pC, hkC, hpC, hpCl, hpCin⟩ hbipC hnoBadC
          u.property v.property huv
      exact ⟨k, p, q, hk4, hp, hq, hp5, hq5, hsum, hedge, Nat.not_even_iff_odd.mpr hp_odd, hq_ev, hpC', hqD'⟩
    exact noDyadic (hH3 V G hmin (by omega) hdiam4 hports_all
      (fun u v huv T hT =>
        ⟨hbank_ge20 u v huv T hT, hbank_bip66_card u v huv T hT,
          (hbanks u v huv T hT).1, (hbanks u v huv T hT).2.1, (hbanks u v huv T hT).2.2.1⟩)
      ⟨a, b, C, D, hab, hCbank, hDbank, hdisjCD, hcoverCD, hCleD, hC66, hbipC, hnot_bipD, hCall_cov,
        ⟨x, y, hx, hy, hxy, hxy_nadj, R₁, R₂, hdisjR, hR₁C, hR₂C, hxR₁, hyR₁, hxR₂, hyR₂, hR₁32, hR₂32, hRsum, hRbd⟩,
        hedge_cov⟩)
  · have hC20 : 20 ≤ C.ncard := hbank_ge20 a b hab C hCbank
    obtain ⟨hxy_ne, hxy_nadj, hdx, hdy, hdv, hno_path, _⟩ :=
      bank_induced_props hab.1 hmin noDyadic hab.2 hCbank.2.1 hCbank.2.2.1 hCbank.2.2.2.2 hxC huxC hyC huyC
    exact noDyadic (hH4 V G hmin (by omega) hdiam4 hports_all
      (fun u v huv T hT =>
        ⟨hbank_ge20 u v huv T hT, hbank_bip66_card u v huv T hT,
          (hbanks u v huv T hT).1, (hbanks u v huv T hT).2.1, (hbanks u v huv T hT).2.2.1, (hbanks u v huv T hT).2.2.2.1⟩)
      ⟨a, b, C, D, hab, hCbank, hDbank, hdisjCD, hcoverCD, hCleD, hC20, hbipC, hCall_cov,
        ⟨xC, yC, hxC, hyC, hxy_ne, hxy_nadj, hdx, hdy, hdv, hno_path⟩⟩)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H1_R1
