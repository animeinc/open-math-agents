import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R3
import Mathlib

namespace W2DiamTwo

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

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

private theorem cycle8 {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : [v1, v2, v3, v4, v5, v6, v7, v0].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨v0, .cons e0 (.cons e1 (.cons e2 (.cons e3
    (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma common_unique (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y p q : V} (hxy : x ≠ y)
    (hxp : G.Adj x p) (hyp : G.Adj y p) (hxq : G.Adj x q) (hyq : G.Adj y q) : p = q := by
  by_contra hpq
  exact no4 (cycle4 hxp.ne hxy hxq.ne hyp.ne.symm hpq hyq.ne hxp hyp.symm hyq hxq.symm)

private lemma exists_common_of_diam2 (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) : ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  obtain ⟨p, hp⟩ := diam2 u v
  cases p with
  | nil => exact (huv rfl).elim
  | cons h1 p1 =>
    cases p1 with
    | nil => exact (hnadj h1).elim
    | cons h2 p2 =>
      cases p2 with
      | nil => exact ⟨_, h1, h2.symm⟩
      | cons _ _ =>
        simp only [Walk.length_cons] at hp
        omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The second-neighbourhood branch of `y ∈ N(x)` away from `{x} ∪ N(x)`. -/
private def branch (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (G.neighborFinset y).filter fun u => u ≠ x ∧ ¬ G.Adj x u

private lemma mem_branch {x y u : V} :
    u ∈ branch G x y ↔ G.Adj y u ∧ u ≠ x ∧ ¬ G.Adj x u := by
  simp [branch, G.mem_neighborFinset]

private lemma branch_disjoint (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y1 y2 u : V} (h1 : G.Adj x y1) (h2 : G.Adj x y2) (hne : y1 ≠ y2)
    (hu1 : u ∈ branch G x y1) (hu2 : u ∈ branch G x y2) : False := by
  rw [mem_branch] at hu1 hu2
  exact hne (common_unique no4 hu1.2.1.symm h1 hu1.1.symm h2 hu2.1.symm)

private lemma branch_ne (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y1 y2 u1 u2 : V} (h1 : G.Adj x y1) (h2 : G.Adj x y2) (hne : y1 ≠ y2)
    (hu1 : u1 ∈ branch G x y1) (hu2 : u2 ∈ branch G x y2) : u1 ≠ u2 :=
  fun eq => branch_disjoint no4 h1 h2 hne hu1 (eq ▸ hu2)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma nbr_in_N_unique (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y z1 z2 : V} (hxy : G.Adj x y) (hz1 : G.Adj x z1) (hy1 : G.Adj y z1)
    (hz2 : G.Adj x z2) (hy2 : G.Adj y z2) : z1 = z2 :=
  common_unique no4 hxy.ne hz1 hy1 hz2 hy2

private lemma card_branch_of_no_tri {x y : V} (hxy : G.Adj x y)
    (hno : ∀ z, G.Adj x z → ¬ G.Adj y z) :
    (branch G x y).card = G.degree y - 1 := by
  have heq : branch G x y = (G.neighborFinset y).erase x := by
    ext u
    simp only [mem_branch, mem_erase, G.mem_neighborFinset]
    constructor
    · rintro ⟨hyu, hux, _⟩; exact ⟨hux, hyu⟩
    · rintro ⟨hux, hyu⟩; exact ⟨hyu, hux, fun hxu => hno u hxu hyu⟩
  rw [heq, card_erase_of_mem ((G.mem_neighborFinset _ _).2 hxy.symm), card_neighborFinset_eq_degree]

private lemma card_branch_of_tri (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y y' : V} (hxy : G.Adj x y) (hxy' : G.Adj x y') (hyy' : G.Adj y y') :
    (branch G x y).card = G.degree y - 2 := by
  have heq : branch G x y = ((G.neighborFinset y).erase x).erase y' := by
    ext u
    simp only [mem_branch, mem_erase, G.mem_neighborFinset]
    constructor
    · rintro ⟨hyu, hux, hnxu⟩
      exact ⟨fun eq => hnxu (eq ▸ hxy'), hux, hyu⟩
    · rintro ⟨huy', hux, hyu⟩
      exact ⟨hyu, hux, fun hxu => huy' (nbr_in_N_unique no4 hxy hxu hyu hxy' hyy')⟩
  have hmem1 : x ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).2 hxy.symm
  have hmem2 : y' ∈ (G.neighborFinset y).erase x :=
    mem_erase.mpr ⟨hxy'.ne.symm, (G.mem_neighborFinset _ _).2 hyy'⟩
  rw [heq, card_erase_of_mem hmem2, card_erase_of_mem hmem1, card_neighborFinset_eq_degree]
  omega

private lemma card_branch_ge (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y : V} (hxy : G.Adj x y) :
    G.degree y - 2 ≤ (branch G x y).card := by
  by_cases htri : ∃ y', G.Adj x y' ∧ G.Adj y y'
  · obtain ⟨y', hxy', hyy'⟩ := htri
    rw [card_branch_of_tri no4 hxy hxy' hyy']
  · push Not at htri
    rw [card_branch_of_no_tri hxy htri]
    omega

private lemma matching_exists_unique (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {x y1 y2 u : V} (h1 : G.Adj x y1) (h2 : G.Adj x y2) (hne : y1 ≠ y2) (hnadj : ¬ G.Adj y1 y2)
    (hu : u ∈ branch G x y1) :
    ∃! v : V, v ∈ branch G x y2 ∧ G.Adj u v := by
  have hu' := mem_branch.mp hu
  have huy2 : u ≠ y2 := fun eq => hu'.2.2 (eq ▸ h2)
  have hnuy2 : ¬ G.Adj u y2 := fun e =>
    branch_disjoint no4 h1 h2 hne hu (mem_branch.mpr ⟨e.symm, hu'.2.1, hu'.2.2⟩)
  obtain ⟨v, huv, hy2v⟩ := exists_common_of_diam2 diam2 huy2 hnuy2
  have hv_mem : v ∈ branch G x y2 := by
    rw [mem_branch]
    refine ⟨hy2v, fun eq => hu'.2.2 (eq ▸ huv).symm, ?_⟩
    intro hxv
    by_cases hvy1 : v = y1
    · exact hnadj (hvy1 ▸ hy2v.symm)
    · exact hvy1 (common_unique no4 hu'.2.1.symm hxv huv h1 hu'.1.symm)
  refine ⟨v, ⟨hv_mem, huv⟩, ?_⟩
  rintro w ⟨hw_mem, huw⟩
  exact common_unique no4 huy2 huw (mem_branch.mp hw_mem).1 huv hy2v

private lemma card_branch_eq (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {x y1 y2 : V} (h1 : G.Adj x y1) (h2 : G.Adj x y2) (hne : y1 ≠ y2) (hnadj : ¬ G.Adj y1 y2) :
    (branch G x y1).card = (branch G x y2).card := by
  have hle : ∀ {p q : V}, G.Adj x p → G.Adj x q → p ≠ q → ¬ G.Adj p q →
      (branch G x p).card ≤ (branch G x q).card := by
    intro p q hp hq hpq hnpq
    classical
    let f : V → V := fun u =>
      if h : u ∈ branch G x p then
        (matching_exists_unique no4 diam2 hp hq hpq hnpq h).choose
      else u
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      have hu' : u ∈ branch G x p := hu
      simp only [f, dif_pos hu', mem_coe]
      exact (matching_exists_unique no4 diam2 hp hq hpq hnpq hu').choose_spec.1.1
    · intro u1 hu1 u2 hu2 heq
      have h1' : u1 ∈ branch G x p := hu1
      have h2' : u2 ∈ branch G x p := hu2
      have s1 := (matching_exists_unique no4 diam2 hp hq hpq hnpq h1').choose_spec.1
      have s2 := (matching_exists_unique no4 diam2 hp hq hpq hnpq h2').choose_spec.1
      simp only [f, dif_pos h1', dif_pos h2'] at heq
      have hrev := matching_exists_unique no4 diam2 hq hp hpq.symm (fun e => hnpq e.symm) s1.1
      have e1 : u1 = hrev.choose := hrev.choose_spec.2 u1 ⟨h1', s1.2.symm⟩
      have e2 : u2 = hrev.choose := hrev.choose_spec.2 u2 ⟨h2', (heq ▸ s2.2).symm⟩
      exact e1.trans e2.symm
  exact le_antisymm (hle h1 h2 hne hnadj) (hle h2 h1 hne.symm (fun e => hnadj e.symm))

private lemma c8_of_three_indep (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {x a b c : V} (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hnab : ¬ G.Adj a b) (hnbc : ¬ G.Adj b c) (hnac : ¬ G.Adj a c)
    (hdeg : ∀ y, G.Adj x y → 3 ≤ G.degree y) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  have hge1 : 1 ≤ (branch G x a).card := by
    have := card_branch_ge no4 ha; have := hdeg a ha; omega
  have hge2 : 2 ≤ (branch G x a).card := by
    by_contra hlt
    have h1 : (branch G x a).card = 1 := by omega
    have htri : ∃ a', G.Adj x a' ∧ G.Adj a a' := by
      by_contra hno
      push Not at hno
      have := card_branch_of_no_tri ha hno
      have := hdeg a ha
      omega
    obtain ⟨a', ha', haa'⟩ := htri
    have haa'_ne : a ≠ a' := haa'.ne
    have ha'b : a' ≠ b := fun eq => hnab (eq ▸ haa')
    have ha'c : a' ≠ c := fun eq => hnac (eq ▸ haa')
    have hna'b : ¬ G.Adj a' b := fun e => hab (nbr_in_N_unique no4 ha' ha haa'.symm hb e)
    have hna'c : ¬ G.Adj a' c := fun e => hac (nbr_in_N_unique no4 ha' ha haa'.symm hc e)
    have cb : (branch G x b).card = 1 :=
      (card_branch_eq no4 diam2 ha hb hab hnab).symm.trans h1
    have cc : (branch G x c).card = 1 :=
      (card_branch_eq no4 diam2 ha hc hac hnac).symm.trans h1
    have ca' : (branch G x a').card = 1 :=
      (card_branch_eq no4 diam2 ha' hb ha'b hna'b).trans cb
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    obtain ⟨p', hp'⟩ := Finset.card_eq_one.mp ca'
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp cb
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp cc
    have mp : p ∈ branch G x a := by rw [hp]; simp
    have mp' : p' ∈ branch G x a' := by rw [hp']; simp
    have mq : q ∈ branch G x b := by rw [hq]; simp
    have mr : r ∈ branch G x c := by rw [hr]; simp
    have adj_of_one : ∀ {y1 y2 u v : V}, G.Adj x y1 → G.Adj x y2 → y1 ≠ y2 → ¬ G.Adj y1 y2 →
        u ∈ branch G x y1 → branch G x y2 = {v} → G.Adj u v := by
      intro y1 y2 u v hy1 hy2 hy12 hny12 hu hsing
      obtain ⟨w, ⟨hwm, huw⟩, _⟩ := matching_exists_unique no4 diam2 hy1 hy2 hy12 hny12 hu
      have hwv : w = v := by simpa [hsing] using hwm
      exact hwv ▸ huw
    have pq : G.Adj p q := adj_of_one ha hb hab hnab mp hq
    have qp' : G.Adj q p' := adj_of_one hb ha' ha'b.symm (fun e => hna'b e.symm) mq hp'
    have p'r : G.Adj p' r := adj_of_one ha' hc ha'c hna'c mp' hr
    have rp : G.Adj r p := adj_of_one hc ha hac.symm (fun e => hnac e.symm) mr hp
    have d_pq := branch_ne no4 ha hb hab mp mq
    have d_pp' := branch_ne no4 ha ha' haa'_ne mp mp'
    have d_pr := branch_ne no4 ha hc hac mp mr
    have d_qp' := branch_ne no4 hb ha' ha'b.symm mq mp'
    have d_qr := branch_ne no4 hb hc hbc mq mr
    have d_p'r := branch_ne no4 ha' hc ha'c mp' mr
    exact (no4 (cycle4 d_pq d_pp' d_pr d_qp' d_qr d_p'r pq qp' p'r rp)).elim
  obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (branch G x a).card)
  obtain ⟨b1, ⟨hb1, ha1b1⟩, ub1⟩ := matching_exists_unique no4 diam2 ha hb hab hnab ha1
  obtain ⟨b2, ⟨hb2, ha2b2⟩, ub2⟩ := matching_exists_unique no4 diam2 ha hb hab hnab ha2
  have hb12 : b1 ≠ b2 := by
    intro eq
    subst eq
    have hrev := matching_exists_unique no4 diam2 hb ha hab.symm (fun e => hnab e.symm) hb1
    exact ha12 ((hrev.choose_spec.2 a1 ⟨ha1, ha1b1.symm⟩).trans (hrev.choose_spec.2 a2 ⟨ha2, ha2b2.symm⟩).symm)
  obtain ⟨c1, ⟨hc1, hb1c1⟩, _⟩ := matching_exists_unique no4 diam2 hb hc hbc hnbc hb1
  obtain ⟨c2, ⟨hc2, ha2c2⟩, _⟩ := matching_exists_unique no4 diam2 ha hc hac hnac ha2
  have sep_x : ∀ {y u : V}, u ∈ branch G x y → u ≠ x := fun h => (mem_branch.mp h).2.1
  have sep_N : ∀ {y z u : V}, G.Adj x z → u ∈ branch G x y → u ≠ z :=
    fun hz hu eq => (mem_branch.mp hu).2.2 (eq ▸ hz)
  by_cases hc12 : c1 ≠ c2
  · have hnd : [a, a2, c2, c, c1, b1, b, x].Nodup := by
      have := ha.ne; have := hb.ne; have := hc.ne
      have := sep_x ha2; have := sep_x hc2; have := sep_x hc1; have := sep_x hb1
      have := sep_N ha ha2; have := sep_N hb ha2; have := sep_N hc ha2
      have := sep_N ha hc2; have := sep_N hb hc2; have := sep_N hc hc2
      have := sep_N ha hc1; have := sep_N hb hc1; have := sep_N hc hc1
      have := sep_N ha hb1; have := sep_N hb hb1; have := sep_N hc hb1
      have := branch_ne no4 ha hc hac ha2 hc2
      have := branch_ne no4 ha hc hac ha2 hc1
      have := branch_ne no4 ha hb hab ha2 hb1
      have := branch_ne no4 hc hb hbc.symm hc2 hb1
      have := branch_ne no4 hc hb hbc.symm hc1 hb1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, and_true, or_false]
      repeat' apply And.intro
      all_goals grind
    exact cycle8 hnd ha (mem_branch.mp ha2).1 ha2c2 (mem_branch.mp hc2).1.symm
      (mem_branch.mp hc1).1 hb1c1.symm (mem_branch.mp hb1).1.symm hb.symm
  · push Not at hc12
    obtain ⟨c', ⟨hc', ha1c'⟩, _⟩ := matching_exists_unique no4 diam2 ha hc hac hnac ha1
    obtain ⟨c'', ⟨hc'', hb2c''⟩, _⟩ := matching_exists_unique no4 diam2 hb hc hbc hnbc hb2
    have hc'1 : c' ≠ c1 := by
      intro eq
      have hrev := matching_exists_unique no4 diam2 hc ha hac.symm (fun e => hnac e.symm) hc1
      exact ha12 ((hrev.choose_spec.2 a1 ⟨ha1, (eq ▸ ha1c').symm⟩).trans
        (hrev.choose_spec.2 a2 ⟨ha2, (hc12 ▸ ha2c2).symm⟩).symm)
    have hc''1 : c'' ≠ c1 := by
      intro eq
      have hrev := matching_exists_unique no4 diam2 hc hb hbc.symm (fun e => hnbc e.symm) hc1
      exact hb12 ((hrev.choose_spec.2 b1 ⟨hb1, hb1c1.symm⟩).trans
        (hrev.choose_spec.2 b2 ⟨hb2, (eq ▸ hb2c'').symm⟩).symm)
    by_cases hcc : c' ≠ c''
    · have hnd : [a, a1, c', c, c'', b2, b, x].Nodup := by
        have := ha.ne; have := hb.ne; have := hc.ne
        have := sep_x ha1; have := sep_x hc'; have := sep_x hc''; have := sep_x hb2
        have := sep_N ha ha1; have := sep_N hb ha1; have := sep_N hc ha1
        have := sep_N ha hc'; have := sep_N hb hc'; have := sep_N hc hc'
        have := sep_N ha hc''; have := sep_N hb hc''; have := sep_N hc hc''
        have := sep_N ha hb2; have := sep_N hb hb2; have := sep_N hc hb2
        have := branch_ne no4 ha hc hac ha1 hc'
        have := branch_ne no4 ha hc hac ha1 hc''
        have := branch_ne no4 ha hb hab ha1 hb2
        have := branch_ne no4 hc hb hbc.symm hc' hb2
        have := branch_ne no4 hc hb hbc.symm hc'' hb2
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, and_true, or_false]
        repeat' apply And.intro
        all_goals grind
      exact cycle8 hnd ha (mem_branch.mp ha1).1 ha1c' (mem_branch.mp hc').1.symm
        (mem_branch.mp hc'').1 hb2c''.symm (mem_branch.mp hb2).1.symm hb.symm
    · push Not at hcc
      have hb2c' : G.Adj b2 c' := hcc ▸ hb2c''
      have hnd : [a1, b1, c1, c, c', b2, a2, a].Nodup := by
        have := sep_N ha ha1; have := sep_N hc ha1
        have := sep_N ha hb1; have := sep_N hc hb1
        have := sep_N ha hc1; have := sep_N hc hc1
        have := sep_N ha hc'; have := sep_N hc hc'
        have := sep_N ha hb2; have := sep_N hc hb2
        have := sep_N ha ha2; have := sep_N hc ha2
        have := branch_ne no4 ha hb hab ha1 hb1
        have := branch_ne no4 ha hc hac ha1 hc1
        have := branch_ne no4 ha hc hac ha1 hc'
        have := branch_ne no4 ha hb hab ha1 hb2
        have := branch_ne no4 hb hc hbc hb1 hc1
        have := branch_ne no4 hb hc hbc hb1 hc'
        have := branch_ne no4 ha hb hab ha2 hb1
        have := branch_ne no4 ha hc hac ha2 hc1
        have := branch_ne no4 ha hc hac ha2 hc'
        have := branch_ne no4 ha hb hab ha2 hb2
        have := branch_ne no4 hb hc hbc hb2 hc1
        have := branch_ne no4 hb hc hbc hb2 hc'
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, and_true, or_false]
        repeat' apply And.intro
        all_goals grind
      exact cycle8 hnd (mem_branch.mp ha1).1 ha1b1 hb1c1 (mem_branch.mp hc1).1.symm
        (mem_branch.mp hc').1 hb2c'.symm ha2b2.symm (mem_branch.mp ha2).1.symm

private lemma exists_three_indep_of_deg_ge_five
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x : V} (hd : 5 ≤ G.degree x) :
    ∃ a b c : V, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c := by
  let N := G.neighborFinset x
  have cN : 5 ≤ N.card := by rw [card_neighborFinset_eq_degree]; exact hd
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  have hxa := (G.mem_neighborFinset _ _).1 ha
  let S1 := N.filter fun y => y ≠ a ∧ ¬ G.Adj a y
  have hdrop1 : (N \ S1).card ≤ 2 := by
    have hsub : N \ S1 ⊆ insert a ((G.neighborFinset a) ∩ N) := by
      intro y hy
      obtain ⟨hyN, hynS⟩ := mem_sdiff.mp hy
      simp only [S1, mem_filter, hyN, true_and, not_and, Classical.not_not] at hynS
      by_cases hya : y = a
      · rw [hya]; exact mem_insert_self a _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).2 (hynS hya), hyN⟩)
    have hle1 : ((G.neighborFinset a) ∩ N).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z1 hz1 z2 hz2
      exact nbr_in_N_unique no4 hxa ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).1)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).2)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).1)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  have cS1 : 3 ≤ S1.card := by
    have := card_sdiff_add_card_eq_card (show S1 ⊆ N from filter_subset _ _)
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
  obtain ⟨hbN, hba, hnab⟩ := mem_filter.mp hb
  have hxb := (G.mem_neighborFinset _ _).1 hbN
  let S2 := S1.filter fun y => y ≠ b ∧ ¬ G.Adj b y
  have hdrop2 : (S1 \ S2).card ≤ 2 := by
    have hsub : S1 \ S2 ⊆ insert b ((G.neighborFinset b) ∩ N) := by
      intro y hy
      obtain ⟨hyS1, hynS2⟩ := mem_sdiff.mp hy
      simp only [S2, mem_filter, hyS1, true_and, not_and, Classical.not_not] at hynS2
      by_cases hyb : y = b
      · rw [hyb]; exact mem_insert_self b _
      · exact mem_insert_of_mem (mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).2 (hynS2 hyb), (mem_filter.mp hyS1).1⟩)
    have hle1 : ((G.neighborFinset b) ∩ N).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z1 hz1 z2 hz2
      exact nbr_in_N_unique no4 hxb ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).1)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).2)
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).1)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  have cS2 : 1 ≤ S2.card := by
    have := card_sdiff_add_card_eq_card (show S2 ⊆ S1 from filter_subset _ _)
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
  obtain ⟨hcS1, hcb, hnbc⟩ := mem_filter.mp hc
  obtain ⟨hcN, hca, hnac⟩ := mem_filter.mp hcS1
  exact ⟨a, b, c, hxa, hxb, (G.mem_neighborFinset _ _).1 hcN, hba.symm, hcb.symm, hca.symm,
    hnab, hnbc, hnac⟩

private lemma c8_of_deg4_two_tri (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2)
    {x a a' b b' : V} (ha : G.Adj x a) (ha' : G.Adj x a') (hb : G.Adj x b) (hb' : G.Adj x b')
    (haa' : G.Adj a a') (hbb' : G.Adj b b')
    (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b')
    (hmin : ∀ y ∈ ({a, a', b, b'} : Finset V), 3 ≤ G.degree y)
    (hmax : ∀ y ∈ ({a, a', b, b'} : Finset V), G.degree y ≤ 4) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  have hnab : ¬ G.Adj a b := fun e => hab'.symm (by
    have := nbr_in_N_unique no4 ha ha' haa' hb e
    exact (ha'b this).elim)
  have hnab' : ¬ G.Adj a b' := fun e => ha'b' (nbr_in_N_unique no4 ha ha' haa' hb' e)
  have hna'b : ¬ G.Adj a' b := fun e => hab (nbr_in_N_unique no4 ha' ha haa'.symm hb e)
  have hna'b' : ¬ G.Adj a' b' := fun e => hab' (nbr_in_N_unique no4 ha' ha haa'.symm hb' e)
  have ca : (branch G x a).card = G.degree a - 2 := card_branch_of_tri no4 ha ha' haa'
  have ca' : (branch G x a').card = (branch G x b).card := card_branch_eq no4 diam2 ha' hb ha'b hna'b
  have cb : (branch G x b).card = (branch G x a).card := card_branch_eq no4 diam2 hb ha hab.symm (fun e => hnab e.symm)
  have cb' : (branch G x b').card = (branch G x a).card := card_branch_eq no4 diam2 hb' ha hab'.symm (fun e => hnab' e.symm)
  have hda3 := hmin a (by simp)
  have hda4 := hmax a (by simp)
  by_cases hm1 : (branch G x a).card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hm1
    obtain ⟨p', hp'⟩ := Finset.card_eq_one.mp (ca'.trans (cb.trans hm1))
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (cb.trans hm1)
    obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp (cb'.trans hm1)
    have mp : p ∈ branch G x a := by rw [hp]; simp
    have mp' : p' ∈ branch G x a' := by rw [hp']; simp
    have mq : q ∈ branch G x b := by rw [hq]; simp
    have mq' : q' ∈ branch G x b' := by rw [hq']; simp
    have adj_of_one : ∀ {y1 y2 u v : V}, G.Adj x y1 → G.Adj x y2 → y1 ≠ y2 → ¬ G.Adj y1 y2 →
        u ∈ branch G x y1 → branch G x y2 = {v} → G.Adj u v := by
      intro y1 y2 u v hy1 hy2 hy12 hny12 hu hsing
      obtain ⟨w, ⟨hwm, huw⟩, _⟩ := matching_exists_unique no4 diam2 hy1 hy2 hy12 hny12 hu
      have hwv : w = v := by simpa [hsing] using hwm
      exact hwv ▸ huw
    have pq := adj_of_one ha hb hab hnab mp hq
    have qp' := adj_of_one hb ha' ha'b.symm (fun e => hna'b e.symm) mq hp'
    have p'q' := adj_of_one ha' hb' ha'b' hna'b' mp' hq'
    have q'p := adj_of_one hb' ha hab'.symm (fun e => hnab' e.symm) mq' hp
    have d1 := branch_ne no4 ha hb hab mp mq
    have d2 := branch_ne no4 ha ha' haa'.ne mp mp'
    have d3 := branch_ne no4 ha hb' hab' mp mq'
    have d4 := branch_ne no4 hb ha' ha'b.symm mq mp'
    have d5 := branch_ne no4 hb hb' hbb'.ne mq mq'
    have d6 := branch_ne no4 ha' hb' ha'b' mp' mq'
    exact (no4 (cycle4 d1 d2 d3 d4 d5 d6 pq qp' p'q' q'p)).elim
  · have hm2 : (branch G x a).card = 2 := by omega
    obtain ⟨a1, a2, ha12, hAa⟩ := Finset.card_eq_two.mp hm2
    have ma1 : a1 ∈ branch G x a := by rw [hAa]; simp
    have ma2 : a2 ∈ branch G x a := by rw [hAa]; simp
    obtain ⟨b1, ⟨mb1, ha1b1⟩, _⟩ := matching_exists_unique no4 diam2 ha hb hab hnab ma1
    obtain ⟨b2, ⟨mb2, ha2b2⟩, _⟩ := matching_exists_unique no4 diam2 ha hb hab hnab ma2
    have hb12 : b1 ≠ b2 := by
      intro eq; subst eq
      have hrev := matching_exists_unique no4 diam2 hb ha hab.symm (fun e => hnab e.symm) mb1
      exact ha12 ((hrev.choose_spec.2 a1 ⟨ma1, ha1b1.symm⟩).trans (hrev.choose_spec.2 a2 ⟨ma2, ha2b2.symm⟩).symm)
    obtain ⟨a1', ⟨ma1', hb1a1'⟩, _⟩ := matching_exists_unique no4 diam2 hb ha' ha'b.symm (fun e => hna'b e.symm) mb1
    obtain ⟨a2', ⟨ma2', hb2a2'⟩, _⟩ := matching_exists_unique no4 diam2 hb ha' ha'b.symm (fun e => hna'b e.symm) mb2
    have ha'12 : a1' ≠ a2' := by
      intro eq; subst eq
      have hrev := matching_exists_unique no4 diam2 ha' hb ha'b hna'b ma1'
      exact hb12 ((hrev.choose_spec.2 b1 ⟨mb1, hb1a1'.symm⟩).trans (hrev.choose_spec.2 b2 ⟨mb2, hb2a2'.symm⟩).symm)
    obtain ⟨b1', ⟨mb1', ha1b1'⟩, _⟩ := matching_exists_unique no4 diam2 ha hb' hab' hnab' ma1
    obtain ⟨b2', ⟨mb2', ha2b2'⟩, _⟩ := matching_exists_unique no4 diam2 ha hb' hab' hnab' ma2
    have hb'12 : b1' ≠ b2' := by
      intro eq; subst eq
      have hrev := matching_exists_unique no4 diam2 hb' ha hab'.symm (fun e => hnab' e.symm) mb1'
      exact ha12 ((hrev.choose_spec.2 a1 ⟨ma1, ha1b1'.symm⟩).trans (hrev.choose_spec.2 a2 ⟨ma2, ha2b2'.symm⟩).symm)
    have hAb' : branch G x b' = {b1', b2'} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton]
        by_contra h
        push Not at h
        have h3 : 3 ≤ (branch G x b').card := by
          have : ({z, b1', b2'} : Finset V) ⊆ branch G x b' := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hcard := card_le_card this
          rw [card_insert_of_notMem (by simp [h.1, h.2]), card_insert_of_notMem (by simp [hb'12]),
              card_singleton] at hcard
          exact hcard
        omega
      · rw [cb', hm2, card_insert_of_notMem (by simp [hb'12]), card_singleton]
    obtain ⟨w1, ⟨mw1, ha1'w1⟩, _⟩ := matching_exists_unique no4 diam2 ha' hb' ha'b' hna'b' ma1'
    have hw1_ne : w1 ≠ b1' := by
      intro eq; subst eq
      have d1 := branch_ne no4 ha hb hab ma1 mb1
      have d2 := branch_ne no4 ha ha' haa'.ne ma1 ma1'
      have d3 := branch_ne no4 ha hb' hab' ma1 mb1'
      have d4 := branch_ne no4 hb ha' ha'b.symm mb1 ma1'
      have d5 := branch_ne no4 hb hb' hbb'.ne mb1 mb1'
      have d6 := branch_ne no4 ha' hb' ha'b' ma1' mb1'
      exact no4 (cycle4 d1 d2 d3 d4 d5 d6 ha1b1 hb1a1' ha1'w1 ha1b1'.symm)
    have hw1_eq : w1 = b2' := by
      rw [hAb'] at mw1; simp only [mem_insert, mem_singleton] at mw1
      exact mw1.resolve_left hw1_ne
    have ha1'b2' : G.Adj a1' b2' := hw1_eq ▸ ha1'w1
    obtain ⟨w2, ⟨mw2, ha2'w2⟩, _⟩ := matching_exists_unique no4 diam2 ha' hb' ha'b' hna'b' ma2'
    have hw2_ne : w2 ≠ b2' := by
      intro eq; subst eq
      have hrev := matching_exists_unique no4 diam2 hb' ha' ha'b'.symm (fun e => hna'b' e.symm) mb2'
      exact ha'12 ((hrev.choose_spec.2 a1' ⟨ma1', ha1'b2'.symm⟩).trans (hrev.choose_spec.2 a2' ⟨ma2', ha2'w2.symm⟩).symm)
    have hw2_eq : w2 = b1' := by
      rw [hAb'] at mw2; simp only [mem_insert, mem_singleton] at mw2
      exact mw2.resolve_right hw2_ne
    have ha2'b1' : G.Adj a2' b1' := hw2_eq ▸ ha2'w2
    have hnd : [b1, a1', b2', a2, b2, a2', b1', a1].Nodup := by
      have := branch_ne no4 ha hb hab ma1 mb1
      have := branch_ne no4 ha ha' haa'.ne ma1 ma1'
      have := branch_ne no4 ha hb' hab' ma1 mb2'
      have := branch_ne no4 ha hb hab ma1 mb2
      have := branch_ne no4 ha ha' haa'.ne ma1 ma2'
      have := branch_ne no4 ha hb' hab' ma1 mb1'
      have := branch_ne no4 ha hb hab ma2 mb1
      have := branch_ne no4 ha ha' haa'.ne ma2 ma1'
      have := branch_ne no4 ha hb' hab' ma2 mb2'
      have := branch_ne no4 ha hb hab ma2 mb2
      have := branch_ne no4 ha ha' haa'.ne ma2 ma2'
      have := branch_ne no4 ha hb' hab' ma2 mb1'
      have := branch_ne no4 hb ha' ha'b.symm mb1 ma1'
      have := branch_ne no4 hb hb' hbb'.ne mb1 mb2'
      have := branch_ne no4 hb ha' ha'b.symm mb1 ma2'
      have := branch_ne no4 hb hb' hbb'.ne mb1 mb1'
      have := branch_ne no4 hb ha' ha'b.symm mb2 ma1'
      have := branch_ne no4 hb hb' hbb'.ne mb2 mb2'
      have := branch_ne no4 hb ha' ha'b.symm mb2 ma2'
      have := branch_ne no4 hb hb' hbb'.ne mb2 mb1'
      have := branch_ne no4 ha' hb' ha'b' ma1' mb2'
      have := branch_ne no4 ha' hb' ha'b' ma1' mb1'
      have := branch_ne no4 ha' hb' ha'b' ma2' mb2'
      have := branch_ne no4 ha' hb' ha'b' ma2' mb1'
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, and_true, or_false]
      repeat' apply And.intro
      all_goals grind
    exact cycle8 hnd ha1b1 hb1a1' ha1'b2' ha2b2'.symm ha2b2 hb2a2' ha2'b1' ha1b1'.symm

/-- For a graph with minimum degree at least 3 and diameter at most 2, either a
4-cycle or an 8-cycle exists (Avery Carr 2025, elementary direct proof). -/
theorem diam_two_c4_or_c8 (hmin : 3 ≤ G.minDegree)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases h4 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4
  · obtain ⟨v, w, hw, hl⟩ := h4
    exact ⟨2, v, w, by decide, hw, hl⟩
  have hdeg (v : V) : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
  have hne : Nonempty V := by
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    have := G.minDegree_of_subsingleton
    omega
  by_cases h3ind : ∃ x a b c : V, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c
  · obtain ⟨x, a, b, c, ha, hb, hc, hab, hbc, hac, hnab, hnbc, hnac⟩ := h3ind
    obtain ⟨v, w, hw, hl⟩ :=
      c8_of_three_indep h4 diam2 ha hb hc hab hbc hac hnab hnbc hnac (fun y _ => hdeg y)
    exact ⟨3, v, w, by decide, hw, hl⟩
  have hmax (v : V) : G.degree v ≤ 4 := by
    by_contra hgt
    exact h3ind ⟨v, exists_three_indep_of_deg_ge_five h4 (by omega)⟩
  have hex4 : ∃ w : V, G.degree w = 4 := by
    obtain ⟨x⟩ := hne
    by_cases hx4 : G.degree x = 4
    · exact ⟨x, hx4⟩
    have hx3 : G.degree x = 3 := by have := hdeg x; have := hmax x; omega
    obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Finset.card_eq_three.mp
      ((G.card_neighborFinset_eq_degree x).trans hx3)
    have hxa : G.Adj x a := (G.mem_neighborFinset _ _).1 (by rw [hN]; simp)
    have hxb : G.Adj x b := (G.mem_neighborFinset _ _).1 (by rw [hN]; simp)
    have hxc : G.Adj x c := (G.mem_neighborFinset _ _).1 (by rw [hN]; simp)
    have hedge : G.Adj a b ∨ G.Adj b c ∨ G.Adj a c := by
      by_contra hnone; push Not at hnone
      exact h3ind ⟨x, a, b, c, hxa, hxb, hxc, hab, hbc, hac, hnone.1, hnone.2.1, hnone.2.2⟩
    have from_pair : ∀ {u u' s : V}, G.Adj x u → G.Adj x u' → G.Adj x s →
        u ≠ u' → u ≠ s → u' ≠ s → G.Adj u u' → ∃ w : V, G.degree w = 4 := by
      intro u u' s hxu hxu' hxs huu' hus hu's htri
      have hnus : ¬ G.Adj u s := fun e => hu's (nbr_in_N_unique h4 hxu hxu' htri hxs e)
      have hnu's : ¬ G.Adj u' s := fun e => hus (nbr_in_N_unique h4 hxu' hxu htri.symm hxs e)
      have hs_no : ∀ z, G.Adj x z → ¬ G.Adj s z := by
        intro z hxz hsz
        have hzN : z ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxz
        have huN : u ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxu
        have hu'N : u' ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxu'
        have hsN : s ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxs
        have hsub3 : ({u, u', s} : Finset V) ⊆ G.neighborFinset x := by
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        have hcard3 : ({u, u', s} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [huu', hus]),
              card_insert_of_notMem (by simp [hu's]), card_singleton]
        have hN' : ({u, u', s} : Finset V) = G.neighborFinset x :=
          Finset.eq_of_subset_of_card_le hsub3 (by rw [card_neighborFinset_eq_degree, hx3, hcard3])
        rw [← hN'] at hzN; simp only [mem_insert, mem_singleton] at hzN
        rcases hzN with rfl | rfl | rfl
        · exact hnus hsz.symm
        · exact hnu's hsz.symm
        · exact hsz.ne rfl
      have cu := card_branch_of_tri h4 hxu hxu' htri
      have cs := card_branch_of_no_tri hxs hs_no
      have ceq := card_branch_eq h4 diam2 hxu hxs hus hnus
      have hdu := hmax u
      have hds := hdeg s
      exact ⟨u, by omega⟩
    rcases hedge with h | h | h
    · exact from_pair hxa hxb hxc hab hac hbc h
    · exact from_pair hxb hxc hxa hbc hab.symm hac.symm h
    · exact from_pair hxa hxc hxb hac hab hbc.symm h
  obtain ⟨w, hw4⟩ := hex4
  have hwN4 : (G.neighborFinset w).card = 4 := by rw [card_neighborFinset_eq_degree, hw4]
  obtain ⟨a, haN⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w).card)
  have hwa := (G.mem_neighborFinset _ _).1 haN
  have htri_a : ∃ a', G.Adj w a' ∧ G.Adj a a' := by
    by_contra hno; push Not at hno
    -- If a has no neighbor in N(w), then the remaining 3 vertices of N(w) contain two nonadjacent ones!
    let R := (G.neighborFinset w).erase a
    have cR : R.card = 3 := by rw [card_erase_of_mem haN, hwN4]
    obtain ⟨b, c, d, hbc, hbd, hcd, hR⟩ := Finset.card_eq_three.mp cR
    have hmb : b ∈ R := by rw [hR]; simp
    have hmc : c ∈ R := by rw [hR]; simp
    have hmd : d ∈ R := by rw [hR]; simp
    have hwb := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmb)
    have hwc := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmc)
    have hwd := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmd)
    have hab : a ≠ b := (mem_erase.mp hmb).1.symm
    have hac : a ≠ c := (mem_erase.mp hmc).1.symm
    have had : a ≠ d := (mem_erase.mp hmd).1.symm
    by_cases ebc : G.Adj b c
    · have hnbd : ¬ G.Adj b d := fun e => hcd (nbr_in_N_unique h4 hwb hwc ebc hwd e)
      exact h3ind ⟨w, a, b, d, hwa, hwb, hwd, hab, hbd, had, hno b hwb, hnbd, hno d hwd⟩
    · exact h3ind ⟨w, a, b, c, hwa, hwb, hwc, hab, hbc, hac, hno b hwb, ebc, hno c hwc⟩
  obtain ⟨a', hwa', haa'⟩ := htri_a
  have ha'N : a' ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).2 hwa'
  let R := ((G.neighborFinset w).erase a).erase a'
  have cR : R.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨haa'.ne.symm, ha'N⟩), card_erase_of_mem haN, hwN4]
  obtain ⟨b, b', hbb'_ne, hR⟩ := Finset.card_eq_two.mp cR
  have hmb : b ∈ R := by rw [hR]; simp
  have hmb' : b' ∈ R := by rw [hR]; simp
  have hwb := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hmb))
  have hwb' := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hmb'))
  have hab : a ≠ b := (mem_erase.mp (mem_of_mem_erase hmb)).1.symm
  have hab' : a ≠ b' := (mem_erase.mp (mem_of_mem_erase hmb')).1.symm
  have ha'b : a' ≠ b := (mem_erase.mp hmb).1.symm
  have ha'b' : a' ≠ b' := (mem_erase.mp hmb').1.symm
  have hbb' : G.Adj b b' := by
    by_contra hnbb'
    have hnab : ¬ G.Adj a b := fun e => ha'b (nbr_in_N_unique h4 hwa hwa' haa' hwb e)
    have hnab' : ¬ G.Adj a b' := fun e => ha'b' (nbr_in_N_unique h4 hwa hwa' haa' hwb' e)
    exact h3ind ⟨w, a, b, b', hwa, hwb, hwb', hab, hbb'_ne, hab', hnab, hnbb', hnab'⟩
  obtain ⟨v, c, hc, hl⟩ :=
    c8_of_deg4_two_tri h4 diam2 hwa hwa' hwb hwb' haa' hbb' hab hab' ha'b ha'b'
      (fun y _ => hdeg y) (fun y _ => hmax y)
  exact ⟨3, v, c, by decide, hc, hl⟩

/-- Specialized version for graphs containing a high-degree vertex `x` (`deg x ≥ 4`)
whose neighbours all have degree 3 (even if some other vertex `r` has degree 2,
as in `Erdos64.erdos_64.R3.H2.R2.H2.R1.H2`). -/
theorem diam_two_of_high_cubic_nbrs {x : V} (hx : 4 ≤ G.degree x)
    (hnbr : ∀ y, G.Adj x y → G.degree y = 3)
    (diam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases h4 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4
  · obtain ⟨v, w, hw, hl⟩ := h4
    exact ⟨2, v, w, by decide, hw, hl⟩
  by_cases h3ind : ∃ a b c : V, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c
  · obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac, hnab, hnbc, hnac⟩ := h3ind
    obtain ⟨v, w, hw, hl⟩ :=
      c8_of_three_indep h4 diam2 ha hb hc hab hbc hac hnab hnbc hnac (fun y hy => (hnbr y hy).ge)
    exact ⟨3, v, w, by decide, hw, hl⟩
  have hx4 : G.degree x = 4 := by
    by_contra hne4
    exact h3ind (exists_three_indep_of_deg_ge_five h4 (by omega))
  have hxN4 : (G.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, hx4]
  obtain ⟨a, haN⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
  have hxa := (G.mem_neighborFinset _ _).1 haN
  have htri_a : ∃ a', G.Adj x a' ∧ G.Adj a a' := by
    by_contra hno; push Not at hno
    let R := (G.neighborFinset x).erase a
    have cR : R.card = 3 := by rw [card_erase_of_mem haN, hxN4]
    obtain ⟨b, c, d, hbc, hbd, hcd, hR⟩ := Finset.card_eq_three.mp cR
    have hmb : b ∈ R := by rw [hR]; simp
    have hmc : c ∈ R := by rw [hR]; simp
    have hmd : d ∈ R := by rw [hR]; simp
    have hxb := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmb)
    have hxc := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmc)
    have hxd := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hmd)
    have hab : a ≠ b := (mem_erase.mp hmb).1.symm
    have hac : a ≠ c := (mem_erase.mp hmc).1.symm
    have had : a ≠ d := (mem_erase.mp hmd).1.symm
    by_cases ebc : G.Adj b c
    · have hnbd : ¬ G.Adj b d := fun e => hcd (nbr_in_N_unique h4 hxb hxc ebc hxd e)
      exact h3ind ⟨a, b, d, hxa, hxb, hxd, hab, hbd, had, hno b hxb, hnbd, hno d hxd⟩
    · exact h3ind ⟨a, b, c, hxa, hxb, hxc, hab, hbc, hac, hno b hxb, ebc, hno c hxc⟩
  obtain ⟨a', hxa', haa'⟩ := htri_a
  have ha'N : a' ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxa'
  let R := ((G.neighborFinset x).erase a).erase a'
  have cR : R.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨haa'.ne.symm, ha'N⟩), card_erase_of_mem haN, hxN4]
  obtain ⟨b, b', hbb'_ne, hR⟩ := Finset.card_eq_two.mp cR
  have hmb : b ∈ R := by rw [hR]; simp
  have hmb' : b' ∈ R := by rw [hR]; simp
  have hxb := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hmb))
  have hxb' := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hmb'))
  have hab : a ≠ b := (mem_erase.mp (mem_of_mem_erase hmb)).1.symm
  have hab' : a ≠ b' := (mem_erase.mp (mem_of_mem_erase hmb')).1.symm
  have ha'b : a' ≠ b := (mem_erase.mp hmb).1.symm
  have ha'b' : a' ≠ b' := (mem_erase.mp hmb').1.symm
  have hbb' : G.Adj b b' := by
    by_contra hnbb'
    have hnab : ¬ G.Adj a b := fun e => ha'b (nbr_in_N_unique h4 hxa hxa' haa' hxb e)
    have hnab' : ¬ G.Adj a b' := fun e => ha'b' (nbr_in_N_unique h4 hxa hxa' haa' hxb' e)
    exact h3ind ⟨a, b, b', hxa, hxb, hxb', hab, hbb'_ne, hab', hnab, hnbb', hnab'⟩
  have hmem_adj : ∀ y ∈ ({a, a', b, b'} : Finset V), G.Adj x y := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨v, c, hc, hl⟩ :=
    c8_of_deg4_two_tri h4 diam2 hxa hxa' hxb hxb' haa' hbb' hab hab' ha'b ha'b'
      (fun y hy => (hnbr y (hmem_adj y hy)).ge)
      (fun y hy => by have := hnbr y (hmem_adj y hy); omega)
  exact ⟨3, v, c, by decide, hc, hl⟩

end W2DiamTwo

namespace W2HoleP5

open SimpleGraph Finset

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- An explicit induced cycle (hole) of length at least `m`. -/
private def HasHoleGe (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (f : Fin k → V),
    m ≤ k ∧
    Function.Injective f ∧
    ∀ i j : Fin k, G.Adj (f i) (f j) ↔
      (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val

/-- An explicit induced `P₅` (five distinct vertices forming an induced path of length 4). -/
private def HasInducedP5 (G : SimpleGraph V) : Prop :=
  ∃ v0 v1 v2 v3 v4 : V,
    [v0, v1, v2, v3, v4].Nodup ∧
    G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
    ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
    ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4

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

private lemma hasHoleGe_of_induce {S : Set V} {m : ℕ} (h : HasHoleGe (G.induce S) m) :
    HasHoleGe G m := by
  obtain ⟨k, f, hmk, hinj, hadj⟩ := h
  refine ⟨k, fun i => (f i).val, hmk, Subtype.val_injective.comp hinj, fun i j => hadj i j⟩

/-- A nonempty list of vertices inside `D` forming a walk whose endpoints are adjacent to `x` and `y`. -/
private def GoodPath (G : SimpleGraph V) (D : Set V) (x y : V) (L : List V) : Prop :=
  ∃ hne : L ≠ [],
    (∀ v ∈ L, v ∈ D) ∧
    G.Adj x (L.head hne) ∧
    G.Adj (L.getLast hne) y ∧
    ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]

private lemma exists_goodPath_of_reachable {D : Set V} {x y : V}
    {a b : D} (hxa : G.Adj x a.val) (hby : G.Adj b.val y)
    (hreach : (G.induce D).Reachable a b) :
    ∃ L : List V, GoodPath G D x y L := by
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
    (hex : ∃ L : List V, GoodPath G D x y L) :
    ∃ L : List V, GoodPath G D x y L ∧
      L.Nodup ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        G.Adj L[i] L[j] → i + 1 = j ∨ j + 1 = i) ∧
      (∀ (i : ℕ) (hi : i < L.length), G.Adj x L[i] → i = 0) ∧
      (∀ (i : ℕ) (hi : i < L.length), G.Adj L[i] y → i + 1 = L.length) := by
  classical
  have hex_len : ∃ n : ℕ, ∃ L : List V, L.length = n ∧ GoodPath G D x y L := by
    obtain ⟨L, hL⟩ := hex
    exact ⟨L.length, L, rfl, hL⟩
  let n := Nat.find hex_len
  obtain ⟨L, hLlen, hGL⟩ := Nat.find_spec hex_len
  have hmin : ∀ L' : List V, GoodPath G D x y L' → L.length ≤ L'.length := by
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
    have hGL' : GoodPath G D x y L' := by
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
    have hGL' : GoodPath G D x y L' := by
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
    have hGL' : GoodPath G D x y L' := by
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
    have hGL' : GoodPath G D x y L' := by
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
    (hchordal : ¬ HasHoleGe G 4) :
    (∀ u v : V, u ≠ v → G.Adj u v) ∨
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      (∀ a b, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b) ∧
      (∀ a b, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) := by
  classical
  -- Strong induction on n = Fintype.card V.
  suffices key : ∀ n : ℕ, ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableEq W] [DecidableRel H.Adj],
      Fintype.card W = n → ¬ HasHoleGe H 4 →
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
      have hU_ch : ¬ HasHoleGe (H.induce U) 4 := fun h => hch (hasHoleGe_of_induce h)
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
  have hhole4 : HasHoleGe G 4 := by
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

end W2HoleP5

namespace W2QuarticTri

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- Equivalence between `no C₄` in 4-vertex form and `Walk.IsCycle` of length 4. -/
theorem no_cycle4_of_quad
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) :
    ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  rintro ⟨v, w, hw, hl⟩
  match w with
  | .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))) =>
    have hnd := hw.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true,
      and_true, or_false] at hnd
    rcases hc4 _ _ _ _ e1 e2 e3 e4 with h | h
    · exact hnd.2.1.2 h.symm
    · exact hnd.1.2.1 h
  | .nil => simp at hl
  | .cons _ .nil => simp at hl
  | .cons _ (.cons _ .nil) => simp at hl
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hl
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hl

/-- Any simple cycle `w : G.Walk v v` of length `n ≥ 3` yields a subgraph copy `cycleGraph n ⊑ G`. -/
theorem copy_of_isCycle {n : ℕ} (hn : 3 ≤ n) {v : V} (w : G.Walk v v)
    (hw : w.IsCycle) (hl : w.length = n) :
    cycleGraph n ⊑ G := by
  let f : Fin n → V := fun i => w.getVert i.val
  have hnd : w.support.tail.Nodup := hw.support_nodup
  have hsuplen : w.support.length = n + 1 := by rw [Walk.length_support, hl]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hget : ∀ i : Fin n, f i = w.support[i.val]'(by omega) := fun i =>
      Walk.getVert_eq_support_getElem w (by omega)
    have htail_len : w.support.tail.length = n := by simp [hsuplen]
    have htail_get : ∀ i : Fin n, i.val ≠ 0 →
        w.support[i.val]'(by omega) = w.support.tail[i.val - 1]'(by omega) := by
      intro i hi
      rw [List.getElem_tail]
      congr 1; omega
    have hlast_eq : w.support.tail[n - 1]'(by omega) = v := by
      rw [List.getElem_tail]
      have h1 : w.support[n - 1 + 1]'(by omega) = w.support[n]'(by omega) := by congr 1; omega
      rw [h1, ← Walk.getVert_eq_support_getElem w (n := n) (by omega), ← hl, Walk.getVert_length]
    have h0_eq : f ⟨0, by omega⟩ = v := Walk.getVert_zero w
    have htail_inj := List.nodup_iff_injective_getElem.mp hnd
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · exfalso
        have hfa : f a = v := by rw [show a = ⟨0, by omega⟩ from Fin.ext ha0]; exact h0_eq
        have hfb : f b = w.support.tail[b.val - 1]'(by omega) := by
          rw [hget b, htail_get b hb0]
        have heq_t : w.support.tail[b.val - 1]'(by omega) = w.support.tail[n - 1]'(by omega) := by
          rw [← hfb, hlast_eq, ← hfa, hab]
        have := congrArg Fin.val (htail_inj (a₁ := ⟨b.val - 1, by omega⟩) (a₂ := ⟨n - 1, by omega⟩) heq_t)
        dsimp only at this
        have := b.isLt; omega
    · by_cases hb0 : b.val = 0
      · exfalso
        have hfb : f b = v := by rw [show b = ⟨0, by omega⟩ from Fin.ext hb0]; exact h0_eq
        have hfa : f a = w.support.tail[a.val - 1]'(by omega) := by
          rw [hget a, htail_get a ha0]
        have heq_t : w.support.tail[a.val - 1]'(by omega) = w.support.tail[n - 1]'(by omega) := by
          rw [← hfa, hlast_eq, ← hfb, hab]
        have := congrArg Fin.val (htail_inj (a₁ := ⟨a.val - 1, by omega⟩) (a₂ := ⟨n - 1, by omega⟩) heq_t)
        dsimp only at this
        have := a.isLt; omega
      · have hfa : f a = w.support.tail[a.val - 1]'(by omega) := by
          rw [hget a, htail_get a ha0]
        have hfb : f b = w.support.tail[b.val - 1]'(by omega) := by
          rw [hget b, htail_get b hb0]
        have heq_t : w.support.tail[a.val - 1]'(by omega) = w.support.tail[b.val - 1]'(by omega) := by
          rw [← hfa, ← hfb, hab]
        have := congrArg Fin.val (htail_inj (a₁ := ⟨a.val - 1, by omega⟩) (a₂ := ⟨b.val - 1, by omega⟩) heq_t)
        dsimp only at this
        exact Fin.ext (by omega)
  have hf_step : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [f, hmod]
      exact w.adj_getVert_succ (by omega)
    · have hilast : i.val = n - 1 := by omega
      have hmod : (i.val + 1) % n = 0 := by rw [show i.val + 1 = n by omega, Nat.mod_self]
      simp only [f, hmod, Walk.getVert_zero]
      have hadj := w.adj_getVert_succ (i := n - 1) (by omega)
      rw [show n - 1 + 1 = w.length by omega, Walk.getVert_length] at hadj
      simpa [f, hilast] using hadj
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rw [cycleGraph_adj'] at hab
  have hsub1 : ∀ x y : Fin n, (x - y).val = 1 → (y.val + 1) % n = x.val := by
    intro x y h
    rcases le_or_gt y x with hle | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hle
      have h2 : y.val ≤ x.val := hle
      have hx := x.isLt
      rw [show y.val + 1 = x.val by omega, Nat.mod_eq_of_lt hx]
    · have h1 := Fin.coe_sub_iff_lt.mpr hgt
      have h2 : x.val < y.val := hgt
      have hy := y.isLt
      have hx0 : x.val = 0 := by omega
      have hy1 : y.val + 1 = n := by omega
      rw [hy1, Nat.mod_self, hx0]
  rcases hab with h | h
  · have hmod := hsub1 a b h
    have hadj := hf_step b
    rw [show (⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a from Fin.ext hmod] at hadj
    exact hadj.symm
  · have hmod := hsub1 b a h
    have hadj := hf_step a
    rw [show (⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b from Fin.ext hmod] at hadj
    exact hadj

/-- Component reduction for `Erdos64.erdos_64.R1.H2.R2.H2.R3.H2`: restricting to
the connected component of `v0` preserves 4-regularity, `C₄`-freeness, the
every-vertex-in-a-triangle property, and the absence of all-triangulated cycles
of length `≥ 5`. -/
theorem component_reduction_tri [Fintype V] [DecidableRel G.Adj]
    (v0 : V)
    (h4 : ∀ v : V, G.degree v = 4)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hv : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)
    (hcyc : ∀ n, 5 ≤ n → ∀ x : ℕ → V, (∀ k, x (k + n) = x k) →
      (∀ k, G.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, G.Adj (x k) w ∧ G.Adj w (x (k + 1))) :
    let S : Set V := {x | G.Reachable v0 x}
    ∀ [Fintype S] [DecidableRel (G.induce S).Adj],
    let H := G.induce S
    H.Connected ∧
    (∀ v : S, H.degree v = 4) ∧
    (∀ a x b y : S, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) ∧
    (∀ v : S, ∃ a b : S, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) ∧
    (∀ n, 5 ≤ n → ∀ x : ℕ → S, (∀ k, x (k + n) = x k) →
      (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w : S, H.Adj (x k) w ∧ H.Adj w (x (k + 1))) ∧
    (∀ m : ℕ, cycleGraph m ⊑ H → cycleGraph m ⊑ G) := by
  classical
  intro S _ _ H
  let r : S := ⟨v0, Reachable.refl v0⟩
  have : Nonempty S := ⟨r⟩
  have hreach_r : ∀ x : S, H.Reachable r x := by
    intro x
    obtain ⟨p⟩ := x.property
    have hmem : ∀ z ∈ p.support, z ∈ S := fun z hz => (p.takeUntil z hz).reachable
    exact ⟨p.induce S hmem⟩
  have hconn : H.Connected := SimpleGraph.Connected.mk (fun x y => (hreach_r x).symm.trans (hreach_r y))
  have h4H : ∀ v : S, H.degree v = 4 := by
    intro v
    have hsub : G.neighborSet v.val ⊆ S := fun y hy => v.property.trans hy.reachable
    have h1 := SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (s := S) hsub
    convert h1.trans (h4 v.val)
  have hc4H : ∀ a x b y : S, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y := by
    intro a x b y h1 h2 h3 h4'
    rcases hc4 a.1 x.1 b.1 y.1 h1 h2 h3 h4' with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hvH : ∀ v : S, ∃ a b : S, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b := by
    intro v
    obtain ⟨a, b, hva, hvb, hab⟩ := hv v.1
    exact ⟨⟨a, v.2.trans hva.reachable⟩, ⟨b, v.2.trans hvb.reachable⟩, hva, hvb, hab⟩
  have hcycH : ∀ n, 5 ≤ n → ∀ x : ℕ → S, (∀ k, x (k + n) = x k) →
      (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w : S, H.Adj (x k) w ∧ H.Adj w (x (k + 1)) := by
    intro n hn x hper hadj hinj
    obtain ⟨k, hk⟩ := hcyc n hn (fun i => (x i).1)
      (fun i => congrArg Subtype.val (hper i))
      (fun i => hadj i)
      (fun a b ha hb hab => hinj a b ha hb (Subtype.ext hab))
    exact ⟨k, fun ⟨w, hw1, hw2⟩ => hk ⟨w.1, hw1, hw2⟩⟩
  have hlift : ∀ m : ℕ, cycleGraph m ⊑ H → cycleGraph m ⊑ G := by
    intro m ⟨f⟩
    exact ⟨(SimpleGraph.Embedding.induce S).toCopy.comp f⟩
  exact ⟨hconn, h4H, hc4H, hvH, hcycH, hlift⟩

/-- Construct the spanning triangulated subgraph `T` and non-triangulated
subgraph `U` of `G`. -/
theorem exists_tri_nontri_graphs :
    ∃ (T U : SimpleGraph V),
      (∀ u v, T.Adj u v ↔ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v) ∧
      (∀ u v, U.Adj u v ↔ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v) := by
  refine ⟨⟨fun u v => G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v,
            ⟨fun _ _ ⟨h, w, h1, h2⟩ => ⟨h.symm, w, h2.symm, h1.symm⟩⟩,
            ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩⟩,
          ⟨fun u v => G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v,
            ⟨fun _ _ ⟨h, hn⟩ => ⟨h.symm, fun ⟨w, h1, h2⟩ => hn ⟨w, h2.symm, h1.symm⟩⟩⟩,
            ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩⟩,
          fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Exact local dichotomy in any 4-regular `C₄`-free graph where every vertex
lies in a triangle: every vertex `v` is either a unique-triangle vertex
(`T.degree v = 2`, `U.degree v = 2`, neighborhood `K₂ + 2 K₁`) or a bowtie
vertex (`T.degree v = 4`, `U.degree v = 0`, neighborhood `2 K₂`). -/
theorem vertex_dichotomy [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (T U : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : V, G.degree v = 4)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hv : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)
    (hT : ∀ u v, T.Adj u v ↔ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v)
    (v : V) :
    (T.degree v = 2 ∧ U.degree v = 2 ∧
      ∃ a b c d : V,
        [a, b, c, d].Nodup ∧
        G.neighborFinset v = {a, b, c, d} ∧
        T.neighborFinset v = {a, b} ∧
        U.neighborFinset v = {c, d} ∧
        G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧
        ¬ G.Adj b c ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d) ∨
    (T.degree v = 4 ∧ U.degree v = 0 ∧
      ∃ a b c d : V,
        [a, b, c, d].Nodup ∧
        G.neighborFinset v = {a, b, c, d} ∧
        G.Adj a b ∧ G.Adj c d) := by
  obtain ⟨a, b, hva, hvb, hab⟩ := hv v
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have ha_mem : a ∈ G.neighborFinset v := (mem_neighborFinset G v a).2 hva
  have hb_mem : b ∈ (G.neighborFinset v).erase a :=
    mem_erase.mpr ⟨hab_ne.symm, (mem_neighborFinset G v b).2 hvb⟩
  set R : Finset V := ((G.neighborFinset v).erase a).erase b
  have hR_card : R.card = 2 := by
    have h1 : ((G.neighborFinset v).erase a).card = 3 := by
      rw [card_erase_of_mem ha_mem, card_neighborFinset_eq_degree, h4 v]
    rw [show R = ((G.neighborFinset v).erase a).erase b from rfl, card_erase_of_mem hb_mem, h1]
  obtain ⟨c, d, hcd_ne, hR_eq⟩ := Finset.card_eq_two.mp hR_card
  have hc_R : c ∈ R := by rw [hR_eq]; simp
  have hd_R : d ∈ R := by rw [hR_eq]; simp
  have hcb : c ≠ b := (mem_erase.mp hc_R).1
  have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc_R).2).1
  have hvc : G.Adj v c := (mem_neighborFinset G v c).1 (mem_erase.mp (mem_erase.mp hc_R).2).2
  have hdb : d ≠ b := (mem_erase.mp hd_R).1
  have hda : d ≠ a := (mem_erase.mp (mem_erase.mp hd_R).2).1
  have hvd : G.Adj v d := (mem_neighborFinset G v d).1 (mem_erase.mp (mem_erase.mp hd_R).2).2
  have hnd : [a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨hab_ne, hca.symm, hda.symm⟩, ⟨hcb.symm, hdb.symm⟩, hcd_ne⟩
  have hNv : G.neighborFinset v = {a, b, c, d} := by
    ext x
    constructor
    · intro hx
      by_cases hxa : x = a
      · simp [hxa]
      · by_cases hxb : x = b
        · simp [hxb]
        · have hxR : x ∈ R := mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
          rw [hR_eq] at hxR
          simp only [mem_insert, mem_singleton] at hxR ⊢
          rcases hxR with rfl | rfl <;> simp
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hnac : ¬ G.Adj a c := fun hac => by
    rcases hc4 v b a c hvb hab.symm hac hvc.symm with h | h
    · exact G.ne_of_adj hva h
    · exact hcb h.symm
  have hnad : ¬ G.Adj a d := fun had => by
    rcases hc4 v b a d hvb hab.symm had hvd.symm with h | h
    · exact G.ne_of_adj hva h
    · exact hdb h.symm
  have hnbc : ¬ G.Adj b c := fun hbc => by
    rcases hc4 v a b c hva hab hbc hvc.symm with h | h
    · exact G.ne_of_adj hvb h
    · exact hca h.symm
  have hnbd : ¬ G.Adj b d := fun hbd => by
    rcases hc4 v a b d hva hab hbd hvd.symm with h | h
    · exact G.ne_of_adj hvb h
    · exact hda h.symm
  have ha_T : T.Adj v a := (hT v a).2 ⟨hva, b, hvb, hab.symm⟩
  have hb_T : T.Adj v b := (hT v b).2 ⟨hvb, a, hva, hab⟩
  have hc_T_iff : T.Adj v c ↔ G.Adj c d := by
    rw [hT v c]
    constructor
    · rintro ⟨_, w, hvw, hwc⟩
      have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).2 hvw
      rw [hNv] at hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact (hnac hwc).elim
      · exact (hnbc hwc).elim
      · exact (G.loopless.irrefl _ hwc).elim
      · exact hwc.symm
    · intro hcd; exact ⟨hvc, d, hvd, hcd.symm⟩
  have hd_T_iff : T.Adj v d ↔ G.Adj c d := by
    rw [hT v d]
    constructor
    · rintro ⟨_, w, hvw, hwd⟩
      have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).2 hvw
      rw [hNv] at hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact (hnad hwd).elim
      · exact (hnbd hwd).elim
      · exact hwd
      · exact (G.loopless.irrefl _ hwd).elim
    · intro hcd; exact ⟨hvd, c, hvc, hcd⟩
  by_cases hcd : G.Adj c d
  · right
    have hNT : T.neighborFinset v = {a, b, c, d} := by
      ext x
      rw [mem_neighborFinset]
      constructor
      · intro hx
        have hxg : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).2 ((hT v x).1 hx).1
        rwa [hNv] at hxg
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ha_T
        · exact hb_T
        · exact hc_T_iff.2 hcd
        · exact hd_T_iff.2 hcd
    have hNU : U.neighborFinset v = ∅ := by
      ext x
      simp only [mem_neighborFinset, notMem_empty, iff_false]
      intro hx
      have hxg : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).2 ((hU v x).1 hx).1
      rw [hNv] at hxg
      have hxT : T.Adj v x := by
        rw [← mem_neighborFinset, hNT]; exact hxg
      exact ((hU v x).1 hx).2 ((hT v x).1 hxT).2
    have hdT : T.degree v = 4 := by
      rw [← card_neighborFinset_eq_degree, hNT, ← hNv, card_neighborFinset_eq_degree, h4 v]
    have hdU : U.degree v = 0 := by
      rw [← card_neighborFinset_eq_degree, hNU, card_empty]
    exact ⟨hdT, hdU, a, b, c, d, hnd, hNv, hab, hcd⟩
  · left
    have hNT : T.neighborFinset v = {a, b} := by
      ext x
      rw [mem_neighborFinset]
      constructor
      · intro hx
        have hxg : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).2 ((hT v x).1 hx).1
        rw [hNv] at hxg
        simp only [mem_insert, mem_singleton] at hxg ⊢
        rcases hxg with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hcd (hc_T_iff.1 hx)).elim
        · exact (hcd (hd_T_iff.1 hx)).elim
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha_T
        · exact hb_T
    have hNU : U.neighborFinset v = {c, d} := by
      ext x
      rw [mem_neighborFinset]
      constructor
      · intro hx
        have hxg : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).2 ((hU v x).1 hx).1
        rw [hNv] at hxg
        simp only [mem_insert, mem_singleton] at hxg ⊢
        rcases hxg with hxa | hxb | hxc | hxd
        · subst hxa; exact (((hU v x).1 hx).2 ((hT v x).1 ha_T).2).elim
        · subst hxb; exact (((hU v x).1 hx).2 ((hT v x).1 hb_T).2).elim
        · exact Or.inl hxc
        · exact Or.inr hxd
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hxc | hxd
        · subst hxc; exact (hU v x).2 ⟨hvc, fun h => hcd (hc_T_iff.1 ((hT v x).2 ⟨hvc, h⟩))⟩
        · subst hxd; exact (hU v x).2 ⟨hvd, fun h => hcd (hd_T_iff.1 ((hT v x).2 ⟨hvd, h⟩))⟩
    have hdT : T.degree v = 2 := by
      rw [← card_neighborFinset_eq_degree, hNT, card_pair hab_ne]
    have hdU : U.degree v = 2 := by
      rw [← card_neighborFinset_eq_degree, hNU, card_pair hcd_ne]
    exact ⟨hdT, hdU, a, b, c, d, hnd, hNv, hNT, hNU, hab, hnac, hnad, hnbc, hnbd, hcd⟩

/-- Every simple cycle in the triangulated subgraph `T` has length 3 (`T` is a
triangular cactus / block-forest of triangles). -/
theorem no_cycle_ge_four_in_T
    (T : SimpleGraph V)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hcyc : ∀ n, 5 ≤ n → ∀ x : ℕ → V, (∀ k, x (k + n) = x k) →
      (∀ k, G.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, G.Adj (x k) w ∧ G.Adj w (x (k + 1)))
    (hT : ∀ u v, T.Adj u v ↔ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v)
    (v : V) (w : T.Walk v v) (hw : w.IsCycle) :
    w.length = 3 := by
  have hge3 : 3 ≤ w.length := hw.three_le_length
  have hne4 : w.length ≠ 4 := by
    intro hl
    match w with
    | .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))) =>
      have hnd := hw.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true,
        and_true, or_false] at hnd
      rcases hc4 _ _ _ _ ((hT _ _).1 e1).1 ((hT _ _).1 e2).1
          ((hT _ _).1 e3).1 ((hT _ _).1 e4).1 with h | h
      · exact hnd.2.1.2 h.symm
      · exact hnd.1.2.1 h
    | .nil => simp at hl
    | .cons _ .nil => simp at hl
    | .cons _ (.cons _ .nil) => simp at hl
    | .cons _ (.cons _ (.cons _ .nil)) => simp at hl
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hl
  have hlt5 : w.length < 5 := by
    by_contra hge5
    push Not at hge5
    set n := w.length
    let x : ℕ → V := fun k => w.getVert (k % n)
    have hper : ∀ k, x (k + n) = x k := fun k => by simp [x, Nat.add_mod_right]
    have hadjT : ∀ k, T.Adj (x k) (x (k + 1)) := by
      intro k
      have hk := Nat.mod_lt k (by omega : 0 < n)
      by_cases hlt : k % n + 1 < n
      · have hm : (k + 1) % n = k % n + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hlt]
        simp only [x, hm]
        exact w.adj_getVert_succ (by omega)
      · have hlast : k % n = n - 1 := by omega
        have hm : (k + 1) % n = 0 := by
          rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt (show 1 < n by omega),
            show n - 1 + 1 = n by omega, Nat.mod_self]
        simp only [x, hm, hlast, Walk.getVert_zero]
        have hstep := w.adj_getVert_succ (i := n - 1) (by omega)
        rwa [show n - 1 + 1 = n by omega, Walk.getVert_length] at hstep
    have hinj : ∀ a b, a < n → b < n → x a = x b → a = b := by
      intro a b ha hb hab
      have hnd : w.support.tail.Nodup := hw.support_nodup
      have hsuplen : w.support.length = n + 1 := Walk.length_support w
      have htail_len : w.support.tail.length = n := by simp [hsuplen]
      have htail_inj := List.nodup_iff_injective_getElem.mp hnd
      have hxa : x a = w.getVert a := by simp [x, Nat.mod_eq_of_lt ha]
      have hxb : x b = w.getVert b := by simp [x, Nat.mod_eq_of_lt hb]
      rw [hxa, hxb] at hab
      have hlast_eq : w.support.tail[n - 1]'(by omega) = v := by
        rw [List.getElem_tail]
        have h1 : w.support[n - 1 + 1]'(by omega) = w.support[n]'(by omega) := by congr 1; omega
        rw [h1, ← Walk.getVert_eq_support_getElem w (n := n) (by omega), Walk.getVert_length]
      have htail_get : ∀ i (hi : i < n), i ≠ 0 →
          w.getVert i = w.support.tail[i - 1]'(by rw [htail_len]; omega) := by
        intro i hi hi0
        rw [Walk.getVert_eq_support_getElem w (by omega), List.getElem_tail]
        congr 1; omega
      by_cases ha0 : a = 0
      · by_cases hb0 : b = 0
        · exact ha0.trans hb0.symm
        · exfalso
          rw [ha0, Walk.getVert_zero, htail_get b hb hb0] at hab
          have heq_t : w.support.tail[b - 1]'(by omega) = w.support.tail[n - 1]'(by omega) := by
            rw [← hab, hlast_eq]
          have := congrArg Fin.val
            (htail_inj (a₁ := ⟨b - 1, by omega⟩) (a₂ := ⟨n - 1, by omega⟩) heq_t)
          dsimp only at this; omega
      · by_cases hb0 : b = 0
        · exfalso
          rw [hb0, Walk.getVert_zero, htail_get a ha ha0] at hab
          have heq_t : w.support.tail[a - 1]'(by omega) = w.support.tail[n - 1]'(by omega) := by
            rw [hab, hlast_eq]
          have := congrArg Fin.val
            (htail_inj (a₁ := ⟨a - 1, by omega⟩) (a₂ := ⟨n - 1, by omega⟩) heq_t)
          dsimp only at this; omega
        · rw [htail_get a ha ha0, htail_get b hb hb0] at hab
          have := congrArg Fin.val
            (htail_inj (a₁ := ⟨a - 1, by omega⟩) (a₂ := ⟨b - 1, by omega⟩) hab)
          dsimp only at this; omega
    obtain ⟨k, hk⟩ := hcyc n hge5 x hper (fun k => ((hT _ _).1 (hadjT k)).1) hinj
    exact hk ((hT _ _).1 (hadjT k)).2
  omega

/-- Every 4-regular `C₄`-free graph satisfying `R3.H2` has at least one
unique-triangle vertex (`T.degree v = 2`, `U.degree v = 2`). -/
theorem exists_simple_vertex [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Nonempty V]
    (T U : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : V, G.degree v = 4)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hv : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)
    (hcyc : ∀ n, 5 ≤ n → ∀ x : ℕ → V, (∀ k, x (k + n) = x k) →
      (∀ k, G.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, G.Adj (x k) w ∧ G.Adj w (x (k + 1)))
    (hT : ∀ u v, T.Adj u v ↔ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v) :
    ∃ v : V, T.degree v = 2 ∧ U.degree v = 2 := by
  by_contra hall
  push Not at hall
  have hTdeg3 : ∀ v : V, 3 ≤ T.degree v := by
    intro v
    rcases vertex_dichotomy T U h4 hc4 hv hT hU v with ⟨h2, hu2, _⟩ | ⟨h4T, _, _⟩
    · exact (hall v h2 hu2).elim
    · omega
  have hTno4 : ¬ ∃ (v : V) (w : T.Walk v v), w.IsCycle ∧ w.length = 4 := by
    rintro ⟨v, w, hw, hl⟩
    have := no_cycle_ge_four_in_T T hc4 hcyc hT v w hw
    omega
  obtain ⟨k, f, hk5, hfinj, hfadj⟩ := W2HoleP5.exists_hole_ge_five (G := T) hTdeg3 hTno4
  let x : ℕ → V := fun m => f ⟨m % k, Nat.mod_lt m (by omega)⟩
  have hper : ∀ m, x (m + k) = x m := fun m => by simp [x, Nat.add_mod_right]
  have hadjT : ∀ m, T.Adj (x m) (x (m + 1)) := by
    intro m
    refine (hfadj ⟨m % k, Nat.mod_lt _ (by omega)⟩ ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩).2 ?_
    left
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hinj : ∀ a b, a < k → b < k → x a = x b → a = b := by
    intro a b ha hb hab
    have h := hfinj hab
    have hv' := congrArg Fin.val h
    dsimp only at hv'
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv'
  obtain ⟨m, hm⟩ := hcyc k hk5 x hper (fun m => ((hT _ _).1 (hadjT m)).1) hinj
  exact hm ((hT _ _).1 (hadjT m)).2

/-- Every simple cycle in the non-triangulated subgraph `U` has length at least 5. -/
theorem u_cycle_length_ge_five
    (U : SimpleGraph V)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hU : ∀ u v, U.Adj u v ↔ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v)
    (v : V) (w : U.Walk v v) (hw : w.IsCycle) :
    5 ≤ w.length := by
  have hge3 := hw.three_le_length
  have hne3 : w.length ≠ 3 := by
    intro hl
    match w with
    | .cons e1 (.cons e2 (.cons e3 .nil)) =>
      exact ((hU _ _).1 e1).2 ⟨_, ((hU _ _).1 e3).1.symm, ((hU _ _).1 e2).1.symm⟩
    | .nil => simp at hl
    | .cons _ .nil => simp at hl
    | .cons _ (.cons _ .nil) => simp at hl
    | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp at hl
  have hne4 : w.length ≠ 4 := by
    intro hl
    match w with
    | .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))) =>
      have hnd := hw.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true,
        and_true, or_false] at hnd
      rcases hc4 _ _ _ _ ((hU _ _).1 e1).1 ((hU _ _).1 e2).1
          ((hU _ _).1 e3).1 ((hU _ _).1 e4).1 with h | h
      · exact hnd.2.1.2 h.symm
      · exact hnd.1.2.1 h
    | .nil => simp at hl
    | .cons _ .nil => simp at hl
    | .cons _ (.cons _ .nil) => simp at hl
    | .cons _ (.cons _ (.cons _ .nil)) => simp at hl
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hl
  omega

/-- Because `U` is 2-regular on the nonempty set of unique-triangle vertices and
0-regular elsewhere, `U` contains a simple cycle, forcing at least 5
unique-triangle vertices. -/
theorem exists_u_cycle_and_five_simple [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (U : SimpleGraph V) [DecidableRel U.Adj]
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hU : ∀ u v, U.Adj u v ↔ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v)
    (hUdeg : ∀ v : V, U.degree v = 2 ∨ U.degree v = 0)
    (hEx : ∃ v : V, U.degree v = 2) :
    (∃ (v : V) (w : U.Walk v v), w.IsCycle) ∧
    5 ≤ (univ.filter fun v : V => U.degree v = 2).card := by
  classical
  let P : ℕ → Prop := fun L => ∃ (a b : V) (p : U.Walk a b), p.IsPath ∧ p.length = L
  have hP1 : P 1 := by
    obtain ⟨v0, hv0⟩ := hEx
    have hne : (U.neighborFinset v0).Nonempty :=
      Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hv0]; omega)
    obtain ⟨v1, hv1⟩ := hne
    have hadj : U.Adj v0 v1 := (mem_neighborFinset U v0 v1).1 hv1
    exact ⟨v0, v1, Walk.cons hadj .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [U.ne_of_adj hadj]), rfl⟩
  have hPbound : ∀ L, P L → L ≤ Fintype.card V := by
    rintro L ⟨a, b, p, hp, rfl⟩
    have hlen : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    have := Walk.length_support p
    omega
  let Lmax := Nat.findGreatest P (Fintype.card V)
  have hLmax_P : P Lmax := Nat.findGreatest_spec (m := 1) (hPbound 1 hP1) hP1
  have hLmax_ge1 : 1 ≤ Lmax := Nat.le_findGreatest (hPbound 1 hP1) hP1
  have hLmax_max : ∀ L, P L → L ≤ Lmax := fun L hL => Nat.le_findGreatest (hPbound L hL) hL
  obtain ⟨a, b, p, hp, hplen⟩ := hLmax_P
  have hcyc_ex : ∃ (v : V) (w : U.Walk v v), w.IsCycle := by
    match p with
    | .nil => simp at hplen; omega
    | .cons haa1 rest =>
      rename_i a1
      have ha_deg : U.degree a = 2 := by
        rcases hUdeg a with h2 | h0
        · exact h2
        · exfalso
          have hmem : a1 ∈ U.neighborFinset a := (mem_neighborFinset U a a1).2 haa1
          have hpos : 0 < (U.neighborFinset a).card := Finset.card_pos.mpr ⟨a1, hmem⟩
          rw [card_neighborFinset_eq_degree, h0] at hpos
          omega
      have ha1_mem : a1 ∈ U.neighborFinset a := (mem_neighborFinset U a a1).2 haa1
      have hcard_er : ((U.neighborFinset a).erase a1).card = 1 := by
        rw [card_erase_of_mem ha1_mem, card_neighborFinset_eq_degree, ha_deg]
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((U.neighborFinset a).erase a1).card)
      have hz_ne_a1 : z ≠ a1 := (mem_erase.mp hz).1
      have haz : U.Adj a z := (mem_neighborFinset U a z).1 (mem_erase.mp hz).2
      have hza : U.Adj z a := haz.symm
      have hz_in : z ∈ (Walk.cons haa1 rest).support := by
        by_contra hnout
        have hp' : (Walk.cons hza (Walk.cons haa1 rest)).IsPath := Walk.IsPath.cons hp hnout
        have hle := hLmax_max (Lmax + 1) ⟨z, b, Walk.cons hza (Walk.cons haa1 rest), hp', by simp [hplen]⟩
        omega
      have hz_rest : z ∈ rest.support := by
        rw [Walk.support_cons, List.mem_cons] at hz_in
        rcases hz_in with rfl | hmem
        · exact (U.loopless.irrefl z hza).elim
        · exact hmem
      have hrest_path : rest.IsPath := hp.of_cons
      have ha_not_rest : a ∉ rest.support := (List.nodup_cons.mp hp.support_nodup).1
      let q := rest.takeUntil z hz_rest
      have hq_path : q.IsPath := hrest_path.takeUntil hz_rest
      have ha_not_q : a ∉ q.support := fun h => ha_not_rest (Walk.support_takeUntil_subset_support rest hz_rest h)
      have hq_pos : 1 ≤ q.length := by
        by_contra h0
        have hq0 : q.length = 0 := by omega
        have heq := Walk.eq_of_length_eq_zero hq0
        exact hz_ne_a1 heq.symm
      refine ⟨z, Walk.cons hza (Walk.cons haa1 q), ?_⟩
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨Walk.IsPath.cons hq_path ha_not_q, ?_⟩
      simp only [Walk.length_cons]
      omega
  refine ⟨hcyc_ex, ?_⟩
  obtain ⟨v, w, hw⟩ := hcyc_ex
  have hw5 : 5 ≤ w.length := u_cycle_length_ge_five U hc4 hU v w hw
  have hsub : w.support.tail.toFinset ⊆ univ.filter (fun x : V => U.degree x = 2) := by
    intro x hx
    rw [mem_filter]
    refine ⟨mem_univ x, ?_⟩
    have hx_mem : x ∈ w.support := List.mem_of_mem_tail (List.mem_toFinset.mp hx)
    have hne_nil : ¬ w.Nil := hw.not_nil
    have hdeg_pos : 0 < U.degree x := by
      cases w with
      | nil => exact (hne_nil Walk.Nil.nil).elim
      | cons e rest =>
        have hinc : ∃ y, U.Adj x y := by
          have : ∀ {s t : V} (p : U.Walk s t), ¬ p.Nil → x ∈ p.support → ∃ y, U.Adj x y := by
            intro s t p
            induction p with
            | nil => intro h; exact (h Walk.Nil.nil).elim
            | @cons s1 s2 s3 e1 r1 ih =>
              intro _ hx1
              rw [Walk.support_cons, List.mem_cons] at hx1
              rcases hx1 with rfl | hxr
              · exact ⟨s2, e1⟩
              · cases r1 with
                | nil =>
                  simp only [Walk.support_nil, List.mem_singleton] at hxr
                  subst hxr
                  exact ⟨s1, e1.symm⟩
                | cons e2 r2 =>
                  exact ih (by simp) hxr
          exact this (Walk.cons e rest) hne_nil hx_mem
        obtain ⟨y, hxy⟩ := hinc
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset U x y).2 hxy⟩
    rcases hUdeg x with h2 | h0
    · exact h2
    · omega
  have hcard_tail : w.support.tail.toFinset.card = w.length := by
    rw [List.toFinset_card_of_nodup hw.support_nodup]
    have := Walk.length_support w
    simp [this]
  have hle := card_le_card hsub
  omega

/-- Exact 15-vertex 2-ball around any unique-triangle vertex `x`: yields
`15 ≤ Fintype.card V`, and `16 ≤ Fintype.card V` whenever `x` has a vertex at
distance at least 3. -/
theorem two_ball_simple_vertex [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (T U : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : V, G.degree v = 4)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hv : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)
    (hT : ∀ u v, T.Adj u v ↔ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v)
    (x : V) (hxT : T.degree x = 2) :
    15 ≤ Fintype.card V ∧
    ((∃ w : V, ∀ p : G.Walk x w, 3 ≤ p.length) → 16 ≤ Fintype.card V) := by
  have hloc := vertex_dichotomy T U h4 hc4 hv hT hU x
  rcases hloc with ⟨_, _, a, b, c, d, hnd, hNx, _, _, hab, hnac, hnad, hnbc, hnbd, hncd⟩ | ⟨h4x, _⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false] at hnd
    obtain ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne⟩ := hnd
    have hxa : G.Adj x a := (mem_neighborFinset G x a).1 (by rw [hNx]; simp)
    have hxb : G.Adj x b := (mem_neighborFinset G x b).1 (by rw [hNx]; simp)
    have hxc : G.Adj x c := (mem_neighborFinset G x c).1 (by rw [hNx]; simp)
    have hxd : G.Adj x d := (mem_neighborFinset G x d).1 (by rw [hNx]; simp)
    let S0 : Finset V := {x}
    let S1 : Finset V := G.neighborFinset x
    let Sa : Finset V := ((G.neighborFinset a).erase x).erase b
    let Sb : Finset V := ((G.neighborFinset b).erase x).erase a
    let Sc : Finset V := (G.neighborFinset c).erase x
    let Sd : Finset V := (G.neighborFinset d).erase x
    have hc0 : S0.card = 1 := card_singleton x
    have hc1 : S1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 x]
    have hca : Sa.card = 2 := by
      have hx_a : x ∈ G.neighborFinset a := (mem_neighborFinset G a x).2 hxa.symm
      have hb_a : b ∈ (G.neighborFinset a).erase x :=
        mem_erase.mpr ⟨G.ne_of_adj hxb.symm, (mem_neighborFinset G a b).2 hab⟩
      rw [show Sa = ((G.neighborFinset a).erase x).erase b from rfl,
        card_erase_of_mem hb_a, card_erase_of_mem hx_a, card_neighborFinset_eq_degree, h4 a]
    have hcb : Sb.card = 2 := by
      have hx_b : x ∈ G.neighborFinset b := (mem_neighborFinset G b x).2 hxb.symm
      have ha_b : a ∈ (G.neighborFinset b).erase x :=
        mem_erase.mpr ⟨G.ne_of_adj hxa.symm, (mem_neighborFinset G b a).2 hab.symm⟩
      rw [show Sb = ((G.neighborFinset b).erase x).erase a from rfl,
        card_erase_of_mem ha_b, card_erase_of_mem hx_b, card_neighborFinset_eq_degree, h4 b]
    have hcc : Sc.card = 3 := by
      have hx_c : x ∈ G.neighborFinset c := (mem_neighborFinset G c x).2 hxc.symm
      rw [show Sc = (G.neighborFinset c).erase x from rfl,
        card_erase_of_mem hx_c, card_neighborFinset_eq_degree, h4 c]
    have hcd : Sd.card = 3 := by
      have hx_d : x ∈ G.neighborFinset d := (mem_neighborFinset G d x).2 hxd.symm
      rw [show Sd = (G.neighborFinset d).erase x from rfl,
        card_erase_of_mem hx_d, card_neighborFinset_eq_degree, h4 d]
    have hdisj_S1_Sa : Disjoint S1 Sa := by
      rw [Finset.disjoint_left]
      intro z hz1 hza
      rw [show S1 = G.neighborFinset x from rfl, hNx] at hz1
      have hzb : z ≠ b := (mem_erase.mp hza).1
      have haz : G.Adj a z := (mem_neighborFinset G a z).1 (mem_erase.mp (mem_erase.mp hza).2).2
      simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl _ haz
      · exact hzb rfl
      · exact hnac haz
      · exact hnad haz
    have hdisj_S1_Sb : Disjoint S1 Sb := by
      rw [Finset.disjoint_left]
      intro z hz1 hzb
      rw [show S1 = G.neighborFinset x from rfl, hNx] at hz1
      have hza : z ≠ a := (mem_erase.mp hzb).1
      have hbz : G.Adj b z := (mem_neighborFinset G b z).1 (mem_erase.mp (mem_erase.mp hzb).2).2
      simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl | rfl | rfl
      · exact hza rfl
      · exact G.loopless.irrefl _ hbz
      · exact hnbc hbz
      · exact hnbd hbz
    have hdisj_S1_Sc : Disjoint S1 Sc := by
      rw [Finset.disjoint_left]
      intro z hz1 hzc
      rw [show S1 = G.neighborFinset x from rfl, hNx] at hz1
      have hcz : G.Adj c z := (mem_neighborFinset G c z).1 (mem_erase.mp hzc).2
      simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl | rfl | rfl
      · exact hnac hcz.symm
      · exact hnbc hcz.symm
      · exact G.loopless.irrefl _ hcz
      · exact hncd hcz
    have hdisj_S1_Sd : Disjoint S1 Sd := by
      rw [Finset.disjoint_left]
      intro z hz1 hzd
      rw [show S1 = G.neighborFinset x from rfl, hNx] at hz1
      have hdz : G.Adj d z := (mem_neighborFinset G d z).1 (mem_erase.mp hzd).2
      simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl | rfl | rfl
      · exact hnad hdz.symm
      · exact hnbd hdz.symm
      · exact hncd hdz.symm
      · exact G.loopless.irrefl _ hdz
    have hdisj_pair : ∀ {p q : V}, p ≠ q → G.Adj x p → G.Adj x q →
        Disjoint ((G.neighborFinset p).erase x) ((G.neighborFinset q).erase x) := by
      intro p q hpq hxp hxq
      rw [Finset.disjoint_left]
      intro z hzp hzq
      have hzx : z ≠ x := (mem_erase.mp hzp).1
      have hpz : G.Adj p z := (mem_neighborFinset G p z).1 (mem_erase.mp hzp).2
      have hqz : G.Adj q z := (mem_neighborFinset G q z).1 (mem_erase.mp hzq).2
      rcases hc4 x p z q hxp hpz hqz.symm hxq.symm with h | h
      · exact hzx h.symm
      · exact hpq h
    have hSa_sub : Sa ⊆ (G.neighborFinset a).erase x := erase_subset _ _
    have hSb_sub : Sb ⊆ (G.neighborFinset b).erase x := erase_subset _ _
    have hdisj_ab : Disjoint Sa Sb := (hdisj_pair hab_ne hxa hxb).mono hSa_sub hSb_sub
    have hdisj_ac : Disjoint Sa Sc := (hdisj_pair hac_ne hxa hxc).mono hSa_sub (Subset.refl _)
    have hdisj_ad : Disjoint Sa Sd := (hdisj_pair had_ne hxa hxd).mono hSa_sub (Subset.refl _)
    have hdisj_bc : Disjoint Sb Sc := (hdisj_pair hbc_ne hxb hxc).mono hSb_sub (Subset.refl _)
    have hdisj_bd : Disjoint Sb Sd := (hdisj_pair hbd_ne hxb hxd).mono hSb_sub (Subset.refl _)
    have hdisj_cd : Disjoint Sc Sd := hdisj_pair hcd_ne hxc hxd
    have hdisj_01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_singleton_left, mem_neighborFinset]; exact G.loopless.irrefl x
    have hdisj_0a : Disjoint S0 Sa := by
      rw [Finset.disjoint_singleton_left]; intro h; exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
    have hdisj_0b : Disjoint S0 Sb := by
      rw [Finset.disjoint_singleton_left]; intro h; exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
    have hdisj_0c : Disjoint S0 Sc := by
      rw [Finset.disjoint_singleton_left]; intro h; exact (mem_erase.mp h).1 rfl
    have hdisj_0d : Disjoint S0 Sd := by
      rw [Finset.disjoint_singleton_left]; intro h; exact (mem_erase.mp h).1 rfl
    let L2 : Finset V := Sa ∪ Sb ∪ Sc ∪ Sd
    have hL2_card : L2.card = 10 := by
      have h1 : (Sa ∪ Sb).card = 4 := by rw [card_union_of_disjoint hdisj_ab, hca, hcb]
      have h2 : (Sa ∪ Sb ∪ Sc).card = 7 := by
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ac, hdisj_bc⟩), h1, hcc]
      rw [show L2 = Sa ∪ Sb ∪ Sc ∪ Sd from rfl,
        card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdisj_ad, hdisj_bd⟩, hdisj_cd⟩), h2, hcd]
    have hdisj_0_L2 : Disjoint S0 L2 :=
      Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hdisj_0a, hdisj_0b⟩, hdisj_0c⟩, hdisj_0d⟩
    have hdisj_1_L2 : Disjoint S1 L2 :=
      Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hdisj_S1_Sa, hdisj_S1_Sb⟩, hdisj_S1_Sc⟩, hdisj_S1_Sd⟩
    let B2 : Finset V := S0 ∪ S1 ∪ L2
    have hB2_card : B2.card = 15 := by
      have h01 : (S0 ∪ S1).card = 5 := by rw [card_union_of_disjoint hdisj_01, hc0, hc1]
      rw [show B2 = S0 ∪ S1 ∪ L2 from rfl,
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_0_L2, hdisj_1_L2⟩),
        h01, hL2_card]
    have h15 : 15 ≤ Fintype.card V := by
      rw [← hB2_card]; exact Finset.card_le_univ B2
    refine ⟨h15, fun ⟨w, hw⟩ => ?_⟩
    have hw_not : w ∉ B2 := by
      intro hmem
      simp only [B2, L2, S0, S1, Sa, Sb, Sc, Sd, mem_union, mem_singleton, mem_neighborFinset,
        mem_erase] at hmem
      rcases hmem with ((rfl | hxw) | (((⟨_, _, haw⟩ | ⟨_, _, hbw⟩) | ⟨_, hcw⟩) | ⟨_, hdw⟩))
      · have := hw Walk.nil; simp at this
      · have := hw (Walk.cons hxw .nil); simp at this
      · have := hw (Walk.cons hxa (Walk.cons haw .nil)); simp at this
      · have := hw (Walk.cons hxb (Walk.cons hbw .nil)); simp at this
      · have := hw (Walk.cons hxc (Walk.cons hcw .nil)); simp at this
      · have := hw (Walk.cons hxd (Walk.cons hdw .nil)); simp at this
    have h16 : (insert w B2).card = 16 := by rw [card_insert_of_notMem hw_not, hB2_card]
    have := Finset.card_le_univ (insert w B2)
    omega
  · omega

/-- In the bowtie-free branch (`∀ v, T.degree v = 2`), the triangles partition
`V` into disjoint `K₃`'s so `3 ∣ Fintype.card V`, and diameter `≥ 3` forces
`18 ≤ Fintype.card V`. -/
theorem bowtie_free_bounds [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (T U : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : V, G.degree v = 4)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hv : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)
    (hT : ∀ u v, T.Adj u v ↔ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v)
    (hT2 : ∀ v : V, T.degree v = 2)
    (hdiam3 : ∃ u w : V, ∀ p : G.Walk u w, 3 ≤ p.length) :
    3 ∣ Fintype.card V ∧ 18 ≤ Fintype.card V := by
  let cl : V → Finset V := fun v => insert v (T.neighborFinset v)
  have hcl_card : ∀ v : V, (cl v).card = 3 := by
    intro v
    have hnot : v ∉ T.neighborFinset v := by rw [mem_neighborFinset]; exact T.loopless.irrefl v
    rw [card_insert_of_notMem hnot, card_neighborFinset_eq_degree, hT2 v]
  have hcl_self : ∀ v : V, v ∈ cl v := fun v => mem_insert_self v _
  have hcl_eq : ∀ v u : V, u ∈ cl v → cl u = cl v := by
    intro v u hu
    rcases vertex_dichotomy T U h4 hc4 hv hT hU v with
      ⟨_, _, a, b, c, d, hnd, _, hNT, _, hab, _⟩ | ⟨h4v, _⟩
    · have hab_T : T.Adj a b := (hT a b).2 ⟨hab, v,
        ((hT v a).1 ((mem_neighborFinset T v a).1 (by rw [hNT]; simp))).1.symm,
        ((hT v b).1 ((mem_neighborFinset T v b).1 (by rw [hNT]; simp))).1⟩
      have hva_T : T.Adj v a := (mem_neighborFinset T v a).1 (by rw [hNT]; simp)
      have hvb_T : T.Adj v b := (mem_neighborFinset T v b).1 (by rw [hNT]; simp)
      have hcl_v : cl v = {v, a, b} := by simp [cl, hNT]
      have hNT_a : T.neighborFinset a = {v, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hva_T.symm
          · exact hab_T
        · rw [card_neighborFinset_eq_degree, hT2 a, card_pair (G.ne_of_adj ((hT v b).1 hvb_T).1)]
      have hNT_b : T.neighborFinset b = {v, a} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hvb_T.symm
          · exact hab_T.symm
        · rw [card_neighborFinset_eq_degree, hT2 b, card_pair (G.ne_of_adj ((hT v a).1 hva_T).1)]
      rw [hcl_v] at hu ⊢
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hcl_v
      · simp only [cl, hNT_a]; ext z; simp [or_left_comm]
      · simp only [cl, hNT_b]; ext z; simp [or_comm, or_left_comm]
    · have := hT2 v; omega
  let F : Finset (Finset V) := univ.image cl
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset V)) id := by
    intro s1 hs1 s2 hs2 hne
    rw [Finset.mem_coe, mem_image] at hs1 hs2
    obtain ⟨v1, _, rfl⟩ := hs1
    obtain ⟨v2, _, rfl⟩ := hs2
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro w hw1 hw2
    exact hne ((hcl_eq v1 w hw1).symm.trans (hcl_eq v2 w hw2))
  have huniv : univ = F.biUnion id := by
    ext v
    simp only [mem_univ, mem_biUnion, id, true_iff]
    exact ⟨cl v, mem_image.mpr ⟨v, mem_univ v, rfl⟩, hcl_self v⟩
  have hcard_eq : Fintype.card V = 3 * F.card := by
    have h1 : (univ : Finset V).card = ∑ s ∈ F, s.card := by
      rw [huniv, card_biUnion hdisj]; rfl
    have h2 : ∑ s ∈ F, s.card = ∑ _s ∈ F, 3 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [mem_image] at hs
      obtain ⟨v, _, rfl⟩ := hs
      exact hcl_card v
    rw [Finset.card_univ] at h1
    rw [h1, h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdvd : 3 ∣ Fintype.card V := ⟨F.card, hcard_eq⟩
  obtain ⟨u, w, huw⟩ := hdiam3
  have h16 := (two_ball_simple_vertex T U h4 hc4 hv hT hU u (hT2 u)).2 ⟨w, huw⟩
  refine ⟨hdvd, ?_⟩
  omega

/-- Leaf-triangle theorem in the bowtie-containing branch (`∃ b, T.degree b = 4`):
a longest simple path in `T` reachable from a bowtie vertex `b0` has length `≥ 4`,
and its first three vertices form a leaf triangle `{x, y, z}` with `T.degree x = 2`,
`T.degree y = 2`, and `T.degree z = 4`. -/
theorem exists_leaf_triangle_of_bowtie [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (T U : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : V, G.degree v = 4)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hv : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)
    (hcyc : ∀ n, 5 ≤ n → ∀ x : ℕ → V, (∀ k, x (k + n) = x k) →
      (∀ k, G.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, G.Adj (x k) w ∧ G.Adj w (x (k + 1)))
    (hT : ∀ u v, T.Adj u v ↔ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v)
    (hbow : ∃ b : V, T.degree b = 4) :
    ∃ x y z : V,
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
      T.degree x = 2 ∧ T.degree y = 2 ∧ T.degree z = 4 := by
  classical
  obtain ⟨b0, hb0⟩ := hbow
  let P : ℕ → Prop := fun L =>
    ∃ (u v : V) (p : T.Walk u v), T.Reachable b0 u ∧ p.IsPath ∧ p.length = L
  have hP4 : P 4 := by
    rcases vertex_dichotomy T U h4 hc4 hv hT hU b0 with ⟨h2, _⟩ | ⟨_, _, a, b, c, d, hnd, hNb0, hab, hcd⟩
    · omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false] at hnd
      obtain ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne⟩ := hnd
      have hba : G.Adj b0 a := (mem_neighborFinset G b0 a).1 (by rw [hNb0]; simp)
      have hbb : G.Adj b0 b := (mem_neighborFinset G b0 b).1 (by rw [hNb0]; simp)
      have hbc : G.Adj b0 c := (mem_neighborFinset G b0 c).1 (by rw [hNb0]; simp)
      have hbd : G.Adj b0 d := (mem_neighborFinset G b0 d).1 (by rw [hNb0]; simp)
      have e1 : T.Adj a b := (hT a b).2 ⟨hab, b0, hba.symm, hbb⟩
      have e2 : T.Adj b b0 := (hT b b0).2 ⟨hbb.symm, a, hab.symm, hba.symm⟩
      have e3 : T.Adj b0 c := (hT b0 c).2 ⟨hbc, d, hbd, hcd.symm⟩
      have e4 : T.Adj c d := (hT c d).2 ⟨hcd, b0, hbc.symm, hbd⟩
      have ha_r : T.Reachable b0 a := ((hT b0 a).2 ⟨hba, b, hbb, hab.symm⟩).reachable
      refine ⟨a, d, .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ha_r, ?_, rfl⟩
      apply Walk.IsPath.mk'
      change [a, b, b0, c, d].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false]
      exact ⟨⟨hab_ne, G.ne_of_adj hba.symm, hac_ne, had_ne⟩,
        ⟨G.ne_of_adj hbb.symm, hbc_ne, hbd_ne⟩,
        ⟨G.ne_of_adj hbc, G.ne_of_adj hbd⟩, hcd_ne⟩
  have hPbound : ∀ L, P L → L ≤ Fintype.card V := by
    rintro L ⟨u, v, p, _, hp, rfl⟩
    have hlen : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    have := Walk.length_support p
    omega
  let Lmax := Nat.findGreatest P (Fintype.card V)
  have hLmax_P : P Lmax := Nat.findGreatest_spec (m := 4) (hPbound 4 hP4) hP4
  have hLmax_ge4 : 4 ≤ Lmax := Nat.le_findGreatest (hPbound 4 hP4) hP4
  have hLmax_max : ∀ L, P L → L ≤ Lmax := fun L hL => Nat.le_findGreatest (hPbound L hL) hL
  -- Helper: the start vertex of ANY longest simple path in T reachable from b0 has
  -- all its T-neighbors among its first two successors, hence T.degree = 2.
  have hstart_deg2 : ∀ {x y z u : V} (hxy : T.Adj x y) (hyz : T.Adj y z) (rest : T.Walk z u),
      T.Reachable b0 x →
      (Walk.cons hxy (Walk.cons hyz rest)).IsPath →
      (Walk.cons hxy (Walk.cons hyz rest)).length = Lmax →
      T.degree x = 2 ∧ T.Adj x z := by
    intro x y z u hxy hyz rest hrx hp hlen
    have hsub_nbr : T.neighborFinset x ⊆ {y, z} := by
      intro q hq
      have hxq : T.Adj x q := (mem_neighborFinset T x q).1 hq
      have hqx : T.Adj q x := hxq.symm
      have hq_in : q ∈ (Walk.cons hxy (Walk.cons hyz rest)).support := by
        by_contra hnout
        have hp' : (Walk.cons hqx (Walk.cons hxy (Walk.cons hyz rest))).IsPath :=
          Walk.IsPath.cons hp hnout
        have hle := hLmax_max (Lmax + 1)
          ⟨q, u, Walk.cons hqx (Walk.cons hxy (Walk.cons hyz rest)),
            hrx.trans hxq.reachable, hp', by simp [hlen]⟩
        omega
      simp only [Walk.support_cons, List.mem_cons] at hq_in
      rcases hq_in with rfl | rfl | hq_rest
      · exact (T.loopless.irrefl q hqx).elim
      · simp
      · have hrest_path : rest.IsPath := hp.of_cons.of_cons
        have hx_not_yr : x ∉ (Walk.cons hyz rest).support := (List.nodup_cons.mp hp.support_nodup).1
        have hx_not_rest : x ∉ rest.support := fun h => hx_not_yr (by simp [Walk.support_cons, h])
        have hy_not_rest : y ∉ rest.support := (List.nodup_cons.mp hp.of_cons.support_nodup).1
        let seg := rest.takeUntil q hq_rest
        have hseg_path : seg.IsPath := hrest_path.takeUntil hq_rest
        have hy_not_seg : y ∉ seg.support := fun h => hy_not_rest (Walk.support_takeUntil_subset_support rest hq_rest h)
        have hx_not_seg : x ∉ seg.support := fun h => hx_not_rest (Walk.support_takeUntil_subset_support rest hq_rest h)
        have htail_path : (Walk.cons hxy (Walk.cons hyz seg)).IsPath :=
          Walk.IsPath.cons (Walk.IsPath.cons hseg_path hy_not_seg)
            (by rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨T.ne_of_adj hxy, hx_not_seg⟩)
        let cyc : T.Walk q q := Walk.cons hqx (Walk.cons hxy (Walk.cons hyz seg))
        have hcyc_is : cyc.IsCycle := by
          rw [Walk.isCycle_iff_isPath_tail_and_le_length]
          exact ⟨htail_path, by simp [cyc]⟩
        have hlen3 := no_cycle_ge_four_in_T T hc4 hcyc hT q cyc hcyc_is
        have hseg0 : seg.length = 0 := by
          dsimp only [cyc] at hlen3
          simp only [Walk.length_cons] at hlen3
          omega
        have hqz : z = q := Walk.eq_of_length_eq_zero hseg0
        simp [hqz]
    have hdeg_le2 : T.degree x ≤ 2 := by
      rw [← card_neighborFinset_eq_degree]
      exact (card_le_card hsub_nbr).trans ((card_insert_le y {z}).trans (by simp))
    have hdeg_eq2 : T.degree x = 2 := by
      rcases vertex_dichotomy T U h4 hc4 hv hT hU x with ⟨h2, _⟩ | ⟨h4x, _⟩
      · exact h2
      · omega
    have hyz_ne : y ≠ z := T.ne_of_adj hyz
    have hNT_eq : T.neighborFinset x = {y, z} :=
      Finset.eq_of_subset_of_card_le hsub_nbr
        (by rw [card_neighborFinset_eq_degree, hdeg_eq2, card_pair hyz_ne])
    have hxz : T.Adj x z := (mem_neighborFinset T x z).1 (by rw [hNT_eq]; simp)
    exact ⟨hdeg_eq2, hxz⟩
  obtain ⟨u0, v0, p0, hr0, hp0, hlen0⟩ := hLmax_P
  match p0 with
  | .nil => simp at hlen0; omega
  | .cons _ .nil => simp at hlen0; omega
  | .cons _ (.cons _ .nil) => simp at hlen0; omega
  | .cons hxy (.cons hyz (.cons hzr rest2)) =>
    rename_i y z r
    let rest : T.Walk z v0 := Walk.cons hzr rest2
    have hdeg_x_xz := hstart_deg2 hxy hyz rest hr0 hp0 hlen0
    obtain ⟨hdeg_x, hxz⟩ := hdeg_x_xz
    have hrest_path : rest.IsPath := hp0.of_cons.of_cons
    have hx_not_yr : u0 ∉ (Walk.cons hyz rest).support := (List.nodup_cons.mp hp0.support_nodup).1
    have hx_not_rest : u0 ∉ rest.support := fun h => hx_not_yr (by simp [Walk.support_cons, h])
    have hy_not_rest : y ∉ rest.support := (List.nodup_cons.mp hp0.of_cons.support_nodup).1
    have hp_swap : (Walk.cons hxy.symm (Walk.cons hxz rest)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons hrest_path hx_not_rest)
        (by rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨(T.ne_of_adj hxy).symm, hy_not_rest⟩)
    have hlen_swap : (Walk.cons hxy.symm (Walk.cons hxz rest)).length = Lmax := by
      simpa [rest] using hlen0
    have hdeg_y := (hstart_deg2 hxy.symm hxz rest (hr0.trans hxy.reachable) hp_swap hlen_swap).1
    have hr_ne_x : r ≠ u0 := fun h => hx_not_rest (by rw [← h]; simp [rest])
    have hr_ne_y : r ≠ y := fun h => hy_not_rest (by rw [← h]; simp [rest])
    have hxy_ne : u0 ≠ y := T.ne_of_adj hxy
    have hsub3 : ({u0, y, r} : Finset V) ⊆ T.neighborFinset z := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rw [mem_neighborFinset]
      rcases hq with rfl | rfl | rfl
      · exact hxz.symm
      · exact hyz.symm
      · exact hzr
    have hcard3 : ({u0, y, r} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy_ne, hr_ne_x.symm]), card_pair hr_ne_y.symm]
    have hdeg_z_ge3 : 3 ≤ T.degree z := by
      rw [← card_neighborFinset_eq_degree, ← hcard3]
      exact card_le_card hsub3
    have hdeg_z : T.degree z = 4 := by
      rcases vertex_dichotomy T U h4 hc4 hv hT hU z with ⟨h2, _⟩ | ⟨h4z, _⟩
      · omega
      · exact h4z
    exact ⟨u0, y, z, ((hT u0 y).1 hxy).1, ((hT y z).1 hyz).1, ((hT u0 z).1 hxz).1.symm,
      hdeg_x, hdeg_y, hdeg_z⟩

end W2QuarticTri

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H2_R1

open SimpleGraph Finset

/-- Connected bowtie-free 4-regular `C₄`-free branch where every vertex lies in
a unique triangle: the triangulated subgraph `T` is a 2-regular partition into
disjoint `K₃`'s (forcing `3 ∣ |W|`), the non-triangulated subgraph `U` is a
spanning 2-factor whose cycles all have length `≥ 5` and never a power of 2,
diameter is at least 3 (Avery Carr 2025), order satisfies `18 ≤ |W|` (15-vertex
2-ball + `diam ≥ 3` + `3 ∣ |W|`), with explicit induced hole `≥ 5` and induced
`P₅` (Gao-Shan 2022), and target lifted to `4 ≤ k`. -/
def H1 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ H.IsBipartite →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, T.degree v = 2) →
    (∀ v, U.degree v = 2) →
    (∀ (v : W) (w : U.Walk v v), w.IsCycle →
      5 ≤ w.length ∧ ∀ k, 2 ≤ k → w.length ≠ 2 ^ k) →
    3 ∣ Fintype.card W →
    18 ≤ Fintype.card W →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    (∃ u v : W, ∀ p : H.Walk u v, 3 ≤ p.length) →
    (∃ (k : ℕ) (f : Fin k → W),
      5 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : W,
      [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bowtie-containing 4-regular `C₄`-free branch where every vertex
lies in a triangle and `T` is a triangular cactus (every cycle in `T` has
length 3): every vertex is either unique-triangle (`deg_T = 2`, `deg_U = 2`) or
bowtie (`deg_T = 4`, `deg_U = 0`), there is an explicit leaf triangle `{x, y, z}`
with `deg_T x = deg_T y = 2` and `deg_T z = 4`, `U` is a nonempty 2-factor on
the unique-triangle set (`|S| ≥ 5`, every `U`-cycle of length `≥ 5` and never a
power of 2), order satisfies `15 ≤ |W|`, diameter is at least 3 (Avery Carr
2025), with explicit induced hole `≥ 5` and induced `P₅` (Gao-Shan 2022), and
target lifted to `4 ≤ k`. -/
def H2 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ H.IsBipartite →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, (T.degree v = 2 ∧ U.degree v = 2) ∨ (T.degree v = 4 ∧ U.degree v = 0)) →
    (∀ (v : W) (w : T.Walk v v), w.IsCycle → w.length = 3) →
    (∀ (v : W) (w : U.Walk v v), w.IsCycle →
      5 ≤ w.length ∧ ∀ k, 2 ≤ k → w.length ≠ 2 ^ k) →
    (∃ x y z : W, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x ∧
      T.degree x = 2 ∧ T.degree y = 2 ∧ T.degree z = 4) →
    5 ≤ (univ.filter fun v : W => U.degree v = 2).card →
    15 ≤ Fintype.card W →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    (∃ u v : W, ∀ p : H.Walk u v, 3 ≤ p.length) →
    (∃ (k : ℕ) (f : Fin k → W),
      5 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : W,
      [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2 W0 H0 _ _ hne0 h4_0 hc4_0 hv_0 hcyc_0
  classical
  obtain ⟨v0⟩ := hne0
  let S : Set W0 := {x | H0.Reachable v0 x}
  let H := H0.induce S
  let r : S := ⟨v0, Reachable.refl v0⟩
  obtain ⟨hconn, h4_raw, hc4, hv, hcyc, hlift⟩ :=
    W2QuarticTri.component_reduction_tri (G := H0) v0 h4_0 hc4_0 hv_0 hcyc_0
  have : Nonempty S := ⟨r⟩
  have h4 : ∀ v : S, H.degree v = 4 := fun v => by convert h4_raw v
  have hdeg3 : ∀ v : S, 3 ≤ H.degree v := fun v => by have := h4 v; omega
  have no4 : ¬ ∃ (v : S) (w : H.Walk v v), w.IsCycle ∧ w.length = 4 :=
    W2QuarticTri.no_cycle4_of_quad hc4
  have hnbip : ¬ H.IsBipartite := by
    rintro ⟨col⟩
    obtain ⟨a, b, hra, hrb, hab⟩ := hv r
    have h1' : col r ≠ col a := col.valid hra
    have h2' : col r ≠ col b := col.valid hrb
    have h3' : col a ≠ col b := col.valid hab
    have := (col r).isLt; have := (col a).isLt; have := (col b).isLt
    omega
  by_cases h48 : ∃ (v : S) (w : H.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
  · obtain ⟨v, w, hw, hl | hl⟩ := h48
    · exact ⟨2, by decide, hlift 4 (W2QuarticTri.copy_of_isCycle (by decide) w hw hl)⟩
    · exact ⟨3, by decide, hlift 8 (W2QuarticTri.copy_of_isCycle (by decide) w hw hl)⟩
  by_cases hdiam2 : ∀ u v : S, ∃ p : H.Walk u v, p.length ≤ 2
  · have hmin3 : 3 ≤ H.minDegree := by
      obtain ⟨v, hv'⟩ := H.exists_minimal_degree_vertex
      rw [hv']; exact hdeg3 v
    obtain ⟨k, v, w, hk, hw, hl⟩ := W2DiamTwo.diam_two_c4_or_c8 (G := H) hmin3 hdiam2
    have hge3 : 3 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    exact ⟨k, hk, hlift (2 ^ k) (W2QuarticTri.copy_of_isCycle hge3 w hw hl)⟩
  have hdiam3 : ∃ u v : S, ∀ p : H.Walk u v, 3 ≤ p.length := by
    push Not at hdiam2
    obtain ⟨u, v, huv⟩ := hdiam2
    exact ⟨u, v, fun p => by have := huv p; omega⟩
  have hhole5 := W2HoleP5.exists_hole_ge_five (G := H) hdeg3 no4
  have hp5 : ∃ v0 v1 v2 v3 v4 : S,
      [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4 := by
    by_contra hnp5
    exact no4 (W2HoleP5.c4_of_p5_free (G := H) hdeg3 hnp5)
  obtain ⟨T, U, hT, hU⟩ := W2QuarticTri.exists_tri_nontri_graphs (G := H)
  have hUle : U ≤ H := fun u v h => ((hU u v).1 h).1
  by_cases hU2pow : ∃ (v : S) (w : U.Walk v v) (k : ℕ), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k
  · obtain ⟨v, w, k, hk, hw, hl⟩ := hU2pow
    have hge3 : 3 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    exact ⟨k, hk, hlift (2 ^ k)
      ((W2QuarticTri.copy_of_isCycle hge3 w hw hl).trans (IsContained.of_le hUle))⟩
  have hUcyc : ∀ (v : S) (w : U.Walk v v), w.IsCycle →
      5 ≤ w.length ∧ ∀ k, 2 ≤ k → w.length ≠ 2 ^ k := by
    intro v w hw
    refine ⟨W2QuarticTri.u_cycle_length_ge_five U hc4 hU v w hw, fun k hk hl =>
      hU2pow ⟨v, w, k, hk, hw, hl⟩⟩
  have hdich : ∀ v : S, (T.degree v = 2 ∧ U.degree v = 2) ∨ (T.degree v = 4 ∧ U.degree v = 0) := by
    intro v
    rcases W2QuarticTri.vertex_dichotomy T U h4 hc4 hv hT hU v with ⟨h2, hu2, _⟩ | ⟨h4T, hu0, _⟩
    · exact Or.inl ⟨h2, hu2⟩
    · exact Or.inr ⟨h4T, hu0⟩
  by_cases hbow : ∃ b : S, T.degree b = 4
  · have hTcyc := W2QuarticTri.no_cycle_ge_four_in_T T hc4 hcyc hT
    have hleaf := W2QuarticTri.exists_leaf_triangle_of_bowtie T U h4 hc4 hv hcyc hT hU hbow
    have hUdeg : ∀ v : S, U.degree v = 2 ∨ U.degree v = 0 := fun v => by
      rcases hdich v with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
    obtain ⟨v_s, hv_sT, hv_sU⟩ := W2QuarticTri.exists_simple_vertex T U h4 hc4 hv hcyc hT hU
    have h5S := (W2QuarticTri.exists_u_cycle_and_five_simple U hc4 hU hUdeg ⟨v_s, hv_sU⟩).2
    have h15 := (W2QuarticTri.two_ball_simple_vertex T U h4 hc4 hv hT hU v_s hv_sT).1
    obtain ⟨k, hk, hcopy⟩ :=
      h2 S H T U hconn h4 hc4 hnbip hT hU hdich hTcyc hUcyc hleaf h5S h15 h48 hdiam3 hhole5 hp5
    exact ⟨k, by omega, hlift (2 ^ k) hcopy⟩
  · push Not at hbow
    have hT2 : ∀ v : S, T.degree v = 2 := fun v => by
      rcases hdich v with ⟨h2, _⟩ | ⟨h4T, _⟩
      · exact h2
      · exact (hbow v h4T).elim
    have hU2 : ∀ v : S, U.degree v = 2 := fun v => by
      rcases hdich v with ⟨_, hu2⟩ | ⟨h4T, _⟩
      · exact hu2
      · exact (hbow v h4T).elim
    obtain ⟨hdvd3, h18⟩ := W2QuarticTri.bowtie_free_bounds T U h4 hc4 hv hT hU hT2 hdiam3
    obtain ⟨k, hk, hcopy⟩ :=
      h1 S H T U hconn h4 hc4 hnbip hT hU hT2 hU2 hUcyc hdvd3 h18 h48 hdiam3 hhole5 hp5
    exact ⟨k, by omega, hlift (2 ^ k) hcopy⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H2_R1
