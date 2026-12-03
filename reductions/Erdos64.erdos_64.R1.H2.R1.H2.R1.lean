import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1
import Mathlib

namespace W2GirthTen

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

private theorem cycle6 {a b c d e f : V}
    (hnd : [b, c, d, e, f, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d)
    (e4 : G.Adj d e) (e5 : G.Adj e f) (e6 : G.Adj f a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 .nil))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private theorem cycle8 {a b c d e f g h : V}
    (hnd : [b, c, d, e, f, g, h, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e)
    (e5 : G.Adj e f) (e6 : G.Adj f g) (e7 : G.Adj g h) (e8 : G.Adj h a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4
    (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private lemma nodup_bipart6 {s : V → Fin 2} {x1 x2 x3 y1 y2 y3 : V}
    (hx1 : s x1 = s x2) (hx2 : s x1 = s x3)
    (hy1 : s y1 ≠ s x1) (hy2 : s y2 ≠ s x1) (hy3 : s y3 ≠ s x1)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k23 : y2 ≠ y3) :
    [y1, x2, y2, x3, y3, x1].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false]
  repeat' apply And.intro
  all_goals grind

private lemma nodup_bipart8 {s : V → Fin 2} {x1 x2 x3 x4 y1 y2 y3 y4 : V}
    (hx2 : s x2 = s x1) (hx3 : s x3 = s x1) (hx4 : s x4 = s x1)
    (hy1 : s y1 ≠ s x1) (hy2 : s y2 ≠ s x1) (hy3 : s y3 ≠ s x1) (hy4 : s y4 ≠ s x1)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k14 : y1 ≠ y4)
    (k23 : y2 ≠ y3) (k24 : y2 ≠ y4) (k34 : y3 ≠ y4) :
    [y1, x2, y2, x3, y3, x4, y4, x1].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true, or_false]
  repeat' apply And.intro
  all_goals grind

private lemma same_of_adj2 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    {x u y : V} (h1 : G.Adj x u) (h2 : G.Adj u y) : s y = s x := by
  have c1 := hc h1; have c2 := hc h2; omega

private lemma diff_of_adj3 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    {x u v w : V} (h1 : G.Adj x u) (h2 : G.Adj u v) (h3 : G.Adj v w) : s w ≠ s x := by
  have c1 := hc h1; have c2 := hc h2; have c3 := hc h3; omega

private lemma unique_walk2 (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x u1 u2 y : V} (hy : y ≠ x)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 y) (k1 : G.Adj x u2) (k2 : G.Adj u2 y) :
    u1 = u2 := by
  by_contra hne
  exact no4 (cycle4 h1.ne hy.symm k1.ne h2.ne hne k2.ne.symm h1 h2 k2.symm k1.symm)

private lemma no_loop4 (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x u v w : V} (hvx : v ≠ x) (hwu : w ≠ u)
    (h1 : G.Adj x u) (h2 : G.Adj u v) (h3 : G.Adj v w) (h4 : G.Adj w x) : False :=
  no4 (cycle4 h1.ne hvx.symm h4.ne.symm h2.ne hwu.symm h3.ne h1 h2 h3 h4)

private lemma no_walk2_walk4 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    {x u1 u2 v2 w2 y : V} (hyx : y ≠ x) (hv2x : v2 ≠ x) (hw2u2 : w2 ≠ u2) (hyv2 : y ≠ v2)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 y)
    (k1 : G.Adj x u2) (k2 : G.Adj u2 v2) (k3 : G.Adj v2 w2) (k4 : G.Adj w2 y) : False := by
  by_cases hu : u1 = u2
  · subst hu
    exact no4 (cycle4 h2.ne hw2u2.symm k2.ne k4.ne.symm hyv2 k3.ne.symm h2 k4.symm k3.symm k2.symm)
  by_cases hw : u1 = w2
  · subst hw
    exact no4 (cycle4 h1.ne hv2x.symm k1.ne k3.ne.symm hu k2.ne.symm h1 k3.symm k2.symm k1.symm)
  have sxv2 : s x = s v2 := (same_of_adj2 hc k1 k2).symm
  have sxy : s x = s y := (same_of_adj2 hc h1 h2).symm
  have hnd : [u1, y, w2, v2, u2, x].Nodup :=
    nodup_bipart6 sxy sxv2 (hc h1).symm (diff_of_adj3 hc k1 k2 k3) (hc k1).symm
      hyx.symm hv2x.symm hyv2 hw hu hw2u2
  exact no6 (cycle6 hnd h1 h2 k4.symm k3.symm k2.symm k1.symm)

private lemma unique_walk3 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    {x u1 v1 u2 v2 w : V} (hv1x : v1 ≠ x) (hwu1 : w ≠ u1) (hv2x : v2 ≠ x) (hwu2 : w ≠ u2)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 v1) (h3 : G.Adj v1 w)
    (k1 : G.Adj x u2) (k2 : G.Adj u2 v2) (k3 : G.Adj v2 w) :
    u1 = u2 ∧ v1 = v2 := by
  by_cases hu : u1 = u2
  · subst hu
    have hv : v1 = v2 := unique_walk2 no4 hwu1 h2 h3 k2 k3
    exact ⟨rfl, hv⟩
  by_cases hv : v1 = v2
  · subst hv
    exact (hu (unique_walk2 no4 hv1x h1 h2 k1 k2)).elim
  have hnd : [u1, v1, w, v2, u2, x].Nodup :=
    nodup_bipart6 (same_of_adj2 hc h1 h2).symm (same_of_adj2 hc k1 k2).symm
      (hc h1).symm (diff_of_adj3 hc h1 h2 h3) (hc k1).symm
      hv1x.symm hv2x.symm hv hwu1.symm hu hwu2
  exact (no6 (cycle6 hnd h1 h2 h3 k3.symm k2.symm k1.symm)).elim

private lemma unique_walk4 {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {x u1 v1 w1 u2 v2 w2 y : V}
    (hv1x : v1 ≠ x) (hw1u1 : w1 ≠ u1) (hyv1 : y ≠ v1)
    (hv2x : v2 ≠ x) (hw2u2 : w2 ≠ u2) (hyv2 : y ≠ v2)
    (h1 : G.Adj x u1) (h2 : G.Adj u1 v1) (h3 : G.Adj v1 w1) (h4 : G.Adj w1 y)
    (k1 : G.Adj x u2) (k2 : G.Adj u2 v2) (k3 : G.Adj v2 w2) (k4 : G.Adj w2 y) :
    u1 = u2 ∧ v1 = v2 ∧ w1 = w2 := by
  by_cases hyx : y = x
  · subst hyx
    exact (no_loop4 no4 hv1x hw1u1 h1 h2 h3 h4).elim
  by_cases hu : u1 = u2
  · subst hu
    by_cases hv : v1 = v2
    · subst hv
      exact ⟨rfl, rfl, unique_walk2 no4 hyv1 h3 h4 k3 k4⟩
    · have hnd : [v1, w1, y, w2, v2, u1].Nodup := by
        by_cases hw : w1 = w2
        · subst hw
          exact (hv (unique_walk2 no4 hw1u1 h2 h3 k2 k3)).elim
        have hsy : s y = s x := (same_of_adj2 hc h1 h2).symm ▸ same_of_adj2 hc h3 h4
        have hsv1 : s v1 = s x := same_of_adj2 hc h1 h2
        have hsv2 : s v2 = s x := same_of_adj2 hc k1 k2
        have hsu1 : s u1 ≠ s x := (hc h1).symm
        have hsw1 : s w1 ≠ s x := diff_of_adj3 hc h1 h2 h3
        have hsw2 : s w2 ≠ s x := diff_of_adj3 hc k1 k2 k3
        have : s w1 = s u1 := by omega
        have : s w2 = s u1 := by omega
        have : s v1 ≠ s u1 := by omega
        have : s y ≠ s u1 := by omega
        have : s v2 ≠ s u1 := by omega
        exact nodup_bipart6 (s := s) (by omega) (by omega) (by omega) (by omega) (by omega)
          hw1u1.symm hw2u2.symm hw hyv1.symm hv hyv2
      exact (no6 (cycle6 hnd h2 h3 h4 k4.symm k3.symm k2.symm)).elim
  by_cases hv : v1 = v2
  · subst hv
    exact (hu (unique_walk2 no4 hv1x h1 h2 k1 k2)).elim
  by_cases hw : w1 = w2
  · subst hw
    exact (hu (unique_walk3 hc no4 no6 hv1x hw1u1 hv2x hw2u2 h1 h2 h3 k1 k2 k3).1).elim
  by_cases hw1u2 : w1 = u2
  · subst hw1u2
    exact (no_loop4 no4 hv1x (Ne.symm hu) h1 h2 h3 k1.symm).elim
  by_cases hw2u1 : w2 = u1
  · subst hw2u1
    exact (no_loop4 no4 hv2x hu k1 k2 k3 h1.symm).elim
  have hsv1 : s v1 = s x := same_of_adj2 hc h1 h2
  have hsv2 : s v2 = s x := same_of_adj2 hc k1 k2
  have hsy : s y = s x := hsv1 ▸ same_of_adj2 hc h3 h4
  have hsu1 : s u1 ≠ s x := (hc h1).symm
  have hsu2 : s u2 ≠ s x := (hc k1).symm
  have hsw1 : s w1 ≠ s x := diff_of_adj3 hc h1 h2 h3
  have hsw2 : s w2 ≠ s x := diff_of_adj3 hc k1 k2 k3
  have hnd : [u1, v1, w1, y, w2, v2, u2, x].Nodup :=
    nodup_bipart8 hsv1 hsy hsv2 hsu1 hsw1 hsw2 hsu2
      hv1x.symm (Ne.symm hyx) hv2x.symm hyv1.symm hv hyv2
      hw1u1.symm (Ne.symm hw2u1) hu hw hw1u2 hw2u2
  exact (no8 (cycle8 hnd h1 h2 h3 h4 k4.symm k3.symm k2.symm k1.symm)).elim

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem moore_layers {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    (x : V) :
    let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
    let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
    let P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
    1 + P2.card + P4.card ≤ (univ.filter fun z => s z = s x).card := by
  classical
  let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
  let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
  let P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
  let S := univ.filter fun z => s z = s x
  let f2 : (Σ _u : V, V) → V := fun p => p.2
  let f4 : (Σ _q : (Σ _p : (Σ _u : V, V), V), V) → V := fun r => r.2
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
    obtain ⟨hu, hv, hw⟩ := unique_walk4 hc no4 no6 no8
      h1.1.1.2.1 h1.1.2.1 h1.2.1 h2.1.1.2.1 h2.1.2.1 h2.2.1
      h1.1.1.1 h1.1.1.2.2 h1.1.2.2 h1.2.2 h2.1.1.1 h2.1.1.2.2 h2.1.2.2 h2.2.2
    subst hu; subst hv; subst hw; rfl
  let A0 : Finset V := {x}
  let A2 : Finset V := P2.image f2
  let A4 : Finset V := P4.image f4
  have hA0 : A0 ⊆ S := by intro z hz; simp [A0, S] at hz ⊢; exact hz ▸ rfl
  have hA2 : A2 ⊆ S := by
    intro z hz
    obtain ⟨⟨u, y⟩, hp, rfl⟩ := mem_image.mp hz
    simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    simp only [S, mem_filter, mem_univ, true_and, f2]
    exact same_of_adj2 hc hp.1 hp.2.2
  have hA4 : A4 ⊆ S := by
    intro z hz
    obtain ⟨⟨⟨⟨u, v⟩, w⟩, y⟩, hp, rfl⟩ := mem_image.mp hz
    simp only [P4, P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
    simp only [S, mem_filter, mem_univ, true_and, f4]
    exact (same_of_adj2 hc hp.1.1.1 hp.1.1.2.2) ▸ same_of_adj2 hc hp.1.2.2 hp.2.2
  have d02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    have hzx : z = x := by simpa [A0] using hz0
    obtain ⟨⟨u, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy
    simp only [P2, mem_sigma, mem_erase] at hp
    exact hp.2.1 (hy.trans hzx)
  have d04 : Disjoint A0 A4 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz4
    have hzx : z = x := by simpa [A0] using hz0
    obtain ⟨⟨⟨⟨u, v⟩, w⟩, y⟩, hp, hy⟩ := mem_image.mp hz4
    change y = z at hy
    have hyx : y = x := hy.trans hzx
    subst hyx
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
    exact no_walk2_walk4 hc no4 no6 hp1.2.1 hp2.1.1.2.1 hp2.1.2.1 hp2.2.1
      hp1.1 hp1.2.2 hp2.1.1.1 hp2.1.1.2.2 hp2.1.2.2 hp2.2.2
  have hsub : A0 ∪ (A2 ∪ A4) ⊆ S := union_subset hA0 (union_subset hA2 hA4)
  have hcard := Finset.card_le_card hsub
  rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d02, d04⟩),
      card_union_of_disjoint d24,
      Finset.card_image_of_injOn inj2, Finset.card_image_of_injOn inj4] at hcard
  have cA0 : A0.card = 1 := card_singleton x
  change 1 + P2.card + P4.card ≤ S.card
  omega

/-- If a bipartite graph with two non-adjacent degree-2 terminals and all other
vertices of degree 3 avoids 4-, 6-, and 8-cycles, then each colour class has at
least 31 vertices (so the full graph has at least 62 vertices, matching the
girth-10 Moore bound). -/
theorem thirty_one_of_no_six {a b : V} (s : V → Fin 2)
    (hc : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (diff : s a ≠ s b)
    (da : G.degree a = 2) (db : G.degree b = 2) (far : ¬ G.Adj a b)
    (cubic : ∀ x, x ≠ a → x ≠ b → G.degree x = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    31 ≤ (univ.filter fun x => s x = s a).card := by
  classical
  let S := univ.filter fun x => s x = s a
  have deg_of_color_a {v : V} (hv : s v = s a) (hva : v ≠ a) : G.degree v = 3 :=
    cubic v hva (fun eq => diff (hv.symm.trans (congrArg s eq)))
  have deg_of_color_b {v : V} (hv : s v ≠ s a) (hvb : v ≠ b) : G.degree v = 3 :=
    cubic v (fun eq => hv (congrArg s eq)) hvb
  have eraseCard {u v : V} (h : G.Adj u v) : ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 h), card_neighborFinset_eq_degree]
  -- Pass 1: Moore layers from `a` give |S| >= 20.
  have twenty : 20 ≤ S.card := by
    have hml := moore_layers (G := G) hc no4 no6 no8 a
    set P2 := (G.neighborFinset a).sigma fun u => (G.neighborFinset u).erase a
    set P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
    set P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
    have cP2 : P2.card = 4 := by
      rw [card_sigma]
      have h1 : ∀ u ∈ G.neighborFinset a, ((G.neighborFinset u).erase a).card = 2 := by
        intro u hu
        have hau := (G.mem_neighborFinset _ _).1 hu
        rw [eraseCard hau.symm, deg_of_color_b (hc hau).symm (fun eq => far (eq ▸ hau))]
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, da]
    have cP3 : P3.card = 8 := by
      rw [card_sigma]
      have h1 : ∀ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card = 2 := by
        rintro ⟨u, v⟩ hp
        simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
        rw [eraseCard hp.2.2.symm, deg_of_color_a (same_of_adj2 hc hp.1 hp.2.2) hp.2.1]
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, cP2]
    have inj3 : Set.InjOn (fun q : (Σ _p : (Σ _u : V, V), V) => q.2) (P3 : Set _) := by
      rintro ⟨⟨u1, v1⟩, w1⟩ h1 ⟨⟨u2, v2⟩, w2⟩ h2 eq
      change w1 = w2 at eq
      subst eq
      simp only [P3, P2, mem_sigma, mem_coe, mem_neighborFinset, mem_erase] at h1 h2
      obtain ⟨hu, hv⟩ := unique_walk3 hc no4 no6 h1.1.2.1 h1.2.1 h2.1.2.1 h2.2.1
        h1.1.1 h1.1.2.2 h1.2.2 h2.1.1 h2.1.2.2 h2.2.2
      subst hu; subst hv; rfl
    have hbad : (P3.filter fun q => q.2 = b).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro q1 hq1 q2 hq2
      exact inj3 (mem_filter.mp hq1).1 (mem_filter.mp hq2).1
        ((mem_filter.mp hq1).2.trans (mem_filter.mp hq2).2.symm)
    have cP4 : 15 ≤ P4.card := by
      rw [card_sigma]
      have hstep (q : Σ _p : (Σ _u : V, V), V) (hq : q ∈ P3) :
          (if q.2 = b then 1 else 2) ≤ ((G.neighborFinset q.2).erase q.1.2).card := by
        rcases q with ⟨⟨u, v⟩, w⟩
        simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq
        rw [eraseCard hq.2.2.symm]
        by_cases hwb : w = b
        · subst hwb; simp [db]
        · rw [deg_of_color_b (diff_of_adj3 hc hq.1.1 hq.1.2.2 hq.2.2) hwb]; simp [hwb]
      have hsum := Finset.sum_le_sum hstep
      have hsplit : (∑ q ∈ P3, if q.2 = b then 1 else 2) + (P3.filter fun q => q.2 = b).card =
          2 * P3.card := by
        have h2 : ∀ q ∈ P3, (if q.2 = b then 1 else 2) + (if q.2 = b then 1 else 0) = 2 := by
          intro q _; split_ifs <;> omega
        calc
          _ = (∑ q ∈ P3, if q.2 = b then 1 else 2) + ∑ q ∈ P3, (if q.2 = b then 1 else 0) := by
            simp [Finset.sum_boole]
          _ = ∑ q ∈ P3, ((if q.2 = b then 1 else 2) + (if q.2 = b then 1 else 0)) :=
            (Finset.sum_add_distrib).symm
          _ = ∑ _q ∈ P3, 2 := sum_congr rfl h2
          _ = 2 * P3.card := by simp [Nat.mul_comm]
      omega
    change 1 + P2.card + P4.card ≤ S.card at hml
    omega
  -- Pass 2: Pick x in S avoiding {a} ∪ N1(b) ∪ N2(a) ∪ N3(b) (size <= 15 < 20).
  have maxDeg (v : V) : G.degree v ≤ 3 := by
    by_cases hva : v = a
    · subst hva; omega
    by_cases hvb : v = b
    · subst hvb; omega
    exact (cubic v hva hvb).le
  have eraseLe {u v : V} (h : G.Adj u v) : ((G.neighborFinset u).erase v).card ≤ 2 := by
    rw [eraseCard h]; have := maxDeg u; omega
  let E0 : Finset V := {a}
  let E1 : Finset V := G.neighborFinset b
  let E2 : Finset V := (G.neighborFinset a).biUnion fun u => (G.neighborFinset u).erase a
  let E3 : Finset V := (G.neighborFinset b).biUnion fun u =>
    ((G.neighborFinset u).erase b).biUnion fun v => (G.neighborFinset v).erase u
  have cE1 : E1.card = 2 := by rw [card_neighborFinset_eq_degree, db]
  have cE2 : E2.card ≤ 4 := calc
    E2.card ≤ ∑ u ∈ G.neighborFinset a, ((G.neighborFinset u).erase a).card := card_biUnion_le
    _ ≤ ∑ _u ∈ G.neighborFinset a, 2 := sum_le_sum fun u hu => eraseLe ((G.mem_neighborFinset _ _).1 hu).symm
    _ = 4 := by simp [card_neighborFinset_eq_degree, da]
  have cE3 : E3.card ≤ 8 := calc
    E3.card ≤ ∑ u ∈ G.neighborFinset b, (((G.neighborFinset u).erase b).biUnion fun v => (G.neighborFinset v).erase u).card :=
      card_biUnion_le
    _ ≤ ∑ u ∈ G.neighborFinset b, ∑ v ∈ (G.neighborFinset u).erase b, ((G.neighborFinset v).erase u).card :=
      sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ u ∈ G.neighborFinset b, ∑ _v ∈ (G.neighborFinset u).erase b, 2 :=
      sum_le_sum fun _ _ => sum_le_sum fun v hv => eraseLe ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hv)).symm
    _ ≤ ∑ _u ∈ G.neighborFinset b, 4 := by
      refine sum_le_sum fun u hu => ?_
      simp only [sum_const, smul_eq_mul]
      have := eraseLe ((G.mem_neighborFinset _ _).1 hu).symm
      omega
    _ = 8 := by simp [card_neighborFinset_eq_degree, db]
  let E := E0 ∪ (E1 ∪ (E2 ∪ E3))
  have cE : E.card ≤ 15 := by
    have h1 := card_union_le E0 (E1 ∪ (E2 ∪ E3))
    have h2 := card_union_le E1 (E2 ∪ E3)
    have h3 := card_union_le E2 E3
    have cE0 : E0.card = 1 := card_singleton a
    change (E0 ∪ (E1 ∪ (E2 ∪ E3))).card ≤ 15
    omega
  have hne : (S \ E).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter S E
    have hinter : (S ∩ E).card ≤ E.card := Finset.card_le_card inter_subset_right
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxS, hxE⟩ := mem_sdiff.mp hx
  have hcx : s x = s a := (mem_filter.mp hxS).2
  have hxa : x ≠ a := fun eq => hxE (mem_union_left _ (by simp [E0, eq]))
  have hxb1 : x ∉ E1 := fun h => hxE (mem_union_right _ (mem_union_left _ h))
  have hxa2 : x ∉ E2 := fun h => hxE (mem_union_right _ (mem_union_right _ (mem_union_left _ h)))
  have hxb3 : x ∉ E3 := fun h => hxE (mem_union_right _ (mem_union_right _ (mem_union_right _ h)))
  have hml := moore_layers (G := G) hc no4 no6 no8 x
  set P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
  set P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
  set P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
  have hdx : G.degree x = 3 := deg_of_color_a hcx hxa
  have cP2 : P2.card = 6 := by
    rw [card_sigma]
    have h1 : ∀ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card = 2 := by
      intro u hu
      have hxu := (G.mem_neighborFinset _ _).1 hu
      have hub : u ≠ b := fun eq => hxb1 ((G.mem_neighborFinset _ _).2 (eq ▸ hxu).symm)
      rw [eraseCard hxu.symm, deg_of_color_b (hcx ▸ (hc hxu).symm) hub]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hdx]
  have cP3 : P3.card = 12 := by
    rw [card_sigma]
    have h1 : ∀ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card = 2 := by
      rintro ⟨u, v⟩ hp
      simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
      have hva : v ≠ a := by
        rintro rfl
        exact hxa2 (mem_biUnion.mpr ⟨u, (G.mem_neighborFinset _ _).2 hp.2.2.symm,
          mem_erase.mpr ⟨hp.2.1.symm, (G.mem_neighborFinset _ _).2 hp.1.symm⟩⟩)
      rw [eraseCard hp.2.2.symm, deg_of_color_a (hcx ▸ same_of_adj2 hc hp.1 hp.2.2) hva]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, cP2]
  have cP4 : P4.card = 24 := by
    rw [card_sigma]
    have h1 : ∀ q ∈ P3, ((G.neighborFinset q.2).erase q.1.2).card = 2 := by
      rintro ⟨⟨u, v⟩, w⟩ hq
      simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq
      have hwb : w ≠ b := by
        rintro rfl
        exact hxb3 (mem_biUnion.mpr ⟨v, (G.mem_neighborFinset _ _).2 hq.2.2.symm,
          mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hq.2.1.symm, (G.mem_neighborFinset _ _).2 hq.1.2.2.symm⟩,
            mem_erase.mpr ⟨hq.1.2.1.symm, (G.mem_neighborFinset _ _).2 hq.1.1.symm⟩⟩⟩)
      rw [eraseCard hq.2.2.symm, deg_of_color_b (hcx ▸ diff_of_adj3 hc hq.1.1 hq.1.2.2 hq.2.2) hwb]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, cP3]
  have hS : (univ.filter fun z => s z = s x) = S := by
    ext z; simp [S, hcx]
  rw [hS] at hml
  change 1 + P2.card + P4.card ≤ S.card at hml
  change 31 ≤ S.card
  omega

end W2GirthTen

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

namespace W2HighDeg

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

private lemma nbr_in_N_unique
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x a y z : V} (ha : G.Adj x a) (hy : G.Adj x y) (hay : G.Adj a y)
    (hz : G.Adj x z) (haz : G.Adj a z) : y = z := by
  by_contra hyz
  exact no4 (cycle4 hy.ne ha.ne hz.ne hay.ne.symm hyz haz.ne hy hay.symm haz hz.symm)

private lemma common_unique
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x y p q : V} (hxy : x ≠ y)
    (hxp : G.Adj x p) (hyp : G.Adj y p) (hxq : G.Adj x q) (hyq : G.Adj y q) : p = q := by
  by_contra hpq
  exact no4 (cycle4 hxp.ne hxy hxq.ne hyp.ne.symm hpq hyq.ne hxp hyp.symm hyq hxq.symm)

/-- In `H2`, every neighbour of any vertex of degree `≥ 4` has degree exactly 3. -/
theorem high_nbr_deg_three [Fintype V] [DecidableRel G.Adj] (r : V)
    (hmin : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hedge : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hnbr : ∀ x, G.Adj r x → G.degree x = 3)
    {x y : V} (hx : 4 ≤ G.degree x) (hxy : G.Adj x y) :
    G.degree y = 3 := by
  have hy3 : G.degree y ≤ 3 := by
    rcases hedge x y hxy with h | h
    · omega
    · exact h
  have hyr : y ≠ r := by
    intro eq
    subst eq
    have := hnbr x hxy.symm
    omega
  have hyge := hmin y hyr
  omega

/-- Ducoffe–Dumitru degree-3 density bounds for `H2`:
counting edges between `{r} ∪ H` (`H = {deg ≥ 4}`) and `L = {deg = 3}`. -/
theorem deg3_density [Fintype V] [DecidableRel G.Adj] (r : V)
    (h2 : G.degree r = 2)
    (hmin : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hedge : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hnbr : ∀ x, G.Adj r x → G.degree x = 3)
    (htouch : ∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) :
    let H := (univ : Finset V).filter (fun x => 4 ≤ G.degree x)
    let L := (univ : Finset V).filter (fun x => G.degree x = 3)
    (∑ x ∈ H, G.degree x) + 2 ≤ 2 * L.card ∧
    2 * H.card + 1 ≤ L.card ∧
    3 * H.card + 2 ≤ Fintype.card V ∧
    2 * Fintype.card V - 1 ≤ 3 * L.card := by
  classical
  intro H L
  let A : Finset V := insert r H
  have hrH : r ∉ H := by simp [H, h2]
  have hA_to_L : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ L := by
    intro x hx y hxy
    simp only [A, mem_insert, H, mem_filter, mem_univ, true_and] at hx
    simp only [L, mem_filter, mem_univ, true_and]
    rcases hx with rfl | hx4
    · exact hnbr y hxy
    · exact high_nbr_deg_three r hmin hedge hnbr hx4 hxy
  -- Count ordered edges (x, y) ∈ A ×ˢ L with G.Adj x y in two ways.
  have hleft : ∑ x ∈ A, (L.filter (fun y => G.Adj x y)).card = (∑ x ∈ H, G.degree x) + 2 := by
    have hcongr : ∀ x ∈ A, (L.filter (fun y => G.Adj x y)).card = G.degree x := by
      intro x hx
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp only [mem_filter, G.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hA_to_L x hx y h, h⟩⟩
    rw [sum_congr rfl hcongr, sum_insert hrH, h2, add_comm]
  have hswap : ∑ x ∈ A, (L.filter (fun y => G.Adj x y)).card =
      ∑ y ∈ L, (A.filter (fun x => G.Adj x y)).card := by
    simp only [card_filter]
    exact sum_comm
  have hright : ∑ y ∈ L, (A.filter (fun x => G.Adj x y)).card ≤ 2 * L.card := by
    calc ∑ y ∈ L, (A.filter (fun x => G.Adj x y)).card
        ≤ ∑ _y ∈ L, 2 := by
          apply sum_le_sum
          intro y hy
          have hdy : G.degree y = 3 := (mem_filter.mp hy).2
          have hyr : y ≠ r := by intro eq; rw [eq, h2] at hdy; omega
          obtain ⟨z, hyz, hdz⟩ := htouch y hyr
          have hzA : z ∉ A := by
            simp only [A, mem_insert, H, mem_filter, mem_univ, true_and, not_or]
            refine ⟨by intro eq; rw [eq, h2] at hdz; omega, by omega⟩
          have hsub : A.filter (fun x => G.Adj x y) ⊆ (G.neighborFinset y).erase z := by
            intro x hx
            obtain ⟨hxA, hxy⟩ := mem_filter.mp hx
            exact mem_erase.mpr ⟨fun eq => hzA (eq ▸ hxA), (G.mem_neighborFinset _ _).2 hxy.symm⟩
          have hzN : z ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).2 hyz
          have := card_le_card hsub
          rw [card_erase_of_mem hzN, card_neighborFinset_eq_degree, hdy] at this
          omega
      _ = 2 * L.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_bd : (∑ x ∈ H, G.degree x) + 2 ≤ 2 * L.card := by omega
  have h4H : 4 * H.card ≤ ∑ x ∈ H, G.degree x := by
    calc 4 * H.card = ∑ _x ∈ H, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ H, G.degree x := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
  have hHL : 2 * H.card + 1 ≤ L.card := by omega
  -- Partition univ = {r} ⊔ H ⊔ L.
  have hdisj_HL : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro x hxH hxL
    have h1 := (mem_filter.mp hxH).2
    have h2' := (mem_filter.mp hxL).2
    omega
  have hr_HL : r ∉ H ∪ L := by
    simp only [mem_union, H, L, mem_filter, mem_univ, true_and, h2]
    omega
  have huniv : insert r (H ∪ L) = (univ : Finset V) := by
    ext x
    simp only [mem_insert, mem_union, H, L, mem_filter, mem_univ, true_and, iff_true]
    by_cases hxr : x = r
    · left; exact hxr
    · right
      have := hmin x hxr
      omega
  have hVcard : Fintype.card V = 1 + H.card + L.card := by
    have := congrArg Finset.card huniv
    rw [card_univ, card_insert_of_notMem hr_HL, card_union_of_disjoint hdisj_HL] at this
    omega
  refine ⟨hsum_bd, hHL, by omega, by omega⟩

/-- C4-free 2-ball lower bound around any vertex `x` whose neighbours all have degree 3:
- always `1 + 2 * G.degree x ≤ Fintype.card V`;
- if `x` lies in no triangle, `1 + 3 * G.degree x ≤ Fintype.card V`. -/
theorem two_ball_card [Fintype V] [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x : V} (hnbrx : ∀ y, G.Adj x y → G.degree y = 3) :
    1 + 2 * G.degree x ≤ Fintype.card V ∧
    ((∀ y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z) → 1 + 3 * G.degree x ≤ Fintype.card V) := by
  classical
  let N1 := G.neighborFinset x
  have cN1 : N1.card = G.degree x := card_neighborFinset_eq_degree G x
  let B : V → Finset V := fun y => (G.neighborFinset y).filter (fun z => z ≠ x ∧ z ∉ N1)
  have hB_card : ∀ y ∈ N1, (B y).card + ((G.neighborFinset y) ∩ N1).card = 2 := by
    intro y hy
    have hxy : G.Adj x y := (G.mem_neighborFinset _ _).1 hy
    have hdy : G.degree y = 3 := hnbrx y hxy
    have hxNy : x ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).2 hxy.symm
    let M := (G.neighborFinset y).erase x
    have cM : M.card = 2 := by
      rw [card_erase_of_mem hxNy, card_neighborFinset_eq_degree, hdy]
    have hpart : M.filter (fun z => z ∈ N1) = (G.neighborFinset y) ∩ N1 := by
      ext z
      simp only [M, N1, mem_filter, mem_erase, mem_inter, G.mem_neighborFinset]
      constructor
      · rintro ⟨⟨_, hyz⟩, hxz⟩; exact ⟨hyz, hxz⟩
      · rintro ⟨hyz, hxz⟩; exact ⟨⟨hxz.ne.symm, hyz⟩, hxz⟩
    have hpart2 : M.filter (fun z => z ∉ N1) = B y := by
      ext z
      simp only [M, B, mem_filter, mem_erase]
      tauto
    have hsum := card_filter_add_card_filter_not (s := M) (p := fun z => z ∈ N1)
    rw [hpart, hpart2, cM] at hsum
    omega
  have htri_le : ∀ y ∈ N1, ((G.neighborFinset y) ∩ N1).card ≤ 1 := by
    intro y hy
    have hxy : G.Adj x y := (G.mem_neighborFinset _ _).1 hy
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    exact nbr_in_N_unique no4 hxy
      ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
      ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).1)
      ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).2)
      ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).1)
  have hB_disj : (N1 : Set V).PairwiseDisjoint B := by
    intro y1 hy1 y2 hy2 hne
    change Disjoint (B y1) (B y2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hxy1 : G.Adj x y1 := (G.mem_neighborFinset _ _).1 hy1
    have hxy2 : G.Adj x y2 := (G.mem_neighborFinset _ _).1 hy2
    obtain ⟨hy1z, hzx, _⟩ := mem_filter.mp hz1
    obtain ⟨hy2z, _, _⟩ := mem_filter.mp hz2
    exact hne (common_unique no4 hzx.symm hxy1 ((G.mem_neighborFinset _ _).1 hy1z).symm
      hxy2 ((G.mem_neighborFinset _ _).1 hy2z).symm)
  let N2 := N1.biUnion B
  have cN2 : N2.card = ∑ y ∈ N1, (B y).card := card_biUnion hB_disj
  have hxN1 : x ∉ N1 := by simp [N1, G.mem_neighborFinset]
  have hxN2 : x ∉ N2 := by
    simp only [N2, mem_biUnion, B, mem_filter]
    rintro ⟨_, _, _, hzx, _⟩
    exact hzx rfl
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_right]
    intro z hz2
    simp only [N2, mem_biUnion, B, mem_filter] at hz2
    obtain ⟨_, _, _, _, hzN1⟩ := hz2
    exact hzN1
  have htotal : 1 + N1.card + N2.card ≤ Fintype.card V := by
    have hsub : insert x (N1 ∪ N2) ⊆ (univ : Finset V) := subset_univ _
    have hle := card_le_card hsub
    rw [card_univ, card_insert_of_notMem (by simp [hxN1, hxN2]),
      card_union_of_disjoint hdisj12] at hle
    omega
  constructor
  · have hge : N1.card ≤ N2.card := by
      rw [cN2]
      calc N1.card = ∑ _y ∈ N1, 1 := by simp
        _ ≤ ∑ y ∈ N1, (B y).card := by
          apply sum_le_sum
          intro y hy
          have h1 := hB_card y hy
          have h2 := htri_le y hy
          omega
    omega
  · intro hnotri
    have hge2 : 2 * N1.card ≤ N2.card := by
      rw [cN2]
      calc 2 * N1.card = ∑ _y ∈ N1, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ N1, (B y).card := by
          apply sum_le_sum
          intro y hy
          have hxy : G.Adj x y := (G.mem_neighborFinset _ _).1 hy
          have hemp : (G.neighborFinset y) ∩ N1 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            exact hnotri y z hxy ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz).2)
              ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz).1)
          have h1 := hB_card y hy
          rw [hemp, card_empty] at h1
          omega
    omega

/-- In a `C₄`-free graph, any vertex of degree at least 5 is the center of an induced claw. -/
theorem claw_of_deg_ge_five [Fintype V] [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x : V} (hd : 5 ≤ G.degree x) :
    ∃ x a b c : V,
      G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c := by
  classical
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
      exact nbr_in_N_unique no4 hxa
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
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
      exact nbr_in_N_unique no4 hxb
        ((G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2)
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
  exact ⟨x, a, b, c, hxa, hxb, (G.mem_neighborFinset _ _).1 hcN, hba.symm, hcb.symm, hca.symm,
    hnab, hnbc, hnac⟩

/-- In a claw-free `C₄`-free graph, every neighbour of a degree-`≥ 4` vertex lies in a triangle
with it (in fact `deg x = 4` and `N(x)` is a perfect matching of two disjoint triangles). -/
theorem high_nbr_in_triangle_of_claw_free [Fintype V] [DecidableRel G.Adj]
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (hnoclaw : ¬ ∃ x a b c : V,
      G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c)
    {x a : V} (hx : 4 ≤ G.degree x) (hxa : G.Adj x a) :
    G.degree x = 4 ∧ ∃ a', G.Adj x a' ∧ G.Adj a a' := by
  classical
  have hx4 : G.degree x = 4 := by
    by_contra hne
    exact hnoclaw (claw_of_deg_ge_five (x := x) no4 (by omega))
  refine ⟨hx4, ?_⟩
  by_contra hno
  push Not at hno
  have haN : a ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hxa
  let R := (G.neighborFinset x).erase a
  have cR : R.card = 3 := by
    rw [card_erase_of_mem haN, card_neighborFinset_eq_degree, hx4]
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
  · have hnbd : ¬ G.Adj b d := fun e => hcd (nbr_in_N_unique no4 hxb hxc ebc hxd e)
    exact hnoclaw ⟨x, a, b, d, hxa, hxb, hxd, hab, hbd, had, hno b hxb, hnbd, hno d hxd⟩
  · exact hnoclaw ⟨x, a, b, c, hxa, hxb, hxc, hab, hbc, hac, hno b hxb, ebc, hno c hxc⟩

/-- In a claw-free `C₄`-free graph satisfying `H2`, every `x ∈ H` has degree 4, distinct vertices
of `H` have disjoint neighbourhoods, and hence `4 * |H| ≤ |L|` and `5 * |H| + 1 ≤ |V|`. -/
theorem claw_free_structure [Fintype V] [DecidableRel G.Adj] (r : V)
    (h2 : G.degree r = 2)
    (hmin : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hedge : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hnbr : ∀ x, G.Adj r x → G.degree x = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (hnoclaw : ¬ ∃ x a b c : V,
      G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c) :
    let H := (univ : Finset V).filter (fun x => 4 ≤ G.degree x)
    let L := (univ : Finset V).filter (fun x => G.degree x = 3)
    (∀ x ∈ H, G.degree x = 4) ∧
    (∀ x1 ∈ H, ∀ x2 ∈ H, x1 ≠ x2 → Disjoint (G.neighborFinset x1) (G.neighborFinset x2)) ∧
    4 * H.card ≤ L.card ∧
    5 * H.card + 1 ≤ Fintype.card V := by
  classical
  intro H L
  have hdeg4 : ∀ x ∈ H, G.degree x = 4 := by
    intro x hx
    have hx4 : 4 ≤ G.degree x := (mem_filter.mp hx).2
    by_contra hne
    exact hnoclaw (claw_of_deg_ge_five (x := x) no4 (by omega))
  have hdisj : ∀ x1 ∈ H, ∀ x2 ∈ H, x1 ≠ x2 →
      Disjoint (G.neighborFinset x1) (G.neighborFinset x2) := by
    intro x1 hx1 x2 hx2 hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hx14 : 4 ≤ G.degree x1 := (mem_filter.mp hx1).2
    have hx24 : 4 ≤ G.degree x2 := (mem_filter.mp hx2).2
    have ex1y : G.Adj x1 y := (G.mem_neighborFinset _ _).1 hy1
    have ex2y : G.Adj x2 y := (G.mem_neighborFinset _ _).1 hy2
    have hdy : G.degree y = 3 := high_nbr_deg_three r hmin hedge hnbr hx14 ex1y
    obtain ⟨_, y1, ex1y1, eyy1⟩ := high_nbr_in_triangle_of_claw_free no4 hnoclaw hx14 ex1y
    obtain ⟨_, y2, ex2y2, eyy2⟩ := high_nbr_in_triangle_of_claw_free no4 hnoclaw hx24 ex2y
    -- y has degree 3 and neighbours x1, x2, y1 (all distinct: x1 ≠ x2, y1 ≠ x1 by adj, y1 ≠ x2 since H is independent).
    have hnx1x2 : ¬ G.Adj x1 x2 := fun e => by
      rcases hedge x1 x2 e with h | h <;> omega
    have hy1_x2 : y1 ≠ x2 := fun eq => hnx1x2 (eq ▸ ex1y1)
    have hy2_x1 : y2 ≠ x1 := fun eq => hnx1x2 (eq ▸ ex2y2).symm
    have hNy_eq : G.neighborFinset y = {x1, x2, y1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).2 ex1y.symm
        · exact (G.mem_neighborFinset _ _).2 ex2y.symm
        · exact (G.mem_neighborFinset _ _).2 eyy1
      · rw [card_neighborFinset_eq_degree, hdy]
        rw [card_insert_of_notMem (by simp [hne, ex1y1.ne]),
          card_insert_of_notMem (by simp [hy1_x2.symm]), card_singleton]
    have hy2_in : y2 ∈ ({x1, x2, y1} : Finset V) := by
      rw [← hNy_eq]
      exact (G.mem_neighborFinset _ _).2 eyy2
    simp only [mem_insert, mem_singleton] at hy2_in
    rcases hy2_in with rfl | rfl | rfl
    · exact hy2_x1 rfl
    · exact ex2y2.ne.symm rfl
    · -- Now y1 = y2 is adjacent to both x1 and x2, giving C4: x1 - y - x2 - y1 - x1!
      exact no4 (cycle4 ex1y.ne hne ex1y1.ne ex2y.ne.symm eyy1.ne ex2y2.ne
        ex1y ex2y.symm ex2y2 ex1y1.symm)
  have hsubL : H.biUnion (fun x => G.neighborFinset x) ⊆ L := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_biUnion.mp hy
    simp only [L, mem_filter, mem_univ, true_and]
    exact high_nbr_deg_three r hmin hedge hnbr (mem_filter.mp hx).2 ((G.mem_neighborFinset _ _).1 hyx)
  have h4HL : 4 * H.card ≤ L.card := by
    have hcard_bi : (H.biUnion (fun x => G.neighborFinset x)).card =
        ∑ x ∈ H, (G.neighborFinset x).card :=
      card_biUnion (fun x1 hx1 x2 hx2 hne => hdisj x1 hx1 x2 hx2 hne)
    have hsum4 : ∑ x ∈ H, (G.neighborFinset x).card = 4 * H.card := by
      rw [sum_congr rfl (fun x hx => by rw [card_neighborFinset_eq_degree, hdeg4 x hx]),
        sum_const, smul_eq_mul, mul_comm]
    have hle := card_le_card hsubL
    omega
  -- Partition V = {r} ⊔ H ⊔ L gives 5 * H.card + 1 ≤ Fintype.card V.
  have hdisj_HL : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro x hxH hxL
    have h1 := (mem_filter.mp hxH).2
    have h2' := (mem_filter.mp hxL).2
    omega
  have hr_HL : r ∉ H ∪ L := by
    simp only [mem_union, H, L, mem_filter, mem_univ, true_and, h2]
    omega
  have hsubV : insert r (H ∪ L) ⊆ (univ : Finset V) := subset_univ _
  have hVcard := card_le_card hsubV
  rw [card_univ, card_insert_of_notMem hr_HL, card_union_of_disjoint hdisj_HL] at hVcard
  exact ⟨hdeg4, hdisj, h4HL, by omega⟩

end W2HighDeg

namespace W2CritNonCubic

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private theorem cycle4 {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨Walk.IsPath.mk' ?_, by simp⟩
  change [b, c, d, a].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true, or_false]
  exact ⟨⟨hbc, hbd, hab.symm⟩, ⟨hcd, hac.symm⟩, had.symm⟩

private theorem cycle5 {a b c d e : V}
    (hnd : [b, c, d, e, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e) (e5 : G.Adj e a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

private theorem cycle6 {a b c d e f : V}
    (hnd : [b, c, d, e, f, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d)
    (e4 : G.Adj d e) (e5 : G.Adj e f) (e6 : G.Adj f a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 .nil))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

/-- 3-core minimality together with `minDegree ≥ 3` and a vertex implies `G.Connected`. -/
theorem connected_of_three_core_minimal [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hv0 : ∃ v : V, 3 < G.degree v)
    (hcrit : ∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) :
    G.Connected := by
  obtain ⟨v0, _⟩ := hv0
  have : Nonempty V := ⟨v0⟩
  let S : Set V := {x | G.Reachable v0 x}
  have hS_ne : S.Nonempty := ⟨v0, Reachable.refl v0⟩
  have hS_univ : S = Set.univ := by
    by_contra hne
    obtain ⟨v, hvS, hlt⟩ := hcrit S hS_ne hne
    have hsub : G.neighborSet v ⊆ S := fun w hw => hvS.trans hw.reachable
    have hinter : G.neighborSet v ∩ S = G.neighborSet v := Set.inter_eq_left.mpr hsub
    rw [hinter] at hlt
    have hnc : (G.neighborSet v).ncard = G.degree v := by
      rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
    have hdeg3 : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
    omega
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hx : x ∈ S := hS_univ ▸ Set.mem_univ x
  have hy : y ∈ S := hS_univ ▸ Set.mem_univ y
  exact hx.symm.trans hy

/-- Density bounds for non-cubic graphs of minimum degree `≥ 3` whose high-degree
vertices form an independent set (`H = {deg ≥ 4}`, `L = {deg = 3}`):
`∑_{x ∈ H} deg(x) ≤ 3 |L|`, `4 |H| ≤ 3 |L|`, `7 |H| ≤ 3 |V|`, and `4 |V| ≤ 7 |L|`. -/
theorem deg3_density_min3 [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hedge : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) :
    let H := (univ : Finset V).filter (fun x => 4 ≤ G.degree x)
    let L := (univ : Finset V).filter (fun x => G.degree x = 3)
    (∑ x ∈ H, G.degree x) ≤ 3 * L.card ∧
    4 * H.card ≤ 3 * L.card ∧
    7 * H.card ≤ 3 * Fintype.card V ∧
    4 * Fintype.card V ≤ 7 * L.card := by
  classical
  intro H L
  have hHL_disj : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro v hvH hvL
    have h1 := (mem_filter.mp hvH).2
    have h2 := (mem_filter.mp hvL).2
    omega
  have hHL_univ : H ∪ L = univ := by
    ext v
    simp only [H, L, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := hmin v; omega
  have hHL_sum : H.card + L.card = Fintype.card V := by
    rw [← card_union_of_disjoint hHL_disj, hHL_univ, card_univ]
  have hdeg_eq : ∑ x ∈ H, G.degree x = ∑ x ∈ H, (L.filter (G.Adj x)).card := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx4 : 4 ≤ G.degree x := (mem_filter.mp hx).2
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [L, mem_neighborFinset, mem_filter, mem_univ, true_and]
    constructor
    · intro hxy
      rcases hedge hxy with h | h
      · omega
      · exact ⟨h, hxy⟩
    · exact fun h => h.2
  have hdouble : ∑ x ∈ H, (L.filter (G.Adj x)).card = ∑ y ∈ L, (H.filter (G.Adj y)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : G.Adj x y
    · simp [h, h.symm]
    · have h' : ¬ G.Adj y x := fun e => h e.symm
      simp [h, h']
  have hL_ub : ∑ y ∈ L, (H.filter (G.Adj y)).card ≤ 3 * L.card := by
    calc ∑ y ∈ L, (H.filter (G.Adj y)).card
        ≤ ∑ y ∈ L, (G.neighborFinset y).card := by
          apply Finset.sum_le_sum
          intro y _
          apply Finset.card_le_card
          intro x hx
          exact (mem_neighborFinset G y x).2 (mem_filter.mp hx).2
      _ = ∑ _y ∈ L, 3 := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [card_neighborFinset_eq_degree, (mem_filter.mp hy).2]
      _ = 3 * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_le : ∑ x ∈ H, G.degree x ≤ 3 * L.card := by
    rw [hdeg_eq, hdouble]; exact hL_ub
  have h4H : 4 * H.card ≤ ∑ x ∈ H, G.degree x := by
    calc 4 * H.card = ∑ _x ∈ H, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ H, G.degree x := Finset.sum_le_sum fun x hx => (mem_filter.mp hx).2
  exact ⟨hsum_le, by omega, by omega, by omega⟩

/-- Sharp bipartite bounds for `minDegree ≥ 3`, `C₄`-free graphs with a high-degree
vertex `x` (`4 ≤ deg x`) whose neighbors are all cubic:
- `2 d + 1 ≤ |V_{s x}|` (`≥ 9`)
- off-diagonal pair counting `4 d ≤ (|V_{≠ s x}| - d) * (|V_{≠ s x}| - d - 1)`,
  forcing `d + 5 ≤ |V_{≠ s x}|` (`≥ 9`) and `3 d + 6 ≤ |V|` (`≥ 18`)
- exact girth-10 Moore bounds when `C₆`- and `C₈`-free:
  `10 d + 1 ≤ |V_{s x}|` (`≥ 41`), `5 d + 16 ≤ |V_{≠ s x}|` (`≥ 36`),
  `15 d + 17 ≤ |V|` (`≥ 77`)
- bipartite degree balance `∑_{s v = 0} deg(v) = ∑_{s v = 1} deg(v)`. -/
theorem bipartite_min3_high_deg_bounds [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8)
    {x : V} (hx4 : 4 ≤ G.degree x) (hnbrx : ∀ y, G.Adj x y → G.degree y = 3) :
    2 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
    G.degree x + 5 ≤ (univ.filter fun z => s z ≠ s x).card ∧
    3 * G.degree x + 6 ≤ Fintype.card V ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      10 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
      5 * G.degree x + 16 ≤ (univ.filter fun z => s z ≠ s x).card ∧
      15 * G.degree x + 17 ≤ Fintype.card V) ∧
    (∑ v ∈ univ.filter (fun z => s z = 0), G.degree v =
     ∑ v ∈ univ.filter (fun z => s z = 1), G.degree v) := by
  classical
  have eraseCard : ∀ {u v : V}, G.Adj u v → ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
    intro u v huv
    rw [card_erase_of_mem ((mem_neighborFinset G u v).2 huv), card_neighborFinset_eq_degree]
  have same_of_adj2 : ∀ {a b c : V}, G.Adj a b → G.Adj b c → s a = s c := by
    intro a b c h1 h2
    have h1' := hc h1; have h2' := hc h2
    have := (s a).isLt; have := (s b).isLt; have := (s c).isLt
    exact Fin.ext (by omega)
  let N1 := G.neighborFinset x
  have hN1_card : N1.card = G.degree x := card_neighborFinset_eq_degree G x
  let P2 := N1.sigma fun u => (G.neighborFinset u).erase x
  let f2 : (Σ _u : V, V) → V := fun p => p.2
  have hinj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨u1, z1⟩ h1 ⟨u2, z2⟩ h2 heq
    change z1 = z2 at heq; subst heq
    simp only [P2, N1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    by_contra hne
    have hu12 : u1 ≠ u2 := fun eq => hne (by subst eq; rfl)
    exact no4 (cycle4 (G.ne_of_adj h1.1) h1.2.1.symm (G.ne_of_adj h2.1)
      (G.ne_of_adj h1.2.2) hu12 (G.ne_of_adj h2.2.2).symm h1.1 h1.2.2 h2.2.2.symm h2.1.symm)
  let N2 : Finset V := P2.image f2
  have hP2_card : P2.card = 2 * G.degree x := by
    rw [card_sigma]
    have hterm : ∀ u ∈ N1, ((G.neighborFinset u).erase x).card = 2 := by
      intro u hu
      have hxu : G.Adj x u := (mem_neighborFinset G x u).1 hu
      rw [eraseCard hxu.symm, hnbrx u hxu]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hN1_card, mul_comm]
  have hN2_card : N2.card = 2 * G.degree x := by
    rw [card_image_of_injOn hinj2, hP2_card]
  have hx_not_N2 : x ∉ N2 := by
    intro h
    obtain ⟨⟨u, z⟩, hmem, heq⟩ := mem_image.mp h
    change z = x at heq
    simp only [P2, mem_sigma, mem_erase] at hmem
    exact hmem.2.1 heq
  have hN2_sub_S0 : insert x N2 ⊆ univ.filter (fun z => s z = s x) := by
    intro z hz
    rw [mem_filter]
    refine ⟨mem_univ z, ?_⟩
    rcases mem_insert.mp hz with rfl | hz2
    · rfl
    · obtain ⟨⟨u, z'⟩, hmem, rfl⟩ := mem_image.mp hz2
      simp only [P2, N1, mem_sigma, mem_neighborFinset, mem_erase] at hmem
      exact (same_of_adj2 hmem.1 hmem.2.2).symm
  have hS0 : 2 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card := by
    have h1 := card_le_card hN2_sub_S0
    rw [card_insert_of_notMem hx_not_N2, hN2_card] at h1
    omega
  -- Off-diagonal pair counting in W3 := V_{!= s x} \ N1
  let S1 := univ.filter fun z => s z ≠ s x
  have hN1_sub_S1 : N1 ⊆ S1 := by
    intro y hy
    rw [mem_filter]
    exact ⟨mem_univ y, (hc ((mem_neighborFinset G x y).1 hy)).symm⟩
  let W3 : Finset V := S1 \ N1
  have hS1_eq : S1.card = G.degree x + W3.card := by
    have h1 : W3.card + N1.card = S1.card := card_sdiff_add_card_eq_card hN1_sub_S1
    rw [hN1_card] at h1
    omega
  let Q : V → Finset (V × V) := fun z => (W3.filter (G.Adj z)).offDiag
  have hQ_card : ∀ z ∈ N2, 2 ≤ (Q z).card := by
    intro z hz
    obtain ⟨⟨u, z'⟩, hmem, rfl⟩ := mem_image.mp hz
    change 2 ≤ (Q z').card
    simp only [P2, N1, mem_sigma, mem_neighborFinset, mem_erase] at hmem
    obtain ⟨hxu, hzx, huz⟩ := hmem
    have hsub : (G.neighborFinset z').erase u ⊆ W3.filter (G.Adj z') := by
      intro w hw
      obtain ⟨hwu, hzw⟩ := mem_erase.mp hw
      have hzw' : G.Adj z' w := (mem_neighborFinset G z' w).1 hzw
      rw [mem_filter]
      refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ w, ?_⟩, ?_⟩, hzw'⟩
      · have hsz : s z' = s x := (same_of_adj2 hxu huz).symm
        rw [← hsz]; exact (hc hzw').symm
      · intro hwN1
        have hxw : G.Adj x w := (mem_neighborFinset G x w).1 hwN1
        exact no4 (cycle4 (G.ne_of_adj hxu) hzx.symm (G.ne_of_adj hxw)
          (G.ne_of_adj huz) hwu.symm (G.ne_of_adj hzw') hxu huz hzw' hxw.symm)
    have hge2 : 2 ≤ (W3.filter (G.Adj z')).card := by
      have h1 := card_le_card hsub
      rw [eraseCard huz.symm] at h1
      have := hmin z'; omega
    have hoff : (Q z').card = (W3.filter (G.Adj z')).card * ((W3.filter (G.Adj z')).card - 1) := by
      dsimp only [Q]
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    have hm : 2 * 1 ≤ (W3.filter (G.Adj z')).card * ((W3.filter (G.Adj z')).card - 1) :=
      Nat.mul_le_mul hge2 (by omega)
    omega
  have hQ_disj : Set.PairwiseDisjoint (N2 : Set V) Q := by
    intro z1 _ z2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨w1, w2⟩ h1 h2
    rw [mem_offDiag] at h1 h2
    have hw12 : w1 ≠ w2 := h1.2.2
    have hz1w1 : G.Adj z1 w1 := (mem_filter.mp h1.1).2
    have hz1w2 : G.Adj z1 w2 := (mem_filter.mp h1.2.1).2
    have hz2w1 : G.Adj z2 w1 := (mem_filter.mp h2.1).2
    have hz2w2 : G.Adj z2 w2 := (mem_filter.mp h2.2.1).2
    exact no4 (cycle4 (G.ne_of_adj hz1w1) hne (G.ne_of_adj hz1w2)
      (G.ne_of_adj hz2w1).symm hw12 (G.ne_of_adj hz2w2) hz1w1 hz2w1.symm hz2w2 hz1w2.symm)
  have hQ_sub : N2.biUnion Q ⊆ W3.offDiag := by
    intro p hp
    obtain ⟨z, _, hpQ⟩ := mem_biUnion.mp hp
    rw [mem_offDiag] at hpQ ⊢
    exact ⟨(mem_filter.mp hpQ.1).1, (mem_filter.mp hpQ.2.1).1, hpQ.2.2⟩
  have hpair_ineq : 4 * G.degree x ≤ W3.card * (W3.card - 1) := by
    have h1 : 2 * N2.card ≤ ∑ z ∈ N2, (Q z).card := by
      calc 2 * N2.card = ∑ _z ∈ N2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ N2, (Q z).card := Finset.sum_le_sum hQ_card
    have h2 : ∑ z ∈ N2, (Q z).card = (N2.biUnion Q).card := (card_biUnion hQ_disj).symm
    have h3 : (N2.biUnion Q).card ≤ W3.offDiag.card := card_le_card hQ_sub
    have h4 : W3.offDiag.card = W3.card * (W3.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    rw [hN2_card] at h1
    omega
  have hW3_ge5 : 5 ≤ W3.card := by
    by_contra hlt
    push Not at hlt
    have hle : W3.card * (W3.card - 1) ≤ 4 * 3 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hS1 : G.degree x + 5 ≤ S1.card := by omega
  have hsum_card : (univ.filter fun z => s z = s x).card + S1.card = Fintype.card V := by
    simpa [S1, card_univ] using card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun z => s z = s x)
  have htot : 3 * G.degree x + 6 ≤ Fintype.card V := by omega
  -- Girth-10 Moore bounds via W2GirthTen.moore_layers
  have hg10 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      10 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
      5 * G.degree x + 16 ≤ S1.card ∧
      15 * G.degree x + 17 ≤ Fintype.card V := by
    intro no6
    have hml_x := W2GirthTen.moore_layers (G := G) hc no4 no6 no8 x
    have hL2x : ((G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x).card =
        2 * G.degree x := hP2_card
    have hL4_of_L2 : ∀ r0 : V,
        4 * ((G.neighborFinset r0).sigma fun u => (G.neighborFinset u).erase r0).card ≤
        ((((G.neighborFinset r0).sigma fun u => (G.neighborFinset u).erase r0).sigma fun p =>
          (G.neighborFinset p.2).erase p.1).sigma fun q =>
          (G.neighborFinset q.2).erase q.1.2).card := by
      intro r0
      set A2 := (G.neighborFinset r0).sigma fun u => (G.neighborFinset u).erase r0
      set A3 := A2.sigma fun p => (G.neighborFinset p.2).erase p.1
      have h3_ge : 2 * A2.card ≤ A3.card := by
        have h3_eq : A3.card = ∑ p ∈ A2, ((G.neighborFinset p.2).erase p.1).card := card_sigma _ _
        rw [h3_eq]
        calc 2 * A2.card = ∑ _p ∈ A2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ A2, ((G.neighborFinset p.2).erase p.1).card := Finset.sum_le_sum fun p hp => by
            have hp_adj : G.Adj p.1 p.2 := (mem_neighborFinset G p.1 p.2).1 (mem_erase.mp (mem_sigma.mp hp).2).2
            rw [eraseCard hp_adj.symm]; have := hmin p.2; omega
      have h4_ge : 2 * A3.card ≤ (A3.sigma fun q => (G.neighborFinset q.2).erase q.1.2).card := by
        have h4_eq : (A3.sigma fun q => (G.neighborFinset q.2).erase q.1.2).card =
            ∑ q ∈ A3, ((G.neighborFinset q.2).erase q.1.2).card := card_sigma _ _
        rw [h4_eq]
        calc 2 * A3.card = ∑ _q ∈ A3, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ q ∈ A3, ((G.neighborFinset q.2).erase q.1.2).card := Finset.sum_le_sum fun q hq => by
            have hq_adj : G.Adj q.1.2 q.2 := (mem_neighborFinset G q.1.2 q.2).1 (mem_erase.mp (mem_sigma.mp hq).2).2
            rw [eraseCard hq_adj.symm]; have := hmin q.2; omega
      omega
    have hL4x := hL4_of_L2 x
    have hS0_10 : 10 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card := by omega
    -- Now from a neighbor y of x (deg y = 3, x ∈ N(y) has deg d, other 2 neighbors have deg ≥ 3)
    obtain ⟨y, hyN⟩ := Finset.card_pos.mp (by rw [hN1_card]; omega : 0 < N1.card)
    have hxy : G.Adj x y := (mem_neighborFinset G x y).1 hyN
    have hsy : s y ≠ s x := (hc hxy).symm
    have hSy_eq : (univ.filter fun z => s z = s y) = S1 := by
      ext z; simp only [S1, mem_filter, mem_univ, true_and]
      have := (s z).isLt; have := (s x).isLt; have := (s y).isLt
      constructor <;> intro h <;> [exact fun eq => hsy (h.symm.trans eq); exact Fin.ext (by omega)]
    have hml_y := W2GirthTen.moore_layers (G := G) hc no4 no6 no8 y
    rw [hSy_eq] at hml_y
    have hxNy : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).2 hxy.symm
    have hNy_er : ((G.neighborFinset y).erase x).card = 2 := by
      rw [card_erase_of_mem hxNy, card_neighborFinset_eq_degree, hnbrx y hxy]
    have hL2y : G.degree x + 3 ≤
        ((G.neighborFinset y).sigma fun u => (G.neighborFinset u).erase y).card := by
      rw [card_sigma, ← add_sum_erase (G.neighborFinset y) _ hxNy, eraseCard hxy]
      have hrest : 4 ≤ ∑ u ∈ (G.neighborFinset y).erase x, ((G.neighborFinset u).erase y).card := by
        calc 4 = ((G.neighborFinset y).erase x).card * 2 := by rw [hNy_er]
          _ = ∑ _u ∈ (G.neighborFinset y).erase x, 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun u hu => by
            have hyu : G.Adj y u := (mem_neighborFinset G y u).1 (mem_erase.mp hu).2
            rw [eraseCard hyu.symm]; have := hmin u; omega
      omega
    have hL4y := hL4_of_L2 y
    have hS1_10 : 5 * G.degree x + 16 ≤ S1.card := by omega
    exact ⟨hS0_10, hS1_10, by omega⟩
  -- Bipartite degree balance
  have hbal : ∑ v ∈ univ.filter (fun z => s z = 0), G.degree v =
      ∑ v ∈ univ.filter (fun z => s z = 1), G.degree v := by
    let A := univ.filter fun z => s z = 0
    let B := univ.filter fun z => s z = 1
    have hA : ∑ v ∈ A, G.degree v = ∑ v ∈ A, (B.filter (G.Adj v)).card := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [B, mem_neighborFinset, mem_filter, mem_univ, true_and]
      have hsv : s v = 0 := (mem_filter.mp hv).2
      constructor
      · intro hvw
        have hne := hc hvw
        have := (s w).isLt
        exact ⟨Fin.ext (by omega), hvw⟩
      · exact fun h => h.2
    have hB : ∑ w ∈ B, G.degree w = ∑ w ∈ B, (A.filter (G.Adj w)).card := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [← card_neighborFinset_eq_degree]
      congr 1; ext v
      simp only [A, mem_neighborFinset, mem_filter, mem_univ, true_and]
      have hsw : s w = 1 := (mem_filter.mp hw).2
      constructor
      · intro hwv
        have hne := hc hwv
        have := (s v).isLt
        exact ⟨Fin.ext (by omega), hwv⟩
      · exact fun h => h.2
    rw [hA, hB]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj v w
    · simp [h, h.symm]
    · have h' : ¬ G.Adj w v := fun e => h e.symm
      simp [h, h']
  exact ⟨hS0, hS1, htot, hg10, hbal⟩

/-- Triangle-free bounds for `minDegree ≥ 3`, `C₄`-free graphs with a high-degree
vertex `x` whose neighbors are all cubic:
`3 d + 1 ≤ |V|` (`≥ 13`), and exact girth-7 Moore bound `7 d + 1 ≤ |V|` (`≥ 29`)
when 5- and 6-cycles are absent. -/
theorem tri_free_min3_high_deg_bounds [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (htf : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x : V} (hnbrx : ∀ y, G.Adj x y → G.degree y = 3) :
    3 * G.degree x + 1 ≤ Fintype.card V ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 5 ∨ w.length = 6)) →
      7 * G.degree x + 1 ≤ Fintype.card V) := by
  classical
  have h13 : 3 * G.degree x + 1 ≤ Fintype.card V := by
    have h2b := (W2HighDeg.two_ball_card no4 hnbrx).2 (fun y z hxy hxz hyz => htf ⟨x, y, z, hxy, hyz, hxz.symm⟩)
    omega
  refine ⟨h13, fun no56 => ?_⟩
  have no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5 :=
    fun ⟨v, w, hw, hl⟩ => no56 ⟨v, w, hw, Or.inl hl⟩
  have no6 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6 :=
    fun ⟨v, w, hw, hl⟩ => no56 ⟨v, w, hw, Or.inr hl⟩
  have eraseCard : ∀ {u v : V}, G.Adj u v → ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
    intro u v huv
    rw [card_erase_of_mem ((mem_neighborFinset G u v).2 huv), card_neighborFinset_eq_degree]
  let L0 : Finset V := {x}
  let L1 : Finset V := G.neighborFinset x
  let P2 := L1.sigma fun u => (G.neighborFinset u).erase x
  let f2 : (Σ _u : V, V) → V := fun p => p.2
  have hinj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨u1, z1⟩ h1 ⟨u2, z2⟩ h2 heq
    change z1 = z2 at heq; subst heq
    simp only [P2, L1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    by_contra hne
    have hu12 : u1 ≠ u2 := fun eq => hne (by subst eq; rfl)
    exact no4 (cycle4 (G.ne_of_adj h1.1) h1.2.1.symm (G.ne_of_adj h2.1)
      (G.ne_of_adj h1.2.2) hu12 (G.ne_of_adj h2.2.2).symm h1.1 h1.2.2 h2.2.2.symm h2.1.symm)
  let L2 : Finset V := P2.image f2
  have hL2_card : L2.card = 2 * G.degree x := by
    rw [card_image_of_injOn hinj2, card_sigma]
    have hterm : ∀ u ∈ L1, ((G.neighborFinset u).erase x).card = 2 := by
      intro u hu
      have hxu : G.Adj x u := (mem_neighborFinset G x u).1 hu
      rw [eraseCard hxu.symm, hnbrx u hxu]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, mul_comm]
  let P3 := L1.sigma fun u => ((G.neighborFinset u).erase x).sigma fun v => (G.neighborFinset v).erase u
  let f3 : (Σ _u : V, Σ _v : V, V) → V := fun p => p.2.2
  have hinj3 : Set.InjOn f3 (P3 : Set _) := by
    rintro ⟨u1, v1, w1⟩ h1 ⟨u2, v2, w2⟩ h2 heq
    change w1 = w2 at heq; subst heq
    simp only [P3, L1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    obtain ⟨hxu1, ⟨hv1x, hu1v1⟩, ⟨hw1u1, hv1w1⟩⟩ := h1
    obtain ⟨hxu2, ⟨hv2x, hu2v2⟩, ⟨hw2u2, hv2w1⟩⟩ := h2
    have hne_u : u1 = u2 := by
      by_contra hu12
      by_cases hv12 : v1 = v2
      · subst hv12
        exact no4 (cycle4 (G.ne_of_adj hxu1) hv1x.symm (G.ne_of_adj hxu2)
          (G.ne_of_adj hu1v1) hu12 (G.ne_of_adj hu2v2).symm hxu1 hu1v1 hu2v2.symm hxu2.symm)
      · have hw1x : w1 ≠ x := fun eq => by subst eq; exact htf ⟨w1, u1, v1, hxu1, hu1v1, hv1w1⟩
        have hw1u2 : w1 ≠ u2 := hw2u2
        have hv1u2 : v1 ≠ u2 := fun eq => by subst eq; exact htf ⟨x, u1, v1, hxu1, hu1v1, hxu2.symm⟩
        have hv2u1 : v2 ≠ u1 := fun eq => by subst eq; exact htf ⟨x, u2, v2, hxu2, hu2v2, hxu1.symm⟩
        have hnd : [u1, v1, w1, v2, u2, x].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          exact ⟨⟨G.ne_of_adj hu1v1, hw1u1.symm, hv2u1.symm, hu12, (G.ne_of_adj hxu1).symm⟩,
            ⟨G.ne_of_adj hv1w1, hv12, hv1u2, hv1x⟩,
            ⟨G.ne_of_adj hv2w1 |>.symm, hw1u2, hw1x⟩,
            ⟨(G.ne_of_adj hu2v2).symm, hv2x⟩, (G.ne_of_adj hxu2).symm⟩
        exact no6 (cycle6 hnd hxu1 hu1v1 hv1w1 hv2w1.symm hu2v2.symm hxu2.symm)
    subst hne_u
    by_contra hne
    have hv12 : v1 ≠ v2 := fun eq => hne (by subst eq; rfl)
    exact no4 (cycle4 (G.ne_of_adj hu1v1) hw1u1.symm (G.ne_of_adj hu2v2)
      (G.ne_of_adj hv1w1) hv12 (G.ne_of_adj hv2w1).symm hu1v1 hv1w1 hv2w1.symm hu2v2.symm)
  let L3 : Finset V := P3.image f3
  have hL3_ge : 4 * G.degree x ≤ L3.card := by
    rw [card_image_of_injOn hinj3, card_sigma]
    have h1 : ∀ u ∈ L1,
        4 ≤ (((G.neighborFinset u).erase x).sigma fun v => (G.neighborFinset v).erase u).card := by
      intro u hu
      have hxu : G.Adj x u := (mem_neighborFinset G x u).1 hu
      rw [card_sigma]
      have hu_card : ((G.neighborFinset u).erase x).card = 2 := by
        rw [eraseCard hxu.symm, hnbrx u hxu]
      calc 4 = ((G.neighborFinset u).erase x).card * 2 := by rw [hu_card]
        _ = ∑ _v ∈ (G.neighborFinset u).erase x, 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun v hv => by
          have huv : G.Adj u v := (mem_neighborFinset G u v).1 (mem_erase.mp hv).2
          rw [eraseCard huv.symm]; have := hmin v; omega
    calc 4 * G.degree x = L1.card * 4 := by rw [card_neighborFinset_eq_degree, mul_comm]
      _ = ∑ _u ∈ L1, 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum h1
  have h01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_singleton_left, mem_neighborFinset]; exact G.loopless.irrefl x
  have h02 : Disjoint L0 L2 := by
    rw [Finset.disjoint_singleton_left]; intro h
    obtain ⟨⟨u, z⟩, hm, rfl⟩ := mem_image.mp h
    simp only [P2, mem_sigma, mem_erase] at hm; exact hm.2.1 rfl
  have h03 : Disjoint L0 L3 := by
    rw [Finset.disjoint_singleton_left]; intro h
    obtain ⟨⟨u, v, w⟩, hm, rfl⟩ := mem_image.mp h
    simp only [P3, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    obtain ⟨hxu, ⟨_, huv⟩, ⟨_, hvw⟩⟩ := hm
    exact htf ⟨w, u, v, hxu, huv, hvw⟩
  have h12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨⟨u, z⟩, hm, rfl⟩ := mem_image.mp hy2
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    exact htf ⟨x, u, z, hm.1, hm.2.2, ((mem_neighborFinset G x z).1 hy1).symm⟩
  have h13 : Disjoint L1 L3 := by
    rw [Finset.disjoint_left]; intro y hy1 hy3
    obtain ⟨⟨u, v, w⟩, hm, rfl⟩ := mem_image.mp hy3
    simp only [P3, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    obtain ⟨hxu, ⟨hvx, huv⟩, ⟨hwu, hvw⟩⟩ := hm
    have hxw : G.Adj x w := (mem_neighborFinset G x w).1 hy1
    exact no4 (cycle4 (G.ne_of_adj hxu) hvx.symm (G.ne_of_adj hxw)
      (G.ne_of_adj huv) hwu.symm (G.ne_of_adj hvw) hxu huv hvw hxw.symm)
  have h23 : Disjoint L2 L3 := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    obtain ⟨⟨u1, z1⟩, hm1, rfl⟩ := mem_image.mp hz2
    obtain ⟨⟨u2, v2, z2⟩, hm2, heq⟩ := mem_image.mp hz3
    change z2 = z1 at heq; subst heq
    simp only [P2, P3, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm1 hm2
    obtain ⟨hxu1, hz1x, hu1z1⟩ := hm1
    obtain ⟨hxu2, ⟨hv2x, hu2v2⟩, ⟨hz1u2, hv2z1⟩⟩ := hm2
    by_cases hu12 : u1 = u2
    · subst hu12; exact htf ⟨u1, z2, v2, hu1z1, hv2z1.symm, hu2v2.symm⟩
    · have hv2u1 : v2 ≠ u1 := fun eq => by subst eq; exact htf ⟨x, u2, v2, hxu2, hu2v2, hxu1.symm⟩
      have hnd : [u1, z2, v2, u2, x].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨G.ne_of_adj hu1z1, hv2u1.symm, hu12, (G.ne_of_adj hxu1).symm⟩,
          ⟨(G.ne_of_adj hv2z1).symm, hz1u2, hz1x⟩,
          ⟨(G.ne_of_adj hu2v2).symm, hv2x⟩, (G.ne_of_adj hxu2).symm⟩
      exact no5 (cycle5 hnd hxu1 hu1z1 hv2z1.symm hu2v2.symm hxu2.symm)
  have hU_card : (L0 ∪ L1 ∪ L2 ∪ L3).card = 1 + G.degree x + L2.card + L3.card := by
    have h1 : (L0 ∪ L1).card = 1 + G.degree x := by
      rw [card_union_of_disjoint h01, card_singleton, card_neighborFinset_eq_degree]
    have h2 : (L0 ∪ L1 ∪ L2).card = 1 + G.degree x + L2.card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩), h1]
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩), h2]
  have := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
  omega

/-- Unconditional order lower bound `10 ≤ Fintype.card V` for any `C₄`-free graph
with `minDegree ≥ 3`, independent high-degree vertices, and at least one
high-degree vertex `x` (`4 ≤ deg x`): eliminates `|V| = 9` cleanly by analyzing
the 4-vertex complement of the closed neighborhood of a degree-4 vertex. -/
theorem ten_of_high_deg [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hedge : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    {x : V} (hx4 : 4 ≤ G.degree x) :
    10 ≤ Fintype.card V := by
  classical
  have hnbrx : ∀ y, G.Adj x y → G.degree y = 3 := by
    intro y hxy
    rcases hedge hxy with h | h
    · omega
    · exact h
  have h2b := (W2HighDeg.two_ball_card no4 hnbrx).1
  by_cases hx5 : 5 ≤ G.degree x
  · omega
  have hx_eq4 : G.degree x = 4 := by omega
  by_contra hlt10
  have hcard9 : Fintype.card V = 9 := by omega
  let N1 := G.neighborFinset x
  have hN1_card : N1.card = 4 := by rw [card_neighborFinset_eq_degree, hx_eq4]
  have hx_not_N1 : x ∉ N1 := by rw [mem_neighborFinset]; exact G.loopless.irrefl x
  let C := insert x N1
  have hC_card : C.card = 5 := by rw [card_insert_of_notMem hx_not_N1, hN1_card]
  let R : Finset V := univ \ C
  have hR_card : R.card = 4 := by
    have h1 : R.card + C.card = (univ : Finset V).card := card_sdiff_add_card_eq_card (subset_univ C)
    rw [card_univ, hC_card, hcard9] at h1
    omega
  -- Every y ∈ N1 has at least 1 neighbor in R, and these neighbor sets in R are pairwise disjoint.
  let B : V → Finset V := fun y => R.filter (G.Adj y)
  have hB_ge1 : ∀ y ∈ N1, 1 ≤ (B y).card := by
    intro y hy
    have hxy : G.Adj x y := (mem_neighborFinset G x y).1 hy
    have hdy3 : G.degree y = 3 := hnbrx y hxy
    have hN1_le1 : (N1.filter (G.Adj y)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z1 hz1 z2 hz2
      by_contra h12
      have hxz1 := (mem_neighborFinset G x z1).1 (mem_filter.mp hz1).1
      have hxz2 := (mem_neighborFinset G x z2).1 (mem_filter.mp hz2).1
      have hyz1 := (mem_filter.mp hz1).2
      have hyz2 := (mem_filter.mp hz2).2
      exact no4 (cycle4 (G.ne_of_adj hxz1) (G.ne_of_adj hxy) (G.ne_of_adj hxz2)
        (G.ne_of_adj hyz1).symm h12 (G.ne_of_adj hyz2) hxz1 hyz1.symm hyz2 hxz2.symm)
    have hsplit : (G.neighborFinset y).erase x ⊆ (N1.filter (G.Adj y)) ∪ (B y) := by
      intro z hz
      obtain ⟨hzx, hyz⟩ := mem_erase.mp hz
      have hyz' : G.Adj y z := (mem_neighborFinset G y z).1 hyz
      by_cases hzN1 : z ∈ N1
      · exact mem_union_left _ (mem_filter.mpr ⟨hzN1, hyz'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z,
          by simp [C, hzx, hzN1]⟩, hyz'⟩)
    have h2 : ((G.neighborFinset y).erase x).card = 2 := by
      rw [card_erase_of_mem ((mem_neighborFinset G y x).2 hxy.symm), card_neighborFinset_eq_degree, hdy3]
    have hle := (card_le_card hsplit).trans (card_union_le _ _)
    omega
  have hB_disj : Set.PairwiseDisjoint (N1 : Set V) B := by
    intro y1 hy1 y2 hy2 h12
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu1 hu2
    have hxy1 := (mem_neighborFinset G x y1).1 hy1
    have hxy2 := (mem_neighborFinset G x y2).1 hy2
    have hy1u := (mem_filter.mp hu1).2
    have hy2u := (mem_filter.mp hu2).2
    have hux : u ≠ x := fun eq => by
      have huR := (mem_filter.mp hu1).1
      simp [R, C, eq] at huR
    exact no4 (cycle4 (G.ne_of_adj hxy1) hux.symm (G.ne_of_adj hxy2)
      (G.ne_of_adj hy1u) h12 (G.ne_of_adj hy2u).symm hxy1 hy1u hy2u.symm hxy2.symm)
  have hB_sub : N1.biUnion B ⊆ R := by
    intro u hu
    obtain ⟨y, _, huy⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp huy).1
  have hB_eq_R : N1.biUnion B = R := by
    apply Finset.eq_of_subset_of_card_le hB_sub
    rw [card_biUnion hB_disj, hR_card]
    calc 4 = N1.card * 1 := by rw [hN1_card]
      _ = ∑ _y ∈ N1, 1 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ N1, (B y).card := Finset.sum_le_sum hB_ge1
  -- Every u ∈ R has a unique neighbor in N1 and is non-adjacent to x, so |N(u) ∩ R| = deg(u) - 1.
  have hR_deg : ∀ u ∈ R, (R.filter (G.Adj u)).card = G.degree u - 1 := by
    intro u huR
    have huU : u ∈ N1.biUnion B := by rw [hB_eq_R]; exact huR
    obtain ⟨y0, hy0N1, huy0⟩ := mem_biUnion.mp huU
    have hy0u : G.Adj y0 u := (mem_filter.mp huy0).2
    have hu_not_C : u ∉ C := (mem_sdiff.mp huR).2
    have hux_nadj : ¬ G.Adj u x := fun h => hu_not_C (mem_insert_of_mem ((mem_neighborFinset G x u).2 h.symm))
    have huniq : ∀ y ∈ N1, G.Adj u y → y = y0 := by
      intro y hyN1 huy
      by_contra hne
      exact Finset.disjoint_left.mp (hB_disj hyN1 hy0N1 hne)
        (mem_filter.mpr ⟨huR, huy.symm⟩) huy0
    have heq_set : (G.neighborFinset u).erase y0 = R.filter (G.Adj u) := by
      ext z
      simp only [mem_erase, mem_neighborFinset, mem_filter]
      constructor
      · rintro ⟨hzy0, huz⟩
        refine ⟨mem_sdiff.mpr ⟨mem_univ z, ?_⟩, huz⟩
        intro hzC
        rcases mem_insert.mp hzC with rfl | hzN1
        · exact hux_nadj huz
        · exact hzy0 (huniq z hzN1 huz)
      · rintro ⟨hzR, huz⟩
        refine ⟨fun eq => ?_, huz⟩
        subst eq
        exact (mem_sdiff.mp hzR).2 (mem_insert_of_mem hy0N1)
    rw [← heq_set, card_erase_of_mem ((mem_neighborFinset G u y0).2 hy0u.symm),
      card_neighborFinset_eq_degree]
  by_cases hR4 : ∃ u ∈ R, 4 ≤ G.degree u
  · -- Case A: some u ∈ R has degree ≥ 4, forcing it adjacent to all 3 other vertices of R,
    -- which must then all have degree 3 and form a 1-regular graph on 3 vertices (impossible!).
    obtain ⟨u, huR, hu4⟩ := hR4
    have hu_sub : R.filter (G.Adj u) ⊆ R.erase u := by
      intro z hz
      exact mem_erase.mpr ⟨(G.ne_of_adj (mem_filter.mp hz).2).symm, (mem_filter.mp hz).1⟩
    have hRu_card : (R.erase u).card = 3 := by rw [card_erase_of_mem huR, hR_card]
    have hdeg_le4 : (R.filter (G.Adj u)).card ≤ 3 := by
      have := card_le_card hu_sub; omega
    have hu_all : R.filter (G.Adj u) = R.erase u :=
      Finset.eq_of_subset_of_card_le hu_sub (by rw [hR_deg u huR, hRu_card]; omega)
    have hRem_deg1 : ∀ z ∈ R.erase u, ((R.erase u).filter (G.Adj z)).card = 1 := by
      intro z hz
      have hzR : z ∈ R := mem_of_mem_erase hz
      have huz : G.Adj u z := (mem_filter.mp (by rw [hu_all]; exact hz)).2
      have hz3 : G.degree z = 3 := by
        rcases hedge huz with h | h
        · omega
        · exact h
      have hu_in : u ∈ R.filter (G.Adj z) := mem_filter.mpr ⟨huR, huz.symm⟩
      have heq_er : (R.filter (G.Adj z)).erase u = (R.erase u).filter (G.Adj z) := by
        ext w; simp only [mem_erase, mem_filter]; tauto
      rw [← heq_er, card_erase_of_mem hu_in, hR_deg z hzR, hz3]
    -- Double-counting edges inside R.erase u (size 3) gives 3 = 2 * |E|, impossible!
    have hodd : ∑ z ∈ R.erase u, ((R.erase u).filter (G.Adj z)).card = 3 := by
      rw [Finset.sum_congr rfl hRem_deg1, Finset.sum_const, smul_eq_mul, hRu_card]
    let G_rem := G.induce (R.erase u : Set V)
    have hsum_deg : ∑ v : (R.erase u : Set V), G_rem.degree v =
        ∑ z ∈ R.erase u, ((R.erase u).filter (G.Adj z)).card := by
      rw [← Finset.sum_attach (R.erase u)]
      refine Finset.sum_bij (fun (v : (R.erase u : Set V)) _ => ⟨v.1, v.2⟩)
        (fun _ _ => mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
        (fun a _ => ⟨⟨a.1, a.2⟩, mem_univ _, rfl⟩) (fun v _ => ?_)
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (w : (R.erase u : Set V)) _ => w.1) ?_ ?_ ?_
      · intro w hw
        exact mem_filter.mpr ⟨w.2, (mem_neighborFinset G_rem v w).1 hw⟩
      · intro w1 _ w2 _ h; exact Subtype.ext h
      · intro z hz
        obtain ⟨hzR, hvz⟩ := mem_filter.mp hz
        exact ⟨⟨z, hzR⟩, (mem_neighborFinset G_rem v ⟨z, hzR⟩).2 hvz, rfl⟩
    have heven : Even (∑ v : (R.erase u : Set V), G_rem.degree v) := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
    rw [hsum_deg, hodd] at heven
    exact (by decide : ¬ Even 3) heven
  · -- Case B: every u ∈ R has degree 3, so G[R] is a 2-regular graph on 4 vertices, i.e., C₄!
    push Not at hR4
    have hR2 : ∀ u ∈ R, (R.filter (G.Adj u)).card = 2 := by
      intro u hu
      have h1 := hmin u; have h2 := hR4 u hu
      rw [hR_deg u hu]; omega
    obtain ⟨u1, hu1R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    obtain ⟨u2, u3, hu23_ne, hNu1⟩ := Finset.card_eq_two.mp (hR2 u1 hu1R)
    have hu2_in : u2 ∈ R.filter (G.Adj u1) := by rw [hNu1]; simp
    have hu3_in : u3 ∈ R.filter (G.Adj u1) := by rw [hNu1]; simp
    have hu2R : u2 ∈ R := (mem_filter.mp hu2_in).1
    have hu3R : u3 ∈ R := (mem_filter.mp hu3_in).1
    have h12 : G.Adj u1 u2 := (mem_filter.mp hu2_in).2
    have h13 : G.Adj u1 u3 := (mem_filter.mp hu3_in).2
    have h12_ne : u1 ≠ u2 := G.ne_of_adj h12
    have h13_ne : u1 ≠ u3 := G.ne_of_adj h13
    have hsub3 : ({u1, u2, u3} : Finset V) ⊆ R := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u1, u2, u3} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12_ne, h13_ne]), card_pair hu23_ne]
    have hrem1 : (R \ {u1, u2, u3}).card = 1 := by
      have h1 := card_sdiff_add_card_eq_card hsub3; omega
    obtain ⟨u4, hu4_eq⟩ := Finset.card_eq_one.mp hrem1
    have hu4_in : u4 ∈ R \ {u1, u2, u3} := by rw [hu4_eq]; simp
    have hu4R : u4 ∈ R := (mem_sdiff.mp hu4_in).1
    have hu4_not : u4 ∉ ({u1, u2, u3} : Finset V) := (mem_sdiff.mp hu4_in).2
    have h41_ne : u4 ≠ u1 := fun h => hu4_not (by simp [h])
    have h42_ne : u4 ≠ u2 := fun h => hu4_not (by simp [h])
    have h43_ne : u4 ≠ u3 := fun h => hu4_not (by simp [h])
    have hu1_nadj_u4 : ¬ G.Adj u4 u1 := by
      intro h
      have hmem : u4 ∈ R.filter (G.Adj u1) := mem_filter.mpr ⟨hu4R, h.symm⟩
      rw [hNu1] at hmem; simp [h42_ne, h43_ne] at hmem
    have hR_eq4 : R = {u1, u2, u3, u4} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [hR_card, card_insert_of_notMem (by simp [h12_ne, h13_ne, h41_ne.symm]),
          card_insert_of_notMem (by simp [hu23_ne, h42_ne.symm]), card_pair h43_ne.symm]
    have hNu4_sub : R.filter (G.Adj u4) ⊆ {u2, u3} := by
      intro z hz
      obtain ⟨hzR, h4z⟩ := mem_filter.mp hz
      rw [hR_eq4] at hzR
      simp only [mem_insert, mem_singleton] at hzR ⊢
      rcases hzR with rfl | rfl | rfl | rfl
      · exact (hu1_nadj_u4 h4z).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (G.loopless.irrefl _ h4z).elim
    have hNu4_eq : R.filter (G.Adj u4) = {u2, u3} :=
      Finset.eq_of_subset_of_card_le hNu4_sub (by rw [hR2 u4 hu4R, card_pair hu23_ne])
    have h42 : G.Adj u4 u2 := (mem_filter.mp (by rw [hNu4_eq]; simp)).2
    have h43 : G.Adj u4 u3 := (mem_filter.mp (by rw [hNu4_eq]; simp)).2
    exact no4 (cycle4 h12_ne h41_ne.symm h13_ne h42_ne.symm hu23_ne h43_ne h12 h42.symm h43 h13.symm)

end W2CritNonCubic

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1

open SimpleGraph Finset

private theorem even_hole_of_bipartite {V : Type*} {G : SimpleGraph V}
    {s : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v)
    {k : ℕ} {f : Fin k → V} (hk5 : 5 ≤ k)
    (hadj : ∀ i j : Fin k, G.Adj (f i) (f j) ↔
      (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) :
    6 ≤ k ∧ Even k := by
  have hcol : ∀ t : ℕ, (ht : t < k) →
      (t % 2 = 0 → s (f ⟨t, ht⟩) = s (f ⟨0, by omega⟩)) ∧
      (t % 2 = 1 → s (f ⟨t, ht⟩) ≠ s (f ⟨0, by omega⟩)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hadj_m : G.Adj (f ⟨m, by omega⟩) (f ⟨m + 1, hm⟩) :=
        (hadj ⟨m, by omega⟩ ⟨m + 1, hm⟩).2 (Or.inl (Nat.mod_eq_of_lt hm))
      have hdiff := hc hadj_m
      constructor
      · intro hev
        have h1 := hprev.2 (by omega)
        have := (s (f ⟨m, by omega⟩)).isLt
        have := (s (f ⟨m + 1, hm⟩)).isLt
        have := (s (f ⟨0, by omega⟩)).isLt
        exact Fin.ext (by omega)
      · intro hodd
        have h0 := hprev.1 (by omega)
        rw [h0] at hdiff
        exact hdiff.symm
  have hwrap : G.Adj (f ⟨k - 1, by omega⟩) (f ⟨0, by omega⟩) :=
    (hadj ⟨k - 1, by omega⟩ ⟨0, by omega⟩).2 (Or.inl (by rw [show k - 1 + 1 = k by omega, Nat.mod_self]))
  have hdiff_last := hc hwrap
  have hodd_last : (k - 1) % 2 = 1 := by
    by_contra h
    exact hdiff_last ((hcol (k - 1) (by omega)).1 (by omega))
  exact ⟨by omega, Nat.even_iff.mpr (by omega)⟩

/-- Connected 3-core minimal bridgeless bipartite non-cubic branch (`minDegree ≥ 3`,
independent high-degree vertices, avoiding 4- and 8-cycles):
cubic density `4 |V| ≤ 7 |V_3|`, diameter `≥ 3` (Avery Carr 2025), even induced
hole `≥ 6` (Dirac / Salehi Nowbandegani et al.), explicit induced `P₅`
(Gao-Shan 2022), bipartite degree balance, sharp high-degree bounds
`2 d + 1 ≤ |V_{s x}|`, `d + 5 ≤ |V_{≠ s x}|`, `3 d + 6 ≤ |V|` (`≥ 18`) for every
vertex `x` of degree `d ≥ 4`, and exact girth-10 Moore bounds
`10 d + 1 ≤ |V_{s x}|`, `5 d + 16 ≤ |V_{≠ s x}|`, `15 d + 17 ≤ |V|` (`≥ 77`)
when 6-cycles are absent. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (s : V → Fin 2),
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ ⦃u v⦄, G.Adj u v → s u ≠ s v) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    4 * Fintype.card V ≤ 7 * (univ.filter fun x => G.degree x = 3).card →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∀ x : V, 4 ≤ G.degree x →
      2 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
      G.degree x + 5 ≤ (univ.filter fun z => s z ≠ s x).card ∧
      3 * G.degree x + 6 ≤ Fintype.card V) →
    18 ≤ Fintype.card V →
    (∑ v ∈ univ.filter (fun z => s z = 0), G.degree v =
     ∑ v ∈ univ.filter (fun z => s z = 1), G.degree v) →
    (∃ (k : ℕ) (f : Fin k → V),
      6 ≤ k ∧ Even k ∧ Function.Injective f ∧
      ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : V,
      [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      ∀ x : V, 4 ≤ G.degree x →
        10 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
        5 * G.degree x + 16 ≤ (univ.filter fun z => s z ≠ s x).card ∧
        15 * G.degree x + 17 ≤ Fintype.card V) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 4 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Connected 3-core minimal bridgeless triangle-free non-bipartite non-cubic
branch (`minDegree ≥ 3`, independent high-degree vertices, avoiding 4- and
8-cycles): cubic density `4 |V| ≤ 7 |V_3|`, diameter `≥ 3` (Avery Carr 2025),
order bound `3 d + 1 ≤ |V|` (`≥ 13`) for every vertex `x` of degree `d ≥ 4`,
exact girth-7 Moore bound `7 d + 1 ≤ |V|` (`≥ 29`) when 5- and 6-cycles are
absent, explicit induced hole `≥ 5`, and explicit induced `P₅`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    ¬ G.IsBipartite →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    4 * Fintype.card V ≤ 7 * (univ.filter fun x => G.degree x = 3).card →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∀ x : V, 4 ≤ G.degree x → 3 * G.degree x + 1 ≤ Fintype.card V) →
    13 ≤ Fintype.card V →
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 5 ∨ w.length = 6)) →
      ∀ x : V, 4 ≤ G.degree x → 7 * G.degree x + 1 ≤ Fintype.card V) →
    (∃ (k : ℕ) (f : Fin k → V),
      5 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : V,
      [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 4 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Connected 3-core minimal bridgeless triangle-containing non-cubic branch
(`minDegree ≥ 3`, independent high-degree vertices, avoiding 4- and 8-cycles):
cubic density `4 |V| ≤ 7 |V_3|`, diameter `≥ 3` (Avery Carr 2025), unconditional
order bound `10 ≤ |V|` (eliminating 9-vertex graphs) and `2 d + 1 ≤ |V|` for
every vertex `x` of degree `d ≥ 4`, claw-free bowtie structure (every degree-4
incident edge lies in a triangle and max degree `≤ 4` if claw-free), explicit
induced hole `≥ 5`, and explicit induced `P₅`. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    4 * Fintype.card V ≤ 7 * (univ.filter fun x => G.degree x = 3).card →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∀ x : V, 4 ≤ G.degree x → 2 * G.degree x + 1 ≤ Fintype.card V) →
    10 ≤ Fintype.card V →
    ((¬ ∃ x a b c : V,
        G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c) →
      ∀ x a : V, 4 ≤ G.degree x → G.Adj x a → G.degree x = 4 ∧ ∃ a', G.Adj x a' ∧ G.Adj a a') →
    (∃ (k : ℕ) (f : Fin k → V),
      5 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : V,
      [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 4 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1_H2_R1.H2 := by
  intro bip trifree mixed V G _ _ hmin hv0 hedge hcrit hbr
  classical
  obtain ⟨x0, hx0⟩ := hv0
  haveI : Nonempty V := ⟨x0⟩
  have hconn := W2CritNonCubic.connected_of_three_core_minimal hmin ⟨x0, hx0⟩ hcrit
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => hmin.trans (G.minDegree_le_degree v)
  have hnbr_high : ∀ x : V, 4 ≤ G.degree x → ∀ y : V, G.Adj x y → G.degree y = 3 := by
    intro x hx y hxy
    rcases hedge hxy with h | h
    · omega
    · exact h
  have hdens := (W2CritNonCubic.deg3_density_min3 hdeg3 hedge).2.2.2
  by_cases h48 : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
  · obtain ⟨v, w, hw, hl | hl⟩ := h48
    · exact ⟨2, v, w, by decide, hw, by simpa using hl⟩
    · exact ⟨3, v, w, by decide, hw, by simpa using hl⟩
  have no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 :=
    fun ⟨v, w, hw, hl⟩ => h48 ⟨v, w, hw, Or.inl hl⟩
  have no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 :=
    fun ⟨v, w, hw, hl⟩ => h48 ⟨v, w, hw, Or.inr hl⟩
  by_cases hdiam2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2
  · exact W2DiamTwo.diam_two_c4_or_c8 hmin hdiam2
  have hdiam3 : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length := by
    push Not at hdiam2
    obtain ⟨u, v, huv⟩ := hdiam2
    exact ⟨u, v, fun p => by have := huv p; omega⟩
  have hhole5 := W2HoleP5.exists_hole_ge_five (G := G) hdeg3 no4
  have hp5 : ∃ v0 v1 v2 v3 v4 : V,
      [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4 := by
    by_contra hnp5
    exact no4 (W2HoleP5.c4_of_p5_free (G := G) hdeg3 hnp5)
  by_cases hbip : G.IsBipartite
  · obtain ⟨col⟩ := hbip
    let s : V → Fin 2 := col
    have hc : ∀ ⦃u v : V⦄, G.Adj u v → s u ≠ s v := fun _ _ e => col.valid e
    have hb_all : ∀ x : V, 4 ≤ G.degree x →
        2 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
        G.degree x + 5 ≤ (univ.filter fun z => s z ≠ s x).card ∧
        3 * G.degree x + 6 ≤ Fintype.card V := fun x hx => by
      have h := W2CritNonCubic.bipartite_min3_high_deg_bounds hc hdeg3 no4 no8 hx (hnbr_high x hx)
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    have h18 : 18 ≤ Fintype.card V := by
      have := (hb_all x0 (by omega)).2.2; omega
    have hbal := (W2CritNonCubic.bipartite_min3_high_deg_bounds hc hdeg3 no4 no8 (by omega : 4 ≤ G.degree x0)
      (hnbr_high x0 (by omega))).2.2.2.2
    have hg10 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
        ∀ x : V, 4 ≤ G.degree x →
          10 * G.degree x + 1 ≤ (univ.filter fun z => s z = s x).card ∧
          5 * G.degree x + 16 ≤ (univ.filter fun z => s z ≠ s x).card ∧
          15 * G.degree x + 17 ≤ Fintype.card V := fun no6 x hx =>
      (W2CritNonCubic.bipartite_min3_high_deg_bounds hc hdeg3 no4 no8 hx (hnbr_high x hx)).2.2.2.1 no6
    obtain ⟨k0, f0, hk05, hf0inj, hf0adj⟩ := hhole5
    obtain ⟨hk06, hk0ev⟩ := even_hole_of_bipartite (G := G) hc hk05 hf0adj
    obtain ⟨k, v, w, hk, hw, hl⟩ :=
      bip V G s hconn hmin ⟨x0, hx0⟩ hedge hcrit hbr hc h48 hdens hdiam3 hb_all h18 hbal
        ⟨k0, f0, hk06, hk0ev, hf0inj, hf0adj⟩ hp5 hg10
    exact ⟨k, v, w, by omega, hw, hl⟩
  · by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
    · have h2b : ∀ x : V, 4 ≤ G.degree x → 2 * G.degree x + 1 ≤ Fintype.card V := fun x hx => by
        have := (W2HighDeg.two_ball_card no4 (hnbr_high x hx)).1; omega
      have h10 := W2CritNonCubic.ten_of_high_deg hdeg3 hedge no4 (by omega : 4 ≤ G.degree x0)
      have hcf : (¬ ∃ x a b c : V,
            G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
            a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
            ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c) →
          ∀ x a : V, 4 ≤ G.degree x → G.Adj x a → G.degree x = 4 ∧ ∃ a', G.Adj x a' ∧ G.Adj a a' :=
        fun hnoclaw x a hx hxa => W2HighDeg.high_nbr_in_triangle_of_claw_free no4 hnoclaw hx hxa
      obtain ⟨k, v, w, hk, hw, hl⟩ :=
        mixed V G hconn hmin ⟨x0, hx0⟩ hedge hcrit hbr htri h48 hdens hdiam3 h2b h10 hcf hhole5 hp5
      exact ⟨k, v, w, by omega, hw, hl⟩
    · have h3b : ∀ x : V, 4 ≤ G.degree x → 3 * G.degree x + 1 ≤ Fintype.card V := fun x hx =>
        (W2CritNonCubic.tri_free_min3_high_deg_bounds hdeg3 htri no4 (hnbr_high x hx)).1
      have h13 : 13 ≤ Fintype.card V := by
        have := h3b x0 (by omega); omega
      have hg7 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 5 ∨ w.length = 6)) →
          ∀ x : V, 4 ≤ G.degree x → 7 * G.degree x + 1 ≤ Fintype.card V := fun no56 x hx =>
        (W2CritNonCubic.tri_free_min3_high_deg_bounds hdeg3 htri no4 (hnbr_high x hx)).2 no56
      obtain ⟨k, v, w, hk, hw, hl⟩ :=
        trifree V G hconn hmin ⟨x0, hx0⟩ hedge hcrit hbr hbip htri h48 hdens hdiam3 h3b h13 hg7 hhole5 hp5
      exact ⟨k, v, w, by omega, hw, hl⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1
