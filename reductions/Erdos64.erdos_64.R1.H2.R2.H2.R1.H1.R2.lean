import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1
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

namespace W2QuarticStruct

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
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨hbc, hbd, hab.symm⟩, ⟨hcd, hac.symm⟩, had.symm⟩
  · simp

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

private theorem cycle8 {a b c d e f g h : V}
    (hnd : [b, c, d, e, f, g, h, a].Nodup)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e)
    (e5 : G.Adj e f) (e6 : G.Adj f g) (e7 : G.Adj g h) (e8 : G.Adj h a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 (.cons e4
    (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' hnd, by simp⟩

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
      simpa [hilast] using hadj
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rw [cycleGraph_adj'] at hab
  have hsub1 : ∀ x y : Fin n, (x - y).val = 1 → (y.val + 1) % n = x.val := by
    intro x y h
    rw [Fin.val_sub] at h
    have hx := x.isLt; have hy := y.isLt
    by_cases hlt : n - y.val + x.val < n
    · rw [Nat.mod_eq_of_lt hlt] at h
      have hy_last : y.val = n - 1 := by omega
      have hx0 : x.val = 0 := by omega
      rw [hy_last, hx0, show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases hab with h | h
  · have heq : a = ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (hsub1 a b h).symm
    rw [heq]; exact (hf_step b).symm
  · have heq : b = ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (hsub1 b a h).symm
    rw [heq]; exact hf_step a

/-- Passing to the connected component of `v0` preserves all degrees, `C₄`-freeness, and
triangle-freeness of `v0`, while lifting any subgraph copy back to `G`. -/
theorem component_reduction [Fintype V] [DecidableRel G.Adj] (v0 : V)
    (h4 : ∀ x, G.degree x = 4)
    (hc4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b : V, G.Adj v0 a → G.Adj v0 b → ¬ G.Adj a b) :
    let S : Set V := {x | G.Reachable v0 x}
    ∀ [Fintype S] [DecidableRel (G.induce S).Adj],
    let H := G.induce S
    let r : S := ⟨v0, Reachable.refl v0⟩
    H.Connected ∧
    (∀ x : S, H.degree x = 4) ∧
    (∀ a x b y : S, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) ∧
    (∀ a b : S, H.Adj r a → H.Adj r b → ¬ H.Adj a b) ∧
    (∀ n : ℕ, cycleGraph n ⊑ H → cycleGraph n ⊑ G) := by
  classical
  intro S _ _ H r
  have : Nonempty S := ⟨r⟩
  have hreach_r : ∀ x : S, H.Reachable r x := by
    intro x
    obtain ⟨p⟩ := x.property
    have hmem : ∀ z ∈ p.support, z ∈ S := fun z hz => (p.takeUntil z hz).reachable
    exact ⟨p.induce S hmem⟩
  have hconn : H.Connected := by
    refine SimpleGraph.Connected.mk ?_
    intro x y
    exact (hreach_r x).symm.trans (hreach_r y)
  have hdeg : ∀ x : S, H.degree x = 4 := by
    intro x
    have hsub : G.neighborSet x.val ⊆ S := fun y hy => x.property.trans hy.reachable
    have h1 := SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (s := S) hsub
    convert h1.trans (h4 x.val)
  have hc4' : ∀ a x b y : S, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y := by
    intro a x b y e1 e2 e3 e4
    rcases hc4 a.val x.val b.val y.val e1 e2 e3 e4 with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  have htf' : ∀ a b : S, H.Adj r a → H.Adj r b → ¬ H.Adj a b :=
    fun a b ha hb hab => htf a.val b.val ha hb hab
  have hlift : ∀ n : ℕ, cycleGraph n ⊑ H → cycleGraph n ⊑ G := by
    intro n ⟨f⟩
    exact ⟨(Embedding.induce S).toCopy.comp f⟩
  exact ⟨hconn, hdeg, hc4', htf', hlift⟩

/-- Unconditional 2-ball lower bound around a triangle-free vertex `v0` in a 4-regular `C₄`-free
graph: `1 + 4 + 12 = 17 ≤ Fintype.card V`. -/
theorem seventeen_of_tri_free_vertex [Fintype V] [DecidableRel G.Adj] (v0 : V)
    (h4 : ∀ x, G.degree x = 4)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (htf : ∀ a b : V, G.Adj v0 a → G.Adj v0 b → ¬ G.Adj a b) :
    17 ≤ Fintype.card V := by
  classical
  let A0 : Finset V := {v0}
  let A1 : Finset V := G.neighborFinset v0
  let P2 := A1.sigma fun a => (G.neighborFinset a).erase v0
  let f2 : (Σ _a : V, V) → V := fun p => p.2
  have inj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨a1, y1⟩ h1 ⟨a2, y2⟩ h2 eq
    change y1 = y2 at eq; subst eq
    simp only [P2, A1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    by_contra hne
    have ha12 : a1 ≠ a2 := fun eq => hne (by subst eq; rfl)
    exact no4 (cycle4 h1.1.ne h1.2.1.symm h2.1.ne h1.2.2.ne ha12 h2.2.2.ne.symm
      h1.1 h1.2.2 h2.2.2.symm h2.1.symm)
  let A2 : Finset V := P2.image f2
  have cA0 : A0.card = 1 := card_singleton v0
  have cA1 : A1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 v0]
  have cP2 : P2.card = 12 := by
    rw [card_sigma]
    have hterm : ∀ a ∈ A1, ((G.neighborFinset a).erase v0).card = 3 := by
      intro a ha
      have e : G.Adj v0 a := (G.mem_neighborFinset _ _).1 ha
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 e.symm), card_neighborFinset_eq_degree, h4 a]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, cA1]
  have cA2 : A2.card = 12 := by rw [card_image_of_injOn inj2, cP2]
  have d01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    have : z = v0 := by simpa [A0] using hz0
    subst this; exact (G.mem_neighborFinset _ _).1 hz1 |>.ne rfl
  have d02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]; intro z hz0 hz2
    have hzu : z = v0 := by simpa [A0] using hz0
    obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy
    simp only [P2, mem_sigma, mem_erase] at hp
    exact hp.2.1 (hy.trans hzu)
  have d12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy; subst hy
    simp only [P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp hz1
    exact htf a y hp.1 hz1 hp.2.2
  have hcard := Finset.card_le_card (show A0 ∪ (A1 ∪ A2) ⊆ univ from subset_univ _)
  rw [card_univ, card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d01, d02⟩),
    card_union_of_disjoint d12, cA0, cA1, cA2] at hcard
  omega

/-- Intersecting-pairs bound for 4-regular bipartite 4-step midpoints:
if `|A| = 4`, `|B| = 4`, `|A ∩ B| ≤ 1`, and `E ⊆ (A ×ˢ B)` avoids diagonal pairs and has every
two pairs sharing a coordinate (in any position), then `E.card ≤ 6`. -/
private lemma intersecting_pairs_le_six [DecidableEq V] {A B : Finset V}
    (cA : A.card = 4) (cB : B.card = 4) (cI : (A ∩ B).card ≤ 1)
    {E : Finset (V × V)}
    (hEsub : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≠ p.2)
    (hint : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 = q.2 ∨ p.2 = q.1) :
    E.card ≤ 6 := by
  classical
  -- Helper for disjoint sets X, Y: any family of coordinate-intersecting pairs has card ≤ max |X| |Y|.
  have disj_bound : ∀ (X Y : Finset V) (F : Finset (V × V)),
      Disjoint X Y →
      (∀ p ∈ F, p.1 ∈ X ∧ p.2 ∈ Y) →
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 ∨ p.2 = q.2) →
      F.card ≤ max X.card Y.card := by
    intro X Y F _ hFsub hFint
    by_cases hemp : F = ∅
    · simp [hemp]
    obtain ⟨⟨a0, b0⟩, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    by_cases hall1 : ∀ p ∈ F, p.1 = a0
    · have hsub : F ⊆ ({a0} : Finset V) ×ˢ Y := by
        intro p hp
        exact mem_product.mpr ⟨mem_singleton.mpr (hall1 p hp), (hFsub p hp).2⟩
      have hle := card_le_card hsub
      rw [card_product, card_singleton, one_mul] at hle
      exact hle.trans (le_max_right _ _)
    · push Not at hall1
      obtain ⟨⟨a1, b1⟩, hp1, ha10⟩ := hall1
      have hb10 : b1 = b0 := by
        rcases hFint _ hp1 _ hp0 with h | h
        · exact (ha10 h).elim
        · exact h
      have hall2 : ∀ q ∈ F, q.2 = b0 := by
        intro q hq
        by_contra hq2
        have h1 : q.1 = a0 := (hFint q hq _ hp0).resolve_right hq2
        have h2 : q.1 = a1 := (hFint q hq _ hp1).resolve_right (hb10 ▸ hq2)
        exact ha10 (h2.symm.trans h1)
      have hsub : F ⊆ X ×ˢ ({b0} : Finset V) := by
        intro q hq
        exact mem_product.mpr ⟨(hFsub q hq).1, mem_singleton.mpr (hall2 q hq)⟩
      have hle := card_le_card hsub
      rw [card_product, card_singleton, mul_one] at hle
      exact hle.trans (le_max_left _ _)
  by_cases hI0 : A ∩ B = ∅
  · have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hI0
    have hle := disj_bound A B E hdisj (fun p hp => ⟨(hEsub p hp).1, (hEsub p hp).2.1⟩) (fun p hp q hq => by
      rcases hint p hp q hq with h | h | h | h
      · left; exact h
      · right; exact h
      · exact (Finset.disjoint_left.mp hdisj (hEsub p hp).1 (h ▸ (hEsub q hq).2.1)).elim
      · exact (Finset.disjoint_left.mp hdisj (hEsub q hq).1 (h.symm ▸ (hEsub p hp).2.1)).elim)
    rw [cA, cB] at hle; omega
  · have cI1 : (A ∩ B).card = 1 := by
      have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)
      omega
    obtain ⟨c, hcI⟩ := Finset.card_eq_one.mp cI1
    have hcA : c ∈ A := (mem_inter.mp (by rw [hcI]; simp)).1
    have hcB : c ∈ B := (mem_inter.mp (by rw [hcI]; simp)).2
    have hdisj : Disjoint (A.erase c) (B.erase c) := by
      rw [Finset.disjoint_left]; intro z hzA hzB
      have hzI : z ∈ A ∩ B := mem_inter.mpr ⟨mem_of_mem_erase hzA, mem_of_mem_erase hzB⟩
      rw [hcI, mem_singleton] at hzI
      exact (mem_erase.mp hzA).1 hzI
    let Ehit := E.filter fun p => p.1 = c ∨ p.2 = c
    let Emiss := E.filter fun p => ¬ (p.1 = c ∨ p.2 = c)
    have hsplit : Ehit.card + Emiss.card = E.card :=
      card_filter_add_card_filter_not (s := E) (p := fun p => p.1 = c ∨ p.2 = c)
    have hEmiss_le : Emiss.card ≤ 3 := by
      have hsub : ∀ p ∈ Emiss, p.1 ∈ A.erase c ∧ p.2 ∈ B.erase c := by
        intro p hp
        obtain ⟨hpE, hnc⟩ := mem_filter.mp hp
        push Not at hnc
        exact ⟨mem_erase.mpr ⟨hnc.1, (hEsub p hpE).1⟩, mem_erase.mpr ⟨hnc.2, (hEsub p hpE).2.1⟩⟩
      have hle := disj_bound (A.erase c) (B.erase c) Emiss hdisj hsub (fun p hp q hq => by
        rcases hint p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 with h | h | h | h
        · left; exact h
        · right; exact h
        · exact (Finset.disjoint_left.mp hdisj (hsub p hp).1 (h ▸ (hsub q hq).2)).elim
        · exact (Finset.disjoint_left.mp hdisj (hsub q hq).1 (h.symm ▸ (hsub p hp).2)).elim)
      rw [card_erase_of_mem hcA, card_erase_of_mem hcB, cA, cB] at hle
      omega
    by_cases hmiss0 : Emiss = ∅
    · have hEhit_le : Ehit.card ≤ 6 := by
        have hsub : Ehit ⊆ (({c} : Finset V) ×ˢ B.erase c) ∪ (A.erase c ×ˢ ({c} : Finset V)) := by
          intro p hp
          obtain ⟨hpE, hc12⟩ := mem_filter.mp hp
          obtain ⟨hpA, hpB, hpne⟩ := hEsub p hpE
          rcases hc12 with h1 | h2
          · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h1, mem_erase.mpr ⟨h1 ▸ hpne.symm, hpB⟩⟩)
          · exact mem_union_right _ (mem_product.mpr ⟨mem_erase.mpr ⟨h2 ▸ hpne, hpA⟩, mem_singleton.mpr h2⟩)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_product, card_product, card_singleton, card_erase_of_mem hcA,
          card_erase_of_mem hcB, cA, cB] at hle
        omega
      rw [hmiss0, card_empty] at hsplit; omega
    · obtain ⟨⟨a0, b0⟩, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hmiss0
      obtain ⟨hp0E, hp0nc⟩ := mem_filter.mp hp0
      push Not at hp0nc
      have ha0A : a0 ∈ A.erase c := mem_erase.mpr ⟨hp0nc.1, (hEsub _ hp0E).1⟩
      have hb0B : b0 ∈ B.erase c := mem_erase.mpr ⟨hp0nc.2, (hEsub _ hp0E).2.1⟩
      have hEhit_le2 : Ehit.card ≤ 2 := by
        have hsub : Ehit ⊆ {(c, b0), (a0, c)} := by
          intro ⟨u, v⟩ hq
          obtain ⟨hqE, hqc⟩ := mem_filter.mp hq
          obtain ⟨huA, hvB, huv⟩ := hEsub _ hqE
          have hi := hint (u, v) hqE (a0, b0) hp0E
          dsimp only at hi huA hvB huv hqc
          rcases hqc with hu_eq | hv_eq
          · rw [hu_eq] at hi huv ⊢
            have hv_ne : v ≠ c := huv.symm
            have hv_a0 : v ≠ a0 := fun eq => Finset.disjoint_left.mp hdisj ha0A (mem_erase.mpr ⟨hp0nc.1, eq ▸ hvB⟩)
            have hv_b0 : v = b0 := by
              rcases hi with h | h | h | h
              · exact (hp0nc.1 h.symm).elim
              · exact h
              · exact (hp0nc.2 h.symm).elim
              · exact (hv_a0 h).elim
            rw [hv_b0]; simp
          · rw [hv_eq] at hi huv ⊢
            have hu_ne : u ≠ c := huv
            have hu_b0 : u ≠ b0 := fun eq => Finset.disjoint_left.mp hdisj (mem_erase.mpr ⟨hu_ne, huA⟩) (eq ▸ hb0B)
            have hu_a0 : u = a0 := by
              rcases hi with h | h | h | h
              · exact h
              · exact (hp0nc.2 h.symm).elim
              · exact (hu_b0 h).elim
              · exact (hp0nc.1 h.symm).elim
            rw [hu_a0]; simp
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
      omega

/-- Bipartite 4-regular bounds (avoiding `C₄` and `C₈`):
- equal colour classes `|W_0| = |W_1|`,
- `19 ≤ |W_i|` and `38 ≤ |W|` (via the `≤ 6` intersecting-pairs 4-step midpoint counting bound,
  eliminating `PG(2,3)` on 26 vertices and all orders `≤ 36`),
- `∀ x, ∃ w, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length` (`diam ≥ 4` from every vertex),
- exact girth-10 Moore bound `121 ≤ |W_i|` and `242 ≤ |W|` when 6-cycles are absent. -/
theorem bipartite_quartic_bounds [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (h4 : ∀ x, G.degree x = 4)
    (c : V → Fin 2) (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    (univ.filter fun v => c v = 0).card = (univ.filter fun v => c v = 1).card ∧
    (∀ i : Fin 2, 19 ≤ (univ.filter fun v => c v = i).card) ∧
    38 ≤ Fintype.card V ∧
    (∀ x : V, ∃ w : V, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length) ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      (∀ i : Fin 2, 121 ≤ (univ.filter fun v => c v = i).card) ∧ 242 ≤ Fintype.card V) := by
  classical
  -- Step 1: Equal colour classes by double counting edges.
  have heq : (univ.filter fun v => c v = 0).card = (univ.filter fun v => c v = 1).card := by
    let A := univ.filter fun v => c v = 0
    let B := univ.filter fun v => c v = 1
    have hA : ∑ v ∈ A, (B.filter fun w => G.Adj v w).card = 4 * A.card := by
      have hterm : ∀ v ∈ A, (B.filter fun w => G.Adj v w).card = 4 := by
        intro v hv
        have hv0 : c v = 0 := (mem_filter.mp hv).2
        have hfeq : B.filter (fun w => G.Adj v w) = G.neighborFinset v := by
          ext w; simp only [B, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨by have := hc h; omega, h⟩⟩
        rw [hfeq, card_neighborFinset_eq_degree, h4 v]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    have hB : ∑ w ∈ B, (A.filter fun v => G.Adj v w).card = 4 * B.card := by
      have hterm : ∀ w ∈ B, (A.filter fun v => G.Adj v w).card = 4 := by
        intro w hw
        have hw1 : c w = 1 := (mem_filter.mp hw).2
        have hfeq : A.filter (fun v => G.Adj v w) = G.neighborFinset w := by
          ext v; simp only [A, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨fun h => h.2.symm, fun h => ⟨by have := hc h; omega, h.symm⟩⟩
        rw [hfeq, card_neighborFinset_eq_degree, h4 w]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ v ∈ A, (B.filter fun w => G.Adj v w).card =
        ∑ w ∈ B, (A.filter fun v => G.Adj v w).card := by
      simp only [card_filter]; exact sum_comm
    change A.card = B.card; omega
  have hpart : (univ.filter fun v => c v = 0).card + (univ.filter fun v => c v = 1).card =
      Fintype.card V := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset V)) (p := fun v => c v = 0)
    have hfeq : (univ.filter fun v => ¬ c v = 0) = (univ.filter fun v => c v = 1) := by
      ext v; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfeq, card_univ] at h1; exact h1
  -- Step 2: 19 ≤ |S| for each colour class S via 108 * |S| ≤ 6 * |S| * (|S| - 1).
  have h19_side : ∀ col : Fin 2, 19 ≤ (univ.filter fun v => c v = col).card := by
    intro col
    let S := univ.filter fun v => c v = col
    have hSne : 0 < S.card := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
      change 0 < (univ.filter fun v => c v = col).card
      rcases (show col = 0 ∨ col = 1 by omega) with rfl | rfl <;> omega
    let P : V → Finset (V × V) := fun x =>
      (G.neighborFinset x).offDiag.biUnion fun ij =>
        ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)
    -- Each P x has cardinality 12 * 9 = 108 and is a subset of S.offDiag.
    have hP_card : ∀ x ∈ S, (P x).card = 108 := by
      intro x _
      have hdisj : ((G.neighborFinset x).offDiag : Set (V × V)).PairwiseDisjoint
          (fun ij => ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)) := by
        intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨p, q⟩ hp1 hp2
        obtain ⟨hi1, hj1, _⟩ := mem_offDiag.mp h1
        obtain ⟨hi2, hj2, _⟩ := mem_offDiag.mp h2
        obtain ⟨hp1', hq1'⟩ := mem_product.mp hp1
        obtain ⟨hp2', hq2'⟩ := mem_product.mp hp2
        have hpx : p ≠ x := (mem_erase.mp hp1').1
        have hqx : q ≠ x := (mem_erase.mp hq1').1
        have hi_eq : i1 = i2 := by
          by_contra hne_i
          exact no4 (cycle4 ((G.mem_neighborFinset _ _).1 hi1).ne hpx.symm
            ((G.mem_neighborFinset _ _).1 hi2).ne
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp1')).ne hne_i
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp2')).ne.symm
            ((G.mem_neighborFinset _ _).1 hi1)
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp1'))
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp2')).symm
            ((G.mem_neighborFinset _ _).1 hi2).symm)
        have hj_eq : j1 = j2 := by
          by_contra hne_j
          exact no4 (cycle4 ((G.mem_neighborFinset _ _).1 hj1).ne hqx.symm
            ((G.mem_neighborFinset _ _).1 hj2).ne
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq1')).ne hne_j
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq2')).ne.symm
            ((G.mem_neighborFinset _ _).1 hj1)
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq1'))
            ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq2')).symm
            ((G.mem_neighborFinset _ _).1 hj2).symm)
        exact hne (Prod.ext hi_eq hj_eq)
      rw [card_biUnion hdisj]
      have hterm : ∀ ij ∈ (G.neighborFinset x).offDiag,
          (((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card = 9 := by
        intro ⟨i, j⟩ hij
        obtain ⟨hi, hj, _⟩ := mem_offDiag.mp hij
        rw [card_product,
          card_erase_of_mem ((G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hi).symm),
          card_erase_of_mem ((G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hj).symm),
          card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, h4 i, h4 j]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, offDiag_card,
        card_neighborFinset_eq_degree, h4 x]
    have hP_sub : ∀ x ∈ S, P x ⊆ S.offDiag := by
      intro x hx pq hpq
      obtain ⟨⟨i, j⟩, hij, hpq'⟩ := mem_biUnion.mp hpq
      obtain ⟨hi, hj, hij_ne⟩ := mem_offDiag.mp hij
      obtain ⟨hp, hq⟩ := mem_product.mp hpq'
      have exi : G.Adj x i := (G.mem_neighborFinset _ _).1 hi
      have exj : G.Adj x j := (G.mem_neighborFinset _ _).1 hj
      have eip : G.Adj i pq.1 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp)
      have ejq : G.Adj j pq.2 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq)
      have hpx : pq.1 ≠ x := (mem_erase.mp hp).1
      have hcx : c x = col := (mem_filter.mp hx).2
      have hcp : c pq.1 = col := by have := hc exi; have := hc eip; omega
      have hcq : c pq.2 = col := by have := hc exj; have := hc ejq; omega
      have hpq_ne : pq.1 ≠ pq.2 := by
        intro eq
        exact no4 (cycle4 exi.ne hpx.symm exj.ne eip.ne hij_ne (eq ▸ ejq.ne.symm)
          exi eip (eq ▸ ejq.symm) exj.symm)
      exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcp⟩, mem_filter.mpr ⟨mem_univ _, hcq⟩, hpq_ne⟩
    -- Each (p, q) ∈ S.offDiag belongs to at most 6 sets P x (via intersecting_pairs_le_six!).
    have hmid_le6 : ∀ pq ∈ S.offDiag, (S.filter fun x => pq ∈ P x).card ≤ 6 := by
      intro ⟨p, q⟩ hpq
      obtain ⟨hpS, hqS, hpq_ne⟩ := mem_offDiag.mp hpq
      have hcp : c p = col := (mem_filter.mp hpS).2
      have hcq : c q = col := (mem_filter.mp hqS).2
      let M := S.filter fun x => (p, q) ∈ P x
      -- For each x ∈ M, extract its unique pair (i, j) ∈ N(p) × N(q) with i ≠ j and x ~ i, x ~ j.
      have hex_ij : ∀ x ∈ M, ∃ i j : V,
          G.Adj x i ∧ G.Adj x j ∧ i ≠ j ∧ G.Adj i p ∧ G.Adj j q ∧ x ≠ p ∧ x ≠ q := by
        intro x hx
        obtain ⟨_, hmem⟩ := mem_filter.mp hx
        obtain ⟨⟨i, j⟩, hij, hpq'⟩ := mem_biUnion.mp hmem
        obtain ⟨hi, hj, hij_ne⟩ := mem_offDiag.mp hij
        obtain ⟨hp', hq'⟩ := mem_product.mp hpq'
        exact ⟨i, j, (G.mem_neighborFinset _ _).1 hi, (G.mem_neighborFinset _ _).1 hj, hij_ne,
          (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hp'),
          (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hq'),
          (mem_erase.mp hp').1.symm, (mem_erase.mp hq').1.symm⟩
      let phi : V → V × V := fun x =>
        if hx : x ∈ M then
          let i := Classical.choose (hex_ij x hx)
          let j := Classical.choose (Classical.choose_spec (hex_ij x hx))
          (i, j)
        else (p, q)
      have hphi_spec : ∀ x ∈ M,
          G.Adj x (phi x).1 ∧ G.Adj x (phi x).2 ∧ (phi x).1 ≠ (phi x).2 ∧
          G.Adj (phi x).1 p ∧ G.Adj (phi x).2 q ∧ x ≠ p ∧ x ≠ q := by
        intro x hx
        dsimp only [phi]
        rw [dif_pos hx]
        exact Classical.choose_spec (Classical.choose_spec (hex_ij x hx))
      have hphi_inj : Set.InjOn phi (M : Set V) := by
        intro x1 hx1 x2 hx2 heq
        by_contra h12
        obtain ⟨ex1i, ex1j, hij, _, _, _, _⟩ := hphi_spec x1 hx1
        obtain ⟨ex2i, ex2j, _, _, _, _, _⟩ := hphi_spec x2 hx2
        have h1 : (phi x2).1 = (phi x1).1 := congrArg Prod.fst heq.symm
        have h2 : (phi x2).2 = (phi x1).2 := congrArg Prod.snd heq.symm
        rw [h1] at ex2i
        rw [h2] at ex2j
        exact no4 (cycle4 ex1i.ne h12 ex1j.ne ex2i.ne.symm hij ex2j.ne ex1i ex2i.symm ex2j ex1j.symm)
      let E := M.image phi
      have hEM : E.card = M.card := card_image_of_injOn hphi_inj
      rw [← hEM]
      have cI : ((G.neighborFinset p) ∩ (G.neighborFinset q)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro z1 hz1 z2 hz2
        by_contra h12
        have e1p : G.Adj p z1 := (G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).1
        have e1q : G.Adj q z1 := (G.mem_neighborFinset _ _).1 (mem_inter.mp hz1).2
        have e2p : G.Adj p z2 := (G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).1
        have e2q : G.Adj q z2 := (G.mem_neighborFinset _ _).1 (mem_inter.mp hz2).2
        exact no4 (cycle4 e1p.ne hpq_ne e2p.ne e1q.ne.symm h12 e2q.ne e1p e1q.symm e2q e2p.symm)
      apply intersecting_pairs_le_six (A := G.neighborFinset p) (B := G.neighborFinset q)
        (by rw [card_neighborFinset_eq_degree, h4 p])
        (by rw [card_neighborFinset_eq_degree, h4 q]) cI
      · intro r hr
        obtain ⟨x, hxM, rfl⟩ := mem_image.mp hr
        obtain ⟨_, _, hij, eip, ejq, _, _⟩ := hphi_spec x hxM
        exact ⟨(G.mem_neighborFinset _ _).2 eip.symm, (G.mem_neighborFinset _ _).2 ejq.symm, hij⟩
      · intro r1 hr1 r2 hr2
        obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hr1
        obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hr2
        by_cases h12 : x1 = x2
        · subst h12; left; rfl
        by_contra hdisj
        push Not at hdisj
        obtain ⟨hi12, hj12, hi1j2, hj1i2⟩ := hdisj
        obtain ⟨ex1i1, ex1j1, hi1j1, ei1p, ej1q, hx1p, hx1q⟩ := hphi_spec x1 hx1
        obtain ⟨ex2i2, ex2j2, hi2j2, ei2p, ej2q, hx2p, hx2q⟩ := hphi_spec x2 hx2
        have hcx1 : c x1 = col := (mem_filter.mp (mem_filter.mp hx1).1).2
        have hcx2 : c x2 = col := (mem_filter.mp (mem_filter.mp hx2).1).2
        have hci1 : c (phi x1).1 ≠ col := by have := hc ei1p; omega
        have hcj1 : c (phi x1).2 ≠ col := by have := hc ej1q; omega
        have hci2 : c (phi x2).1 ≠ col := by have := hc ei2p; omega
        have hcj2 : c (phi x2).2 ≠ col := by have := hc ej2q; omega
        -- Build C₈: p - i1 - x1 - j1 - q - j2 - x2 - i2 - p!
        have hnd : [(phi x1).1, x1, (phi x1).2, q, (phi x2).2, x2, (phi x2).1, p].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            not_or, not_false_eq_true, and_true, or_false]
          refine ⟨⟨fun h => hci1 ((congrArg c h).trans hcx1), hi1j1, fun h => hci1 ((congrArg c h).trans hcq), hi1j2,
            fun h => hci1 ((congrArg c h).trans hcx2), hi12, fun h => hci1 ((congrArg c h).trans hcp)⟩,
            ⟨fun h => hcj1 ((congrArg c h.symm).trans hcx1), hx1q, fun h => hcj2 ((congrArg c h.symm).trans hcx1), h12,
              fun h => hci2 ((congrArg c h.symm).trans hcx1), hx1p⟩,
            ⟨fun h => hcj1 ((congrArg c h).trans hcq), hj12, fun h => hcj1 ((congrArg c h).trans hcx2), hj1i2,
              fun h => hcj1 ((congrArg c h).trans hcp)⟩,
            ⟨fun h => hcj2 ((congrArg c h.symm).trans hcq), hx2q.symm, fun h => hci2 ((congrArg c h.symm).trans hcq),
              hpq_ne.symm⟩,
            ⟨fun h => hcj2 ((congrArg c h).trans hcx2), hi2j2.symm, fun h => hcj2 ((congrArg c h).trans hcp)⟩,
            ⟨fun h => hci2 ((congrArg c h.symm).trans hcx2), hx2p⟩, fun h => hci2 ((congrArg c h).trans hcp)⟩
        exact no8 (cycle8 hnd ei1p.symm ex1i1.symm ex1j1 ej1q ej2q.symm ex2j2.symm ex2i2 ei2p)
    -- Double count pairs (x, pq) ∈ S × S.offDiag with pq ∈ P x.
    have hleft : ∑ x ∈ S, (S.offDiag.filter fun pq => pq ∈ P x).card = 108 * S.card := by
      have hterm : ∀ x ∈ S, (S.offDiag.filter fun pq => pq ∈ P x).card = 108 := by
        intro x hx
        have hfeq : S.offDiag.filter (fun pq => pq ∈ P x) = P x := by
          ext pq; simp only [mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hP_sub x hx h, h⟩⟩
        rw [hfeq, hP_card x hx]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ x ∈ S, (S.offDiag.filter fun pq => pq ∈ P x).card =
        ∑ pq ∈ S.offDiag, (S.filter fun x => pq ∈ P x).card := by
      simp only [card_filter]; exact sum_comm
    have hright : ∑ pq ∈ S.offDiag, (S.filter fun x => pq ∈ P x).card ≤ 6 * S.offDiag.card := by
      calc ∑ pq ∈ S.offDiag, (S.filter fun x => pq ∈ P x).card
          ≤ ∑ _pq ∈ S.offDiag, 6 := sum_le_sum hmid_le6
        _ = 6 * S.offDiag.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hbound : 108 * S.card ≤ 6 * (S.card * S.card - S.card) := by
      rw [offDiag_card] at hright; omega
    have hdiv : 18 * S.card ≤ S.card * S.card - S.card := by omega
    have hmul : 19 * S.card ≤ S.card * S.card := by omega
    have hge19 : 19 ≤ S.card := by nlinarith
    exact hge19
  have h38 : 38 ≤ Fintype.card V := by
    have h0 := h19_side 0; have h1 := h19_side 1; omega
  -- Step 3: Diameter ≥ 4 from every vertex x (at most 1 + 12 = 13 < 19 same-colour vertices within dist ≤ 3).
  have hdist4 : ∀ x : V, ∃ w : V, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length := by
    intro x
    let Ball2 : Finset V := insert x ((G.neighborFinset x).biUnion fun u => (G.neighborFinset u).erase x)
    have hBall2_le : Ball2.card ≤ 13 := by
      have hbi : ((G.neighborFinset x).biUnion fun u => (G.neighborFinset u).erase x).card ≤ 12 := by
        calc ((G.neighborFinset x).biUnion fun u => (G.neighborFinset u).erase x).card
            ≤ ∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card := card_biUnion_le
          _ = ∑ _u ∈ G.neighborFinset x, 3 := by
            apply sum_congr rfl; intro u hu
            have hxu : G.Adj x u := (G.mem_neighborFinset _ _).1 hu
            rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hxu.symm),
              card_neighborFinset_eq_degree, h4 u]
          _ = 12 := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, h4 x]
      exact (card_insert_le _ _).trans (by omega)
    have hex_far : ∃ w : V, c w = c x ∧ w ∉ Ball2 := by
      by_contra hnone; push Not at hnone
      have hsub : (univ.filter fun z => c z = c x) ⊆ Ball2 := fun z hz => hnone z (mem_filter.mp hz).2
      have := card_le_card hsub; have := h19_side (c x); omega
    obtain ⟨w, hcw, hw_not⟩ := hex_far
    refine ⟨w, hcw, fun p => ?_⟩
    by_contra hlt; apply hw_not
    match p with
    | .nil => exact mem_insert_self x _
    | .cons h1 .nil => exact (hc h1 hcw.symm).elim
    | .cons h1 (.cons h2 .nil) =>
      by_cases hwx : w = x
      · rw [hwx]; exact mem_insert_self x _
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).2 h1,
          mem_erase.mpr ⟨hwx, (G.mem_neighborFinset _ _).2 h2⟩⟩)
    | .cons h1 (.cons h2 (.cons h3 .nil)) =>
      have c1 := hc h1; have c2 := hc h2; have c3 := hc h3; omega
    | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
      simp only [Walk.length_cons] at hlt; omega
  -- Step 4: Exact girth-10 Moore bound 121 ≤ |W_i| and 242 ≤ |W| when 6-cycles are absent!
  have hg10 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      (∀ i : Fin 2, 121 ≤ (univ.filter fun v => c v = i).card) ∧ 242 ≤ Fintype.card V := by
    intro no6
    have h121 : ∀ i : Fin 2, 121 ≤ (univ.filter fun v => c v = i).card := by
      intro i
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := h19_side i; omega :
        0 < (univ.filter fun v => c v = i).card)
      have hcx : c x = i := (mem_filter.mp hx).2
      rw [← hcx]
      -- Directly count Moore layers P0 (1), P2 (12), P4 (108) from x!
      let P2 := (G.neighborFinset x).sigma fun u => (G.neighborFinset u).erase x
      let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
      let P4 := P3.sigma fun q => (G.neighborFinset q.2).erase q.1.2
      have erase3 : ∀ {a b : V}, G.Adj a b → ((G.neighborFinset a).erase b).card = 3 := by
        intro a b hab
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab), card_neighborFinset_eq_degree, h4 a]
      have cP2 : P2.card = 12 := by
        rw [show P2.card = ∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card from card_sigma _ _]
        rw [sum_congr rfl (fun u hu => erase3 ((G.mem_neighborFinset _ _).1 hu).symm),
          sum_const, smul_eq_mul, card_neighborFinset_eq_degree, h4 x]
      have cP3 : P3.card = 36 := by
        rw [show P3.card = ∑ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card from card_sigma _ _]
        rw [sum_congr rfl (fun p hp => by
          simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
          exact erase3 hp.2.2.symm), sum_const, smul_eq_mul, cP2]
      have cP4 : P4.card = 108 := by
        rw [show P4.card = ∑ q ∈ P3, ((G.neighborFinset q.2).erase q.1.2).card from card_sigma _ _]
        rw [sum_congr rfl (fun q hq => by
          simp only [P3, P2, mem_sigma, mem_neighborFinset, mem_erase] at hq
          exact erase3 hq.2.2.symm), sum_const, smul_eq_mul, cP3]
      have hml : 1 + P2.card + P4.card ≤ (univ.filter fun z => c z = c x).card :=
        W2GirthTen.moore_layers (G := G) hc no4 no6 no8 x
      omega
    have h0 := h121 0; have h1 := h121 1
    exact ⟨h121, by omega⟩
  exact ⟨heq, h19_side, h38, hdist4, hg10⟩

/-- Triangle-free 4-regular bounds:
1. With diameter `≥ 3` (and `no3`, `no4`), `18 ≤ |V|` (eliminating the 17-vertex Moore bound).
2. With girth `≥ 7` (`no5`, `no6`), `1 + 4 + 12 + 36 = 53 ≤ |V|` (exact girth-7 Moore bound). -/
theorem tri_free_quartic_bounds [Fintype V] [DecidableRel G.Adj]
    (h4 : ∀ x, G.degree x = 4)
    (no3 : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam3 : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) :
    18 ≤ Fintype.card V ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 5 ∨ w.length = 6)) →
      53 ≤ Fintype.card V) := by
  classical
  obtain ⟨u, v, huv⟩ := diam3
  have erase3 : ∀ {a b : V}, G.Adj a b → ((G.neighborFinset a).erase b).card = 3 := by
    intro a b hab
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab), card_neighborFinset_eq_degree, h4 a]
  let A0 : Finset V := {u}
  let A1 : Finset V := G.neighborFinset u
  let P2 := A1.sigma fun a => (G.neighborFinset a).erase u
  let f2 : (Σ _a : V, V) → V := fun p => p.2
  have inj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨a1, y1⟩ h1 ⟨a2, y2⟩ h2 eq
    change y1 = y2 at eq; subst eq
    simp only [P2, A1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    by_contra hne
    have ha12 : a1 ≠ a2 := fun eq => hne (by subst eq; rfl)
    exact no4 (cycle4 h1.1.ne h1.2.1.symm h2.1.ne h1.2.2.ne ha12 h2.2.2.ne.symm
      h1.1 h1.2.2 h2.2.2.symm h2.1.symm)
  let A2 : Finset V := P2.image f2
  have cA0 : A0.card = 1 := card_singleton u
  have cA1 : A1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 u]
  have cP2 : P2.card = 12 := by
    rw [card_sigma]
    rw [sum_congr rfl (fun a ha => erase3 ((G.mem_neighborFinset _ _).1 ha).symm),
      sum_const, smul_eq_mul, cA1]
  have cA2 : A2.card = 12 := by rw [card_image_of_injOn inj2, cP2]
  have d01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    have : z = u := by simpa [A0] using hz0
    subst this; exact (G.mem_neighborFinset _ _).1 hz1 |>.ne rfl
  have d02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]; intro z hz0 hz2
    have hzu : z = u := by simpa [A0] using hz0
    obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy
    simp only [P2, mem_sigma, mem_erase] at hp
    exact hp.2.1 (hy.trans hzu)
  have d12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp hz2
    change y = z at hy; subst hy
    simp only [P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp hz1
    exact no3 ⟨u, a, y, hp.1, hp.2.2, hz1.symm⟩
  have h18 : 18 ≤ Fintype.card V := by
    have hv_not : v ∉ A0 ∪ (A1 ∪ A2) := by
      simp only [mem_union, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; have : v = u := by simpa [A0] using h
        subst this; have := huv .nil; simp at this
      · intro h; have := huv (.cons ((G.mem_neighborFinset _ _).1 h) .nil); simp at this
      · intro h
        obtain ⟨⟨a, y⟩, hp, hy⟩ := mem_image.mp h
        change y = v at hy; subst hy
        simp only [P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp
        have := huv (.cons hp.1 (.cons hp.2.2 .nil)); simp at this
    have hcard := Finset.card_le_card (show insert v (A0 ∪ (A1 ∪ A2)) ⊆ univ from subset_univ _)
    rw [card_univ, card_insert_of_notMem hv_not,
      card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d01, d02⟩),
      card_union_of_disjoint d12, cA0, cA1, cA2] at hcard
    omega
  refine ⟨h18, ?_⟩
  intro no56
  have no5 : ¬ ∃ (z : V) (w : G.Walk z z), w.IsCycle ∧ w.length = 5 :=
    fun ⟨z, w, hw, hl⟩ => no56 ⟨z, w, hw, Or.inl hl⟩
  have no6 : ¬ ∃ (z : V) (w : G.Walk z z), w.IsCycle ∧ w.length = 6 :=
    fun ⟨z, w, hw, hl⟩ => no56 ⟨z, w, hw, Or.inr hl⟩
  let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
  let f3 : (Σ _p : (Σ _a : V, V), V) → V := fun q => q.2
  have cP3 : P3.card = 36 := by
    rw [show P3.card = ∑ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card from card_sigma _ _]
    rw [sum_congr rfl (fun p hp => by
      simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
      exact erase3 hp.2.2.symm), sum_const, smul_eq_mul, cP2]
  have inj3 : Set.InjOn f3 (P3 : Set _) := by
    rintro ⟨⟨a1, b1⟩, z1⟩ h1 ⟨⟨a2, b2⟩, z2⟩ h2 eq
    change z1 = z2 at eq; subst eq
    simp only [P3, P2, A1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    obtain ⟨⟨ea1, hb1u, eb1⟩, hz1a1, ez1⟩ := h1
    obtain ⟨⟨ea2, hb2u, eb2⟩, hz1a2, ez2⟩ := h2
    have ha12 : a1 = a2 := by
      by_contra hne_a
      have hb12 : b1 ≠ b2 := fun eq => hne_a (by
        subst eq
        by_contra hne_a'
        exact no4 (cycle4 ea1.ne hb1u.symm ea2.ne eb1.ne hne_a' eb2.ne.symm ea1 eb1 eb2.symm ea2.symm))
      have hb1a2 : b1 ≠ a2 := fun eq => no3 ⟨u, a1, a2, ea1, eq ▸ eb1, ea2.symm⟩
      have hb2a1 : b2 ≠ a1 := fun eq => no3 ⟨u, a2, a1, ea2, eq ▸ eb2, ea1.symm⟩
      have hzu : z1 ≠ u := fun eq => no3 ⟨u, a1, b1, ea1, eb1, eq ▸ ez1⟩
      have hnd : [a1, b1, z1, b2, a2, u].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨eb1.ne, hz1a1.symm, hb2a1.symm, hne_a, ea1.ne.symm⟩,
          ⟨ez1.ne, hb12, hb1a2, hb1u⟩, ⟨ez2.ne.symm, hz1a2, hzu⟩, ⟨eb2.ne.symm, hb2u⟩, ea2.ne.symm⟩
      exact no6 (cycle6 hnd ea1 eb1 ez1 ez2.symm eb2.symm ea2.symm)
    subst ha12
    have hb12 : b1 = b2 := by
      by_contra hne_b
      exact no4 (cycle4 eb1.ne hz1a1.symm eb2.ne ez1.ne hne_b ez2.ne.symm eb1 ez1 ez2.symm eb2.symm)
    subst hb12; rfl
  let A3 : Finset V := P3.image f3
  have cA3 : A3.card = 36 := by rw [card_image_of_injOn inj3, cP3]
  have d03 : Disjoint A0 A3 := by
    rw [Finset.disjoint_left]; intro z hz0 hz3
    have hzu : z = u := by simpa [A0] using hz0
    obtain ⟨⟨⟨a, b⟩, y⟩, hp, hy⟩ := mem_image.mp hz3
    change y = z at hy; have hyu : y = u := hy.trans hzu
    simp only [P3, P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp
    exact no3 ⟨u, a, b, hp.1.1, hp.1.2.2, hyu ▸ hp.2.2⟩
  have d13 : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]; intro z hz1 hz3
    obtain ⟨⟨⟨a, b⟩, y⟩, hp, hy⟩ := mem_image.mp hz3
    change y = z at hy; subst hy
    simp only [P3, P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp hz1
    exact no4 (cycle4 hp.1.1.ne hp.1.2.1.symm hz1.ne hp.1.2.2.ne hp.2.1.symm hp.2.2.ne
      hp.1.1 hp.1.2.2 hp.2.2 hz1.symm)
  have d23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    obtain ⟨⟨a1, y1⟩, hp1, hy1⟩ := mem_image.mp hz2
    change y1 = z at hy1
    obtain ⟨⟨⟨a2, b2⟩, y2⟩, hp2, hy2⟩ := mem_image.mp hz3
    change y2 = z at hy2
    simp only [P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp1
    simp only [P3, P2, A1, mem_sigma, mem_neighborFinset, mem_erase] at hp2
    obtain ⟨ea1, hy1u, ey1⟩ := hp1
    obtain ⟨⟨ea2, hb2u, eb2⟩, hy2a2, ey2⟩ := hp2
    rw [hy1] at hy1u ey1
    rw [hy2] at hy2a2 ey2
    by_cases ha : a1 = a2
    · subst ha; exact no3 ⟨a1, b2, z, eb2, ey2, ey1.symm⟩
    · have hb2a1 : b2 ≠ a1 := fun eq => no3 ⟨u, a2, a1, ea2, eq ▸ eb2, ea1.symm⟩
      have hnd : [a1, z, b2, a2, u].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false]
        exact ⟨⟨ey1.ne, hb2a1.symm, ha, ea1.ne.symm⟩,
          ⟨ey2.ne.symm, hy2a2, hy1u⟩, ⟨eb2.ne.symm, hb2u⟩, ea2.ne.symm⟩
      exact no5 (cycle5 hnd ea1 ey1 ey2.symm eb2.symm ea2.symm)
  have hcard := Finset.card_le_card (show A0 ∪ (A1 ∪ (A2 ∪ A3)) ⊆ univ from subset_univ _)
  rw [card_univ,
    card_union_of_disjoint (Finset.disjoint_union_right.mpr
      ⟨d01, Finset.disjoint_union_right.mpr ⟨d02, d03⟩⟩),
    card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d12, d13⟩),
    card_union_of_disjoint d23, cA0, cA1, cA2, cA3] at hcard
  omega

end W2QuarticStruct

namespace W2GirthSixDiamFour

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

/-- Sharp girth-6 diameter-4 order lower bound for 4-regular graphs:
any finite 4-regular graph of girth at least 6 (`C₃, C₄, C₅`-free) containing
two vertices `u, v` at distance at least 4 has at least **28** vertices
(pushing the 22-vertex triangle-free diameter-4 bound by +6 via edge counting
between `L₂(u)` and `L₃(u)` coupled with `|L₃(u) ∩ N(v)|`). -/
theorem twenty_eight_of_girth6_diam4 [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h4 : ∀ x : V, G.degree x = 4)
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no5 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hnd2 : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v))
    (hnd3 : ∀ w z : V, ¬ (G.Adj u w ∧ G.Adj w z ∧ G.Adj z v)) :
    28 ≤ Fintype.card V := by
  classical
  let L0 : Finset V := {u}
  let L1 : Finset V := G.neighborFinset u
  let P2 := L1.sigma fun a => (G.neighborFinset a).erase u
  let f2 : (Σ _a : V, V) → V := fun p => p.2
  have hinj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨a1, z1⟩ h1 ⟨a2, z2⟩ h2 heq
    change z1 = z2 at heq; subst heq
    simp only [P2, L1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    by_contra hne
    have ha12 : a1 ≠ a2 := fun eq => hne (by subst eq; rfl)
    exact no4 (cycle4 (G.ne_of_adj h1.1) h1.2.1.symm (G.ne_of_adj h2.1)
      (G.ne_of_adj h1.2.2) ha12 (G.ne_of_adj h2.2.2).symm h1.1 h1.2.2 h2.2.2.symm h2.1.symm)
  let L2 : Finset V := P2.image f2
  have hL1_card : L1.card = 4 := by rw [card_neighborFinset_eq_degree, h4 u]
  have hL2_card : L2.card = 12 := by
    rw [card_image_of_injOn hinj2, card_sigma]
    have hterm : ∀ a ∈ L1, ((G.neighborFinset a).erase u).card = 3 := by
      intro a ha
      have hua : G.Adj u a := (mem_neighborFinset G u a).1 ha
      rw [card_erase_of_mem ((mem_neighborFinset G a u).2 hua.symm), card_neighborFinset_eq_degree, h4 a]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hL1_card]
  have h01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_singleton_left, mem_neighborFinset]; exact G.loopless.irrefl u
  have h02 : Disjoint L0 L2 := by
    rw [Finset.disjoint_singleton_left]; intro h
    obtain ⟨⟨a, z⟩, hm, rfl⟩ := mem_image.mp h
    simp only [P2, mem_sigma, mem_erase] at hm; exact hm.2.1 rfl
  have h12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨⟨a, z⟩, hm, rfl⟩ := mem_image.mp hy2
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    exact htf u a z hm.1 hm.2.2 ((mem_neighborFinset G u z).1 hy1).symm
  let L3 : Finset V := univ.filter fun w => w ∉ L0 ∧ w ∉ L1 ∧ w ∉ L2 ∧ ∃ z ∈ L2, G.Adj z w
  have hL2_to_L3 : ∀ z ∈ L2, 3 ≤ (L3.filter (G.Adj z)).card := by
    intro z hz
    obtain ⟨⟨a, z'⟩, hm, rfl⟩ := mem_image.mp hz
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    obtain ⟨hua, hzu, haz⟩ := hm
    have hsub : (G.neighborFinset z').erase a ⊆ L3.filter (G.Adj z') := by
      intro w hw
      obtain ⟨hwa, hzw⟩ := mem_erase.mp hw
      have hzw' : G.Adj z' w := (mem_neighborFinset G z' w).1 hzw
      rw [mem_filter]
      refine ⟨mem_filter.mpr ⟨mem_univ w, ?_, ?_, ?_, z', hz, hzw'⟩, hzw'⟩
      · intro hw0
        rw [mem_singleton.mp hw0] at hzw'
        exact htf u a z' hua haz hzw'
      · intro hw1
        have huw : G.Adj u w := (mem_neighborFinset G u w).1 hw1
        exact no4 (cycle4 (G.ne_of_adj hua) hzu.symm (G.ne_of_adj huw)
          (G.ne_of_adj haz) hwa.symm (G.ne_of_adj hzw') hua haz hzw' huw.symm)
      · intro hw2
        obtain ⟨⟨a', w'⟩, hm', heq⟩ := mem_image.mp hw2
        change w' = w at heq; subst heq
        simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm'
        obtain ⟨hua', hwu, ha'w⟩ := hm'
        by_cases haa' : a = a'
        · subst haa'; exact htf a z' w' haz hzw' ha'w.symm
        · have ha_ne_w : a ≠ w' := fun eq => Finset.disjoint_left.mp h12
            ((mem_neighborFinset G u a).2 hua) (eq ▸ hw2)
          have hz_ne_a' : z' ≠ a' := fun eq => Finset.disjoint_left.mp h12
            ((mem_neighborFinset G u a').2 hua') (eq ▸ hz)
          have hnd : [a, z', w', a', u].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
              not_or, not_false_eq_true, and_true, or_false]
            exact ⟨⟨G.ne_of_adj haz, ha_ne_w, haa', (G.ne_of_adj hua).symm⟩,
              ⟨G.ne_of_adj hzw', hz_ne_a', hzu⟩,
              ⟨(G.ne_of_adj ha'w).symm, hwu⟩, (G.ne_of_adj hua').symm⟩
          exact no5 (cycle5 hnd hua haz hzw' ha'w.symm hua'.symm)
    have hcard3 : ((G.neighborFinset z').erase a).card = 3 := by
      rw [card_erase_of_mem ((mem_neighborFinset G z' a).2 haz.symm), card_neighborFinset_eq_degree, h4 z']
    have := card_le_card hsub
    change 3 ≤ (L3.filter (G.Adj z')).card
    omega
  have hdouble : 36 ≤ ∑ w ∈ L3, (L2.filter (G.Adj w)).card := by
    have h1 : 36 ≤ ∑ z ∈ L2, (L3.filter (G.Adj z)).card := by
      calc 36 = L2.card * 3 := by rw [hL2_card]
        _ = ∑ _z ∈ L2, 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ L2, (L3.filter (G.Adj z)).card := Finset.sum_le_sum hL2_to_L3
    have h2 : ∑ z ∈ L2, (L3.filter (G.Adj z)).card = ∑ w ∈ L3, (L2.filter (G.Adj w)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      apply Finset.sum_congr rfl; intro z _
      by_cases h : G.Adj z w
      · simp [h, h.symm]
      · have h' : ¬ G.Adj w z := fun e => h e.symm
        simp [h, h']
    omega
  -- v lies outside L0 ∪ L1 ∪ L2 ∪ L3; split N(v) into K = L3 ∩ N(v) and M = N(v) \ L3.
  have hv_not_L0 : v ∉ L0 := by simp [L0, huv.symm]
  have hv_not_L1 : v ∉ L1 := by rw [mem_neighborFinset]; exact hnadj
  have hv_not_L2 : v ∉ L2 := by
    intro hv2
    obtain ⟨⟨a, z⟩, hm, heq⟩ := mem_image.mp hv2
    change z = v at heq; subst heq
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    exact hnd2 a ⟨hm.1, hm.2.2⟩
  have hv_not_L3 : v ∉ L3 := by
    intro hv3
    obtain ⟨_, _, _, _, z, hz2, hzv⟩ := mem_filter.mp hv3
    obtain ⟨⟨a, z'⟩, hm, rfl⟩ := mem_image.mp hz2
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    exact hnd3 a z' ⟨hm.1, hm.2.2, hzv⟩
  let K : Finset V := L3 ∩ G.neighborFinset v
  let M : Finset V := (G.neighborFinset v) \ L3
  have hKM_sum : K.card + M.card = 4 := by
    have h1 := card_sdiff_add_card_inter (G.neighborFinset v) L3
    have hinter_comm : G.neighborFinset v ∩ L3 = K := Finset.inter_comm _ _
    rw [hinter_comm, card_neighborFinset_eq_degree, h4 v] at h1
    change M.card + K.card = 4 at h1
    omega
  have hK_le4 : K.card ≤ 4 := by omega
  have hK_sub_L3 : K ⊆ L3 := Finset.inter_subset_left
  have hL3_sum_ub : ∑ w ∈ L3, (L2.filter (G.Adj w)).card ≤ 4 * L3.card - K.card := by
    have hsplit : ∑ w ∈ L3, (L2.filter (G.Adj w)).card =
        ∑ w ∈ K, (L2.filter (G.Adj w)).card + ∑ w ∈ L3 \ K, (L2.filter (G.Adj w)).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hK_sub_L3]
    have hK_ub : ∑ w ∈ K, (L2.filter (G.Adj w)).card ≤ 3 * K.card := by
      calc ∑ w ∈ K, (L2.filter (G.Adj w)).card
          ≤ ∑ w ∈ K, ((G.neighborFinset w).erase v).card := by
            apply Finset.sum_le_sum; intro w hw
            apply Finset.card_le_card; intro z hz
            obtain ⟨hz2, hwz⟩ := mem_filter.mp hz
            exact mem_erase.mpr ⟨fun eq => hv_not_L2 (eq ▸ hz2), (mem_neighborFinset G w z).2 hwz⟩
        _ = ∑ _w ∈ K, 3 := by
            apply Finset.sum_congr rfl; intro w hw
            have hvw : G.Adj v w := (mem_neighborFinset G v w).1 (Finset.mem_inter.mp hw).2
            rw [card_erase_of_mem ((mem_neighborFinset G w v).2 hvw.symm),
              card_neighborFinset_eq_degree, h4 w]
        _ = 3 * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hRem_ub : ∑ w ∈ L3 \ K, (L2.filter (G.Adj w)).card ≤ 4 * (L3 \ K).card := by
      calc ∑ w ∈ L3 \ K, (L2.filter (G.Adj w)).card
          ≤ ∑ w ∈ L3 \ K, (G.neighborFinset w).card := by
            apply Finset.sum_le_sum; intro w _
            apply Finset.card_le_card; intro z hz
            exact (mem_neighborFinset G w z).2 (mem_filter.mp hz).2
        _ = ∑ _w ∈ L3 \ K, 4 := by
            apply Finset.sum_congr rfl; intro w _
            rw [card_neighborFinset_eq_degree, h4 w]
        _ = 4 * (L3 \ K).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hdiff_card : (L3 \ K).card + K.card = L3.card := card_sdiff_add_card_eq_card hK_sub_L3
    omega
  -- Pairwise disjointness of L0, L1, L2, L3, {v}, M
  have h03 : Disjoint L0 L3 := by
    rw [Finset.disjoint_left]; intro x hx0 hx3; exact (mem_filter.mp hx3).2.1 hx0
  have h13 : Disjoint L1 L3 := by
    rw [Finset.disjoint_left]; intro x hx1 hx3; exact (mem_filter.mp hx3).2.2.1 hx1
  have h23 : Disjoint L2 L3 := by
    rw [Finset.disjoint_left]; intro x hx2 hx3; exact (mem_filter.mp hx3).2.2.2.1 hx2
  have hM_disj_0 : Disjoint M L0 := by
    rw [Finset.disjoint_singleton_right]; intro hm
    exact hnadj ((mem_neighborFinset G v u).1 (mem_sdiff.mp hm).1).symm
  have hM_disj_1 : Disjoint M L1 := by
    rw [Finset.disjoint_left]; intro x hxM hx1
    exact hnd2 x ⟨(mem_neighborFinset G u x).1 hx1, ((mem_neighborFinset G v x).1 (mem_sdiff.mp hxM).1).symm⟩
  have hM_disj_2 : Disjoint M L2 := by
    rw [Finset.disjoint_left]; intro x hxM hx2
    obtain ⟨⟨a, z⟩, hm, heq⟩ := mem_image.mp hx2
    change z = x at heq; subst heq
    simp only [P2, L1, mem_sigma, mem_neighborFinset, mem_erase] at hm
    exact hnd3 a z ⟨hm.1, hm.2.2, ((mem_neighborFinset G v z).1 (mem_sdiff.mp hxM).1).symm⟩
  have hM_disj_3 : Disjoint M L3 := Finset.sdiff_disjoint
  have hv_not_M : v ∉ M := by
    intro h; exact G.loopless.irrefl v ((mem_neighborFinset G v v).1 (mem_sdiff.mp h).1)
  let U4 : Finset V := L0 ∪ L1 ∪ L2 ∪ L3
  have hU4_card : U4.card = 17 + L3.card := by
    have c01 : (L0 ∪ L1).card = 5 := by rw [card_union_of_disjoint h01, card_singleton, hL1_card]
    have c012 : (L0 ∪ L1 ∪ L2).card = 17 := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩), c01, hL2_card]
    rw [show U4 = L0 ∪ L1 ∪ L2 ∪ L3 from rfl,
      card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩), c012]
  have hv_not_U4 : v ∉ U4 := by
    simp [U4, hv_not_L0, hv_not_L1, hv_not_L2, hv_not_L3]
  have hM_disj_U4 : Disjoint M U4 :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hM_disj_0, hM_disj_1⟩, hM_disj_2⟩, hM_disj_3⟩
  have hM_disj_vU4 : Disjoint M (insert v U4) :=
    Finset.disjoint_insert_right.mpr ⟨hv_not_M, hM_disj_U4⟩
  have htot : 18 + L3.card + M.card ≤ Fintype.card V := by
    have hcard_all : (M ∪ insert v U4).card = M.card + (1 + (17 + L3.card)) := by
      rw [card_union_of_disjoint hM_disj_vU4, card_insert_of_notMem hv_not_U4, hU4_card]; omega
    have hle := Finset.card_le_univ (M ∪ insert v U4)
    omega
  omega

end W2GirthSixDiamFour

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R2

open SimpleGraph Finset

private theorem even_hole_of_bipartite {V : Type*} {G : SimpleGraph V}
    {c : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    {k : ℕ} {f : Fin k → V} (hk5 : 5 ≤ k)
    (hadj : ∀ i j : Fin k, G.Adj (f i) (f j) ↔
      (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) :
    6 ≤ k ∧ Even k := by
  have hcol : ∀ t : ℕ, (ht : t < k) →
      (t % 2 = 0 → c (f ⟨t, ht⟩) = c (f ⟨0, by omega⟩)) ∧
      (t % 2 = 1 → c (f ⟨t, ht⟩) ≠ c (f ⟨0, by omega⟩)) := by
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
        have := (c (f ⟨m, by omega⟩)).isLt
        have := (c (f ⟨m + 1, hm⟩)).isLt
        have := (c (f ⟨0, by omega⟩)).isLt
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

/-- Connected bridgeless bipartite 4-regular branch (avoiding 4- and 8-cycles,
no free non-adjacent involution): equal colour classes `19 ≤ |W_i|` and
`38 ≤ |W|` (pushing the 22-vertex bound by +16 via `intersecting_pairs_le_six`),
diameter at least 4 from every vertex, even induced hole `≥ 6`, explicit
induced `P₅`, exact girth-10 Moore bounds `121 ≤ |W_i|` and `242 ≤ |W|` when
6-cycles are absent, and target lifted to `4 ≤ k`. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (c : W → Fin 2),
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) →
    (univ.filter fun v => c v = 0).card = (univ.filter fun v => c v = 1).card →
    (∀ i : Fin 2, 19 ≤ (univ.filter fun v => c v = i).card) →
    38 ≤ Fintype.card W →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    (∀ x : W, ∃ w : W, c w = c x ∧ ∀ p : H.Walk x w, 4 ≤ p.length) →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    (∃ (k : ℕ) (f : Fin k → W),
      6 ≤ k ∧ Even k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : W,
      [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ((¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 6) →
      (∀ i : Fin 2, 121 ≤ (univ.filter fun v => c v = i).card) ∧ 242 ≤ Fintype.card W) →
    ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless non-bipartite 4-regular branch of girth exactly 5
(contains a 5-cycle, triangle/4/8-free, diameter `≥ 4`, `22 ≤ |W|`, no free
non-adjacent involution): explicit induced hole `≥ 5`, explicit induced `P₅`,
and target lifted to `4 ≤ k`. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    ¬ H.IsBipartite →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    (∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5) →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ (∀ w, ¬ (H.Adj u w ∧ H.Adj w v)) ∧
      (∀ w z, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v))) →
    22 ≤ Fintype.card W →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    (∃ (k : ℕ) (f : Fin k → W),
      5 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : W,
      [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless non-bipartite 4-regular branch of girth at least 6
(no 3-, 4-, 5-, or 8-cycles, diameter `≥ 4`, no free non-adjacent involution):
sharp girth-6 diameter-4 order bound `28 ≤ |W|` (pushing `22` to `28`), exact
girth-7 Moore bound `53 ≤ |W|` when 6-cycles are also absent, explicit induced
hole `≥ 5`, explicit induced `P₅`, and target lifted to `4 ≤ k`. -/
def H3 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    ¬ H.IsBipartite →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 5 ∨ w.length = 8)) →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ (∀ w, ¬ (H.Adj u w ∧ H.Adj w v)) ∧
      (∀ w z, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v))) →
    28 ≤ Fintype.card W →
    ((¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 6) → 53 ≤ Fintype.card W) →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    (∃ (k : ℕ) (f : Fin k → W),
      5 ≤ k ∧ Function.Injective f ∧
      ∀ i j : Fin k, H.Adj (f i) (f j) ↔ (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
    (∃ v0 v1 v2 v3 v4 : W,
      [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1.H1 := by
  intro bip g5 g6 W H _ _ hconn h4 hbr htf hc4 hno8 hdiam4 h22 hnoinv
  classical
  have : Nonempty W := hconn.nonempty
  have hdeg3 : ∀ v : W, 3 ≤ H.degree v := fun v => by have := h4 v; omega
  have no4 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 4 :=
    W2QuarticStruct.no_cycle4_of_quad hc4
  have no8 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 8 :=
    fun ⟨v, w, hw, hl⟩ => hno8 (W2QuarticStruct.copy_of_isCycle (by decide) w hw hl)
  have no48 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 8) := by
    rintro ⟨v, w, hw, hl | hl⟩
    · exact no4 ⟨v, w, hw, hl⟩
    · exact no8 ⟨v, w, hw, hl⟩
  have hhole5 := W2HoleP5.exists_hole_ge_five (G := H) hdeg3 no4
  have hp5 : ∃ v0 v1 v2 v3 v4 : W,
      [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4 := by
    by_contra hnp5
    exact no4 (W2HoleP5.c4_of_p5_free (G := H) hdeg3 hnp5)
  by_cases hbip : H.IsBipartite
  · obtain ⟨col⟩ := hbip
    let c : W → Fin 2 := col
    have hc : ∀ ⦃u v : W⦄, H.Adj u v → c u ≠ c v := fun _ _ e => col.valid e
    obtain ⟨heq, h19, h38, hdist4, hg10⟩ :=
      W2QuarticStruct.bipartite_quartic_bounds (G := H) h4 c hc no4 no8
    obtain ⟨k0, f0, hk05, hf0inj, hf0adj⟩ := hhole5
    obtain ⟨hk06, hk0ev⟩ := even_hole_of_bipartite (G := H) hc hk05 hf0adj
    obtain ⟨k, hk, hcopy⟩ :=
      bip W H c hconn h4 hbr hc4 hc heq h19 h38 no48 hdist4 hnoinv
        ⟨k0, f0, hk06, hk0ev, hf0inj, hf0adj⟩ hp5 hg10
    exact ⟨k, by omega, hcopy⟩
  · by_cases h5 : ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 5
    · obtain ⟨k, hk, hcopy⟩ :=
        g5 W H hconn h4 hbr hbip htf hc4 no48 h5 hdiam4 h22 hnoinv hhole5 hp5
      exact ⟨k, by omega, hcopy⟩
    · have no458 : ¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ (w.length = 4 ∨ w.length = 5 ∨ w.length = 8) := by
        rintro ⟨v, w, hw, hl | hl | hl⟩
        · exact no4 ⟨v, w, hw, hl⟩
        · exact h5 ⟨v, w, hw, hl⟩
        · exact no8 ⟨v, w, hw, hl⟩
      obtain ⟨u, v, huv, hnadj, hnd2, hnd3⟩ := hdiam4
      have h28 := W2GirthSixDiamFour.twenty_eight_of_girth6_diam4 h4 htf no4 h5 huv hnadj hnd2 hnd3
      have hdiam3 : ∃ a b : W, ∀ p : H.Walk a b, 3 ≤ p.length := by
        refine ⟨u, v, fun p => ?_⟩
        match p with
        | .nil => exact (huv rfl).elim
        | .cons e1 .nil => exact (hnadj e1).elim
        | .cons e1 (.cons e2 .nil) => exact (hnd2 _ ⟨e1, e2⟩).elim
        | .cons _ (.cons _ (.cons _ _)) => simp
      have htf' : ¬ ∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a :=
        fun ⟨a, b, c, h1, h2, h3⟩ => htf a b c h1 h2 h3
      have h53 : (¬ ∃ (v : W) (w : H.Walk v v), w.IsCycle ∧ w.length = 6) → 53 ≤ Fintype.card W := by
        intro no6
        refine (W2QuarticStruct.tri_free_quartic_bounds h4 htf' no4 hdiam3).2 ?_
        rintro ⟨v', w', hw', hl' | hl'⟩
        · exact h5 ⟨v', w', hw', hl'⟩
        · exact no6 ⟨v', w', hw', hl'⟩
      obtain ⟨k, hk, hcopy⟩ :=
        g6 W H hconn h4 hbr hbip htf hc4 no458 ⟨u, v, huv, hnadj, hnd2, hnd3⟩ h28 h53 hnoinv hhole5 hp5
      exact ⟨k, by omega, hcopy⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R2
