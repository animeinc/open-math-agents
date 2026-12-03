import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! Girth stratification, C16 split, and pure Moore depth-4 bound (46 <= |V| for girth >= 9)
    reducing Erdos64.erdos_64.R1.H1.R1.H1.R2.H1.R1.H2.
    Credit: @animeinc -/


/- Pure Moore depth-4 lower bound: every finite cubic graph with no cycle of length
    in [3, 8] has at least 46 vertices (1 + 3 + 6 + 12 + 24). -/

namespace W3Moore

open SimpleGraph Finset

private theorem no_backtrack_nodup {V : Type*} {G : SimpleGraph V}
    (noShort : ∀ l : List V, 3 ≤ l.length → l.length ≤ 8 → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False) :
    ∀ (l : List V), l.length ≤ 5 → l.IsChain G.Adj →
      (∀ (a b c : V) (pre suf : List V), l = pre ++ a :: b :: c :: suf → a ≠ c) →
      l.Nodup
  | [] => fun _ _ _ => List.nodup_nil
  | x :: xs => fun hlen hch hnb => by
      have hxs_ch : xs.IsChain G.Adj := List.IsChain.tail hch
      have hxs_nb : ∀ (a b c : V) (pre suf : List V), xs = pre ++ a :: b :: c :: suf → a ≠ c :=
        fun a b c pre suf heq => hnb a b c (x :: pre) suf (by simp [heq])
      have hxs_nd : xs.Nodup := no_backtrack_nodup noShort xs (by simp at hlen; omega) hxs_ch hxs_nb
      rw [List.nodup_cons]
      refine ⟨?_, hxs_nd⟩
      intro hx
      -- Find x in xs: split xs = pre ++ x :: suf
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hx
      cases pre with
      | nil =>
        -- x :: x :: suf contradicts G.loopless
        simp only [List.nil_append] at hch
        exact G.irrefl (List.isChain_cons_cons.mp hch).1
      | cons y rest =>
        cases rest with
        | nil =>
          -- x :: y :: x :: suf contradicts hnb
          exact hnb x y x [] suf rfl rfl
        | cons z rest' =>
          -- cycle is x :: y :: z :: rest' (length 3 or 4, <= 4)
          let cyc := x :: y :: z :: rest'
          have hcyc_len1 : 3 ≤ cyc.length := by simp [cyc]
          have hcyc_len2 : cyc.length ≤ 8 := by simp [cyc] at *; omega
          have hcyc_nd : cyc.Nodup := by
            have hsub : (y :: z :: rest' ++ [x]).Nodup := by
              have := hxs_nd
              have hpre : (y :: z :: rest' ++ x :: suf).Nodup := by simpa using this
              exact hpre.sublist (by simp)
            have hxn : x ∉ y :: z :: rest' := by
              rw [List.nodup_append] at hsub
              intro hm
              exact hsub.2.2 x hm x (by simp) rfl
            have hynd : (y :: z :: rest').Nodup := by
              have hpre : (y :: z :: rest' ++ x :: suf).Nodup := by simpa using hxs_nd
              exact hpre.sublist (List.sublist_append_left ..)
            exact List.nodup_cons.mpr ⟨hxn, hynd⟩
          have hcyc_ch : cyc.IsChain G.Adj := by
            have : (cyc ++ x :: suf).IsChain G.Adj := by simpa [cyc] using hch
            exact List.IsChain.left_of_append this
          have hcyc_close : ∀ h : cyc ≠ [], G.Adj (cyc.getLast h) (cyc.head h) := by
            intro _
            have h1 : (cyc ++ x :: suf).IsChain G.Adj := by simpa [cyc] using hch
            have hrel := List.IsChain.rel_getLast_head_of_append h1 (by simp [cyc]) (by simp)
            exact hrel
          exact noShort cyc hcyc_len1 hcyc_len2 hcyc_nd hcyc_ch hcyc_close

private theorem first_hit {V : Type*} [DecidableEq V] :
    ∀ (l t : List V), (∃ x ∈ l, x ∈ t) →
      ∃ (pre : List V) (w : V) (suf : List V),
        l = pre ++ w :: suf ∧ w ∈ t ∧ ∀ u ∈ pre, u ∉ t
  | [], _, ⟨_, hm, _⟩ => by cases hm
  | a :: as, t, hex => by
      by_cases ha : a ∈ t
      · exact ⟨[], a, as, rfl, ha, by simp⟩
      · have hex' : ∃ x ∈ as, x ∈ t := by
          rcases hex with ⟨x, hx, hxt⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact (ha hxt).elim
          · exact ⟨x, hmem, hxt⟩
        obtain ⟨pre, w, suf, heq, hwt, hdisj⟩ := first_hit as t hex'
        refine ⟨a :: pre, w, suf, by simp [heq], hwt, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hm
        · exact ha
        · exact hdisj u hm

private theorem two_paths_contradiction {V : Type*} {G : SimpleGraph V}
    (noShort : ∀ l : List V, 3 ≤ l.length → l.length ≤ 8 → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False) :
    ∀ (n : Nat) (p q : List V), p.length + q.length ≤ n →
      (hp : p ≠ []) → (hq : q ≠ []) →
      p.length ≤ 5 → q.length ≤ 5 →
      p.Nodup → q.Nodup →
      p.IsChain G.Adj → q.IsChain G.Adj →
      p.head hp = q.head hq →
      p.getLast hp = q.getLast hq →
      p ≠ q → False
  | 0, p, _, hsum, hp, _, _, _, _, _, _, _, _, _, _ => by
      have : 0 < p.length := List.length_pos_iff.mpr hp
      omega
  | n + 1, p, q, hsum, hp, hq, hpl, hql, hpnd, hqnd, hpch, hqch, hhd, hlt, hne => by
      classical
      cases p with
      | nil => exact (hp rfl).elim
      | cons a ps =>
        cases q with
        | nil => exact (hq rfl).elim
        | cons a' qs =>
          simp only [List.head_cons] at hhd
          subst hhd
          cases ps with
          | nil =>
            cases qs with
            | nil => exact hne rfl
            | cons y qss =>
              -- [a].getLast = (a :: y :: qss).getLast -> a ∈ y :: qss, contradicts q.Nodup!
              simp only [List.getLast_singleton] at hlt
              have hm : (a :: y :: qss).getLast (by simp) ∈ y :: qss := by
                rw [List.getLast_cons (by simp)]
                exact List.getLast_mem _
              rw [← hlt] at hm
              exact (List.nodup_cons.mp hqnd).1 hm
          | cons x pss =>
            cases qs with
            | nil =>
              simp only [List.getLast_singleton] at hlt
              have hm : (a :: x :: pss).getLast (by simp) ∈ x :: pss := by
                rw [List.getLast_cons (by simp)]
                exact List.getLast_mem _
              rw [hlt] at hm
              exact (List.nodup_cons.mp hpnd).1 hm
            | cons y qss =>
              by_cases hxy : x = y
              · subst hxy
                have hne' : x :: pss ≠ x :: qss := fun h => hne (by rw [h])
                have hlt' : (x :: pss).getLast (by simp) = (x :: qss).getLast (by simp) := by
                  simpa [List.getLast_cons] using hlt
                exact two_paths_contradiction noShort n (x :: pss) (x :: qss)
                  (by simp at hsum ⊢; omega) (by simp) (by simp)
                  (by simp at hpl ⊢; omega) (by simp at hql ⊢; omega)
                  (List.nodup_cons.mp hpnd).2 (List.nodup_cons.mp hqnd).2
                  (List.IsChain.tail hpch) (List.IsChain.tail hqch)
                  rfl hlt' hne'
              · -- Diverge immediately at a: x ≠ y!
                -- Find first hit of (x :: pss) in (y :: qss)
                have hex : ∃ w ∈ x :: pss, w ∈ y :: qss := by
                  refine ⟨(x :: pss).getLast (by simp), List.getLast_mem _, ?_⟩
                  have : (x :: pss).getLast (by simp) = (y :: qss).getLast (by simp) := by
                    simpa [List.getLast_cons] using hlt
                  rw [this]
                  exact List.getLast_mem _
                obtain ⟨pre1, w, suf1, hp_eq, hw_in, hdisj⟩ := first_hit (x :: pss) (y :: qss) hex
                obtain ⟨pre2, suf2, hq_eq⟩ := List.append_of_mem hw_in
                -- Cycle: a :: pre1 ++ w :: pre2.reverse
                let seg1 := a :: pre1
                let seg2 := pre2 ++ [w]
                let cyc := seg1 ++ seg2.reverse
                have hseg1_sub : seg1 <+: a :: x :: pss := by
                  refine ⟨w :: suf1, ?_⟩
                  simp [seg1, hp_eq]
                have hseg2_sub : seg2 <+: y :: qss := by
                  refine ⟨suf2, ?_⟩
                  simp [seg2, hq_eq]
                have ha_not_q : a ∉ y :: qss := (List.nodup_cons.mp hqnd).1
                have ha_not_seg2 : a ∉ seg2 := fun hm => ha_not_q (hseg2_sub.subset hm)
                have hseg1_nd : seg1.Nodup := hpnd.sublist hseg1_sub.sublist
                have hseg2_nd : seg2.Nodup := (List.nodup_cons.mp hqnd).2.sublist hseg2_sub.sublist
                have hcyc_nd : cyc.Nodup := by
                  rw [List.nodup_append]
                  refine ⟨hseg1_nd, List.nodup_reverse.mpr hseg2_nd, ?_⟩
                  intro u hu v hv heq
                  subst heq
                  rw [List.mem_reverse] at hv
                  rcases List.mem_cons.mp hu with rfl | hupre
                  · exact ha_not_seg2 hv
                  · exact hdisj u hupre (hseg2_sub.subset hv)
                have hseg1_len : seg1.length ≤ 4 := by
                  have h1 : (a :: (pre1 ++ w :: suf1)).length = (a :: x :: pss).length :=
                    congrArg List.length (congrArg (a :: ·) hp_eq.symm)
                  simp [seg1] at h1 hpl ⊢; omega
                have hseg2_len : seg2.length ≤ 4 := by
                  have h2 : (pre2 ++ w :: suf2).length = (y :: qss).length := by rw [← hq_eq]
                  simp [seg2] at h2 hql ⊢; omega
                have hcyc_len_hi : cyc.length ≤ 8 := by simp [cyc]; omega
                have hcyc_len_lo : 3 ≤ cyc.length := by
                  have h1 : 1 ≤ seg1.length := by simp [seg1]
                  have h2 : 1 ≤ seg2.length := by simp [seg2]
                  by_contra hlt3
                  have hs1 : seg1.length = 1 := by simp [cyc] at hlt3; omega
                  have hs2 : seg2.length = 1 := by simp [cyc] at hlt3; omega
                  have hpre1_nil : pre1 = [] := by simp [seg1] at hs1; exact hs1
                  have hpre2_nil : pre2 = [] := by simp [seg2] at hs2; exact hs2
                  subst hpre1_nil; subst hpre2_nil
                  simp only [List.nil_append] at hp_eq hq_eq
                  have hx : x = w := (List.cons.inj hp_eq).1
                  have hy : y = w := (List.cons.inj hq_eq).1
                  exact hxy (hx.trans hy.symm)
                have hseg1_ch : seg1.IsChain G.Adj := by
                  obtain ⟨t, ht⟩ := hseg1_sub
                  exact List.IsChain.left_of_append (ht ▸ hpch)
                have hseg2_ch : seg2.IsChain G.Adj := by
                  obtain ⟨t, ht⟩ := hseg2_sub
                  exact List.IsChain.left_of_append (ht ▸ (List.IsChain.tail hqch))
                have hseg2_rev_ch : seg2.reverse.IsChain G.Adj := by
                  rw [List.isChain_reverse]
                  exact hseg2_ch.imp (fun _ _ h => h.symm)
                have hlink : G.Adj (seg1.getLast (by simp [seg1])) (seg2.reverse.head (by simp [seg2])) := by
                  have hseg2_hd : seg2.reverse.head (by simp [seg2]) = w := by simp [seg2]
                  rw [hseg2_hd]
                  have h1 : (seg1 ++ w :: suf1).IsChain G.Adj := by simpa [seg1, hp_eq] using hpch
                  exact List.IsChain.rel_getLast_head_of_append h1 (by simp [seg1]) (by simp)
                have hcyc_ch : cyc.IsChain G.Adj := by
                  exact List.IsChain.append hseg1_ch hseg2_rev_ch (fun u hu v hv => by
                    have hu' : u = seg1.getLast (by simp [seg1]) := by
                      rw [List.getLast?_eq_some_getLast (by simp [seg1])] at hu; exact Option.some.inj hu.symm
                    have hv' : v = seg2.reverse.head (by simp [seg2]) := by
                      rw [List.head?_eq_some_head (by simp [seg2])] at hv; exact Option.some.inj hv.symm
                    rw [hu', hv']; exact hlink)
                have hcyc_close : ∀ h : cyc ≠ [], G.Adj (cyc.getLast h) (cyc.head h) := by
                  intro h
                  have hcy_hd : cyc.head h = a := by simp [cyc, seg1]
                  have hcy_lt : cyc.getLast h = y := by
                    rw [List.getLast_append_of_ne_nil _ (by simp [seg2])]
                    rw [List.getLast_reverse]
                    have : seg2.head (by simp [seg2]) = y := by
                      cases pre2 with
                      | nil => simp only [List.nil_append] at hq_eq; simp [seg2, (List.cons.inj hq_eq).1]
                      | cons z zs => simp only [List.cons_append] at hq_eq; simp [seg2, (List.cons.inj hq_eq).1]
                    exact this
                  rw [hcy_hd, hcy_lt]
                  exact (List.isChain_cons_cons.mp hqch).1.symm
                exact noShort cyc hcyc_len_lo hcyc_len_hi hcyc_nd hcyc_ch hcyc_close

private def nbStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset (List V)) : Finset (List V) :=
  s.biUnion fun l =>
    match l with
    | u :: prev :: rest => ((G.neighborFinset u).erase prev).image (fun x => x :: u :: prev :: rest)
    | _ => ∅

private def nbPaths {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 : V) : Nat → Finset (List V)
  | 0 => {[v0]}
  | 1 => (G.neighborFinset v0).image (fun a => [a, v0])
  | n + 2 => nbStep G (nbPaths G v0 (n + 1))

private theorem nbPaths_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 : V) (cub : ∀ v, G.degree v = 3) :
    ∀ d, (∀ l ∈ nbPaths G v0 d,
        l.length = d + 1 ∧ l.IsChain G.Adj ∧
        (∀ h : l ≠ [], l.getLast h = v0) ∧
        (∀ (a b c : V) (pre suf : List V), l = pre ++ a :: b :: c :: suf → a ≠ c)) ∧
      (nbPaths G v0 d).card = if d = 0 then 1 else 3 * 2 ^ (d - 1)
  | 0 => by
      refine ⟨fun l hl => ?_, by simp [nbPaths]⟩
      rw [nbPaths, mem_singleton] at hl; subst hl
      refine ⟨rfl, by simp, fun _ => rfl, ?_⟩
      intro a b c pre suf heq
      have := congrArg List.length heq; simp at this; omega
  | 1 => by
      refine ⟨fun l hl => ?_, ?_⟩
      · rw [nbPaths, mem_image] at hl
        obtain ⟨a, ha, rfl⟩ := hl
        have hadj : G.Adj a v0 := ((G.mem_neighborFinset v0 a).mp ha).symm
        refine ⟨rfl, by simp [hadj], fun _ => rfl, ?_⟩
        intro x y z pre suf heq
        have := congrArg List.length heq; simp at this; omega
      · rw [nbPaths, card_image_of_injective]
        · rw [G.card_neighborFinset_eq_degree, cub v0]; rfl
        · intro a b h; exact (List.cons.inj h).1
  | n + 2 => by
      obtain ⟨hspec, hcard⟩ := nbPaths_spec G v0 cub (n + 1)
      have hdisj : ((nbPaths G v0 (n + 1)) : Set (List V)).PairwiseDisjoint (fun l =>
          match l with
          | u :: prev :: rest => ((G.neighborFinset u).erase prev).image (fun x => x :: u :: prev :: rest)
          | _ => ∅) := by
        intro l1 _ l2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        cases l1 with
        | nil => simp at hw1
        | cons u1 r1 =>
          cases r1 with
          | nil => simp at hw1
          | cons p1 t1 =>
            cases l2 with
            | nil => simp at hw2
            | cons u2 r2 =>
              cases r2 with
              | nil => simp at hw2
              | cons p2 t2 =>
                rcases mem_image.mp hw1 with ⟨x1, _, rfl⟩
                rcases mem_image.mp hw2 with ⟨x2, _, heq⟩
                exact hne (List.cons.inj heq).2.symm
      refine ⟨fun l hl => ?_, ?_⟩
      · rw [nbPaths, nbStep, mem_biUnion] at hl
        obtain ⟨base, hbase, hl'⟩ := hl
        obtain ⟨blen, bch, blast, bnb⟩ := hspec base hbase
        cases base with
        | nil => simp at hl'
        | cons u rest =>
          cases rest with
          | nil => simp at hl'
          | cons prev tail =>
            rcases mem_image.mp hl' with ⟨x, hx, rfl⟩
            obtain ⟨hxne, hxadj⟩ := mem_erase.mp hx
            have hux : G.Adj x u := ((G.mem_neighborFinset u x).mp hxadj).symm
            refine ⟨by simp [blen], List.isChain_cons_cons.mpr ⟨hux, bch⟩, ?_, ?_⟩
            · intro _; rw [List.getLast_cons (by simp)]; exact blast (by simp)
            · intro a b c pre suf heq
              cases pre with
              | nil =>
                simp only [List.nil_append] at heq
                rcases List.cons.inj heq with ⟨rfl, h2⟩
                rcases List.cons.inj h2 with ⟨rfl, h3⟩
                rcases List.cons.inj h3 with ⟨rfl, _⟩
                exact hxne
              | cons hd pre' =>
                exact bnb a b c pre' suf (List.cons.inj heq).2
      · rw [nbPaths, nbStep, card_biUnion hdisj]
        have heach : ∀ base ∈ nbPaths G v0 (n + 1),
            (match base with
             | u :: prev :: rest => ((G.neighborFinset u).erase prev).image (fun x => x :: u :: prev :: rest)
             | _ => ∅).card = 2 := by
          intro base hbase
          obtain ⟨blen, bch, _, _⟩ := hspec base hbase
          cases base with
          | nil => simp at blen
          | cons u rest =>
            cases rest with
            | nil => simp at blen
            | cons prev tail =>
              rw [card_image_of_injective _ (fun x y h => (List.cons.inj h).1)]
              have hp : prev ∈ G.neighborFinset u :=
                (G.mem_neighborFinset u prev).mpr (List.isChain_cons_cons.mp bch).1
              rw [card_erase_of_mem hp, G.card_neighborFinset_eq_degree, cub u]
        rw [sum_congr rfl heach, sum_const, smul_eq_mul, hcard]
        have hne1 : n + 1 ≠ 0 := by omega
        have hne2 : n + 2 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte, show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega, pow_succ]
        ring

/-- Every finite cubic graph with no cycle of length 3..8 has at least 46 vertices. -/
theorem card_ge_46_of_girth9 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (cub : ∀ v, G.degree v = 3)
    (no3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no5 : ¬ cycleGraph 5 ⊑ G)
    (no6 : ¬ cycleGraph 6 ⊑ G) (no7 : ¬ cycleGraph 7 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (ring_to_cycle : ∀ l : List V, 3 ≤ l.length → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → cycleGraph l.length ⊑ G) :
    46 ≤ Fintype.card V := by
  classical
  have noShort : ∀ l : List V, 3 ≤ l.length → l.length ≤ 8 → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False := by
    intro l hlo hhi hnd hch hcl
    have hcp := ring_to_cycle l hlo hnd hch hcl
    have hcases : l.length = 3 ∨ l.length = 4 ∨ l.length = 5 ∨ l.length = 6 ∨ l.length = 7 ∨ l.length = 8 := by omega
    rcases hcases with h | h | h | h | h | h
    · rcases h ▸ hcp with ⟨f⟩
      exact no3 _ _ _ (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 0 1))
        (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 1 2))
        (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 2 0))
    · exact no4 (h ▸ hcp)
    · exact no5 (h ▸ hcp)
    · exact no6 (h ▸ hcp)
    · exact no7 (h ▸ hcp)
    · exact no8 (h ▸ hcp)
  obtain ⟨v0⟩ := hne
  let S := (Finset.range 5).biUnion (nbPaths G v0)
  have hdisj : ((Finset.range 5) : Set Nat).PairwiseDisjoint (nbPaths G v0) := by
    intro i _ j _ hneij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    have h1 := ((nbPaths_spec G v0 cub i).1 l hl1).1
    have h2 := ((nbPaths_spec G v0 cub j).1 l hl2).1
    omega
  have hScard : S.card = 46 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ d ∈ Finset.range 5, (nbPaths G v0 d).card =
        ∑ d ∈ Finset.range 5, (if d = 0 then 1 else 3 * 2 ^ (d - 1)) :=
      sum_congr rfl fun d _ => (nbPaths_spec G v0 cub d).2
    rw [hsum]
    decide
  have hinj : Set.InjOn (fun l : List V => l.headD v0) (S : Set (List V)) := by
    intro p hp q hq heq
    by_contra hne_pq
    obtain ⟨dp, hdp, hp'⟩ := mem_biUnion.mp hp
    obtain ⟨dq, hdq, hq'⟩ := mem_biUnion.mp hq
    obtain ⟨plen, pch, plast, pnb⟩ := (nbPaths_spec G v0 cub dp).1 p hp'
    obtain ⟨qlen, qch, qlast, qnb⟩ := (nbPaths_spec G v0 cub dq).1 q hq'
    have hdp5 : dp < 5 := mem_range.mp hdp
    have hdq5 : dq < 5 := mem_range.mp hdq
    have hp_ne : p ≠ [] := List.length_pos_iff.mp (by omega)
    have hq_ne : q ≠ [] := List.length_pos_iff.mp (by omega)
    have hpnd : p.Nodup := no_backtrack_nodup noShort p (by omega) pch pnb
    have hqnd : q.Nodup := no_backtrack_nodup noShort q (by omega) qch qnb
    have hpr_ch : p.reverse.IsChain G.Adj := List.isChain_reverse.mpr (pch.imp fun _ _ h => h.symm)
    have hqr_ch : q.reverse.IsChain G.Adj := List.isChain_reverse.mpr (qch.imp fun _ _ h => h.symm)
    have hpr_hd : p.reverse.head (by simp [hp_ne]) = v0 := by rw [List.head_reverse]; exact plast hp_ne
    have hqr_hd : q.reverse.head (by simp [hq_ne]) = v0 := by rw [List.head_reverse]; exact qlast hq_ne
    have hpr_lt : p.reverse.getLast (by simp [hp_ne]) = p.headD v0 := by
      rw [List.getLast_reverse]
      cases p with | nil => exact (hp_ne rfl).elim | cons a as => rfl
    have hqr_lt : q.reverse.getLast (by simp [hq_ne]) = q.headD v0 := by
      rw [List.getLast_reverse]
      cases q with | nil => exact (hq_ne rfl).elim | cons a as => rfl
    exact two_paths_contradiction noShort 10 p.reverse q.reverse
      (by simp [plen, qlen]; omega) (by simp [hp_ne]) (by simp [hq_ne])
      (by simp [plen]; omega) (by simp [qlen]; omega)
      (List.nodup_reverse.mpr hpnd) (List.nodup_reverse.mpr hqnd)
      hpr_ch hqr_ch (hpr_hd.trans hqr_hd.symm) (hpr_lt.trans (heq.trans hqr_lt.symm))
      (fun h => hne_pq (List.reverse_injective h))
  have hle := Finset.card_le_univ (S.image (fun l => l.headD v0))
  rw [Finset.card_image_of_injOn hinj, hScard] at hle
  exact hle

end W3Moore

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1

open SimpleGraph

/-- Every finite cubic graph with a 6-cycle and no 3-, 4-, 5-, 8-, or 16-cycle has at least 32 vertices. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    cycleGraph 6 ⊑ G → 32 ≤ Fintype.card V

/-- Every finite cubic graph with a 7-cycle and no 3-, 4-, 5-, 6-, 8-, or 16-cycle has at least 38 vertices. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) → (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) → cycleGraph 7 ⊑ G → 38 ≤ Fintype.card V

/-- Connected bridgeless cubic graph of girth 6 avoiding 8- and 16-cycles, on at least 32 vertices. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    cycleGraph 6 ⊑ G → 32 ≤ Fintype.card V →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Connected bridgeless cubic graph of girth at least 7 avoiding 8- and 16-cycles:
    at least 38 vertices if it contains a 7-cycle, and at least 46 vertices if girth >= 9. -/
def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    ((cycleGraph 7 ⊑ G ∧ 38 ≤ Fintype.card V) ∨ (¬ cycleGraph 7 ⊑ G ∧ 46 ≤ Fintype.card V)) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1.H2 := by
  intro h_ord6 h_ord7 h_girth6 h_girth7 V G _ _ hconn hdeg hbr htf h4 h8 h5 _
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact ⟨4, by decide, h16⟩
  have no3_adj : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a :=
    fun a b c ab bc ca => OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1.forbid_triangle G htf ab bc ca
  have h3 : ¬ cycleGraph 3 ⊑ G := by
    rintro ⟨f⟩
    exact no3_adj _ _ _
      (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 0 1))
      (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 1 2))
      (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 2 0))
  by_cases h6 : cycleGraph 6 ⊑ G
  · have h32 := h_ord6 V G hdeg h3 h4 h5 h8 h16 h6
    obtain ⟨k, hk, hcy⟩ := h_girth6 V G hconn hdeg hbr h3 h4 h5 h8 h16 h6 h32
    exact ⟨k, by omega, hcy⟩
  · by_cases h7 : cycleGraph 7 ⊑ G
    · have h38 := h_ord7 V G hdeg h3 h4 h5 h6 h8 h16 h7
      obtain ⟨k, hk, hcy⟩ := h_girth7 V G hconn hdeg hbr h3 h4 h5 h6 h8 h16 (Or.inl ⟨h7, h38⟩)
      exact ⟨k, by omega, hcy⟩
    · have h46 := W3Moore.card_ge_46_of_girth9 G hconn.nonempty hdeg no3_adj h4 h5 h6 h7 h8
        (OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2.cycle_of_ring G)
      obtain ⟨k, hk, hcy⟩ := h_girth7 V G hconn hdeg hbr h3 h4 h5 h6 h8 h16 (Or.inr ⟨h7, h46⟩)
      exact ⟨k, by omega, hcy⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1
