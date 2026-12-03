import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H1_R1
import Mathlib

/-!
# Markstrom + Girth Stratification Reduction for 2-Connected Triangle-Free Cubic Graphs

Splits 2-connected triangle-free cubic graphs into four sharp subproblems:
1. `H1`: Cubic graph with `C5` avoiding `C3, C4, C8, C16` has `32 <= |V|`.
2. `H2`: Cubic graph with `C6` avoiding `C3, C4, C5, C8, C16` has `32 <= |V|`.
3. `H3`: Cubic graph with `C7` avoiding `C3, C4, C5, C6, C8, C16` has `38 <= |V|`.
4. `H4`: Large triangle-free cubic core (`32 <= |V|`, even, `>= 38` if girth >= 7,
   `>= 46` if girth >= 9 via Moore depth-4 tree, bipartite `diam >= 4` and girth-10 `>= 62`,
   unconditional `diam >= 3`, induced hole `>= 5`, induced `P5`, target `k >= 5`).

Credit: @animeinc
-/

namespace W3TriContract

private lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.IsChain R) (h2 : l2.IsChain R) (hne1 : l1 ≠ []) (hne2 : l2 ≠ [])
    (hbridge : R (l1.getLast hne1) (l2.head hne2)) :
    (l1 ++ l2).IsChain R := by
  induction l1 with
  | nil => exact (hne1 rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      cases l2 with
      | nil => exact (hne2 rfl).elim
      | cons b l2' =>
        simp only [List.getLast_singleton, List.head_cons] at hbridge
        exact List.IsChain.cons_cons hbridge h2
    | cons b t' =>
      have htne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hbridge' : R ((b :: t').getLast htne) (l2.head hne2) := by
        simpa [List.getLast_cons htne] using hbridge
      have hrest : ((b :: t') ++ l2).IsChain R := ih h1.of_cons htne hbridge'
      simpa [List.cons_append] using List.IsChain.cons_cons h1.rel hrest

private lemma flatMap_isChain_head_last {α β : Type*} {R : β → β → Prop}
    (f : α → List β) (hd tl : α → β) (xs : List α)
    (hne : ∀ a ∈ xs, f a ≠ [])
    (hhd : ∀ a ∈ xs, ∀ h : f a ≠ [], (f a).head h = hd a)
    (htl : ∀ a ∈ xs, ∀ h : f a ≠ [], (f a).getLast h = tl a)
    (hseg : ∀ a ∈ xs, (f a).IsChain R)
    (hlink : xs.IsChain (fun a b => R (tl a) (hd b))) :
    (xs.flatMap f).IsChain R ∧
    (∀ hx : xs ≠ [], ∃ hfx : xs.flatMap f ≠ [],
      (xs.flatMap f).head hfx = hd (xs.head hx) ∧
      (xs.flatMap f).getLast hfx = tl (xs.getLast hx)) := by
  induction xs with
  | nil =>
    exact ⟨List.IsChain.nil, fun hx => (hx rfl).elim⟩
  | cons a t ih =>
    cases t with
    | nil =>
      have hfa : f a ≠ [] := hne a (by simp)
      refine ⟨by simpa using hseg a (by simp), fun _ => ?_⟩
      refine ⟨by simpa using hfa, ?_, ?_⟩
      · simpa using hhd a (by simp) hfa
      · simpa using htl a (by simp) hfa
    | cons b t' =>
      have hne' : ∀ x ∈ b :: t', f x ≠ [] := fun x hx => hne x (List.mem_cons_of_mem a hx)
      have hhd' : ∀ x ∈ b :: t', ∀ h : f x ≠ [], (f x).head h = hd x :=
        fun x hx => hhd x (List.mem_cons_of_mem a hx)
      have htl' : ∀ x ∈ b :: t', ∀ h : f x ≠ [], (f x).getLast h = tl x :=
        fun x hx => htl x (List.mem_cons_of_mem a hx)
      have hseg' : ∀ x ∈ b :: t', (f x).IsChain R :=
        fun x hx => hseg x (List.mem_cons_of_mem a hx)
      obtain ⟨hchain_tail, htail_hl⟩ := ih hne' hhd' htl' hseg' hlink.of_cons
      obtain ⟨hftne, hft_hd, hft_tl⟩ := htail_hl (List.cons_ne_nil b t')
      have hfa : f a ≠ [] := hne a (by simp)
      have hbridge : R ((f a).getLast hfa) (((b :: t').flatMap f).head hftne) := by
        rw [htl a (by simp) hfa, hft_hd]
        simpa using hlink.rel
      have hchain_all : ((a :: b :: t').flatMap f).IsChain R := by
        simpa [List.flatMap_cons] using
          isChain_append_of_adj (hseg a (by simp)) hchain_tail hfa hftne hbridge
      refine ⟨hchain_all, fun _ => ?_⟩
      have hne_all : (a :: b :: t').flatMap f ≠ [] := by
        simp [List.flatMap_cons, hfa]
      refine ⟨hne_all, ?_, ?_⟩
      · simp only [List.flatMap_cons, List.head_append_of_ne_nil hfa, List.head_cons]
        exact hhd a (by simp) hfa
      · have h1 : ((a :: b :: t').flatMap f).getLast hne_all =
            (f a ++ (b :: t').flatMap f).getLast (by simp [hfa]) := rfl
        rw [h1, List.getLast_append_of_ne_nil _ hftne, List.getLast_cons (List.cons_ne_nil b t')]
        exact hft_tl

theorem walk_isCycle_of_ring {V : Type*} {G : SimpleGraph V} {l : List V}
    (hlen : 3 ≤ l.length) (hnodup : l.Nodup) (hchain : l.IsChain G.Adj)
    (hclose : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l.length := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | a :: b :: t =>
    have htne : t ≠ [] := by
      intro ht
      subst ht
      simp at hlen
    have hne : a :: b :: t ≠ [] := List.cons_ne_nil _ _
    have hbtne : b :: t ≠ [] := List.cons_ne_nil _ _
    let u : V := (a :: b :: t).getLast hne
    have hu_eq : u = t.getLast htne := by
      simp [u, List.getLast_cons hbtne, List.getLast_cons htne]
    have hu_mem : u ∈ t := hu_eq ▸ List.getLast_mem htne
    let p : G.Walk a u := SimpleGraph.Walk.ofSupport (a :: b :: t) hne hchain
    have hp_supp : p.support = a :: b :: t := SimpleGraph.Walk.support_ofSupport hne hchain
    have hadj_ua : G.Adj u a := by simpa [u] using hclose hne
    let c : G.Walk u u := SimpleGraph.Walk.cons hadj_ua p
    refine ⟨u, c, ?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨p.isPath_def.mpr (by rwa [hp_supp]), ?_⟩
      let q : G.Walk b u := SimpleGraph.Walk.ofSupport (b :: t) hbtne hchain.of_cons
      have hq_supp : q.support = b :: t := SimpleGraph.Walk.support_ofSupport hbtne hchain.of_cons
      have hp_eq : p = SimpleGraph.Walk.cons hchain.rel q := rfl
      rw [hp_eq, SimpleGraph.Walk.edges_cons, List.mem_cons]
      have hnodup_a : a ∉ b :: t := (List.nodup_cons.mp hnodup).1
      have hnodup_b : b ∉ t := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
      rintro (heq | hmem)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · rw [hu1] at hu_mem
          exact hnodup_a (List.mem_cons_of_mem b hu_mem)
        · rw [hu1] at hu_mem
          exact hnodup_b hu_mem
      · have ha_supp : a ∈ q.support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmem
        rw [hq_supp] at ha_supp
        exact hnodup_a ha_supp
    · change (SimpleGraph.Walk.cons hadj_ua p).length = (a :: b :: t).length
      rw [SimpleGraph.Walk.length_cons]
      have hp_len : p.length = (a :: b :: t).length - 1 :=
        SimpleGraph.Walk.length_ofSupport hne hchain
      omega

theorem ring_of_walk_isCycle {V : Type*} {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) :
    3 ≤ c.support.dropLast.length ∧
    c.support.dropLast.Nodup ∧
    c.support.dropLast.IsChain G.Adj ∧
    (∀ h : c.support.dropLast ≠ [],
      G.Adj (c.support.dropLast.getLast h) (c.support.dropLast.head h)) ∧
    c.support.dropLast.length = c.length := by
  have hlen : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support]
    omega
  refine ⟨?_, hc.nodup_dropLast_support, ?_, ?_, hlen⟩
  · rw [hlen]
    exact hc.three_le_length
  · rw [← c.support_dropLast hc.not_nil]
    exact c.dropLast.isChain_adj_support
  · intro hne
    have hsupp_eq : c.support.dropLast ++ [v] = c.support := by
      have h1 := List.dropLast_append_getLast c.support_ne_nil
      rwa [c.getLast_support] at h1
    have hhead : c.support.dropLast.head hne = v := by
      have h1 : (c.support.dropLast ++ [v]).head (by simp) = c.support.dropLast.head hne :=
        List.head_append_of_ne_nil hne
      rw [← h1]
      simp [hsupp_eq]
    rw [hhead]
    have hchain_supp : (c.support.dropLast ++ [v]).IsChain G.Adj := by
      rw [hsupp_eq]
      exact c.isChain_adj_support
    have hlen_pos : 0 < c.support.dropLast.length := List.length_pos_iff.mpr hne
    have hrel := List.isChain_iff_getElem.mp hchain_supp (c.support.dropLast.length - 1) (by
      simp; omega)
    have hleft : (c.support.dropLast ++ [v])[c.support.dropLast.length - 1]'(by simp) =
        c.support.dropLast.getLast hne := by
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
    have hright : (c.support.dropLast ++ [v])[c.support.dropLast.length - 1 + 1]'(by simp; omega) =
        v := by
      rw [List.getElem_append_right (by omega)]
      simp
    rwa [hleft, hright] at hrel

end W3TriContract

namespace W3PentFlat
open SimpleGraph Finset

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val, show i.val+1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem, List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get, ?_⟩, distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j = 1 ∨ j-i = 1 := by
    simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i = j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j = i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

theorem walk_isCycle_of_cycleGraph {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 3 ≤ m) (h : cycleGraph m ⊑ G) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = m := by
  obtain ⟨copy⟩ := h
  let l : List V := (List.finRange m).map copy
  have hlen : l.length = m := by simp [l]
  have hnd : l.Nodup := (List.nodup_finRange m).map copy.injective
  have hpos : 1 < m := by omega
  have hch : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi1 : i + 1 < m := by simpa [l] using hi
    have hi0 : i < m := by omega
    simp only [l, List.getElem_map, List.getElem_finRange]
    apply copy.toHom.map_adj
    rw [cycleGraph_adj']
    right
    change ((⟨i + 1, hi1⟩ : Fin m) - ⟨i, hi0⟩).val = 1
    rw [Fin.sub_def]
    dsimp only
    have : m - i + (i + 1) = m + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hpos]
  have hcl : ∀ hne : l ≠ [], G.Adj (l.getLast hne) (l.head hne) := by
    intro hne
    have hm1 : m - 1 < m := by omega
    have h0 : 0 < m := by omega
    have hgl : l.getLast hne = copy ⟨m - 1, hm1⟩ := by
      rw [List.getLast_eq_getElem]
      simp [l, hlen]
    have hhd : l.head hne = copy ⟨0, h0⟩ := by
      rw [List.head_eq_getElem]
      simp [l]
    rw [hgl, hhd]
    apply copy.toHom.map_adj
    rw [cycleGraph_adj']
    right
    change ((⟨0, h0⟩ : Fin m) - ⟨m - 1, hm1⟩).val = 1
    rw [Fin.sub_def]
    simp only [Nat.add_zero]
    have : m - (m - 1) = 1 := by omega
    rw [this, Nat.mod_eq_of_lt hpos]
  obtain ⟨v, c, hc, hclen⟩ := W3TriContract.walk_isCycle_of_ring (by omega : 3 ≤ l.length) hnd hch hcl
  exact ⟨v, c, hc, hclen.trans hlen⟩

theorem cycleGraph_of_walk_isCycle {V : Type*} {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) : cycleGraph c.length ⊑ G := by
  obtain ⟨h3, hnd, hch, hcl, hlen⟩ := W3TriContract.ring_of_walk_isCycle hc
  have h := cycle_of_ring G c.support.dropLast h3 hnd hch hcl
  rwa [hlen] at h

end W3PentFlat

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

namespace W2Bounds

open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V}

/-- If two points have two distinct common neighbors, the four vertices yield a square. -/
private theorem square {x y j k : V} (hxy : x ≠ y) (hjk : j ≠ k)
    (hxj : G.Adj x j) (hyj : G.Adj y j) (hxk : G.Adj x k) (hyk : G.Adj y k) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  refine ⟨x, .cons hxj (.cons hyj.symm (.cons hyk (.cons hxk.symm .nil))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨by simp [Walk.tail_cons, Walk.support_cons, hxj.ne.symm, hyj.ne.symm,
    hxy.symm, hjk, hyk.ne, hxk.ne.symm], by simp⟩

private theorem octagon {a b c d l n m k : V} {s : V → Fin 2}
    (hb : s b = s a) (hc : s c = s a) (hd : s d = s a)
    (hl : s l ≠ s a) (hn : s n ≠ s a) (hm : s m ≠ s a) (hk : s k ≠ s a)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hln : l ≠ n) (hlm : l ≠ m) (hlk : l ≠ k) (hnm : n ≠ m) (hnk : n ≠ k) (hmk : m ≠ k)
    (al : G.Adj a l) (bl : G.Adj b l) (bn : G.Adj b n) (cn : G.Adj c n)
    (cm : G.Adj c m) (dm : G.Adj d m) (dk : G.Adj d k) (ak : G.Adj a k) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨a, .cons al (.cons bl.symm (.cons bn (.cons cn.symm
    (.cons cm (.cons dm.symm (.cons dk (.cons ak.symm .nil))))))), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · apply Walk.IsPath.mk'
    change [l,b,n,c,m,d,k,a].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, and_true, or_false]
    repeat' apply And.intro
    all_goals grind
  · simp


variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem fields {x y i j : V}
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (xy : x ≠ y) (xi : G.Adj x i) (yi : G.Adj y i) (xj : G.Adj x j) (yj : G.Adj y j) :
    i = j := by
  by_contra ij
  exact no4 (square xy ij xi yi xj yj)

/-- At most two interior points can serve as the middle of a simple four-step
path between fixed endpoints in a subcubic bipartite graph avoiding squares
and octagons. In the incidence grid all choices lie in one row or one column. -/
theorem four_step_mids {a z : V} (az : a ≠ z) (S : Finset V)
    (s : V → Fin 2) (color : ∀ ⦃a b⦄, G.Adj a b → s a ≠ s b)
    (maxDeg : ∀ x, G.degree x ≤ 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (no8 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8)
    (mid : ∀ x ∈ S, a ≠ x ∧ z ≠ x ∧ ∃ l m, l ≠ m ∧ G.Adj a l ∧ G.Adj x l ∧
      G.Adj x m ∧ G.Adj z m) : S.card ≤ 2 := by
  classical
  by_cases empty : S = ∅
  · simp [empty]
  have live : S.Nonempty := nonempty_iff_ne_empty.mpr empty
  obtain ⟨o, ho⟩ := live
  choose ax zx l m lm al xl xm zm using mid
  have pair (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
      l x hx = l y hy ∨ m x hx = m y hy := by
    by_contra! bad
    obtain ⟨ll, mm⟩ := bad
    have xy : x ≠ y := by rintro rfl; exact ll rfl
    have cross (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) : l i hi ≠ m j hj := by
      intro eq
      exact lm i hi (fields no4 (zx i hi).symm (xl i hi) (eq ▸ zm j hj) (xm i hi) (zm i hi))
    have points (i : V) (hi : i ∈ S) : s i = s a := by
      have h := color (xl i hi)
      have h' := color (al i hi)
      omega
    have sz : s z = s a := by
      have h := color (zm x hx)
      have h' := color (xm x hx)
      have h'' := points x hx
      omega
    have side (i : V) (hi : i ∈ S) : s (m i hi) ≠ s a := by
      rw [← sz]; exact (color (zm i hi)).symm
    apply no8
    exact octagon (points x hx) sz (points y hy) (color (al x hx)).symm (side x hx)
      (side y hy) (color (al y hy)).symm (ax x hx) az (ax y hy) (zx x hx).symm xy (zx y hy)
      (lm x hx) (cross x hx y hy) ll mm (cross y hy x hx).symm (lm y hy).symm
      (al x hx) (xl x hx) (xm x hx) (zm x hx) (zm y hy) (xm y hy) (xl y hy) (al y hy)
  have cap (t e : V) (edge : G.Adj e t) (all : ∀ i ∈ S, i ≠ e ∧ G.Adj i t) :
      S.card ≤ 2 := by
    have bound := Finset.card_le_card (show S ⊆ (G.neighborFinset t).erase e by
      intro i hi
      exact Finset.mem_erase.mpr ⟨(all i hi).1, (G.mem_neighborFinset _ _).2 (all i hi).2.symm⟩)
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset t e).2 edge.symm), card_neighborFinset_eq_degree] at bound
    have deg := maxDeg t
    omega
  by_cases first : ∀ i (hi : i ∈ S), l i hi = l o ho
  · exact cap _ _ (al o ho) fun i hi => ⟨(ax i hi).symm, first i hi ▸ xl i hi⟩
  · push Not at first
    obtain ⟨j, hj, diff⟩ := first
    have same := (pair j hj o ho).resolve_left diff
    apply cap _ _ (zm o ho)
    intro i hi
    refine ⟨(zx i hi).symm, ?_⟩
    have eq : m i hi = m o ho := by
      rcases pair i hi o ho with row | col
      · exact ((pair i hi j hj).resolve_left (fun h => diff (h.symm.trans row))).trans same
      · exact col
    exact eq ▸ xm i hi

private theorem endpoint_mem {x u v : V} : (u, v) ∈ ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)) ↔
    u ≠ x ∧ v ≠ x ∧ ∃ l m, l ≠ m ∧ G.Adj x l ∧ G.Adj u l ∧ G.Adj x m ∧ G.Adj v m := by
  simp only [mem_biUnion, Prod.exists, mem_offDiag, mem_neighborFinset,
    mem_product, mem_erase]
  constructor
  · rintro ⟨l, m, ⟨xl,xm,lm⟩, ⟨ux,lu⟩, vx,mv⟩
    exact ⟨ux,vx,l,m,lm,xl,lu.symm,xm,mv.symm⟩
  · rintro ⟨ux,vx,l,m,lm,xl,ul,xm,vm⟩
    exact ⟨l,m,⟨xl,xm,lm⟩,⟨ux,ul.symm⟩,vx,vm.symm⟩

private theorem pair_count (x : V)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4) :
    ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card = ∑ ij ∈ (G.neighborFinset x).offDiag,
      (G.degree ij.1 - 1) * (G.degree ij.2 - 1) := by
  rw [card_biUnion]
  · apply sum_congr rfl
    rintro ⟨i,j⟩ hj
    obtain ⟨xi,xj,_⟩ := mem_offDiag.mp hj
    have mem (l : V) (hl : l ∈ G.neighborFinset x) : x ∈ G.neighborFinset l :=
      (G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hl).symm
    rw [Finset.card_product, card_erase_of_mem (mem i xi), card_erase_of_mem (mem j xj),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq diff
    obtain ⟨xi,xj,_⟩ := mem_offDiag.mp hp
    obtain ⟨xk,xl,_⟩ := mem_offDiag.mp hq
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ h₁ h₂
    simp only [mem_product, mem_erase, mem_neighborFinset] at h₁ h₂
    simp only [mem_neighborFinset] at xi xj xk xl
    have ik := fields no4 h₁.1.1.symm xi h₁.1.2.symm xk h₂.1.2.symm
    have jl := fields no4 h₁.2.1.symm xj h₁.2.2.symm xl h₂.2.2.symm
    exact diff (Prod.ext ik jl)

/-- Among the walks with an endpoint at a fixed degree-two vertex there are at
most sixteen in either orientation. -/
private theorem terminal_budget {a : V} (da : G.degree a = 2) (S : Finset V)
    (maxDeg : ∀ x, G.degree x ≤ 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4) :
    let P (x : V) := (G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)
    (∑ x ∈ S, ((P x).filter fun p => p.1 = a ∨ p.2 = a).card) ≤ 32 := by
  classical
  let P (x : V) := (G.neighborFinset x).offDiag.biUnion fun ij =>
    ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)
  let T := (G.neighborFinset a).biUnion fun l => (G.neighborFinset l).erase a
  have eraseBound {y z : V} (e : G.Adj y z) : ((G.neighborFinset y).erase z).card ≤ 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 e), card_neighborFinset_eq_degree]
    have := maxDeg y
    omega
  have boundT : T.card ≤ 4 := calc
    _ ≤ ∑ l ∈ G.neighborFinset a, ((G.neighborFinset l).erase a).card := card_biUnion_le
    _ ≤ ∑ _l ∈ G.neighborFinset a, 2 :=
      sum_le_sum fun l h => eraseBound ((G.mem_neighborFinset _ _).1 h).symm
    _ = _ := by simp [card_neighborFinset_eq_degree, da]
  have row (x : V) : ((P x).filter fun p => p.1 = a).card ≤ if x ∈ T then 4 else 0 := by
    by_cases hx : x ∈ T
    · rw [if_pos hx]
      obtain ⟨l, hal, hxl⟩ := mem_biUnion.mp hx
      obtain ⟨xa,xl⟩ := mem_erase.mp hxl
      have al := (G.mem_neighborFinset _ _).1 hal
      have lx := (G.mem_neighborFinset _ _).1 xl
      let Z := ((G.neighborFinset x).erase l).biUnion fun m => (G.neighborFinset m).erase x
      have boundZ : Z.card ≤ 4 := calc
        _ ≤ ∑ m ∈ (G.neighborFinset x).erase l, ((G.neighborFinset m).erase x).card := card_biUnion_le
        _ ≤ ∑ _m ∈ (G.neighborFinset x).erase l, 2 := sum_le_sum fun m hm =>
          eraseBound ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hm)).symm
        _ ≤ _ := by simp only [sum_const, smul_eq_mul]; have := eraseBound lx.symm; omega
      have inc : ((P x).filter fun p => p.1 = a) ⊆ ({a} : Finset V) ×ˢ Z := by
        rintro ⟨y,z⟩ hy
        obtain ⟨py, eq⟩ := mem_filter.mp hy
        change y = a at eq
        subst y
        obtain ⟨_,zx,l',m,lm,xl',al',xm,zm⟩ := endpoint_mem.mp py
        have eq := fields no4 xa lx.symm al xl' al'
        exact mem_product.mpr ⟨by simp, mem_biUnion.mpr ⟨m,
          mem_erase.mpr ⟨fun h => lm (eq.symm.trans h.symm), (G.mem_neighborFinset _ _).2 xm⟩,
          mem_erase.mpr ⟨zx,(G.mem_neighborFinset _ _).2 zm.symm⟩⟩⟩
      simpa using (Finset.card_le_card inc).trans (show (({a} : Finset V) ×ˢ Z).card ≤ 4 by
        simpa using boundZ)
    · rw [if_neg hx]
      apply Nat.le_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨y,z⟩ hy
      obtain ⟨p, e⟩ := mem_filter.mp hy
      change y = a at e
      subst y
      obtain ⟨ax,_,l,_,_,xl,al,_,_⟩ := endpoint_mem.mp p
      exact hx (mem_biUnion.mpr ⟨l,(G.mem_neighborFinset _ _).2 al,
        mem_erase.mpr ⟨ax.symm,(G.mem_neighborFinset _ _).2 xl.symm⟩⟩)
  have reverse (x y z : V) (p : (y,z) ∈ P x) : (z,y) ∈ P x := by
    obtain ⟨yx,zx,l,m,lm,xl,yl,xm,zm⟩ := endpoint_mem.mp p
    exact endpoint_mem.mpr ⟨zx,yx,m,l,lm.symm,xm,zm,xl,yl⟩
  have total (x : V) : ((P x).filter fun p => p.1 = a ∨ p.2 = a).card ≤
      (if x ∈ T then 8 else 0) := by
    let A := (P x).filter fun p => p.1 = a
    let B := (P x).filter fun p => p.2 = a
    have rev : B.card ≤ A.card := by
      apply Finset.card_le_card_of_injOn Prod.swap
      · rintro ⟨i,j⟩ hp
        exact mem_filter.mpr ⟨reverse _ _ _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
      · exact Prod.swap_injective.injOn
    have split : ((P x).filter fun p => p.1 = a ∨ p.2 = a) = A ∪ B := by
      ext p; simp [A, B]; tauto
    rw [split]
    have one := row x
    change A.card ≤ _ at one
    have both := card_union_le A B
    split_ifs at * <;> omega
  change (∑ x ∈ S, ((P x).filter fun p => p.1 = a ∨ p.2 = a).card) ≤ 32
  calc
    _ ≤ ∑ x ∈ S, (if x ∈ T then 8 else 0) := sum_le_sum fun x _ => total x
    _ = ((S.filter fun x => x ∈ T).card) * 8 := by rw [← sum_filter]; simp
    _ ≤ _ := by
      have h := card_le_card (show (S.filter fun x => x ∈ T) ⊆ T from fun _ h => (mem_filter.mp h).2)
      omega

private theorem path_budget (s : V → Fin 2) (d : Fin 2) {t : V} (dt : G.degree t = 2)
    (color : ∀ ⦃a b⦄, G.Adj a b → s a ≠ s b)
    (maxDeg : ∀ x, G.degree x ≤ 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (no8 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8) :
    let S := univ.filter fun x => s x = d
    (∑ x ∈ S, ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card) ≤ (S.erase t).offDiag.card * 2 + 32 := by
  classical
  let S := univ.filter fun x => s x = d
  let P (x : V) := (G.neighborFinset x).offDiag.biUnion fun ij =>
    ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)
  let E := (S.erase t).offDiag
  have sub (x : V) (hx : x ∈ S) : P x ⊆ S.offDiag := by
    rintro ⟨a,z⟩ h
    obtain ⟨ax, zx, l, m, lm, xl, al, xm, zm⟩ := endpoint_mem.mp h
    have sx : s x = d := (mem_filter.mp hx).2
    have sa : s a = d := by have := color al; have := color xl; omega
    have sz : s z = d := by have := color zm; have := color xm; omega
    refine mem_offDiag.mpr ⟨by simp [S, sa], by simp [S, sz], ?_⟩
    change a ≠ z
    rintro rfl
    exact lm (fields no4 ax al xl zm xm)
  have localBound (x : V) (hx : x ∈ S) : (P x).card ≤
      (∑ p ∈ E, if p ∈ P x then 1 else 0) + ((P x).filter fun p => p.1 = t ∨ p.2 = t).card := by
    rw [Finset.sum_boole]
    let A := E.filter fun p => p ∈ P x
    let B := (P x).filter fun p => p.1 = t ∨ p.2 = t
    have inc : P x ⊆ A ∪ B := by
      intro p hp
      by_cases endT : p.1 = t ∨ p.2 = t
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,endT⟩)
      · obtain ⟨i,j,ij⟩ := mem_offDiag.mp (sub x hx hp)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr
          ⟨mem_erase.mpr ⟨fun h => endT (.inl h),i⟩,
           mem_erase.mpr ⟨fun h => endT (.inr h),j⟩,ij⟩,hp⟩)
    exact (card_le_card inc).trans (card_union_le A B)
  have each (p : V × V) (hp : p ∈ E) : (∑ x ∈ S, if p ∈ P x then 1 else 0) ≤ 2 := by
    obtain ⟨a,z⟩ := p
    rw [Finset.sum_boole]
    apply four_step_mids (mem_offDiag.mp hp).2.2 _ s color maxDeg no4 no8
    intro x hx
    obtain ⟨ax,zx,l,m,lm,xl,al,xm,zm⟩ := endpoint_mem.mp (mem_filter.mp hx).2
    exact ⟨ax,zx,l,m,lm,al,xl,xm,zm⟩
  have coreBound : (∑ x ∈ S, ∑ p ∈ E, if p ∈ P x then 1 else 0) ≤ E.card * 2 := calc
    _ = ∑ p ∈ E, ∑ x ∈ S, if p ∈ P x then 1 else 0 := sum_comm
    _ ≤ ∑ _p ∈ E, 2 := sum_le_sum each
    _ = _ := by simp
  have tailBound := terminal_budget dt S maxDeg no4
  change (∑ x ∈ S, ((P x).filter fun p => p.1 = t ∨ p.2 = t).card) ≤ 32 at tailBound
  have combine := sum_le_sum localBound
  rw [sum_add_distrib] at combine
  change (∑ x ∈ S, (P x).card) ≤ E.card * 2 + 32
  omega

private theorem endpoint_weights {a b : V} (s : V → Fin 2)
    (color : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (opposite : s a ≠ s b)
    (da : G.degree a = 2) (db : G.degree b = 2) (far : ¬ G.Adj a b)
    (cubic : ∀ x, x ≠ a → x ≠ b → G.degree x = 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (x : V) (same : s x = s a) :
    ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card + (if x = a then 16 else 0) +
      (if G.Adj x b then 8 else 0) = 24 := by
  classical
  have xb : x ≠ b := fun eq => opposite (same.symm.trans (congrArg s eq))
  have full (i : V) (hi : i ∈ G.neighborFinset x) (ib : i ≠ b) : G.degree i = 3 := by
    apply cubic i _ ib
    intro eq
    exact color ((G.mem_neighborFinset _ _).1 hi) (same.trans (congrArg s eq).symm)
  rw [pair_count x no4]
  by_cases reach : G.Adj x b
  · have xa : x ≠ a := fun eq => far (eq ▸ reach)
    have d3 := cubic x xa xb
    have near := (G.mem_neighborFinset _ _).2 reach
    have count : ((G.neighborFinset x).erase b).card = 2 := by
      rw [card_erase_of_mem near, card_neighborFinset_eq_degree, d3]
    obtain ⟨i,j,ij,rem⟩ := card_eq_two.mp count
    have memi : i ∈ (G.neighborFinset x).erase b := by rw [rem]; simp
    have memj : j ∈ (G.neighborFinset x).erase b := by rw [rem]; simp
    obtain ⟨ib, hi⟩ := mem_erase.mp memi
    obtain ⟨jb, hj⟩ := mem_erase.mp memj
    have di := full i hi ib
    have dj := full j hj jb
    let N := G.neighborFinset x
    have list : N = {b,i,j} := by rw [← rem, insert_erase near]
    have off : N.offDiag = (N ×ˢ N).filter fun p : V × V => p.1 ≠ p.2 := by ext; simp [and_assoc]
    change (∑ p ∈ N.offDiag, _) + _ + _ = _
    rw [off, sum_filter, sum_product, list]
    simp [di, dj, db, reach, xa, ij, ib, jb, Ne.symm ij, Ne.symm ib, Ne.symm jb]
  · have allDeg (i : V) (hi : i ∈ G.neighborFinset x) : G.degree i = 3 :=
      full i hi (fun eq => reach (eq ▸ (G.mem_neighborFinset _ _).1 hi))
    have flat : ∀ p ∈ (G.neighborFinset x).offDiag,
        (G.degree p.1 - 1) * (G.degree p.2 - 1) = 4 := by
      intro p hp
      obtain ⟨hi, hj, _⟩ := mem_offDiag.mp hp
      rw [allDeg _ hi, allDeg _ hj]
    rw [sum_congr rfl flat]
    by_cases xa : x = a
    · subst x; simp [offDiag_card, card_neighborFinset_eq_degree, da, far]
    · simp [offDiag_card, card_neighborFinset_eq_degree, cubic x xa xb, xa, reach]

/-- Each colour class has at least thirteen vertices. -/
theorem thirteen {a b : V} (s : V → Fin 2)
    (color : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (opposite : s a ≠ s b)
    (da : G.degree a = 2) (db : G.degree b = 2) (far : ¬ G.Adj a b)
    (cubic : ∀ x, x ≠ a → x ≠ b → G.degree x = 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (no8 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8) :
    13 ≤ (univ.filter fun x => s x = s a).card := by
  classical
  let S := univ.filter fun x => s x = s a
  have maxDeg (x : V) : G.degree x ≤ 3 := by
    by_cases xa : x = a
    · subst x; omega
    by_cases xb : x = b
    · subst x; omega
    simp [cubic x xa xb]
  have sa : a ∈ S := by simp [S]
  have adjacent : S.filter (fun x => G.Adj x b) = G.neighborFinset b := by
    ext x
    simp only [S, mem_filter, mem_univ, true_and, mem_neighborFinset]
    constructor
    · exact fun h => h.2.symm
    · intro h
      exact ⟨by have h' := color h; omega,h.symm⟩
  have aux1 : (∑ x ∈ S, if x = a then 16 else 0) = 16 := by simp [sa]
  have aux2 : (∑ x ∈ S, if G.Adj x b then 8 else 0) = 16 := by
    rw [← Finset.sum_filter, adjacent]
    simp [card_neighborFinset_eq_degree, db]
  have sumW := Finset.sum_congr (s₂ := S) rfl (fun x hx =>
    endpoint_weights s color opposite da db far cubic no4 x ((mem_filter.mp hx).2))
  simp only [Finset.sum_add_distrib, aux1, aux2, Finset.sum_const, smul_eq_mul] at sumW
  have bound := path_budget s (s a) da color maxDeg no4 no8
  change (∑ x ∈ S, ((G.neighborFinset x).offDiag.biUnion fun ij =>
      ((G.neighborFinset ij.1).erase x) ×ˢ ((G.neighborFinset ij.2).erase x)).card) ≤ (S.erase a).offDiag.card * 2 + 32 at bound
  rw [offDiag_card, card_erase_of_mem sa] at bound
  have inc : G.neighborFinset b ⊆ S.erase a := by
    intro v hv
    have ev := (G.mem_neighborFinset _ _).1 hv
    exact mem_erase.mpr ⟨fun eq => far (eq ▸ ev.symm),
      (mem_filter.mp (show v ∈ S.filter (fun x => G.Adj x b) by rwa [adjacent])).1⟩
  have small := card_le_card inc
  rw [card_neighborFinset_eq_degree, db, card_erase_of_mem sa] at small
  change 13 ≤ S.card
  by_contra! bad
  let n := S.card
  change 2 ≤ n - 1 at small
  change n < 13 at bad
  change _ = n * 24 at sumW
  change _ ≤ ((n - 1) * (n - 1) - (n - 1)) * 2 + 32 at bound
  interval_cases n <;> omega

/-- Each colour class has at least twelve vertices. -/
theorem twelve {a b : V} (s : V → Fin 2)
    (color : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (opposite : s a ≠ s b)
    (da : G.degree a = 2) (db : G.degree b = 2) (far : ¬ G.Adj a b)
    (cubic : ∀ x, x ≠ a → x ≠ b → G.degree x = 3)
    (no4 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 4)
    (no8 : ¬ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = 8) :
    12 ≤ (univ.filter fun x => s x = s a).card := by
  have := thirteen s color opposite da db far cubic no4 no8
  omega

end W2Bounds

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

namespace W2CubicStruct

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private theorem cycle3 {a b c : V}
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 3 := by
  refine ⟨a, .cons e1 (.cons e2 (.cons e3 .nil)), ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · apply Walk.IsPath.mk'
    change [b, c, a].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨e2.ne, e1.ne.symm⟩, e3.ne⟩
  · simp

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

/-- Every finite 3-regular graph has even order (handshaking lemma). -/
theorem even_card_of_cubic [Fintype V] [DecidableRel G.Adj]
    (h3 : ∀ x, G.degree x = 3) : Even (Fintype.card V) := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3card : ∑ x : V, G.degree x = 3 * Fintype.card V := by
    rw [sum_congr rfl (fun x _ => h3 x), sum_const, card_univ, smul_eq_mul, mul_comm]
  rw [h3card] at hsum
  exact Nat.even_iff.mpr (by omega)

/-- A nonempty 2-connected cubic graph is connected. -/
theorem connected_of_two_conn [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] (h3 : ∀ x, G.degree x = 3)
    (hcut : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) :
    G.Connected := by
  classical
  refine SimpleGraph.Connected.mk ?_
  intro u v
  by_contra hnr
  let S : Set V := {w | G.Reachable u w}
  have huS : u ∈ S := Reachable.refl u
  have hvS : v ∉ S := hnr
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree, h3 u]; omega : 0 < (G.neighborFinset u).card)
  have hux : G.Adj u x := (G.mem_neighborFinset _ _).1 hx
  have hxS : ∃ z ∈ S, z ≠ u := ⟨x, hux.reachable, hux.ne.symm⟩
  obtain ⟨z, hzS, _, y, hyS, hzy⟩ := hcut u S huS hxS ⟨v, hvS⟩
  exact hyS (hzS.trans hzy.reachable)

/-- A 2-connected cubic graph is bridgeless. -/
theorem bridgeless_of_two_conn [Fintype V] [DecidableRel G.Adj]
    (h3 : ∀ x, G.degree x = 3)
    (hcut : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y)
    {a b : V} (hab : G.Adj a b) : ¬ G.IsBridge s(a, b) := by
  classical
  intro hbr
  let Q := G.deleteEdges {s(a, b)}
  let S : Set V := {w | Q.Reachable a w}
  have haS : a ∈ S := Reachable.refl a
  have hbS : b ∉ S := isBridge_iff.mp hbr
  have hbNa : b ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).2 hab
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by rw [card_erase_of_mem hbNa, card_neighborFinset_eq_degree, h3 a]; omega :
      0 < ((G.neighborFinset a).erase b).card)
  have hxb : x ≠ b := (mem_erase.mp hx).1
  have hax : G.Adj a x := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase hx)
  have hQax : Q.Adj a x := deleteEdges_adj.mpr ⟨hax, by
    intro hmem
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hxb h2
    · exact hab.ne h1⟩
  have hxS : ∃ z ∈ S, z ≠ a := ⟨x, hQax.reachable, hax.ne.symm⟩
  obtain ⟨z, hzS, hza, y, hyS, hzy⟩ := hcut a S haS hxS ⟨b, hbS⟩
  have hQzy : Q.Adj z y := deleteEdges_adj.mpr ⟨hzy, by
    intro hmem
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hza h1
    · exact hbS (h1 ▸ hzS)⟩
  exact hyS (hzS.trans hQzy.reachable)

/-- Deleting a single edge `ab` from a cubic graph drops the degrees of `a` and `b` to 2
and leaves all other degrees equal to 3. -/
private lemma degree_deleteEdge_cubic [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h3 : ∀ x, G.degree x = 3) {a b : V} (hab : G.Adj a b) :
    let K := G.deleteEdges {s(a, b)}
    K.degree a = 2 ∧ K.degree b = 2 ∧ ∀ x, x ≠ a → x ≠ b → K.degree x = 3 := by
  classical
  intro K
  have hne : a ≠ b := hab.ne
  have hNa : K.neighborFinset a = (G.neighborFinset a).erase b := by
    ext z
    simp only [K, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      mem_erase]
    constructor
    · rintro ⟨haz, hnot⟩
      exact ⟨fun hzb => hnot (Or.inl ⟨trivial, hzb⟩), haz⟩
    · rintro ⟨hzb, haz⟩
      refine ⟨haz, ?_⟩
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hzb h
      · exact hne h
  have hNb : K.neighborFinset b = (G.neighborFinset b).erase a := by
    ext z
    simp only [K, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      mem_erase]
    constructor
    · rintro ⟨hbz, hnot⟩
      exact ⟨fun hza => hnot (Or.inr ⟨trivial, hza⟩), hbz⟩
    · rintro ⟨hza, hbz⟩
      refine ⟨hbz, ?_⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hne h.symm
      · exact hza h
  have hNx : ∀ x, x ≠ a → x ≠ b → K.neighborFinset x = G.neighborFinset x := by
    intro x hxa hxb
    ext z
    simp only [K, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · exact fun h => h.1
    · intro hxz
      refine ⟨hxz, ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hxa h
      · exact hxb h
  refine ⟨?_, ?_, ?_⟩
  · rw [← card_neighborFinset_eq_degree, hNa, card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab),
      card_neighborFinset_eq_degree, h3 a]
  · rw [← card_neighborFinset_eq_degree, hNb, card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab.symm),
      card_neighborFinset_eq_degree, h3 b]
  · intro x hxa hxb
    rw [← card_neighborFinset_eq_degree, hNx x hxa hxb, card_neighborFinset_eq_degree, h3 x]

/-- Lifting a cycle from `G.deleteEdges E` back to `G` preserves `IsCycle` and `length`. -/
private lemma lift_cycle_deleteEdges {E : Set (Sym2 V)} {l : ℕ}
    (h : ∃ (v : V) (w : (G.deleteEdges E).Walk v v), w.IsCycle ∧ w.length = l) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = l := by
  obtain ⟨v, w, hw, hl⟩ := h
  refine ⟨v, w.map (Hom.ofLE (deleteEdges_le E)), ?_, by simp [hl]⟩
  exact hw.map (fun _ _ h => h)

/-- Bipartite cubic structural bounds:
equal colour classes, `13 ≤ |V_i|` (so `26 ≤ |V|`), diameter `≥ 4` from every vertex,
even hole of length `≥ 6`, and exact girth-10 Moore bound `31 ≤ |V_i|` (so `62 ≤ |V|`)
when 6-cycles are absent. -/
theorem bipartite_cubic_bounds [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (h3 : ∀ x, G.degree x = 3)
    (c : V → Fin 2) (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (no8 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8) :
    (univ.filter fun v => c v = 0).card = (univ.filter fun v => c v = 1).card ∧
    (∀ i : Fin 2, 13 ≤ (univ.filter fun v => c v = i).card) ∧
    26 ≤ Fintype.card V ∧
    (∀ x : V, ∃ w : V, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length) ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      (∀ i : Fin 2, 31 ≤ (univ.filter fun v => c v = i).card) ∧ 62 ≤ Fintype.card V) := by
  classical
  -- Equal colour classes by double counting edges across the bipartition.
  have heq : (univ.filter fun v => c v = 0).card = (univ.filter fun v => c v = 1).card := by
    let A := univ.filter fun v => c v = 0
    let B := univ.filter fun v => c v = 1
    have hA : ∑ v ∈ A, (B.filter fun w => G.Adj v w).card = 3 * A.card := by
      have hterm : ∀ v ∈ A, (B.filter fun w => G.Adj v w).card = 3 := by
        intro v hv
        have hv0 : c v = 0 := (mem_filter.mp hv).2
        have hfeq : B.filter (fun w => G.Adj v w) = G.neighborFinset v := by
          ext w
          simp only [B, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨by have := hc h; omega, h⟩⟩
        rw [hfeq, card_neighborFinset_eq_degree, h3 v]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    have hB : ∑ w ∈ B, (A.filter fun v => G.Adj v w).card = 3 * B.card := by
      have hterm : ∀ w ∈ B, (A.filter fun v => G.Adj v w).card = 3 := by
        intro w hw
        have hw1 : c w = 1 := (mem_filter.mp hw).2
        have hfeq : A.filter (fun v => G.Adj v w) = G.neighborFinset w := by
          ext v
          simp only [A, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨fun h => h.2.symm, fun h => ⟨by have := hc h; omega, h.symm⟩⟩
        rw [hfeq, card_neighborFinset_eq_degree, h3 w]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ v ∈ A, (B.filter fun w => G.Adj v w).card =
        ∑ w ∈ B, (A.filter fun v => G.Adj v w).card := by
      simp only [card_filter]
      exact sum_comm
    change A.card = B.card
    omega
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨b, hb⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree, h3 a]; omega : 0 < (G.neighborFinset a).card)
  have hab : G.Adj a b := (G.mem_neighborFinset _ _).1 hb
  let K := G.deleteEdges {s(a, b)}
  have hKdeg := degree_deleteEdge_cubic (G := G) h3 hab
  have hKcol : ∀ ⦃u v⦄, K.Adj u v → c u ≠ c v := fun _ _ h => hc h.1
  have hdiff : c a ≠ c b := hc hab
  have hfar : ¬ K.Adj a b := fun h => (deleteEdges_adj.mp h).2 (Set.mem_singleton _)
  have hKno4 : ¬ ∃ (v : V) (w : K.Walk v v), w.IsCycle ∧ w.length = 4 :=
    fun h => no4 (lift_cycle_deleteEdges h)
  have hKno8 : ¬ ∃ (v : V) (w : K.Walk v v), w.IsCycle ∧ w.length = 8 :=
    fun h => no8 (lift_cycle_deleteEdges h)
  have h13 : ∀ i : Fin 2, 13 ≤ (univ.filter fun v => c v = i).card := by
    intro i
    rcases (show i = c a ∨ i = c b by omega) with rfl | rfl
    · exact W2Bounds.thirteen (G := K) c hKcol hdiff hKdeg.1 hKdeg.2.1 hfar hKdeg.2.2 hKno4 hKno8
    · exact W2Bounds.thirteen (G := K) c hKcol hdiff.symm hKdeg.2.1 hKdeg.1
        (fun e => hfar e.symm) (fun x hxb hxa => hKdeg.2.2 x hxa hxb) hKno4 hKno8
  have hpart : (univ.filter fun v => c v = 0).card + (univ.filter fun v => c v = 1).card =
      Fintype.card V := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset V)) (p := fun v => c v = 0)
    have hfeq : (univ.filter fun v => ¬ c v = 0) = (univ.filter fun v => c v = 1) := by
      ext v; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfeq, card_univ] at h1
    exact h1
  have h26 : 26 ≤ Fintype.card V := by
    have h0 := h13 0
    have h1 := h13 1
    omega
  -- Diameter ≥ 4 from every vertex x (at most 1 + 6 = 7 < 13 same-colour vertices within dist ≤ 3).
  have hdist4 : ∀ x : V, ∃ w : V, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length := by
    intro x
    let Ball2 : Finset V := insert x ((G.neighborFinset x).biUnion fun u => (G.neighborFinset u).erase x)
    have hBall2_le : Ball2.card ≤ 7 := by
      have hbi : ((G.neighborFinset x).biUnion fun u => (G.neighborFinset u).erase x).card ≤ 6 := by
        calc ((G.neighborFinset x).biUnion fun u => (G.neighborFinset u).erase x).card
            ≤ ∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card := card_biUnion_le
          _ = ∑ _u ∈ G.neighborFinset x, 2 := by
            apply sum_congr rfl
            intro u hu
            have hxu : G.Adj x u := (G.mem_neighborFinset _ _).1 hu
            rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hxu.symm),
              card_neighborFinset_eq_degree, h3 u]
          _ = 6 := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, h3 x]
      exact (card_insert_le _ _).trans (by omega)
    have hex_far : ∃ w : V, c w = c x ∧ w ∉ Ball2 := by
      by_contra hnone
      push Not at hnone
      have hsub : (univ.filter fun z => c z = c x) ⊆ Ball2 := fun z hz => hnone z (mem_filter.mp hz).2
      have hle := card_le_card hsub
      have hge := h13 (c x)
      omega
    obtain ⟨w, hcw, hw_not⟩ := hex_far
    refine ⟨w, hcw, fun p => ?_⟩
    by_contra hlt
    apply hw_not
    match p with
    | .nil => exact mem_insert_self x _
    | .cons h1 .nil => exact (hc h1 hcw.symm).elim
    | .cons h1 (.cons h2 .nil) =>
      by_cases hwx : w = x
      · rw [hwx]; exact mem_insert_self x _
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).2 h1,
          mem_erase.mpr ⟨hwx, (G.mem_neighborFinset _ _).2 h2⟩⟩)
    | .cons h1 (.cons h2 (.cons h3' .nil)) =>
      have c1 := hc h1; have c2 := hc h2; have c3 := hc h3'
      omega
    | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
      simp only [Walk.length_cons] at hlt
      omega
  -- Girth-10 Moore bound when 6-cycles are absent.
  have hg10 : (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) →
      (∀ i : Fin 2, 31 ≤ (univ.filter fun v => c v = i).card) ∧ 62 ≤ Fintype.card V := by
    intro no6
    have hKno6 : ¬ ∃ (v : V) (w : K.Walk v v), w.IsCycle ∧ w.length = 6 :=
      fun h => no6 (lift_cycle_deleteEdges h)
    have h31 : ∀ i : Fin 2, 31 ≤ (univ.filter fun v => c v = i).card := by
      intro i
      rcases (show i = c a ∨ i = c b by omega) with rfl | rfl
      · exact W2GirthTen.thirty_one_of_no_six (G := K) c hKcol hdiff hKdeg.1 hKdeg.2.1 hfar
          hKdeg.2.2 hKno4 hKno6 hKno8
      · exact W2GirthTen.thirty_one_of_no_six (G := K) c hKcol hdiff.symm hKdeg.2.1 hKdeg.1
          (fun e => hfar e.symm) (fun x hxb hxa => hKdeg.2.2 x hxa hxb) hKno4 hKno6 hKno8
    have h0 := h31 0; have h1 := h31 1
    exact ⟨h31, by omega⟩
  exact ⟨heq, h13, h26, hdist4, hg10⟩

/-- In a bipartite graph, any induced cycle (hole) of length `≥ 5` has even length, hence `≥ 6`. -/
theorem even_hole_of_bipartite {c : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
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
        have hm1 : m % 2 = 1 := by omega
        have h1 := hprev.2 hm1
        omega
      · intro hodd
        have hm0 : m % 2 = 0 := by omega
        have h0 := hprev.1 hm0
        rw [h0] at hdiff
        exact hdiff.symm
  have hwrap : G.Adj (f ⟨k - 1, by omega⟩) (f ⟨0, by omega⟩) :=
    (hadj ⟨k - 1, by omega⟩ ⟨0, by omega⟩).2 (Or.inl (by rw [show k - 1 + 1 = k by omega, Nat.mod_self]))
  have hdiff_last := hc hwrap
  have hodd_last : (k - 1) % 2 = 1 := by
    by_contra h
    have hev : (k - 1) % 2 = 0 := by omega
    exact hdiff_last ((hcol (k - 1) (by omega)).1 hev)
  exact ⟨by omega, Nat.even_iff.mpr (by omega)⟩

/-- Triangle-free cubic bounds:
1. If `G` is cubic, triangle-free, `C₄`-free, and has diameter `≥ 3`, then `12 ≤ |V|`
   (eliminating the 10-vertex Petersen graph and all smaller orders).
2. If `G` additionally avoids `C₅` and `C₆` (girth `≥ 7`), then `22 ≤ |V|` (exact girth-7 Moore bound). -/
theorem tri_free_cubic_bounds [Fintype V] [DecidableRel G.Adj]
    (h3 : ∀ x, G.degree x = 3)
    (no3 : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4)
    (diam3 : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) :
    12 ≤ Fintype.card V ∧
    ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (w.length = 5 ∨ w.length = 6)) →
      22 ≤ Fintype.card V) := by
  classical
  obtain ⟨u, v, huv⟩ := diam3
  have hev := even_card_of_cubic (G := G) h3
  have eraseCard : ∀ {a b : V}, G.Adj a b → ((G.neighborFinset a).erase b).card = 2 := by
    intro a b hab
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab), card_neighborFinset_eq_degree, h3 a]
  let A0 : Finset V := {u}
  let A1 : Finset V := G.neighborFinset u
  let P2 := A1.sigma fun a => (G.neighborFinset a).erase u
  let f2 : (Σ _a : V, V) → V := fun p => p.2
  have inj2 : Set.InjOn f2 (P2 : Set _) := by
    rintro ⟨a1, y1⟩ h1 ⟨a2, y2⟩ h2 eq
    change y1 = y2 at eq
    subst eq
    simp only [P2, A1, mem_coe, mem_sigma, mem_neighborFinset, mem_erase] at h1 h2
    by_contra hne
    have ha12 : a1 ≠ a2 := fun eq => hne (by subst eq; rfl)
    exact no4 (cycle4 h1.1.ne h1.2.1.symm h2.1.ne h1.2.2.ne ha12 h2.2.2.ne.symm
      h1.1 h1.2.2 h2.2.2.symm h2.1.symm)
  let A2 : Finset V := P2.image f2
  have cA0 : A0.card = 1 := card_singleton u
  have cA1 : A1.card = 3 := by rw [card_neighborFinset_eq_degree, h3 u]
  have cP2 : P2.card = 6 := by
    rw [card_sigma]
    have hterm : ∀ a ∈ A1, ((G.neighborFinset a).erase u).card = 2 :=
      fun a ha => eraseCard ((G.mem_neighborFinset _ _).1 ha).symm
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, cA1]
  have cA2 : A2.card = 6 := by rw [card_image_of_injOn inj2, cP2]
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
  have h12 : 12 ≤ Fintype.card V := by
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
    rw [Nat.even_iff] at hev
    omega
  refine ⟨h12, ?_⟩
  intro no56
  have no5 : ¬ ∃ (z : V) (w : G.Walk z z), w.IsCycle ∧ w.length = 5 :=
    fun ⟨z, w, hw, hl⟩ => no56 ⟨z, w, hw, Or.inl hl⟩
  have no6 : ¬ ∃ (z : V) (w : G.Walk z z), w.IsCycle ∧ w.length = 6 :=
    fun ⟨z, w, hw, hl⟩ => no56 ⟨z, w, hw, Or.inr hl⟩
  let P3 := P2.sigma fun p => (G.neighborFinset p.2).erase p.1
  let f3 : (Σ _p : (Σ _a : V, V), V) → V := fun q => q.2
  have cP3 : P3.card = 12 := by
    rw [show P3.card = ∑ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card from card_sigma _ _]
    have hterm : ∀ p ∈ P2, ((G.neighborFinset p.2).erase p.1).card = 2 := by
      intro p hp
      simp only [P2, mem_sigma, mem_neighborFinset, mem_erase] at hp
      exact eraseCard hp.2.2.symm
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, cP2]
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
  have cA3 : A3.card = 12 := by rw [card_image_of_injOn inj3, cP3]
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
    · subst ha
      exact no3 ⟨a1, b2, z, eb2, ey2, ey1.symm⟩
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

/-- Triangle-containing cubic bounds:
1. Every triangle `{a, b, c}` has three pairwise distinct, pairwise non-adjacent external
   neighbours `a', b', c'` outside `{a, b, c}`.
2. If `G` has a triangle and avoids `C₄`, then `10 ≤ |V|`.
3. If `G` is claw-free and avoids `C₄`, every vertex lies in a unique triangle and `6 ∣ |V|`. -/
theorem triangle_cubic_bounds [Fintype V] [DecidableRel G.Adj]
    (h3 : ∀ x, G.degree x = 3)
    (no4 : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4) :
    (∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ a' b' c' : V,
        [a, b, c, a', b', c'].Nodup ∧
        G.Adj a a' ∧ G.Adj b b' ∧ G.Adj c c' ∧
        ¬ G.Adj a' b' ∧ ¬ G.Adj b' c' ∧ ¬ G.Adj a' c') ∧
    ((∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) → 10 ≤ Fintype.card V) ∧
    ((¬ ∃ x a b c : V,
        G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c) →
      (∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) ∧ 6 ∣ Fintype.card V) := by
  classical
  have htri_ext : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ a' b' c' : V,
        [a, b, c, a', b', c'].Nodup ∧
        G.Adj a a' ∧ G.Adj b b' ∧ G.Adj c c' ∧
        ¬ G.Adj a' b' ∧ ¬ G.Adj b' c' ∧ ¬ G.Adj a' c' := by
    intro a b c eab ebc eca
    have ext_of : ∀ {u v w : V}, G.Adj u v → G.Adj v w → G.Adj w u →
        ∃ u' : V, G.Adj u u' ∧ u' ≠ v ∧ u' ≠ w := by
      intro u v w euv evw ewu
      have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).2 euv
      have hw : w ∈ (G.neighborFinset u).erase v :=
        mem_erase.mpr ⟨evw.ne.symm, (G.mem_neighborFinset _ _).2 ewu.symm⟩
      have c1 : (((G.neighborFinset u).erase v).erase w).card = 1 := by
        rw [card_erase_of_mem hw, card_erase_of_mem hv, card_neighborFinset_eq_degree, h3 u]
      obtain ⟨u', hu'⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset u).erase v).erase w).card)
      exact ⟨u', (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hu')),
        (mem_erase.mp (mem_of_mem_erase hu')).1, (mem_erase.mp hu').1⟩
    obtain ⟨a', eaa', ha'b, ha'c⟩ := ext_of eab ebc eca
    obtain ⟨b', ebb', hb'c, hb'a⟩ := ext_of ebc eca eab
    obtain ⟨c', ecc', hc'a, hc'b⟩ := ext_of eca eab ebc
    have dist_ext : ∀ {u v w u' v' : V},
        G.Adj u v → G.Adj v w → G.Adj w u →
        G.Adj u u' → u' ≠ v → u' ≠ w →
        G.Adj v v' → v' ≠ w → v' ≠ u → u' ≠ v' ∧ ¬ G.Adj u' v' := by
      intro u v w u' v' euv evw ewu euu' hu'v hu'w evv' hv'w hv'u
      have hne : u' ≠ v' := fun eq =>
        no4 (cycle4 ewu.ne.symm euv.ne euu'.ne evw.ne.symm hu'w.symm (eq ▸ evv'.ne)
          ewu.symm evw.symm (eq ▸ evv') euu'.symm)
      have hnadj : ¬ G.Adj u' v' := fun e =>
        no4 (cycle4 euv.ne hv'u.symm euu'.ne evv'.ne hu'v.symm hne.symm euv evv' e.symm euu'.symm)
      exact ⟨hne, hnadj⟩
    obtain ⟨hab', hnab'⟩ := dist_ext eab ebc eca eaa' ha'b ha'c ebb' hb'c hb'a
    obtain ⟨hbc', hnbc'⟩ := dist_ext ebc eca eab ebb' hb'c hb'a ecc' hc'a hc'b
    obtain ⟨hca', hnca'⟩ := dist_ext eca eab ebc ecc' hc'a hc'b eaa' ha'b ha'c
    refine ⟨a', b', c', ?_, eaa', ebb', ecc', hnab', hnbc', fun e => hnca' e.symm⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨eab.ne, eca.ne.symm, eaa'.ne, hb'a.symm, hc'a.symm⟩,
      ⟨ebc.ne, ha'b.symm, ebb'.ne, hc'b.symm⟩,
      ⟨ha'c.symm, hb'c.symm, ecc'.ne⟩, ⟨hab', hca'.symm⟩, hbc'⟩
  refine ⟨htri_ext, ?_, ?_⟩
  · -- Order ≥ 10 whenever a triangle exists.
    rintro ⟨a, b, c, eab, ebc, eca⟩
    obtain ⟨a', b', c', hnd, eaa', ebb', ecc', hnab', hnbc', hnac'⟩ := htri_ext a b c eab ebc eca
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false] at hnd
    obtain ⟨⟨hab, hac, haa', hab', hac'⟩, ⟨hbc, hba', hbb', hbc'⟩,
      ⟨hca', hcb', hcc'⟩, ⟨ha'b', ha'c'⟩, hb'c'⟩ := hnd
    let S6 : Finset V := {a, b, c, a', b', c'}
    have cS6 : S6.card = 6 := by
      simp only [S6]
      rw [card_insert_of_notMem (by simp [hab, hac, haa', hab', hac']),
        card_insert_of_notMem (by simp [hbc, hba', hbb', hbc']),
        card_insert_of_notMem (by simp [hca', hcb', hcc']),
        card_insert_of_notMem (by simp [ha'b', ha'c']),
        card_insert_of_notMem (by simp [hb'c']), card_singleton]
    -- a' has no neighbours in S6 other than a (its 2 other neighbours lie outside S6).
    have ha'_out : ((G.neighborFinset a').erase a) ⊆ univ \ S6 := by
      intro z hz
      obtain ⟨hza, ha'z⟩ := mem_erase.mp hz
      have e : G.Adj a' z := (G.mem_neighborFinset _ _).1 ha'z
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      simp only [S6, mem_insert, mem_singleton, not_or]
      refine ⟨hza, ?_, ?_, e.ne.symm, fun h => hnab' (h ▸ e), fun h => hnac' (h ▸ e)⟩
      · intro hzb
        exact no4 (cycle4 eca.ne.symm eab.ne eaa'.ne ebc.ne.symm hca' (hzb ▸ e.ne.symm)
          eca.symm ebc.symm (hzb ▸ e.symm) eaa'.symm)
      · intro hzc
        exact no4 (cycle4 eab.ne eca.ne.symm eaa'.ne ebc.ne hba' (hzc ▸ e.ne.symm)
          eab ebc (hzc ▸ e.symm) eaa'.symm)
    have hb'_out : ((G.neighborFinset b').erase b) ⊆ univ \ S6 := by
      intro z hz
      obtain ⟨hzb, hb'z⟩ := mem_erase.mp hz
      have e : G.Adj b' z := (G.mem_neighborFinset _ _).1 hb'z
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      simp only [S6, mem_insert, mem_singleton, not_or]
      refine ⟨?_, hzb, ?_, fun h => hnab' (h ▸ e).symm, e.ne.symm, fun h => hnbc' (h ▸ e)⟩
      · intro hza
        exact no4 (cycle4 ebc.ne eab.ne.symm ebb'.ne eca.ne hcb' (hza ▸ e.ne.symm)
          ebc eca (hza ▸ e.symm) ebb'.symm)
      · intro hzc
        exact no4 (cycle4 eab.ne.symm ebc.ne ebb'.ne eca.ne.symm hab' (hzc ▸ e.ne.symm)
          eab.symm eca.symm (hzc ▸ e.symm) ebb'.symm)
    have hca' : ((G.neighborFinset a').erase a).card = 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 eaa'.symm), card_neighborFinset_eq_degree, h3 a']
    have hcb' : ((G.neighborFinset b').erase b).card = 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 ebb'.symm), card_neighborFinset_eq_degree, h3 b']
    have hinter : (((G.neighborFinset a').erase a) ∩ ((G.neighborFinset b').erase b)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z1 hz1 z2 hz2
      by_contra h12
      have h1a : G.Adj a' z1 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_inter.mp hz1).1)
      have h1b : G.Adj b' z1 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_inter.mp hz1).2)
      have h2a : G.Adj a' z2 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_inter.mp hz2).1)
      have h2b : G.Adj b' z2 := (G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_inter.mp hz2).2)
      exact no4 (cycle4 h1a.ne ha'b' h2a.ne h1b.ne.symm h12 h2b.ne h1a h1b.symm h2b h2a.symm)
    have hunion : 3 ≤ (((G.neighborFinset a').erase a) ∪ ((G.neighborFinset b').erase b)).card := by
      have := card_union_add_card_inter ((G.neighborFinset a').erase a) ((G.neighborFinset b').erase b)
      omega
    have hrem : 3 ≤ (univ \ S6).card := (hunion.trans (card_le_card (union_subset ha'_out hb'_out)))
    have h9 : 9 ≤ Fintype.card V := by
      have := card_sdiff_add_card_eq_card (subset_univ S6)
      rw [card_univ, cS6] at this
      omega
    have hev := even_card_of_cubic (G := G) h3
    rw [Nat.even_iff] at hev
    omega
  · -- Claw-free unique-triangle partition forces 6 ∣ |V|.
    intro hnoclaw
    have htri : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
      intro v
      have cN : (G.neighborFinset v).card = 3 := by rw [card_neighborFinset_eq_degree, h3 v]
      obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Finset.card_eq_three.mp cN
      have hva : G.Adj v a := (G.mem_neighborFinset _ _).1 (by rw [hN]; simp)
      have hvb : G.Adj v b := (G.mem_neighborFinset _ _).1 (by rw [hN]; simp)
      have hvc : G.Adj v c := (G.mem_neighborFinset _ _).1 (by rw [hN]; simp)
      by_cases eab : G.Adj a b
      · exact ⟨a, b, hva, hvb, eab⟩
      · by_cases ebc : G.Adj b c
        · exact ⟨b, c, hvb, hvc, ebc⟩
        · by_cases eac : G.Adj a c
          · exact ⟨a, c, hva, hvc, eac⟩
          · exact (hnoclaw ⟨v, a, b, c, hva, hvb, hvc, hab, hbc, hac, eab, ebc, eac⟩).elim
    refine ⟨htri, ?_⟩
    -- Define T v := the unique triangle containing v!
    let T : V → Finset V := fun v =>
      insert v ((G.neighborFinset v).filter fun y => ∃ z, G.Adj v z ∧ G.Adj y z)
    -- Every T v has card 3, and if u ∈ T v then T u = T v!
    have hT_eq : ∀ v a b : V, G.Adj v a → G.Adj v b → G.Adj a b → T v = {v, a, b} := by
      intro v a b hva hvb hab
      ext u
      simp only [T, mem_insert, mem_singleton, mem_filter, G.mem_neighborFinset]
      constructor
      · rintro (rfl | ⟨hvu, z, hvz, huz⟩)
        · left; rfl
        · by_cases hua : u = a
          · right; left; exact hua
          · by_cases hub : u = b
            · right; right; exact hub
            · exfalso
              -- u, a, b are all 3 distinct neighbours of v, so z ∈ {a, b}!
              have hN3 : G.neighborFinset v = {u, a, b} := by
                symm
                apply Finset.eq_of_subset_of_card_le
                · intro w hw
                  simp only [mem_insert, mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact (G.mem_neighborFinset _ _).2 hvu
                  · exact (G.mem_neighborFinset _ _).2 hva
                  · exact (G.mem_neighborFinset _ _).2 hvb
                · rw [card_neighborFinset_eq_degree, h3 v,
                    card_insert_of_notMem (by simp [hua, hub]),
                    card_insert_of_notMem (by simp [hab.ne]), card_singleton]
              have hz_in : z ∈ ({u, a, b} : Finset V) := by
                rw [← hN3]; exact (G.mem_neighborFinset _ _).2 hvz
              simp only [mem_insert, mem_singleton] at hz_in
              rcases hz_in with rfl | rfl | rfl
              · exact huz.ne rfl
              · exact no4 (cycle4 hvu.ne hva.ne hvb.ne huz.ne hub hab.ne hvu huz hab hvb.symm)
              · exact no4 (cycle4 hvu.ne hvb.ne hva.ne huz.ne hua hab.ne.symm hvu huz hab.symm hva.symm)
      · rintro (rfl | rfl | rfl)
        · left; rfl
        · right; exact ⟨hva, b, hvb, hab⟩
        · right; exact ⟨hvb, a, hva, hab.symm⟩
    have hT_card : ∀ v : V, (T v).card = 3 := by
      intro v
      obtain ⟨a, b, hva, hvb, hab⟩ := htri v
      rw [hT_eq v a b hva hvb hab, card_insert_of_notMem (by simp [hva.ne, hvb.ne]),
        card_insert_of_notMem (by simp [hab.ne]), card_singleton]
    have hT_sym : ∀ u v : V, u ∈ T v → T u = T v := by
      intro u v huv
      obtain ⟨a, b, hva, hvb, hab⟩ := htri v
      rw [hT_eq v a b hva hvb hab] at huv ⊢
      simp only [mem_insert, mem_singleton] at huv
      rcases huv with h | h | h
      · rw [h]; exact hT_eq v a b hva hvb hab
      · rw [h, hT_eq a v b hva.symm hab hvb]; ext z; simp; tauto
      · rw [h, hT_eq b v a hvb.symm hab.symm hva]; ext z; simp; tauto
    -- Partition univ into the disjoint 3-element triangles in univ.image T.
    let tris : Finset (Finset V) := univ.image T
    have hdisj : (tris : Set (Finset V)).PairwiseDisjoint id := by
      intro s1 hs1 s2 hs2 hne
      change Disjoint s1 s2
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨v1, _, rfl⟩ := mem_image.mp hs1
      obtain ⟨v2, _, rfl⟩ := mem_image.mp hs2
      exact hne ((hT_sym u v1 hu1).symm.trans (hT_sym u v2 hu2))
    have hcover : tris.biUnion id = univ := by
      ext u
      simp only [mem_biUnion, id_eq, tris, mem_image, mem_univ, true_and, iff_true]
      exact ⟨T u, ⟨u, rfl⟩, by simp [T]⟩
    have hdiv3 : 3 ∣ Fintype.card V := by
      refine ⟨tris.card, ?_⟩
      have hcard := congrArg Finset.card hcover
      rw [card_univ, card_biUnion hdisj] at hcard
      simp only [id_eq] at hcard
      have hsum3 : ∑ s ∈ tris, s.card = 3 * tris.card := by
        have hterm : ∀ s ∈ tris, s.card = 3 := by
          intro s hs
          obtain ⟨v, _, rfl⟩ := mem_image.mp hs
          exact hT_card v
        rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
      rw [hsum3] at hcard
      exact hcard.symm
    have hev := even_card_of_cubic (G := G) h3
    rw [Nat.even_iff] at hev
    obtain ⟨m, hm⟩ := hdiv3
    exact ⟨m / 2, by omega⟩

end W2CubicStruct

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

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) → cycleGraph 5 ⊑ G → 32 ≤ Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    cycleGraph 6 ⊑ G → 32 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) → (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) → cycleGraph 7 ⊑ G → 38 ≤ Fintype.card V

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ x, G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    Even (Fintype.card V) → 32 ≤ Fintype.card V →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 5 ∨ c.length = 6)) → 38 ≤ Fintype.card V) →
    ((¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 3 ≤ c.length ∧ c.length ≤ 8) → 46 ≤ Fintype.card V) →
    (∀ (c : V → Fin 2), (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) →
      (∀ x : V, ∃ w : V, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length) ∧
      ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) → 62 ≤ Fintype.card V)) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1.H1 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hne hdeg hcut hno3 _
  classical
  have : Nonempty V := hne
  by_cases hc4 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4
  · obtain ⟨v, c, hc, hl⟩ := hc4
    exact ⟨2, v, c, by omega, hc, hl⟩
  by_cases hc8 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8
  · obtain ⟨v, c, hc, hl⟩ := hc8
    exact ⟨3, v, c, by omega, hc, hl⟩
  by_cases hc16 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 16
  · obtain ⟨v, c, hc, hl⟩ := hc16
    exact ⟨4, v, c, by omega, hc, hl⟩
  have hno4816 : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16 := fun v c hc =>
    ⟨fun h => hc4 ⟨v, c, hc, h⟩, fun h => hc8 ⟨v, c, hc, h⟩, fun h => hc16 ⟨v, c, hc, h⟩⟩
  have hnoC3 : ¬ cycleGraph 3 ⊑ G := by
    intro h
    obtain ⟨copy⟩ := h
    have e01 : G.Adj (copy 0) (copy 1) := copy.toHom.map_adj (by decide)
    have e12 : G.Adj (copy 1) (copy 2) := copy.toHom.map_adj (by decide)
    have e20 : G.Adj (copy 2) (copy 0) := copy.toHom.map_adj (by decide)
    exact hno3 ⟨copy 0, copy 1, copy 2, e01, e12, e20⟩
  have hnoC4 : ¬ cycleGraph 4 ⊑ G := fun h => hc4 (W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h)
  have hnoC8 : ¬ cycleGraph 8 ⊑ G := fun h => hc8 (W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h)
  have hnoC16 : ¬ cycleGraph 16 ⊑ G := fun h => hc16 (W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h)
  have hno3' : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a :=
    fun a b c hab hbc hca => hno3 ⟨a, b, c, hab, hbc, hca⟩
  have h46 : (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 3 ≤ c.length ∧ c.length ≤ 8) → 46 ≤ Fintype.card V := by
    intro hnog
    have noC5 : ¬ cycleGraph 5 ⊑ G := fun h => by
      obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
      exact hnog ⟨v, c, hc, by omega, by omega⟩
    have noC6 : ¬ cycleGraph 6 ⊑ G := fun h => by
      obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
      exact hnog ⟨v, c, hc, by omega, by omega⟩
    have noC7 : ¬ cycleGraph 7 ⊑ G := fun h => by
      obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
      exact hnog ⟨v, c, hc, by omega, by omega⟩
    exact W3Moore.card_ge_46_of_girth9 G hne hdeg hno3' hnoC4 noC5 noC6 noC7 hnoC8
      (fun l h3 hnd hch hcl => W3PentFlat.cycle_of_ring G l h3 hnd hch hcl)
  have h38 : (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 5 ∨ c.length = 6)) → 38 ≤ Fintype.card V := by
    intro hno56
    have noC5 : ¬ cycleGraph 5 ⊑ G := fun h => by
      obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
      exact hno56 ⟨v, c, hc, Or.inl hl⟩
    have noC6 : ¬ cycleGraph 6 ⊑ G := fun h => by
      obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
      exact hno56 ⟨v, c, hc, Or.inr hl⟩
    by_cases hc7 : cycleGraph 7 ⊑ G
    · exact hH3 V G hdeg hnoC3 hnoC4 noC5 noC6 hnoC8 hnoC16 hc7
    · have h46' : 46 ≤ Fintype.card V :=
        W3Moore.card_ge_46_of_girth9 G hne hdeg hno3' hnoC4 noC5 noC6 hc7 hnoC8
          (fun l h3 hnd hch hcl => W3PentFlat.cycle_of_ring G l h3 hnd hch hcl)
      omega
  have h32 : 32 ≤ Fintype.card V := by
    by_cases hc5 : cycleGraph 5 ⊑ G
    · exact hH1 V G hdeg hnoC3 hnoC4 hnoC8 hnoC16 hc5
    · by_cases hc6 : cycleGraph 6 ⊑ G
      · exact hH2 V G hdeg hnoC3 hnoC4 hc5 hnoC8 hnoC16 hc6
      · have hno56 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 5 ∨ c.length = 6) := by
          rintro ⟨v, c, hc, h5 | h6⟩
          · exact hc5 (h5 ▸ W3PentFlat.cycleGraph_of_walk_isCycle hc)
          · exact hc6 (h6 ▸ W3PentFlat.cycleGraph_of_walk_isCycle hc)
        have := h38 hno56
        omega
  have heven : Even (Fintype.card V) := W2CubicStruct.even_card_of_cubic hdeg
  have hbip : ∀ (c : V → Fin 2), (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) →
      (∀ x : V, ∃ w : V, c w = c x ∧ ∀ p : G.Walk x w, 4 ≤ p.length) ∧
      ((¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6) → 62 ≤ Fintype.card V) := by
    intro col hcol
    have hb := W2CubicStruct.bipartite_cubic_bounds hdeg col hcol hc4 hc8
    exact ⟨hb.2.2.2.1, fun hno6 => (hb.2.2.2.2 hno6).2⟩
  have hmin : 3 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv, hdeg v]
  by_cases hd2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2
  · exact W2DiamTwo.diam_two_c4_or_c8 hmin hd2
  have hdiam3 : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length := by
    push Not at hd2
    obtain ⟨u, v, huv⟩ := hd2
    exact ⟨u, v, fun p => by have := huv p; omega⟩
  have hhole : ∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val :=
    W2HoleP5.exists_hole_ge_five (G := G) (fun v => by rw [hdeg v]) hc4
  have hp5 : ∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4 := by
    by_contra hnop5
    exact hc4 (W2HoleP5.c4_of_p5_free (G := G) (fun v => by rw [hdeg v]) hnop5)
  obtain ⟨k, v, c, hk5, hc, hl⟩ :=
    hH4 V G hne hdeg hcut heven h32 hno3 hno4816 h38 h46 hbip hdiam3 hhole hp5
  exact ⟨k, v, c, by omega, hc, hl⟩

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H1_R1
