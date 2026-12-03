import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
Three-way symmetry-broken root pattern decomposition for triangle-free non-cubic graphs (`25 <= |V|`):
uses `W3TriFreePat.noncubic_trifree_five_patterns_or_29` (closing girth >= 7 analytically via 29 <= |V|).
- `H1`: `C3a1`, `C3a2`, or `C3a3` (227 words).
- `H2`: `C3c_C6` (`C6` through the degree >= 4 vertex, 273 words).
- `H3`: `C3a4` (503 words).

Credit: @animeinc
-/

/- Moore lower bounds for non-cubic high-girth graphs and triangle-free non-cubic
root-pattern dichotomy (five patterns or at least 29 vertices). -/

namespace W3TriFreePat
open SimpleGraph Finset
open scoped Classical

private theorem walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (t : List V), (a :: t).Nodup → (a :: t).IsChain G.Adj →
      ∃ p : G.Walk a ((a :: t).getLast (List.cons_ne_nil a t)),
        p.support = a :: t ∧
        p.length = t.length ∧
        p.edges.Nodup ∧
        (∀ e ∈ p.edges, ∀ x, x ∈ e → x ∈ a :: t) ∧
        (∀ b t', t = b :: t' → ∀ x, s(a, x) ∈ p.edges → x = b)
  | a, [], _, _ => by
    refine ⟨SimpleGraph.Walk.nil, rfl, rfl, List.nodup_nil, ?_, ?_⟩
    · intro e he; cases he
    · intro b t' h; cases h
  | a, b :: t', hnd, hch => by
    have hnd1 := List.nodup_cons.mp hnd
    have ha_not : a ∉ b :: t' := hnd1.1
    have hnd' : (b :: t').Nodup := hnd1.2
    have hch1 := List.isChain_cons_cons.mp hch
    have hab : G.Adj a b := hch1.1
    have hch' : (b :: t').IsChain G.Adj := hch1.2
    obtain ⟨q, hsup, hlen, hedg, hmem, _⟩ := walk_of_chain b t' hnd' hch'
    let p : G.Walk a ((b :: t').getLast (List.cons_ne_nil b t')) := SimpleGraph.Walk.cons hab q
    have hp_sup : p.support = a :: b :: t' := by simp [p, hsup]
    have hp_len : p.length = (b :: t').length := by simp [p, hlen]
    have hp_edg : p.edges.Nodup := by
      rw [show p.edges = s(a, b) :: q.edges from SimpleGraph.Walk.edges_cons hab q, List.nodup_cons]
      refine ⟨?_, hedg⟩
      intro hcontra
      exact ha_not (hmem s(a, b) hcontra a (Sym2.mem_mk_left a b))
    have hp_mem : ∀ e ∈ p.edges, ∀ x, x ∈ e → x ∈ a :: b :: t' := by
      intro e he x hx
      rw [show p.edges = s(a, b) :: q.edges from SimpleGraph.Walk.edges_cons hab q, List.mem_cons] at he
      rcases he with rfl | heq
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a List.mem_cons_self
      · exact List.mem_cons_of_mem a (hmem e heq x hx)
    have hp_first : ∀ b1 t1, b :: t' = b1 :: t1 → ∀ x, s(a, x) ∈ p.edges → x = b1 := by
      intro b1 t1 hbt x hx
      cases hbt
      rw [show p.edges = s(a, b) :: q.edges from SimpleGraph.Walk.edges_cons hab q, List.mem_cons] at hx
      rcases hx with heq | hxq
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hab_eq, _⟩
        · rfl
        · exact absurd (hab_eq ▸ List.mem_cons_self) ha_not
      · exact absurd (hmem s(a, x) hxq a (Sym2.mem_mk_left a x)) ha_not
    exact ⟨p, hp_sup, hp_len, hp_edg, hp_mem, hp_first⟩

private theorem cycle_of_closed_chain {V : Type*} {G : SimpleGraph V}
    (l : List V) (hlen : 3 ≤ l.length) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hclose : ∀ hl : l ≠ [], G.Adj (l.getLast hl) (l.head hl)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l.length := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | a :: b :: c' :: rest =>
    have hl : (a :: b :: c' :: rest) ≠ [] := List.cons_ne_nil _ _
    let v : V := (a :: b :: c' :: rest).getLast hl
    have hcl : G.Adj v a := hclose hl
    obtain ⟨p, hsup, hplen, hedg, _, hfirst⟩ := walk_of_chain a (b :: c' :: rest) hnd hch
    refine ⟨v, SimpleGraph.Walk.cons hcl p, ?_, ?_⟩
    · have hnot : s(v, a) ∉ p.edges := by
        intro hmem
        rw [Sym2.eq_swap] at hmem
        have hvb : v = b := hfirst b (c' :: rest) rfl v hmem
        have hvmem : v ∈ c' :: rest := List.getLast_mem (List.cons_ne_nil c' rest)
        rw [hvb] at hvmem
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hvmem
      have htrail : (SimpleGraph.Walk.cons hcl p).IsTrail :=
        ⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]; exact ⟨hnot, hedg⟩⟩
      have hne : SimpleGraph.Walk.cons hcl p ≠ SimpleGraph.Walk.nil := by rintro ⟨⟩
      have hsupnd : (SimpleGraph.Walk.cons hcl p).support.tail.Nodup := by
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, hsup]
        exact hnd
      exact ⟨⟨htrail, hne⟩, hsupnd⟩
    · simp [hplen]

private theorem nodup_of_nonbacktracking {V : Type*} {G : SimpleGraph V} {g : Nat}
    (hg : ∀ (v : V) (c : G.Walk v v), c.IsCycle → g ≤ c.length)
    (l : List V) (hlen : l.length ≤ g)
    (hch : l.IsChain G.Adj)
    (hnb : ∀ i (hi : i + 2 < l.length), l[i] ≠ l[i + 2]) :
    l.Nodup := by
  by_contra hnot
  have hch_get : ∀ i (hi : i + 1 < l.length), G.Adj l[i] l[i + 1] :=
    List.isChain_iff_getElem.mp hch
  have hex : ∃ d : Nat, 0 < d ∧ ∃ i : Nat, ∃ hid : i + d < l.length, l[i] = l[i + d] := by
    rw [List.Nodup, List.pairwise_iff_getElem] at hnot
    push Not at hnot
    obtain ⟨i, j, hi, hj, hij, heq⟩ := hnot
    refine ⟨j - i, by omega, i, by omega, ?_⟩
    have hidx : i + (j - i) = j := by omega
    simpa [hidx] using heq
  let d : Nat := Nat.find hex
  have hd_spec : 0 < d ∧ ∃ i : Nat, ∃ hid : i + d < l.length, l[i] = l[i + d] := Nat.find_spec hex
  have hd_min : ∀ k < d, ¬ (0 < k ∧ ∃ i : Nat, ∃ hik : i + k < l.length, l[i] = l[i + k]) :=
    fun k hk => Nat.find_min hex hk
  obtain ⟨hd_pos, i, hid, heq⟩ := hd_spec
  have hd_ne1 : d ≠ 1 := by
    intro h1
    have hadj := hch_get i (by omega)
    have heq1 : l[i] = l[i + 1] := by
      have hidx : i + d = i + 1 := by omega
      simpa [hidx] using heq
    exact G.loopless.irrefl l[i + 1] (heq1 ▸ hadj)
  have hd_ne2 : d ≠ 2 := by
    intro h2
    have heq2 : l[i] = l[i + 2] := by
      have hidx : i + d = i + 2 := by omega
      simpa [hidx] using heq
    exact hnb i (by omega) heq2
  have hd_ge3 : 3 ≤ d := by omega
  let s : List V := (l.drop i).take d
  have hs_len : s.length = d := by
    simp only [s, List.length_take, List.length_drop]
    omega
  have hs_get : ∀ (k : Nat) (hk : k < s.length), s[k] = l[i + k]'(by omega) := by
    intro k hk
    simp only [s, List.getElem_take, List.getElem_drop]
  have hs_nd : s.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro a b ha hb hab hcontra
    rw [hs_get a ha, hs_get b hb] at hcontra
    apply hd_min (b - a) (by omega)
    refine ⟨by omega, i + a, by omega, ?_⟩
    have hidx : i + a + (b - a) = i + b := by omega
    simpa [hidx] using hcontra
  have hs_ch : s.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [hs_get k (by omega), hs_get (k + 1) hk]
    have hidx : i + (k + 1) = (i + k) + 1 := by omega
    simpa [hidx] using hch_get (i + k) (by omega)
  have hs_close : ∀ hs : s ≠ [], G.Adj (s.getLast hs) (s.head hs) := by
    intro hs
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    rw [hs_get (s.length - 1) (by omega), hs_get 0 (by omega)]
    have h0 : i + 0 = i := by omega
    have h1 : i + (s.length - 1) + 1 = i + d := by omega
    have hadj := hch_get (i + (s.length - 1)) (by omega)
    simpa [h0, h1, ← heq] using hadj
  obtain ⟨v, c, hcyc, hclen⟩ := cycle_of_closed_chain s (by omega) hs_nd hs_ch hs_close
  have hge := hg v c hcyc
  omega

private theorem eq_of_nonbacktracking_same_ends {V : Type*} {G : SimpleGraph V} {g : Nat}
    (hg : ∀ (v : V) (c : G.Walk v v), c.IsCycle → g ≤ c.length) :
    ∀ (n : Nat) (p q : List V) (hp : p ≠ []) (hq : q ≠ []),
      p.length + q.length ≤ n →
      p.length + q.length - 1 ≤ g →
      p.IsChain G.Adj → q.IsChain G.Adj →
      (∀ i (hi : i + 2 < p.length), p[i] ≠ p[i + 2]) →
      (∀ i (hi : i + 2 < q.length), q[i] ≠ q[i + 2]) →
      p.head hp = q.head hq →
      p.getLast hp = q.getLast hq →
      p = q
  | 0, p, q, hp, hq, hsum, _, _, _, _, _, _, _ => by
    have h1 : 0 < p.length := List.length_pos_iff.mpr hp
    have h2 : 0 < q.length := List.length_pos_iff.mpr hq
    omega
  | n + 1, p, q, hp, hq, hsum, hg_le, hch_p, hch_q, hnb_p, hnb_q, hhd, hgl => by
    have hp_pos : 1 ≤ p.length := List.length_pos_iff.mpr hp
    have hq_pos : 1 ≤ q.length := List.length_pos_iff.mpr hq
    by_cases hp1 : p.length = 1
    · by_cases hq1 : q.length = 1
      · match p, q with
        | [a], [b] =>
          simp only [List.head_cons] at hhd
          rw [hhd]
        | [], _ => exact absurd rfl hp
        | _, [] => exact absurd rfl hq
        | _ :: _ :: _, _ => simp at hp1
        | _, _ :: _ :: _ => simp at hq1
      · exfalso
        have hq_nd := nodup_of_nonbacktracking hg q (by omega) hch_q hnb_q
        rw [List.Nodup, List.pairwise_iff_getElem] at hq_nd
        have hne := hq_nd 0 (q.length - 1) (by omega) (by omega) (by omega)
        have hp_eq : p.head hp = p.getLast hp := by
          rw [List.head_eq_getElem, List.getLast_eq_getElem]
          congr 1; omega
        rw [← List.head_eq_getElem hq, ← List.getLast_eq_getElem hq] at hne
        exact hne (by rw [← hhd, hp_eq, hgl])
    · by_cases hq1 : q.length = 1
      · exfalso
        have hp_nd := nodup_of_nonbacktracking hg p (by omega) hch_p hnb_p
        rw [List.Nodup, List.pairwise_iff_getElem] at hp_nd
        have hne := hp_nd 0 (p.length - 1) (by omega) (by omega) (by omega)
        have hq_eq : q.head hq = q.getLast hq := by
          rw [List.head_eq_getElem, List.getLast_eq_getElem]
          congr 1; omega
        rw [← List.head_eq_getElem hp, ← List.getLast_eq_getElem hp] at hne
        exact hne (by rw [hhd, hq_eq, ← hgl])
      · have hp2 : 2 ≤ p.length := by omega
        have hq2 : 2 ≤ q.length := by omega
        by_cases hprev : p[p.length - 2]'(by omega) = q[q.length - 2]'(by omega)
        · let p' : List V := p.dropLast
          let q' : List V := q.dropLast
          have hp'_len : p'.length = p.length - 1 := List.length_dropLast
          have hq'_len : q'.length = q.length - 1 := List.length_dropLast
          have hp'ne : p' ≠ [] := List.length_pos_iff.mp (by omega)
          have hq'ne : q' ≠ [] := List.length_pos_iff.mp (by omega)
          have hp'_get : ∀ k (hk : k < p'.length), p'[k] = p[k]'(by omega) := fun k hk =>
            List.getElem_dropLast (i := k) (h := hk)
          have hq'_get : ∀ k (hk : k < q'.length), q'[k] = q[k]'(by omega) := fun k hk =>
            List.getElem_dropLast (i := k) (h := hk)
          have hch_p' : p'.IsChain G.Adj := by
            rw [List.isChain_iff_getElem]
            intro k hk
            rw [hp'_get k (by omega), hp'_get (k + 1) hk]
            exact List.isChain_iff_getElem.mp hch_p k (by omega)
          have hch_q' : q'.IsChain G.Adj := by
            rw [List.isChain_iff_getElem]
            intro k hk
            rw [hq'_get k (by omega), hq'_get (k + 1) hk]
            exact List.isChain_iff_getElem.mp hch_q k (by omega)
          have hnb_p' : ∀ i (hi : i + 2 < p'.length), p'[i] ≠ p'[i + 2] := by
            intro i hi
            rw [hp'_get i (by omega), hp'_get (i + 2) hi]
            exact hnb_p i (by omega)
          have hnb_q' : ∀ i (hi : i + 2 < q'.length), q'[i] ≠ q'[i + 2] := by
            intro i hi
            rw [hq'_get i (by omega), hq'_get (i + 2) hi]
            exact hnb_q i (by omega)
          have hhd' : p'.head hp'ne = q'.head hq'ne := by
            rw [List.head_eq_getElem, List.head_eq_getElem, hp'_get 0 (by omega), hq'_get 0 (by omega)]
            rw [← List.head_eq_getElem hp, ← List.head_eq_getElem hq]
            exact hhd
          have hgl' : p'.getLast hp'ne = q'.getLast hq'ne := by
            rw [List.getLast_eq_getElem, List.getLast_eq_getElem,
                hp'_get (p'.length - 1) (by omega), hq'_get (q'.length - 1) (by omega)]
            have hi1 : p'.length - 1 = p.length - 2 := by omega
            have hi2 : q'.length - 1 = q.length - 2 := by omega
            simpa [hi1, hi2] using hprev
          have heq' : p' = q' :=
            eq_of_nonbacktracking_same_ends hg n p' q' hp'ne hq'ne
              (by omega) (by omega) hch_p' hch_q' hnb_p' hnb_q' hhd' hgl'
          rw [← List.dropLast_append_getLast hp, ← List.dropLast_append_getLast hq]
          exact congrArg₂ (· ++ [·]) heq' hgl
        · exfalso
          let w : List V := p ++ q.reverse.tail
          have hw_len : w.length = p.length + q.length - 1 := by
            simp only [w, List.length_append, List.length_tail, List.length_reverse]
            omega
          have hw_left : ∀ k (hk : k < p.length), w[k]'(by omega) = p[k] := by
            intro k hk
            simp only [w, List.getElem_append_left hk]
          have hw_right : ∀ k (hk1 : p.length - 1 ≤ k) (hk2 : k < w.length),
              w[k]'hk2 = q[p.length + q.length - 2 - k]'(by omega) := by
            intro k hk1 hk2
            by_cases hlt : k < p.length
            · have hkeq : k = p.length - 1 := by omega
              subst hkeq
              rw [hw_left (p.length - 1) hlt]
              have hidx1 : p.length + q.length - 2 - (p.length - 1) = q.length - 1 := by omega
              have hgl_eq : p[p.length - 1]'(by omega) = q[q.length - 1]'(by omega) := by
                rw [← List.getLast_eq_getElem hp, ← List.getLast_eq_getElem hq]; exact hgl
              simpa [hidx1] using hgl_eq
            · have hge : p.length ≤ k := by omega
              simp only [w, List.getElem_append_right hge, List.getElem_tail, List.getElem_reverse]
              congr 1; omega
          have hch_p_get := List.isChain_iff_getElem.mp hch_p
          have hch_q_get := List.isChain_iff_getElem.mp hch_q
          have hw_ch : w.IsChain G.Adj := by
            rw [List.isChain_iff_getElem]
            intro k hk
            by_cases hlt : k + 1 < p.length
            · rw [hw_left k (by omega), hw_left (k + 1) hlt]
              exact hch_p_get k hlt
            · rw [hw_right k (by omega) (by omega), hw_right (k + 1) (by omega) hk]
              have hidx : p.length + q.length - 2 - k = (p.length + q.length - 2 - (k + 1)) + 1 := by omega
              simpa [hidx] using (hch_q_get (p.length + q.length - 2 - (k + 1)) (by omega)).symm
          have hw_nb : ∀ k (hk : k + 2 < w.length), w[k] ≠ w[k + 2] := by
            intro k hk
            by_cases hlt : k + 2 < p.length
            · rw [hw_left k (by omega), hw_left (k + 2) hlt]
              exact hnb_p k hlt
            · by_cases hmid : k = p.length - 2
              · subst hmid
                rw [hw_left (p.length - 2) (by omega), hw_right (p.length - 2 + 2) (by omega) hk]
                have hidx2 : p.length + q.length - 2 - (p.length - 2 + 2) = q.length - 2 := by omega
                simpa [hidx2] using hprev
              · rw [hw_right k (by omega) (by omega), hw_right (k + 2) (by omega) hk]
                have hidx : p.length + q.length - 2 - k = (p.length + q.length - 2 - (k + 2)) + 2 := by omega
                simpa [hidx] using (hnb_q (p.length + q.length - 2 - (k + 2)) (by omega)).symm
          have hw_nd := nodup_of_nonbacktracking hg w (by omega) hw_ch hw_nb
          rw [List.Nodup, List.pairwise_iff_getElem] at hw_nd
          have hne := hw_nd 0 (w.length - 1) (by omega) (by omega) (by omega)
          rw [hw_left 0 (by omega), hw_right (w.length - 1) (by omega) (by omega)] at hne
          have hidx0 : p.length + q.length - 2 - (w.length - 1) = 0 := by omega
          have hhd_eq : p[0]'(by omega) = q[0]'(by omega) := by
            rw [← List.head_eq_getElem hp, ← List.head_eq_getElem hq]; exact hhd
          exact hne (by simpa [hidx0] using hhd_eq)

private theorem exists_two_fresh_nbrs {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (u : V) (S : Finset V)
    (hS : (G.neighborFinset u ∩ S).card ≤ 1) :
    ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj u w1 ∧ G.Adj u w2 ∧ w1 ∉ S ∧ w2 ∉ S := by
  have hdeg : 3 ≤ (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hmin.trans (G.minDegree_le_degree u)
  have hsd : 2 ≤ (G.neighborFinset u \ S).card := by
    have hpart := Finset.card_inter_add_card_sdiff (G.neighborFinset u) S
    omega
  obtain ⟨w1, hw1, w2, hw2, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u \ S).card)
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw1 hw2
  exact ⟨w1, w2, hne, hw1.1, hw2.1, hw1.2, hw2.2⟩

private theorem exists_four_nbrs {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (v0 : V) (hdeg : 4 ≤ G.degree v0) :
    ∃ g : Fin 4 → V, (∀ i, G.Adj v0 (g i)) ∧ Function.Injective g := by
  have hcard : 4 ≤ (G.neighborFinset v0).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin 4 ≃ T := (T.equivFinOfCardEq hTcard).symm
  refine ⟨fun i => (e i).1, fun i => ?_, ?_⟩
  · exact (SimpleGraph.mem_neighborFinset G v0 (e i).1).mp (hTsub (e i).2)
  · intro i j hij
    exact e.injective (Subtype.ext hij)

private theorem exists_two_children {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (u p : V) :
    ∃ f : Fin 2 → V, Function.Injective f ∧ (∀ r, G.Adj u (f r)) ∧ (∀ r, f r ≠ p) := by
  have hS : (G.neighborFinset u ∩ ({p} : Finset V)).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  obtain ⟨w0, w1, hne, h0, h1, hp0, hp1⟩ := exists_two_fresh_nbrs hmin u {p} hS
  rw [Finset.mem_singleton] at hp0 hp1
  refine ⟨fun r => if r = 0 then w0 else w1, ?_, ?_, ?_⟩
  · intro r s hrs
    fin_cases r <;> fin_cases s
    · rfl
    · exact absurd hrs hne
    · exact absurd hrs hne.symm
    · rfl
  · intro r; fin_cases r <;> simpa
  · intro r; fin_cases r <;> simpa

theorem noncubic_girth7_card_ge_29 {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hv4 : ∃ v0 : V, 4 ≤ G.degree v0)
    (hg7 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) :
    29 ≤ Fintype.card V := by
  obtain ⟨v0, hv0⟩ := hv4
  obtain ⟨a, ha_adj, ha_inj⟩ := exists_four_nbrs v0 hv0
  choose b hb_inj hb_adj hb_ne using fun i : Fin 4 => exists_two_children hmin (a i) v0
  choose c hc_inj hc_adj hc_ne using fun (i : Fin 4) (r : Fin 2) =>
    exists_two_children hmin (b i r) (a i)
  let T3 := Unit ⊕ Fin 4 ⊕ (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2 × Fin 2)
  let walkOf : T3 → List V
    | Sum.inl () => [v0]
    | Sum.inr (Sum.inl i) => [v0, a i]
    | Sum.inr (Sum.inr (Sum.inl (i, r))) => [v0, a i, b i r]
    | Sum.inr (Sum.inr (Sum.inr (i, r, s))) => [v0, a i, b i r, c i r s]
  have hwalk_ne : ∀ x : T3, walkOf x ≠ [] := by
    rintro (_ | _ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> exact List.cons_ne_nil _ _
  have hwalk_len : ∀ x : T3, (walkOf x).length ≤ 4 := by
    rintro (_ | _ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> simp [walkOf]
  have hwalk_hd : ∀ x : T3, (walkOf x).head (hwalk_ne x) = v0 := by
    rintro (_ | _ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> rfl
  have hwalk_ch : ∀ x : T3, (walkOf x).IsChain G.Adj := by
    rintro (_ | i | ⟨i, r⟩ | ⟨i, r, s⟩)
    · simp [walkOf]
    · simp [walkOf, ha_adj i]
    · simp [walkOf, ha_adj i, hb_adj i r]
    · simp [walkOf, ha_adj i, hb_adj i r, hc_adj i r s]
  have hwalk_nb : ∀ (x : T3) (k : Nat) (hk : k + 2 < (walkOf x).length),
      (walkOf x)[k] ≠ (walkOf x)[k + 2] := by
    rintro (_ | i | ⟨i, r⟩ | ⟨i, r, s⟩) k hk
    · simp [walkOf] at hk
    · simp [walkOf] at hk
    · simp only [walkOf, List.length_cons, List.length_nil] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact (hb_ne i r).symm
    · simp only [walkOf, List.length_cons, List.length_nil] at hk
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact (hb_ne i r).symm
      · exact (hc_ne i r s).symm
  have hwalk_inj : Function.Injective walkOf := by
    intro x y hxy
    rcases x with ⟨⟩ | i1 | ⟨i1, r1⟩ | ⟨i1, r1, s1⟩ <;>
      rcases y with ⟨⟩ | i2 | ⟨i2, r2⟩ | ⟨i2, r2, s2⟩
    all_goals try (have hl := congrArg List.length hxy; simp [walkOf] at hl)
    · rfl
    · simp only [walkOf, List.cons.injEq, true_and, and_true] at hxy
      rw [ha_inj hxy]
    · simp only [walkOf, List.cons.injEq, true_and, and_true] at hxy
      have hi : i1 = i2 := ha_inj hxy.1
      subst hi
      rw [hb_inj i1 hxy.2]
    · simp only [walkOf, List.cons.injEq, true_and, and_true] at hxy
      have hi : i1 = i2 := ha_inj hxy.1
      subst hi
      have hr : r1 = r2 := hb_inj i1 hxy.2.1
      subst hr
      rw [hc_inj i1 r1 hxy.2.2]
  let endOf : T3 → V := fun x => (walkOf x).getLast (hwalk_ne x)
  have hend_inj : Function.Injective endOf := by
    intro x y hxy
    apply hwalk_inj
    exact eq_of_nonbacktracking_same_ends hg7 8 (walkOf x) (walkOf y) (hwalk_ne x) (hwalk_ne y)
      (by have := hwalk_len x; have := hwalk_len y; omega)
      (by have := hwalk_len x; have := hwalk_len y; omega)
      (hwalk_ch x) (hwalk_ch y) (hwalk_nb x) (hwalk_nb y)
      (by rw [hwalk_hd x, hwalk_hd y]) hxy
  have hcardT : Fintype.card T3 = 29 := by
    simp [T3]
  calc 29 = Fintype.card T3 := hcardT.symm
    _ ≤ Fintype.card V := Fintype.card_le_of_injective endOf hend_inj

theorem noncubic_girth9_card_ge_61 {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hv4 : ∃ v0 : V, 4 ≤ G.degree v0)
    (hg9 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → 9 ≤ c.length) :
    61 ≤ Fintype.card V := by
  obtain ⟨v0, hv0⟩ := hv4
  obtain ⟨a, ha_adj, ha_inj⟩ := exists_four_nbrs v0 hv0
  choose b hb_inj hb_adj hb_ne using fun i : Fin 4 => exists_two_children hmin (a i) v0
  choose c hc_inj hc_adj hc_ne using fun (i : Fin 4) (r : Fin 2) =>
    exists_two_children hmin (b i r) (a i)
  choose d hd_inj hd_adj hd_ne using fun (i : Fin 4) (r s : Fin 2) =>
    exists_two_children hmin (c i r s) (b i r)
  let T4 :=
    Unit ⊕ Fin 4 ⊕ (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2 × Fin 2) ⊕ (Fin 4 × Fin 2 × Fin 2 × Fin 2)
  let walkOf : T4 → List V
    | Sum.inl () => [v0]
    | Sum.inr (Sum.inl i) => [v0, a i]
    | Sum.inr (Sum.inr (Sum.inl (i, r))) => [v0, a i, b i r]
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, r, s)))) => [v0, a i, b i r, c i r s]
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, r, s, t)))) => [v0, a i, b i r, c i r s, d i r s t]
  have hwalk_ne : ∀ x : T4, walkOf x ≠ [] := by
    rintro (_ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩) <;> exact List.cons_ne_nil _ _
  have hwalk_len : ∀ x : T4, (walkOf x).length ≤ 5 := by
    rintro (_ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩) <;> simp [walkOf]
  have hwalk_hd : ∀ x : T4, (walkOf x).head (hwalk_ne x) = v0 := by
    rintro (_ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩) <;> rfl
  have hwalk_ch : ∀ x : T4, (walkOf x).IsChain G.Adj := by
    rintro (_ | i | ⟨i, r⟩ | ⟨i, r, s⟩ | ⟨i, r, s, t⟩)
    · simp [walkOf]
    · simp [walkOf, ha_adj i]
    · simp [walkOf, ha_adj i, hb_adj i r]
    · simp [walkOf, ha_adj i, hb_adj i r, hc_adj i r s]
    · simp [walkOf, ha_adj i, hb_adj i r, hc_adj i r s, hd_adj i r s t]
  have hwalk_nb : ∀ (x : T4) (k : Nat) (hk : k + 2 < (walkOf x).length),
      (walkOf x)[k] ≠ (walkOf x)[k + 2] := by
    rintro (_ | i | ⟨i, r⟩ | ⟨i, r, s⟩ | ⟨i, r, s, t⟩) k hk
    · simp [walkOf] at hk
    · simp [walkOf] at hk
    · simp only [walkOf, List.length_cons, List.length_nil] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact (hb_ne i r).symm
    · simp only [walkOf, List.length_cons, List.length_nil] at hk
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact (hb_ne i r).symm
      · exact (hc_ne i r s).symm
    · simp only [walkOf, List.length_cons, List.length_nil] at hk
      have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk012 with rfl | rfl | rfl
      · exact (hb_ne i r).symm
      · exact (hc_ne i r s).symm
      · exact (hd_ne i r s t).symm
  have hwalk_inj : Function.Injective walkOf := by
    intro x y hxy
    rcases x with ⟨⟩ | i1 | ⟨i1, r1⟩ | ⟨i1, r1, s1⟩ | ⟨i1, r1, s1, t1⟩ <;>
      rcases y with ⟨⟩ | i2 | ⟨i2, r2⟩ | ⟨i2, r2, s2⟩ | ⟨i2, r2, s2, t2⟩
    all_goals try (have hl := congrArg List.length hxy; simp [walkOf] at hl)
    · rfl
    · simp only [walkOf, List.cons.injEq, true_and, and_true] at hxy
      rw [ha_inj hxy]
    · simp only [walkOf, List.cons.injEq, true_and, and_true] at hxy
      have hi : i1 = i2 := ha_inj hxy.1
      subst hi
      rw [hb_inj i1 hxy.2]
    · simp only [walkOf, List.cons.injEq, true_and, and_true] at hxy
      have hi : i1 = i2 := ha_inj hxy.1
      subst hi
      have hr : r1 = r2 := hb_inj i1 hxy.2.1
      subst hr
      rw [hc_inj i1 r1 hxy.2.2]
    · simp only [walkOf, List.cons.injEq, true_and, and_true] at hxy
      have hi : i1 = i2 := ha_inj hxy.1
      subst hi
      have hr : r1 = r2 := hb_inj i1 hxy.2.1
      subst hr
      have hs : s1 = s2 := hc_inj i1 r1 hxy.2.2.1
      subst hs
      rw [hd_inj i1 r1 s1 hxy.2.2.2]
  let endOf : T4 → V := fun x => (walkOf x).getLast (hwalk_ne x)
  have hend_inj : Function.Injective endOf := by
    intro x y hxy
    apply hwalk_inj
    exact eq_of_nonbacktracking_same_ends hg9 10 (walkOf x) (walkOf y) (hwalk_ne x) (hwalk_ne y)
      (by have := hwalk_len x; have := hwalk_len y; omega)
      (by have := hwalk_len x; have := hwalk_len y; omega)
      (hwalk_ch x) (hwalk_ch y) (hwalk_nb x) (hwalk_nb y)
      (by rw [hwalk_hd x, hwalk_hd y]) hxy
  have hcardT : Fintype.card T4 = 61 := by
    simp [T4]
  calc 61 = Fintype.card T4 := hcardT.symm
    _ ≤ Fintype.card V := Fintype.card_le_of_injective endOf hend_inj

private theorem sep_of_hc4 {V : Type*} {G : SimpleGraph V}
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    {v u1 u2 w : V} (h1 : G.Adj v u1) (h2 : G.Adj v u2) (hne : u1 ≠ u2)
    (hw1 : G.Adj u1 w) (hw2 : G.Adj u2 w) : w = v := by
  rcases hc4 v u1 w u2 h1 hw1 hw2.symm h2.symm with h | h
  · exact h.symm
  · exact absurd h hne

private theorem trifree_base_ok {V : Type*} {G : SimpleGraph V}
    (v0 : V) (g : Fin 4 → V) (h : Fin 4 → Fin 2 → V)
    (hg_adj : ∀ i, G.Adj v0 (g i))
    (hg_inj : Function.Injective g)
    (hh_adj : ∀ i r, G.Adj (g i) (h i r))
    (hh_R : ∀ i r, h i r ≠ v0 ∧ ∀ j, h i r ≠ g j)
    (hh_inj : ∀ i j r s, h i r = h j s → i = j ∧ r = s)
    (σ : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 2)) :
    (∀ ⦃i j⦄, i < 13 → j < 13 →
      (if hA : 1 ≤ i ∧ i ≤ 4 then g (σ ⟨i - 1, by omega⟩)
       else if hB : 5 ≤ i ∧ i ≤ 12 then h (σ ⟨(i - 5) / 2, by omega⟩) (τ ⟨(i - 5) / 2, by omega⟩ ⟨(i - 5) % 2, by omega⟩)
       else v0) =
      (if hA : 1 ≤ j ∧ j ≤ 4 then g (σ ⟨j - 1, by omega⟩)
       else if hB : 5 ≤ j ∧ j ≤ 12 then h (σ ⟨(j - 5) / 2, by omega⟩) (τ ⟨(j - 5) / 2, by omega⟩ ⟨(j - 5) % 2, by omega⟩)
       else v0) → i = j) ∧
    (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)),
      e.1 < 13 ∧ e.2 < 13 ∧
      G.Adj
        (if hA : 1 ≤ e.1 ∧ e.1 ≤ 4 then g (σ ⟨e.1 - 1, by omega⟩)
         else if hB : 5 ≤ e.1 ∧ e.1 ≤ 12 then h (σ ⟨(e.1 - 5) / 2, by omega⟩) (τ ⟨(e.1 - 5) / 2, by omega⟩ ⟨(e.1 - 5) % 2, by omega⟩)
         else v0)
        (if hA : 1 ≤ e.2 ∧ e.2 ≤ 4 then g (σ ⟨e.2 - 1, by omega⟩)
         else if hB : 5 ≤ e.2 ∧ e.2 ≤ 12 then h (σ ⟨(e.2 - 5) / 2, by omega⟩) (τ ⟨(e.2 - 5) / 2, by omega⟩ ⟨(e.2 - 5) % 2, by omega⟩)
         else v0)) := by
  have hpi : Function.Injective (fun i => g (σ i)) := hg_inj.comp σ.injective
  have hqi : ∀ i j r s, h (σ i) (τ i r) = h (σ j) (τ j s) → i = j ∧ r = s := by
    intro i j r s heq
    obtain ⟨h1', h2'⟩ := hh_inj _ _ _ _ heq
    have hij : i = j := σ.injective h1'
    subst hij
    exact ⟨rfl, (τ i).injective h2'⟩
  refine ⟨?_, ?_⟩
  · intro i j hi hj heq
    split_ifs at heq with hi1 hi2 hj1 hj2
    all_goals first
      | omega
      | exact absurd heq (hg_adj _).ne
      | exact absurd heq (hg_adj _).ne.symm
      | exact absurd heq (hh_R _ _).1
      | exact absurd heq (hh_R _ _).1.symm
      | exact absurd heq ((hh_R _ _).2 _)
      | exact absurd heq ((hh_R _ _).2 _).symm
      | (have h' := congrArg Fin.val (hpi heq); dsimp at h'; omega)
      | (obtain ⟨ha', hb'⟩ := hqi _ _ _ _ heq
         have h1' := congrArg Fin.val ha'; have h2' := congrArg Fin.val hb'
         dsimp at h1' h2'; omega)
  · have hspec : ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧
        ((e.1 = 0 ∧ 1 ≤ e.2 ∧ e.2 ≤ 4) ∨
         (1 ≤ e.1 ∧ e.1 ≤ 4 ∧ 5 ≤ e.2 ∧ e.2 ≤ 12 ∧ (e.2 - 5) / 2 = e.1 - 1)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with ⟨rfl, hlo, hhi⟩ | ⟨hlo1, hhi1, hlo2, hhi2, hdiv⟩
    · rw [dif_neg (by omega), dif_neg (by omega), dif_pos ⟨hlo, hhi⟩]
      exact hg_adj _
    · rw [dif_pos ⟨hlo1, hhi1⟩, dif_neg (by omega), dif_pos ⟨hlo2, hhi2⟩]
      have : (⟨(v - 5) / 2, by omega⟩ : Fin 4) = ⟨u - 1, by omega⟩ := by ext; dsimp; omega
      rw [this]; exact hh_adj _ _

private theorem trifree_cross_patterns {V : Type*} {G : SimpleGraph V}
    (v0 : V) (g : Fin 4 → V) (h : Fin 4 → Fin 2 → V)
    (hg_adj : ∀ i, G.Adj v0 (g i))
    (hg_inj : Function.Injective g)
    (hh_adj : ∀ i r, G.Adj (g i) (h i r))
    (hh_R : ∀ i r, h i r ≠ v0 ∧ ∀ j, h i r ≠ g j)
    (hh_inj : ∀ i j r s, h i r = h j s → i = j ∧ r = s)
    (h57 : G.Adj (h 0 0) (h 1 0)) :
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (5, 9)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (6, 9)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 9), (7, 9), (5, 10), (7, 10), (5, 11), (7, 11), (5, 12), (7, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (9, 11)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 9), (5, 10), (5, 11), (5, 12), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 9), (5, 10), (5, 11), (5, 12), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) := by
  by_cases hc3a1 : ∃ (b1 b2 : Bool) (s : Fin 2),
      G.Adj (h (if b1 then 1 else 0) 0) (h (if b2 then 3 else 2) s)
  · left
    obtain ⟨b1, b2, s1, hadj1⟩ := hc3a1
    let ρ1 : Equiv.Perm (Fin 4) := if b1 then Equiv.swap 0 1 else 1
    let ρ2 : Equiv.Perm (Fin 4) := if b2 then Equiv.swap 2 3 else 1
    let ρ : Equiv.Perm (Fin 4) := ρ1.trans ρ2
    let τ : Fin 4 → Equiv.Perm (Fin 2) := fun k =>
      if k = 2 then Equiv.swap 0 s1 else 1
    obtain ⟨hinj, hedge⟩ :=
      trifree_base_ok v0 g h hg_adj hg_inj hh_adj hh_R hh_inj ρ τ
    have hρ0 : ρ 0 = if b1 then 1 else 0 := by cases b1 <;> cases b2 <;> decide
    have hρ1 : ρ 1 = if b1 then 0 else 1 := by cases b1 <;> cases b2 <;> decide
    have hρ2 : ρ 2 = if b2 then 3 else 2 := by cases b1 <;> cases b2 <;> decide
    refine ⟨_, hinj, ?_, fun _ he => nomatch he⟩
    intro e he
    have he' : e = (5, 7) ∨ e = (5, 9) ∨
        e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)) := by
      revert e he; decide
    rcases he' with rfl | rfl | hmem
    · refine ⟨by decide, by decide, ?_⟩
      rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
      change G.Adj (h (ρ 0) (τ 0 0)) (h (ρ 1) (τ 1 0))
      have h0 : τ 0 0 = 0 := by simp [τ]
      have h1 : τ 1 0 = 0 := by simp [τ]
      rw [h0, h1, hρ0, hρ1]
      cases b1
      · exact h57
      · exact h57.symm
    · refine ⟨by decide, by decide, ?_⟩
      rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
      change G.Adj (h (ρ 0) (τ 0 0)) (h (ρ 2) (τ 2 0))
      have h0 : τ 0 0 = 0 := by simp [τ]
      have h2 : τ 2 0 = s1 := by simp [τ]
      rw [h0, h2, hρ0, hρ2]
      exact hadj1
    · exact hedge e hmem
  · push Not at hc3a1
    by_cases hc3a2 : ∃ (b1 b2 : Bool) (s : Fin 2),
        G.Adj (h (if b1 then 1 else 0) 1) (h (if b2 then 3 else 2) s)
    · right; left
      obtain ⟨b1, b2, s1, hadj2⟩ := hc3a2
      let ρ1 : Equiv.Perm (Fin 4) := if b1 then Equiv.swap 0 1 else 1
      let ρ2 : Equiv.Perm (Fin 4) := if b2 then Equiv.swap 2 3 else 1
      let ρ : Equiv.Perm (Fin 4) := ρ1.trans ρ2
      let τ : Fin 4 → Equiv.Perm (Fin 2) := fun k =>
        if k = 2 then Equiv.swap 0 s1 else 1
      obtain ⟨hinj, hedge⟩ :=
        trifree_base_ok v0 g h hg_adj hg_inj hh_adj hh_R hh_inj ρ τ
      have hρ0 : ρ 0 = if b1 then 1 else 0 := by cases b1 <;> cases b2 <;> decide
      have hρ1 : ρ 1 = if b1 then 0 else 1 := by cases b1 <;> cases b2 <;> decide
      have hρ2 : ρ 2 = if b2 then 3 else 2 := by cases b1 <;> cases b2 <;> decide
      have hρ3 : ρ 3 = if b2 then 2 else 3 := by cases b1 <;> cases b2 <;> decide
      refine ⟨_, hinj, ?_, ?_⟩
      · intro e he
        have he' : e = (5, 7) ∨ e = (6, 9) ∨
            e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)) := by
          revert e he; decide
        rcases he' with rfl | rfl | hmem
        · refine ⟨by decide, by decide, ?_⟩
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          change G.Adj (h (ρ 0) (τ 0 0)) (h (ρ 1) (τ 1 0))
          have h0 : τ 0 0 = 0 := by simp [τ]
          have h1 : τ 1 0 = 0 := by simp [τ]
          rw [h0, h1, hρ0, hρ1]
          cases b1
          · exact h57
          · exact h57.symm
        · refine ⟨by decide, by decide, ?_⟩
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          change G.Adj (h (ρ 0) (τ 0 1)) (h (ρ 2) (τ 2 0))
          have h0 : τ 0 1 = 1 := by simp [τ]
          have h2 : τ 2 0 = s1 := by simp [τ]
          rw [h0, h2, hρ0, hρ2]
          exact hadj2
        · exact hedge e hmem
      · intro e he
        have he' : e.1 < 13 ∧ e.2 < 13 ∧ (e.1 = 5 ∨ e.1 = 7) ∧ 9 ≤ e.2 ∧ e.2 ≤ 12 := by
          revert e he; decide
        obtain ⟨h1e, h2e, he1, hlo2, hhi2⟩ := he'
        refine ⟨h1e, h2e, ?_⟩
        rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hmod : (⟨(e.1 - 5) % 2, by omega⟩ : Fin 2) = 0 := by ext; dsimp; omega
        have hdiv1 : (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 0 ∨ (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 1 := by
          rcases he1 with h5 | h7
          · left; ext; dsimp; omega
          · right; ext; dsimp; omega
        have hdiv2 : (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 2 ∨ (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 3 := by
          have : (e.2 - 5) / 2 = 2 ∨ (e.2 - 5) / 2 = 3 := by omega
          rcases this with h2' | h3'
          · left; ext; dsimp; exact h2'
          · right; ext; dsimp; exact h3'
        rw [hmod]
        rcases hdiv1 with hL | hL <;> rcases hdiv2 with hR | hR <;> rw [hL, hR]
        · have hA : τ 0 0 = 0 := by simp [τ]
          rw [hA, hρ0, hρ2]; exact hc3a1 b1 b2 _
        · have hA : τ 0 0 = 0 := by simp [τ]
          have hB : ρ 3 = if !b2 then 3 else 2 := by cases b2 <;> simpa using hρ3
          rw [hA, hρ0, hB]; exact hc3a1 b1 (!b2) _
        · have hA : τ 1 0 = 0 := by simp [τ]
          have hB : ρ 1 = if !b1 then 1 else 0 := by cases b1 <;> simpa using hρ1
          rw [hA, hB, hρ2]; exact hc3a1 (!b1) b2 _
        · have hA : τ 1 0 = 0 := by simp [τ]
          have hB1 : ρ 1 = if !b1 then 1 else 0 := by cases b1 <;> simpa using hρ1
          have hB2 : ρ 3 = if !b2 then 3 else 2 := by cases b2 <;> simpa using hρ3
          rw [hA, hB1, hB2]; exact hc3a1 (!b1) (!b2) _
    · push Not at hc3a2
      have hno_12_34 : ∀ (i j : Fin 4) (r s : Fin 2), (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
          ¬ G.Adj (h i r) (h j s) := by
        intro i j r s hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> fin_cases r
        · exact hc3a1 false false s
        · exact hc3a2 false false s
        · exact hc3a1 false true s
        · exact hc3a2 false true s
        · exact hc3a1 true false s
        · exact hc3a2 true false s
        · exact hc3a1 true true s
        · exact hc3a2 true true s
      by_cases hc3a3 : ∃ r s : Fin 2, G.Adj (h 2 r) (h 3 s)
      · right; right; left
        obtain ⟨r1, s1, hadj3⟩ := hc3a3
        let τ : Fin 4 → Equiv.Perm (Fin 2) := fun k =>
          if k = 2 then Equiv.swap 0 r1 else if k = 3 then Equiv.swap 0 s1 else 1
        obtain ⟨hinj, hedge⟩ :=
          trifree_base_ok v0 g h hg_adj hg_inj hh_adj hh_R hh_inj 1 τ
        refine ⟨_, hinj, ?_, ?_⟩
        · intro e he
          have he' : e = (5, 7) ∨ e = (9, 11) ∨
              e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)) := by
            revert e he; decide
          rcases he' with rfl | rfl | hmem
          · refine ⟨by decide, by decide, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            change G.Adj (h 0 (τ 0 0)) (h 1 (τ 1 0))
            have h0 : τ 0 0 = 0 := by simp [τ]
            have h1 : τ 1 0 = 0 := by simp [τ]
            rw [h0, h1]; exact h57
          · refine ⟨by decide, by decide, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            change G.Adj (h 2 (τ 2 0)) (h 3 (τ 3 0))
            have h2 : τ 2 0 = r1 := by simp [τ]
            have h3 : τ 3 0 = s1 := by simp [τ]
            rw [h2, h3]; exact hadj3
          · exact hedge e hmem
        · intro e he
          have he' : e.1 < 13 ∧ e.2 < 13 ∧ 5 ≤ e.1 ∧ e.1 ≤ 8 ∧ 9 ≤ e.2 ∧ e.2 ≤ 12 := by
            revert e he; decide
          obtain ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩ := he'
          refine ⟨h1e, h2e, ?_⟩
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hi : (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 0 ∨ (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 1 := by
            have : (e.1 - 5) / 2 = 0 ∨ (e.1 - 5) / 2 = 1 := by omega
            rcases this with h0' | h1'
            · left; ext; dsimp; exact h0'
            · right; ext; dsimp; exact h1'
          have hj : (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 2 ∨ (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 3 := by
            have : (e.2 - 5) / 2 = 2 ∨ (e.2 - 5) / 2 = 3 := by omega
            rcases this with h2' | h3'
            · left; ext; dsimp; exact h2'
            · right; ext; dsimp; exact h3'
          exact hno_12_34 _ _ _ _ hi hj
      · right; right; right
        push Not at hc3a3
        obtain ⟨hinj, hedge⟩ :=
          trifree_base_ok v0 g h hg_adj hg_inj hh_adj hh_R hh_inj 1 (fun _ => 1)
        refine ⟨_, hinj, ?_, ?_⟩
        · intro e he
          have he' : e = (5, 7) ∨
              e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)] : List (Nat × Nat)) := by
            revert e he; decide
          rcases he' with rfl | hmem
          · refine ⟨by decide, by decide, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            exact h57
          · exact hedge e hmem
        · intro e he
          have he' :
              (e.1 < 13 ∧ e.2 < 13 ∧ 5 ≤ e.1 ∧ e.1 ≤ 8 ∧ 9 ≤ e.2 ∧ e.2 ≤ 12) ∨
              (e.1 < 13 ∧ e.2 < 13 ∧ 9 ≤ e.1 ∧ e.1 ≤ 10 ∧ 11 ≤ e.2 ∧ e.2 ≤ 12) := by
            revert e he; decide
          rcases he' with ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩ | ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩
          · refine ⟨h1e, h2e, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hi : (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 0 ∨ (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 1 := by
              have : (e.1 - 5) / 2 = 0 ∨ (e.1 - 5) / 2 = 1 := by omega
              rcases this with h0' | h1'
              · left; ext; dsimp; exact h0'
              · right; ext; dsimp; exact h1'
            have hj : (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 2 ∨ (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 3 := by
              have : (e.2 - 5) / 2 = 2 ∨ (e.2 - 5) / 2 = 3 := by omega
              rcases this with h2' | h3'
              · left; ext; dsimp; exact h2'
              · right; ext; dsimp; exact h3'
            exact hno_12_34 _ _ _ _ hi hj
          · refine ⟨h1e, h2e, ?_⟩
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hi : (⟨(e.1 - 5) / 2, by omega⟩ : Fin 4) = 2 := by ext; dsimp; omega
            have hj : (⟨(e.2 - 5) / 2, by omega⟩ : Fin 4) = 3 := by ext; dsimp; omega
            rw [hi, hj]
            exact hc3a3 _ _

private theorem trifree_c3c_c6_embed {V : Type*} {G : SimpleGraph V}
    (v0 : V) (g : Fin 4 → V) (h : Fin 4 → Fin 2 → V) (ext : Fin 2 → Fin 2 → V)
    (hg_adj : ∀ i, G.Adj v0 (g i))
    (hg_inj : Function.Injective g)
    (hh_adj : ∀ i r, G.Adj (g i) (h i r))
    (hh_R : ∀ i r, h i r ≠ v0 ∧ ∀ j, h i r ≠ g j)
    (hh_inj : ∀ i j r s, h i r = h j s → i = j ∧ r = s)
    (hindep : ∀ i j : Fin 4, ∀ r s : Fin 2, ¬ G.Adj (h i r) (h j s))
    (hext_adj : ∀ r s, G.Adj (h 0 r) (ext r s))
    (h13_7 : G.Adj (ext 0 0) (h 1 0))
    (hext_ne_v0 : ∀ r s, ext r s ≠ v0)
    (hext_ne_g : ∀ r s j, ext r s ≠ g j)
    (hext_ne_h : ∀ r s i t, ext r s ≠ h i t)
    (hext_inj : ∀ r1 r2 s1 s2, ext r1 s1 = ext r2 s2 → r1 = r2 ∧ s1 = s2) :
    ∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 17 → j < 17 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 13), (5, 14), (6, 15), (6, 16), (13, 7)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 10), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ ¬ G.Adj (f e.1) (f e.2)) := by
  let f : Nat → V := fun n =>
    if hA : 1 ≤ n ∧ n ≤ 4 then g ⟨n - 1, by omega⟩
    else if hB : 5 ≤ n ∧ n ≤ 12 then h ⟨(n - 5) / 2, by omega⟩ ⟨(n - 5) % 2, by omega⟩
    else if hC : 13 ≤ n ∧ n ≤ 16 then ext ⟨(n - 13) / 2, by omega⟩ ⟨(n - 13) % 2, by omega⟩
    else v0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hi hj heq
    simp only [f] at heq
    split_ifs at heq with hi1 hi2 hi3 hj1 hj2 hj3
    all_goals first
      | omega
      | exact absurd heq (hg_adj _).ne
      | exact absurd heq (hg_adj _).ne.symm
      | exact absurd heq (hh_R _ _).1
      | exact absurd heq (hh_R _ _).1.symm
      | exact absurd heq ((hh_R _ _).2 _)
      | exact absurd heq ((hh_R _ _).2 _).symm
      | exact absurd heq (hext_ne_v0 _ _)
      | exact absurd heq (hext_ne_v0 _ _).symm
      | exact absurd heq (hext_ne_g _ _ _)
      | exact absurd heq (hext_ne_g _ _ _).symm
      | exact absurd heq (hext_ne_h _ _ _ _)
      | exact absurd heq (hext_ne_h _ _ _ _).symm
      | (have h' := congrArg Fin.val (hg_inj heq); dsimp at h'; omega)
      | (obtain ⟨ha', hb'⟩ := hh_inj _ _ _ _ heq
         have h1' := congrArg Fin.val ha'; have h2' := congrArg Fin.val hb'
         dsimp at h1' h2'; omega)
      | (obtain ⟨ha', hb'⟩ := hext_inj _ _ _ _ heq
         have h1' := congrArg Fin.val ha'; have h2' := congrArg Fin.val hb'
         dsimp at h1' h2'; omega)
  · have hspec : ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 13), (5, 14), (6, 15), (6, 16), (13, 7)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧
        ((e.1 = 0 ∧ 1 ≤ e.2 ∧ e.2 ≤ 4) ∨
         (1 ≤ e.1 ∧ e.1 ≤ 4 ∧ 5 ≤ e.2 ∧ e.2 ≤ 12 ∧ (e.2 - 5) / 2 = e.1 - 1) ∨
         (5 ≤ e.1 ∧ e.1 ≤ 6 ∧ 13 ≤ e.2 ∧ e.2 ≤ 16 ∧ (e.2 - 13) / 2 = e.1 - 5) ∨
         e = (13, 7)) := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, hcase⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    dsimp only at hcase ⊢
    rcases hcase with ⟨rfl, hlo, hhi⟩ | ⟨hlo1, hhi1, hlo2, hhi2, hdiv⟩ | ⟨hlo1, hhi1, hlo2, hhi2, hdiv⟩ | hpair
    · simp only [f]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨hlo, hhi⟩]
      exact hg_adj _
    · simp only [f]
      rw [dif_pos ⟨hlo1, hhi1⟩, dif_neg (by omega), dif_pos ⟨hlo2, hhi2⟩]
      have : (⟨(v - 5) / 2, by omega⟩ : Fin 4) = ⟨u - 1, by omega⟩ := by ext; dsimp; omega
      rw [this]; exact hh_adj _ _
    · simp only [f]
      rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_pos ⟨hlo2, hhi2⟩]
      have h0' : (⟨(u - 5) / 2, by omega⟩ : Fin 4) = 0 := by ext; dsimp; omega
      have hr' : (⟨(v - 13) / 2, by omega⟩ : Fin 2) = ⟨(u - 5) % 2, by omega⟩ := by ext; dsimp; omega
      rw [h0', hr']; exact hext_adj _ _
    · cases hpair
      simp only [f]
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
          dif_neg (by omega), dif_pos (by omega)]
      exact h13_7
  · have hspec : ∀ e ∈ ([(5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 10), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ 5 ≤ e.1 ∧ e.1 ≤ 12 ∧ 5 ≤ e.2 ∧ e.2 ≤ 12 := by decide
    rintro ⟨u, v⟩ he
    obtain ⟨h1e, h2e, h1lo, h1hi, h2lo, h2hi⟩ := hspec (u, v) he
    refine ⟨h1e, h2e, ?_⟩
    simp only [f]
    rw [dif_neg (by omega), dif_pos ⟨h1lo, h1hi⟩, dif_neg (by omega), dif_pos ⟨h2lo, h2hi⟩]
    exact hindep _ _ _ _

theorem noncubic_trifree_five_patterns_or_29 {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (hv4 : ∃ v0 : V, 4 ≤ G.degree v0) :
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (5, 9)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (6, 9)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 9), (7, 9), (5, 10), (7, 10), (5, 11), (7, 11), (5, 12), (7, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7), (9, 11)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 9), (5, 10), (5, 11), (5, 12), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 7)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 9), (5, 10), (5, 11), (5, 12), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12)] : List (Nat × Nat)),
        e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    (∃ f : Nat → V,
      (∀ ⦃i j⦄, i < 17 → j < 17 → f i = f j → i = j) ∧
      (∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12), (5, 13), (5, 14), (6, 15), (6, 16), (13, 7)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ e ∈ ([(5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 12), (9, 10), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)] : List (Nat × Nat)),
        e.1 < 17 ∧ e.2 < 17 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
    29 ≤ Fintype.card V := by
  obtain ⟨v0, hv0⟩ := hv4
  obtain ⟨g, hg_adj, hg_inj⟩ := exists_four_nbrs v0 hv0
  have hg_nadj : ∀ i j : Fin 4, ¬ G.Adj (g i) (g j) := fun i j hadj =>
    htf v0 (g i) (g j) (hg_adj i) hadj (hg_adj j).symm
  let R : Finset V := insert v0 (Finset.univ.image g)
  have hex_nbrs : ∀ i : Fin 4,
      ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj (g i) w1 ∧ G.Adj (g i) w2 ∧ w1 ∉ R ∧ w2 ∉ R := by
    intro i
    apply exists_two_fresh_nbrs hmin (g i) R
    refine (Finset.card_le_card (t := ({v0} : Finset V)) ?_).trans (by simp)
    intro x hx
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, R, mem_insert, mem_image, mem_univ,
      true_and, mem_singleton] at hx ⊢
    rcases hx.2 with rfl | ⟨j, rfl⟩
    · rfl
    · exact absurd hx.1 (hg_nadj i j)
  choose h0 h1 hh_ne hh0_adj hh1_adj hh0_R hh1_R using hex_nbrs
  let h : Fin 4 → Fin 2 → V := fun i r => if r = 0 then h0 i else h1 i
  have hh_adj : ∀ i r, G.Adj (g i) (h i r) := fun i r => by
    fin_cases r <;> simpa [h] using (by first | exact hh0_adj i | exact hh1_adj i)
  have hh_R : ∀ i r, h i r ≠ v0 ∧ ∀ j, h i r ≠ g j := by
    intro i r
    have hnot : h i r ∉ R := by
      fin_cases r <;> simpa [h] using (by first | exact hh0_R i | exact hh1_R i)
    refine ⟨fun heq => hnot (by simp only [R, mem_insert]; exact Or.inl heq), fun j heq => hnot ?_⟩
    simp only [R, mem_insert, mem_image, mem_univ, true_and]
    exact Or.inr ⟨j, heq.symm⟩
  have hh_inj : ∀ i j r s, h i r = h j s → i = j ∧ r = s := by
    intro i j r s hij
    by_cases heq : i = j
    · subst heq
      refine ⟨rfl, ?_⟩
      fin_cases r <;> fin_cases s
      · rfl
      · exact absurd hij (hh_ne i)
      · exact absurd hij (hh_ne i).symm
      · rfl
    · have hv := sep_of_hc4 hc4 (hg_adj i) (hg_adj j) (hg_inj.ne heq)
        (hh_adj i r) (hij ▸ hh_adj j s)
      exact absurd hv (hh_R i r).1
  have hv0_hnadj : ∀ i r, ¬ G.Adj v0 (h i r) := fun i r hadj =>
    htf v0 (g i) (h i r) (hg_adj i) (hh_adj i r) hadj.symm
  by_cases hcross : ∃ i j : Fin 4, ∃ r s : Fin 2, i ≠ j ∧ G.Adj (h i r) (h j s)
  · obtain ⟨i0, j0, r0, s0, hij0, hadj0⟩ := hcross
    let σa : Equiv.Perm (Fin 4) := Equiv.swap 0 i0
    have hσaj_ne0 : σa j0 ≠ 0 := by
      intro heq
      have h1' : σa (σa j0) = σa 0 := congrArg σa heq
      simp only [σa, Equiv.swap_apply_self, Equiv.swap_apply_left] at h1'
      exact hij0 h1'.symm
    let σ0 : Equiv.Perm (Fin 4) := (Equiv.swap 1 (σa j0)).trans σa
    have hσ0_0 : σ0 0 = i0 := by
      simp only [σ0, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hσaj_ne0.symm]
      simp [σa]
    have hσ0_1 : σ0 1 = j0 := by
      simp only [σ0, Equiv.trans_apply, Equiv.swap_apply_left]
      simp [σa]
    let τ0 : Fin 4 → Equiv.Perm (Fin 2) := fun k =>
      if k = 0 then Equiv.swap 0 r0 else if k = 1 then Equiv.swap 0 s0 else 1
    let g' : Fin 4 → V := fun i => g (σ0 i)
    let h' : Fin 4 → Fin 2 → V := fun i r => h (σ0 i) (τ0 i r)
    have h57 : G.Adj (h' 0 0) (h' 1 0) := by
      have h00 : h' 0 0 = h i0 r0 := by simp [h', hσ0_0, τ0]
      have h10 : h' 1 0 = h j0 s0 := by simp [h', hσ0_1, τ0]
      rw [h00, h10]; exact hadj0
    have hres := trifree_cross_patterns v0 g' h'
      (fun i => hg_adj (σ0 i))
      (hg_inj.comp σ0.injective)
      (fun i r => hh_adj (σ0 i) (τ0 i r))
      (fun i r => ⟨(hh_R (σ0 i) (τ0 i r)).1, fun j => (hh_R (σ0 i) (τ0 i r)).2 (σ0 j)⟩)
      (fun i j r s heq => by
        obtain ⟨h1', h2'⟩ := hh_inj _ _ _ _ heq
        have hij : i = j := σ0.injective h1'
        subst hij
        exact ⟨rfl, (τ0 i).injective h2'⟩)
      h57
    rcases hres with ha1 | ha2 | ha3 | ha4
    · exact Or.inl ha1
    · exact Or.inr (Or.inl ha2)
    · exact Or.inr (Or.inr (Or.inl ha3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ha4)))
  · push Not at hcross
    have hindep : ∀ i j : Fin 4, ∀ r s : Fin 2, ¬ G.Adj (h i r) (h j s) := by
      intro i j r s
      by_cases hij : i = j
      · subst hij
        intro hadj
        exact htf (g i) (h i r) (h i s) (hh_adj i r) hadj (hh_adj i s).symm
      · exact hcross i j r s hij
    let S : Finset V :=
      (insert v0 (Finset.univ.image g)) ∪ Finset.univ.image (fun p : Fin 4 × Fin 2 => h p.1 p.2)
    have hdepth3 : ∀ (i : Fin 4) (r : Fin 2),
        ∃ w1 w2 : V, w1 ≠ w2 ∧ G.Adj (h i r) w1 ∧ G.Adj (h i r) w2 ∧ w1 ∉ S ∧ w2 ∉ S := by
      intro i r
      apply exists_two_fresh_nbrs hmin (h i r) S
      refine (Finset.card_le_card (t := ({g i} : Finset V)) ?_).trans (by simp)
      intro x hx
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, S, mem_union, mem_insert,
        mem_image, mem_univ, true_and, Prod.exists, mem_singleton] at hx ⊢
      rcases hx.2 with (rfl | ⟨j, rfl⟩) | ⟨j, s, rfl⟩
      · exact absurd hx.1.symm (hv0_hnadj i r)
      · by_cases hji : j = i
        · subst hji; rfl
        · have hv := sep_of_hc4 hc4 (hg_adj i) (hg_adj j) (hg_inj.ne (Ne.symm hji))
            (hh_adj i r) hx.1.symm
          exact absurd hv (hh_R i r).1
      · exact absurd hx.1 (hindep i j r s)
    choose e0 e1 he_ne he0_adj he1_adj he0_S he1_S using hdepth3
    let ext : Fin 4 → Fin 2 → Fin 2 → V := fun i r s => if s = 0 then e0 i r else e1 i r
    have hext_adj : ∀ i r s, G.Adj (h i r) (ext i r s) := fun i r s => by
      fin_cases s <;> simpa [ext] using (by first | exact he0_adj i r | exact he1_adj i r)
    have hext_S : ∀ i r s, ext i r s ∉ S := fun i r s => by
      fin_cases s <;> simpa [ext] using (by first | exact he0_S i r | exact he1_S i r)
    have hext_ne_v0 : ∀ i r s, ext i r s ≠ v0 := fun i r s heq =>
      hext_S i r s (by simp only [S, mem_union, mem_insert]; exact Or.inl (Or.inl heq))
    have hext_ne_g : ∀ i r s j, ext i r s ≠ g j := fun i r s j heq =>
      hext_S i r s (by
        simp only [S, mem_union, mem_insert, mem_image, mem_univ, true_and]
        exact Or.inl (Or.inr ⟨j, heq.symm⟩))
    have hext_ne_h : ∀ i r s j t, ext i r s ≠ h j t := fun i r s j t heq =>
      hext_S i r s (by
        simp only [S, mem_union, mem_image, mem_univ, true_and, Prod.exists]
        exact Or.inr ⟨j, t, heq.symm⟩)
    have hext_same_i : ∀ i r1 r2 s1 s2, ext i r1 s1 = ext i r2 s2 → r1 = r2 ∧ s1 = s2 := by
      intro i r1 r2 s1 s2 heq
      by_cases hr : r1 = r2
      · subst hr
        refine ⟨rfl, ?_⟩
        fin_cases s1 <;> fin_cases s2
        · rfl
        · exact absurd heq (he_ne i r1)
        · exact absurd heq (he_ne i r1).symm
        · rfl
      · have hne_h : h i r1 ≠ h i r2 := fun h' => hr (hh_inj i i r1 r2 h').2
        have hgi := sep_of_hc4 hc4 (hh_adj i r1) (hh_adj i r2) hne_h
          (hext_adj i r1 s1) (heq ▸ hext_adj i r2 s2)
        exact absurd hgi (hext_ne_g i r1 s1 i)
    by_cases hcoll : ∃ i1 i2 : Fin 4, ∃ r1 r2 s1 s2 : Fin 2, i1 ≠ i2 ∧ ext i1 r1 s1 = ext i2 r2 s2
    · right; right; right; right; left
      obtain ⟨i1, i2, r1, r2, s1, s2, hi12, hEq⟩ := hcoll
      let σa : Equiv.Perm (Fin 4) := Equiv.swap 0 i1
      have hσai2_ne0 : σa i2 ≠ 0 := by
        intro heq
        have h1' : σa (σa i2) = σa 0 := congrArg σa heq
        simp only [σa, Equiv.swap_apply_self, Equiv.swap_apply_left] at h1'
        exact hi12 h1'.symm
      let σ0 : Equiv.Perm (Fin 4) := (Equiv.swap 1 (σa i2)).trans σa
      have hσ0_0 : σ0 0 = i1 := by
        simp only [σ0, Equiv.trans_apply,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hσai2_ne0.symm]
        simp [σa]
      have hσ0_1 : σ0 1 = i2 := by
        simp only [σ0, Equiv.trans_apply, Equiv.swap_apply_left]
        simp [σa]
      let τ0 : Fin 4 → Equiv.Perm (Fin 2) := fun k =>
        if k = 0 then Equiv.swap 0 r1 else if k = 1 then Equiv.swap 0 r2 else 1
      let ρ : Fin 2 → Equiv.Perm (Fin 2) := fun r =>
        if r = 0 then Equiv.swap 0 s1 else 1
      let g' : Fin 4 → V := fun i => g (σ0 i)
      let h' : Fin 4 → Fin 2 → V := fun i r => h (σ0 i) (τ0 i r)
      let ext' : Fin 2 → Fin 2 → V := fun r s => ext (σ0 0) (τ0 0 r) (ρ r s)
      have h13_7 : G.Adj (ext' 0 0) (h' 1 0) := by
        have h13 : ext' 0 0 = ext i1 r1 s1 := by simp [ext', hσ0_0, τ0, ρ]
        have h7 : h' 1 0 = h i2 r2 := by simp [h', hσ0_1, τ0]
        rw [h13, hEq, h7]
        exact (hext_adj i2 r2 s2).symm
      exact trifree_c3c_c6_embed v0 g' h' ext'
        (fun i => hg_adj (σ0 i))
        (hg_inj.comp σ0.injective)
        (fun i r => hh_adj (σ0 i) (τ0 i r))
        (fun i r => ⟨(hh_R (σ0 i) (τ0 i r)).1, fun j => (hh_R (σ0 i) (τ0 i r)).2 (σ0 j)⟩)
        (fun i j r s heq => by
          obtain ⟨h1', h2'⟩ := hh_inj _ _ _ _ heq
          have hij : i = j := σ0.injective h1'
          subst hij
          exact ⟨rfl, (τ0 i).injective h2'⟩)
        (fun i j r s => hindep (σ0 i) (σ0 j) (τ0 i r) (τ0 j s))
        (fun r s => hext_adj (σ0 0) (τ0 0 r) (ρ r s))
        h13_7
        (fun r s => hext_ne_v0 (σ0 0) (τ0 0 r) (ρ r s))
        (fun r s j => hext_ne_g (σ0 0) (τ0 0 r) (ρ r s) (σ0 j))
        (fun r s i t => hext_ne_h (σ0 0) (τ0 0 r) (ρ r s) (σ0 i) (τ0 i t))
        (fun r1' r2' s1' s2' heq => by
          obtain ⟨hr', hs'⟩ := hext_same_i (σ0 0) _ _ _ _ heq
          have hreq : r1' = r2' := (τ0 0).injective hr'
          subst hreq
          exact ⟨rfl, (ρ r1').injective hs'⟩)
    · right; right; right; right; right
      push Not at hcoll
      have hext_inj : ∀ i1 i2 r1 r2 s1 s2,
          ext i1 r1 s1 = ext i2 r2 s2 → i1 = i2 ∧ r1 = r2 ∧ s1 = s2 := by
        intro i1 i2 r1 r2 s1 s2 heq
        have hi : i1 = i2 := by
          by_contra hne
          exact hcoll i1 i2 r1 r2 s1 s2 hne heq
        subst hi
        obtain ⟨hr, hs⟩ := hext_same_i i1 r1 r2 s1 s2 heq
        exact ⟨rfl, hr, hs⟩
      let T3 := Unit ⊕ Fin 4 ⊕ (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2 × Fin 2)
      let emb : T3 → V
        | Sum.inl () => v0
        | Sum.inr (Sum.inl i) => g i
        | Sum.inr (Sum.inr (Sum.inl (i, r))) => h i r
        | Sum.inr (Sum.inr (Sum.inr (i, r, s))) => ext i r s
      have hemb_inj : Function.Injective emb := by
        intro x y hxy
        rcases x with ⟨⟩ | i1 | ⟨i1, r1⟩ | ⟨i1, r1, s1⟩ <;>
          rcases y with ⟨⟩ | i2 | ⟨i2, r2⟩ | ⟨i2, r2, s2⟩
        all_goals dsimp [emb] at hxy
        all_goals first
          | rfl
          | exact absurd hxy (hg_adj _).ne
          | exact absurd hxy (hg_adj _).ne.symm
          | exact absurd hxy (hh_R _ _).1
          | exact absurd hxy (hh_R _ _).1.symm
          | exact absurd hxy ((hh_R _ _).2 _)
          | exact absurd hxy ((hh_R _ _).2 _).symm
          | exact absurd hxy (hext_ne_v0 _ _ _)
          | exact absurd hxy (hext_ne_v0 _ _ _).symm
          | exact absurd hxy (hext_ne_g _ _ _ _)
          | exact absurd hxy (hext_ne_g _ _ _ _).symm
          | exact absurd hxy (hext_ne_h _ _ _ _ _)
          | exact absurd hxy (hext_ne_h _ _ _ _ _).symm
          | (rw [hg_inj hxy])
          | (obtain ⟨rfl, rfl⟩ := hh_inj _ _ _ _ hxy; rfl)
          | (obtain ⟨rfl, rfl, rfl⟩ := hext_inj _ _ _ _ _ _ hxy; rfl)
      have hcardT : Fintype.card T3 = 29 := by simp [T3]
      calc 29 = Fintype.card T3 := hcardT.symm
        _ ≤ Fintype.card V := Fintype.card_le_of_injective emb hemb_inj

end W3TriFreePat

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(5,9)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
      (∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(6,9)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(5,9),(7,9),(5,10),(7,10),(5,11),(7,11),(5,12),(7,12)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2))) ∨
      (∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(9,11)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(5,9),(5,10),(5,11),(5,12),(6,9),(6,10),(6,11),(6,12),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2)))) →
    25 ≤ Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 17 → j < 17 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,13),(5,14),(6,15),(6,16),(13,7)] : List (Nat × Nat)), e.1 < 17 ∧ e.2 < 17 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,8),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,10),(9,11),(9,12),(10,11),(10,12),(11,12)] : List (Nat × Nat)), e.1 < 17 ∧ e.2 < 17 ∧ ¬ G.Adj (f e.1) (f e.2)))) →
    25 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ f : Nat → V, (∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j) ∧ (∀ e ∈ ([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ ([(5,9),(5,10),(5,11),(5,12),(6,9),(6,10),(6,11),(6,12),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,11),(9,12),(10,11),(10,12)] : List (Nat × Nat)), e.1 < 13 ∧ e.2 < 13 ∧ ¬ G.Adj (f e.1) (f e.2)))) →
    25 ≤ Fintype.card V

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 V G _ _ hmin htf hcyc hv4
  have hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d := by
    intro a b c d hab hbc hcd hda
    by_contra h
    push Not at h
    have hnd : ([a, b, c, d] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨hab.ne, h.1, hda.symm.ne⟩, ⟨hbc.ne, h.2⟩, ⟨hcd.ne, not_false⟩⟩
    have hch : ([a, b, c, d] : List V).IsChain G.Adj := by simp [hab, hbc, hcd]
    obtain ⟨v, w, hw, hlen⟩ := W3TriContract.walk_isCycle_of_ring (by simp) hnd hch (fun _ => hda)
    exact (hcyc v w hw).1 (by simpa using hlen)
  rcases W3TriFreePat.noncubic_trifree_five_patterns_or_29 hmin htf hc4 hv4 with
    h1 | h2 | h3 | h4 | h5 | h29
  · exact hH1 V G hmin htf hcyc (Or.inl h1)
  · exact hH1 V G hmin htf hcyc (Or.inr (Or.inl h2))
  · exact hH1 V G hmin htf hcyc (Or.inr (Or.inr h3))
  · exact hH3 V G hmin htf hcyc h4
  · exact hH2 V G hmin htf hcyc h5
  · omega

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1_H2_R1
